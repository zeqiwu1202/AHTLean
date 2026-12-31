import AHT.Size.DesignRow

/-! # Size inputs obtained from one whitened basis and one restricted objective -/

open MeasureTheory ProbabilityTheory ContinuousLinearMap Real
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size.Row

open Coupling

variable {H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z] {n : ℕ}
  {r : Row H X W Z n} {g : Grid} {i : ℕ} {C B : ℝ}

/-- B controls the instrument envelope. C controls the approximation of
one null element by the deterministic comparator at the smallest sieve. -/
structure Valid (r : Row H X W Z n) (g : Grid) (i : ℕ) (B C : ℝ) : Prop where
  rank : ((r.slot i).J : ℝ) = (g.law n i).s ^ 2
  rows : (r.slot i).A.comp (adjoint (r.slot i).A) = ContinuousLinearMap.id ℝ _
  basis : ∀ u v, (∫ ω, ⟪u,(r.slot i).z (r.D.w ω)⟫ * ⟪v,(r.slot i).z (r.D.w ω)⟫ ∂r.P) = ⟪u,v⟫
  bounded : ∀ w, ‖(r.slot i).z w‖ ≤ (r.slot i).G
  envelope : (r.slot i).G ^ 2 ≤ B * (g.law n i).s ^ 2
  approx : ‖r.D.moment r.P r.hₙ‖ ≤ C / √(n : ℝ)
  fit : ∀ ω ∉ r.exceptional, r.objective i ((r.slot i).fit ω) ω ≤ r.objective i r.hₙ ω + C^2 / n
  d : 0 ≤ (r.slot i).d

def factor (B C : ℝ) := max (C^4) (max (C^2) (4 * B * C))

theorem factor_nonneg (B C : ℝ) : 0 ≤ factor B C :=
  le_trans (by positivity) (le_max_left _ _)

theorem approx_sq {x C : ℝ} (hx : 0 ≤ x) (ha : x ≤ C / √(n : ℝ)) :
    x ^ 2 ≤ C ^ 2 / n := by
  have h := pow_le_pow_left₀ hx ha 2
  rwa [div_pow, sq_sqrt (Nat.cast_nonneg _)] at h

namespace Valid

theorem whitened (h : r.Valid g i B C) :
    Projected r.D r.P (r.slot i).z (r.slot i).G (r.slot i).K := by
  simpa only [finrank_euclideanSpace_fin] using
    Projected.from_isotropic (r.slot i).meas h.bounded h.basis

theorem projected (h : r.Valid g i B C) :
    Projected r.D r.P ((r.slot i).A ∘ (r.slot i).z) (r.slot i).G ((g.law n i).s ^ 2) := by
  simpa only [finrank_euclideanSpace_fin, h.rank] using h.whitened.project _ h.rows

theorem transfer (h : r.Valid g i B C) (hn : 0 < n) :
    Transfer.Majorized (r.experiment g).P ((r.split g C).first i)
      ((r.split g C).good i) ((r.split g C).cost i) := by
  have he := approx_sq (norm_nonneg _) ((h.whitened.bessel _).trans h.approx)
  have hx := (le_div_iff₀ (by positivity : 0 < (n : ℝ))).mp he
  rw [mul_comm] at hx
  exact h.whitened.majorized hn (g.law n i).spos h.d _ hx (r.slot i).A (r.slot i).B

theorem model (h : r.Valid g i B C) :
    PairKernel.Model (extension r.P n)
      (coupledSample r.D ((r.slot i).A ∘ (r.slot i).z) r.hₙ r.success)
      (coefficient r.D r.P ((r.slot i).A ∘ (r.slot i).z) r.hₙ)
      (r.slot i).G ‖r.D.moment r.P r.hₙ‖ := by
  obtain ⟨hc, hg, _⟩ := Classical.choose_spec (extend_design r.D r.P r.h r.hₙ r.null)
  exact h.projected.model hc r.null hg n

theorem second_eq (r : Row H X W Z n) (g : Grid) (i : ℕ) (C : ℝ) :
    (r.split g C).second i =
      Overlap.scaled (PairKernel.raw (coupledSample r.D ((r.slot i).A ∘ (r.slot i).z) r.hₙ r.success))
        (n * weight r.D.τ * √((g.law n i).s ^ 2)) :=
  funext (coupling_eq r.D (r.slot i).z (r.slot i).A r.hₙ r.success (g.law n i).spos)

theorem integrable (h : r.Valid g i B C) :
    Integrable (fun ω => (r.split g C).second i ω ^ 2) (r.experiment g).P := by
  rw [second_eq]
  exact h.model.integrable_scaled _

theorem moment (h : r.Valid g i B C) (hn : 0 < n) (hc : 0 ≤ C) :
    (∫ ω, (r.split g C).second i ω ^ 2 ∂(r.experiment g).P) ≤
      factor B C / weight r.D.τ ^ 2 * (5 / (g.law n i).s ^ 2 + 2 / √(n : ℝ)) := by
  have hs := (g.law n i).spos
  have he := approx_sq (norm_nonneg _) ((h.projected.bessel _).trans h.approx)
  rw [second_eq]
  refine h.model.second_moment hn (by positivity) (weight_pos r.D) (factor_nonneg B C)
    (norm_nonneg _) ?_ ?_ ?_
  · have hu := pow_le_pow_left₀ (sq_nonneg _) he 2
    rw [div_pow, ← pow_mul, ← pow_mul, show 2 * 2 = 4 by decide] at hu
    exact hu.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact he.trans (div_le_div_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
  · refine (mul_le_mul_of_nonneg_left h.approx
      (by positivity : 0 ≤ 4 * (r.slot i).G ^ 2)).trans ?_
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc
      _ ≤ 4 * (B * (g.law n i).s ^ 2) * C :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.envelope (by norm_num)) hc
      _ = 4 * B * C * (g.law n i).s ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (sq_nonneg _)


/-- All vector moment assumptions in the Döbler comparison are discharged
for this design. Only the two published distributional inequalities remain. -/
def source (h : r.Valid g i B C) {b w₀ : ℝ}
    (hw : 0 < w₀) (hτ : w₀ ≤ weight r.D.τ)
    (hd : Graph.Dobler (extension r.P n)
      (nullSample r.D ((r.slot i).A ∘ (r.slot i).z) r.h) ((g.law n i).s ^ 2))
    (hb : ∀ t : ℝ, |Marginal.standardNormal.cdf (t / √2) - (1 - (g.law n i).tail t)| ≤ b / (g.law n i).s) :
    Graph.Source (r.experiment g) n i (g.law n i) (B / w₀) b where
  Space := Coords (r.slot i).J
  Z := nullSample r.D ((r.slot i).A ∘ (r.slot i).z) r.h
  bound := (r.slot i).G / √(weight r.D.τ)
  sample := h.projected.graph_sample r.null n
  iid := h.projected.iid
  envelope := by
    rw [div_pow, sq_sqrt (weight_pos r.D).le, div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hw hτ).trans
      (div_le_div_of_nonneg_right h.envelope hw.le)
  statistic := (oracle_eq_stat r.D (r.slot i).z (r.slot i).A r.h (g.law n i).spos).symm
  dobler := hd
  berryEsseen := hb

end Valid
end AHT.Size.Row
