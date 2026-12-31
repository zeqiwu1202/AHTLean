import AHT.LowerBound.Realization
import AHT.LowerBound.CoefficientBounds

/-! Transfer the two local profile inequalities to the entire moment
family for both the dense and boundary experiments. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound.Model
open Bump Design Separation

variable {d J : ℕ} {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →ₗ[ℝ] Point d → ℝ} {S w k δ C : ℝ} {P : Model d J μ}

def uniformRadius (P : Model d J μ) (S k : ℝ) :=
  (P.maxK + 2*P.B) * S + S*k + ((2*P.B + P.T) * S + S*k)

private theorem c₀_le (b : ℝ) : c₀ b ≤ 1 := by
  rw [c₀,div_le_iff₀ (by positivity)]
  linarith [le_max_left 1 b]

theorem avg_realized (H : LocalProfiles P.G A w S)
    (hk : 0 ≤ k) (hK : P.K + P.M ≤ k*δ)
    (hδ : P.ν * δ * (J:ℝ)^w ≤ 1) (φ : P.Functions) :
    Represented A P.G.law (P.avg φ.val) (P.uniformRadius S k) := by
  let q := P.coeff φ.val
  have hν := P.ν₀
  have hs := H.pos
  have hscale : S * (J:ℝ)^w * (P.ν * (P.K + P.M)) ≤ S*k := by
    calc
      _ ≤ S * (J:ℝ)^w * (P.ν * (k*δ)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hK hν.le) (by positivity)
      _ = (S*k) * (P.ν * δ * (J:ℝ)^w) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hδ
  have ht : |(∑ j, q.a j) + q.offset| ≤ P.maxK + 2*P.B := by
    refine (abs_add_le _ _).trans (add_le_add ?_ (P.offset_bound φ.property))
    have ha := P.sum_a φ.val
    rw [abs_of_nonneg ha.1]
    exact ha.2.trans P.K₁
  have hv : |c₀ P.G.bound * q.rem| ≤ 2*P.B + P.T := by
    rw [abs_mul,abs_of_pos (c₀_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (c₀_le _)).trans (P.rem_bound φ.property)
  have h₁ := (H.one.scale _).mono (mul_le_mul_of_nonneg_right ht hs)
  have h₂ := (H.even _ _ (P.even_coeff φ.val)).mono
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right P.M₀) hν.le) (by positivity)).trans hscale)
  have h₃ := (H.auxiliary.scale _).mono (mul_le_mul_of_nonneg_right hv hs)
  have hp := add_nonneg P.K₀ P.M₀
  have hc := c₀_pos P.G.bound
  have h₄ := (H.odd_le (fun j => oddCoeff q (c₀ P.G.bound) P.ν (some j))
    (by positivity : 0 ≤ c₀ P.G.bound * P.ν * (P.K + P.M)) (P.odd_coeff φ.val)).mono
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left hν.le (c₀_le _)) hp) (by positivity)).trans hscale)
  refine ((h₁.add h₂).add (h₃.add h₄)).congr ?_
  intro u
  rw [P.avg_eq φ.property,P.G.evaluate_eq,Fintype.sum_option,mul_one]
  rfl

theorem moment_realized (H : LocalProfiles P.G A w S)
    (hk : 0 ≤ k) (hK : P.K + P.M ≤ k*δ)
    (hδ : P.ν * δ * (J:ℝ)^w ≤ 1) (h φ : P.Functions) :
    Represented A P.G.law (P.moment h.val φ.val) (P.c * (2 * P.uniformRadius S k)) := by
  have he := avg_realized (P := P) H hk hK hδ
  have h₀ := ((he φ).sub (he h)).scale P.c
  rw [abs_of_pos P.c_pos,← two_mul] at h₀
  exact h₀.congr (fun u => (P.moment_eq φ.property h.val u).symm)

theorem regular_law (K : Classes P.Functions) {ξ : Measure X} {ν : Measure (Point d)}
    (H : LocalProfiles P.G A w S) (hx : μ ≪ ξ) (hw : volume.restrict P.G.domain ≪ ν)
    (hc : max 1 (3*P.c/2) ≤ C) (hs : P.c * (2 * P.uniformRadius S k) ≤ C)
    (hk : 0 ≤ k) (hK : P.K + P.M ≤ k*δ) (hδ : P.ν * δ * (J:ℝ)^w ≤ 1)
    (h : P.Functions) :
    originalRegular K ⟨P.τ₀,P.τ₁⟩ ξ ν A C ⟨P.obsLaw h,inferInstance⟩ :=
  original_regular h hx hw hc (fun φ _ => (moment_realized H hk hK hδ h φ).mono hs)

end AHT.LowerBound.Model
