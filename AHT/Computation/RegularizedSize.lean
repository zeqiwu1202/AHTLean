import AHT.Computation.Penalty
import AHT.Size.PrimitiveSize

/-! Proposition C.1. The regularized minimizer satisfies the slack
condition used by the full uniform size proof. -/
noncomputable section
open Filter MeasureTheory Real
namespace AHT.Regularization
open Size Size.NullData

variable {P I X W Z : Type} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace W]
  {S : RES.Scan P} {μ : P → Measure Z} [∀ p, IsProbabilityMeasure (μ p)]
  {D : Design I X W Z} {G : RES.Family S μ} (U : NullData D G)
  {H : Set I} {T : ℕ → Set I} {B b C M q α : ℝ}

def withVariance (B : ℝ) : NullData D G :=
  { U with badFit := fun n _ => {z : Fin n → Z | (width B)^2/24 ≤ dispersion (D.Y ∘ z)}ᶜ }

theorem variance_uniform (F : ∀ p, D.ConditionalDensity (μ p) B) (hb : 0 < B)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, (Empirical.iid (μ p) n).real ((withVariance U B).badFit n p) ≤ ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (4/ε)
  filter_upwards [eventually_ge_atTop (2*N+2)] with n hn
  have hm : (4:ℝ)/ε ≤ ((n/2:ℕ):ℝ) :=
    hN.le.trans (Nat.cast_le.mpr (by omega))
  have hp : 0 < ((n/2:ℕ):ℝ) := by exact_mod_cast (show 0 < n/2 by omega)
  exact fun p => (variance_failure (F p) hb (by omega : 2 ≤ n)).trans
    ((div_le_iff₀' hp).mpr ((div_le_iff₀ he).mp hm))

variable (ν : Measure X) (L : Set (X → ℝ)) (tuningWeight : ℕ → ℝ)

/-- A single deterministic tolerance works for every law, slot and sample.
The exact comparison has tolerance zero. -/
structure RegularizedFit (T : ℕ → Set I) : Prop where
  tuning : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, 0 ≤ tuningWeight n ∧ tuningWeight n ≤ A / n
  feasible : ∀ᶠ n in atTop, ∀ p, ∀ i ≤ S.plus n p, ∀ x, U.fit n p i x ∈ classes S T n i
  compare : ∃ a : ℝ, 0 ≤ a ∧ ∀ᶠ n in atTop, ∀ p, ∀ i ≤ S.plus n p, ∀ x, 0 < dispersion (D.Y ∘ x) →
    ∀ h ∈ classes S T n i,
      U.objective n p i x (U.fit n p i x) ≤
      U.objective n p i x h + tuningWeight n * penalty ν L D x h + a/n

variable [IsProbabilityMeasure ν]

theorem regularized_minimization (F : ∀ p, D.ConditionalDensity (μ p) B)
    (hb : 0 < B) (hL : 0 ∈ L) (ent : BoundedEntropy D H M q)
    (sub : ∀ k, 1 ≤ k → T k ⊆ H) (fit : RegularizedFit U ν L tuningWeight T) :
    ∃ K, (withVariance U B).Minimization T K := by
  obtain ⟨A,hA,ht⟩ := fit.tuning
  obtain ⟨V,_,hv⟩ := ent.envelope
  have hcap := cap_nonneg B V
  obtain ⟨a,ha,hcmp⟩ := fit.compare
  refine ⟨A*cap B V + a, add_nonneg (mul_nonneg hA hcap) ha,
    fit.feasible, variance_uniform U F hb, ?_⟩
  filter_upwards [ht,hcmp,eventually_gt_atTop 0] with n ht' hm hn
  intro p i hi x hx h hh
  have hz : (width B)^2/24 ≤ dispersion (D.Y ∘ x) := not_not.mp hx
  have hpos := (show 0 < (width B)^2/24 by unfold width; positivity).trans_le hz
  have hmem := sub (Comparator.dimension S n i) ((S.Jpos n i).trans_le (le_max_left _ _)) hh
  have hp := penalty_bound ν L hL (hv h hmem) hb hn hz
  have hh' := hm p i hi x hpos h hh
  have hu : tuningWeight n * penalty ν L D x h ≤ A * cap B V / n :=
    (mul_le_mul ht'.2 hp (penalty_nonneg ..) (by positivity)).trans_eq (by ring)
  rw [add_div, ← add_assoc]
  exact hh'.trans (add_le_add_left (add_le_add_right hu _) _)

theorem regularized_size [Nonempty P] (F : ∀ p, D.ConditionalDensity (μ p) B)
    (hb : 0 < B) (hL : 0 ∈ L) (ent : BoundedEntropy D H M q)
    (sub : ∀ k, 1 ≤ k → T k ⊆ H) (fit : RegularizedFit U ν L tuningWeight T)
    (s : Comparator.Sieves D μ T C) (hs : U.SmoothClass T)
    (ht : G.TroppInput) (tail : Tails b) (hd : U.ExternalDobler)
    (hα : 0 < α) (hr : ∀ n p, MeasurableSet (U.rejection α n p)) :
    limsup (fun n => ⨆ p, (Empirical.iid (μ p) n).real (U.rejection α n p)) atTop ≤ α := by
  obtain ⟨_,h⟩ := regularized_minimization U ν L tuningWeight F hb hL ent sub fit
  exact (withVariance U B).size_of_sieves s h hs ht tail hd hα hr

end AHT.Regularization
