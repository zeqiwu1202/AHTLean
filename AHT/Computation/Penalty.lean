import AHT.Computation.Variance
import AHT.UpperBound.WeightedThreshold

/-! Bounded bracket endpoints, the best linear approximation term, and
the sample penalty of Appendix C. Use the normalized volume on X.
The estimates hold for every probability measure and any approximation
class containing zero. Only finite objective values enter the infimum. -/
noncomputable section
open MeasureTheory Filter Real
namespace AHT.Regularization
variable {I X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    (D : Design I X W Z) {C q B : ℝ} {H : Set I} {n : ℕ}

/-- The paper's convention for bracketing numbers includes bounded endpoints. -/
def BoundedEntropy (H : Set I) (C q : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ c : Power.Cover (D.eval '' H) ε,
    (∀ i, ∃ b : ℝ, 0 ≤ b ∧ ∀ x, |(c.bracket i).lo x| ≤ b ∧ |(c.bracket i).hi x| ≤ b) ∧
      log (Fintype.card c.Index) ≤ C * (if q = 0 then log (exp 1 / ε) else ε ^ (-q))

variable {D}

theorem BoundedEntropy.entropy (h : BoundedEntropy D H C q) : Empirical.sieveEntropy D H C q := by
  unfold Empirical.sieveEntropy
  split <;> rename_i he <;> intro ε hε h1 <;> obtain ⟨c,_,hc⟩ := h ε hε h1
  · exact ⟨c,by simpa only [if_pos he] using hc⟩
  · exact ⟨c,by simpa only [if_neg he] using hc⟩

theorem BoundedEntropy.envelope (h : BoundedEntropy D H C q) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ i ∈ H, ∀ x, |D.eval i x| ≤ b := by
  obtain ⟨c,he,_⟩ := h 1 one_pos le_rfl
  choose b hb hbound using he
  refine ⟨∑ i, b i, Finset.sum_nonneg fun i _ => hb i, ?_⟩
  intro i hi x
  obtain ⟨k,hk⟩ := c.covers (D.eval i) (Set.mem_image_of_mem _ hi)
  have hl := (abs_le.mp (hbound k x).1).1.trans (hk.1 x)
  have hu := (hk.2 x).trans (abs_le.mp (hbound k x).2).2
  exact (abs_le.mpr ⟨hl,hu⟩).trans (Finset.single_le_sum
    (f := b) (fun i _ => hb i) (Finset.mem_univ k))

def costs (ν : Measure X) (L : Set (X → ℝ)) (f : X → ℝ) :=
  {t : ℝ | ∃ g ∈ L, Integrable (fun x => (f x-g x)^2) ν ∧ t = ∫ x, (f x-g x)^2 ∂ν}

theorem costs_nonneg (ν : Measure X) (L : Set (X → ℝ)) (f : X → ℝ) :
    ∀ t ∈ costs ν L f, 0 ≤ t := by
  rintro _ ⟨_,_,_,rfl⟩
  exact integral_nonneg fun _ => sq_nonneg _

variable (ν : Measure X) (L : Set (X → ℝ))

theorem cost_bound [IsProbabilityMeasure ν] (hl : 0 ∈ L) {f : X → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ C) : sInf (costs ν L f) ≤ C^2 := by
  have he (x : X) : f x ^ 2 ≤ C^2 := sq_le_sq.mpr ((hb x).trans (le_abs_self _))
  have hi : Integrable (fun x => f x ^ 2) ν :=
    (integrable_const (C^2)).mono' (by fun_prop) (.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact he x)
  have hm : (∫ x, f x ^ 2 ∂ν) ∈ costs ν L f := by
    exact ⟨0,hl,by simpa using hi,by simp⟩
  exact (csInf_le ⟨0,costs_nonneg ν L f⟩ hm).trans
    (by simpa using integral_mono hi (integrable_const (C^2)) he)

def penalty (D : Design I X W Z) (z : Fin n → Z) (i : I) :=
  (dispersion (D.eval i ∘ D.x ∘ z) + sInf (costs ν L (D.eval i))) / dispersion (D.Y ∘ z)

theorem penalty_nonneg (z : Fin n → Z) (i : I) : 0 ≤ penalty ν L D z i :=
  div_nonneg (add_nonneg (dispersion_nonneg _) (Real.sInf_nonneg (costs_nonneg ν L (D.eval i))))
    (dispersion_nonneg _)

def cap (B C : ℝ) := (C^2+C^2) / ((width B)^2/24)

theorem cap_nonneg (B C : ℝ) : 0 ≤ cap B C := by unfold cap; positivity

theorem penalty_bound [IsProbabilityMeasure ν] (hl : 0 ∈ L) {i : I}
    (hi : ∀ x, |D.eval i x| ≤ C) (hb : 0 < B) (hn : 0 < n) {z : Fin n → Z}
    (hz : (width B)^2/24 ≤ dispersion (D.Y ∘ z)) : penalty ν L D z i ≤ cap B C := by
  exact div_le_div₀ (by positivity)
    (add_le_add (dispersion_upper hn (fun j => hi (D.x (z j))))
      (cost_bound ν L hl (D.eval_meas i) hi)) (by unfold width; positivity) hz

end AHT.Regularization
