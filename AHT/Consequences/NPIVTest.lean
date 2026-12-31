import AHT.Consequences.NPIV
import AHT.Consequences.CompactFit
import AHT.Power.MeasurableFitRule

/-! # Measurable NPIV procedure under explicit compactness and continuity hypotheses -/

namespace AHT.Consequences.NPIV
noncomputable section

open MeasureTheory Finset Real Size.Transfer
open scoped RealInnerProductSpace

variable {Ω H E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {n : ℕ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_fit : Continuous (fitCriterion (n := n) (E := E)) := by
  unfold fitCriterion avg
  exact (continuous_const.smul (continuous_finsetSum _ fun i _ => continuous_apply i)).norm.pow 2

omit [MeasurableSpace E] [BorelSpace E] in
theorem continuous_normalization : Continuous (normalization (n := n) (E := E)) := by
  have he : normalization = fun v : Fin n → E =>
      √(((n:ℝ)⁻¹)^2 * ∑ i, ∑ j, ⟪v i,v j⟫^2) := by
    funext v
    rw [← normalization_sq, Real.sqrt_sq (show 0 ≤ normalization v from Real.sqrt_nonneg _)]
  rw [he]
  exact (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ =>
      ((show Continuous (fun v : Fin n → E => v i) from continuous_apply i).inner
        (𝕜 := ℝ) (continuous_apply j)).pow 2)).sqrt

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_offDiag : Continuous (fun v : Fin n → E => offDiag v 1) := by
  simp only [delete_diag,ContinuousLinearMap.one_apply,real_inner_self_eq_norm_sq]
  exact (((continuous_finsetSum _ fun i _ => continuous_apply i).norm.pow 2).div_const _).sub
    ((continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2).div_const _)

theorem measurable_statistic : Measurable (statistic (n := n) (E := E)) :=
  (continuous_offDiag.measurable.comp measurable_subtype_coe).div
    (continuous_normalization.measurable.comp measurable_subtype_coe)

variable [MetricSpace H] [CompactSpace H] [Nonempty H] [MeasurableSpace H] [BorelSpace H]

theorem restricted_fit (v : Ω → H → Fin n → E) (hm : Measurable (Function.uncurry v))
    (hc : ∀ ω, Continuous (v ω)) :
    ∃ h : Ω → H, Measurable h ∧
      (∀ ω x, fitCriterion (v ω (h ω)) ≤ fitCriterion (v ω x)) ∧
      Measurable (fun ω => v ω (h ω)) := by
  obtain ⟨h,hh,hmin⟩ := compact_fit (fun ω x => fitCriterion (v ω x))
    (fun ω => continuous_fit.comp (hc ω)) (fun x => continuous_fit.measurable.comp
      (hm.comp (measurable_id.prodMk (measurable_const (a := x)))))
  exact ⟨h,hh,hmin,hm.comp (measurable_id.prodMk hh)⟩

/-- The score may depend on all observed data. With mean residuals it is
Y_i - φ(X_i). The vector z i already includes the selected whitening map. -/
def scored (r : Ω → H → Fin n → ℝ) (z : Ω → Fin n → E)
    (ω : Ω) (h : H) (i : Fin n) := r ω h i • z ω i

omit [MetricSpace H] [CompactSpace H] [Nonempty H] [BorelSpace H] in
theorem scored_measurable {r : Ω → H → Fin n → ℝ} {z : Ω → Fin n → E}
    (hr : Measurable (Function.uncurry r)) (hz : Measurable z) :
    Measurable (Function.uncurry (scored r z)) :=
  measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp hr).smul
    ((measurable_pi_apply i).comp (hz.comp measurable_fst))

omit [MeasurableSpace Ω] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [CompactSpace H] [Nonempty H] [MeasurableSpace H] [BorelSpace H] in
theorem scored_continuous {r : Ω → H → Fin n → ℝ} {z : Ω → Fin n → E}
    (hr : ∀ ω, Continuous (r ω)) (ω : Ω) : Continuous (scored r z ω) :=
  continuous_pi fun i => ((continuous_apply i).comp (hr ω)).smul continuous_const

variable {P : Type} (S : RES.Scan P)

/-- Only the dimensions selected by the RES rule enter the domain. -/
def domain (f : Ω → ℕ → ℝ) (v : ∀ i, Ω → Fin n → RES.Space (S.J n i)) : Set Ω :=
  {ω | ∀ i ∈ S.slots n (f ω), 0 < normalization (v i ω)}

def rejection (f : Ω → ℕ → ℝ) (v : ∀ i, Ω → Fin n → RES.Space (S.J n i))
    (α : ℝ) : Set (domain S f v) :=
  {ω | ∃ i, ∃ hi : i ∈ S.slots n (f ω.val), S.critical α n i (f ω.val) <
    statistic ⟨v i ω.val,ω.property i hi⟩}

theorem measurable_domain {f : Ω → ℕ → ℝ} (hf : ∀ i, Measurable (fun ω => f ω i))
    {v : ∀ i, Ω → Fin n → RES.Space (S.J n i)} (hv : ∀ i, Measurable (v i)) :
    MeasurableSet (domain S f v) := by
  rw [domain,Set.setOf_forall]
  exact MeasurableSet.iInter fun i => (S.measurable_slot hf i).imp
    (measurableSet_lt measurable_const (continuous_normalization.measurable.comp (hv i)))

theorem measurable_rejection {f : Ω → ℕ → ℝ} (hf : ∀ i, Measurable (fun ω => f ω i))
    {v : ∀ i, Ω → Fin n → RES.Space (S.J n i)} (hv : ∀ i, Measurable (v i)) (α : ℝ) :
    MeasurableSet (rejection S f v α) := by
  have eq : rejection S f v α = Subtype.val ⁻¹' {ω | ∃ i ∈ S.slots n (f ω),
      S.critical α n i (f ω) * normalization (v i ω) < offDiag (v i ω) 1} := by
    ext ω
    refine exists_congr fun i => ?_
    exact ⟨fun ⟨hi,h⟩ => ⟨hi,(lt_div_iff₀ (ω.property i hi)).mp h⟩,
      fun ⟨hi,h⟩ => ⟨hi,(lt_div_iff₀ (ω.property i hi)).mpr h⟩⟩
  rw [eq,Set.setOf_exists]
  apply measurable_subtype_coe
  exact MeasurableSet.iUnion fun i => (S.measurable_slot hf i).inter
    (measurableSet_lt ((S.measurable_critical hf α i).mul
      (continuous_normalization.measurable.comp (hv i))) (continuous_offDiag.measurable.comp (hv i)))

theorem adaptive {T : ℕ → Type*} [∀ i, MetricSpace (T i)] [∀ i, CompactSpace (T i)]
    [∀ i, Nonempty (T i)] [∀ i, MeasurableSpace (T i)] [∀ i, BorelSpace (T i)]
    (f : Ω → ℕ → ℝ) (hf : ∀ i, Measurable (fun ω => f ω i))
    (r : ∀ i, Ω → T i → Fin n → ℝ) (hr : ∀ i, Measurable (Function.uncurry (r i)))
    (hc : ∀ i ω, Continuous (r i ω))
    (z : ∀ i, Ω → Fin n → RES.Space (S.J n i)) (hz : ∀ i, Measurable (z i)) (α : ℝ) :
    ∃ h : ∀ i, Ω → T i, (∀ i, Measurable (h i)) ∧
      (∀ i ω x, fitCriterion (scored (r i) (z i) ω (h i ω)) ≤
        fitCriterion (scored (r i) (z i) ω x)) ∧
      let v := fun i ω => scored (r i) (z i) ω (h i ω)
      MeasurableSet (domain S f v) ∧ MeasurableSet (rejection S f v α) := by
  choose h hm hmin hv using fun i => restricted_fit (scored (r i) (z i))
    (scored_measurable (hr i) (hz i)) (scored_continuous (hc i))
  exact ⟨h,hm,hmin,measurable_domain S hf hv,measurable_rejection S hf hv α⟩

end
end AHT.Consequences.NPIV
