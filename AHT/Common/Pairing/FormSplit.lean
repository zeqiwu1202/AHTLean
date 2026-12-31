import AHT.Common.Pairing.Paths

/-! # Recursive decomposition of the local form along arbitrary paths -/

namespace AHT.Common.Pairing
noncomputable section

open MeasureTheory Set AHT.Common.Support AHT.LowerBound.Bump Address Filter

namespace Address
variable {ι : Type} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [Nonempty ι]
    [TopologicalSpace ι] [DiscreteTopology ι]

theorem integral_cons_bounded {f : Address ι → ℝ} (hf : Measurable f)
    {C : ℝ} (h : ∀ x, ‖f x‖ ≤ C) :
    (∫ x, f x ∂law ι) = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i, ∫ y, f (cons (i,y)) ∂law ι := by
  have hi : Integrable (fun z => f (cons z)) ((atom ι).prod (law ι)) :=
    (integrable_const C).mono' (hf.comp continuous_cons.measurable).aestronglyMeasurable
      (Eventually.of_forall fun _ => h _)
  conv_lhs =>
    rw [← law_cons,integral_map continuous_cons.aemeasurable hf.aestronglyMeasurable,
      integral_prod _ hi,integral_atom]

end Address

namespace Grid

variable {d q d' r : ℕ} {ι : Type}

def Admissible (f : Point d → ℝ) :=
  Measurable f ∧ ∃ C : ℝ, ∀ x ∈ cube d, ‖f x‖ ≤ C

theorem Admissible.of_continuous {f : Point d → ℝ} (h : Continuous f) : Admissible f :=
  ⟨h.measurable,isCompact_Icc.exists_bound_of_continuousOn h.continuousOn⟩

theorem Admissible.integrable {f : Point d → ℝ} (h : Admissible f) :
    Integrable f (uniformCube d) := by
  obtain ⟨hm,C,hC⟩ := h
  exact (integrable_const C).mono' hm.aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Icc).mono fun _ hx => hC _ hx)

theorem rescale_maps (hq : 1 < q) (j : Fin d → Fin q) :
    MapsTo (rescale j) (cube d) (cube d) := by
  intro x hx
  constructor
  · intro k
    have hk : 0 ≤ x k := hx.1 k
    change 0 ≤ ((j k).val+x k) / (q:ℝ)
    positivity
  · intro k
    have hk : x k ≤ 1 := hx.2 k
    have hj : ((j k).val:ℝ)+1 ≤ q := by exact_mod_cast (j k).isLt
    exact (div_le_one (by positivity : 0 < (q:ℝ))).mpr ((add_le_add_right hk _).trans hj)

theorem Admissible.rescaled {f : Point d → ℝ} (h : Admissible f)
    (hq : 1 < q) (j : Fin d → Fin q) : Admissible (f ∘ rescale j) := by
  obtain ⟨hm,C,hC⟩ := h
  exact ⟨hm.comp (box_transport hq j).measurable,C,
    fun x hx => hC _ (rescale_maps hq j hx)⟩

theorem coding_mem (e : ι ≃ (Fin d → Fin q)) (hq : 1 < q) (x : Address ι) : coding e x ∈ cube d :=
  ⟨fun i => (coding_range e hq x i).1,fun i => (coding_range e hq x i).2⟩

variable (e : ι ≃ (Fin d → Fin q)) (hq : 1 < q)
    (g : ι ≃ (Fin d' → Fin r)) (hr : 1 < r)
    [MeasurableSpace ι] [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace (Equiv.Perm ι)] [DiscreteTopology (Equiv.Perm ι)]

theorem form_step {f : Point d → ℝ} {h : Point d' → ℝ} (hf : Admissible f)
    (hh : Admissible h) (t : PermTree ι) :
    form e hq g hr f h t = (Fintype.card ι : ℝ)⁻¹ * ∑ i,
      form e hq g hr (f ∘ rescale (e i)) (h ∘ rescale (g (t [] i))) (Tree.child t i) := by
  obtain ⟨C,hC⟩ := hf.2
  obtain ⟨D,hD⟩ := hh.2
  let F := fun x => h (coding g (route t x)) * f (coding e x)
  have hm : Measurable F :=
    (hh.1.comp ((continuous_coding g hr).measurable.comp
      (continuous_route_fixed t).measurable)).mul (hf.1.comp (continuous_coding e hq).measurable)
  have hb (x : Address ι) : ‖F x‖ ≤ D*C := by
    unfold F
    rw [norm_mul]
    have ht := hD _ (coding_mem g hr (route t x))
    exact mul_le_mul ht (hC _ (coding_mem e hq x)) (norm_nonneg _) ((norm_nonneg _).trans ht)
  unfold form
  rw [pairing_integral e hq g hr t hf.1 hh.1]
  refine (integral_cons_bounded hm hb).trans (congrArg ((Fintype.card ι : ℝ)⁻¹ * ·) ?_)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pairing_integral e hq g hr _ (hf.rescaled hq _).1 (hh.rescaled hr _).1]
  simp only [F,route_cons,coding_cons e hq,coding_cons g hr,Function.comp_apply]

end Grid
end
end AHT.Common.Pairing
