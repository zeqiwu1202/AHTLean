import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Constructions.Pi

/-! Integration over continuous and discrete covariates in Appendix C. -/
noncomputable section
open MeasureTheory Set
namespace AHT.Regularization

variable {d : ℕ}

/-- Restore the original order of the discrete and continuous coordinates. -/
def joinCoordinates (discrete : Finset (Fin d)) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin d => ℝ) (fun j => j ∈ discrete)).symm

/-- Counting measure on the discrete tuples and Lebesgue measure on the remaining coordinates. -/
def mixedVolume (discrete : Finset (Fin d)) : Measure (Fin d → ℝ) :=
  (Measure.count.prod volume).map (joinCoordinates discrete)

/-- Each discrete tuple contributes the volume of its own continuous section. -/
theorem mixedVolume_apply (discrete : Finset (Fin d)) {X : Set (Fin d → ℝ)}
    (hX : MeasurableSet X) :
    mixedVolume discrete X =
      ∑' u, volume {v | joinCoordinates discrete (u, v) ∈ X} := by
  rw [mixedVolume, Measure.map_apply (joinCoordinates discrete).measurable hX,
    Measure.prod_apply ((joinCoordinates discrete).measurable hX), lintegral_count]
  rfl

theorem mixedVolume_empty :
    mixedVolume (∅ : Finset (Fin d)) = volume := by
  letI : IsEmpty {j : Fin d // j ∈ (∅ : Finset (Fin d))} := ⟨fun j => Finset.notMem_empty j.val j.property⟩
  have he : (Measure.count : Measure ({j : Fin d // j ∈ (∅ : Finset (Fin d))} → ℝ)) =
      volume := by
    rw [Measure.volume_pi_eq_dirac 0]
    ext s hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
    · simp
    have h : s = {x} := Set.eq_singleton_iff_unique_mem.mpr
      ⟨hx,fun _ _ => Subsingleton.elim _ _⟩
    rw [Measure.dirac_apply_of_mem (show 0 ∈ s from (Subsingleton.elim x 0) ▸ hx),h,
      Measure.count_singleton]
  rw [mixedVolume,he]
  convert! (MeasurePreserving.symm _
    (volume_preserving_piEquivPiSubtypeProd (fun _ : Fin d => ℝ)
      (fun j => j ∈ (∅ : Finset (Fin d))))).map_eq using 1
  congr 4
  exact Subsingleton.elim _ _

theorem mixedVolume_univ :
    mixedVolume (Finset.univ : Finset (Fin d)) = Measure.count := by
  let J := (Finset.univ : Finset (Fin d))
  letI : IsEmpty {j : Fin d // j ∉ J} := ⟨fun j => j.property (Finset.mem_univ _)⟩
  let e := joinCoordinates J
  let f (u : {j : Fin d // j ∈ J} → ℝ) := e (u, 0)
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.fst (e.injective h)
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨⟨u,v⟩,rfl⟩ := e.surjective x
    exact ⟨u,by rw [show v = 0 from Subsingleton.elim _ _]⟩
  ext s h
  have he : e ⁻¹' s = (f ⁻¹' s) ×ˢ (univ : Set ({j : Fin d // j ∉ J} → ℝ)) := by
    ext ⟨u,v⟩
    rw [show v = 0 from Subsingleton.elim _ _]
    simp [f]
  change ((Measure.count.prod volume).map e) s = _
  rw [Measure.map_apply e.measurable h, he, Measure.prod_prod, Measure.volume_pi_eq_dirac 0,
    measure_univ,mul_one,← Measure.count_injective_image hi, Set.image_preimage_eq s hs]

/-- With a binary transit indicator, the volume is the sum of the two section volumes. -/
theorem mixedVolume_binary (j : Fin d) {X : Set (Fin d → ℝ)} (hX : MeasurableSet X)
    (hb : ∀ x ∈ X, x j = 0 ∨ x j = 1) :
    mixedVolume {j} X =
      volume {v | joinCoordinates {j} (0,v) ∈ X} +
      volume {v | joinCoordinates {j} (1,v) ∈ X} := by
  classical
  let J : Finset (Fin d) := {j}
  let i : {k : Fin d // k ∈ J} := ⟨j,Finset.mem_singleton_self j⟩
  have eq (u : {k : Fin d // k ∈ J} → ℝ) (a : ℝ) (h : u i = a) : u = fun _ => a := by
    funext k
    rw [show k = i from Subtype.ext (Finset.mem_singleton.mp k.property)]
    exact h
  have ne : (0 : {k : Fin d // k ∈ J} → ℝ) ≠ 1 :=
    fun h => zero_ne_one (congrFun h i)
  rw [mixedVolume_apply _ hX,tsum_eq_sum (s := {0,1})]
  · rw [Finset.sum_pair ne]
  · intro u hu
    have he : {v | joinCoordinates J (u,v) ∈ X} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun v hv => hu ?_
      have h : joinCoordinates J (u,v) j = u i := by
        simp only [joinCoordinates,MeasurableEquiv.piEquivPiSubtypeProd_symm_apply,
          dif_pos (show j ∈ J from Finset.mem_singleton_self j)]
        rfl
      have ht := hb _ hv
      rw [h] at ht
      exact Finset.mem_insert.mpr (ht.imp (eq u 0) (fun h' => Finset.mem_singleton.mpr (eq u 1 h')))
    exact he ▸ measure_empty

end AHT.Regularization
