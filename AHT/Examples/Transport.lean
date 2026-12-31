import AHT.Examples.Separation
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.GroupTheory.GroupAction.Basic

/-! # Disjoint images for permutation symmetry and the single-index model -/

open MeasureTheory Finset Filter
noncomputable section
namespace AHT.Examples

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {φ v : X → ℝ}
  {D B : Set X} {T : X → X} {δ : ℝ}

theorem separated_image (hm : MeasurableSet B) (hB : B ⊆ D) (hT : T '' B ⊆ D)
    (hd : Disjoint B (T '' B)) (hμ : MeasurePreserving T μ μ) (he : MeasurableEmbedding T)
    (hs : ∀ x ∈ B, φ (T x) = φ x) (hz : ∀ x ∉ B, v x = 0)
    (hn : (∫ x in B, |v x| ∂μ) = 1) (hv : IntegrableOn v B μ) (hp : 0 < δ)
    (hi : IntegrableOn (fun x => |φ x - δ * v x|) D μ) :
    δ ≤ ∫ x in D, |φ x - δ * v x| ∂μ := by
  let f := fun x => |φ x - δ * v x|
  have hiB : IntegrableOn f B μ := hi.mono_set hB
  have hiT : IntegrableOn f (T '' B) μ := hi.mono_set hT
  have hit : IntegrableOn (fun x => f (T x)) B μ :=
    ((hμ.restrict_image_emb he B).integrable_comp hiT.aestronglyMeasurable).mpr hiT
  have hl : (∫ x in B, δ * |v x| ∂μ) ≤ ∫ x in B, f x + f (T x) ∂μ := by
    refine integral_mono_ae (hv.abs.const_mul _) (hiB.add hit) ?_
    filter_upwards [ae_restrict_mem hm] with x hx
    have hx' : T x ∉ B := fun h => Set.disjoint_left.mp hd h ⟨x,hx,rfl⟩
    change δ * |v x| ≤ _ + _
    simp only [f,hs x hx,hz _ hx',mul_zero,sub_zero]
    rw [show δ * |v x| = |δ * v x| by rw [abs_mul,abs_of_pos hp]]
    have ha := abs_sub_abs_le_abs_sub (δ * v x) (φ x)
    rw [abs_sub_comm] at ha
    linarith
  rw [integral_const_mul, hn, mul_one, integral_add hiB hit,
    ← hμ.setIntegral_image_emb he f B, ← setIntegral_union hd (he.measurableSet_image' hm)
      hiB hiT] at hl
  exact hl.trans (setIntegral_mono_set hi (.of_forall fun _ => abs_nonneg _)
    (.of_forall fun _ hx => Set.union_subset hB hT hx))

section Symmetry
variable {G : Type*} [Group G] [Fintype G] [MulAction G X]

def symmetrize (G : Type*) [Group G] [Fintype G] [MulAction G X] (g : X → ℝ) (x : X) :=
  ∑ a : G, g (a⁻¹ • x)

omit [MeasurableSpace X] in
theorem invariant (g : X → ℝ) (a : G) (x : X) :
    symmetrize G g (a • x) = symmetrize G g x := by
  unfold symmetrize
  refine Fintype.sum_equiv (Equiv.mulLeft a⁻¹) _ _ ?_
  intro b
  simp [mul_smul]

omit [MeasurableSpace X] in
theorem symmetrize_local {g : X → ℝ} {U : Set X} (hs : ∀ x ∉ U, g x = 0)
    (hd : ∀ (a : G), a ≠ 1 → Disjoint U ((a • ·) '' U))
    {x : X} (hx : x ∈ U) : symmetrize G g x = g x := by
  classical
  unfold symmetrize
  rw [sum_eq_single (1 : G)]
  · simp
  · intro a _ ha
    exact hs _ (fun ht => Set.disjoint_left.mp (hd a ha) hx ⟨_,ht,smul_inv_smul _ _⟩)
  · simp

omit [MeasurableSpace X] in
theorem symmetrize_off {g : X → ℝ} {U : Set X} (hs : ∀ x ∉ U, g x = 0)
    (hd : ∀ a : G, Disjoint D ((a • ·) '' U)) {x : X} (hx : x ∈ D) :
    symmetrize G g x = 0 := by
  exact sum_eq_zero fun a _ => hs _ (fun ht =>
    Set.disjoint_left.mp (hd a) hx ⟨_,ht,smul_inv_smul _ _⟩)

end Symmetry
end AHT.Examples
