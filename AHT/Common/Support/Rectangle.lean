import AHT.Common.Support.Coordinates

/-! On rectangular supports the support maps can be chosen globally
affine. Open, closed and mixed endpoints give the same probability law. -/
noncomputable section
open MeasureTheory Set Filter AHT.LowerBound AHT.LowerBound.Bump AHT.LowerBound.FourierSpace
namespace AHT.Common.Support

variable {d : ℕ} {X : Type} [MeasureSpace X] {Ω : Set X} {P : X ≃ᵐ Point d}
    {R S : Box d}

structure Rectangular (Ω : Set X) (P : X ≃ᵐ Point d) (R : Box d) : Prop where
  inside : P ⁻¹' R.region ⊆ Ω
  outside : Ω ⊆ P ⁻¹' Icc R.a R.b

namespace Rectangular

theorem same (h : Rectangular Ω P R) (hP : MeasurePreserving P volume volume) :
    Uniform.law volume Ω = Uniform.law volume (P ⁻¹' R.region) := by
  have hzero : ∀ᵐ x ∂(volume : Measure (Point d)), x ∉ Icc R.a R.b \ R.region :=
    ae_iff.mpr (by simp only [not_not]; exact R.boundary_zero)
  have he : Ω =ᵐ[volume] P ⁻¹' R.region := by
    filter_upwards [hP.quasiMeasurePreserving.ae hzero] with x hx
    exact propext ⟨fun hg => by by_contra hn; exact hx ⟨h.outside hg,hn⟩,fun hg => h.inside hg⟩
  rw [Uniform.law,Uniform.law,Measure.restrict_congr_set he,measure_congr he]

def global (h : Rectangular Ω P R) (hP : MeasurePreserving P volume volume) :
    Chart Ω P R (Box.unit d) :=
  let F := P.trans (R.change (Box.unit d))
  have hm : MeasurePreserving F (Uniform.law volume Ω) (uniformCube d) := by
    rw [h.same hP]
    exact (Chart.rectangle hP (R := R) rfl).forward
  ⟨⟨F,F.symm,hm,MeasurePreserving.symm F hm,Eventually.of_forall F.symm_apply_apply,
    Eventually.of_forall F.apply_symm_apply⟩,fun _ _ => rfl,fun _ _ => rfl⟩

end Rectangular

namespace Box
variable (R S A : Box d)

def image : Box d where
  a := R.change S A.a
  b := R.change S A.b
  lt i := by
    rw [change_apply,change_apply]
    exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right (A.lt i) _)
      (div_pos (sub_pos.mpr (S.lt i)) (sub_pos.mpr (R.lt i)))) _

theorem image_change : A.change (R.image S A) = R.change S := by
  ext x i
  simp only [change_apply,image]
  have ha := sub_pos.mpr (A.lt i)
  have hr := sub_pos.mpr (R.lt i)
  field_simp
  ring

theorem image_inside (ha : A.a ∈ R.region) (hb : A.b ∈ R.region) :
    Icc (R.image S A).a (R.image S A).b ⊆ S.region := by
  intro x hx i _
  exact ⟨((R.maps S ha) i trivial).1.trans_le (hx.1 i),
    (hx.2 i).trans_lt ((R.maps S hb) i trivial).2⟩

def inset : Box d where
  a i := (2*A.a i + A.b i)/3
  b i := (A.a i + 2*A.b i)/3
  lt i := by linarith [A.lt i]

theorem inset_inside : Icc A.inset.a A.inset.b ⊆ A.region := by
  intro x hx i _
  have hl : (2*A.a i + A.b i)/3 ≤ x i := hx.1 i
  have hu : x i ≤ (A.a i + 2*A.b i)/3 := hx.2 i
  rw [mem_Ioo]
  constructor <;> linarith [A.lt i]

theorem open_inside (h : A.region ⊆ Icc R.a R.b) : A.region ⊆ R.region := by
  have hi := A.opened.subset_interior_iff.mpr h
  rw [← pi_univ_Icc,interior_pi_set (finite_univ)] at hi
  simpa [region,interior_Icc] using hi

end Box

def Rectangular.subchart (h : Rectangular Ω P R) (hP : MeasurePreserving P volume volume)
    (A : Box d) : Chart Ω P A (R.image (Box.unit d) A) where
  toIso := (h.global hP).toIso
  forward_on x _ := by rw [Box.image_change]; rfl
  backward_on x _ := by rw [← Box.change_symm,Box.image_change]; rfl

end AHT.Common.Support
