import AHT.Common.Support.Binary
import AHT.Common.Support.Box

/-! The structural and instrument changes of coordinates used in
Proposition A.1. P either flattens the two structural blocks or is the
identity for the instruments. -/
noncomputable section
open MeasureTheory Set Filter Function AHT.LowerBound AHT.LowerBound.Bump
namespace AHT.Common.Support
variable {d : ℕ} {X : Type*} [MeasureSpace X] {Ω : Set X}
    {P : X ≃ᵐ Point d} {R S : Box d}

def cube (d : ℕ) : Set (Point d) := Icc 0 1

def uniformCube (d : ℕ) := volume.restrict (cube d)

theorem volume_cube (d : ℕ) : volume (cube d) = 1 := by
  simp [cube,Real.volume_Icc_pi]

instance (d : ℕ) : IsProbabilityMeasure (uniformCube d) :=
  ⟨by rw [uniformCube,Measure.restrict_apply_univ,volume_cube]⟩

structure Chart (Ω : Set X) (P : X ≃ᵐ Point d) (R S : Box d)
    extends Iso (Uniform.law volume Ω) (uniformCube d) where
  forward_on : EqOn toFun (R.change S ∘ P) (P ⁻¹' R.region)
  backward_on : EqOn invFun (P.symm ∘ S.change R) S.region

namespace Chart

theorem mass (hP : MeasurePreserving P volume volume) (hr : P ⁻¹' R.region ⊆ Ω) :
    Uniform.law volume Ω (P ⁻¹' R.region) = (volume Ω)⁻¹ * volume R.region := by
  rw [Uniform.law,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply
    (hP.measurable R.opened.measurableSet),inter_eq_self_of_subset_left hr,
    hP.measure_preimage R.opened.measurableSet.nullMeasurableSet]

theorem scale (h : volume S.region = (volume Ω)⁻¹ * volume R.region) :
    (volume Ω)⁻¹ * R.jacobian S = 1 := by
  have he := (R.transport S).measure_preimage S.opened.measurableSet.nullMeasurableSet
  rw [Box.preimage,Measure.smul_apply,smul_eq_mul] at he
  apply (ENNReal.mul_left_inj S.measure_pos.ne' S.measure_lt.ne).mp
  rw [mul_assoc,← he,one_mul,h]

theorem affine (hP : MeasurePreserving P volume volume)
    (h : volume S.region = (volume Ω)⁻¹ * volume R.region) :
    MeasurePreserving (R.change S ∘ P)
      ((volume Ω)⁻¹ • volume.restrict (P ⁻¹' R.region)) (volume.restrict S.region) := by
  have ht := (R.transport S).restrict_preimage S.opened.measurableSet
  rw [Box.preimage,Measure.restrict_smul] at ht
  have ha := (ht.comp (hP.restrict_preimage R.opened.measurableSet)).smul_measure (volume Ω)⁻¹
  rwa [smul_smul,scale h,one_smul] at ha

def patch (hP : MeasurePreserving P volume volume) (hr : P ⁻¹' R.region ⊆ Ω)
    (hs : S.region ⊆ cube d) (h : volume S.region = (volume Ω)⁻¹ * volume R.region) :
    Iso ((Uniform.law volume Ω).restrict (P ⁻¹' R.region)) ((uniformCube d).restrict S.region) :=
  let F := P.trans (R.change S)
  have ha : MeasurePreserving F ((Uniform.law volume Ω).restrict (P ⁻¹' R.region))
      ((uniformCube d).restrict S.region) := by
    rw [Uniform.law,Measure.restrict_smul,Measure.restrict_restrict_of_subset hr,
      uniformCube,Measure.restrict_restrict_of_subset hs]
    exact affine hP h
  ⟨F,F.symm,ha,MeasurePreserving.symm F ha,Eventually.of_forall F.symm_apply_apply,
    Eventually.of_forall F.apply_symm_apply⟩

theorem general [Nonempty X] [NoAtoms (volume : Measure X)]
    (hd : 0 < d) (hP : MeasurePreserving P volume volume) (hΩ : 0 < volume.real Ω)
    (hr : P ⁻¹' R.region ⊆ Ω) (ht : volume R.region < volume Ω) :
    ∃ S : Box d, volume S.region = Uniform.law volume Ω (P ⁻¹' R.region) ∧
      Icc S.a S.b ⊆ (Box.unit d).region ∧ (∃ r, ∀ i, S.b i - S.a i = r) ∧
      Nonempty (Chart Ω P R S) := by
  haveI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  haveI := Uniform.probability hΩ
  haveI : NoAtoms (Uniform.law volume Ω) := Iso.atomless_scale _
  haveI : NoAtoms (uniformCube d) := by unfold uniformCube; infer_instance
  have ha := ENNReal.toReal_pos_iff.mp hΩ
  have hq : 0 < (volume Ω)⁻¹ * volume R.region :=
    ENNReal.mul_pos_iff.mpr ⟨ENNReal.inv_pos.mpr ha.2.ne,R.measure_pos⟩
  have hl : (volume Ω)⁻¹ * volume R.region < 1 := by
    rw [mul_comm,← div_eq_mul_inv]
    rw [ENNReal.div_lt_iff (.inl ha.1.ne') (.inl ha.2.ne),one_mul]
    exact ht
  obtain ⟨S,hS,hi,hc⟩ := Box.interior_exists hd hq hl
  have hs : S.region ⊆ cube d := (S.sub.trans hi).trans (Box.unit d).sub
  let A := patch hP hr hs hS
  obtain ⟨T,hf,hb⟩ := Iso.extend (P.measurable R.opened.measurableSet)
    S.opened.measurableSet A ((Binary.embedding hd).comp P.measurableEmbedding)
    (Binary.embedding hd)
  exact ⟨S,hS.trans (mass hP hr).symm,hi,hc,⟨T,hf,hb⟩⟩

def rectangle (hP : MeasurePreserving P volume volume)
    (hΩ : Ω = P ⁻¹' R.region) : Chart Ω P R (Box.unit d) :=
  let S := Box.unit d
  let F := P.trans (R.change S)
  have ha : MeasurePreserving F (Uniform.law volume Ω) (uniformCube d) := by
    have h : volume S.region = (volume Ω)⁻¹ * volume R.region := by
      rw [Box.unit_volume,hΩ,hP.measure_preimage R.opened.measurableSet.nullMeasurableSet,
        ENNReal.inv_mul_cancel R.measure_pos.ne' R.measure_lt.ne]
    have ht := affine hP h
    rw [← hΩ,S.same_law] at ht
    exact ht
  ⟨⟨F,F.symm,ha,MeasurePreserving.symm F ha,Eventually.of_forall F.symm_apply_apply,
    Eventually.of_forall F.apply_symm_apply⟩,fun _ _ => rfl,fun _ _ => rfl⟩

end Chart
end AHT.Common.Support
