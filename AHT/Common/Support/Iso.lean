import AHT.Common.Support.Quantile

/-! Measurable maps inverse almost everywhere. The construction applies
to any atomless finite measures of equal mass on standard Borel spaces.
The maps themselves are total, including on null sets. -/
noncomputable section
open MeasureTheory Set Filter Function unitInterval
namespace AHT.Common.Support

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {ρ : Measure Z}

structure Iso (μ : Measure X) (ν : Measure Y) where
  toFun : X → Y
  invFun : Y → X
  forward : MeasurePreserving toFun μ ν
  backward : MeasurePreserving invFun ν μ
  left : ∀ᵐ x ∂μ, invFun (toFun x) = x
  right : ∀ᵐ y ∂ν, toFun (invFun y) = y

namespace Iso

def symm (A : Iso μ ν) : Iso ν μ :=
  ⟨A.invFun,A.toFun,A.backward,A.forward,A.right,A.left⟩

def trans (A : Iso μ ν) (B : Iso ν ρ) : Iso μ ρ where
  toFun := B.toFun ∘ A.toFun
  invFun := A.invFun ∘ B.invFun
  forward := B.forward.comp A.forward
  backward := A.backward.comp B.backward
  left := by
    filter_upwards [A.left,A.forward.quasiMeasurePreserving.ae B.left] with x hx hy
    simp only [comp_apply,hy,hx]
  right := by
    filter_upwards [B.right,B.backward.quasiMeasurePreserving.ae A.right] with z hz hy
    simp only [comp_apply,hy,hz]

def scale (A : Iso μ ν) (c : ENNReal) : Iso (c • μ) (c • ν) where
  toFun := A.toFun
  invFun := A.invFun
  forward := A.forward.smul_measure c
  backward := A.backward.smul_measure c
  left := (Measure.AbsolutelyContinuous.rfl.smul_left c).ae_le A.left
  right := (Measure.AbsolutelyContinuous.rfl.smul_left c).ae_le A.right

def embedding [Nonempty X] {f : X → Y} (hf : MeasurableEmbedding f)
    (hm : μ.map f = ν) : Iso μ ν where
  toFun := f
  invFun := hf.invFun
  forward := ⟨hf.measurable,hm⟩
  backward := by
    refine ⟨hf.measurable_invFun,?_⟩
    rw [← hm,Measure.map_map hf.measurable_invFun hf.measurable,
      LeftInverse.id hf.leftInverse_invFun,Measure.map_id]
  left := Eventually.of_forall hf.leftInverse_invFun
  right := by
    rw [← hm,hf.ae_map_iff]
    exact Eventually.of_forall (fun x => congrArg f (hf.leftInverse_invFun x))

theorem atomless [NoAtoms μ] {f : X → Y} (hf : MeasurableEmbedding f) :
    NoAtoms (μ.map f) := by
  constructor
  intro y
  rw [hf.map_apply]
  apply Set.Subsingleton.measure_zero
  intro x hx z hz
  exact hf.injective ((show f x = y from hx).trans (show f z = y from hz).symm)

theorem atomless_scale [NoAtoms μ] (c : ENNReal) : NoAtoms (c • μ) :=
  ⟨fun x => by rw [Measure.smul_apply,measure_singleton,smul_zero]⟩

/-- The forward map is the distribution function itself. -/
def cdf (ν : Measure I) [IsProbabilityMeasure ν] (x : I) : I :=
  ⟨Quantile.rank ν x,measureReal_nonneg,measureReal_le_one⟩

theorem cdf_point (ν : Measure I) [IsProbabilityMeasure ν] [NoAtoms ν] (t : I) :
    cdf ν (Quantile.point ν t) = t := by
  apply le_antisymm
  · apply (Quantile.strict ν).le_iff_le.mp
    exact (Quantile.point_le ν _ _).mpr le_rfl
  exact (Quantile.point_le ν _ _).mp le_rfl

def uniform (ν : Measure I) [IsProbabilityMeasure ν] [NoAtoms ν] :
    Iso ν (volume : Measure I) := by
  have hq := Quantile.transport ν
  have hf : Measurable (cdf ν) := Monotone.measurable
    (show Monotone (cdf ν) from fun _ _ h => measureReal_mono (Icc_subset_Icc_right h))
  have he := hq.measurable.measurableEmbedding (Quantile.strict ν).injective
  refine ⟨cdf ν,Quantile.point ν,⟨hf,?_⟩,hq,?_,.of_forall (cdf_point ν)⟩
  · calc
      ν.map (cdf ν) = (volume.map (Quantile.point ν)).map (cdf ν) :=
        congrArg (fun ρ => Measure.map (cdf ν) ρ) hq.map_eq.symm
      _ = _ := by rw [Measure.map_map hf hq.measurable,LeftInverse.id (cdf_point ν),Measure.map_id]
  have ha : ∀ᵐ x ∂volume.map (Quantile.point ν), Quantile.point ν (cdf ν x) = x :=
    he.ae_map_iff.mpr (.of_forall fun t => congrArg (Quantile.point ν) (cdf_point ν t))
  rwa [hq.map_eq] at ha

variable [Nonempty X] [Nonempty Y] {f : X → I} {g : Y → I}

def unit (μ : Measure X) [IsProbabilityMeasure μ] [NoAtoms μ] (he : MeasurableEmbedding f) :
    Iso μ (volume : Measure I) :=
  haveI : NoAtoms (μ.map f) := atomless he
  haveI : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map he.measurable.aemeasurable
  (embedding he rfl).trans (uniform (μ.map f))

theorem exists_of_mass (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [NoAtoms μ]
    [NoAtoms ν] (hf : MeasurableEmbedding f) (hg : MeasurableEmbedding g)
    (h : μ univ = ν univ) : Nonempty (Iso μ ν) := by
  by_cases hz : μ univ = 0
  · have ha : μ = 0 := Measure.measure_univ_eq_zero.mp hz
    have hb : ν = 0 := Measure.measure_univ_eq_zero.mp (h.symm.trans hz)
    rw [ha,hb]
    exact ⟨fun _ => Classical.arbitrary _,fun _ => Classical.arbitrary _,
      ⟨measurable_const,by simp⟩,⟨measurable_const,by simp⟩,by simp,by simp⟩
  let c := μ univ
  have hc : c ≠ ⊤ := measure_ne_top _ _
  haveI : IsProbabilityMeasure (c⁻¹ • μ) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul,ENNReal.inv_mul_cancel hz hc]⟩
  haveI : IsProbabilityMeasure (c⁻¹ • ν) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul,← h,ENNReal.inv_mul_cancel hz hc]⟩
  haveI : NoAtoms (c⁻¹ • μ) := atomless_scale _
  haveI : NoAtoms (c⁻¹ • ν) := atomless_scale _
  have A := ((unit (c⁻¹ • μ) hf).trans (unit (c⁻¹ • ν) hg).symm).scale c
  rw [smul_smul,smul_smul,ENNReal.mul_inv_cancel hz hc,one_smul,one_smul] at A
  exact ⟨A⟩

end Iso
end AHT.Common.Support
