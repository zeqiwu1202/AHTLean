import AHT.Common.Support.Extend
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! Transport a coupling on the two cubes back to the observed supports.
Basis functions are zero on the exceptional sets without changing any
Gram or cross moment. -/
noncomputable section
open MeasureTheory Filter Function
namespace AHT.Common.Support.Iso

variable {X Y U V : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace U] [MeasurableSpace V] {μ : Measure X} {ν : Measure Y}
    {a : Measure U} {b : Measure V} (S : Iso μ a) (T : Iso ν b)
    {ρ : Measure (U × V)} {g h : U → ℝ} {f : V → ℝ}

theorem mean (hg : Measurable g) :
    ∫ x, S.pull g x ∂μ = ∫ y, g y ∂a := by
  rw [integral_congr_ae (S.pull_ae g)]
  exact (integral_map S.forward.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans
    (by rw [S.forward.map_eq])

theorem gram (hg : Measurable g) (hh : Measurable h) :
    ∫ x, S.pull g x * S.pull h x ∂μ = ∫ y, g y * h y ∂a := by
  refine Eq.trans (integral_congr_ae ?_) (S.mean (hg.mul hh))
  filter_upwards [S.pull_ae g,S.pull_ae h,S.pull_ae (fun y => g y * h y)] with x hx hy hz
  rw [hx,hy,hz]
  rfl

theorem pull_bound {B : ℝ} (hB : 0 ≤ B) (hg : ∀ u, |g u| ≤ B) (x : X) :
    |S.pull g x| ≤ B := by
  by_cases hx : x ∈ S.good
  · rw [pull,Set.indicator_of_mem hx]
    exact hg _
  rw [S.pull_zero g hx,abs_zero]
  exact hB

def coupling (ρ : Measure (U × V)) := ρ.map (Prod.map S.invFun T.invFun)

theorem back (ρ : Measure (U × V)) :
    MeasurePreserving (Prod.map S.invFun T.invFun) ρ (S.coupling T ρ) :=
  ⟨S.backward.measurable.prodMap T.backward.measurable,rfl⟩

instance [IsProbabilityMeasure ρ] : IsProbabilityMeasure (S.coupling T ρ) :=
  Measure.isProbabilityMeasure_map (S.back T ρ).measurable.aemeasurable

theorem fst (ha : ρ.map Prod.fst = a) : (S.coupling T ρ).map Prod.fst = μ := by
  rw [coupling,Measure.map_map measurable_fst (S.back T ρ).measurable]
  change ρ.map (S.invFun ∘ Prod.fst) = _
  rw [← Measure.map_map S.backward.measurable measurable_fst,ha,S.backward.map_eq]

theorem snd (hb : ρ.map Prod.snd = b) : (S.coupling T ρ).map Prod.snd = ν := by
  rw [coupling,Measure.map_map measurable_snd (S.back T ρ).measurable]
  change ρ.map (T.invFun ∘ Prod.snd) = _
  rw [← Measure.map_map T.backward.measurable measurable_snd,hb,T.backward.map_eq]

theorem joint (ha : ρ.map Prod.fst = a) (hb : ρ.map Prod.snd = b) :
    MeasurePreserving (Prod.map S.toFun T.toFun) (S.coupling T ρ) ρ := by
  have hs : MeasurePreserving Prod.fst ρ a := ⟨measurable_fst,ha⟩
  have ht : MeasurePreserving Prod.snd ρ b := ⟨measurable_snd,hb⟩
  have hm := S.forward.measurable.prodMap T.forward.measurable
  refine ⟨hm,?_⟩
  rw [coupling,Measure.map_map hm (S.back T ρ).measurable]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [hs.quasiMeasurePreserving.ae S.right,
    ht.quasiMeasurePreserving.ae T.right] with z hz hy
  exact Prod.ext hz hy

theorem cross (ha : ρ.map Prod.fst = a) (hb : ρ.map Prod.snd = b)
    (hg : Measurable g) (hf : Measurable f) :
    ∫ z, S.pull g z.1 * T.pull f z.2 ∂S.coupling T ρ = ∫ z, g z.1 * f z.2 ∂ρ := by
  have hs : MeasurePreserving Prod.fst (S.coupling T ρ) μ := ⟨measurable_fst,S.fst T ha⟩
  have ht : MeasurePreserving Prod.snd (S.coupling T ρ) ν := ⟨measurable_snd,S.snd T hb⟩
  have h := S.joint T ha hb
  have hm : Measurable (fun z : U × V => g z.1 * f z.2) :=
    (hg.comp measurable_fst).mul (hf.comp measurable_snd)
  refine (integral_congr_ae ?_).trans
    ((integral_map h.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans ?_)
  · filter_upwards [hs.quasiMeasurePreserving.ae_eq (S.pull_ae g),
      ht.quasiMeasurePreserving.ae_eq (T.pull_ae f)] with z hz hy
    exact congrArg₂ (· * ·) hz hy
  rw [h.map_eq]

end AHT.Common.Support.Iso
