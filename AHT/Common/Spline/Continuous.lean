import AHT.Common.Spline.Knots
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Polynomial.Basic

/-! Continuous representatives in L² on a compact set. -/
noncomputable section
open MeasureTheory Set Module
open scoped RealInnerProductSpace
namespace AHT.Common.Spline
variable {κ j q n m : ℕ}

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [T2Space E] {μ : Measure E} [IsFiniteMeasureOnCompacts μ]
    {U : Set E} (h : IsCompact U)

theorem square (f : C(E,ℝ)) (h : IsCompact U) :
    MemLp f 2 (μ.restrict U) :=
  (memLp_two_iff_integrable_sq f.continuous.aestronglyMeasurable).mpr
    (ContinuousOn.integrableOn_compact h (f.continuous.pow 2).continuousOn)

def embed (μ : Measure E) [IsFiniteMeasureOnCompacts μ] (h : IsCompact U) :
    C(E,ℝ) →ₗ[ℝ] Lp ℝ 2 (μ.restrict U) where
  toFun f := (square f h).toLp f
  map_add' f g := MemLp.toLp_add (square f h) (square g h)
  map_smul' c f := MemLp.toLp_const_smul c (square f h)

theorem embed_ae (f : C(E,ℝ)) : ⇑(embed μ h f) =ᵐ[μ.restrict U] f :=
  MemLp.coeFn_toLp (square f h)

theorem embed_eq (f g : C(E,ℝ)) (he : EqOn f g U) : embed μ h f = embed μ h g :=
  MemLp.toLp_congr (square f h) (square g h) (he.aeEq_restrict h.measurableSet)

theorem embed_agree [μ.IsOpenPosMeasure] (hu : U ⊆ closure (interior U)) {f g : C(E,ℝ)}
    (he : embed μ h f = embed μ h g) : EqOn f g U := by
  refine Measure.eqOn_of_ae_eq (μ := μ) ?_ f.continuous.continuousOn g.continuous.continuousOn hu
  exact (embed_ae h f).symm.trans (by rw [he]; exact embed_ae _ _)

abbrev unitLaw : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)
abbrev UnitSpace := Lp ℝ 2 unitLaw
abbrev rep : C(ℝ,ℝ) →ₗ[ℝ] UnitSpace := embed volume isCompact_Icc

theorem rep_agree {f g : C(ℝ,ℝ)} (he : rep f = rep g) : EqOn f g (Icc (0:ℝ) 1) :=
  embed_agree isCompact_Icc (by rw [interior_Icc,closure_Ioo (by norm_num : (0:ℝ) ≠ 1)]) he

def power (i : ℕ) : C(ℝ,ℝ) := ⟨fun x => x^i,continuous_id.pow _⟩

def trunc (κ : ℕ) (a : ℝ) : C(ℝ,ℝ) :=
  ⟨fun x => (max (x-a) 0)^κ,((continuous_id.sub continuous_const).max continuous_const).pow _⟩

theorem trunc_left [NeZero κ] {x a : ℝ} (h : x ≤ a) : trunc κ a x = 0 := by
  change max (x-a) 0 ^ κ = _
  rw [max_eq_right (sub_nonpos.mpr h),zero_pow (NeZero.ne _)]

theorem trunc_right {x a : ℝ} (h : a ≤ x) : trunc κ a x = (x-a)^κ := by
  change max (x-a) 0 ^ κ = _
  rw [max_eq_left (sub_nonneg.mpr h)]

def raw (κ i : ℕ) : C(ℝ,ℝ) :=
  if i ≤ κ then power i else trunc κ (knot (i-κ))

def basis (κ i : ℕ) := rep (raw κ i)

end AHT.Common.Spline
