import AHT.Covariance.Pair
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Observable finite dimensional operators

The Borel instances for continuous linear maps are scoped to
`AHT.Power.MatrixOps`. Inversion is the ordinary inverse on units and
zero elsewhere. No rank assumption is used in the measurability results.
-/

namespace AHT.Power.MatrixOps
noncomputable section
open MeasureTheory ContinuousLinearMap Spectral Covariance

variable {E F G Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [MeasurableSpace Ω]

scoped instance clmMeas : MeasurableSpace (E →L[ℝ] F) := borel _
scoped instance clmBorel : BorelSpace (E →L[ℝ] F) := ⟨rfl⟩

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem measurable_comp {A : Ω → F →L[ℝ] G} {B : Ω → E →L[ℝ] F}
    (hA : Measurable A) (hB : Measurable B) : Measurable fun z => (A z).comp (B z) := by
  have hc : Continuous (fun x : (F →L[ℝ] G) × (E →L[ℝ] F) => x.1.comp x.2) :=
    continuous_fst.clm_comp continuous_snd
  exact hc.measurable.comp (hA.prodMk hB)

omit [FiniteDimensional ℝ F] in
theorem measurable_apply [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {A : Ω → E →L[ℝ] F} {x : Ω → E} (hA : Measurable A) (hx : Measurable x) :
    Measurable fun z => A z (x z) := by
  have hc : Continuous (fun p : (E →L[ℝ] F) × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hc.measurable.comp (hA.prodMk hx)

theorem measurable_adjoint {A : Ω → E →L[ℝ] F} (hA : Measurable A) :
    Measurable fun z => adjoint (A z) :=
  adjoint.continuous.measurable.comp hA

theorem measurable_empirical {X : Ω → E} {Y : Ω → F}
    (hx : StronglyMeasurable X) (hy : StronglyMeasurable Y) {n : ℕ} :
    Measurable (empirical X Y (n := n)) := by
  unfold empirical
  exact measurable_const.smul (Finset.measurable_sum _ fun i _ =>
    (outer_meas hx hy).measurable.comp (measurable_pi_apply i))

omit [FiniteDimensional ℝ F] in
theorem continuous_minStretch : Continuous (minStretch : (E →L[ℝ] F) → ℝ) := by
  rcases subsingleton_or_nontrivial E with he | he
  · have h : (minStretch : (E →L[ℝ] F) → ℝ) = fun _ => minStretch (0 : E →L[ℝ] F) := by
      funext T
      have ht : T = 0 := by
        ext x
        rw [Subsingleton.elim x 0,map_zero,map_zero]
      rw [ht]
    rw [h]
    exact continuous_const
  have hl : LipschitzWith 1 (minStretch : (E →L[ℝ] F) → ℝ) := by
    refine LipschitzWith.of_dist_le_mul fun A B => ?_
    rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul,abs_le]
    have hb := minStretch_perturb B A
    rw [norm_sub_rev] at hb
    constructor <;> linarith [minStretch_perturb A B]
  exact hl.continuous

omit [FiniteDimensional ℝ F] in
theorem measurable_minStretch {A : Ω → E →L[ℝ] F} (hA : Measurable A) :
    Measurable fun z => minStretch (A z) :=
  continuous_minStretch.measurable.comp hA

theorem isUnit_iff_injective {A : E →L[ℝ] E} : IsUnit A ↔ Function.Injective A := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  exact ⟨fun h => h.1,fun h => ⟨h,(LinearMap.injective_iff_surjective (f := A.toLinearMap)).mp h⟩⟩

theorem inverse_apply {A : E →L[ℝ] E} (h : Function.Injective A) (x : E) :
    Ring.inverse A (A x) = x :=
  DFunLike.congr_fun (Ring.inverse_mul_cancel A (isUnit_iff_injective.mpr h)) x

theorem apply_inverse {A : E →L[ℝ] E} (h : Function.Injective A) (x : E) :
    A (Ring.inverse A x) = x :=
  DFunLike.congr_fun (Ring.mul_inverse_cancel A (isUnit_iff_injective.mpr h)) x

theorem inverse_zero {A : E →L[ℝ] E} (h : ¬ Function.Injective A) : Ring.inverse A = 0 :=
  Ring.inverse_non_unit _ (mt isUnit_iff_injective.mp h)

theorem measurable_injective {A : Ω → E →L[ℝ] E} (hA : Measurable A) :
    MeasurableSet {z | Function.Injective (A z)} := by
  simp_rw [← isUnit_iff_injective]
  exact hA Units.isOpen.measurableSet

theorem measurable_inverse {A : Ω → E →L[ℝ] E} (hA : Measurable A) :
    Measurable fun z => Ring.inverse (A z) := by
  classical
  let s := {T : E →L[ℝ] E | IsUnit T}
  have hs : ContinuousOn Ring.inverse s := by
    rintro _ ⟨u,rfl⟩
    exact (NormedRing.inverse_continuousAt u).continuousWithinAt
  have h : Measurable (s.piecewise Ring.inverse (fun _ => 0)) :=
    hs.measurable_piecewise continuousOn_const Units.isOpen.measurableSet
  have he : s.piecewise Ring.inverse (fun _ => 0) = Ring.inverse := by
    funext T
    by_cases ht : T ∈ s
    · rw [Set.piecewise_eq_of_mem _ _ _ ht]
    · rw [Set.piecewise_eq_of_notMem _ _ _ ht]
      exact (Ring.inverse_non_unit T ht).symm
  rw [he] at h
  exact h.comp hA

end
end AHT.Power.MatrixOps
