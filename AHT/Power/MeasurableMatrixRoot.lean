import AHT.Power.MeasurableMatrix

/-!
# Positive square roots and inverse roots as Borel maps

An orthonormal basis transports the finite dimensional matrix functional
calculus to real operators. Uniqueness on the positive cone makes squaring
a measurable embedding by Lusin–Souslin. Its inverse is measurable even
at rank changes. Only the inverse root is set to zero on a singular
positive operator.
-/

namespace AHT.Power.MatrixOps
noncomputable section
open MeasureTheory ContinuousLinearMap Covariance
open scoped RealInnerProductSpace MatrixOrder

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace Ω]

private abbrev basis (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] := (stdOrthonormalBasis ℝ E).toBasis

private def coord (T : E →L[ℝ] E) :=
  LinearMap.toMatrix (basis E) (basis E) T.toLinearMap

private theorem coord_pos (T : E →L[ℝ] E) : 0 ≤ coord T ↔ T.IsPositive := by
  rw [Matrix.nonneg_iff_posSemidef,coord,
    LinearMap.posSemidef_toMatrix_iff (stdOrthonormalBasis ℝ E),isPositive_toLinearMap_iff]

private theorem coord_inj : Function.Injective (coord (E := E)) := by
  intro A B h
  exact ContinuousLinearMap.coe_injective ((LinearMap.toMatrix (basis E) (basis E)).injective h)

private theorem coord_comp (A B : E →L[ℝ] E) : coord (A.comp B) = coord A * coord B :=
  LinearMap.toMatrix_comp (basis E) (basis E) (basis E) A.toLinearMap B.toLinearMap

/-- The principal positive square root, with zero outside the positive cone. -/
def root (T : E →L[ℝ] E) : E →L[ℝ] E :=
  (Matrix.toLin (basis E) (basis E) (CFC.sqrt (coord T))).toContinuousLinearMap

private theorem coord_root (T : E →L[ℝ] E) : coord (root T) = CFC.sqrt (coord T) :=
  LinearMap.toMatrix_toLin (basis E) (basis E) _

theorem root_positive (T : E →L[ℝ] E) : (root T).IsPositive := by
  rw [← coord_pos,coord_root]
  exact CFC.sqrt_nonneg _

theorem root_adjoint (T : E →L[ℝ] E) : adjoint (root T) = root T :=
  isSelfAdjoint_iff'.mp (root_positive T).isSelfAdjoint

theorem root_square {T : E →L[ℝ] E} (h : T.IsPositive) :
    (root T).comp (root T) = T := by
  apply coord_inj
  rw [coord_comp,coord_root,CFC.sqrt_mul_sqrt_self _ ((coord_pos _).mpr h)]

theorem root_unique {T A : E →L[ℝ] E} (hA : A.IsPositive) (hs : A.comp A = T) :
    root T = A := by
  apply coord_inj
  rw [coord_root]
  exact CFC.sqrt_unique ((coord_comp A A).symm.trans (congrArg coord hs)) ((coord_pos _).mpr hA)

theorem root_zero {T : E →L[ℝ] E} (h : ¬ T.IsPositive) : root T = 0 := by
  apply coord_inj
  rw [coord_root,CFC.sqrt_of_not_nonneg (mt (coord_pos T).mp h)]
  simp [coord]

theorem root_injective {T : E →L[ℝ] E} (h : T.IsPositive) :
    Function.Injective (root T) ↔ Function.Injective T := by
  constructor
  · intro hi
    have he : Function.Injective ((root T).comp (root T)) := hi.comp hi
    rwa [root_square h] at he
  · intro hi x y he
    apply hi
    rw [← root_square h,comp_apply,comp_apply,he]

theorem inverse_root_zero {T : E →L[ℝ] E} (h : T.IsPositive) (hi : ¬Function.Injective T) :
    Ring.inverse (root T) = 0 :=
  inverse_zero (mt (root_injective h).mp hi)

theorem positive_closed : IsClosed {T : E →L[ℝ] E | T.IsPositive} := by
  simp only [isPositive_iff',isSelfAdjoint_iff',Set.setOf_and,Set.setOf_forall]
  refine (isClosed_eq adjoint.continuous continuous_id).inter (isClosed_iInter fun x => ?_)
  exact isClosed_le continuous_const ((continuous_id.clm_apply continuous_const).inner
    continuous_const)

theorem measurable_positive {A : Ω → E →L[ℝ] E} (hA : Measurable A) :
    MeasurableSet {z | (A z).IsPositive} := hA positive_closed.measurableSet

private theorem root_meas : Measurable (root (E := E)) := by
  classical
  let C := {T : E →L[ℝ] E | T.IsPositive}
  letI : PolishSpace C := positive_closed.polishSpace
  let sq (T : C) := T.val.comp T.val
  have he : MeasurableEmbedding sq := by
    have hm : Measurable sq := measurable_comp measurable_subtype_coe measurable_subtype_coe
    refine hm.measurableEmbedding ?_
    intro A B h
    exact Subtype.ext ((root_unique A.property h).symm.trans (root_unique B.property rfl))
  let g (T : E →L[ℝ] E) : C := ⟨root T,root_positive T⟩
  have hsq : sq ∘ g = fun T => if T.IsPositive then T else 0 := by
    funext T
    change (root T).comp (root T) = _
    by_cases ht : T.IsPositive
    · rw [root_square ht,if_pos ht]
    · rw [root_zero ht,if_neg ht]
      ext x
      simp
  have hm : Measurable g := by
    apply he.measurable_comp_iff.mp
    rw [hsq]
    exact Measurable.ite positive_closed.measurableSet measurable_id measurable_const
  exact measurable_subtype_coe.comp hm

theorem measurable_root {A : Ω → E →L[ℝ] E} (hA : Measurable A) :
    Measurable fun z => root (A z) :=
  root_meas.comp hA

theorem measurable_inverse_root {A : Ω → E →L[ℝ] E} (hA : Measurable A) :
    Measurable fun z => Ring.inverse (root (A z)) :=
  measurable_inverse (measurable_root hA)

/-- A pre-existing choice of square roots has the same measurability,
since the positive square root is unique. -/
theorem measurable_root_of_square {A B : Ω → E →L[ℝ] E} (hA : Measurable A)
    (hb : ∀ z, (B z).IsPositive) (he : ∀ z, (B z).comp (B z) = A z) :
    Measurable B := by
  have ht : (fun z => root (A z)) = B := funext fun z => root_unique (hb z) (he z)
  exact ht ▸ measurable_root hA

theorem inverse_root_adjoint (T : E →L[ℝ] E) :
    adjoint (Ring.inverse (root T)) = Ring.inverse (root T) := by
  change star (Ring.inverse (root T)) = _
  rw [← Ring.inverse_star,(root_positive T).isSelfAdjoint.star_eq]

theorem inverse_root_positive (T : E →L[ℝ] E) : (Ring.inverse (root T)).IsPositive := by
  by_cases hi : Function.Injective (root T)
  · refine (isPositive_iff' _).mpr ⟨isSelfAdjoint_iff'.mpr (inverse_root_adjoint T),fun x => ?_⟩
    have hp := (root_positive T).inner_nonneg_right (Ring.inverse (root T) x)
    rw [apply_inverse hi x] at hp
    exact hp
  · rw [inverse_zero hi]
    exact isPositive_zero

theorem inverse_root_square {T : E →L[ℝ] E} (h : T.IsPositive) :
    (Ring.inverse (root T)).comp (Ring.inverse (root T)) = Ring.inverse T := by
  by_cases hi : Function.Injective T
  · have hie := (root_injective h).mpr hi
    ext x
    apply hi
    rw [apply_inverse hi, comp_apply]
    have ht := DFunLike.congr_fun (root_square h) (Ring.inverse (root T) (Ring.inverse (root T) x))
    rw [comp_apply, apply_inverse hie,apply_inverse hie] at ht
    exact ht.symm
  · rw [inverse_root_zero h hi, inverse_zero hi]
    ext x
    simp

/-- One concrete factor for each sample Gram matrix, including singular
samples. -/
def gramFactor (T : E →L[ℝ] E) (h : T.IsPositive) : SampleFactor T where
  L := root T
  N := Ring.inverse (root T)
  gram := by rw [root_adjoint,root_square h]
  inverse := fun hi => inverse_apply hi

end
end AHT.Power.MatrixOps
