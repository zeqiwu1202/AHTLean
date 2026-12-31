import AHT.Common.Support.Extend
import AHT.LowerBound.Coordinates

/-! The affine change of coordinates between two rectangles.
It multiplies volume by one scalar, independent of the test set. -/
noncomputable section
open MeasureTheory Set Filter Function AHT.LowerBound AHT.LowerBound.Bump
namespace AHT.Common.Support
variable {d : ℕ}

structure Box (d : ℕ) where
  a : Point d
  b : Point d
  lt : ∀ i, a i < b i

namespace Box
variable (R S : Box d)

def region := univ.pi (fun i => Ioo (R.a i) (R.b i))

theorem opened : IsOpen R.region := isOpen_set_pi (finite_univ) (fun _ _ => isOpen_Ioo)

theorem nonempty : R.region.Nonempty :=
  ⟨fun i => (R.a i + R.b i)/2,fun i _ => by
    rw [mem_Ioo]; constructor <;> linarith [R.lt i]⟩

theorem volume_eq : volume R.region = volume (Icc R.a R.b) :=
  Real.volume_pi_Ioo.trans Real.volume_Icc_pi.symm

theorem measure_pos : 0 < volume R.region := R.opened.measure_pos volume R.nonempty

theorem measure_lt : volume R.region < ⊤ := by
  rw [R.volume_eq]
  exact isCompact_Icc.measure_lt_top

theorem sub : R.region ⊆ Icc R.a R.b :=
  fun _ hx => ⟨fun i => (hx i trivial).1.le,fun i => (hx i trivial).2.le⟩

def linear : Point d ≃ₗ[ℝ] Point d where
  toFun x i := (S.b i - S.a i) / (R.b i - R.a i) * x i
  invFun y i := (R.b i - R.a i) / (S.b i - S.a i) * y i
  left_inv x := by
    funext i
    have h := sub_pos.mpr (R.lt i)
    have k := sub_pos.mpr (S.lt i)
    field_simp
  right_inv y := by
    funext i
    have h := sub_pos.mpr (R.lt i)
    have k := sub_pos.mpr (S.lt i)
    field_simp
  map_add' x y := by funext i; simp [mul_add]
  map_smul' c x := by funext i; simp [mul_left_comm]

def change : Point d ≃ᵐ Point d where
  toFun x := S.a + R.linear S (x-R.a)
  invFun y := R.a + S.linear R (y-S.a)
  left_inv x := by
    change _ + (R.linear S).symm _ = _
    simp
  right_inv y := by
    change _ + (S.linear R).symm _ = _
    simp
  measurable_toFun := (continuous_const.add
    ((R.linear S).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))).measurable
  measurable_invFun := (continuous_const.add
    ((S.linear R).continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))).measurable

theorem change_apply (x : Point d) (i : Fin d) :
    R.change S x i = S.a i + (S.b i-S.a i)/(R.b i-R.a i)*(x i-R.a i) := rfl

theorem change_symm : (R.change S).symm = S.change R := rfl

theorem maps : MapsTo (R.change S) R.region S.region := by
  intro x hx i _
  have h := sub_pos.mpr (R.lt i)
  have g := sub_pos.mpr (S.lt i)
  have hz := div_pos g h
  have hi := hx i trivial
  rw [mem_Ioo,change_apply]
  refine ⟨lt_add_of_pos_right _ (mul_pos hz (sub_pos.mpr hi.1)),?_⟩
  have he := mul_lt_mul_of_pos_left (sub_lt_sub_right hi.2 (R.a i)) hz
  rw [div_mul_cancel₀ _ h.ne'] at he
  linarith

theorem preimage : R.change S ⁻¹' S.region = R.region := by
  ext x
  refine ⟨fun h => ?_,fun h => R.maps S h⟩
  have he := S.maps R (show R.change S x ∈ S.region from h)
  rwa [← change_symm,MeasurableEquiv.symm_apply_apply] at he

def jacobian := ENNReal.ofReal |(LinearMap.det (R.linear S).toLinearMap)⁻¹|

theorem transport : MeasurePreserving (R.change S) volume (R.jacobian S • volume) := by
  have hn : LinearMap.det (R.linear S).toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hm : MeasurePreserving (R.linear S) volume (R.jacobian S • volume) :=
    ⟨(R.linear S).continuous_of_finiteDimensional.measurable,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn⟩
  exact ((measurePreserving_add_left volume S.a).smul_measure (R.jacobian S)).comp
    (hm.comp (measurePreserving_sub_right volume R.a))

theorem boundary_zero : volume (Icc R.a R.b \ R.region) = 0 := by
  rw [measure_diff R.sub R.opened.measurableSet.nullMeasurableSet R.measure_lt.ne,
    R.volume_eq,tsub_self]

theorem same_law : volume.restrict R.region = volume.restrict (Icc R.a R.b) := by
  apply Measure.restrict_congr_set
  have h : ∀ᵐ x ∂volume, x ∉ Icc R.a R.b \ R.region :=
    ae_iff.mpr (by simp only [not_not]; exact R.boundary_zero)
  filter_upwards [h] with x hx
  exact propext ⟨fun h => R.sub h,fun h => by by_contra hn; exact hx ⟨h,hn⟩⟩

def unit (d : ℕ) : Box d := ⟨0,1,fun _ => zero_lt_one⟩

theorem unit_volume (d : ℕ) : volume (unit d).region = 1 := by
  rw [volume_eq]
  simp [unit,Real.volume_Icc_pi]

theorem interior_exists (hd : 0 < d) {q : ENNReal} (hq : 0 < q) (hl : q < 1) :
    ∃ S : Box d, volume S.region = q ∧ Icc S.a S.b ⊆ (unit d).region ∧
      ∃ r, ∀ i, S.b i - S.a i = r := by
  have hq' : 0 < q.toReal := ENNReal.toReal_pos hq.ne' (hl.trans ENNReal.one_lt_top).ne
  have ht : q.toReal < 1 := by
    simpa using (ENNReal.toReal_lt_toReal (hl.trans ENNReal.one_lt_top).ne
      ENNReal.one_ne_top).mpr hl
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  let s := q.toReal ^ ((d:ℝ)⁻¹)
  have hs := Real.rpow_lt_one hq'.le ht (inv_pos.mpr hd')
  have hp : 0 < s := by unfold s; positivity
  let S : Box d := ⟨fun _ => (1-s)/2,fun _ => (1+s)/2,fun _ => by linarith⟩
  have he (i : Fin d) : S.b i - S.a i = s := by simp only [S]; ring
  refine ⟨S,?_,?_,s,he⟩
  · rw [volume_eq,Real.volume_Icc_pi]
    simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      ← ENNReal.ofReal_pow hp.le,s,Real.rpow_inv_natCast_pow hq'.le hd.ne',
      ENNReal.ofReal_toReal (hl.trans ENNReal.one_lt_top).ne]
  intro x hx i _
  change 0 < x i ∧ x i < 1
  change s < 1 at hs
  have h₁ : (1-s)/2 ≤ x i := hx.1 i
  have h₂ : x i ≤ (1+s)/2 := hx.2 i
  constructor <;> linarith

end Box
end AHT.Common.Support
