import AHT.Consequences.Compression
import AHT.Consequences.Secant

/-! # The weighted conditional expectation as a map between marginal L² spaces -/

namespace AHT.Consequences
noncomputable section
open MeasureTheory Filter

variable {X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {μ : Measure Z} {ρ : Measure X} {ξ : Measure W} {x : Z → X} {w : Z → W}

structure Weight (X W : Type*) [MeasurableSpace X] [MeasurableSpace W] where
  val : X × W → ℝ
  measurable : Measurable val
  bound : ℝ
  bounded : ∀ p, ‖val p‖ ≤ bound

namespace Weight

variable (q : Weight X W) (hx : MeasurePreserving x μ ρ) (hw : MeasurePreserving w μ ξ)

def product (u : Lp ℝ 2 ρ) (z : Z) := q.val (x z,w z) * u (x z)

include hx hw in
theorem product_mem (u : Lp ℝ 2 ρ) : MemLp (q.product (x := x) (w := w) u) 2 μ := by
  have hm := (Lp.memLp u).comp_measurePreserving hx
  refine MemLp.of_le_mul (c := q.bound) hm
    (((q.measurable.comp (hx.measurable.prodMk hw.measurable)).aestronglyMeasurable).mul
      hm.aestronglyMeasurable) (.of_forall fun z => ?_)
  rw [product,norm_mul]
  exact mul_le_mul_of_nonneg_right (q.bounded _) (norm_nonneg _)

def productLinear : Lp ℝ 2 ρ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun u := (q.product_mem hx hw u).toLp _
  map_add' u v := by
    apply Lp.ext
    refine (q.product_mem hx hw (u+v)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
    refine EventuallyEq.trans ?_ (EventuallyEq.add (q.product_mem hx hw u).coeFn_toLp
      (q.product_mem hx hw v).coeFn_toLp).symm
    filter_upwards [hx.quasiMeasurePreserving.ae (Lp.coeFn_add u v)] with z hz
    simp only [product,Pi.add_apply,hz,mul_add]
  map_smul' a u := by
    apply Lp.ext
    refine (q.product_mem hx hw (a • u)).coeFn_toLp.trans ?_
    refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
    filter_upwards [hx.quasiMeasurePreserving.ae (Lp.coeFn_smul a u),
      (q.product_mem hx hw u).coeFn_toLp] with z hz he
    simp [product,hz,he,mul_left_comm]

theorem product_bound (u : Lp ℝ 2 ρ) : ‖q.productLinear hx hw u‖ ≤ q.bound * ‖u‖ := by
  rw [← Lp.norm_compMeasurePreserving u hx]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(q.product_mem hx hw u).coeFn_toLp,Lp.coeFn_compMeasurePreserving u hx]
    with z hz he
  change ‖(q.product_mem hx hw u).toLp _ z‖ ≤ _
  rw [hz,he,product,norm_mul]
  exact mul_le_mul_of_nonneg_right (q.bounded _) (norm_nonneg _)

def operator : Lp ℝ 2 ρ →L[ℝ] Lp ℝ 2 ξ :=
  (conditional (MeasurePreserving.id μ) hw).comp
    ((q.productLinear hx hw).mkContinuous q.bound (q.product_bound hx hw))

theorem operator_ae [IsProbabilityMeasure μ] (u : Lp ℝ 2 ρ) :
    (q.operator hx hw u) ∘ w =ᵐ[μ]
      μ[q.product (x := x) (w := w) u | MeasurableSpace.comap w ‹MeasurableSpace W›] := by
  refine (conditional_ae (MeasurePreserving.id μ) hw (q.productLinear hx hw u)).trans ?_
  exact condExp_congr_ae (q.product_mem hx hw u).coeFn_toLp

end Weight

variable {H : Type*} {D : Design H X W Z} {B : ℝ} (F : D.ConditionalDensity μ B)

def secantWeight (h φ : H) : Weight X W where
  val p := F.secant h φ p.1 p.2
  measurable := F.secant_measurable h φ
  bound := B
  bounded p := by
    obtain ⟨h₁,h₂⟩ := F.secant_bounds h φ p.1 p.2
    rwa [Real.norm_eq_abs,abs_of_nonneg h₁]

def secantOperator (h φ : H) :
    Lp ℝ 2 (μ.map D.x) →L[ℝ] Lp ℝ 2 (μ.map D.w) :=
  (secantWeight F h φ).operator ⟨D.x_meas,rfl⟩ ⟨D.w_meas,rfl⟩

theorem secant_pullback [IsProbabilityMeasure μ] {h φ : H} (hh : D.moment μ h = 0)
    (hu : MemLp (D.eval φ - D.eval h) 2 (μ.map D.x)) :
    D.moment μ φ = Lp.compMeasurePreserving D.w
      (show MeasurePreserving D.w μ (μ.map D.w) from ⟨D.w_meas,rfl⟩)
        (secantOperator F h φ (hu.toLp _)) := by
  have hx : MeasurePreserving D.x μ (μ.map D.x) := ⟨D.x_meas,rfl⟩
  have hw : MeasurePreserving D.w μ (μ.map D.w) := ⟨D.w_meas,rfl⟩
  rw [F.secant_identity hh]
  apply Lp.ext
  refine ((F.weighted_mem h φ).condExp (m := D.info)).coeFn_toLp.trans ?_
  refine EventuallyEq.trans ?_ (Lp.coeFn_compMeasurePreserving _ hw).symm
  refine EventuallyEq.trans ?_ ((secantWeight F h φ).operator_ae hx hw (hu.toLp _)).symm
  apply condExp_congr_ae
  filter_upwards [hx.quasiMeasurePreserving.ae hu.coeFn_toLp] with z hz
  exact congrArg ((F.secant h φ (D.x z) (D.w z)) * ·) hz.symm

end
end AHT.Consequences
