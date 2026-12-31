import AHT.Common.Support.Box
import AHT.Examples.Box.Pull
import AHT.LowerBound.InstrumentSobolev

/-! Sobolev control after the affine change of instrument coordinates.
The diagonal map acts on frequencies and translation contributes a phase of modulus one. -/
noncomputable section
open MeasureTheory Finset AHT.LowerBound AHT.LowerBound.Bump
open scoped ContDiff
namespace AHT.Common.Support.Box
variable {d J : ℕ} {f : Point d → ℝ} (R S : Box d)

def slope := (R.linear S).toContinuousLinearEquiv.toContinuousLinearMap

theorem smooth : ContDiff ℝ ∞ (R.change S) :=
  contDiff_const.add ((R.slope S).contDiff.comp (contDiff_id.sub contDiff_const))

def homeo : Point d ≃ₜ Point d where
  toEquiv := (R.change S).toEquiv
  continuous_toFun := (R.smooth S).continuous
  continuous_invFun := (S.smooth R).continuous

theorem compact (hc : HasCompactSupport f) :
    HasCompactSupport (f ∘ R.change S) :=
  hc.comp_homeomorph (R.homeo S)

theorem derivative (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : Point d) :
    derivativeSize k (f ∘ R.change S) x ≤
      derivativeSize k f (R.change S x) * ‖R.slope S‖^k := by
  let g := fun y => f (S.a+y)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  have he : f ∘ R.change S = fun y => (g ∘ R.slope S) (y-R.a) := rfl
  rw [derivativeSize,he,iteratedFDeriv_comp_sub (f := g ∘ R.slope S),
    (R.slope S).iteratedFDeriv_comp_right (contDiff_infty.mp hg k) _ le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  unfold g
  rw [iteratedFDeriv_comp_add_left,prod_const,card_univ,Fintype.card_fin]
  rfl

def factor (k : ℕ) := (R.jacobian S).toReal * (‖R.slope S‖^k)^2

theorem factor_nonneg (k : ℕ) : 0 ≤ R.factor S k :=
  mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

theorem change_energy (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (k : ℕ) :
    energy k (f ∘ R.change S) ≤ R.factor S k * energy k f := by
  let g := fun x => derivativeSize k f x ^ 2
  let t := (‖R.slope S‖^k)^2
  have ht : R.jacobian S ≠ ⊤ := ENNReal.ofReal_ne_top
  have hu : Integrable (g ∘ R.change S) volume :=
    (R.transport S).integrable_comp_of_integrable ((derivative_integrable hf hc k).smul_measure ht)
  refine (integral_mono (derivative_integrable (hf.comp (R.smooth S)) (R.compact S hc) k)
    (hu.mul_const t) ?_).trans_eq ?_
  · intro x
    exact (pow_le_pow_left₀ (norm_nonneg _) (R.derivative S hf k x) 2).trans_eq (mul_pow _ _ _)
  rw [integral_mul_const]
  change (∫ x, g (R.change S x)) * t = _
  rw [(R.transport S).integral_comp (R.change S).measurableEmbedding g,
    integral_smul_measure,smul_eq_mul,factor]
  unfold g t energy
  ring

def sides : Examples.Box.Sides d where
  z := S.a - R.linear S R.a
  a i := (S.b i-S.a i)/(R.b i-R.a i)
  pos i := div_pos (sub_pos.mpr (S.lt i)) (sub_pos.mpr (R.lt i))

theorem change_eq : ⇑(R.change S) = Examples.Box.fromCube (R.sides S) := by
  funext x i
  change S.a i + (S.b i-S.a i)/(R.b i-R.a i)*(x i-R.a i) =
    S.a i - (S.b i-S.a i)/(R.b i-R.a i)*R.a i + (S.b i-S.a i)/(R.b i-R.a i)*x i
  ring

def fourierFactor (p : ℝ) :=
  √(Examples.Box.jac (Examples.Box.diagonal (R.sides S)) *
    Examples.Box.factor (Examples.Box.diagonal (R.sides S)) p)

theorem change_fourier {p : ℝ} (hd : 0 < d) (hp : 0 ≤ p)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    fourierNorm p (f ∘ R.change S) ≤ R.fourierFactor S p * fourierNorm p f := by
  rw [R.change_eq]
  exact Examples.Box.pull_norm (R.sides S) hd hp hf hc

end AHT.Common.Support.Box
