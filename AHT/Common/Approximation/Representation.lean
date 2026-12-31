import AHT.Common.Approximation.Split

/-! Restriction of Bessel spaces as L² equivalence classes. The
spectrum need not be in L¹, so the estimates apply below d/2 too. -/
open FourierTransform MeasureTheory Real AHT.LowerBound AHT.LowerBound.Bump
open AHT.Common.Support AHT.Common.Spline AHT.Examples FourierSpace
open scoped RealInnerProductSpace
noncomputable section

namespace AHT.Common.Approximation
variable {d : ℕ} {F G : Coeff d} {f g : CubeL2 d} {R s p : ℝ}

def reflect (d : ℕ) :=
  (coordinates d).symm.toHomeomorph.trans (Homeomorph.neg (Euclidean d))

theorem preserving (d : ℕ) : MeasurePreserving (reflect d) volume volume :=
  (Measure.measurePreserving_neg volume).comp (PiLp.volume_preserving_toLp (Fin d))

theorem transfer {P : Euclidean d → Prop} (h : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ x ∂uniformCube d, P (reflect d x) :=
  ae_restrict_of_ae ((preserving d).quasiMeasurePreserving.ae h)

def Represents (F : Coeff d) (f : CubeL2 d) :=
  ∀ᵐ x ∂uniformCube d, f x = ((𝓕 F : Coeff d) (reflect d x)).re

theorem Represents.sub (hf : Represents F f) (hg : Represents G g) :
    Represents (F-G) (f-g) := by
  have he : (𝓕 (F-G) : Coeff d) = (𝓕 F : Coeff d) - (𝓕 G : Coeff d) := by
    rw [sub_eq_add_neg,FourierAdd.fourier_add,FourierTransform.fourier_neg,sub_eq_add_neg]
  unfold Represents
  rw [he]
  filter_upwards [hf,hg,Lp.coeFn_sub f g,transfer (Lp.coeFn_sub
    (𝓕 F : Coeff d) (𝓕 G : Coeff d))] with x hx hy hl hr
  rw [hl,Pi.sub_apply,hx,hy,hr,Pi.sub_apply,Complex.sub_re]

theorem Represents.bound (hf : Represents F f) : ‖f‖ ≤ ‖F‖ := by
  let G := (𝓕 F : Coeff d)
  have hi := (memLp_two_iff_integrable_sq_norm
    (Lp.memLp G).aestronglyMeasurable).mp (Lp.memLp G)
  have hj := ((preserving d).integrable_comp hi.aestronglyMeasurable).mpr hi
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  calc
    _ = ∫ x, ‖f x‖ ^ 2 ∂uniformCube d := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]; simp only [real_inner_self_eq_norm_sq]
    _ ≤ ∫ x, ‖G (reflect d x)‖ ^ 2 ∂uniformCube d := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) hj.restrict
      filter_upwards [hf] with x hx
      rw [hx,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) _
    _ ≤ ∫ x, ‖G (reflect d x)‖ ^ 2 :=
      setIntegral_le_integral hj (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    _ = ‖F‖ ^ 2 := by
      rw [(preserving d).integral_comp (reflect d).measurableEmbedding (fun x => ‖G x‖^2),
        integral_L2]
      exact congrArg (· ^ 2) (Lp.norm_fourier_eq F)

theorem represents_of_L1 {H : Euclidean d → ℂ} (h : Integrable H) (h₂ : MemLp H 2)
    (hf : ⇑f =ᵐ[uniformCube d] fromFreq H) : Represents (h₂.toLp H) f := by
  filter_upwards [hf,transfer (fourier_agree h h₂)] with x hx hg
  rw [hx,← hg]; rfl

theorem signal_rep {H : Euclidean d → ℂ} (h : Integrable H) (h₂ : MemLp H 2) :
    Represents (h₂.toLp H) (signal H h) :=
  represents_of_L1 h h₂ (embed_ae _ (sample H h))

theorem represents_cube (hp : (d:ℝ) < 2*p) {e : CubeSpace hp}
    (hf : ⇑f =ᵐ[uniformCube d] onCube hp e) :
    Represents ((Spectrum.raw_sq hp e.val).toLp _) f := by
  apply represents_of_L1 (Spectrum.raw_integrable hp e.val)
  filter_upwards [hf,ae_restrict_mem (μ := volume) (show MeasurableSet (cube d)
    from measurableSet_Icc)] with x hx hc
  rw [hx,onCube,eval_eq,Set.indicator_of_mem hc]
  rfl

theorem norm_zero (F : Coeff d) : sobolev 0 F = ‖F‖ := by
  rw [sobolev_zero,integral_L2,Real.sqrt_sq (norm_nonneg _)]

theorem high_bound (hR : 0 < R) (hs : 0 ≤ s) (hf : Represents F f)
    (hI : Integrable (Fourier.energy s F)) :
    ‖f - signal _ (finite_band R (Lp.memLp F))‖ ≤ R^(-s) * sobolev s F := by
  have h₂ : MemLp (low R F) 2 := (Lp.memLp F).indicator measurableSet_closedBall
  have hl := signal_rep (finite_band R (Lp.memLp F)) h₂
  apply (hf.sub hl).bound.trans
  have hb : ∀ᵐ x ∂volume,
      ‖(F - h₂.toLp _) x‖^2 ≤ (R ^ (-s))^2 * Fourier.energy s F x := by
    filter_upwards [Lp.coeFn_sub F (h₂.toLp _),h₂.coeFn_toLp] with x hx hy
    have he := congrFun (split R F) x
    rw [Pi.add_apply] at he
    rw [hx,Pi.sub_apply,hy,show F x - low R F x = high R F x by rw [← he]; abel]
    exact high_weight hR hs x
  have hu := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
    (hI.const_mul ((R ^ (-s))^2)) hb
  rw [integral_const_mul,integral_L2] at hu
  have h := Real.sqrt_le_sqrt hu
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)] at h
  exact h

end AHT.Common.Approximation
