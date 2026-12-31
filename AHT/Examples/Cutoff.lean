import AHT.Examples.LowEvaluation
import Mathlib.Analysis.Convolution

/-! Multiplication by a smooth cutoff in the Fourier representation of a Sobolev ball. -/
noncomputable section
open MeasureTheory Real AHT.LowerBound SchwartzMap FourierTransform
open scoped Convolution ContDiff
namespace AHT.Examples.Spectrum
open Bump FourierSpace
variable {d : ℕ} {p : ℝ} {F : Euclidean d → ℂ} {h : 𝓢(Euclidean d,ℂ)}

private theorem sqrt_lp {g : Euclidean d → ℝ} (hi : Integrable g volume) (hn : ∀ t, 0 ≤ g t) :
    MemLp (fun t => √(g t)) 2 volume := by
  rw [memLp_two_iff_integrable_sq (continuous_sqrt.comp_aestronglyMeasurable
    hi.aestronglyMeasurable)]
  simpa only [sq_sqrt (hn _)] using hi

private theorem weighted_cauchy {m e : Euclidean d → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hm : Integrable m volume) (he : Integrable e volume) (hm' : ∀ t, 0 ≤ m t)
    (he' : ∀ t, 0 ≤ e t) (hb : ∀ t, r * ‖F t‖^2 ≤ m t * e t) :
    r * ‖∫ t, F t‖^2 ≤ (∫ t, m t) * ∫ t, e t := by
  have h := sqrt_lp hm hm'
  have k := sqrt_lp he he'
  have hc := Fourier.cauchy h k (fun _ => sqrt_nonneg _) (fun _ => sqrt_nonneg _)
  simp only [sq_sqrt (hm' _),sq_sqrt (he' _)] at hc
  have hh : √r * ‖∫ t, F t‖ ≤ ∫ t, √(m t) * √(e t) := by
    refine (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (sqrt_nonneg _)).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
      (h.integrable_mul k) (Filter.Eventually.of_forall fun t => ?_)
    change √r * ‖F t‖ ≤ √(m t) * √(e t)
    rw [← sqrt_mul (hm' _),← sqrt_sq (norm_nonneg (F t)),← sqrt_mul hr]
    exact sqrt_le_sqrt (hb t)
  have hu := pow_le_pow_left₀ (by positivity) (hh.trans hc) 2
  rwa [mul_pow,mul_pow,sq_sqrt hr,sq_sqrt (integral_nonneg hm'),sq_sqrt (integral_nonneg he')] at hu

def majorant (p : ℝ) (h : 𝓢(Euclidean d,ℂ)) (t : Euclidean d) :=
  √(2^p * Bump.weight p t) * ‖h t‖

theorem majorant_integrable (p : ℝ) (h : 𝓢(Euclidean d,ℂ)) :
    Integrable (majorant p h) volume := by
  let k := ⌈p/2⌉₊
  have hc : Continuous (Bump.weight p : Euclidean d → ℝ) :=
    (show Continuous (fun t : Euclidean d => (1:ℝ) + ‖t‖^2) by fun_prop).rpow_const
      (fun _ => Or.inl (by positivity))
  have hu := ((h.integrable (μ := volume)).norm.add (h.integrable_pow_mul volume (2*k))).const_mul ((4:ℝ)^k)
  refine hu.mono_nonneg (((continuous_const.mul hc).sqrt.mul h.continuous.norm).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun _ => by unfold majorant; positivity) ?_
  filter_upwards with t
  change √(2^p * Bump.weight p t) * ‖h t‖ ≤ (4:ℝ)^k * (‖h t‖ + ‖t‖^(2*k)*‖h t‖)
  rw [← one_add_mul,← mul_assoc,Bump.weight,← mul_rpow (by norm_num) (by positivity),
    sqrt_eq_rpow,← rpow_mul (by positivity)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖t‖])
    (show p*(1/2) ≤ (k:ℝ) by simpa [k,div_eq_mul_inv] using Nat.le_ceil (p/2))).trans ?_
  rw [rpow_natCast,pow_mul]
  rcases le_total (‖t‖^2) 1 with ht|ht
  · exact (pow_le_pow_left₀ (by positivity) (show 2*(1+‖t‖^2) ≤ 4 by linarith) _).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  · have hh := pow_le_pow_left₀ (by positivity) (show 2*(1+‖t‖^2) ≤ 4*‖t‖^2 by linarith) k
    rw [mul_pow (4:ℝ)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (zero_le_one : (0:ℝ) ≤ 1)) (by positivity))

theorem weighted_product (hp : 0 ≤ p) (h : 𝓢(Euclidean d,ℂ)) (F : Euclidean d → ℂ)
    (x t : Euclidean d) :
    Bump.weight p x * ‖h t * F (x-t)‖^2 ≤
      majorant p h t * (majorant p h t * Fourier.energy p F (x-t)) := by
  have hw : Bump.weight p x ≤ 2^p * Bump.weight p t * Bump.weight p (x-t) := by
    unfold Bump.weight
    rw [← mul_rpow (by norm_num) (by positivity),← mul_rpow (by positivity) (by positivity)]
    apply rpow_le_rpow (by positivity) _ hp
    have hu : ‖x‖ ≤ ‖t‖ + ‖x-t‖ := by simpa only [add_sub_cancel] using norm_add_le t (x-t)
    nlinarith [sq_nonneg (‖t‖-‖x-t‖),mul_nonneg (sq_nonneg ‖t‖) (sq_nonneg ‖x-t‖),
      pow_le_pow_left₀ (norm_nonneg _) hu 2]
  rw [← mul_assoc,← sq,majorant,mul_pow,sq_sqrt (by unfold Bump.weight; positivity)]
  exact (mul_le_mul_of_nonneg_right hw (sq_nonneg _)).trans_eq (by
    rw [norm_mul,Fourier.energy]
    unfold Bump.weight
    ring)

def localized (h : 𝓢(Euclidean d,ℂ)) (F : Euclidean d → ℂ) :=
  (⇑h ⋆[ContinuousLinearMap.mul ℂ ℂ,volume] F)

theorem local_energy (hp : 0 ≤ p) (h : 𝓢(Euclidean d,ℂ)) (hf : Integrable F volume)
    (he : Integrable (Fourier.energy p F) volume) :
    Integrable (Fourier.energy p (localized h F)) volume ∧
      (∫ x, Fourier.energy p (localized h F) x) ≤
        (∫ t, majorant p h t)^2 * ∫ x, Fourier.energy p F x := by
  let m := majorant p h
  let g := Fourier.energy p F
  let a := ∫ t, m t
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hm : Integrable m volume := majorant_integrable p h
  have hm' (t) : 0 ≤ m t := by unfold m majorant; positivity
  have hg (x) : 0 ≤ g x := by unfold g Fourier.energy; positivity
  have hc : Integrable (localized h F) volume :=
    h.integrable.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf
  have hw : Continuous (Bump.weight p : Euclidean d → ℝ) :=
    (show Continuous (fun t : Euclidean d => (1:ℝ) + ‖t‖^2) by fun_prop).rpow_const
      (fun _ => Or.inl (by positivity))
  have hi := (hm.integrable_convolution L he).const_mul a
  have hb : ∀ᵐ x ∂volume, Fourier.energy p (localized h F) x ≤ a * (m ⋆[L,volume] g) x := by
    filter_upwards [(hm.convolution_integrand L he).prod_right_ae] with x hx
    exact weighted_cauchy (F := fun t => h t * F (x-t)) (e := fun t => m t * g (x-t))
      (r := Bump.weight p x) (by unfold Bump.weight; positivity) hm hx hm'
      (fun t => mul_nonneg (hm' t) (hg _)) (weighted_product hp h F x)
  have hu : Integrable (Fourier.energy p (localized h F)) volume :=
    hi.mono_nonneg (hw.aestronglyMeasurable.mul (hc.aestronglyMeasurable.norm.pow 2))
      (Filter.Eventually.of_forall fun _ => by unfold Fourier.energy; positivity) hb
  refine ⟨hu,(integral_mono_ae hu hi hb).trans_eq ?_⟩
  rw [integral_const_mul,integral_convolution _ hm he,sq,mul_assoc]
  rfl

theorem local_integral (h : 𝓢(Euclidean d,ℂ)) (hf : Integrable F volume) (x : Euclidean d) :
    (∫ t, phase t x * localized h F t) =
      (∫ t, phase t x * h t) * ∫ t, phase t x * F t := by
  let L := ContinuousLinearMap.mul ℂ ℂ
  have he := integral_convolution L (phase_integrable x h.integrable) (phase_integrable x hf)
  refine Eq.trans ?_ he
  apply integral_congr_ae
  filter_upwards with t
  rw [localized,convolution_def,convolution_def,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  change phase t x * (h y * F (t-y)) = phase y x * h y * (phase (t-y) x * F (t-y))
  have hh : phase t x = phase y x * phase (t-y) x := by
    rw [phase,phase,phase,← wave_add,← inner_add_left,add_sub_cancel]
  rw [hh]
  ring

theorem cutoff_product (hp : (d:ℝ) < 2*p) (χ : Point d → ℝ)
    (hc : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : Coeff d, ∃ u : Coeff d, ‖u‖ ≤ M * ‖y‖ ∧
      ∀ x : Point d, value hp u x = χ x * value hp y x := by
  let h := 𝓕 (toSchwartz hc hk)
  let M := ∫ t, majorant p h t
  have hm : 0 ≤ M := integral_nonneg fun _ => by unfold majorant; positivity
  have hp' : 0 ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) d]
  refine ⟨M,hm,fun y => ?_⟩
  have hf := raw_integrable hp y
  obtain ⟨hi,he⟩ := local_energy hp' h hf (energy_integrable hp y)
  have hf' : Integrable (localized h (raw hp y)) volume :=
    h.integrable.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) hf
  obtain ⟨u,hu,hn⟩ := encode hp hf'.aestronglyMeasurable hi
  refine ⟨u,le_of_sq_le_sq ?_ (by positivity),fun x => ?_⟩
  · rw [hn,mul_pow]
    rw [energy_norm] at he
    exact he
  rw [inversion,inversion,integral_congr hu,integral,integral,local_integral h hf]
  unfold h
  rw [schwartz_inverse]
  change ((χ x : ℂ) * _).re = _
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

def oscillation (v x : Euclidean d) : ℂ :=
  (cutoff d 2 x.ofLp : ℂ) * (phase v x - 1)

private theorem oscillation_smooth (d : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry (oscillation (d := d))) := by
  have hc : ContDiff ℝ ∞ (fun z : Euclidean d × Euclidean d =>
      ((cutoff d 2 z.2.ofLp : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((cutoff_smooth d 2).comp
      ((coordinates d).contDiff.comp contDiff_snd))
  apply hc.mul
  apply ContDiff.sub _ contDiff_const
  apply ContDiff.cexp
  apply ContDiff.mul _ contDiff_const
  exact Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (ContDiff.inner ℝ contDiff_fst contDiff_snd))

set_option maxHeartbeats 900000 in
private theorem oscillation_derivative (d k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Euclidean d, ‖v‖ ≤ 1 → ∀ x,
      ‖iteratedFDeriv ℝ k (oscillation v) x‖ ≤ C * ‖v‖ := by
  let G := Function.uncurry (oscillation (d := d))
  let L := ContinuousLinearMap.inr ℝ (Euclidean d) (Euclidean d)
  let K := tsupport (fun x : Euclidean d => (cutoff d 2 x.ofLp : ℂ))
  have hK : IsCompact K := ((cutoff_compact d 2).comp_homeomorph (coordinates d).toHomeomorph).comp_left
    (map_zero Complex.ofRealCLM)
  have hG : ContDiff ℝ ∞ G := oscillation_smooth d
  have hd := contDiff_infty.mp hG (k+1)
  have hd' := hd.continuous_iteratedFDeriv'
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0 : Euclidean d) 1).prod hK).exists_bound_of_continuousOn
    hd'.continuousOn
  refine ⟨|C| * ‖L‖^k,by positivity,fun v hv x => ?_⟩
  by_cases hx : x ∈ K
  · have hv' : v ∈ Metric.closedBall (0 : Euclidean d) 1 := by simpa [Metric.mem_closedBall] using hv
    have hdif : Differentiable ℝ (iteratedFDeriv ℝ k G) :=
      hd.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
    have hb := ((convex_closedBall (0 : Euclidean d) 1).prod
      (convex_singleton x)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hdif z) (C := |C|) (fun z hz => by
        rw [norm_fderiv_iteratedFDeriv]
        exact (hC z ⟨hz.1,(Set.mem_singleton_iff.mp hz.2).symm ▸ hx⟩).trans (le_abs_self _))
      (x := (0,x)) (y := (v,x)) ⟨Metric.mem_closedBall_self zero_le_one,rfl⟩ ⟨hv',rfl⟩
    have he (w : Euclidean d) : iteratedFDeriv ℝ k (oscillation w) x =
        (iteratedFDeriv ℝ k G (w,x)).compContinuousLinearMap (fun _ => L) := by
      let g := fun z => G ((w,0) + z)
      have hg : ContDiff ℝ ∞ g := hG.comp (contDiff_const.add contDiff_id)
      have eq : oscillation w = g ∘ L := by
        funext t
        change _ = G (w+0,0+t)
        rw [add_zero,zero_add]
        rfl
      rw [eq,L.iteratedFDeriv_comp_right (contDiff_infty.mp hg k) _ le_rfl]
      unfold g
      rw [iteratedFDeriv_comp_add_left]
      change (iteratedFDeriv ℝ k G (w+0,0+x)).compContinuousLinearMap _ = _
      rw [add_zero,zero_add]
    have hz : oscillation (0 : Euclidean d) = 0 := by
      funext y
      simp [oscillation,phase,wave]
    have hz' := he 0
    rw [hz,iteratedFDeriv_zero,Pi.zero_apply] at hz'
    have hsub : iteratedFDeriv ℝ k (oscillation v) x =
        (iteratedFDeriv ℝ k G (v,x) - iteratedFDeriv ℝ k G (0,x)).compContinuousLinearMap
          (fun _ => L) := by
      have ht : (iteratedFDeriv ℝ k G (v,x) - iteratedFDeriv ℝ k G (0,x)).compContinuousLinearMap
          (fun _ => L) =
          (iteratedFDeriv ℝ k G (v,x)).compContinuousLinearMap (fun _ => L) -
          (iteratedFDeriv ℝ k G (0,x)).compContinuousLinearMap (fun _ => L) := rfl
      rw [ht,← hz',sub_zero,he]
    rw [hsub]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_right_comm]
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,sub_zero,sub_self,norm_zero,max_eq_left (norm_nonneg _)] at hb
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  have hz : iteratedFDeriv ℝ k (oscillation v) x = 0 := by
    by_contra hn
    exact hx (tsupport_mul_subset_left (support_iteratedFDeriv_subset k hn))
  rw [hz,norm_zero]
  positivity

theorem low_derivatives (d : ℕ) (p : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ), 0 < δ → ∀ ξ : Euclidean d, δ * ‖ξ‖ ≤ 1 →
      ∀ k ≤ ⌈p⌉₊, ∀ x, ‖iteratedFDeriv ℝ k (oscillation (δ • ξ)) x‖ ≤ C * (δ * ‖ξ‖) := by
  choose A hA h using oscillation_derivative d
  refine ⟨∑ i ∈ Finset.range (⌈p⌉₊+1), A i,Finset.sum_nonneg fun i _ => hA i,
    fun δ hδ ξ hξ k hk x => ?_⟩
  have he : ‖δ • ξ‖ = δ * ‖ξ‖ := by rw [norm_smul,norm_eq_abs,abs_of_pos hδ]
  rw [← he]
  exact (h k _ (he.trans_le hξ) x).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := A) (fun i _ => hA i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
    (norm_nonneg _))

end AHT.Examples.Spectrum
