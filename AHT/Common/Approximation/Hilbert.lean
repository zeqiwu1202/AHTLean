import AHT.Common.Approximation.Rates

/-! The Hilbert scale on the cube. Dyadic annuli are indexed by the
integer j with 4^j ≤ 1 + ‖ξ‖² < 4^(j+1). Restriction norms take
the infimum over all full-space representatives. -/
open FourierTransform MeasureTheory Real AHT.LowerBound AHT.LowerBound.Bump
open AHT.Common.Support AHT.Examples FourierSpace
noncomputable section
namespace AHT.Common.Approximation
variable {d : ℕ} {s : ℝ} {F : Coeff d} {f : CubeL2 d}

def shell (x : Euclidean d) := (4:ℝ) ^ Nat.log 4 ⌊1 + ‖x‖^2⌋₊

theorem shell_bounds (x : Euclidean d) :
    shell x ≤ 1 + ‖x‖^2 ∧ 1 + ‖x‖^2 ≤ 4 * shell x := by
  have h : 0 ≤ 1 + ‖x‖^2 := by positivity
  have hn : 0 < ⌊1 + ‖x‖^2⌋₊ := Nat.floor_pos.mpr (by linarith [sq_nonneg ‖x‖])
  constructor
  · exact le_trans (by unfold shell; exact_mod_cast Nat.pow_log_le_self 4 hn.ne') (Nat.floor_le h)
  · have ha := (Nat.floor_lt h).mp (Nat.lt_pow_succ_log_self (b := 4) (by norm_num) _)
    rw [pow_succ (4:ℕ),mul_comm _ (4:ℕ)] at ha
    unfold shell
    exact_mod_cast ha.le

def dyadicEnergy (s : ℝ) (F : Coeff d) (x : Euclidean d) :=
  (shell x)^s * ‖F x‖^2

def hilbertNorm (s : ℝ) (F : Coeff d) := √(∫ x, dyadicEnergy s F x)

def restrictionNorm (s : ℝ) (f : CubeL2 d) :=
  sInf {a : ℝ | ∃ G : Coeff d, Represents G f ∧ Integrable (dyadicEnergy s G) ∧
    hilbertNorm s G = a}

theorem energy_le_bessel (hs : 0 ≤ s) (F : Coeff d) (x : Euclidean d) :
    dyadicEnergy s F x ≤ Fourier.energy s F x :=
  mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by unfold shell; positivity)
    (shell_bounds x).1 hs) (sq_nonneg _)

theorem bessel_le (hs : 0 ≤ s) (F : Coeff d) (x : Euclidean d) :
    Fourier.energy s F x ≤ 4^s * dyadicEnergy s F x := by
  have h := Real.rpow_le_rpow (by positivity) (shell_bounds x).2 hs
  rw [Real.mul_rpow (by norm_num) (by unfold shell; positivity)] at h
  rw [dyadicEnergy,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem to_dyadic (hs : 0 ≤ s) (hi : Integrable (Fourier.energy s F)) :
    Integrable (dyadicEnergy s F) ∧ hilbertNorm s F ≤ sobolev s F := by
  have hm : Measurable (shell (d := d)) :=
    (measurable_of_countable (fun n : ℕ => (4:ℝ) ^ Nat.log 4 n)).comp
      (show Measurable (fun x : Euclidean d => 1 + ‖x‖^2) by fun_prop).nat_floor
  have hd : Integrable (dyadicEnergy s F) :=
    hi.mono_nonneg ((hm.pow_const s).aestronglyMeasurable.mul
      ((Lp.memLp F).aestronglyMeasurable.norm.pow 2))
      (.of_forall fun x => by unfold dyadicEnergy shell; positivity)
      (.of_forall (energy_le_bessel hs F))
  exact ⟨hd,sqrt_le_sqrt (integral_mono hd hi (energy_le_bessel hs F))⟩

theorem to_bessel (hs : 0 ≤ s) (hi : Integrable (dyadicEnergy s F)) :
    Integrable (Fourier.energy s F) ∧ sobolev s F ≤ √(4^s) * hilbertNorm s F := by
  have hm : Measurable (fun x : Euclidean d => (1 + ‖x‖ ^ 2) ^ s) := by fun_prop
  have hu := hi.const_mul (4^s)
  have hb : Integrable (Fourier.energy s F) :=
    hu.mono_nonneg (hm.aestronglyMeasurable.mul ((Lp.memLp F).aestronglyMeasurable.norm.pow 2))
      (.of_forall (energy_nn s F)) (.of_forall (bessel_le hs F))
  have h := sqrt_le_sqrt (integral_mono hb hu (bessel_le hs F))
  rw [integral_const_mul,Real.sqrt_mul (by positivity)] at h
  exact ⟨hb,h⟩

theorem restriction_le (hr : Represents F f) (hi : Integrable (dyadicEnergy s F)) :
    restrictionNorm s f ≤ hilbertNorm s F := by
  refine csInf_le ⟨0,?_⟩ ⟨F,hr,hi,rfl⟩
  rintro _ ⟨G,_,_,rfl⟩
  exact sqrt_nonneg _

theorem zero_extension (f : CubeL2 d) :
    ∃ G : Coeff d, Represents G f ∧ ‖G‖ = ‖f‖ := by
  let g := (cube d).indicator (fun x => (f x : ℂ))
  have hc : MeasurableSet (cube d) := measurableSet_Icc
  have hg : MemLp g 2 volume := (memLp_indicator_iff_restrict hc).mpr (Lp.memLp f).ofReal
  let e := (reflect d).toMeasurableEquiv
  have hp := MeasurePreserving.symm e (preserving d)
  have ht := hg.comp_measurePreserving hp
  let H := ht.toLp _
  refine ⟨𝓕⁻ H,?_,?_⟩
  · rw [Represents,fourier_fourierInv_eq]
    filter_upwards [transfer ht.coeFn_toLp,show ∀ᵐ x ∂uniformCube d, x ∈ cube d from
      ae_restrict_mem hc] with x hx h
    change H (e x) = g (e.symm (e x)) at hx
    change f x = (H (e x)).re
    rw [hx,e.symm_apply_apply,show g x = (f x : ℂ) from Set.indicator_of_mem h _,Complex.ofReal_re]
  · rw [← Lp.norm_fourier_eq (𝓕⁻ H),fourier_fourierInv_eq,Lp.norm_def,Lp.norm_def]
    congr 1
    rw [eLpNorm_congr_ae ht.coeFn_toLp,eLpNorm_comp_measurePreserving hg.aestronglyMeasurable hp]
    unfold g
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hc]
    exact eLpNorm_congr_norm_ae (.of_forall fun x => Complex.norm_real _)

theorem hilbert_zero (F : Coeff d) : hilbertNorm 0 F = ‖F‖ := by
  rw [← norm_zero F]
  simp [hilbertNorm,sobolev,dyadicEnergy,Fourier.energy]

theorem dyadic_zero (F : Coeff d) : Integrable (dyadicEnergy 0 F) := by
  unfold dyadicEnergy
  simpa only [Real.rpow_zero,one_mul] using
    (memLp_two_iff_integrable_sq_norm (Lp.memLp F).aestronglyMeasurable).mp (Lp.memLp F)

theorem restriction_zero (f : CubeL2 d) : restrictionNorm 0 f = ‖f‖ := by
  obtain ⟨G,hg,he⟩ := zero_extension f
  refine le_antisymm ((restriction_le hg (dyadic_zero G)).trans_eq ((hilbert_zero G).trans he))
    (le_csInf ⟨_,G,hg,dyadic_zero G,rfl⟩ ?_)
  rintro _ ⟨F,hf,_,rfl⟩
  rw [hilbert_zero]
  exact hf.bound

end AHT.Common.Approximation
