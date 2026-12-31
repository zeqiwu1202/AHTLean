import AHT.Power.CanonicalError

/-!
# The two deterministic thresholds after division by the target

The factor nδ²/√J diverges even when the polynomial part of this
normalization cancels. Use this fact for the coarsest level and the
bounded part of the smooth geometric sum.
-/

namespace AHT.Power.Parameters
noncomputable section
open Real Filter Topology

variable {P : Parameters} {J L : ℕ → ℕ} {a : ℝ}

def limitKernel (c C B τ : ℝ) :=
  2*c / (τ*(1-τ)) * (C*√B + √B + C + C^2)

theorem kernel_identity (c C B τ : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    kernelCost c (C*√j+1) B j (normalizer τ j) =
      limitKernel c (C+(√j)⁻¹) B τ := by
  have hp : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j from hj)
  have h : √j ≠ 0 := (sqrt_pos_of_pos hp).ne'
  unfold kernelCost normalizer limitKernel
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

namespace grid

variable (hj : P.grid J)
include hj

theorem inv_root : Tendsto (fun n => (√(J n))⁻¹) atTop (𝓝 0) :=
  hj.lower.inv_root.vanish (by linarith [P.vpos])

theorem coefficient (c C B τ : ℝ) :
    Tendsto (fun n => kernelCost c (C*√(J n)+1) B (J n) (normalizer τ (J n)))
      atTop (𝓝 (limitKernel c C B τ)) := by
  have hh : Tendsto (fun n => C+(√(J n))⁻¹) atTop (𝓝 C) := by
    simpa only [add_zero] using hj.inv_root.const_add C
  have ht : Tendsto (fun n => limitKernel c (C+(√(J n))⁻¹) B τ)
      atTop (𝓝 (limitKernel c C B τ)) :=
    ((((hh.mul_const (√B)).add_const (√B)).add hh).add (hh.pow 2)).const_mul _
  exact ht.congr' (hj.pos.mono fun _ hn => (kernel_identity c C B τ hn).symm)

theorem rough_limit (V : InstrumentCount) (h : Terminal P P.rough L) (hq : 1 ≤ P.q)
    (hw : Rounded L (P.roughWidth J)) (K C B c τ D : ℝ)
    (hk : 0 < K) (hc : 1 ≤ C) (hb : 0 ≤ B) (hτ : τ ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun n => roughThreshold K C P.q B c (normalizer τ (J n)) n (J n) (V.count (J n)) (L n)
      (endTime D P.q n (L n)) (blockTime n (J n)) (V.count (J n)) / P.value J n)
      atTop (𝓝 0) := by
  have h₁ := (hj.coefficient c C 1 τ).mul (hj.rough_end h hq D hw)
  have h₂ := hj.rough_error V h hq hw hk hc hb hτ
  simp only [roughThreshold,← mul_assoc (2:ℝ) 30,show (2:ℝ)*30 = 60 by norm_num,add_div,mul_div_assoc]
  simpa only [mul_div_assoc,mul_zero,zero_add] using h₁.add h₂

theorem chain (hw : Rounded L (P.smoothWidth J)) (hq : P.q < 1) (w : ℝ) :
    Tendsto (fun n : ℕ => edgeSum w P.q n (L n) / P.value J n) atTop (𝓝 0) := by
  have hz : 0 < 3*P.q/2 := by linarith [P.hq]
  have h₁ := hj.target_large.const_div_atTop (√w * ((8/8:ℝ)^((1-P.q)/2) /
    (1-2^(-((1-P.q)/2)))))
  let z := 3*P.q/2
  have h₂ := (hj.smooth_chain_limit hw).const_mul (w*√w*(2^z*2^z/(2^z-1)))
  have hp : 0 < (1-P.q)/2 := by linarith
  have hl := h₁.add h₂
  rw [mul_zero,add_zero] at hl
  apply hl.congr'
  filter_upwards with n
  have he := eta_pos (L n)
  unfold z
  simp only [edgeSum,sumRate,hp,ite_true,if_neg (not_lt.mpr (neg_nonpos.mpr hz.le)),
    if_neg (neg_ne_zero.mpr hz.ne'),neg_neg]
  rw [div_rpow he.le (by norm_num : (0:ℝ) ≤ 2) (-(3*P.q/2)),
    rpow_neg (by norm_num : (0:ℝ) ≤ 2) (3*P.q/2),div_inv_eq_mul]
  ring

theorem smooth_limit (V : InstrumentCount) (h : Terminal P P.smooth L) (hq : P.q < 1)
    (hw : Rounded L (P.smoothWidth J)) (K C B c τ D x : ℝ)
    (hk : 0 < K) (hc : 1 ≤ C) (hb : 0 ≤ B) (hτ : τ ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun n => smoothThreshold D K C P.q B c (normalizer τ (J n)) n (J n) (V.count (J n)) (L n)
      x (time n) (time n) / P.value J n)
      atTop (𝓝 0) := by
  have h₁ := hj.target_large.const_div_atTop x
  have h₂ := ((hj.coefficient c C (incrementFactor B) τ).const_mul 2).mul
    (hj.chain hw hq (edgeCoeff D P.q x))
  have h₃ := hj.smooth_error V h hq hw hk hc hb hτ
  simp only [smoothThreshold,add_div,mul_div_assoc]
  simpa only [mul_div_assoc,mul_zero,zero_add] using (h₁.add h₂).add h₃

end grid
end
end AHT.Power.Parameters
