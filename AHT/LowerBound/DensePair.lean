import AHT.LowerBound.DenseTest
import AHT.LowerBound.BoundaryRisk

/-! The pair score is the difference of two coordinate scores. The terms
depending on the average of the instrument profiles cancel pointwise. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound.BoundaryFamily
open Dense Bump Design

variable {d K J : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P : Model d J μ} (F : BoundaryFamily P) (e : Fin K × Bool ≃ Fin J)
    (g : P.Functions)

def pairScore (k : Fin K) (z : Model.Obs d X) :=
  F.scoreU g (e (k,true)) z - F.scoreU g (e (k,false)) z

def pairSlope (k : Fin K) (w : Point d) :=
  F.slope (e (k,true)) w - F.slope (e (k,false)) w

def change (θ : Fin K → Bool) (w : Point d) :=
  ∑ k, sign (θ k) * F.pairSlope e k w

theorem pair_zero (k : Fin K) (z : Model.Obs d X)
    (hb : ∀ b, P.G.b (e (k,b)) z.1 = 0) : F.pairScore e g k z = 0 := by
  have hu (b : Bool) : P.G.u (some (e (k,b))) z.1 = 0 := localOdd_zero _ (hb b)
  have he : F.slope (e (k,true)) z.1 = F.slope (e (k,false)) z.1 := by
    simp only [slope, hb, hu]
  simp only [pairScore, scoreU, Model.U, he, sub_self]

theorem pair_disjoint (k l : Fin K) (h : l ≠ k) (z : Model.Obs d X) :
    F.pairScore e g k z * F.pairScore e g l z = 0 := by
  by_cases hk : ∀ b, P.G.b (e (k,b)) z.1 = 0
  · rw [F.pair_zero e g k z hk, zero_mul]
  obtain ⟨b,hb⟩ := not_forall.mp hk
  suffices ∀ a, P.G.b (e (l,a)) z.1 = 0 by rw [F.pair_zero e g l z this, mul_zero]
  intro a
  have hne : some (e (k,b)) ≠ some (e (l,a)) :=
    fun hh => h (congrArg Prod.fst (e.injective (Option.some.inj hh))).symm
  exact (local_disjoint (P.G.side_pos _) (P.G.side_pos _)
    (P.G.disjoint _ _ hne) z.1).resolve_left hb

theorem signal_eq (θ : Fin K → Bool) (w : Point d) (x : X) (y : ℝ) :
    signal (F.pairScore e g) θ (w,x,y) = P.U g.val x w (F.change e θ) y := by
  unfold signal pairScore scoreU Model.U change pairSlope
  simp only [mul_sum, sum_mul, sum_div, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring

def tailConstant (P : Model d J μ) : ℝ := P.c^2 * P.tailConst / P.V^2

theorem tailConstant_pos (P : Model d J μ) : 0 < tailConstant P :=
  div_pos (mul_pos (pow_pos P.c_pos _) P.tailConst_pos) (pow_pos P.V₀ _)

theorem tailConstant_le (P : Model d J μ) : tailConstant P ≤ 1/32 := by
  rw [tailConstant, div_le_iff₀ (pow_pos P.V₀ _)]
  linarith [P.scale_bound]

theorem pair_rep (k : Fin K) :
    (⇑(F.slopeVector (e (k,true)) - F.slopeVector (e (k,false)))) =ᵐ[P.G.law]
      F.pairSlope e k :=
  (Lp.coeFn_sub _ _).trans ((F.slope_rep _).sub (F.slope_rep _))

theorem pair_energy (k : Fin K) :
    P.V^2 * (∫ w, F.pairSlope e k w ^ 2 ∂P.G.law) =
      P.ν^2 * F.δ^2 / 2 * P.G.bSq +
        2 * (c₀ P.G.bound)^2 * P.ν^2 * F.δ^2 / J := by
  let a := e (k,true)
  let b := e (k,false)
  have hab : a ≠ b := by simp [a,b]
  have hj : 0 < (J:ℝ) := by exact_mod_cast P.G.count
  have hv := P.V₀
  have h : (∫ w, F.pairSlope e k w ^ 2 ∂P.G.law) =
      ‖F.slopeVector a - F.slopeVector b‖^2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [F.pair_rep e k] with w hw
    rw [Real.inner_apply, hw, pow_two]
  have hh : F.slopeVector a - F.slopeVector b =
      (P.ν * F.δ / (2*P.V)) • (P.G.profiles.b a - P.G.profiles.b b) +
      (c₀ P.G.bound * P.ν * F.δ / (√J * P.V)) •
        (P.G.profiles.u (some a) - P.G.profiles.u (some b)) := by
    unfold slopeVector Grid.centered
    rw [add_sub_add_comm, ← smul_sub, ← smul_sub, sub_sub_sub_cancel_right]
  have hc (i j : Fin J) : inner ℝ (P.G.profiles.b i) (P.G.profiles.u (some j)) = 0 := by
    rw [real_inner_comm, P.G.profiles.cross]
  have ho := orthonormal_iff_ite.mp P.G.profiles.orthonormal
  rw [h,hh,← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, inner_smul_right,
    inner_sub_left, inner_sub_right, hc, P.G.profiles.cross, P.G.b_inner, ho,
    Option.some.injEq, hab, hab.symm, if_false, if_true]
  field_simp
  ring_nf
  rw [Real.sq_sqrt hj.le]
  ring

theorem pair_energy_bound (k : Fin K) :
    P.V^2 * (∫ w, F.pairSlope e k w ^ 2 ∂P.G.law) ≤ P.ν^2 * F.δ^2 / J := by
  have hc : c₀ P.G.bound ≤ 1/8 := by
    unfold c₀
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
    linarith [le_max_left (1:ℝ) P.G.bound]
  have h : 2*(c₀ P.G.bound)^2 ≤ 1/2 := by
    nlinarith [c₀_pos P.G.bound]
  rw [F.pair_energy]
  have h₁ := mul_le_mul_of_nonneg_left P.G.bSq_bound
    (show 0 ≤ P.ν^2 * F.δ^2 / 2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h (show 0 ≤ P.ν^2 * F.δ^2 / J by positivity)
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

variable [IsProbabilityMeasure μ]

theorem pair_mem (k : Fin K) : MemLp (F.pairScore e g k) 2 (P.obsLaw g) :=
  (F.score_mem g _).sub (F.score_mem g _)

theorem pair_mean (k : Fin K) : ∫ z, F.pairScore e g k z ∂P.obsLaw g = 0 := by
  unfold pairScore
  rw [integral_sub ((F.score_mem g _).integrable (by norm_num))
    ((F.score_mem g _).integrable (by norm_num)), F.score_mean, F.score_mean, sub_zero]

theorem pair_score_bound (k : Fin K) :
    ∫ z, (F.pairScore e g k z)^2 ∂P.obsLaw g ≤
    P.c^2 * P.tailConst * ∫ w, F.pairSlope e k w ^ 2 ∂P.G.law := by
  haveI := P.conditional_markov g.property
  haveI := P.yKernel_markov g.property
  have hi := (F.pair_mem e g k).integrable_sq
  unfold Model.obsLaw Model.joint at hi ⊢
  obtain ⟨ha,hb⟩ := (Measure.integrable_compProd_iff hi.aestronglyMeasurable).mp hi
  have hsquare (x : ℝ) : ‖x^2‖ = x^2 := by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  simp only [hsquare] at hb
  have hs := (MemLp.ae_eq (F.pair_rep e k) (Lp.memLp _)).integrable_sq
  rw [Measure.integral_compProd hi, ← integral_const_mul]
  apply integral_mono_ae hb (hs.const_mul _)
  filter_upwards [ha] with w hw
  unfold Model.conditional at hw ⊢
  rw [ProbabilityTheory.integral_compProd hw]
  have he := hw.integral_compProd
  have hu (x : X) :
      (∫ y, F.pairScore e g k (w,x,y) ^ 2 ∂P.yKernel g.val (w,x)) ≤
      P.c^2 * P.tailConst * F.pairSlope e k w ^ 2 := by
    have ht (y : ℝ) : F.pairScore e g k (w,x,y) = P.U g.val x w (F.pairSlope e k) y := by
      unfold pairScore scoreU Model.U pairSlope
      ring
    simp only [ht]
    apply le_trans (P.U_sq_bound x w g.property (F.pairSlope e k))
    unfold Model.tailConst
    exact le_of_eq (by ring)
  have h := integral_mono he (integrable_const (P.c^2 * P.tailConst * F.pairSlope e k w ^ 2)) hu
  simpa using h


theorem pair_second_tail (k : Fin K) :
    ∫ z, (F.pairScore e g k z)^2 ∂P.obsLaw g ≤ tailConstant P * (P.ν^2 * F.δ^2 / J) := by
  apply (F.pair_score_bound e g k).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (F.pair_energy_bound e k) (tailConstant_pos P).le)
  have hv := P.V₀
  unfold tailConstant
  field_simp
  exact le_rfl

theorem pair_second (k : Fin K) :
    ∫ z, (F.pairScore e g k z)^2 ∂P.obsLaw g ≤ P.ν^2 * F.δ^2 / (8 * J) := by
  apply (F.pair_second_tail e g k).trans
  refine (mul_le_mul_of_nonneg_right ((tailConstant_le P).trans
    (show (1:ℝ)/32 ≤ 1/8 by norm_num)) (by positivity)).trans_eq ?_
  ring

variable {g} {θ : Fin K → Bool} {h : P.Functions}

theorem dense_affine (hg : F.Trace 0 0 g.val) (hh : F.Trace (paired e θ) 1 h.val)
    (w : Point d) : P.avg h.val w = P.avg g.val w + F.change e θ w := by
  have hz : mean (paired e θ) = 0 := by rw [mean, paired_zero e θ, zero_div]
  have hz' : mean (0 : Fin J → ℝ) = 0 := by simp [mean]
  have hd : F.change e θ w = ∑ j, paired e θ j * F.slope j w :=
    (paired_sum e θ (fun j => F.slope j w)).symm
  rw [F.affine hh, F.affine hg, hz, hz',hd]
  simp only [Pi.zero_apply, sub_zero, zero_mul, sum_const_zero, zero_add, slope,
    add_mul, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  rw [show (∑ j, paired e θ j * (P.ν * F.δ / (2 * P.V) *
      ((∑ i, P.G.b i w) / J))) = 0 by rw [← sum_mul, paired_zero e θ,zero_mul]]
  simp only [sub_zero, mul_sum]
  simp only [mul_left_comm (paired e θ _) _ _]
  ring

end AHT.LowerBound.BoundaryFamily
