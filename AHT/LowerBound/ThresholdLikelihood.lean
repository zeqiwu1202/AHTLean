import AHT.LowerBound.ThresholdLaw

/-! The likelihood score on the central strip and the two tail intervals. -/
noncomputable section
open MeasureTheory Finset Function
namespace AHT.LowerBound.Threshold

variable {d J L : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P : Model d J μ} {Q : Pair L} {cD : ℝ} {θ : Fin J → ℝ}

theorem Box.update (hθ : Box θ) (j : Fin J) {t : ℝ} (ht : |t| ≤ 1) :
    Box (Function.update θ j t) := by
  intro k
  by_cases hk : k = j
  · subst k
    rw [update_self]
    exact abs_le.mp ht
  rw [update_of_ne hk]
  exact hθ k

namespace Setting
variable (F : Setting P Q cD) (j : Fin J)
open Bump

def score (θ : Fin J → ℝ) (z : Model.Obs d X) :=
  F.direction z.2.1 z.1 j z.2.2 / F.pdf (Function.update θ j 0) z

theorem score_meas (θ : Fin J → ℝ) : Measurable (F.score j θ) :=
  (F.direction_meas j).div (F.pdf_meas _)

theorem dominated (hθ : Box θ) (z : Model.Obs d X) :
    |F.direction z.2.1 z.1 j z.2.2| ≤ F.pdf (Function.update θ j 0) z := by
  have h (t : ℝ) (ht : |t| ≤ 1) := F.pdf_nonneg _ (hθ.update j ht) z
  have h₁ := h 1 (by norm_num)
  have h₂ := h (-1) (by norm_num)
  rw [pdf,F.update] at h₁ h₂
  rw [pdf,abs_le]
  constructor <;> linarith

theorem score_abs (hθ : Box θ) (z : Model.Obs d X) : |F.score j θ z| ≤ 1 := by
  have h := F.dominated j hθ z
  by_cases hz : F.pdf (Function.update θ j 0) z = 0
  · simp [score,hz]
  have hp := lt_of_le_of_ne ((abs_nonneg _).trans h) (Ne.symm hz)
  rw [score,abs_div,abs_of_pos hp]
  exact (div_le_one hp).mpr h

theorem score_cancel (hθ : Box θ) (z : Model.Obs d X) :
    F.pdf (Function.update θ j 0) z * F.score j θ z = F.direction z.2.1 z.1 j z.2.2 := by
  by_cases hz : F.pdf (Function.update θ j 0) z = 0
  · have hd := F.dominated j hθ z
    rw [hz,abs_nonpos_iff] at hd
    rw [hz,zero_mul,hd]
  rw [score,mul_div_cancel₀ _ hz]

theorem score_product (hθ : Box θ) (t : ℝ) (z : Model.Obs d X) :
    F.pdf (Function.update θ j t) z = F.pdf (Function.update θ j 0) z *
      (1 + t * F.score j θ z) := by
  rw [mul_add,mul_one,mul_left_comm _ t,F.score_cancel j hθ,pdf,F.update]
  rfl

theorem score_positive (hθ : Box θ) {t : ℝ} (ht : |t| ≤ 1) (z : Model.Obs d X) :
    0 ≤ 1 + t * F.score j θ z := by
  have h : |t * F.score j θ z| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (F.score_abs j hθ z)
  linarith [(abs_le.mp h).1]

theorem shift (hθ : Box θ) {t : ℝ} (ht : |t| ≤ 1) :
    F.law (Function.update θ j t) = (F.law (Function.update θ j 0)).withDensity
      (fun z => ENNReal.ofReal (1+t*F.score j θ z)) := by
  have h₀ := hθ.update j (by norm_num : |(0:ℝ)| ≤ 1)
  have hm := (measurable_const (a := (1:ℝ))).add
    ((measurable_const (a := t)).mul (F.score_meas j θ))
  rw [F.law_eq _ (hθ.update j ht), F.law_eq _ h₀, ← withDensity_mul₀
    (F.pdf_meas _).ennreal_ofReal.aemeasurable hm.ennreal_ofReal.aemeasurable]
  congr 1
  funext z
  rw [F.score_product j hθ, ENNReal.ofReal_mul (F.pdf_nonneg _ h₀ z)]
  rfl

theorem a_integrable : Integrable (F.a j) μ := by
  by_contra hi
  have he := F.mass j
  rw [integral_undef hi] at he
  have hJ := P.G.count
  have hV := P.V₀
  have hd := F.pos
  exact (by positivity : 0 < F.δ / (P.V * J)).ne he

theorem scale_bound (P : Model d J μ) : P.c ≤ P.V := by
  have hc : 1 ≤ P.C := by unfold Model.C; linarith [P.K₀,P.K₁,P.B₀,P.T₀]
  have h := mul_le_mul (show min P.τ (1-P.τ) ≤ 1 from (min_le_left _ _).trans P.τ₁.le)
    (min_le_right 1 P.V) (le_min zero_le_one P.V₀.le) zero_le_one
  rw [Model.c,Response.scale,div_le_iff₀ (by linarith)]
  linarith [mul_le_mul_of_nonneg_left hc P.V₀.le,P.V₀]

variable [IsProbabilityMeasure μ]

theorem score_mem (hθ : Box θ) : MemLp (F.score j θ) 2 (F.law (Function.update θ j 0)) :=
  memLp_of_bounded (Filter.Eventually.of_forall (fun z => abs_le.mp (F.score_abs j hθ z)))
    (F.score_meas j θ).aestronglyMeasurable _

theorem score_mean (hθ : Box θ) : ∫ z, F.score j θ z ∂F.law (Function.update θ j 0) = 0 := by
  rw [F.integral_law _ (hθ.update j (by norm_num)) (F.score_meas j θ) (F.score_abs j hθ)]
  have he (x : X) (w : Point d) (y : ℝ) :
      F.f (Function.update θ j 0) x w y * F.score j θ (w,x,y) = F.direction x w j y :=
    F.score_cancel j hθ (w,x,y)
  simp only [he,direction,D_total (F.nonneg j _),integral_zero]

open Response Design

private theorem tail_ratio {p t : ℝ} (ht : 0 < t) (hp : t/2 ≤ p) (c b a : ℝ) :
    p * (c*b*(0-a)/p)^2 ≤ (2/t) * (c*b*a)^2 := by
  have hp' : 0 < p := by linarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hp (show 0 ≤ c^2*b^2*a^2 by positivity)]

omit [IsProbabilityMeasure μ] in
theorem score_conditional (hθ : Box θ) (x : X) (w : Point d) :
    (∫ y, F.f (Function.update θ j 0) x w y * F.score j θ (w,x,y)^2) ≤
      (P.G.remSlope w)^2 * (2 * P.c * F.a j x + P.c^2 * P.tailConst * (F.a j x)^2) := by
  have ha := F.nonneg j x
  by_cases hx : x ∈ P.A.E₁ j
  swap
  · simp [score,direction,F.support j x hx,D_zero]
  have hc := P.c_pos
  have hl := (abs_le.mp (P.h₀_bdd x)).1
  have hr := F.height j x
  have hB := P.B₀
  have ht (y : ℝ) (hy : |y| ≤ P.B) :=
    cdf_tail_bounds P.τ₀ P.τ₁ P.V₀ P.C_pos (F.offset_bound w)
      (H₀_bound P x w hy)
  have hl' := (ht (-P.B) (by rw [abs_neg, abs_of_pos hB])).1
  have hr' := (ht P.B (abs_of_pos hB).le).2
  rw [first_linear x hx] at hl' hr'
  let a := F.a j x
  let b := P.G.remSlope w
  let u := (Set.Ioc (P.h₀ x) (P.h₀ x + 2*a)).indicator (1:ℝ → ℝ)
  let l := (left P.B).indicator (1:ℝ → ℝ)
  let r := (right P.B).indicator (1:ℝ → ℝ)
  let d₀ := P.c * b^2
  let d₁ := (2/P.τ) * (P.c*b*a)^2
  let d₂ := (2/(1-P.τ)) * (P.c*b*a)^2
  have hi := (central_integrable (P.h₀ x) a).const_mul d₀
  have h₁ := (tails_integrable P.B).1.const_mul d₁
  have h₂ := (tails_integrable P.B).2.const_mul d₂
  have hu := hθ.update j (by norm_num : |(0:ℝ)| ≤ 1)
  refine (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun y =>
      mul_nonneg (F.f_bounds _ x w hu y).1 (sq_nonneg (F.score j θ (w,x,y))))
    (hi.add (h₁.add h₂)) ?_).trans ?_
  · filter_upwards with y
    change _ ≤ d₀ * u y + (d₁ * l y + d₂ * r y)
    rw [score,pdf,F.first_density _ x w hx,update_self,zero_mul,add_zero]
    have hsub : Set.Ioc (P.h₀ x) (P.h₀ x + 2*a) ⊆ Set.Icc (-P.B) P.B :=
      fun _ hy => ⟨hl.trans hy.1.le,hy.2.trans hr⟩
    by_cases hy : y ∈ Set.Icc (-P.B) P.B
    · have hL : y ∉ left P.B := fun h => by linarith [h.2,hy.1]
      have hR : y ∉ right P.B := fun h => by linarith [h.1,hy.2]
      by_cases h : y ∈ Set.Ioc (P.h₀ x) (P.h₀ x+2*F.a j x)
      · simp [density,direction,D,d₀,u,l,r,a,b,hy,hL,hR,h]
        field_simp
        exact le_rfl
      simp [density,direction,D,u,l,r,a,hL,hR,h]
    have hh : y ∉ Set.Ioc (P.h₀ x) (P.h₀ x+2*F.a j x) := fun h => hy (hsub h)
    by_cases hL : y ∈ left P.B
    · have hR : y ∉ right P.B := fun h => by linarith [h.1,hL.2]
      simpa [density,direction,D,d₁,u,l,r,a,b,hy,hL,hR,hh,Model.c] using
        tail_ratio P.τ₀ hl' P.c b a
    by_cases hR : y ∈ right P.B
    · simpa [density,direction,D,d₂,u,l,r,a,b,hy,hL,hR,hh,Model.c] using
        tail_ratio (sub_pos.mpr P.τ₁) hr' P.c b a
    simp [direction,D,u,l,r,a,hL,hR,hh]
  rw [integral_add' hi (h₁.add h₂),integral_add' h₁ h₂, integral_const_mul,
    integral_const_mul,integral_const_mul,integral_indicator_one measurableSet_Ioc,
    integral_indicator_one (show MeasurableSet (left P.B) from measurableSet_Icc),
    integral_indicator_one (show MeasurableSet (right P.B) from measurableSet_Icc),
    left_volume,right_volume,Real.volume_real_Ioc,
    show P.h₀ x+2*a-P.h₀ x = 2*a by ring,max_eq_left (by exact mul_nonneg (by norm_num) ha)]
  unfold d₀ d₁ d₂ b a Model.tailConst
  exact le_of_eq (by ring)

omit [IsProbabilityMeasure μ] in
theorem strip_height (x : X) : F.a j x ≤ P.C := by
  unfold Model.C
  linarith [F.height j x, (abs_le.mp (P.h₀_bdd x)).1,P.K₀,P.K₁,P.B₀,P.T₀]

omit [IsProbabilityMeasure μ] in
theorem slope_energy (P : Model d J μ) :
    (∫ w, P.G.remSlope w ^ 2 ∂P.G.law) = (c₀ P.G.bound)^2 := by
  have h := orthonormal_iff_ite.mp P.G.u_orthonormal none none
  rw [P.G.inner_eq, if_pos rfl] at h
  simp only [Grid.remSlope, mul_pow, integral_const_mul]
  simp only [pow_two, h, mul_one]

omit [IsProbabilityMeasure μ] in
theorem square_mass :
    Integrable (fun x => F.a j x ^ 2) μ ∧
    (∫ x, F.a j x ^ 2 ∂μ) ≤ P.C * (F.δ / (P.V * J)) := by
  have h (x : X) : F.a j x ^ 2 ≤ P.C * F.a j x := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (F.strip_height j x) (F.nonneg j x)
  have hi := (F.a_integrable j).const_mul P.C
  have hs : Integrable (fun x => F.a j x ^ 2) μ := hi.mono'
    ((F.measurable j).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact h x)
  refine ⟨hs,(integral_mono hs hi h).trans_eq ?_⟩
  rw [integral_const_mul,F.mass]

theorem score_second_split (hθ : Box θ) :
    ∫ z, F.score j θ z ^ 2 ∂F.law (Function.update θ j 0) ≤
      2 * P.c * (c₀ P.G.bound)^2 * F.δ / (P.V * J) +
      (c₀ P.G.bound)^2 * P.c^2 * P.tailConst * ∫ x, F.a j x ^ 2 ∂μ := by
  have hu (z : Model.Obs d X) : |F.score j θ z ^ 2| ≤ 1 := by
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (F.score_abs j hθ z)
  have h₀ := hθ.update j (by norm_num : |(0:ℝ)| ≤ 1)
  rw [F.integral_law _ h₀ ((F.score_meas j θ).pow_const 2) hu]
  let f (x : X) := 2 * P.c * F.a j x + P.c^2 * P.tailConst * F.a j x ^ 2
  have hi : Integrable f μ := ((F.a_integrable j).const_mul _).add
    ((F.square_mass j).1.const_mul _)
  have hs : Integrable (fun w => P.G.remSlope w ^ 2) P.G.law :=
    ((P.G.u_mem none).const_mul (c₀ P.G.bound)).integrable_sq
  have hpos (w : Point d) (x : X) (y : ℝ) :
      0 ≤ F.f (Function.update θ j 0) x w y * F.score j θ (w,x,y)^2 :=
    mul_nonneg (F.f_bounds _ x w h₀ y).1 (sq_nonneg _)
  refine (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun w => integral_nonneg fun x => integral_nonneg (hpos w x))
    (hs.mul_const (∫ x, f x ∂μ)) ?_).trans_eq ?_
  · filter_upwards with w
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun x => integral_nonneg (hpos w x))
      (hi.const_mul _) (Filter.Eventually.of_forall fun x => F.score_conditional j hθ x w)
  unfold f
  rw [integral_mul_const, slope_energy P, integral_add ((F.a_integrable j).const_mul _)
    ((F.square_mass j).1.const_mul _), integral_const_mul, integral_const_mul,F.mass]
  ring

omit [IsProbabilityMeasure μ] in
theorem tail_budget (P : Model d J μ) : P.c * P.tailConst * P.C ≤ 1/2 := by
  have hτ := P.τ₀
  have hu := sub_pos.mpr P.τ₁
  have hc := P.C_pos
  have h : P.c * P.C ≤ min P.τ (1-P.τ) / 8 := by
    rw [Model.c,scale,div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (le_min hτ.le hu.le) (min_le_left 1 P.V)) hc.le]
  have h₁ : P.c * P.C * (2/P.τ) ≤ 1/4 := by
    rw [← mul_div_assoc,div_le_iff₀ hτ]
    linarith [min_le_left P.τ (1-P.τ)]
  have h₂ : P.c * P.C * (2/(1-P.τ)) ≤ 1/4 := by
    rw [← mul_div_assoc,div_le_iff₀ hu]
    linarith [min_le_right P.τ (1-P.τ)]
  rw [Model.tailConst,mul_comm _ P.C,← mul_assoc,mul_comm P.C,mul_add]
  linarith

theorem score_second (hθ : Box θ) :
    ∫ z, F.score j θ z ^ 2 ∂F.law (Function.update θ j 0) ≤ F.δ / J := by
  have ht := P.tailConst_pos
  have hd := F.pos
  have hv := P.V₀
  have hc := P.c_pos
  have hc₀ : c₀ P.G.bound ≤ 1/8 := by
    unfold c₀
    apply div_le_div_of_nonneg_left zero_le_one (by norm_num)
    linarith [le_max_left (1:ℝ) P.G.bound]
  have h : (c₀ P.G.bound)^2 * (2 + P.c * P.tailConst * P.C) ≤ 1 := by
    have h₁ := pow_le_pow_left₀ (c₀_pos _).le hc₀ 2
    have h₂ := mul_le_mul_of_nonneg_left (tail_budget P) (sq_nonneg (c₀ P.G.bound))
    linarith
  refine (F.score_second_split j hθ).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left (F.square_mass j).2
    (by positivity : 0 ≤ (c₀ P.G.bound)^2 * P.c^2 * P.tailConst))).trans ?_
  have hi := (mul_le_of_le_one_right hc.le h).trans (scale_bound P)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi
    (show 0 ≤ F.δ / (P.V * J) by positivity) |>.trans_eq (show P.V * (F.δ / (P.V * J)) =
      F.δ / J by field_simp))
  exact le_of_eq (by ring)

end Setting
end AHT.LowerBound.Threshold
