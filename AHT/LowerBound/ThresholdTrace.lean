import AHT.LowerBound.ThresholdIdentification

/-! Integrating the concrete structural coefficients on all active regions. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound.Threshold
open Design Bump

def sgn (x : ℝ) := if x < 0 then (-1:ℝ) else if 0 < x then (1:ℝ) else 0

theorem sgn_bound (x : ℝ) : |sgn x| ≤ 1 := by unfold sgn; split_ifs <;> norm_num

theorem sgn_prod (x : ℝ) : x * sgn x = |x| := by
  rcases lt_trichotomy x 0 with hx|hx|hx
  · simp [sgn,hx,abs_of_neg hx]
  · simp [hx]
  simp [sgn,hx,not_lt.mpr hx.le,abs_of_pos hx]

variable {d J L : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P : Model d J μ} {Q : Pair L} {cD : ℝ} {θ : Fin J → ℝ} {i : Bool}

def fraction (Q : Pair L) (cD : ℝ) (i : Bool) (θ : Fin J → ℝ) (j : Fin J) :=
  1 - Q.ratio cD i θ * sgn (θ j)

theorem fraction_bounds (hc : 0 < cD) (hu : cD ≤ 1) (hg : Q.Good cD i θ) (j : Fin J) :
    fraction Q cD i θ j ∈ Set.Icc (0:ℝ) 2 := by
  obtain ⟨ha,hb⟩ := Q.ratio_bounds hc hu hg
  have h : |Q.ratio cD i θ * sgn (θ j)| ≤ 1 := by
    rw [abs_mul,abs_of_pos ha]
    exact (mul_le_of_le_one_right ha.le (sgn_bound _)).trans hb
  unfold fraction
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

def shift (i : Bool) : ℝ := if i then 1 else 0

structure Auxiliary (P : Model d J μ) where
  b : X → ℝ
  support : ∀ x, x ∉ P.A.aux → b x = 0
  mass : ∫ x, b x ∂μ = 1/P.V

namespace Setting
variable (F : Setting P Q cD) (A : Auxiliary P) {φ : P.Functions}

def adjust (i : Bool) (θ : Fin J → ℝ) := 4 * F.δ - F.δ * (∑ j, fraction Q cD i θ j) / J -
  P.V * Threshold.shift i * ∫ x in P.A.geo, P.t x ∂μ

structure Trace (F : Setting P Q cD) (A : Auxiliary P) (i : Bool) (θ : Fin J → ℝ)
    (φ : P.Functions) : Prop where
  trace : ∀ x ∈ active P, φ.val x - P.h₀ x =
    (∑ j, fraction Q cD i θ j * F.a j x) + F.adjust i θ * A.b x +
      Threshold.shift i * P.A.geo.indicator P.t x

theorem on_first (ht : F.Trace A i θ φ) (j : Fin J) {x : X} (hx : x ∈ P.A.E₁ j) :
    φ.val x - P.h₀ x = fraction Q cD i θ j * F.a j x := by
  have h := ht.trace x (Or.inr (Set.mem_iUnion.mpr ⟨j,hx⟩))
  have ha : x ∉ P.A.aux ∪ P.A.geo := fun hy =>
    Set.disjoint_left.mp (P.A.away j) hy (P.A.first j hx)
  rw [h, sum_eq_single_of_mem j (mem_univ j) (fun k _ hk => by rw [F.away x hx hk,mul_zero]),
    A.support x (fun h => ha (Or.inl h)),Set.indicator_of_notMem (fun h => ha (Or.inr h)),
    mul_zero, mul_zero,add_zero,add_zero]

theorem on_geo (ht : F.Trace A i θ φ) {x : X} (hx : x ∈ P.A.geo) :
    φ.val x - P.h₀ x = Threshold.shift i * P.t x := by
  have h := ht.trace x (Or.inl (Or.inr hx))
  have ha : x ∉ P.A.aux := fun hy => Set.disjoint_left.mp P.A.separate hy hx
  have he (j : Fin J) : F.a j x = 0 := F.support j x (fun hy =>
    Set.disjoint_left.mp (P.A.away j) (Or.inr hx) (P.A.first j hy))
  simp only [h,he,A.support x ha,Set.indicator_of_mem hx,mul_zero,sum_const_zero,zero_add]

theorem clip_eval (ht : F.Trace A i θ φ) (hg : Q.Good cD i θ) (j : Fin J) (x : X) :
    clip (P.h₀ x) (F.a j x) (φ.val x) =
      (-Q.ratio cD i θ * sgn (θ j)) * F.a j x := by
  by_cases hx : x ∈ P.A.E₁ j
  · obtain ⟨ha,hb⟩ := fraction_bounds F.cpos F.cone hg j
    have hp := F.nonneg j x
    rw [clip,Response.clipped,F.on_first A ht j hx,max_eq_left (mul_nonneg ha hp),
      min_eq_left (mul_le_mul_of_nonneg_right hb hp)]
    unfold fraction
    ring
  rw [F.support j x hx,clip_zero,mul_zero]

theorem clip_sum (ht : F.Trace A i θ φ) (hg : Q.Good cD i θ) :
    ∑ j, θ j * F.clippedTerm φ j = -F.δ * Q.ratio cD i θ * meanAbs θ / P.V := by
  have he (j : Fin J) : θ j * F.clippedTerm φ j =
      (-F.δ * Q.ratio cD i θ / (P.V * J)) * |θ j| := by
    unfold clippedTerm
    simp only [F.clip_eval A ht hg,integral_const_mul,F.mass]
    rw [← sgn_prod (θ j)]
    ring
  simp only [he,← mul_sum,meanAbs]
  ring

theorem geometric (ht : F.Trace A i θ φ) :
    geometricTerm φ = (if i then 0 else F.δ * Q.Δ / 4) / P.V := by
  have h : Set.EqOn (fun x => |φ.val x - P.h₀ x - P.t x|)
      (fun x => (1 - Threshold.shift i) * |P.t x|) P.A.geo := by
    intro x hx
    dsimp
    rw [F.on_geo A ht hx]
    cases i <;> simp [Threshold.shift]
  rw [geometricTerm,setIntegral_congr_fun P.balanced.geo h,integral_const_mul,F.displacement]
  cases i <;> simp [Threshold.shift]
  ring

theorem slope_zero (ht : F.Trace A i θ φ) (hg : Q.Good cD i θ) : F.slope θ φ = 0 := by
  rw [slope,coefficient,F.clip_sum A ht hg,F.geometric A ht,← add_div,← add_div,
    Q.common_offset F.cpos F.cone hg]
  ring

variable [IsProbabilityMeasure μ]

theorem intercept_zero (ht : F.Trace A i θ φ) : F.intercept φ = 0 := by
  have hi : Integrable A.b μ := by
    by_contra hh
    have he := A.mass
    rw [integral_undef hh] at he
    exact (one_div_pos.mpr P.V₀).ne he
  have hs (j : Fin J) (_ : j ∈ univ) := (F.a_integrable j).const_mul (fraction Q cD i θ j)
  have hm := hi.const_mul (F.adjust i θ)
  have hv := ((displacement_integrable P).indicator P.balanced.geo).const_mul (Threshold.shift i)
  have hb : Integrable (fun x => (∑ j, fraction Q cD i θ j * F.a j x) +
      F.adjust i θ * A.b x) μ := (integrable_finsetSum _ hs).add hm
  have he (x : X) : (active P).indicator (fun x => φ.val x - P.h₀ x) x =
      (∑ j, fraction Q cD i θ j * F.a j x) + F.adjust i θ * A.b x +
      Threshold.shift i * P.A.geo.indicator P.t x := by
    by_cases hx : x ∈ active P
    · rw [Set.indicator_of_mem hx]
      exact ht.trace x hx
    have ha : x ∉ P.A.aux := fun h => hx (Or.inl (Or.inl h))
    have hg : x ∉ P.A.geo := fun h => hx (Or.inl (Or.inr h))
    have hz (j : Fin J) : F.a j x = 0 := F.support j x
      (fun h => hx (Or.inr (Set.mem_iUnion.mpr ⟨j,h⟩)))
    simp [hx,hz,A.support x ha,hg]
  rw [intercept,constantTerm,← integral_indicator (active_measurable P)]
  simp only [he]
  rw [integral_add hb hv,integral_add (integrable_finsetSum _ hs) hm,
    integral_finsetSum _ hs,integral_const_mul,integral_const_mul,A.mass,
    integral_indicator P.balanced.geo]
  simp only [integral_const_mul,F.mass,← sum_mul]
  have hV := P.V₀
  unfold adjust
  field_simp
  ring

omit [IsProbabilityMeasure μ] in
theorem adjust_bounds (hg : Q.Good cD i θ) :
    F.adjust i θ ∈ Set.Icc (0:ℝ) (5*F.δ) := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast P.G.count
  have hv := P.V₀
  have hd := F.pos
  have hs := sum_nonneg (s := univ) (fun j _ => (fraction_bounds F.cpos F.cone hg j).1)
  have hu := sum_le_sum (s := univ) (fun j _ => (fraction_bounds F.cpos F.cone hg j).2)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
  have hk : F.δ * (∑ j, fraction Q cD i θ j) / J ≤ 2 * F.δ := by
    rw [div_le_iff₀ hj]
    linarith [mul_le_mul_of_nonneg_left hu hd.le]
  have h₀ : 0 ≤ F.δ * (∑ j, fraction Q cD i θ j) / J := by positivity
  have ht : |∫ x in P.A.geo, P.t x ∂μ| ≤ F.δ * Q.Δ / (4 * P.V) :=
    abs_integral_le_integral_abs.trans_eq F.displacement
  have hm : |P.V * (∫ x in P.A.geo, P.t x ∂μ)| ≤ F.δ/8 := by
    rw [abs_mul,abs_of_pos hv]
    refine (mul_le_mul_of_nonneg_left ht hv.le).trans ?_
    field_simp
    linarith [Q.Δ_le]
  obtain ⟨hl,hr⟩ := abs_le.mp hm
  unfold adjust
  cases i <;> simp only [Threshold.shift,Bool.false_eq_true, if_false, if_true, mul_one,
    mul_zero,zero_mul,Set.mem_Icc] <;> constructor <;> linarith

theorem structural (hb : Box θ) (ht : F.Trace A i θ φ) (hg : Q.Good cD i θ) :
    P.core.moment (F.law θ) φ = 0 := by
  rw [P.core.moment_zero_iff]
  refine (F.conditional_expectation hb φ).symm.trans (Filter.Eventually.of_forall ?_)
  intro z
  simp [moment,F.intercept_zero A ht,F.slope_zero A ht hg]

end Setting
end AHT.LowerBound.Threshold
