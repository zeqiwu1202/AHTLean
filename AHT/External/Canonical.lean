import AHT.Power.GineNickl
import AHT.Size.Expansion

/-! Giné and Nickl (2016) §3.4.3, Theorem 3.4.8, (3.159).
The external inequality concerns a single upper tail and unordered pairs.
We use the iid upper bounds n C, n D and √n B from (3.146)–(3.147). -/
noncomputable section
open MeasureTheory ProbabilityTheory Real AHT.Power AHT.Size.Graph
namespace AHT.External

def c₁ := 3*√3/√2
def c₂ := 9*√2/2
def c₃ := (63*exp 1+9*√2)/2
def c₄ := 63*exp 1/2
def coef := 1 + |c₁| + |c₂| + |c₃| + |c₄|
def level (A B C D n t : ℝ) :=
  c₁*(n*C)*√t + c₂*(n*D)*t + c₃*(√n*B)*(t*√t) + c₄*A*t^2

def sumU {Z : Type*} {n : ℕ} (H : Z → Z → ℝ) (z : Fin n → Z) :=
  ∑ e ∈ edges Finset.univ, H (z e.1) (z e.2)

def GineNicklUpper (Ω Z : Type*) [MeasurableSpace Ω] [MeasurableSpace Z] : Prop :=
  ∀ (P : Measure Ω) [IsProbabilityMeasure P] (μ : Measure Z) [IsProbabilityMeasure μ]
    (n : ℕ), 2 ≤ n → ∀ z : Fin n → Ω → Z, (∀ i, Measurable (z i)) → iIndepFun z P →
    (∀ i, P.map (z i) = μ) → ∀ H A B C D, KernelBounds μ H A B C D →
    ∀ t : ℝ, 0 < t → P.real {ω | level A B C D n t <
      sumU H (fun i => z i ω)} ≤ exp (1-t)

variable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z] {μ : Measure Z}
  {H : Z → Z → ℝ} {A B C D : ℝ}

theorem negative (h : KernelBounds μ H A B C D) :
    KernelBounds μ (fun x y => -H x y) A B C D := by
  refine ⟨h.nonnegative,h.measurable.neg,fun x y => congrArg Neg.neg (h.symmetric x y),
    ?_,?_,?_,?_,?_⟩
  · intro x
    rw [integral_neg,h.canonical,neg_zero]
  · intro x y
    rw [abs_neg]
    exact h.envelope x y
  · intro x
    simpa only [neg_sq] using h.conditional x
  · simpa only [neg_sq] using h.second
  · intro a b ha hb haa hbb
    simp only [mul_neg,integral_neg,abs_neg]
    exact h.operator a b ha hb haa hbb

theorem rescale {n t : ℝ} (h : KernelBounds μ H A B C D) (hn : 0 < n) (ht : 0 < t) :
    2*level A B C D n t / n ≤
      2*coef*(C*√t+D*t+B*(t*√t)/√n+A*t^2/n) := by
  obtain ⟨ha,hb,hc,hd⟩ := h.nonnegative
  have h₁ : c₁ ≤ coef := by unfold coef; linarith [le_abs_self c₁,abs_nonneg c₂,abs_nonneg c₃,abs_nonneg c₄]
  have h₂ : c₂ ≤ coef := by unfold coef; linarith [le_abs_self c₂,abs_nonneg c₁,abs_nonneg c₃,abs_nonneg c₄]
  have h₃ : c₃ ≤ coef := by unfold coef; linarith [le_abs_self c₃,abs_nonneg c₁,abs_nonneg c₂,abs_nonneg c₄]
  have h₄ : c₄ ≤ coef := by unfold coef; linarith [le_abs_self c₄,abs_nonneg c₁,abs_nonneg c₂,abs_nonneg c₃]
  have hs : 0 < √n := by positivity
  calc
    _ = 2*(c₁*(C*√t)+c₂*(D*t)+c₃*(B*(t*√t)/√n)+c₄*(A*t^2/n)) := by
      unfold level
      field_simp
      ring_nf
      simp only [Real.sq_sqrt hn.le]
    _ ≤ 2*(coef*(C*√t)+coef*(D*t)+coef*(B*(t*√t)/√n)+coef*(A*t^2/n)) := by gcongr
    _ = _ := by ring

theorem canonical (h : GineNicklUpper Ω Z) : GineNickl Ω Z (2*coef) := by
  refine ⟨by unfold coef; positivity,?_⟩
  intro P hP μ hμ n hn z hm hi he H A B C D hb t ht
  let u (ω : Ω) := sumU H (fun i => z i ω)
  have hs (ω : Ω) : orderedU H (fun i => z i ω) = 2 * u ω / n := by
    unfold orderedU u sumU
    rw [ordered_pairs Finset.univ (fun e => H (z e.1 ω) (z e.2 ω))
      (fun i j => hb.symmetric _ _)]
  have h₁ := h P μ n hn z hm hi he H A B C D hb t ht
  have h₂ := h P μ n hn z hm hi he _ A B C D (negative hb) t ht
  rw [two_mul (exp (1-t))]
  refine le_trans ?_ ((measureReal_union_le _ _).trans (add_le_add h₁ h₂))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
  have hv := lt_of_le_of_lt (rescale hb hn' ht) hω
  rw [hs,abs_div,abs_of_pos hn',abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    div_lt_div_iff_of_pos_right hn',mul_lt_mul_iff_right₀ (by norm_num : (0:ℝ)<2),
    lt_abs] at hv
  rcases hv with hx|hx
  · exact Or.inl hx
  · right
    change level A B C D n t < _
    simpa only [u,sumU,Finset.sum_neg_distrib] using hx

end AHT.External
