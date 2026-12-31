import AHT.Power.Moment

/-!
# Canonical quadratic terms

The unnormalized statistic is the sum over ordered distinct indices.
The decomposition and both terminal comparisons are pathwise identities
or inequalities. The underlying observations may be dependent here.
-/

namespace AHT.Power

noncomputable section

open scoped RealInnerProductSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def rest (x : Fin n → E) (i : Fin n) := ∑ j ∈ Finset.univ.erase i, x j

def off (x y : Fin n → E) := ∑ i, ⟪x i, rest y i⟫

def quadratic (x : Fin n → E) := off x x

theorem off_sum (x y : Fin n → E) :
    off x y = ∑ i, ∑ j ∈ Finset.univ.erase i, ⟪x i, y j⟫ := by
  simp only [off,rest,inner_sum]

theorem off_identity (x y : Fin n → E) :
    off x y = ⟪∑ i, x i, ∑ j, y j⟫ - ∑ i, ⟪x i, y i⟫ := by
  simp only [off,rest,Finset.sum_erase_eq_sub (Finset.mem_univ _),
    inner_sub_right,Finset.sum_sub_distrib,sum_inner]

theorem off_symm (x y : Fin n → E) : off x y = off y x := by
  rw [off_identity,off_identity,real_inner_comm]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun _ _ => real_inner_comm _ _)

theorem off_sub_left (x y z : Fin n → E) : off (x-y) z = off x z - off y z := by
  simp only [off,Pi.sub_apply,inner_sub_left,Finset.sum_sub_distrib]

theorem off_sub_right (x y z : Fin n → E) : off x (y-z) = off x y - off x z := by
  rw [off_symm,off_sub_left,off_symm y,off_symm z]

theorem quadratic_square (x : Fin n → E) :
    quadratic x = ‖∑ i, x i‖^2 - ∑ i, ‖x i‖^2 := by
  simp only [quadratic,off_identity,real_inner_self_eq_norm_sq]

theorem quadratic_expansion (x y : Fin n → E) :
    quadratic x - quadratic y = 2 * off (x-y) y + quadratic (x-y) := by
  unfold quadratic
  rw [off_sub_left,off_sub_left,off_sub_right,off_sub_right,off_symm y x]
  ring

theorem off_constant (v : E) (y : Fin n → E) :
    off (fun _ => v) y = ((n:ℝ)-1) * ⟪v,∑ i, y i⟫ := by
  rw [off_identity, sum_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← inner_sum]
  ring

theorem cross_product {x y g : Fin n → E} {d : Fin n → ℝ} {m : E}
    (hd : ∀ i, x i - y i = d i • g i - m) :
    off (x-y) y = ∑ i, d i * ⟪g i,rest y i⟫ - ((n:ℝ)-1) * ⟪m,∑ i, y i⟫ := by
  have hh : x-y = (fun i => d i • g i) - (fun _ => m) := funext hd
  rw [hh,off_sub_left, off_constant]
  simp only [off,real_inner_smul_left]

omit [InnerProductSpace ℝ E] in
theorem square_diff (x y : E) : |‖x‖^2 - ‖y‖^2| ≤ (‖x‖+‖y‖) * ‖x-y‖ := by
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖x‖ + ‖y‖)]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (by positivity)

variable {x y g : Fin n → E} {d D : Fin n → ℝ} {m : E} {G M J T B r t : ℝ}

/-- All information on the replacement of a score by its lower endpoint. -/
structure Gap (x y g : Fin n → E) (d D : Fin n → ℝ) (m : E) (G M r : ℝ) : Prop where
  form : ∀ i, x i - y i = d i • g i - m
  small : ∀ i, d i ∈ Set.Icc 0 (D i)
  indicator : ∀ i, D i ^ 2 = D i
  count : ∑ i, D i ≤ M
  bound : ∀ i, ‖g i‖ ≤ G
  mean : ‖m‖ ≤ r
  nonneg : 0 ≤ G

namespace Gap

theorem norm_gap (h : Gap x y g d D m G M r) (i : Fin n) :
    ‖x i - y i‖ ≤ G * D i + r := by
  rw [h.form]
  refine (norm_sub_le _ _).trans (add_le_add ?_ h.mean)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (h.small i).1, mul_comm]
  exact mul_le_mul (h.bound i) (h.small i).2 (h.small i).1 h.nonneg

theorem sum_gap (h : Gap x y g d D m G M r) :
    ∑ i, ‖x i - y i‖ ≤ G * M + n * r := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.norm_gap i)).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_left h.count h.nonneg) _

theorem diag (h : Gap x y g d D m G M r) :
    ∑ i, ‖x i - y i‖^2 ≤ 2 * (G^2 * M + n * r^2) := by
  have hi (i : Fin n) : ‖x i - y i‖^2 ≤ 2 * (G^2 * D i + r^2) := by
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) (h.norm_gap i) 2
    have h₃ := congrArg (G^2 * ·) (h.indicator i)
    dsimp only at h₃
    nlinarith [sq_nonneg (G * D i - r)]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left h.count (sq_nonneg _)) _) (by norm_num)

theorem cross (h : Gap x y g d D m G M r)
    (hJ : 0 ≤ J) (hd : ∀ i, |⟪g i,rest y i⟫| ≤ J) (ht : ‖∑ i, y i‖ ≤ T) :
    |off (x-y) y| ≤ M * J + |(n:ℝ)-1| * (r * T) := by
  rw [cross_product h.form]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hi (i : Fin n) : |d i * ⟪g i,rest y i⟫| ≤ D i * J := by
      rw [abs_mul,abs_of_nonneg (h.small i).1]
      exact mul_le_mul (h.small i).2 (hd i) (abs_nonneg _) ((h.small i).1.trans (h.small i).2)
    exact (Finset.sum_le_sum (fun i _ => hi i)).trans
      (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right h.count hJ)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul h.mean ht (norm_nonneg _) ((norm_nonneg m).trans h.mean))) (abs_nonneg _)

/-- Smooth regime. Only a lower bound on the residual quadratic is needed. -/
theorem lower (h : Gap x y g d D m G M r)
    (hJ : 0 ≤ J) (hd : ∀ i, |⟪g i,rest y i⟫| ≤ J) (ht : ‖∑ i, y i‖ ≤ T) :
    -(2 * (M * J + |(n:ℝ)-1| * (r * T)) + 2 * (G^2 * M + n * r^2)) ≤
      quadratic x - quadratic y := by
  have hdg := h.diag
  have hl := (abs_le.mp (h.cross hJ hd ht)).1
  rw [quadratic_expansion,quadratic_square]
  simp only [Pi.sub_apply]
  linarith [sq_nonneg ‖∑ i, (x i - y i)‖]

theorem diagonal_difference (h : Gap x y g d D m G M r)
    (hB : 0 ≤ B) (hi : ∀ i, ‖y i‖ ≤ B) :
    |∑ i, (‖x i‖^2 - ‖y i‖^2)| ≤
      2*B * (G*M + n*r) + 2 * (G^2*M + n*r^2) := by
  have he (i : Fin n) : ‖x i‖^2 - ‖y i‖^2 =
      2*⟪y i,x i-y i⟫ + ‖x i-y i‖^2 := by
    have hs := norm_add_sq_real (y i) (x i-y i)
    rw [add_comm (y i), sub_add_cancel] at hs
    linarith
  simp_rw [he]
  rw [Finset.sum_add_distrib]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
      (mul_le_mul_of_nonneg_left h.sum_gap (by positivity : 0 ≤ 2*B)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hi i) (norm_nonneg _))) (by norm_num)
  · rw [abs_of_nonneg (by positivity)]
    exact h.diag

theorem difference (h : Gap x y g d D m G M r)
    (hB : 0 ≤ B) (hi : ∀ i, ‖y i‖ ≤ B) (hT : 0 ≤ T)
    (ht : ‖∑ i, x i‖ + ‖∑ i, y i‖ ≤ T) (ht' : ‖∑ i, (x i-y i)‖ ≤ t) :
    |quadratic x - quadratic y| ≤ T*t +
      (2*B * (G*M + n*r) + 2 * (G^2*M + n*r^2)) := by
  rw [quadratic_square,quadratic_square,sub_sub_sub_comm,← Finset.sum_sub_distrib]
  refine (abs_sub _ _).trans (add_le_add ?_ (h.diagonal_difference hB hi))
  rw [Finset.sum_sub_distrib] at ht'
  exact (square_diff _ _).trans (mul_le_mul ht ht' (norm_nonneg _) hT)

end Gap

open MeasureTheory ProbabilityTheory

variable {X S : Type*} [MeasurableSpace X] [MeasurableSpace S] [CompleteSpace E]
  {ν : Measure S} [IsProbabilityMeasure ν] {K : Kernel S ℝ} [IsMarkovKernel K] {F ε τ : ℝ}

def centered (ν : Measure S) (K : Kernel S ℝ) (w : S → E) (a : S → X)
    (τ : ℝ) (φ : X → ℝ) (z : S × ℝ) : E :=
  quantile τ (φ (a z.1)) z.2 • w z.1 - moment ν K w a τ φ

theorem Bracket.gap (b : Bracket X) {w : S → E} (hw : Instruments ν w)
    (h : BoundedDensity K F) (hF : 0 ≤ F) {a : S → X} (ha : Measurable a)
    {φ : X → ℝ} (hφ : Measurable φ) (hτ : τ ∈ Set.Icc (0 : ℝ) 1)
    (hε : 0 ≤ ε) (hle : b.Narrow ε) (hf : b.Contains φ)
    (z : Fin n → S × ℝ) (hG : 0 ≤ G) (hg : ∀ s, ‖w s‖ ≤ G)
    (hM : ∑ i, b.hit a (z i) ≤ M) :
    Gap (centered ν K w a τ φ ∘ z) (centered ν K w a τ b.lo ∘ z)
      (fun i => w (z i).1)
      (fun i => quantile τ (φ (a (z i).1)) (z i).2 - quantile τ (b.lo (a (z i).1)) (z i).2)
      (fun i => b.hit a (z i)) (moment ν K w a τ φ - moment ν K w a τ b.lo) G M (F*ε) := by
  refine ⟨?_, fun i => b.quantile_remainder τ a hf (z i), ?_, hM, fun _ => hg _, ?_, hG⟩
  · intro i
    simp only [Function.comp_apply,centered,sub_smul,sub_sub_sub_comm]
  · intro i
    rcases b.hit_bool a (z i) with hi | hi <;> simp [hi]
  · apply hw.moment_dist h hF ha hφ b.lo_meas hτ hε
    intro x
    rw [abs_of_nonneg (sub_nonneg.mpr (hf.1 x))]
    exact (sub_le_sub (hf.2 x) le_rfl).trans (hle x)

end
end AHT.Power
