import AHT.Applications.Design.Weights
import AHT.Applications.Design.Mixed

/-! Negative price coefficients offset the positive tail of both
untruncated Gaussians. The comparison uses a nonlinear change of
variable on the positive half-line. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design

namespace OwnPrice
variable {I : Type} [Fintype I] {a t : ℝ}

def left (x : ℝ) := (1+x)⁻¹-1
def slope (x : ℝ) := -((1+x)^2)⁻¹
def angle (x : ℝ) := 1-((1+x)^2)⁻¹

theorem left_eq (ha : 0 < a) : left a = -a/(1+a) := by
  have h : 0 < 1+a := by linarith
  unfold left
  field_simp
  ring

theorem left_range (ha : 0 < a) : left a ∈ Icc (-a) 0 := by
  rw [left_eq ha]
  exact ⟨(le_div_iff₀ (by positivity)).mpr (by nlinarith),
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)⟩

theorem angle_range (ha : 0 < a) : angle a ∈ Icc (0:ℝ) 1 ∧ angle a ≤ 2*a := by
  have h : 1 ≤ (1+a)^2 := by nlinarith
  unfold angle
  refine ⟨⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ h),sub_le_self _ (by positivity)⟩,?_⟩
  rw [sub_le_comm,← one_div,le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg a,pow_pos ha 3]

omit [Fintype I] in
theorem blend_eq (p r : I → ℝ) (ha : 0 < a) :
    (fun i => r i + (1+left a)*p i) = blend (fun i => r i + (1+a)*p i) r (angle a) := by
  have h : 0 < 1+a := by positivity
  funext i
  unfold left angle blend
  field_simp
  ring

def prob (p r : I → ℝ) (i : I) (a : ℝ) := weight (fun j => r j + (1+a)*p j) i

def pair (p r : I → ℝ) (i j : I) (a : ℝ) := prob p r i a * prob p r j a

theorem share_bound (p r : I → ℝ) (ha : 0 < a) (hr : ∀ j, r j ∈ Icc (-3:ℝ) 2)
    (hn : Fintype.card I ≤ 26) (i : I) :
    prob p r i a ≤ exp (18*a)*prob p r i (left a) := by
  unfold prob
  rw [blend_eq p r ha,← div_le_iff₀' (exp_pos _),div_eq_inv_mul,← exp_neg]
  apply le_trans _ (contraction _ r (angle_range ha).1 hr hn i)
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [(angle_range ha).2]))
    (positive _ _).le

theorem pair_bound (p r : I → ℝ) (ha : 0 < a) (hr : ∀ j, r j ∈ Icc (-3:ℝ) 2)
    (hn : Fintype.card I ≤ 26) (i j : I) :
    pair p r i j a ≤ exp (36*a)*pair p r i j (left a) := by
  rw [pair,pair,show 36*a = 18*a+18*a by ring,exp_add,mul_mul_mul_comm]
  exact mul_le_mul (share_bound p r ha hr hn i) (share_bound p r ha hr hn j)
    (positive _ _).le (mul_nonneg (exp_pos _).le (positive _ _).le)

def pdf (m a : ℝ) := gaussianPDFReal m Logit.variance a

theorem pdf_compare {m : ℝ} (hm : m ≤ -1) (ha : 0 < a) :
    exp (39*a) * pdf m a ≤ pdf m (left a) := by
  unfold pdf gaussianPDFReal
  rw [mul_left_comm,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  obtain ⟨hl,hu⟩ := left_range ha
  norm_num [Logit.variance]
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ a-left a by linarith),
    sq_le_sq' hl (show left a ≤ a by linarith)]

theorem jacobian (ha : 0 < a) : a ≤ |slope a| * (-left a) * exp (3*a) := by
  rw [left_eq ha,neg_div,neg_neg,slope,abs_neg,abs_of_pos (by positivity),
    show 3*a = (↑(3:ℕ):ℝ)*a by norm_num,exp_nat_mul]
  calc
    a = ((1+a)^2)⁻¹ * (a/(1+a)) * (1+a)^3 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith [add_one_le_exp a]) _) (by positivity)

theorem net (p r : I → ℝ) (hr : ∀ j, r j ∈ Icc (-3:ℝ) 2)
    (hn : Fintype.card I ≤ 26) (i j : I) {m : ℝ} (hm : m ≤ -1) (ha : 0 < a) :
    pdf m a * (a * pair p r i j a) ≤
      -(|slope a| * (pdf m (left a) * (left a * pair p r i j (left a)))) := by
  have hp (x : ℝ) : 0 ≤ pair p r i j x := mul_nonneg (positive _ _).le (positive _ _).le
  have hj : 0 ≤ |slope a| * (-left a) :=
    mul_nonneg (abs_nonneg _) (neg_nonneg.mpr (left_range ha).2)
  calc
    _ ≤ pdf m a * ((|slope a| * (-left a) * exp (3*a)) *
        (exp (36*a)*pair p r i j (left a))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (jacobian ha) (pair_bound p r ha hr hn i j) (hp a)
          (mul_nonneg hj (exp_pos _).le)) (gaussianPDFReal_nonneg _ _ _)
    _ = exp (39*a) * pdf m a * (|slope a| * (-left a) * pair p r i j (left a)) := by
      rw [show 39*a = 3*a+36*a by ring,exp_add]
      ring
    _ ≤ pdf m (left a) * (|slope a| * (-left a) * pair p r i j (left a)) :=
      mul_le_mul_of_nonneg_right (pdf_compare hm ha) (mul_nonneg hj (hp _))
    _ = _ := by ring

end OwnPrice
end AHT.Applications.Design
