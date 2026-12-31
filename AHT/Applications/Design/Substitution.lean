import AHT.Applications.Design.Derivative

/-! The Gaussian tails preserve the nonnegativity of every
off-diagonal price response on the entire comparison segment. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design.OwnPrice

variable {I : Type} [Fintype I] [DecidableEq I] {o i : I} {p x : I → ℝ} {m a t : ℝ}


def feasible (p x : I → ℝ) := ∀ j, x j-p j ∈ Icc (-3:ℝ) 2

omit [DecidableEq I] in
theorem sign (hp : feasible p x) (hn : Fintype.card I ≤ 26)
    (i j : I) (hm : m ≤ -1) :
    0 ≤ ∫ a, -(a * (weight (value p x a) i * weight (value p x a) j))
      ∂gaussianReal m Logit.variance := by
  have he (a : ℝ) : value p x a = fun j => (x j-p j)+(1+a)*p j := by
    funext j
    unfold value
    ring
  rw [integral_neg,neg_nonneg]
  simp_rw [he]
  exact signed_pair p (fun j => x j-p j) hp hn i j hm

theorem substitutes (hp : feasible p x) (hn : Fintype.card I ≤ 26) (hi : i ≠ o)
    (hm : m ≤ -1) (ht : 0 ≤ t) (hend : -3 ≤ x o-(p o+t)) :
    demand m p x i ≤ demand m (prices p o t) x i := by
  have hj (s : ℝ) (hs : s ∈ Icc (0:ℝ) t) : feasible (prices p o s) x := by
    intro j
    by_cases he : j = o
    · subst j
      simp [prices]
      constructor <;> linarith [hs.1,hs.2,(hp o).2]
    simpa only [prices,if_neg he,add_zero] using hp j
  let f (s : ℝ) := demand m (prices p o s) x i
  have he : Differentiable ℝ f := fun s => (dg hi p x m s).differentiableAt
  have hmon : MonotoneOn f (Icc (0:ℝ) t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) he.continuous.continuousOn
      he.differentiableOn
    intro s hs
    rw [show deriv f s = _ from (dg hi p x m s).deriv]
    exact sign (hj s (interior_subset hs)) hn i o hm
  have hz : prices p o 0 = p := by ext; simp [prices]
  simpa only [f,hz] using hmon (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht

omit [DecidableEq I] in
theorem dominant {y : I → ℝ} (ho : y o-x o < y i-x i)
    (hi : ∀ j, y j-x j ≤ y i-x i) (p : I → ℝ) (m : ℝ) :
    demand m p x i < demand m p y i := by
  apply Logit.integral_strict (int _ _ _ _) (int _ _ _ _)
  intro a
  let r := exp (y i-x i)
  have hmass : mass (value p y a) < r * mass (value p x a) := by
    unfold mass
    rw [Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro j _
      unfold r
      rw [← exp_add]
      apply exp_le_exp.mpr
      unfold value
      linarith [hi j]
    refine ⟨o,Finset.mem_univ o,?_⟩
    unfold r
    rw [← exp_add]
    apply exp_lt_exp.mpr
    unfold value
    linarith
  have hx := (exp_pos _).trans_le (bound (value p x a) i)
  have hy := (exp_pos _).trans_le (bound (value p y a) i)
  have he : exp (value p y a i) = exp (value p x a i)*r := by
    unfold r value
    rw [← exp_add]
    congr 1
    ring
  rw [weight,weight,div_lt_div_iff₀ hx hy,he,mul_assoc]
  exact mul_lt_mul_of_pos_left hmass (exp_pos _)

def average (p x : I → ℝ) (i : I) := (1/2:ℝ)*demand (-3/2) p x i +
  (1/2:ℝ)*demand (-1) p x i

theorem increase {y : I → ℝ} (hp : feasible p x) (hn : Fintype.card I ≤ 26)
    (ht : 0 ≤ t) (hend : -3 ≤ y o-(p o+t))
    (hi : ∃ j, x j ≤ y j)
    (he : average p x = average (prices p o t) y) : x o ≤ y o := by
  by_contra! h
  obtain ⟨j,hj⟩ := hi
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun i => y i-x i)
    ⟨j,Finset.mem_univ j⟩
  have hmax i := hk i (Finset.mem_univ i)
  have hs : y o-x o < y k-x k := by linarith [hmax j]
  have hko : k ≠ o := by rintro rfl; exact (lt_irrefl _ hs)
  have hmore (m : ℝ) (hm : m ≤ -1) : demand m p x k < demand m (prices p o t) y k :=
    (substitutes hp hn hko hm ht (by linarith)).trans_lt (dominant hs hmax _ _)
  have hc := congrFun he k
  unfold average at hc
  linarith only [hc,hmore (-3/2) (by norm_num),hmore (-1) le_rfl]

end AHT.Applications.Design.OwnPrice
