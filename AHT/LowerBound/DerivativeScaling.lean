import AHT.LowerBound.Cells

/-! Dilation and disjointness identities for derivatives of every order.
The use of Fréchet derivatives controls all coordinate derivatives simultaneously. -/
noncomputable section
open MeasureTheory Finset
open scoped ContDiff
namespace AHT.LowerBound.Bump

variable {d : ℕ} {f : Point d → ℝ} {s : ℝ}

def derivativeSize (k : ℕ) (f : Point d → ℝ) (x : Point d) :=
  ‖iteratedFDeriv ℝ k f x‖

def energy (k : ℕ) (f : Point d → ℝ) := ∫ x, derivativeSize k f x ^ 2

theorem energy_nonneg (k : ℕ) (f : Point d → ℝ) : 0 ≤ energy k f :=
  integral_nonneg fun _ => sq_nonneg _

theorem derivative_integrable (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (k : ℕ) :
    Integrable (fun x => derivativeSize k f x ^ 2) volume := by
  have h := (contDiff_infty.mp hf k).continuous_iteratedFDeriv (m := k) le_rfl
  apply (h.norm.pow _).integrable_of_hasCompactSupport
  simp only [pow_two]
  exact ((hc.iteratedFDeriv (𝕜 := ℝ) k).norm).mul_left

theorem derivative_bounded (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, derivativeSize k f x ≤ C := by
  obtain ⟨C,hC⟩ := (hc.iteratedFDeriv k).exists_bound_of_continuous
    ((contDiff_infty.mp hf k).continuous_iteratedFDeriv (m := k) le_rfl)
  exact ⟨C,(norm_nonneg _).trans (hC 0),hC⟩

def dilate (f : Point d → ℝ) (a : Point d) (s c : ℝ) (x : Point d) :=
  c * f (coord a s x)

theorem dilate_smooth (hf : ContDiff ℝ ∞ f) (a : Point d) (s c : ℝ) :
    ContDiff ℝ ∞ (dilate f a s c) :=
  contDiff_const.mul (hf.comp (coord_smooth a s))

theorem derivative_dilate (hf : ContDiff ℝ ∞ f) (hs : 0 < s)
    (a : Point d) (c : ℝ) (k : ℕ) (x : Point d) :
    derivativeSize k (dilate f a s c) x =
      |c| * (s⁻¹)^k * derivativeSize k f (coord a s x) := by
  have h := contDiff_infty.mp (hf.comp (coord_smooth a s)) k
  have he : iteratedFDeriv ℝ k (f ∘ coord a s) x =
      (s⁻¹)^k • iteratedFDeriv ℝ k f (coord a s x) := by
    rw [show f ∘ coord a s = fun z => (fun v => f (s⁻¹ • v)) (z-a) from rfl,
      iteratedFDeriv_comp_sub (f := fun v => f (s⁻¹ • v)),
      iteratedFDeriv_comp_const_smul s⁻¹ (contDiff_infty.mp hf k)]
    rfl
  unfold derivativeSize
  rw [show dilate f a s c = c • (f ∘ coord a s) from rfl,
    iteratedFDeriv_const_smul_apply h.contDiffAt,he,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (s⁻¹)^k),mul_assoc]

theorem energy_dilate (hf : ContDiff ℝ ∞ f) (hs : 0 < s)
    (a : Point d) (c : ℝ) (k : ℕ) :
    energy k (dilate f a s c) = c^2 * ((s⁻¹)^k)^2 * (s^d * energy k f) := by
  unfold energy
  simp only [derivative_dilate hf hs,mul_pow,sq_abs,integral_const_mul]
  rw [coord_integral (fun x => derivativeSize k f x ^ 2) a hs]

variable {ι : Type*} [Fintype ι] {g : ι → Point d → ℝ} {S : ι → Set (Point d)}

theorem derivative_sum (hg : ∀ i, ContDiff ℝ ∞ (g i)) (k : ℕ) (x : Point d) :
    iteratedFDeriv ℝ k (fun t => ∑ i, g i t) x = ∑ i, iteratedFDeriv ℝ k (g i) x :=
  iteratedFDeriv_fun_sum_apply (fun i _ => (contDiff_infty.mp (hg i) k).contDiffAt)

omit [Fintype ι] in
theorem derivative_outside (hs : ∀ i, tsupport (g i) ⊆ S i)
    {i : ι} {x : Point d} (hx : x ∉ S i) (k : ℕ) :
    iteratedFDeriv ℝ k (g i) x = 0 := by
  by_contra hn
  exact hx (hs i (support_iteratedFDeriv_subset k hn))

theorem derivative_sum_size (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hs : ∀ i, tsupport (g i) ⊆ S i) (hd : Pairwise (Function.onFun Disjoint S))
    (k : ℕ) (x : Point d) :
    derivativeSize k (fun t => ∑ i, g i t) x = ∑ i, derivativeSize k (g i) x := by
  unfold derivativeSize
  rw [derivative_sum hg]
  by_cases h : ∃ i, x ∈ S i
  · obtain ⟨i,hi⟩ := h
    have hn (j : ι) (hj : j ≠ i) :=
      derivative_outside hs (show x ∉ S j from fun hz => Set.disjoint_left.mp (hd hj) hz hi) k
    rw [sum_eq_single i (fun j _ hj => hn j hj) (by simp),
      sum_eq_single i (fun j _ hj => by rw [hn j hj,norm_zero]) (by simp)]
  push Not at h
  simp [derivative_outside hs (h _) k]

theorem derivative_sum_power (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (hs : ∀ i, tsupport (g i) ⊆ S i) (hd : Pairwise (Function.onFun Disjoint S))
    (k : ℕ) (x : Point d) :
    derivativeSize k (fun t => ∑ i, g i t) x ^ 2 = ∑ i, derivativeSize k (g i) x ^ 2 := by
  rw [derivative_sum_size hg hs hd,pow_two,sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases h : x ∈ S i
  · have hn (j : ι) (hj : j ≠ i) :=
      derivative_outside hs (show x ∉ S j from fun hz => Set.disjoint_left.mp (hd hj) hz h) k
    unfold derivativeSize
    rw [sum_eq_single i (fun j _ hj => by rw [hn j hj,norm_zero]) (by simp),pow_two]
  simp [derivativeSize,derivative_outside hs h k]

theorem energy_sum (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hc : ∀ i, HasCompactSupport (g i))
    (hs : ∀ i, tsupport (g i) ⊆ S i) (hd : Pairwise (Function.onFun Disjoint S))
    (k : ℕ) :
    energy k (fun t => ∑ i, g i t) = ∑ i, energy k (g i) := by
  unfold energy
  simp only [derivative_sum_power hg hs hd]
  exact integral_finsetSum _ (fun i _ => derivative_integrable (hg i) (hc i) k)

end AHT.LowerBound.Bump
