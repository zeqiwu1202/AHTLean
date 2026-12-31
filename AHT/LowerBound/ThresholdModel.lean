import AHT.LowerBound.ThresholdDensity
import AHT.LowerBound.ThresholdRisk
import AHT.LowerBound.Identification

/-! Threshold experiment with independent structural and instrument laws.
We use the grid, placement, bounds and quantile from Model. Its dependent
design and its response kernel are not used here. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound.Threshold
open Response Design Bump

variable {d J L : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P : Model d J μ} {Q : Pair L} {cD : ℝ}

structure Setting (P : Model d J μ) (Q : Pair L) (cD : ℝ) where
  δ : ℝ
  pos : 0 < δ
  small : 5 * δ / P.V ≤ P.C
  cpos : 0 < cD
  cone : cD ≤ 1
  a : Fin J → X → ℝ
  measurable : ∀ j, Measurable (a j)
  nonneg : ∀ j x, 0 ≤ a j x
  support : ∀ j x, x ∉ P.A.E₁ j → a j x = 0
  height : ∀ j x, P.h₀ x + 2 * a j x ≤ P.B
  mass : ∀ j, ∫ x, a j x ∂μ = δ / (P.V * J)
  displacement : ∫ x in P.A.geo, |P.t x| ∂μ = δ*Q.Δ/(4*P.V)

namespace Setting
variable (F : Setting P Q cD) (θ : Fin J → ℝ) (x : X) (w : Point d)

def active (P : Model d J μ) := P.A.aux ∪ P.A.geo ∪ ⋃ j, P.A.E₁ j

def H₀ (P : Model d J μ) (x : X) (w : Point d) (y : ℝ) :=
  ind (active P) x * (y - P.h₀ x) +
    P.G.remSlope w * (ind P.A.geo x * |y - P.h₀ x - P.t x|)

def H (y : ℝ) := H₀ P x w y + P.G.remSlope w *
  ∑ j, θ j * clip (P.h₀ x) (F.a j x) y

def offset := (4 * F.δ - P.G.remSlope w * F.δ * Q.center cD) / P.V

def direction (j : Fin J) (y : ℝ) := D (P.h₀ x) (F.a j x) (P.G.remSlope w) P.c P.B y

def f (y : ℝ) := density (H₀ P x w) P.τ P.c (F.offset w) P.B y +
  ∑ j, θ j * F.direction x w j y

theorem slope_bound (P : Model d J μ) (w : Point d) : |P.G.remSlope w| ≤ 1/8 := by
  rw [Grid.remSlope,abs_mul,abs_of_pos (c₀_pos _)]
  exact (mul_le_mul_of_nonneg_left (P.G.aux_bound w) (c₀_pos _).le).trans (c₀_bound _)

theorem first_linear {j : Fin J} (hx : x ∈ P.A.E₁ j) (w : Point d) :
    H₀ P x w = fun y => y - P.h₀ x := by
  have ha : x ∈ active P := Or.inr (Set.mem_iUnion.mpr ⟨j,hx⟩)
  have hg : x ∉ P.A.geo := fun h =>
    Set.disjoint_left.mp (P.A.away j) (Or.inr h) (P.A.first j hx)
  funext y
  simp [H₀, ind, ha, hg]

theorem active_map (hx : x ∈ active P) :
    H₀ P x w = perturbed (P.h₀ x) (P.h₀ x + P.t x) 0 0
      (P.G.remSlope w * ind P.A.geo x) := by
  funext y
  simp only [H₀, show ind (active P) x = 1 by simp [ind,hx], one_mul, perturbed,
    zero_mul,add_zero,excess,sub_zero,max_eq_left (abs_nonneg (_:ℝ)),sub_add_eq_sub_sub]
  ring

theorem inactive_map (hx : x ∉ active P) : H₀ P x w = fun _ => 0 := by
  have hg : x ∉ P.A.geo := fun h => hx (Or.inl (Or.inr h))
  funext y
  simp [H₀, ind, hx, hg]

theorem coeff_small (P : Model d J μ) (w : Point d) (x : X) :
    |(0:ℝ)| + |P.G.remSlope w * ind P.A.geo x| ≤ 1/4 := by
  rw [abs_zero,zero_add,abs_mul,abs_of_nonneg (ind_bounds _ _).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (ind_bounds _ _).2).trans
    ((slope_bound P w).trans (by norm_num))

theorem regular (P : Model d J μ) (x : X) (w : Point d) : Regular (H₀ P x w) := by
  by_cases hx : x ∈ active P
  · rw [active_map x w hx]
    exact regular_perturbed _ _ _ _ _ (coeff_small _ _ _)
  rw [inactive_map x w hx]
  exact regular_zero

theorem H₀_bound (P : Model d J μ) (x : X) (w : Point d)
    {y : ℝ} (hy : |y| ≤ P.B) : |H₀ P x w y| ≤ P.C := by
  by_cases hx : x ∈ active P
  · have hu : |y - P.h₀ x| ≤ 2 * P.B := (abs_sub _ _).trans (by linarith [P.h₀_bdd x])
    have ht : |P.h₀ x + P.t x - P.h₀ x| ≤ P.T := by simpa using P.t_bdd x
    rw [active_map x w hx]
    have hh := abs_sub_le
      (perturbed (P.h₀ x) (P.h₀ x + P.t x) 0 0 (P.G.remSlope w * ind P.A.geo x) y)
      (y-P.h₀ x) 0
    simp only [sub_zero] at hh
    unfold Model.C
    linarith [perturbed_size (coeff_small P w x) (le_refl (0:ℝ)) hu ht,
      P.K₀, P.K₁, P.B₀, P.T₀]
  rw [inactive_map x w hx,abs_zero]
  exact P.C_pos.le

theorem offset_bound : |F.offset w| ≤ P.C := by
  have hL : |Q.center cD| ≤ 1 := by
    rw [abs_le]
    unfold Pair.center
    have hc := F.cpos
    have hu := Q.center_lower F.cone
    unfold Pair.center at hu
    exact ⟨by linarith,by linarith [abs_le_one Q.η Q.right,mul_pos hc Q.Δ_pos]⟩
  rw [offset, abs_div,abs_of_pos P.V₀]
  apply le_trans _ F.small
  apply div_le_div_of_nonneg_right _ P.V₀.le
  apply (abs_sub _ _).trans
  rw [abs_of_pos (mul_pos (by norm_num : (0:ℝ)<4) F.pos),abs_mul,abs_mul,abs_of_pos F.pos]
  linarith [mul_le_of_le_one_right (mul_nonneg (abs_nonneg (P.G.remSlope w)) F.pos.le) hL,
    mul_le_mul_of_nonneg_right (slope_bound P w) F.pos.le,F.pos]

theorem away {j k : Fin J} (hx : x ∈ P.A.E₁ j) (h : k ≠ j) : F.a k x = 0 :=
  F.support k x (fun hy => Set.disjoint_left.mp (P.A.disjoint k j h)
    (P.A.first k hy) (P.A.first j hx))

theorem first_density {j : Fin J} (hx : x ∈ P.A.E₁ j) (y : ℝ) :
    F.f θ x w y = density (fun u => u-P.h₀ x) P.τ P.c (F.offset w) P.B y +
      θ j * F.direction x w j y := by
  rw [f,first_linear x hx, sum_eq_single_of_mem j (mem_univ j)]
  intro k _ hk
  rw [direction,F.away x hx hk,D_zero,mul_zero]

theorem integral : ∫ y, F.f θ x w y = 1 := by
  have hi (j : Fin J) (_ : j ∈ univ) : Integrable (fun y => θ j * F.direction x w j y) volume :=
    (D_integrable _ _ _ _ _).const_mul _
  unfold f
  rw [integral_add (density_integrable (regular _ _ _) P.B₀.le)
    (integrable_finsetSum _ hi), integral_finsetSum _ hi,
    density_integral (regular _ _ _) P.B₀.le]
  simp only [direction,integral_const_mul,D_total (F.nonneg _ _),mul_zero,sum_const_zero,
    add_zero]

theorem f_integrable : Integrable (F.f θ x w) volume := by
  by_contra hi
  have h := F.integral θ x w
  rw [integral_undef hi] at h
  exact zero_ne_one h

theorem cdf_eq {y : ℝ} (hy : |y| ≤ P.B) :
    ∫ z in Set.Iic y, F.f θ x w z = cdf (F.H θ x w) P.τ P.c (F.offset w) y := by
  have hi (j : Fin J) (_ : j ∈ univ) :
      Integrable (fun z => θ j * F.direction x w j z) (volume.restrict (Set.Iic y)) :=
    (D_integrable _ _ _ _ _).restrict.const_mul _
  have hy' : y ∈ Set.Icc (-P.B) P.B := abs_le.mp hy
  unfold f
  rw [integral_add (density_integrable (regular _ _ _) P.B₀.le).restrict
    (integrable_finsetSum _ hi), integral_finsetSum _ hi, density_cdf (regular _ _ _) hy']
  simp only [direction,integral_const_mul,D_cdf hy' (F.nonneg _ _),cdf,H,← mul_assoc]
  simp only [mul_assoc,mul_left_comm (θ _),← mul_sum]
  ring

theorem f_bounds (hθ : Box θ) (y : ℝ) :
    F.f θ x w y ∈ Set.Icc 0 (max 1 (3*P.c/2)) := by
  have hl : |-P.B| ≤ P.B := by rw [abs_neg,abs_of_pos P.B₀]
  have hr : |P.B| ≤ P.B := (abs_of_pos P.B₀).le
  by_cases hx : ∃ j, x ∈ P.A.E₁ j
  · obtain ⟨j,hj⟩ := hx
    have h₁ := (abs_le.mp (P.h₀_bdd x)).1
    have h₂ := F.height j x
    have ht := abs_le.mpr (hθ j)
    have hi (z : ℝ) (hz : |z| ≤ P.B) :
        cdf (localMap (P.h₀ x) (F.a j x) (P.G.remSlope w) (θ j))
          P.τ P.c (F.offset w) z ∈ Set.Icc 0 1 :=
      cdf_mem P.τ₀ P.τ₁ P.V₀ P.C_pos (F.offset_bound w)
        ((local_size (F.nonneg j x) h₁ h₂ (slope_bound P w) ht hz).trans (by
          unfold Model.C
          linarith [P.K₀,P.K₁,P.T₀]))
    rw [F.first_density θ x w hj]
    exact local_bounds (F.nonneg j x) h₁ h₂ (slope_bound P w) ht P.c_pos.le
      (hi _ hl) (hi _ hr) _
  have h (j : Fin J) : F.direction x w j y = 0 := by
    rw [direction,F.support j x (not_exists.mp hx j),D_zero]
  simp only [f,h,mul_zero,sum_const_zero,add_zero]
  exact density_bounds (regular P x w) P.B₀.le P.c_pos.le
    (cdf_mem P.τ₀ P.τ₁ P.V₀ P.C_pos (F.offset_bound w) (H₀_bound P x w hl))
    (cdf_mem P.τ₀ P.τ₁ P.V₀ P.C_pos (F.offset_bound w) (H₀_bound P x w hr)) y

theorem update (j : Fin J) (t y : ℝ) :
    F.f (Function.update θ j t) x w y =
      F.f (Function.update θ j 0) x w y + t * F.direction x w j y := by
  unfold f
  have he : (∑ k, Function.update θ j t k * F.direction x w k y) -
      (∑ k, Function.update θ j 0 k * F.direction x w k y) = t * F.direction x w j y := by
    rw [← sum_sub_distrib,sum_eq_single_of_mem j (mem_univ j)]
    · simp
    intro k _ hk
    rw [Function.update_of_ne hk, Function.update_of_ne hk, sub_self]
  linarith only [he]

end Setting
end AHT.LowerBound.Threshold
