import AHT.LowerBound.Separation
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Concrete instrument profiles as vectors in L² of the uniform law. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound
open Bump

/-- The input geometry of the instrument cubes. The auxiliary cube has
index none. The others all have the same side length. -/
structure Grid (d J : ℕ) where
  domain : Set (Point d)
  pos : 0 < volume.real domain
  i : Fin d
  a : Option (Fin J) → Point d
  side : Option (Fin J) → ℝ
  side_pos : ∀ j, 0 < side j
  contained : ∀ j, cell (a j) (side j) ⊆ domain
  disjoint : ∀ j k, j ≠ k → Disjoint (cell (a j) (side j)) (cell (a k) (side k))
  count : 0 < J
  local_size : ∀ j, side (some j)^d = side none ^ d / J

namespace Grid
variable {d J : ℕ} (G : Grid d J)

def law : Measure (Point d) := (volume G.domain)⁻¹ • volume.restrict G.domain

instance : IsProbabilityMeasure G.law := by
  have h := ENNReal.toReal_pos_iff.mp G.pos
  constructor
  rw [law, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
    ENNReal.inv_mul_cancel h.1.ne' h.2.ne]

theorem average (f : Point d → ℝ) :
    ∫ x, f x ∂G.law = (∫ x in G.domain, f x) / volume.real G.domain := by
  rw [law, integral_smul_measure, smul_eq_mul, Measure.real_def, ENNReal.toReal_inv,
    div_eq_inv_mul]

def b (j : Fin J) := localProfile (G.a (some j)) (G.side (some j))

def u (j : Option (Fin J)) := localOdd G.i (G.a j) (G.side j) (volume.real G.domain)

def bound := oddBound G.i (G.side none) (volume.real G.domain)

theorem b_mem (j : Fin J) : MemLp (G.b j) 2 G.law :=
  (local_smooth _ _).continuous.memLp_of_hasCompactSupport (local_compact _ (G.side_pos _))

theorem u_mem (j : Option (Fin J)) : MemLp (G.u j) 2 G.law :=
  (localOdd_smooth _ _ _ _).continuous.memLp_of_hasCompactSupport
    (localOdd_compact _ _ (G.side_pos _) _)

theorem inner_eq {f g : Point d → ℝ} (hf : MemLp f 2 G.law) (hg : MemLp g 2 G.law) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂G.law := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy, Real.inner_apply]

theorem u_orthonormal :
    Orthonormal ℝ (fun j => (G.u_mem j).toLp (G.u j)) := by
  apply orthonormal_iff_ite.mpr
  intro j k
  rw [G.inner_eq, G.average]
  by_cases h : j = k
  · subst k
    rw [if_pos rfl]
    simp only [← pow_two]
    exact localOdd_norm G.i (G.side_pos j) G.pos (G.contained j)
  rw [if_neg h, u, u, orthogonal_odd G.i (G.side_pos j) (G.side_pos k)
    (G.disjoint j k h), zero_div]

theorem b_mean (j : Fin J) : ∫ x, G.b j x ∂G.law =
    ((G.side none)^d / J * mass d) / volume.real G.domain := by
  rw [G.average, b, local_integral (G.side_pos _) (G.contained _), G.local_size]

theorem u_mean (j : Option (Fin J)) : ∫ x, G.u j x ∂G.law = 0 := by
  rw [G.average, u, localOdd_mean _ _ (G.side_pos _) (G.contained _), zero_div]

theorem u_cross (j : Option (Fin J)) (k : Fin J) :
    ∫ x, G.u j x * G.b k x ∂G.law = 0 := by
  rw [G.average]
  simp only [mul_comm (G.u j _)]
  by_cases h : some k = j
  · subst j
    simp only [u, b, local_inner _ _ (G.side_pos _) (G.contained _), zero_div]
  simp only [u, b, orthogonal_cross G.i (G.side_pos _) (G.side_pos _) (G.disjoint _ _ h),
    zero_div]

/-- A concrete instance of the orthogonality interface in Separation. -/
def profiles : Separation.Profiles J (Lp ℝ 2 G.law) where
  one := (memLp_const (μ := G.law) (p := 2) (1 : ℝ)).toLp _
  b j := (G.b_mem j).toLp _
  u j := (G.u_mem j).toLp _
  orthonormal := G.u_orthonormal
  mean j := by rw [G.inner_eq]; simpa only [mul_one] using G.u_mean j
  cross j k := by rw [G.inner_eq]; exact G.u_cross j k

theorem sum_le_one (x : Point d) : ∑ j, G.b j x ≤ 1 := by
  by_cases h : ∃ j, G.b j x ≠ 0
  · obtain ⟨j,hj⟩ := h
    have hz (k : Fin J) (_ : k ∈ Finset.univ) (hk : k ≠ j) : G.b k x = 0 := by
      exact (local_disjoint (G.side_pos _) (G.side_pos _)
        (G.disjoint (some k) (some j) (by simpa using hk)) x).resolve_right hj
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) hz]
    exact profile_le_one _
  rw [Finset.sum_eq_zero (fun j _ => by_contra fun hx => h ⟨j,hx⟩)]
  exact zero_le_one

theorem local_bound (j : Fin J) (x : Point d) :
    |G.u (some j) x| ≤ G.bound * √J * G.b j x :=
  (localOdd_bound G.i (G.side_pos none) G.pos (by exact_mod_cast G.count)
    (G.local_size j) x).1

theorem aux_bound (x : Point d) : |G.u none x| ≤ G.bound :=
  auxiliary_odd_bound _ _ (G.side_pos none) G.pos x

theorem sum_bound (x : Point d) : |∑ j : Fin J, G.u (some j) x| ≤ G.bound * √J := by
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply le_trans (Finset.sum_le_sum (fun j _ => G.local_bound j x))
  rw [← Finset.mul_sum]
  exact mul_le_of_le_one_right (by unfold bound oddBound; positivity) (G.sum_le_one x)

variable {X : Type*} (A : Design.Regions J X) {ν : ℝ}

def design (ν : ℝ) := Design.p A G.b (fun j => G.u (some j)) G.bound ν

theorem design_pos (hν : 0 ≤ ν) (hν' : ν ≤ 1/4) (x : X) (w : Point d) :
    7/8 ≤ G.design A ν x w :=
  Design.p_lower hν hν' (fun _ => profile_nonneg _) (G.sum_le_one w)
    (fun j => G.local_bound j w)

theorem design_integral (ν : ℝ) (x : X) : ∫ w, G.design A ν x w ∂G.law = 1 :=
  Design.integrate_W (fun j => (G.b_mem j).integrable (by norm_num))
    (fun j => (G.u_mem (some j)).integrable (by norm_num))
    (fun j k => (G.b_mean j).trans (G.b_mean k).symm) (fun j => G.u_mean (some j)) x

theorem response_coeff (hν : 0 ≤ ν) (hν' : ν ≤ 1/4) (w : Point d) :
    |Design.c₀ G.bound * ν / √J * (∑ j : Fin J, G.u (some j) w)| +
      |Design.c₀ G.bound * G.u none w| ≤ 5/32 :=
  Response.coeff_bound (by exact_mod_cast G.count) hν hν' (G.sum_bound w) (G.aux_bound w)

end Grid
end AHT.LowerBound
