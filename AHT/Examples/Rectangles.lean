import AHT.Examples.ShapeExtension
import Mathlib.Order.Interval.Set.Infinite

/-! # Choosing separated coordinate boxes inside an open rectangle -/

open Finset Metric AHT.LowerBound
noncomputable section
namespace AHT.Examples.Box
open Bump

variable {I : Type*} [Fintype I]

theorem distinct {J : I → Set ℝ} (hJ : ∀ i, (J i).Infinite) :
    ∃ c : I → ℝ, Function.Injective c ∧ ∀ i, c i ∈ J i := by
  classical
  have h (s : Finset I) : ∃ f : I → ℝ, Set.InjOn f s ∧ ∀ i ∈ s, f i ∈ J i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨f,hf,hs⟩ := ih
      obtain ⟨y,hy,hz⟩ := (hJ i).exists_notMem_finset (s.image f)
      have hn (j : I) (hj : j ∈ s) : y ≠ f j := by
        rintro rfl
        exact hz (mem_image_of_mem _ hj)
      refine ⟨Function.update f i y,?_,?_⟩
      · intro j hj k hk he
        rw [mem_coe,mem_insert] at hj hk
        rcases hj with rfl|hj <;> rcases hk with rfl|hk
        · rfl
        · rw [Function.update_self,Function.update_of_ne (ne_of_mem_of_not_mem hk hi)] at he
          exact (hn _ hk he).elim
        · rw [Function.update_self,Function.update_of_ne (ne_of_mem_of_not_mem hj hi)] at he
          exact (hn _ hj he.symm).elim
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi),
            Function.update_of_ne (ne_of_mem_of_not_mem hk hi)] at he
          exact hf hj hk he
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · simpa using hy
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
      exact hs _ hj
  obtain ⟨c,hc,hm⟩ := h univ
  exact ⟨c,fun i j hij => hc (mem_univ i) (mem_univ j) hij,fun i => hm i (mem_univ _)⟩

theorem disjoint_coordinates {a b : I → ℝ} (h : ∀ i, a i < b i) :
    ∃ (c r : I → ℝ), (∀ i, 0 < r i) ∧
      (∀ i, closedBall (c i) (r i) ⊆ Set.Ioo (a i) (b i)) ∧
      ∀ i j, i ≠ j → Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j)) := by
  obtain ⟨c,hc,hmem⟩ := distinct (J := fun i => Set.Ioo (a i) (b i))
    (fun i => Set.Ioo_infinite (h i))
  obtain ⟨W,hw,hd⟩ := (Set.finite_range c).t2_separation
  have hU (i : I) := (isOpen_Ioo.inter (hw (c i)).2).mem_nhds
    (show c i ∈ Set.Ioo (a i) (b i) ∩ W (c i) from ⟨hmem i,(hw _).1⟩)
  choose r hr hsub using fun i => nhds_basis_closedBall.mem_iff.mp (hU i)
  refine ⟨c,r,hr,fun i => (hsub i).trans Set.inter_subset_left,?_⟩
  intro i j hij
  exact (hd (Set.mem_range_self i) (Set.mem_range_self j) (hc.ne hij)).mono
    ((hsub i).trans Set.inter_subset_right) ((hsub j).trans Set.inter_subset_right)

variable {m : ℕ}

def total (m : ℕ) : Point m →L[ℝ] ℝ := ∑ i, ContinuousLinearMap.proj i

theorem total_apply (x : Point m) : total m x = ∑ i, x i := by
  simp [total,ContinuousLinearMap.sum_apply]

theorem total_axis (i : Fin m) : total m (Shape.axis i) = 1 := by
  simp [total_apply,Shape.axis,Pi.single_apply]

def lower (a b : ℝ) := Set.Ioo ((3*a+b)/4) ((2*a+b)/3)
def upper (a b : ℝ) := Set.Ioo ((a+2*b)/3) ((a+3*b)/4)

theorem intervals {a b : ℝ} (h : a < b) :
    (lower a b).Nonempty ∧ (upper a b).Nonempty ∧
      (∀ t ∈ closure (lower a b), t ∈ Set.Ioo a b ∧ t < (a+b)/2) ∧
      (∀ t ∈ closure (upper a b), t ∈ Set.Ioo a b ∧ (a+b)/2 < t) := by
  refine ⟨Set.nonempty_Ioo.mpr (by linarith), Set.nonempty_Ioo.mpr (by linarith),?_,?_⟩
  · intro t ht
    have h' := (closure_minimal Set.Ioo_subset_Icc_self isClosed_Icc) ht
    unfold lower at ht
    rw [Set.mem_Icc] at h'
    exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
  intro t ht
  have h' := (closure_minimal Set.Ioo_subset_Icc_self isClosed_Icc) ht
  rw [Set.mem_Icc] at h'
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

theorem separated_sum [Nonempty (Fin m)] {a b : Point m} (h : ∀ i, a i < b i) :
    let c := ∑ i, (a i + b i) / 2
    let S := Set.univ.pi (fun i => Set.Ioo (a i) (b i))
    let D := Set.univ.pi (fun i => lower (a i) (b i))
    let U := Set.univ.pi (fun i => upper (a i) (b i))
    D.Nonempty ∧ U.Nonempty ∧ closure D ⊆ S ∧ closure U ⊆ S ∧
      (∀ x ∈ closure D, total m x < c) ∧ (∀ x ∈ closure U, c < total m x) := by
  intro c S D U
  have hd (x : Point m) (hx : x ∈ closure D) : ∀ i, x i ∈ closure (lower (a i) (b i)) := by
    rw [show D = Set.univ.pi (fun i => lower (a i) (b i)) from rfl, closure_pi_set] at hx
    exact Set.mem_univ_pi.mp hx
  have ht (x : Point m) (hx : x ∈ closure U) : ∀ i, x i ∈ closure (upper (a i) (b i)) := by
    rw [show U = Set.univ.pi (fun i => upper (a i) (b i)) from rfl, closure_pi_set] at hx
    exact Set.mem_univ_pi.mp hx
  have hl (x : Point m) (hx : x ∈ closure D) (i : Fin m) :=
    (intervals (h i)).2.2.1 (x i) (hd x hx i)
  have hu (x : Point m) (hx : x ∈ closure U) (i : Fin m) :=
    (intervals (h i)).2.2.2 (x i) (ht x hx i)
  choose y hy using fun i => (intervals (h i)).1
  choose z hz using fun i => (intervals (h i)).2.1
  refine ⟨⟨y,Set.mem_univ_pi.mpr hy⟩,⟨z,Set.mem_univ_pi.mpr hz⟩,
    fun x hx => Set.mem_univ_pi.mpr fun i => (hl x hx i).1,
    fun x hx => Set.mem_univ_pi.mpr fun i => (hu x hx i).1,?_,?_⟩
  · intro x hx
    rw [total_apply]
    exact sum_lt_sum_of_nonempty univ_nonempty fun i _ => (hl x hx i).2
  intro x hx
  rw [total_apply]
  exact sum_lt_sum_of_nonempty univ_nonempty fun i _ => (hu x hx i).2

end AHT.Examples.Box
