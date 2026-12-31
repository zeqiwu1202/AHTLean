import AHT.Common.Spline.Knots
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-! # Spacing after any number of dyadic knot insertions
The endpoints occur once as sites. Repetition in a B-spline knot
vector does not create intervals of positive length. -/
noncomputable section
open Set
namespace AHT.Common.Spline

variable {n q i j : ℕ} {x y : ℝ}

def sites (n : ℕ) : Set ℝ := insert 0 (insert 1 (knot '' Ioc (0:ℕ) n))

def spacing (n : ℕ) : Set ℝ :=
  {h | ∃ a ∈ sites n, ∃ b ∈ sites n, a < b ∧ (∀ z ∈ sites n, a < z → b ≤ z) ∧ b-a = h}

theorem sites_finite (n : ℕ) : (sites n).Finite :=
  (((Set.finite_Ioc 0 n).image knot).insert 1).insert 0

theorem spacing_nonempty (n : ℕ) : (spacing n).Nonempty := by
  let S := sites n ∩ Ioi 0
  have hf : S.Finite := (sites_finite n).inter_of_left _
  have hn : S.Nonempty := ⟨1,Or.inr (Or.inl rfl),mem_Ioi.mpr zero_lt_one⟩
  have hm := hn.csInf_mem hf
  exact ⟨_,0,Or.inl rfl,_,hm.1,hm.2,fun _ hz h => csInf_le hf.bddBelow ⟨hz,h⟩,rfl⟩

theorem fine_site (hq : n < 2^(q+1)) (hx : x ∈ sites n) :
    ∃ i ≤ 2^(q+1), x = grid (q+1) i := by
  rcases hx with rfl|rfl|⟨j,hj,rfl⟩
  · exact ⟨0,Nat.zero_le _,by simp [grid]⟩
  · exact ⟨2^(q+1),le_rfl,by simp [grid]⟩
  obtain ⟨i,hi,he⟩ := on_grid hj.1 (hj.2.trans_lt hq)
  exact ⟨i,hi.2.le,he⟩

theorem coarse_site (hq : 2^q ≤ n+1) (hi : i ∈ Ioo (0:ℕ) (2^q)) :
    grid (q+1) (2*i) ∈ sites n := by
  have he : grid (q+1) (2*i) = grid q i := by
    rw [grid,grid,pow_succ]
    push_cast
    field_simp
  rw [he]
  have hh : grid q i ∈ knot '' Ioo (0:ℕ) (2^q) := by
    rw [grid_full]; exact ⟨i,hi,rfl⟩
  obtain ⟨j,hj,hj'⟩ := hh
  exact Or.inr (Or.inr ⟨j,⟨hj.1,by have := hj.2; omega⟩,hj'⟩)

theorem grid_lt {q i j : ℕ} : grid q i < grid q j ↔ i < j := by
  rw [grid,grid,div_lt_div_iff_of_pos_right (by positivity),Nat.cast_lt]

/-- On an unfinished level each interval is either a half-cell or a full cell. -/
theorem spacing_levels (hl : 2^q ≤ n+1) (hu : n < 2^(q+1)) :
    spacing n ⊆ {(1:ℝ)/2^(q+1),2/2^(q+1)} := by
  rintro _ ⟨a,ha,b,hb,hab,hadj,rfl⟩
  obtain ⟨i,_,rfl⟩ := fine_site hu ha
  obtain ⟨j,hj,rfl⟩ := fine_site hu hb
  have h₁ := grid_lt.mp hab
  have h₂ : j ≤ i+2 := by
    by_contra! h
    let k := i/2+1
    have hik : i < 2*k := by unfold k; omega
    have hkj : 2*k < j := by unfold k; omega
    have hk : k ∈ Ioo (0:ℕ) (2^q) := by
      rw [pow_succ] at hj
      rw [mem_Ioo]
      omega
    exact (grid_lt.mpr hkj).not_ge (hadj _ (coarse_site hl hk) (grid_lt.mpr hik))
  rcases (show j = i+1 ∨ j = i+2 by omega) with rfl|rfl
  · left
    rw [grid,grid,← sub_div]
    push_cast
    ring
  · right
    rw [Set.mem_singleton_iff,grid,grid,← sub_div]
    push_cast
    ring

theorem spacing_bounds (n : ℕ) :
    ∃ h : ℝ, 0 < h ∧ (spacing n).Finite ∧ ∀ t ∈ spacing n, h ≤ t ∧ t ≤ 2*h := by
  let q := Nat.log 2 (n+1)
  have hl : 2^q ≤ n+1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have hu : n < 2^(q+1) := (Nat.lt_succ_self n).trans
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n+1))
  have hh := spacing_levels hl hu
  refine ⟨1/2^(q+1),by positivity,(Set.finite_singleton _ |>.insert _).subset hh,?_⟩
  intro t ht
  have h : 0 < (1:ℝ)/2^(q+1) := by positivity
  have he : (2:ℝ)/2^(q+1) = 2*(1/2^(q+1)) := by ring
  rcases hh ht with rfl|rfl
  · exact ⟨le_rfl,by linarith⟩
  rw [he]
  exact ⟨by linarith,le_rfl⟩

theorem mesh_ratio (n : ℕ) :
    0 < sInf (spacing n) ∧ sSup (spacing n) ≤ 2*sInf (spacing n) := by
  obtain ⟨h,hp,hf,hb⟩ := spacing_bounds n
  have hn := spacing_nonempty n
  have hl := (hb _ (hn.csInf_mem hf)).1
  exact ⟨hp.trans_le hl,(hb _ (hn.csSup_mem hf)).2.trans (by linarith)⟩

end AHT.Common.Spline
