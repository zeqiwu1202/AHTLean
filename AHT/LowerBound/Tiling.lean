import AHT.LowerBound.Instruments
import AHT.LowerBound.Resolution

/-! Two disjoint cubes in the available open set. Index the local cubes
by a finite product of equally spaced coordinates. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound
open Bump

variable {d J n : ℕ} {U : Set (Point d)}

structure Window (U : Set (Point d)) where
  i : Fin d
  a : Point d
  b : Point d
  s : ℝ
  pos : 0 < s
  local_sub : cell a s ⊆ U
  aux_sub : cell b s ⊆ U
  apart : Disjoint (cell a s) (cell b s)

theorem window_exists (hd : 0 < d) (h : (interior U).Nonempty) : Nonempty (Window U) := by
  obtain ⟨c,hc⟩ := h
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp isOpen_interior _ hc
  let i : Fin d := ⟨0,hd⟩
  let s := ε/8
  let a := fun k => c k - s
  let b := fun k => a k + if k = i then 4*s else 0
  have h₁ : 0 < s := by unfold s; positivity
  have hs (u : Point d) (hu : ∀ k, a k ≤ u k ∧ u k ≤ a k + 4*s) : cell u (2*s) ⊆ U := by
    intro x hx
    apply interior_subset (hb _)
    rw [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff hε]
    intro k
    rw [Pi.sub_apply,Real.norm_eq_abs,abs_lt]
    have hp := hu k
    have hq := hx k trivial
    dsimp only [a,s] at hp hq
    constructor <;> linarith [hp.1,hp.2,hq.1,hq.2]
  refine ⟨i,a,b,2*s,by positivity,hs a ?_,hs b ?_,?_⟩
  · intro k
    exact ⟨le_rfl,by linarith⟩
  · intro k
    unfold b
    split <;> constructor <;> linarith
  rw [Set.disjoint_left]
  intro x hx hy
  have hp := (hx i trivial).2
  have hq := (hy i trivial).1
  simp only [b,if_pos] at hq
  linarith

structure Tiling (U : Set (Point d)) (J : ℕ) extends Window U where
  n : ℕ
  n_pos : 0 < n
  card : J = n^d

namespace Window
def split (W : Window U) (hn : 0 < n) (hJ : J = n^d) : Tiling U J :=
  ⟨W,n,hn,hJ⟩

def dyadic (W : Window U) {D : ℕ} (m : ℕ) (hD : D = d*m) (a b : ℝ) :
    Tiling U (Resolution.cells D b a) :=
  W.split (show 0 < 2 ^ (m * Resolution.level D b a) by positivity) (by
    rw [Resolution.cells,← pow_mul]
    congr 1
    rw [hD]
    ring)

end Window

namespace Tiling
variable (T : Tiling U J)

def index : Fin J ≃ (Fin d → Fin T.n) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_fun,
    Fintype.card_fin,Fintype.card_fin]; exact T.card)

def width := T.s / T.n

def corner (j : Fin J) (i : Fin d) := T.a i + (T.index j i).val * T.width

include T in
theorem count : 0 < J := by
  rw [T.card]
  exact pow_pos T.n_pos _

theorem width_pos : 0 < T.width :=
  div_pos T.pos (by exact_mod_cast T.n_pos)

theorem width_power : T.width^d = T.s^d / J := by
  rw [width,div_pow,← Nat.cast_pow,← T.card]

theorem within (j : Fin J) : cell (T.corner j) T.width ⊆ cell T.a T.s := by
  intro x hx i _
  have hp := T.width_pos
  have he : (T.n:ℝ) * T.width = T.s := by
    have hn : 0 < (T.n:ℝ) := by exact_mod_cast T.n_pos
    rw [width,mul_div_cancel₀ _ hn.ne']
  have hk : ((T.index j i).val:ℝ) + 1 ≤ T.n := by exact_mod_cast (T.index j i).isLt
  have hl := mul_le_mul_of_nonneg_right hk hp.le
  have hh := hx i trivial
  unfold corner at hh
  exact ⟨lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hh.1,
    by linarith [hh.2]⟩

theorem disjoint (j k : Fin J) (hne : j ≠ k) :
    Disjoint (cell (T.corner j) T.width) (cell (T.corner k) T.width) := by
  rw [Set.disjoint_left]
  intro x hx hy
  apply hne
  apply T.index.injective
  funext i
  have hf (a b : Fin J) (ha : x ∈ cell (T.corner a) T.width)
      (hb : x ∈ cell (T.corner b) T.width) : T.index a i ≤ T.index b i := by
    by_contra! h
    have hk : ((T.index b i).val:ℝ) + 1 ≤ (T.index a i).val := by exact_mod_cast h
    have hp := mul_le_mul_of_nonneg_right hk T.width_pos.le
    have h₁ := (ha i trivial).1
    have h₂ := (hb i trivial).2
    unfold corner at h₁ h₂
    linarith
  exact le_antisymm (hf j k hx hy) (hf k j hy hx)

def grid {D : Set (Point d)} (hD : 0 < volume.real D) (hU : U ⊆ D) : Grid d J where
  domain := D
  pos := hD
  i := T.i
  a j := Option.elim j T.b T.corner
  side j := Option.elim j T.s (fun _ => T.width)
  side_pos j := by cases j; exact T.pos; exact T.width_pos
  contained j := by
    cases j with
    | none => exact T.aux_sub.trans hU
    | some j => exact (T.within j).trans (T.local_sub.trans hU)
  disjoint j k hj := by
    cases j <;> cases k
    · exact False.elim (hj rfl)
    · exact Disjoint.mono_right (T.within _) T.apart.symm
    · exact Disjoint.mono_left (T.within _) T.apart
    exact T.disjoint _ _ (fun h => hj (congrArg some h))
  count := T.count
  local_size _ := T.width_power

end Tiling
end AHT.LowerBound
