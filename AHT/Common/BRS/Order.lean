import AHT.Common.BRS.Jump

/-! Existence of the greedy BRS ordering. Later bounds use only monotonicity
in the total weight and therefore cover all tie choices. -/
noncomputable section
open Finset
namespace AHT.Common.BRS
variable {κ d q t : ℕ}

def active (x : Index d) : Finset (Fin d) := {i | x i ≠ 0}

def tally (κ : ℕ) (s : Finset (Index d)) (x : Index d) (i : Fin d) :=
  #{y ∈ s | total κ y = total κ x ∧ #(active y) = #(active x) ∧ i ∈ active y}

def score (κ : ℕ) (s : Finset (Index d)) (x : Index d) :=
  ∑ i ∈ active x, tally κ s x i

def Greedy (κ : ℕ) (s : Finset (Index d)) (x : Index d) :=
  x ∉ s ∧ ∀ y ∉ s, total κ x ≤ total κ y ∧ (total κ x = total κ y →
    #(active x) ≤ #(active y) ∧ (#(active x) = #(active y) → score κ s x ≤ score κ s y))

theorem objective (κ : ℕ) (s : Finset (Index d)) (x : Index d) :
    (∑ i ∈ active x, ((tally κ s x i + 1)^2 - (tally κ s x i)^2)) =
      2 * score κ s x + #(active x) := by
  unfold score
  have h (n : ℕ) : (n+1)^2-n^2 = 2*n+1 := by
    simp only [pow_two, Nat.add_mul, Nat.mul_add, one_mul,mul_one]
    omega
  simp only [h,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]

theorem pick [NeZero d] (κ : ℕ) (s : Finset (Index d)) : ∃ x, Greedy κ s x := by
  classical
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset s
  let U := {x ∈ complete κ d (total κ a) | x ∉ s}
  obtain ⟨b,hb,hmin⟩ := U.exists_min_image (total κ) ⟨a,by simp [U,ha]⟩
  let V := {x ∈ U | total κ x = total κ b}
  obtain ⟨c,hc,hc'⟩ := V.exists_min_image (fun x => #(active x)) ⟨b,by simp [V,hb]⟩
  let W := {x ∈ V | #(active x) = #(active c)}
  obtain ⟨x,hx,hx'⟩ := W.exists_min_image (score κ s) ⟨c,by simp [W,hc]⟩
  obtain ⟨hv,hxc⟩ := mem_filter.mp hx
  obtain ⟨hu,hxb⟩ := mem_filter.mp hv
  obtain ⟨hma,hn⟩ := mem_filter.mp hu
  refine ⟨x,hn,fun y hy => ?_⟩
  have hm := mem_complete.mp hma
  have hh : total κ x ≤ total κ y := by
    by_cases h : total κ y ≤ total κ a
    · exact hxb.trans_le (hmin _ (mem_filter.mpr ⟨mem_complete.mpr h,hy⟩))
    · omega
  refine ⟨hh,fun h => ?_⟩
  have hy' : y ∈ V := mem_filter.mpr ⟨mem_filter.mpr ⟨mem_complete.mpr (by omega),hy⟩,
    h.symm.trans hxb⟩
  exact ⟨hxc.trans_le (hc' y hy'),fun h' => hx' y (mem_filter.mpr ⟨hy',h'.symm.trans hxc⟩)⟩

structure Order (κ d : ℕ) where
  e : ℕ ≃ Index d
  mono : Monotone (fun i => total κ (e i))

section
variable [NeZero d]

def used (κ d : ℕ) [NeZero d] : ℕ → Finset (Index d)
  | 0 => ∅
  | n+1 => insert (pick κ (used κ d n)).choose (used κ d n)

def next (κ d : ℕ) [NeZero d] (n : ℕ) := (pick κ (used κ d n)).choose

theorem chosen (n : ℕ) : Greedy κ (used κ d n) (next κ d n) := (pick _ _).choose_spec

theorem used_eq (κ d : ℕ) [NeZero d] (n : ℕ) :
    used κ d n = (range n).image (next κ d) := by
  induction n with
  | zero => simp [used]
  | succ n ih => rw [range_add_one,image_insert,← ih]; rfl

theorem earlier {i j : ℕ} (h : i < j) : next κ d i ∈ used κ d j := by
  rw [used_eq]
  exact mem_image_of_mem _ (mem_range.mpr h)

theorem next_injective (κ d : ℕ) [NeZero d] : Function.Injective (next κ d) := by
  intro i j h
  rcases lt_trichotomy i j with hij|hij|hij
  · exact ((chosen j).1 (h ▸ earlier (κ := κ) (d := d) hij)).elim
  · exact hij
  · exact ((chosen i).1 (h.symm ▸ earlier (κ := κ) (d := d) hij)).elim

theorem next_surjective (κ d : ℕ) [NeZero d] : Function.Surjective (next κ d) := by
  intro x
  by_contra hn
  let V := complete κ d (total κ x)
  have hs : used κ d (#V+1) ⊆ V := by
    intro y hy
    rw [used_eq] at hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact mem_complete.mpr (((chosen i).2 x (by
      rw [used_eq]
      intro h
      obtain ⟨k,_,hk⟩ := mem_image.mp h
      exact hn ⟨k,hk⟩)).1)
  have hh := card_le_card hs
  rw [used_eq,card_image_of_injective _ (next_injective _ _),card_range] at hh
  omega

def greedyOrder (κ d : ℕ) [NeZero d] : Order κ d where
  e := Equiv.ofBijective _ ⟨next_injective κ d,next_surjective κ d⟩
  mono := by
    intro i j hij
    exact ((chosen i).2 (next κ d j) (by
      rw [used_eq]
      intro h
      obtain ⟨k,hk,hkj⟩ := mem_image.mp h
      have := next_injective κ d hkj
      simp only [mem_range] at hk
      omega)).1

end
end AHT.Common.BRS
