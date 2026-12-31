import AHT.Common.BRS.Sparse

/-! Restriction to a dyadic cube. Every nonpolynomial local factor has
exactly 2^q original indices with the same global weight. -/
noncomputable section
open Finset
namespace AHT.Common.BRS
variable {κ d q t : ℕ}

def cost (κ q k : ℕ) := if k ≤ κ then 0 else κ + 2^(q+Nat.log 2 (k-κ))

def budget (κ q : ℕ) (x : Index d) := ∑ i, cost κ q (x i)

def free (κ d q t : ℕ) := {x ∈ box d (κ+2*(t/2^q)+1) | budget κ q x ≤ t}

def test (κ d q t : ℕ) := {x ∈ free κ d q t | ∀ i, κ ≤ #(digits (x i-κ))}

theorem cost_bound {k : ℕ} (h : cost κ q k ≤ t) : k ≤ κ+2*(t/2^q) := by
  by_cases hk : k ≤ κ
  · omega
  rw [cost,if_neg hk,pow_add] at h
  have hle : 2^Nat.log 2 (k-κ) ≤ t/2^q := by
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)),mul_comm]
    omega
  have hh := Nat.lt_pow_succ_log_self (b := 2) (by decide) (k-κ)
  rw [pow_succ] at hh
  omega

@[simp] theorem mem_free {x : Index d} : x ∈ free κ d q t ↔ budget κ q x ≤ t := by
  rw [free,mem_filter,mem_box]
  refine ⟨And.right,fun h => ⟨fun i => Nat.lt_succ_of_le (cost_bound ?_),h⟩⟩
  exact (single_le_sum (f := fun j => cost κ q (x j)) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans h

def down (κ q j : ℕ) := κ + (j-κ)/2^q
def rest (κ q j : ℕ) := (j-κ)%2^q
def up (κ q k r : ℕ) := κ + (2^q*(k-κ) + r)

theorem recover {j : ℕ} (hj : κ ≤ j) (q : ℕ) :
    up κ q (down κ q j) (rest κ q j) = j := by
  rw [up,down,rest,Nat.add_sub_cancel_left,Nat.div_add_mod,Nat.add_sub_of_le hj]

theorem project {k r : ℕ} (hk : κ ≤ k) (hr : r < 2^q) :
    down κ q (up κ q k r) = k ∧ rest κ q (up κ q k r) = r := by
  have hp : 0 < 2^q := Nat.pow_pos (by decide)
  simp only [down,rest,up,Nat.add_sub_cancel_left,Nat.mul_add_div hp,Nat.div_eq_of_lt hr,
    add_zero,Nat.add_sub_of_le hk]
  rw [add_comm, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hr]
  trivial

theorem lift_cost {k r : ℕ} (hk : κ < k) (hr : r < 2^q) :
    weight κ (up κ q k r) = cost κ q k := by
  have hl : 2^(q + Nat.log 2 (k-κ)) ≤ 2^q*(k-κ)+r := by
    rw [pow_add]
    exact (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))).trans (Nat.le_add_right _ _)
  have hu : 2^q*(k-κ)+r < 2^(q + Nat.log 2 (k-κ) + 1) := by
    rw [add_assoc,pow_add]
    have he := Nat.mul_le_mul_left (2^q) (Nat.lt_pow_succ_log_self (b := 2) (by decide) (k-κ))
    rw [Nat.mul_succ] at he
    exact (Nat.add_lt_add_left hr _).trans_le he
  have hp := (Nat.pow_pos (by decide : 0 < 2)).trans_le hl
  rw [cost,if_neg hk.not_ge,weight,up,if_neg (by omega),Nat.add_sub_cancel_left,
    Nat.log_eq_of_pow_le_of_lt_pow hl hu]

theorem drop_cost (κ q j : ℕ) : cost κ q (down κ q j) ≤ weight κ j := by
  by_cases h : down κ q j ≤ κ
  · rw [cost,if_pos h]
    exact Nat.zero_le _
  have hj : κ ≤ j := by
    by_contra! hh
    exact h (by simp [down,Nat.sub_eq_zero_of_le hh.le])
  rw [← lift_cost (lt_of_not_ge h) (show rest κ q j < 2^q from
    Nat.mod_lt _ (Nat.pow_pos (by decide))),recover hj]

def lower (κ q : ℕ) (x : Index d) := fun i => down κ q (x i)
def residual (κ q : ℕ) (x : Index d) := fun i => rest κ q (x i)
def raise (κ q : ℕ) (p : Index d × Index d) := fun i => up κ q (p.1 i) (p.2 i)

theorem restrict_mem {x : Index d} (h : x ∈ complete κ d t) (q : ℕ) :
    lower κ q x ∈ free κ d q t :=
  mem_free.mpr ((sum_le_sum fun i _ => drop_cost κ q (x i)).trans (mem_complete.mp h))

theorem residual_mem (κ q : ℕ) (x : Index d) : residual κ q x ∈ box d (2^q) :=
  mem_box.mpr fun _ => Nat.mod_lt _ (Nat.pow_pos (by decide))

end AHT.Common.BRS
