import AHT.Common.Pairing.TensorMeans

/-! # Exact child substitution on monomials -/

namespace AHT.Common.Pairing.Grid
noncomputable section

variable {q κ : ℕ}

def entry (j : Fin q) (d : Fin (κ+1)) (k : ℕ) : ℝ :=
  (j.val:ℝ)^(d.val-k) * (d.val.choose k : ℝ) / (q:ℝ)^d.val

theorem entry_gt (j : Fin q) (d : Fin (κ+1)) (k : ℕ) (h : d.val < k) :
    entry j d k = 0 := by
  simp [entry,Nat.choose_eq_zero_of_lt h]

theorem entry_self (j : Fin q) (d : Fin (κ+1)) :
    entry j d d.val = ((q:ℝ)^d.val)⁻¹ := by simp [entry]

theorem sum_entry (j : Fin q) (d : Fin (κ+1)) (f : ℕ → ℝ) :
    ∑ k : Fin (κ+1), entry j d k.val * f k.val =
      ∑ k ∈ Finset.range (d.val+1), entry j d k * f k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => entry j d k * f k)]
  symm
  refine Finset.sum_subset (Finset.range_mono d.isLt) ?_
  intro k _ hk
  rw [entry_gt j d k (by simp at hk; omega),zero_mul]

theorem eval_entry (j : Fin q) (d : Fin (κ+1)) (x : ℝ) :
    ∑ k : Fin (κ+1), entry j d k.val * x^k.val = (((j.val:ℝ)+x)/q)^d.val := by
  rw [sum_entry j d (fun k => x^k),div_pow,add_comm (j.val:ℝ) x,add_pow,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold entry
  ring

theorem mean_entry (j : Fin q) (d : Fin (κ+1)) :
    ∑ k : Fin (κ+1), entry j d k.val * ((k.val:ℝ)+1)⁻¹ = mean j d := by
  rw [sum_entry j d (fun k => ((k:ℝ)+1)⁻¹),mean,add_comm (j.val:ℝ) 1,
    add_pow]
  conv_rhs => rw [Finset.sum_range_succ']
  simp only [one_pow,one_mul,Nat.sub_zero,Nat.choose_zero_right,Nat.cast_one,mul_one,
    Nat.add_sub_add_right,add_sub_cancel_right,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ((d.val:ℝ)+1) * d.val.choose k =
      ((d.val+1).choose (k+1):ℝ) * ((k:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq d.val k
  have hp : 0 < (q:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)
  unfold entry
  field_simp
  nlinarith [congrArg (fun z => (j.val:ℝ)^(d.val-k) * z) h]

end
end AHT.Common.Pairing.Grid
