import Mathlib.Analysis.SpecialFunctions.Pow.Real
import AHT.Common.BRS.Weight

/-! The dyadic knots, in order of insertion. The first 2^q−1 knots are
exactly the interior grid of mesh 2^(-q). -/
noncomputable section
open Set
namespace AHT.Common.Spline
variable {κ j q n m : ℕ}

def numerator (n : ℕ) := 2*(n - 2^Nat.log 2 n)+1
def denominator (n : ℕ) := 2^(Nat.log 2 n+1)
def knot (n : ℕ) : ℝ := numerator n / (denominator n : ℝ)
def grid (q i : ℕ) : ℝ := i/(2:ℝ)^q

theorem numerator_pos (n : ℕ) : 0 < numerator n := Nat.succ_pos _

theorem denominator_pos (n : ℕ) : 0 < denominator n := Nat.pow_pos (by decide)

theorem knot_inside (hn : 0 < n) : knot n ∈ Ioo (0:ℝ) 1 := by
  have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) n
  have hl := Nat.pow_log_le_self 2 hn.ne'
  rw [pow_succ] at h
  have he : numerator n < denominator n := by
    rw [numerator,denominator,pow_succ]
    omega
  refine ⟨div_pos (by exact_mod_cast numerator_pos n) (by exact_mod_cast denominator_pos n),?_⟩
  rw [knot,div_lt_one (by exact_mod_cast denominator_pos n)]
  exact_mod_cast he

theorem log_le (h : knot n = knot m) : Nat.log 2 n ≤ Nat.log 2 m := by
  by_contra! hg
  have hne : (denominator n : ℝ) ≠ 0 := by exact_mod_cast (denominator_pos n).ne'
  have hme : (denominator m : ℝ) ≠ 0 := by exact_mod_cast (denominator_pos m).ne'
  have he : numerator n * denominator m = numerator m * denominator n := by
    exact_mod_cast (div_eq_div_iff hne hme).mp h
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hg
  have hd : denominator n = 2^k * 2 * denominator m := by
    unfold denominator
    rw [hk,← pow_succ,← pow_add]
    congr 1
    omega
  rw [hd,← mul_assoc] at he
  have hh := Nat.eq_of_mul_eq_mul_right (denominator_pos m) he
  rw [← mul_assoc,numerator] at hh
  omega

theorem knot_inj (hn : 0 < n) (hm : 0 < m) (h : knot n = knot m) : n = m := by
  have he := le_antisymm (log_le h) (log_le h.symm)
  have hd : denominator n = denominator m := by simp [denominator,he]
  rw [knot,knot,hd,div_left_inj' (by exact_mod_cast (denominator_pos m).ne')] at h
  have ht : numerator n = numerator m := by exact_mod_cast h
  have h₁ := Nat.pow_log_le_self 2 hn.ne'
  have h₂ := Nat.pow_log_le_self 2 hm.ne'
  rw [numerator,numerator,he] at ht
  rw [he] at h₁
  omega

theorem grid_inj (q : ℕ) : Function.Injective (grid q) := by
  intro a b h
  rw [grid,grid,div_left_inj' (by positivity)] at h
  exact_mod_cast h

theorem on_grid (hn : 0 < n) (hl : n < 2^q) :
    ∃ i ∈ Ioo (0:ℕ) (2^q), knot n = grid q i := by
  have hu : Nat.log 2 n < q :=
    lt_of_not_ge (fun he => hl.not_ge ((Nat.pow_le_pow_right (by decide) he).trans
      (Nat.pow_log_le_self 2 hn.ne')))
  obtain ⟨b,hb⟩ := Nat.pow_dvd_pow 2 hu
  have hp : (0:ℝ) < b := by
    exact_mod_cast Nat.pos_of_mul_pos_left (hb ▸ Nat.pow_pos (by decide : 0 < 2))
  have he : knot n = grid q (numerator n * b) := by
    have hh : (2:ℝ)^q = denominator n * (b:ℝ) := by exact_mod_cast hb
    rw [grid,hh,Nat.cast_mul,mul_div_mul_right _ _ hp.ne']
    rfl
  refine ⟨_,?_,he⟩
  have hh := knot_inside hn
  rw [he,grid,mem_Ioo,div_pos_iff_of_pos_right (by positivity),div_lt_one (by positivity)] at hh
  exact_mod_cast hh

theorem grid_full (q : ℕ) : knot '' Ioo (0:ℕ) (2^q) = grid q '' Ioo (0:ℕ) (2^q) := by
  let S := Finset.Ioo (0:ℕ) (2^q)
  have hi : Set.InjOn knot ↑S := fun _ ha _ hb h =>
    knot_inj (Finset.mem_Ioo.mp ha).1 (Finset.mem_Ioo.mp hb).1 h
  have he : S.image knot = S.image (grid q) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨i,hi,he⟩ := on_grid (Finset.mem_Ioo.mp hn).1 (Finset.mem_Ioo.mp hn).2
      exact Finset.mem_image.mpr ⟨i,Finset.mem_Ioo.mpr hi,he.symm⟩
    · rw [Finset.card_image_iff.mpr hi,Finset.card_image_of_injective _ (grid_inj q)]
  simpa [S] using congrArg (fun s : Finset ℝ => (s : Set ℝ)) he

end AHT.Common.Spline
