import AHT.Common.Spline.Grid

/-! Linear constraints for a fine detail supported on the upper half.
Subtracting the leading multiple of (x−1)₊^κ leaves κ right endpoint conditions. -/
noncomputable section
open MeasureTheory Set Module
open scoped RealInnerProductSpace
namespace AHT.Common.Spline
variable {κ j q n m : ℕ}
open Submodule

def offset (j : ℕ) (i : Fin (2^j)) := 2^j + i.val
def center (j : ℕ) (i : Fin (2^j)) := grid (j+1) (offset j i)

theorem offset_in (j : ℕ) (i : Fin (2^j)) : offset j i ∈ Ioo (0:ℕ) (2^(j+1)) := by
  rw [mem_Ioo,pow_succ]
  have := Nat.pow_pos (n := j) (by decide : 0 < 2)
  unfold offset
  omega

theorem center_in (j : ℕ) (i : Fin (2^j)) : center j i ∈ Ico (1/2:ℝ) 1 := by
  rw [center,grid,mem_Ico,le_div_iff₀ (by positivity),div_lt_one (by positivity)]
  constructor
  · have h : (2:ℝ)^j ≤ offset j i := by exact_mod_cast (Nat.le_add_right (2^j) i.val)
    rw [pow_succ]
    linarith
  · exact_mod_cast (offset_in j i).2

abbrev Vec (n : ℕ) := Fin n → ℝ

def combination (κ j : ℕ) : Vec (2^j) →ₗ[ℝ] C(ℝ,ℝ) where
  toFun b := ∑ i, b i • trunc κ (center j i)
  map_add' b c := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c b := by simp [Finset.smul_sum,smul_smul]

theorem combo_nonzero [NeZero κ] {b : Vec (2^j)} (hb : b ≠ 0) :
    rep (combination κ j b) ≠ 0 := by
  intro h
  have hi := grid_independent κ (j+1) (offset_in j) (fun i k h =>
    Fin.ext (Nat.add_left_cancel h))
  apply hb
  change rep (∑ i, b i • trunc κ (center j i)) = 0 at h
  simp only [map_sum,map_smul] at h
  exact funext (Fintype.linearIndependent_iff.mp hi b h)

theorem combo_left [NeZero κ] {x : ℝ} (hx : x ≤ 1/2) (b : Vec (2^j)) :
    combination κ j b x = 0 := by
  change (∑ i, b i • trunc κ (center j i)) x = _
  rw [ContinuousMap.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by
    rw [ContinuousMap.smul_apply,trunc_left (hx.trans (center_in _ i).1),smul_zero]

theorem combo_mem (b : Vec (2^j)) : combination κ j b ∈ gridSpace κ (j+1) :=
  by
    change ∑ i, b i • trunc κ (center j i) ∈ _
    exact (gridSpace _ _).sum_mem fun i _ => (gridSpace _ _).smul_mem _ (raw_grid _ (offset_in _ i))

def coeff (κ j : ℕ) (i : Fin (2^j)) (r : ℕ) :=
  ((-center j i)^(κ-r)-(-1)^(κ-r))*(κ.choose r:ℝ)

def endTerms (κ j : ℕ) : Vec (2^j) →ₗ[ℝ] Vec κ where
  toFun b r := ∑ i, b i * coeff κ j i r
  map_add' b c := by ext; simp [add_mul,Finset.sum_add_distrib]
  map_smul' c b := by ext; simp [Finset.mul_sum,mul_assoc]

def extension (κ j : ℕ) (b : Vec (2^j)) :=
  combination κ j b - (∑ i, b i) • trunc κ 1

theorem extension_rep [NeZero κ] (b : Vec (2^j)) :
    rep (extension κ j b) = rep (combination κ j b) := by
  have hz : rep (trunc κ 1) = rep 0 := embed_eq _ _ _ (fun _ hx => trunc_left hx.2)
  rw [extension,map_sub,map_smul,hz,map_zero,smul_zero,sub_zero]

theorem combo_right {x : ℝ} (hx : 1 ≤ x) {b : Vec (2^j)} (hb : endTerms κ j b = 0) :
    extension κ j b x = 0 := by
  change ((∑ i, b i • trunc κ (center j i)) - (∑ i, b i) • trunc κ 1) x = _
  rw [ContinuousMap.sub_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    Finset.sum_mul,← Finset.sum_sub_distrib]
  have he (i : Fin (2^j)) : (b i • trunc κ (center j i)) x - b i * trunc κ 1 x =
      ∑ r ∈ Finset.range (κ+1), b i * coeff κ j i r * x^r := by
    rw [ContinuousMap.smul_apply,trunc_right ((center_in _ i).2.le.trans hx),trunc_right hx,
      smul_eq_mul,sub_eq_add_neg x,sub_eq_add_neg x,add_pow,add_pow,Finset.mul_sum,
      Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro r _
    unfold coeff
    ring
  simp_rw [he]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun r hr => ?_
  have := Finset.mem_range.mp hr
  by_cases h : r = κ
  · simp [h,coeff]
  rw [← Finset.sum_mul]
  change endTerms κ j b ⟨r,by omega⟩ * x^r = 0
  rw [hb,Pi.zero_apply,zero_mul]

end AHT.Common.Spline
