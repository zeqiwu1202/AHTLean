import AHT.Power.Smooth

/-!
# Coordinate blocks for the rough canonical comparison

Partition the J coordinates into at most m groups of at most m coordinates.
Use the common half-net lemma separately on each block. The dimension
penalty in each tail exponent is then at most m log 5.
-/

namespace AHT.Power.Blocks

noncomputable section
open MeasureTheory Module
open scoped RealInnerProductSpace

abbrev Vec (J : ℕ) := EuclideanSpace ℝ (Fin J)

variable {J m : ℕ} (g : Fin J → Fin m)

abbrev Idx (i : Fin m) := {j : Fin J // g j = i}

abbrev Fiber (i : Fin m) := EuclideanSpace ℝ (Idx g i)

def block (i : Fin m) (z : Vec J) : Fiber g i :=
  WithLp.toLp 2 (fun j : Idx g i => z j.val)

def pad {i : Fin m} (v : Fiber g i) : Vec J :=
  WithLp.toLp 2 (fun j => if h : g j = i then v ⟨j,h⟩ else 0)

theorem pad_inner {i : Fin m} (v : Fiber g i) (z : Vec J) :
    ⟪pad g v,z⟫ = ⟪v,block g i z⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,← Fintype.sum_subtype_add_sum_subtype (fun j => g j = i)]
  have h₁ (j : Idx g i) : pad g v j.val = v j := by simp [pad,j.property]
  have h₂ (j : {j // ¬g j = i}) : pad g v j.val = 0 := by simp [pad,j.property]
  simp only [h₁,h₂,inner_zero_left,Finset.sum_const_zero,add_zero]
  rfl

theorem pad_norm {i : Fin m} (v : Fiber g i) : ‖pad g v‖ = ‖v‖ := by
  have he : block g i (pad g v) = v := by
    ext j
    simp [block,pad,j.property]
  have h := pad_inner g v (pad g v)
  rw [he,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem norm_sum (z : Vec J) : ∑ i, ‖block g i z‖^2 = ‖z‖^2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  exact Fintype.sum_fiberwise g (fun j => ‖z j‖^2)

theorem norm_of_block {z : Vec J} {b : ℝ} (hb : 0 ≤ b) (h : ∀ i, ‖block g i z‖ ≤ b) :
    ‖z‖ ≤ Real.sqrt m * b := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    ← norm_sum g z]
  exact (Finset.sum_le_card_nsmul _ _ (b^2) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (h i) 2)).trans (by simp)

theorem partition (hm : 0 < m) (hJ : J ≤ m*m) :
    ∃ g : Fin J → Fin m, ∀ i, Fintype.card (Idx g i) ≤ m := by
  let p (j : Fin J) : Fin m := ⟨j.val / m,(Nat.div_lt_iff_lt_mul hm).mpr (j.isLt.trans_le hJ)⟩
  refine ⟨p,fun i => ?_⟩
  let r (j : Idx p i) : Fin m := ⟨j.val.val % m,Nat.mod_lt _ hm⟩
  have hi : Function.Injective r := by
    intro a b hab
    have hq : a.val.val/m = b.val.val/m := congrArg Fin.val (a.property.trans b.property.symm)
    have hr : a.val.val%m = b.val.val%m := congrArg Fin.val hab
    apply Subtype.ext
    apply Fin.ext
    exact (Nat.mod_add_div a.val.val m).symm.trans
      ((congrArg₂ (·+·) hr (congrArg (m*·) hq)).trans (Nat.mod_add_div b.val.val m))
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective r hi

def width (J : ℕ) := ⌈Real.sqrt J⌉₊

theorem width_bound (hJ : 0 < J) : 0 < width J ∧ J ≤ width J * width J ∧
    (width J : ℝ) ≤ 2 * Real.sqrt J := by
  have hp : 0 < (J:ℝ) := by positivity
  have hq : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have he := Nat.le_ceil (Real.sqrt J)
  have hl : (1:ℝ) ≤ Real.sqrt J := by simpa using Real.sqrt_le_sqrt hq
  unfold width
  refine ⟨Nat.ceil_pos.mpr (by positivity),?_,?_⟩
  · have hu := (Real.sqrt_le_iff.mp he).2
    rw [sq] at hu
    exact_mod_cast hu
  · linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg (J : ℝ))]

variable {Ω I : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
  (Y : Ω → I → Vec J) {t b : ℝ}

theorem block_probability (hcard : ∀ i, Fintype.card (Idx g i) ≤ m)
    (hb : 0 ≤ b)
    (tail : ∀ v : Vec J, ‖v‖ = 1 → P.real {ω | ∃ j, b < |⟪v,Y ω j⟫|} ≤ Real.exp (-t)) :
    P.real {ω | ∃ j, Real.sqrt m * (2*b) < ‖Y ω j‖} ≤
      m * Real.exp (m * Real.log 5 - t) := by
  let A := fun i => {ω | ∃ j, 2*b < ‖block g i (Y ω j)‖}
  have hi (i : Fin m) : P.real (A i) ≤ Real.exp (m * Real.log 5 - t) := by
    rw [← neg_sub]
    refine AHT.Net.union_bound P (fun ω j => block g i (Y ω j)) hb ?_
    intro v hv
    have h := tail (pad g v) ((pad_norm g v).trans hv)
    simp only [pad_inner] at h
    refine h.trans (Real.exp_le_exp.mpr ?_)
    rw [finrank_euclideanSpace]
    have hle : (Fintype.card (Idx g i) : ℝ) ≤ m := by exact_mod_cast hcard i
    linarith [mul_le_mul_of_nonneg_right hle (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 5))]
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans
    ((measureReal_iUnion_fintype_le A).trans ((Finset.sum_le_sum (fun i _ => hi i)).trans ?_))
  · rintro ω ⟨j,hj⟩
    by_contra hn
    exact hj.not_ge (norm_of_block g (by positivity)
      (fun i => le_of_not_gt fun he => hn (Set.mem_iUnion.mpr ⟨i,j,he⟩)))
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem probability (hJ : 0 < J) (hb : 0 ≤ b)
    (tail : ∀ v : Vec J, ‖v‖ = 1 → P.real {ω | ∃ j, b < |⟪v,Y ω j⟫|} ≤ Real.exp (-t)) :
    P.real {ω | ∃ j, Real.sqrt (width J) * (2*b) < ‖Y ω j‖} ≤
      width J * Real.exp (width J * Real.log 5 - t) := by
  obtain ⟨hp,hc,_⟩ := width_bound hJ
  obtain ⟨p,hp'⟩ := partition hp hc
  exact block_probability p P Y hp' hb tail

end
end AHT.Power.Blocks
