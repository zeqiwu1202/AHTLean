import AHT.LowerBound.Cells
import Mathlib.MeasureTheory.Integral.Prod

/-! Finite families of local profiles for structural and instrument coordinates. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound.Bump

variable {d : ℕ} {a b : Point d} {s r V J : ℝ} {D : Set (Point d)}

/-- The dyadic cell counts in structural and instrument coordinates agree. -/
theorem dyadic_cells (d m l : ℕ) :
    ((2 : ℕ)^(d*l))^m = 2^(m*d*l) ∧ ((2 : ℕ)^(m*l))^d = 2^(m*d*l) := by
  constructor <;> rw [← pow_mul] <;> congr 1 <;> ring

theorem division_scale (s : ℝ) (n d : ℕ) : (s / n)^d = s^d / (n : ℝ)^d :=
  div_pow _ _ _

theorem local_disjoint {t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hab : Disjoint (cell a s) (cell b t)) (x : Point d) :
    localProfile a s x = 0 ∨ localProfile b t x = 0 := by
  by_cases h : x ∈ cell a s
  · exact Or.inr (local_outside ht (Set.Subset.refl _)
      (fun hx => Set.disjoint_left.mp hab h hx))
  · exact Or.inl (local_outside hs (Set.Subset.refl _) h)

theorem orthogonal_odd {t : ℝ} (i : Fin d) (hs : 0 < s) (ht : 0 < t)
    (hab : Disjoint (cell a s) (cell b t)) (V : ℝ) (D : Set (Point d)) :
    ∫ x in D, localOdd i a s V x * localOdd i b t V x = 0 := by
  have h (x : Point d) : localOdd i a s V x * localOdd i b t V x = 0 := by
    rcases local_disjoint hs ht hab x with h | h
    · rw [localOdd_zero i h, zero_mul]
    rw [localOdd_zero i h, mul_zero]
  simp only [h, integral_zero]

theorem orthogonal_cross {t : ℝ} (i : Fin d) (hs : 0 < s) (ht : 0 < t)
    (hab : Disjoint (cell a s) (cell b t)) (V : ℝ) (D : Set (Point d)) :
    ∫ x in D, localProfile a s x * localOdd i b t V x = 0 := by
  have h (x : Point d) : localProfile a s x * localOdd i b t V x = 0 := by
    rcases local_disjoint hs ht hab x with h | h
    · rw [h, zero_mul]
    rw [localOdd_zero i h, mul_zero]
  simp only [h, integral_zero]

theorem sum_profile_le_one {ι : Type*} (t : Finset ι) (a : ι → Point d) (hs : 0 < s)
    (ha : ∀ j ∈ t, ∀ k ∈ t, j ≠ k → Disjoint (cell (a j) s) (cell (a k) s))
    (x : Point d) : ∑ j ∈ t, localProfile (a j) s x ≤ 1 := by
  by_cases h : ∃ j ∈ t, localProfile (a j) s x ≠ 0
  · obtain ⟨j, hj, hx⟩ := h
    rw [sum_eq_single_of_mem j hj (fun k hk hkj =>
      (local_disjoint hs hs (ha k hk j hj hkj) x).resolve_right hx)]
    exact profile_le_one _
  rw [sum_eq_zero (fun j hj => by_contra fun hx => h ⟨j, hj, hx⟩)]
  exact zero_le_one

theorem profile_l2_bound (hs : 0 < s) (hV : 0 < V) (hJ : 0 < J)
    (hD : cell a s ⊆ D) (hsize : s^d = r^d/J) (hsub : r^d ≤ V) :
    (∫ x in D, localProfile a s x ^ 2) / V ≤ r^d / (V*J) ∧ r^d / (V*J) ≤ 1/J := by
  constructor
  · rw [local_sq hs hD]
    calc
      _ ≤ s^d / V := div_le_div_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (sqMass_le_one d)) hV.le
      _ = _ := by rw [hsize]; ring
  · rw [div_le_div_iff₀ (by positivity) hJ, one_mul]
    exact mul_le_mul_of_nonneg_right hsub hJ.le

def oddBound (i : Fin d) (r V : ℝ) : ℝ := √(V / r^d) / (4 * √(variance i))

theorem localOdd_bound (i : Fin d) (hr : 0 < r) (hV : 0 < V) (hJ : 0 < J)
    (hsize : s^d = r^d/J) (x : Point d) :
    |localOdd i a s V x| ≤ oddBound i r V * √J * localProfile a s x ∧
    |localOdd i a s V x| ≤ oddBound i r V * √J := by
  have h : |localOdd i a s V x| ≤ oddBound i r V * √J * localProfile a s x := by
    rw [localOdd, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    apply le_trans (mul_le_mul_of_nonneg_left (abs_odd_bound i _) (Real.sqrt_nonneg _))
    rw [hsize, div_div_eq_mul_div, mul_div_right_comm, Real.sqrt_mul (by positivity)]
    unfold oddBound localProfile
    exact le_of_eq (by ring)
  exact ⟨h, h.trans (mul_le_of_le_one_right (by unfold oddBound; positivity) (profile_le_one _))⟩

theorem auxiliary_odd_bound (i : Fin d) (a : Point d) (hr : 0 < r) (hV : 0 < V)
    (x : Point d) : |localOdd i a r V x| ≤ oddBound i r V := by
  simpa using (localOdd_bound (a := a) i hr hV zero_lt_one (div_one (r^d)).symm x).2

variable {m : ℕ}

/-- An integral over structural coordinates and the unused rectangle factor. -/
theorem integrate_first (f : Point d → ℝ) (D : Set (Point d)) (R : Set (Point m)) :
    ∫ z in D ×ˢ R, f z.1 = (∫ x in D, f x) * volume.real R := by
  simpa using (setIntegral_prod_mul (μ := volume) (ν := volume) f (fun _ => (1 : ℝ)) D R)

/-- Local structural bump of height A. The corner a includes the subcell offset. -/
def structural (a : Point d) (s A : ℝ) (x : Point d) := A * localProfile a s x

theorem structural_integral (hs : 0 < s) (hD : cell a s ⊆ D) (R : Set (Point m)) (A : ℝ) :
    ∫ z in D ×ˢ R, structural a s A z.1 = A * (s^d * mass d) * volume.real R := by
  rw [integrate_first]
  simp only [structural, integral_const_mul, local_integral hs hD]

theorem structural_sq (hs : 0 < s) (hD : cell a s ⊆ D) (R : Set (Point m)) (A : ℝ) :
    ∫ z in D ×ˢ R, (structural a s A z.1)^2 = A^2 * (s^d * sqMass d) * volume.real R := by
  rw [integrate_first (fun x => (structural a s A x)^2)]
  simp only [structural, mul_pow, integral_const_mul, local_sq hs hD]

theorem structural_normalized (hs : 0 < s) (hr : 0 < r) (hJ : 0 < J) (hsize : s^d = r^d/J)
    (hD : cell a (s/8) ⊆ D) (R : Set (Point m)) (hR : 0 < volume.real R) :
    ∫ z in D ×ˢ R, structural a (s/8) (8^d / (r^d * mass d * volume.real R)) z.1 = 1/J := by
  have hm := mass_pos d
  rw [structural_integral (by positivity) hD, div_pow, hsize]
  field_simp

theorem auxiliary_normalized (hr : 0 < r) (hD : cell a r ⊆ D)
    (R : Set (Point m)) (hR : 0 < volume.real R) :
    ∫ z in D ×ˢ R, structural a r (1 / (r^d * mass d * volume.real R)) z.1 = 1 := by
  have hm := mass_pos d
  rw [structural_integral hr hD]
  field_simp

theorem structural_sq_rate (hs : 0 < s) (hr : 0 < r) (hsize : s^d = r^d/J)
    (hD : cell a (s/8) ⊆ D) (R : Set (Point m)) (hR : 0 < volume.real R)
    {A : ℝ} (hA : 0 < A) :
    0 < A^2 * (r^d / 8^d * sqMass d) * volume.real R ∧
    (∫ z in D ×ˢ R, (structural a (s/8) A z.1)^2) =
      (A^2 * (r^d / 8^d * sqMass d) * volume.real R) / J := by
  constructor
  · have h := sqMass_pos d
    positivity
  rw [structural_sq (by positivity) hD, div_pow, hsize]
  ring

theorem structural_maximum (a : Point d) (hs : 0 < s) {A : ℝ} (hA : 0 ≤ A) :
    IsGreatest (Set.range (structural a s A)) A := by
  constructor
  · refine ⟨fun i => a i + s/2, ?_⟩
    have h : coord a s (fun i => a i + s/2) = fun _ => 1/2 := by
      funext i
      simp only [coord, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_left]
      field_simp
    rw [structural, localProfile, h, profile_center, mul_one]
  rintro _ ⟨x, rfl⟩
  exact mul_le_of_le_one_right hA (profile_le_one _)

end AHT.LowerBound.Bump
