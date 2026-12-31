import AHT.Common.Spline.Rescale

/-! An origin detail lies entirely in one weight band. -/
noncomputable section
open MeasureTheory Set Module
open scoped RealInnerProductSpace
namespace AHT.Common.Spline
variable {κ j q n m : ℕ}
open Submodule

theorem orth_chunk {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : ℕ → E} (h : Orthonormal ℝ f) {a b : ℕ} {x : E}
    (hb : x ∈ span ℝ (f '' Iio b)) (ha : x ∈ (span ℝ (f '' Iio a))ᗮ) :
    x ∈ span ℝ (f '' Ico a b) := by
  let U := span ℝ (f '' Iio a)
  let V := span ℝ (f '' Ico a b)
  have he : span ℝ (f '' Iio b) ≤ U ⊔ V := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    rcases lt_or_ge i a with hi'|hi'
    · exact mem_sup_left (subset_span ⟨i,hi',rfl⟩)
    · exact mem_sup_right (subset_span ⟨i,⟨hi',hi⟩,rfl⟩)
  have hv : V ≤ Uᗮ := by
    apply span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have hu : U ≤ (ℝ ∙ f i)ᗮ := by
      apply span_le.mpr
      rintro _ ⟨j,hj,rfl⟩
      exact mem_orthogonal_singleton_iff_inner_left.mpr
        (h.inner_eq_zero (ne_of_lt (lt_of_lt_of_le hj hi.1)))
    exact (mem_orthogonal _ _).mpr fun _ hz => mem_orthogonal_singleton_iff_inner_left.mp (hu hz)
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp (he hb)
  have hu : y ∈ Uᗮ := by simpa using Uᗮ.sub_mem ha (hv hz)
  simpa [disjoint_def.mp U.orthogonal_disjoint y hy hu] using hz

def band (κ j : ℕ) : Set ℕ := Ico (κ+2^j) (κ+2^(j+1))

theorem band_weight {i : ℕ} (h : i ∈ band κ j) : BRS.weight κ i = κ+2^j := by
  obtain ⟨ha,hb⟩ := h
  have := Nat.pow_pos (n := j) (by decide : 0 < 2)
  rw [BRS.weight,if_neg (by omega),Nat.log_eq_of_pow_le_of_lt_pow
    (show 2^j ≤ i-κ by omega) (by omega)]

theorem Detail.pure (u : Detail κ j) [NeZero κ] (q : ℕ) :
    rep (u.dilate q) ∈ span ℝ ((fun i => rep (ψ κ i)) '' band κ (q+j)) := by
  simp_rw [ψ_rep]
  have hf := u.dilate_fine q
  have hc := u.dilate_coarse q
  rw [spline,← nested_span] at hf hc
  exact orth_chunk (orthonormal _) hf hc

end AHT.Common.Spline
