import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Lemma B.7(ii). A deterministic half-net in a real finite-dimensional
normed space. The volume estimate is mathlib's Besicovitch bound after
dilating the sphere by two. -/
open Finset Module
noncomputable section
namespace AHT.Net
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private def Packing (s : Finset E) :=
  (∀ x ∈ s, ‖x‖ = 2) ∧ (∀ x ∈ s, ∀ y ∈ s, x ≠ y → 1 ≤ ‖x-y‖)

private theorem bound (s : Finset E) (h : Packing s) : s.card ≤ 5 ^ finrank ℝ E :=
  Besicovitch.card_le_of_separated s (fun x hx => (h.1 x hx).le) h.2

private theorem cover_two :
    ∃ s : Finset E, Packing s ∧ ∀ x : E, ‖x‖ = 2 → ∃ y ∈ s, ‖x-y‖ ≤ 1 := by
  classical
  let Ns : Set ℕ := {k | ∃ s : Finset E, Packing s ∧ s.card = k}
  have hne : Ns.Nonempty := ⟨0, ∅, by simp [Packing]⟩
  have hbd : BddAbove Ns := by
    refine ⟨5 ^ finrank ℝ E, ?_⟩
    rintro _ ⟨s, h, rfl⟩
    exact bound s h
  obtain ⟨s, hs, he⟩ := Nat.sSup_mem hne hbd
  refine ⟨s, hs, ?_⟩
  intro x hx
  by_contra! h
  have hn : x ∉ s := by
    intro hm
    have hh := h x hm
    norm_num at hh
  have hi : Packing (insert x s) := by
    constructor
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact hx
      · exact hs.1 y hy
    · intro y hy z hz hne'
      rw [mem_insert] at hy hz
      rcases hy with hy | hy <;> rcases hz with hz | hz
      · exact (hne' (hy.trans hz.symm)).elim
      · rw [hy]
        exact (h z hz).le
      · rw [hz, norm_sub_rev]
        exact (h y hy).le
      · exact hs.2 y hy z hz hne'
  have hh := le_csSup hbd (show (insert x s).card ∈ Ns from ⟨_, hi, rfl⟩)
  rw [card_insert_of_notMem hn, he] at hh
  exact Nat.not_succ_le_self _ hh

structure HalfNet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  points : Finset E
  card : points.card ≤ 5 ^ finrank ℝ E
  unit : ∀ v ∈ points, ‖v‖ = 1
  cover : ∀ x : E, ‖x‖ = 1 → ∃ v ∈ points, ‖x-v‖ ≤ 1 / 2

theorem exists_halfNet : Nonempty (HalfNet E) := by
  classical
  obtain ⟨s, hs, hc⟩ := cover_two (E := E)
  let f (x : E) := ((1 : ℝ)/2) • x
  refine ⟨⟨s.image f, card_image_le.trans (bound s hs), ?_, ?_⟩⟩
  · intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    norm_num [f, norm_smul, hs.1 x hx]
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := hc ((2 : ℝ) • x) (by norm_num [norm_smul, hx])
    refine ⟨f y, mem_image_of_mem f hy, ?_⟩
    have he : x - f y = ((1 : ℝ)/2) • ((2 : ℝ) • x - y) := by
      rw [smul_sub, smul_smul]
      norm_num [f]
    rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    linarith

omit [FiniteDimensional ℝ E] in
theorem HalfNet.norm_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (N : HalfNet F) {z : F} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ v ∈ N.points, |inner ℝ v z| ≤ b) : ‖z‖ ≤ 2*b := by
  by_cases hz : z = 0
  · rw [hz, norm_zero]
    exact mul_nonneg (by norm_num) hb
  have hp := norm_pos_iff.mpr hz
  let u := ‖z‖⁻¹ • z
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hp.le, inv_mul_cancel₀ hp.ne']
  obtain ⟨v, hv, hvu⟩ := N.cover u hu
  have hvz := le_trans (le_abs_self _) (h v hv)
  have hi : inner ℝ u z = ‖z‖ := by
    unfold u
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hp.ne', one_mul]
  have he := (le_abs_self _).trans ((abs_real_inner_le_norm (u-v) z).trans
    (mul_le_mul_of_nonneg_right hvu hp.le))
  rw [inner_sub_left, hi] at he
  linarith

end AHT.Net
