import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith

/-! Section 2.1. A law determines the moment map, including its codomain.
In the NPQIV application E is L² under that law. No point identification
or attainment assumption on the alternatives is used. -/
noncomputable section
namespace AHT

structure Classes (H : Type*) where
  full : Set H
  restricted : Set H
  subset : restricted ⊆ full
  inhabited : restricted.Nonempty

namespace Classes
variable {H E : Type*} [NormedAddCommGroup E] (C : Classes H) (m : H → E)

def identified : Set H := {h | h ∈ C.full ∧ m h = 0}

def isNull : Prop := (C.identified m ∩ C.restricted).Nonempty

def separation : ℝ := sInf ((fun h => ‖m h‖) '' C.restricted)

theorem separation_nonneg : 0 ≤ C.separation m :=
  Real.sInf_nonneg (by rintro _ ⟨h, _, rfl⟩; exact norm_nonneg _)

theorem separation_le {f : H} (hf : f ∈ C.restricted) : C.separation m ≤ ‖m f‖ :=
  csInf_le ⟨0, by rintro _ ⟨g, _, rfl⟩; exact norm_nonneg _⟩ ⟨f, hf, rfl⟩

theorem le_separation_iff {δ : ℝ} :
    δ ≤ C.separation m ↔ ∀ f ∈ C.restricted, δ ≤ ‖m f‖ := by
  refine ⟨fun h _ hf => h.trans (C.separation_le m hf), fun h => ?_⟩
  apply le_csInf (C.inhabited.image _)
  rintro _ ⟨f, hf, rfl⟩
  exact h f hf

/-- Equation (conditional_moment_distance), including the inner infimum. -/
theorem conditional_moment_distance (hI : (C.identified m).Nonempty) :
    sInf ((fun f => sInf ((fun h => ‖m f - m h‖) '' C.identified m)) '' C.restricted) =
      C.separation m := by
  have he : ∀ f, (fun h => ‖m f - m h‖) '' C.identified m = {‖m f‖} := by
    intro f
    ext x
    constructor
    · rintro ⟨h, hh, rfl⟩
      simp [hh.2]
    · rintro (rfl : x = ‖m f‖)
      obtain ⟨h, hh⟩ := hI
      exact ⟨h, hh, by simp [hh.2]⟩
  simp only [he, csInf_singleton, separation]

theorem null_attains_zero (h : C.isNull m) :
    ∃ f ∈ C.restricted, ‖m f‖ = C.separation m ∧ C.separation m = 0 := by
  obtain ⟨f, hf, hR⟩ := h
  have he : ‖m f‖ = 0 := by rw [hf.2, norm_zero]
  have hs := le_antisymm ((C.separation_le m hR).trans_eq he) (C.separation_nonneg m)
  exact ⟨f, hR, he.trans hs.symm, hs⟩

theorem not_separated_of_null (h : C.isNull m) {δ : ℝ} (hd : 0 < δ) :
    ¬ δ ≤ C.separation m := by
  obtain ⟨_, _, _, hz⟩ := C.null_attains_zero m h
  exact not_le.mpr (hz.trans_lt hd)

theorem separation_antitone (D : Classes H) (h : C.restricted ⊆ D.restricted) :
    D.separation m ≤ C.separation m :=
  (C.le_separation_iff m).mpr fun _ hf => D.separation_le m (h hf)

variable [NormedSpace ℝ E]

/-- Section A.1, replacement of the outcome. The identities need only
hold on the maintained class, not on the ambient function space. -/
theorem rescale (m' : H → E) {r : ℝ} (hr : 0 < r)
    (he : ∀ h ∈ C.full, m' h = r • m h) :
    C.identified m' = C.identified m ∧ (C.isNull m' ↔ C.isNull m) ∧
    C.separation m' = r * C.separation m := by
  have hi : C.identified m' = C.identified m := by
    ext f
    simp only [identified, Set.mem_setOf_eq]
    exact and_congr_right fun hf => by simp [he f hf, hr.ne']
  refine ⟨hi, by unfold isNull; rw [hi], ?_⟩
  have hn : ∀ f ∈ C.restricted, ‖m' f‖ = r * ‖m f‖ :=
    fun f hf => by rw [he f (C.subset hf), norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  apply le_antisymm
  · rw [← div_le_iff₀' hr, C.le_separation_iff]
    intro f hf
    rw [div_le_iff₀' hr, ← hn f hf]
    exact C.separation_le m' hf
  · apply (C.le_separation_iff m').mpr
    intro f hf
    rw [hn f hf]
    exact mul_le_mul_of_nonneg_left (C.separation_le m hf) hr.le

end Classes
end AHT
