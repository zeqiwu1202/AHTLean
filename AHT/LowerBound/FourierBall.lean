import AHT.LowerBound.FourierRestriction
import AHT.LowerBound.BoundaryLimit

/-! Structural classes defined directly from the closed Sobolev ball and
a nonempty subset. The uniform bound has a margin of one. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound.FourierSpace
open Bump

variable {d : ℕ} {p R : ℝ} {X : Type*} [MeasurableSpace X]
    {Ω : Set X} {π : X → Point d} {hp : (d:ℝ) < 2*p}

def bound (hp : (d:ℝ) < 2*p) (R : ℝ) := 1 + constant hp * R

theorem bound_pos (hp : (d:ℝ) < 2*p) (hr : 0 ≤ R) : 0 < bound hp R :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (constant_nonneg hp) hr)

omit [MeasurableSpace X] in
theorem slack (f : Space Ω π hp) (hf : ‖f‖ ≤ R) (x : X) :
    |eval Ω π hp f x| + 1 ≤ bound hp R := by
  rw [bound,add_comm]
  exact add_le_add le_rfl ((eval_bound Ω π hp f x).trans
    (mul_le_mul_of_nonneg_left hf (constant_nonneg hp)))

structure Ball (Ω : Set X) (π : X → Point d) (hp : (d:ℝ) < 2*p) (R : ℝ) where
  domain : MeasurableSet Ω
  coordinates : Measurable π
  null : Set (Space Ω π hp)
  subset : ∀ f ∈ null, ‖f‖ ≤ R
  inhabited : null.Nonempty

namespace Ball
variable (H : Ball Ω π hp R)

def candidate (f : Space Ω π hp) (hf : ‖f‖ ≤ R) : Candidates X (bound hp R) :=
  ⟨eval Ω π hp f,eval_measurable Ω π hp H.domain H.coordinates f,
    fun x => (le_add_of_nonneg_right zero_le_one).trans (slack f hf x)⟩

def classes : Classes (Candidates X (bound hp R)) where
  full := {φ | ∃ f : Space Ω π hp, ‖f‖ ≤ R ∧ eval Ω π hp f = φ.val}
  restricted := {φ | ∃ f ∈ H.null, eval Ω π hp f = φ.val}
  subset := by
    rintro φ ⟨f,hf,he⟩
    exact ⟨f,H.subset f hf,he⟩
  inhabited := by
    obtain ⟨f,hf⟩ := H.inhabited
    exact ⟨H.candidate f (H.subset f hf), f, hf, rfl⟩

theorem full (f : Space Ω π hp) (hf : ‖f‖ ≤ R) :
    ∃ φ ∈ H.classes.full, eval Ω π hp f = φ.val :=
  ⟨H.candidate f hf,⟨f,hf,rfl⟩,rfl⟩

theorem restricted (f : Space Ω π hp) (hf : f ∈ H.null) :
    ∃ φ ∈ H.classes.restricted, eval Ω π hp f = φ.val :=
  ⟨H.candidate f (H.subset f hf),⟨f,hf,rfl⟩,rfl⟩

theorem margin (φ : Candidates X (bound hp R)) (hφ : φ ∈ H.classes.full) (x : X) :
    φ.val x + 1 ≤ bound hp R := by
  obtain ⟨f,hf,he⟩ := hφ
  rw [← he]
  exact (add_le_add (le_abs_self _) le_rfl).trans (slack f hf x)

end Ball
end AHT.LowerBound.FourierSpace
