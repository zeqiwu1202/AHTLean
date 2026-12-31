import AHT.LowerBound.Tiling
import AHT.LowerBound.ConditionalDesign

/-! First and second structural subcells, and their lifts to X. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound
open Bump

variable {d J : ℕ} {U : Set (Point d)}

theorem cell_measurable (a : Point d) (s : ℝ) : MeasurableSet (cell a s) :=
  MeasurableSet.univ_pi (fun _ => measurableSet_Ioo)

namespace Tiling
variable (T : Tiling U J)

def box (j : Fin J) := cell (T.corner j) T.width
def auxiliary := cell T.b T.s

def offset (j : Fin J) (u : ℝ) (i : Fin d) :=
  T.corner j i + (if i = T.i then u else 1/4) * T.width

def subcell (j : Fin J) (u : ℝ) := cell (T.offset j u) (T.width/8)

theorem subcell_le (j : Fin J) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) (7/8)) :
    T.subcell j u ⊆ T.box j := by
  intro x hx i _
  have h := hx i trivial
  have hp := T.width_pos
  simp only [offset,Set.mem_Ioo] at h
  split at h
  · have h₀ := mul_nonneg hu.1 hp.le
    have h₁ := mul_le_mul_of_nonneg_right hu.2 hp.le
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  exact ⟨by linarith [h.1],by linarith [h.2]⟩

theorem first_le (j : Fin J) : T.subcell j (1/8) ⊆ T.box j :=
  T.subcell_le j (by norm_num)

theorem second_le (j : Fin J) : T.subcell j (3/8) ⊆ T.box j :=
  T.subcell_le j (by norm_num)

theorem apart_subcell (j : Fin J) :
    Disjoint (T.subcell j (1/8)) (T.subcell j (3/8)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have h₁ := (hx T.i trivial).2
  have h₂ := (hy T.i trivial).1
  simp only [offset,if_pos] at h₁ h₂
  linarith [T.width_pos]

theorem box_sub (j : Fin J) : T.box j ⊆ U := (T.within j).trans T.local_sub
theorem first_sub (j : Fin J) : T.subcell j (1/8) ⊆ U := (T.first_le j).trans (T.box_sub j)
theorem second_sub (j : Fin J) : T.subcell j (3/8) ⊆ U := (T.second_le j).trans (T.box_sub j)

end Tiling

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The normalized structural measure has constant projected density on
the construction rectangle. The unused coordinates contribute a factor R. -/
structure Rectangle (μ : Measure X) (U : Set (Point d)) where
  π : X → Point d
  meas : Measurable π
  region : Set X
  geo : Set X
  region_meas : MeasurableSet region
  geo_meas : MeasurableSet geo
  apart : Disjoint region geo
  V : ℝ
  R : ℝ
  vol : 0 < V
  factor : 0 < R
  integral : ∀ S : Set (Point d), MeasurableSet S → S ⊆ U → ∀ f : Point d → ℝ,
    ∫ x in region ∩ π ⁻¹' S, f (π x) ∂μ = (∫ x in S, f x) * R / V

namespace Rectangle
variable (Q : Rectangle μ U) (T : Tiling U J)

def lift (S : Set (Point d)) := Q.region ∩ Q.π ⁻¹' S

theorem lift_meas {S : Set (Point d)} (hS : MeasurableSet S) : MeasurableSet (Q.lift S) :=
  Q.region_meas.inter (hS.preimage Q.meas)

theorem lift_sub {S D : Set (Point d)} (hS : S ⊆ D) : Q.lift S ⊆ Q.lift D :=
  fun _ h => ⟨h.1,hS h.2⟩

theorem lift_disjoint {S D : Set (Point d)} (hS : Disjoint S D) :
    Disjoint (Q.lift S) (Q.lift D) :=
  Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp hS hx.2 hy.2)

def placement : Placement J X where
  E j := Q.lift (T.box j)
  E₁ j := Q.lift (T.subcell j (1/8))
  E₂ j := Q.lift (T.subcell j (3/8))
  first j := Q.lift_sub (T.first_le j)
  second j := Q.lift_sub (T.second_le j)
  disjoint j k h := Q.lift_disjoint (T.disjoint j k h)
  aux := Q.lift T.auxiliary
  geo := Q.geo
  subregions j := Q.lift_disjoint (T.apart_subcell j)
  away j := by
    rw [Set.disjoint_left]
    rintro x (hx | hx) hy
    · exact Set.disjoint_left.mp T.apart (T.within j hy.2) hx.2
    exact Set.disjoint_left.mp Q.apart hy.1 hx
  separate := Disjoint.mono_left Set.inter_subset_left Q.apart

theorem cell_mass {a : Point d} {s : ℝ} (hs : 0 < s) (h : cell a s ⊆ U) :
    μ.real (Q.lift (cell a s)) = s^d * Q.R / Q.V := by
  simpa [lift,cell_volume a hs] using Q.integral (cell a s) (cell_measurable _ _) h (fun _ => 1)

theorem balanced : Balanced (Q.placement T) μ where
  measurable _ := Q.lift_meas (cell_measurable _ _)
  first _ := Q.lift_meas (cell_measurable _ _)
  second _ := Q.lift_meas (cell_measurable _ _)
  aux := Q.lift_meas (cell_measurable _ _)
  geo := Q.geo_meas
  equal := ⟨T.width^d * Q.R / Q.V,fun j => Q.cell_mass T.width_pos (T.box_sub j)⟩
  matched j := by
    have hp := div_pos T.width_pos (by norm_num : (0:ℝ) < 8)
    exact (Q.cell_mass hp (T.first_sub j)).trans (Q.cell_mass hp (T.second_sub j)).symm

end Rectangle
end AHT.LowerBound
