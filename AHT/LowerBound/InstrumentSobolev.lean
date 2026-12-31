import AHT.LowerBound.Restriction
import AHT.LowerBound.Tiling

/-! Verify both local instrument inequalities from the Fourier estimate
and the restriction property of the chosen instrument space. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound
open Bump

variable {d J : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set (Point d)} {w V : ℝ} {A : E →ₗ[ℝ] Point d → ℝ}

namespace Tiling
variable (T : Tiling W J)

def evenBlock : Block (Shape.even T.s T.pos d) J :=
  ⟨T.n,T.n_pos,T.card,T.corner,fun _ _ h => T.disjoint _ _ h⟩

def signedBlock : Block (Shape.signed T.i T.s T.pos) J :=
  ⟨T.n,T.n_pos,T.card,T.corner,fun _ _ h => T.disjoint _ _ h⟩

def signedWeights (V : ℝ) (a : Fin J → ℝ) (j : Fin J) :=
  a j * √(V / T.width^d)

theorem normalized (hV : 0 < V) (a : Fin J → ℝ) :
    rms (T.signedWeights V a) = √(V/T.s^d) * √(∑ j, a j ^ 2) := by
  have hs := T.pos
  have ht := T.width_pos
  have hj : 0 < (J:ℝ) := by exact_mod_cast T.count
  rw [rms,← Real.sqrt_mul (by positivity)]
  simp only [signedWeights,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ V / T.width^d),← sum_mul]
  rw [T.width_power]
  congr 1
  field_simp

theorem signed_eq (hW : 0 < volume.real W) (a : Fin J → ℝ) :
    T.signedBlock.series (T.signedWeights (volume.real W) a) =
      fun x => ∑ j, a j * (T.grid hW (Set.Subset.refl W)).u (some j) x := by
  funext x
  apply sum_congr rfl
  intro j _
  exact mul_assoc _ _ _

theorem even_eq (hW : 0 < volume.real W) (a : Fin J → ℝ) :
    T.evenBlock.series a =
      fun x => ∑ j, a j * (T.grid hW (Set.Subset.refl W)).b j x := rfl

end Tiling

namespace Window
variable (Y : Window W)

def evenConstant (w : ℝ) := (Shape.even Y.s Y.pos d).constant (d*w)

def oddConstant (w : ℝ) :=
  (Shape.signed Y.i Y.s Y.pos).constant (d*w) * √(volume.real W/Y.s^d)

def auxConstant (w : ℝ) := fourierNorm (d*w) (localOdd Y.i Y.b Y.s (volume.real W))

end Window

namespace Tiling
variable (T : Tiling W J) (hW : 0 < volume.real W)
    (hm : MeasurableSet W) (Y : Restriction W A (d*w)) (hw : 0 ≤ w)
    {S : ℝ}
include hm Y hw

theorem localProfiles (hs : 0 ≤ S)
    (hone : ∀ ρ : Measure (Point d), ρ ≪ volume.restrict W → Represented A ρ (fun _ => 1) S)
    (he : T.evenConstant w ≤ S) (ho : T.oddConstant w ≤ S) (ha : T.auxConstant w ≤ S) :
    LocalProfiles (T.grid hW (Set.Subset.refl W)) A w S := by
  let G := T.grid hW (Set.Subset.refl W)
  have hρ : G.law ≪ volume.restrict W :=
    Measure.AbsolutelyContinuous.rfl.smul_left _
  have hd : 0 < d := Nat.zero_lt_of_lt T.i.isLt
  refine ⟨⟨hs,hone _ hρ,?_⟩,?_,?_⟩
  · exact (Y.represented hm hρ (localOdd_smooth T.i T.b T.s (volume.real W))
      (localOdd_compact _ _ T.pos _)).mono ha
  · intro a z hz
    have hp : 0 ≤ z := (abs_nonneg _).trans (hz ⟨0,T.count⟩)
    rw [← T.even_eq hW]
    refine (Y.represented hm hρ (T.evenBlock.series_smooth a)
      (T.evenBlock.series_compact a)).mono ?_
    exact (T.evenBlock.scaling_max a hd hw hp hz).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hp)
  intro a
  rw [← T.signed_eq hW]
  let u := T.signedWeights (volume.real W) a
  refine (Y.represented hm hρ (T.signedBlock.series_smooth u)
    (T.signedBlock.series_compact u)).mono ((T.signedBlock.scaling u hd hw).trans ?_)
  unfold u
  rw [T.normalized hW]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ho
    (Real.rpow_nonneg (Nat.cast_nonneg J) w)) (Real.sqrt_nonneg _))
  unfold Window.oddConstant
  ring

end Tiling
end AHT.LowerBound
