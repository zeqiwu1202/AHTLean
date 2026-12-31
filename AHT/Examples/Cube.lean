import AHT.Examples.Projection
import AHT.Examples.Marginal

/-! Cube restrictions of the actual Fourier space. The single fixed-ball
entropy input is the bounded-domain, unweighted, square-integrable
specialization of Nickl and Pötscher (2007), Corollary 2(2) and §3.3.2.
Taking the Borel counting measure gives pointwise bracket widths. -/

open MeasureTheory AHT.LowerBound AHT.Power
noncomputable section
namespace AHT.Examples.Spectrum
open Bump FourierSpace
variable {d : ℕ} {p : ℝ}

abbrev Cube (d : ℕ) := {x : Point d // ∀ i, |x i| ≤ 1}

def cubeValue (hp : (d:ℝ) < 2*p) (y : Coeff d) (x : Cube d) := value hp y x.val

def NicklPoetscher : Prop :=
  ∀ (d : ℕ) (_ : 0 < d) (p : ℝ) (hp : (d:ℝ) < 2*p) (R : ℝ), 0 ≤ R →
    ∃ A : ℝ, 0 ≤ A ∧ entropy {h | ∃ y : Coeff d, ‖y‖ ≤ R ∧ cubeValue hp y = h}
      A (d / p)

def clip (x : Point d) (i : Fin d) := max (-1:ℝ) (min 1 (x i))

theorem clip_le (x : Point d) (i : Fin d) : |clip x i| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_id {x : Point d} (h : ∀ i, |x i| ≤ 1) : clip x = x := by
  funext i
  simp only [clip,min_eq_right (abs_le.mp (h i)).2,max_eq_right (abs_le.mp (h i)).1]

theorem clip_continuous : Continuous (clip (d := d)) :=
  continuous_pi fun i => continuous_const.max (continuous_const.min (continuous_apply i))

def project (s : Finset (Fin d)) (x : Point d) : Cube s.card :=
  ⟨fun i => clip x (axes s (.inl i)),fun _ => clip_le _ _⟩

theorem project_cont (s : Finset (Fin d)) : Continuous (project s) :=
  (continuous_pi (fun i => (continuous_apply (axes s (.inl i))).comp clip_continuous)).subtype_mk _

theorem project_identity (s : Finset (Fin d)) (x : Point d)
    {z : Point (Fintype.card {i // i ∉ s})} (hz : ∀ i, |z i| ≤ 1) :
    clip (rearrange (axes s) (fun i => x (axes s (.inl i)),z)) =
      rearrange (axes s) ((project s x).val,z) := by
  funext i
  obtain ⟨j,rfl⟩ := (axes s).surjective i
  cases j with
  | inl j =>
    rw [clip,first,first]
    rfl
  | inr j =>
    rw [clip,last,last]
    exact congrFun (clip_id hz) _

theorem averaged_cube (w : Kernel 1) (s : Finset (Fin d)) (hp : (d:ℝ) < 2*p)
    (hm : (s.card:ℝ) < 2*p) (y : Coeff d) (z : Coeff s.card)
    (he : raw hm z =ᵐ[volume] w.projected (raw hp y ∘ assemble (axes s))) (x : Point d) :
    Additive.average (w.law d) s (value hp y ∘ clip) x = cubeValue hm z (project s x) := by
  rw [w.averaging,cubeValue,← w.evaluate (axes s) hp hm y z he]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : w.density _ t = 0
  · rw [ht,zero_mul,zero_mul]
  have hh (i) := abs_lt.mpr (w.support (w.density_support t ht i))
  rw [Function.comp_apply,project_identity s x (fun i => (hh i).le)]

end AHT.Examples.Spectrum
