import AHT.Raw.Observed

/-! Construct the two coordinate systems for a fixed slot. -/
noncomputable section
open MeasureTheory ContinuousLinearMap InnerProductSpace
open AHT.Power.MatrixOps AHT.Spectral AHT.Covariance
namespace AHT.Raw
variable {Z E F R : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup R]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ R] {n : ℕ}
variable {d : Bases Z E F R} {D J c : ℝ} [IsFiniteMeasure μ]

namespace Standard
variable {X : Z → E} (p : Standard μ X) {z : Fin n → Z}
  (s : Root (empirical X X z))

/-- L measures the original Gram error. N uses the Step 1 inverse even off
the concentration event. The inverse identity is required only on regular samples. -/
def adjusted : SampleFactor (empirical p.white p.white z) where
  L := (p.sample s).L
  N := p.P.comp (rootOf (Ridge.positive _ (empirical_pos X z))).N
  gram := (p.sample s).gram
  inverse := by
    intro hi
    have he : (rootOf (Ridge.positive _ (empirical_pos X z))).N = s.N := by
      have he' := Ridge.unchanged _ (p.sample_regular s hi)
      have hu : root (empirical X X z) = s.P := by
        exact root_unique s.positive s.square
      exact congrArg Ring.inverse ((congrArg root he').trans hu)
    rw [he]
    exact (p.sample s).inverse hi

omit [IsFiniteMeasure μ] in
theorem unscale_adjusted (a : E) :
    adjoint (p.adjusted s).N (p.N a) = (rootOf (Ridge.positive _ (empirical_pos X z))).N a := by
  let t := rootOf (Ridge.positive _ (empirical_pos X z))
  change adjoint (p.P.comp t.N) (p.N a) = t.N a
  rw [adjoint_comp,p.symm,t.Nsymm,comp_apply,p.cancel p.regular]

omit [IsFiniteMeasure μ] in
theorem cross_adjusted {Y : Z → F} (q : Standard μ Y) (t : Root (empirical Y Y z)) :
    (adjoint (q.adjusted t).N).comp ((empirical p.white q.white z).comp (p.adjusted s).N) =
      (rootOf (Ridge.positive _ (empirical_pos Y z))).N.comp
        ((empirical X Y z).comp (rootOf (Ridge.positive _ (empirical_pos X z))).N) := by
  unfold white
  rw [empirical_transform X Y p.N q.N,p.Nsymm]
  apply ContinuousLinearMap.ext
  intro x
  simp only [comp_apply,q.unscale_adjusted]
  change (rootOf (Ridge.positive _ (empirical_pos Y z))).N (empirical X Y z (p.N (p.P ((rootOf (Ridge.positive _ (empirical_pos X z))).N x)))) = _
  rw [p.cancel' p.regular]

end Standard

structure Pair (d : Bases Z E F R) (μ : Measure Z) [IsFiniteMeasure μ] (D J c : ℝ) where
  x : Standard μ d.X
  k : Standard μ d.Y
  bx : ∀ z, ‖x.N (d.X z)‖^2 ≤ D*J
  byk : ∀ z, ‖k.N (d.Y z)‖^2 ≤ D*J
  ex : (Module.finrank ℝ E : ℝ) ≤ D*J/2
  ey : (Module.finrank ℝ F : ℝ) ≤ D*J/2
  V : E →ₗᵢ[ℝ] F
  A : E →ₗᵢ[ℝ] F
  spans : Set.range (cross μ x.white k.white) ⊆ Set.range V
  guided : c ≤ minStretch ((analysisMap V).comp (synth (k.kept d.ι)))
  chosen : Selected V (k.kept d.ι) A

namespace Pair
variable (p : Pair d μ D J c) (q : d.Choice n) (z : Fin n → Z)

def dictionary : Dictionaries μ E F R D J where
  X := p.x.white
  Y := p.k.white
  W := (p.k.sub d.ι).white
  wx := p.x.whiten d.mx p.bx
  wy := p.k.whiten d.my p.byk
  ww := (p.k.sub d.ι).whiten d.mw (fun z => (p.k.kept_bound d.ι _).trans (p.byk z))
  ex := p.ex
  ey := p.ey
  ew := le_trans (Nat.cast_le.mpr
    (LinearMap.finrank_le_finrank_of_injective d.ι.injective)) p.ey

def population : Population p.dictionary c where
  V := p.V
  A := p.A
  B := p.k.kept d.ι
  spans := p.spans
  guided_lb := p.guided
  chosen := Or.inl p.chosen

def sample : EmpiricalPair p.dictionary p.population z where
  x := p.x.adjusted (d.x z)
  k := p.k.adjusted (d.k z)
  r := (p.k.sub d.ι).sample (d.r z)
  V := q.V z
  A := q.A z
  B := d.B z
  spans := by
    have ht := p.x.cross_adjusted (d.x z) p.k (d.k z)
    exact ht.symm ▸ q.spans z
  retained := by
    intro hk _
    exact (d.B_eq z (p.k.sample_regular (d.k z) hk)).trans
      (p.k.kept_sample d.ι (d.k z) (d.r z))
  chosen := fun _ _ _ => Or.inl ⟨p.chosen,q.selected z⟩

theorem sample_eq : (p.sample q z).T = d.T z :=
  p.x.cross_adjusted (d.x z) p.k (d.k z)

theorem loading_eq (w : F) :
    q.loadings z w = adjoint (p.sample q z).Λ (p.k.N w) := by
  change analysisMap (q.A z) ((d.kA z).N w) =
    adjoint ((p.k.adjusted (d.k z)).N.comp (synth (q.A z))) (p.k.N w)
  rw [adjoint_comp,comp_apply,p.k.unscale_adjusted]
  rfl

theorem kept_eq (w : F) :
    analysisMap p.population.B (p.k.N w) = (p.k.sub d.ι).N (analysisMap d.ι w) :=
  p.k.kept_eq d.ι w

end Pair
end AHT.Raw
