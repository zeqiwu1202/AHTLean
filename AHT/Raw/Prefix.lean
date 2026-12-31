import AHT.Raw.Whitening

/-! Retaining the first r original functions after orthonormalization. -/
noncomputable section
open MeasureTheory ContinuousLinearMap InnerProductSpace
open AHT.Power.MatrixOps AHT.Spectral AHT.Covariance
namespace AHT.Raw
variable {Z E F R : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup R]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ R] {n : ℕ}

variable {G : F →L[ℝ] F} {H : R →L[ℝ] R} (ι : R →ₗᵢ[ℝ] F)

def block (ι : R →ₗᵢ[ℝ] F) (G : F →L[ℝ] F) := (analysisMap ι).comp (G.comp (synth ι))

theorem block_factor (p : Root G) : block ι G =
    (adjoint (p.P.comp (synth ι))).comp (p.P.comp (synth ι)) := by
  rw [adjoint_comp,p.symm]
  apply ContinuousLinearMap.ext
  intro x
  simp only [block,analysisMap,comp_apply,p.square_apply]

theorem block_regular (p : Root G) (h : Function.Injective G) :
    Function.Injective (block ι G) := by
  rw [block_factor ι p]
  exact (p.P.comp (synth ι)).adjoint_comp_self_injective_iff.mpr ((p.inj h).comp ι.injective)

theorem block_positive (p : Root G) : (block ι G).IsPositive := by
  rw [block_factor ι p]
  exact isPositive_adjoint_comp_self _

variable (Y : Z → F)
def first := (analysisMap ι) ∘ Y

omit [MeasurableSpace Z] in
theorem empirical_first (z : Fin n → Z) :
    empirical (first ι Y) (first ι Y) z = block ι (empirical Y Y z) := by
  rw [first,analysisMap,empirical_transform,adjoint_adjoint]
  rfl

variable {Y}
namespace Standard
variable (p : Standard μ Y)

include p in
theorem cross_first [IsFiniteMeasure μ] :
    cross μ (first ι Y) (first ι Y) = block ι (cross μ Y Y) := by
  rw [first,analysisMap,cross_transform Y Y _ _ p.integrable,adjoint_adjoint]
  rfl

def sub [IsFiniteMeasure μ] : Standard μ (first ι Y) where
  toRoot := rootOf (by rw [p.cross_first ι]; exact block_positive ι p.toRoot)
  regular := by rw [p.cross_first ι]; exact block_regular ι p.toRoot p.regular
end Standard

namespace Root
variable (p : Root G) (r : Root H) (he : H = block ι G) (hr : Function.Injective H)

def columns := p.P.comp ((synth ι).comp r.N)

include he hr in
theorem columns_norm (x : R) : ‖columns ι p r x‖ = ‖x‖ := by
  have ha : (adjoint (columns ι p r)).comp (columns ι p r) = 1 := by
    rw [columns,adjoint_comp,adjoint_comp,p.symm,r.Nsymm]
    apply ContinuousLinearMap.ext
    intro y
    simp only [comp_apply,p.square_apply,one_apply]
    change r.N (block ι G (r.N y)) = _
    rw [← he,← r.square_apply,r.cancel hr,r.cancel' hr]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← adjoint_inner_right]
  change inner ℝ x (((adjoint (columns ι p r)).comp (columns ι p r)) x) = _
  rw [ha,one_apply,real_inner_self_eq_norm_sq]

def frame (he : H = block ι G) (hr : Function.Injective H) : R →ₗᵢ[ℝ] F where
  toLinearMap := (columns ι p r).toLinearMap
  norm_map' := columns_norm ι p r he hr

theorem recover (h : Function.Injective G) (x : F) :
    adjoint (columns ι p r) (p.N x) = r.N (analysisMap ι x) := by
  rw [columns,adjoint_comp,adjoint_comp,r.Nsymm,p.symm,comp_apply,p.cancel h]
  rfl

end Root

namespace Standard
variable [IsFiniteMeasure μ] (p : Standard μ Y)

def kept := p.toRoot.frame ι (p.sub ι).toRoot (p.cross_first ι) (p.sub ι).regular

theorem kept_eq (x : F) :
    analysisMap (p.kept ι) (p.N x) = (p.sub ι).N (analysisMap ι x) :=
  p.toRoot.recover ι (p.sub ι).toRoot p.regular x

theorem kept_bound (x : F) :
    ‖(p.sub ι).N (analysisMap ι x)‖^2 ≤ ‖p.N x‖^2 := by
  rw [← p.kept_eq ι]
  linarith [split_norm (p.kept ι) (p.N x), sq_nonneg ‖residual (p.kept ι) (p.N x)‖]

theorem kept_sample {z : Fin n → Z} (k : Root (empirical Y Y z))
    (r : Root (empirical (first ι Y) (first ι Y) z)) :
    Root.columns ι k r =
      (p.sample k).L.comp ((synth (p.kept ι)).comp ((p.sub ι).sample r).N) := by
  apply ContinuousLinearMap.ext
  intro x
  change k.P (ι (r.N x)) =
    k.P (p.N (p.P (ι ((p.sub ι).N ((p.sub ι).P (r.N x))))))
  rw [p.cancel' p.regular,(p.sub ι).cancel' (p.sub ι).regular]

end Standard
end AHT.Raw
