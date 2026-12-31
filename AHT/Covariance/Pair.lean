import AHT.Covariance.Simultaneous
import AHT.Geometry.Deterministic

/-! Population and empirical instruments for a single dimension.
All frame choices are quantified. A relative factor is specified even at
singular samples, with no requirement on its inverse at those samples. -/
noncomputable section
open MeasureTheory Real ContinuousLinearMap AHT.Spectral
namespace AHT.Covariance
variable {Z E F R : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup R]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ R]
    {D J c : ℝ} {n : ℕ}

structure SampleFactor (T : E →L[ℝ] E) where
  L : E →L[ℝ] E
  N : E →L[ℝ] E
  gram : (adjoint L).comp L = T
  inverse : Function.Injective L → ∀ x, N (L x) = x

theorem SampleFactor.regular {T : E →L[ℝ] E} (g : SampleFactor T) (h : ‖T-1‖ < 1) :
    Function.Injective g.L := by
  rw [← g.gram] at h
  exact fun _ _ he => near_injective h (congrArg (adjoint g.L) he)

structure Population (d : Dictionaries μ E F R D J) (c : ℝ) where
  V : E →ₗᵢ[ℝ] F
  B : R →ₗᵢ[ℝ] F
  A : E →ₗᵢ[ℝ] F
  spans : Set.range (cross μ d.X d.Y) ⊆ Set.range V
  guided_lb : c ≤ minStretch ((analysisMap V).comp (synth B))
  chosen : Selected V B A ∨ Set.range B ⊆ Set.range A

theorem Population.retains {d : Dictionaries μ E F R D J} (p : Population d c)
    (hc : 0 < c) : Set.range p.B ⊆ Set.range p.A := by
  rcases p.chosen with h | h
  · rintro _ ⟨x,rfl⟩
    have hp : 0 < minStretch (guided p.V p.B) := by
      rw [guided_min]
      exact hc.trans_le p.guided_lb
    exact (h.exhaust (injective_of_pos _ hp)).retains x
  · exact h

structure EmpiricalPair (d : Dictionaries μ E F R D J) (p : Population d c)
    (z : Fin n → Z) where
  x : SampleFactor (empirical d.X d.X z)
  k : SampleFactor (empirical d.Y d.Y z)
  r : SampleFactor (empirical d.W d.W z)
  V : E →ₗᵢ[ℝ] F
  B : R →ₗᵢ[ℝ] F
  A : E →ₗᵢ[ℝ] F
  spans : Set.range ((adjoint k.N).comp ((empirical d.X d.Y z).comp x.N)) ⊆ Set.range V
  retained : Function.Injective k.L → Function.Injective r.L →
    synth B = k.L.comp ((synth p.B).comp r.N)
  chosen : Function.Injective x.L → Function.Injective k.L → Function.Injective r.L →
    (Selected p.V p.B p.A ∧ Selected V B A) ∨
    Set.range (k.L.comp (synth p.A)) ⊆ Set.range A

namespace EmpiricalPair
variable {d : Dictionaries μ E F R D J} {p : Population d c} {z : Fin n → Z}
  (s : EmpiricalPair d p z)

def T := (adjoint s.k.N).comp ((empirical d.X d.Y z).comp s.x.N)
def Λ := s.k.N.comp (synth s.A)

def Aligned (r : ℝ) := ∃ Q : E ≃ₗᵢ[ℝ] E,
  ‖s.Λ.comp (rot Q) - synth p.A‖ + ‖s.Λ.comp (adjoint s.Λ) - projector p.A‖ ≤ r

variable [Nontrivial E] [Nontrivial R] [IsProbabilityMeasure μ]

omit [Nontrivial R] [IsProbabilityMeasure μ] in
/-- For a fixed instrument span, the sample coordinates of each population
direction belong to the sample span. Only the Gram error enters the
projector bound. -/
theorem fixed_span {δ t : ℝ} (f : Relative s.k.L s.k.N δ)
    (hr : Set.range (s.k.L.comp (synth p.A)) ⊆ Set.range s.A)
    (hd : δ ≤ t) (hs : 10*t ≤ 1/2) :
    ‖projector (pull f.U s.A) - projector p.A‖ ≤ 20*t := by
  have hmin : minStretch (synth p.A) = 1 := by
    obtain ⟨x,hx,he⟩ := minStretch_attained (synth p.A)
    exact he.trans ((p.A.norm_map x).trans hx)
  have hv : Set.range (f.D.comp (synth p.A)) ⊆ Set.range (pull f.U s.A) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := hr (Set.mem_range_self x)
    exact ⟨y,(congrArg f.U.symm hy).trans (f.forward _)⟩
  refine relative_projector (S := synth p.A) (Set.Subset.refl _) hv
    (by rw [hmin]; exact one_pos) ?_ hs
  have he : f.D.comp (synth p.A) - synth p.A = (f.D - 1).comp (synth p.A) := by
    ext1 x
    rfl
  rw [he,hmin,mul_one]
  exact ((f.D - 1).opNorm_comp_le _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (synth_bound _)).trans (by
      linarith [f.direct,norm_nonneg (f.D-1)]))

theorem simultaneous {t : ℝ} (hc : 0 < c) (hp : 0 < minStretch (cross μ d.X d.Y))
    (hz : d.Good z) (hδ : radius n J D ≤ t)
    (hrel : radius n J D ≤ t * minStretch (cross μ d.X d.Y))
    (hs1 : 10*t ≤ 1/2) (hs2 : 30*t ≤ c/2) (hs3 : stabilityConstant c * t < 1) :
    |minStretch s.T - minStretch (cross μ d.X d.Y)| ≤ 10*radius n J D ∧
    s.Aligned ((8 + 8 * stabilityConstant c)*t) := by
  have he : radius n J D < 1 := by linarith
  obtain ⟨hb,hx,hk,hr⟩ := hz
  have ix := s.x.regular (hx.trans_lt he)
  have ik := s.k.regular (hk.trans_lt he)
  have ir := s.r.regular (hr.trans_lt he)
  rcases s.chosen ix ik ir with ⟨ha,hah⟩ | hspan
  · exact deterministic_matrix hc hδ hrel hs1 hs2 hs3 hp (d.wx.contraction d.wy)
      p.guided_lb p.spans s.spans ha hah rfl (s.retained ik ir)
      (s.x.inverse ix) (s.k.inverse ik) (s.r.inverse ir)
      (by rw [s.x.gram]; exact hx) (by rw [s.k.gram]; exact hk)
      (by rw [s.r.gram]; exact hr) hb
  · have hd : radius n J D ≤ 1/2 := by linarith
    obtain ⟨e⟩ := relative (by rw [s.x.gram]; exact hx) hd (s.x.inverse ix)
    obtain ⟨f⟩ := relative (by rw [s.k.gram]; exact hk) hd (s.k.inverse ik)
    constructor
    · have hu := (minStretch_weyl (rotate f.U s.T e.U) _).trans
        (e.cross f hd hb (d.wx.contraction d.wy))
      rw [rotated_min] at hu
      exact hu
    · have hq := s.fixed_span f hspan hδ hs1
      have ht : 0 ≤ t := ((norm_nonneg _).trans f.direct).trans hδ
      have hconst : 20*t ≤ stabilityConstant c * t := by
        refine mul_le_mul_of_nonneg_right ?_ ht
        unfold stabilityConstant
        linarith [show 0 ≤ 2/c by positivity]
      obtain ⟨Q,hQ⟩ := feasible_coefficient f (hq.trans_lt (hconst.trans_lt hs3))
      exact ⟨Q,hQ.trans (by linarith)⟩

end EmpiricalPair
end AHT.Covariance
