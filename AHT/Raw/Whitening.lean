import AHT.Raw.Transform
import AHT.Power.MeasurableMatrixRoot

/-! Population standardization and empirical factors in one coordinate system. -/
noncomputable section
open MeasureTheory ContinuousLinearMap InnerProductSpace
open AHT.Power.MatrixOps AHT.Spectral AHT.Covariance
namespace AHT.Raw
variable {Z E F R : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup R]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ R] {n : ℕ}

structure Root (G : E →L[ℝ] E) where
  P : E →L[ℝ] E
  positive : P.IsPositive
  square : P.comp P = G

def rootOf {G : E →L[ℝ] E} (h : G.IsPositive) : Root G where
  P := root G
  positive := root_positive G
  square := root_square h

namespace Root
variable {G : E →L[ℝ] E} (p : Root G)
def N := Ring.inverse p.P

theorem symm : adjoint p.P = p.P := adjoint_positive p.positive
theorem Nsymm : adjoint p.N = p.N := adjoint_inv p.positive

omit [FiniteDimensional ℝ E] in
theorem square_apply (x : E) : p.P (p.P x) = G x := DFunLike.congr_fun p.square x

omit [FiniteDimensional ℝ E] in
theorem inj (h : Function.Injective G) : Function.Injective p.P := by
  intro a b hab
  apply h
  rw [← p.square,comp_apply,comp_apply,hab]

theorem cancel (h : Function.Injective G) (x : E) : p.P (p.N x) = x :=
  apply_inverse (p.inj h) x

theorem cancel' (h : Function.Injective G) (x : E) : p.N (p.P x) = x :=
  inverse_apply (p.inj h) x

end Root

structure Standard (μ : Measure Z) (X : Z → E) extends Root (cross μ X X) where
  regular : Function.Injective (cross μ X X)

namespace Standard
variable {X : Z → E} (p : Standard μ X)

def white := p.N ∘ X

theorem restore (z : Z) : p.P (p.white z) = X z := p.cancel p.regular _

variable [IsFiniteMeasure μ] in
include p in
omit [FiniteDimensional ℝ E] in
theorem integrable : Integrable (observation X X) μ := by
  rcases subsingleton_or_nontrivial E with hs|hs
  · have he : observation X X = 0 := by
      funext z; apply ContinuousLinearMap.ext; intro x; exact Subsingleton.elim _ _
    rw [he]
    exact integrable_const _
  by_contra hn
  obtain ⟨a,b,hab⟩ := exists_pair_ne E
  exact hab (p.regular (by rw [cross,integral_undef hn]; rfl))

theorem gram [IsFiniteMeasure μ] : cross μ p.white p.white = 1 := by
  rw [white, cross_transform X X _ _ p.integrable, p.Nsymm]
  apply ContinuousLinearMap.ext
  intro x
  rw [comp_apply,comp_apply,← p.square_apply,p.cancel p.regular,p.cancel' p.regular,one_apply]

theorem whiten [IsFiniteMeasure μ] {d : ℝ} (hm : StronglyMeasurable X) (hb : ∀ z, ‖p.N (X z)‖^2 ≤ d) :
    White μ p.white d :=
  ⟨p.N.continuous.comp_stronglyMeasurable hm,hb,p.gram⟩

variable {z : Fin n → Z} (s : Root (empirical X X z))

def sample : SampleFactor (empirical p.white p.white z) where
  L := s.P.comp p.N
  N := p.P.comp s.N
  gram := by
    rw [adjoint_comp,s.symm,p.Nsymm,white,empirical_transform,p.Nsymm]
    apply ContinuousLinearMap.ext
    intro x
    simp only [comp_apply,s.square_apply]
  inverse := by
    intro hi x
    have hi' : Function.Injective s.P := by
      intro a b he
      have he' : p.P a = p.P b := hi (by
        rw [comp_apply,comp_apply,p.cancel' p.regular,p.cancel' p.regular,he])
      exact p.inj p.regular he'
    rw [comp_apply,comp_apply]
    change p.P (Ring.inverse s.P (s.P _)) = _
    rw [inverse_apply hi',p.cancel p.regular]

theorem sample_regular (h : Function.Injective (p.sample s).L) :
    Function.Injective (empirical X X z) := by
  have hi : Function.Injective s.P := by
    intro a b he
    apply p.inj p.regular
    apply h
    change s.P (p.N (p.P a)) = s.P (p.N (p.P b))
    rw [p.cancel' p.regular,p.cancel' p.regular,he]
  rw [← s.square]
  exact hi.comp hi

theorem sample_unscale (a : E) : adjoint (p.sample s).N (p.N a) = s.N a := by
  change adjoint (p.P.comp s.N) (p.N a) = _
  rw [adjoint_comp,p.symm,s.Nsymm,comp_apply,p.cancel p.regular]

theorem sample_cross {Y : Z → F} (q : Standard μ Y) (t : Root (empirical Y Y z)) :
    (adjoint (q.sample t).N).comp ((empirical p.white q.white z).comp (p.sample s).N) =
      t.N.comp ((empirical X Y z).comp s.N) := by
  unfold white
  rw [empirical_transform X Y p.N q.N,p.Nsymm]
  apply ContinuousLinearMap.ext
  intro x
  simp only [comp_apply,q.sample_unscale]
  change t.N (empirical X Y z (p.N (p.P (s.N x)))) = _
  rw [p.cancel' p.regular]

end Standard
end AHT.Raw
