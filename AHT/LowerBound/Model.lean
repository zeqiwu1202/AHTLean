import AHT.LowerBound.ConditionalDesign

/-! A common conditional design and a response density indexed by a structural
solution. The reference measure μ on X is already normalized to probability. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound
open Separation Response Design

variable {d J : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}

structure Model (d J : ℕ) (μ : Measure X) where
  G : Grid d J
  A : Placement J X
  balanced : Balanced A μ
  ν : ℝ
  ν₀ : 0 < ν
  ν₁ : ν ≤ 1/4
  B : ℝ
  B₀ : 0 < B
  T : ℝ
  T₀ : 0 ≤ T
  M : ℝ
  M₀ : 0 ≤ M
  K : ℝ
  K₀ : 0 ≤ K
  maxK : ℝ
  K₁ : K ≤ maxK
  h₀ : X → ℝ
  h₀_meas : Measurable h₀
  h₀_bdd : ∀ x, |h₀ x| ≤ B
  t : X → ℝ
  t_meas : Measurable t
  t_bdd : ∀ x, |t x| ≤ T
  V : ℝ
  V₀ : 0 < V
  τ : ℝ
  τ₀ : 0 < τ
  τ₁ : τ < 1

namespace Model
variable (P : Model d J μ)

def Candidate (φ : X → ℝ) : Prop := Measurable φ ∧ ∀ x, |φ x| ≤ P.B

def C := P.maxK + 3*P.B + P.T + 1

theorem C_pos : 0 < P.C := by
  unfold C
  linarith [P.K₀, P.K₁, P.B₀, P.T₀]

def c := scale P.τ P.V P.C

theorem c_pos : 0 < P.c := scale_pos P.τ₀ P.τ₁ P.V₀ P.C_pos

def H := P.G.branch P.A P.ν P.t P.h₀ P.K P.M

def xLaw := P.G.xLaw P.A μ P.ν

instance [IsProbabilityMeasure μ] (w : Bump.Point d) : IsProbabilityMeasure (P.xLaw w) :=
  P.G.xLaw_prob P.balanced P.ν₀.le P.ν₁ w

def coeff (φ : X → ℝ) : Coeff J :=
  Grid.integrateCoeff μ (Grid.pointCoeff P.A (fun x => φ x - P.h₀ x) P.t P.K P.M)

def avg (φ : X → ℝ) (w : Bump.Point d) := ∫ x, P.H x w (φ x) ∂P.xLaw w

def f (h : X → ℝ) (x : X) (w : Bump.Point d) : ℝ → ℝ :=
  density (P.H x w) P.τ P.c (P.avg h w) P.B

def moment (h φ : X → ℝ) (w : Bump.Point d) :=
  ∫ x, ((∫ y in Set.Iic (φ x), P.f h x w y) - P.τ) ∂P.xLaw w

def avgVector (φ : X → ℝ) : Lp ℝ 2 P.G.law :=
  expansion P.G.profiles (P.coeff φ) (c₀ P.G.bound) P.ν

def momentVector (h φ : X → ℝ) : Lp ℝ 2 P.G.law :=
  P.c • (P.avgVector φ - P.avgVector h)

variable {φ h : X → ℝ}

theorem regular (x : X) (w : Bump.Point d) : Regular (P.H x w) :=
  P.G.branch_regular P.A P.ν P.t P.h₀ P.K P.M x w P.ν₀.le P.ν₁

theorem H_bound (x : X) (w : Bump.Point d) {y : ℝ} (hy : |y| ≤ P.B) :
    |P.H x w y| ≤ P.C :=
  P.G.branch_size P.A P.ν P.t P.h₀ P.K P.M x w P.ν₀.le P.ν₁ P.M₀
    hy (P.h₀_bdd x) (P.t_bdd x) P.K₀ P.K₁

theorem avg_bound [IsProbabilityMeasure μ] (hh : P.Candidate h) (w : Bump.Point d) : |P.avg h w| ≤ P.C :=
  conditional_bound (g := fun x => P.H x w) (fun x => P.H_bound x w (hh.2 x))

theorem response_probability (h : X → ℝ) (x : X) (w : Bump.Point d) :
    Integrable (P.f h x w) volume ∧ ∫ y, P.f h x w y = 1 :=
  ⟨density_integrable (P.regular x w) P.B₀.le, density_integral (P.regular x w) P.B₀.le⟩

theorem response_bounds [IsProbabilityMeasure μ] (hh : P.Candidate h) (x : X) (w : Bump.Point d) (y : ℝ) :
    0 ≤ P.f h x w y ∧ P.f h x w y ≤ max 1 (3*P.c/2) := by
  have hm := P.avg_bound hh w
  have hl := P.H_bound x w (show |-P.B| ≤ P.B by rw [abs_neg, abs_of_pos P.B₀])
  have hr := P.H_bound x w (show |P.B| ≤ P.B by rw [abs_of_pos P.B₀])
  exact density_bounds (P.regular x w) P.B₀.le P.c_pos.le
    (cdf_mem P.τ₀ P.τ₁ P.V₀ P.C_pos hm hl) (cdf_mem P.τ₀ P.τ₁ P.V₀ P.C_pos hm hr) y

private theorem bounded_integrable {ρ : Measure X} [IsFiniteMeasure ρ] {g : X → ℝ} {C : ℝ}
    (hm : Measurable g) (hb : ∀ x, |g x| ≤ C) : Integrable g ρ :=
  Integrable.of_bound hm.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hb x)

variable [IsProbabilityMeasure μ]

theorem H_integrable (hφ : P.Candidate φ) (w : Bump.Point d) :
    Integrable (fun x => P.H x w (φ x)) (P.xLaw w) := by
  have hz : Integrable (fun x => φ x - P.h₀ x) (P.xLaw w) :=
    (bounded_integrable hφ.1 hφ.2).sub (bounded_integrable P.h₀_meas P.h₀_bdd)
  have hi := Grid.integrableCoeff_of_measurable (K := P.K) (M := P.M) P.A hz
    (bounded_integrable P.t_meas P.t_bdd) P.balanced.first P.balanced.aux P.balanced.geo
  simp only [H, Grid.branch_eval, Grid.threshold]
  exact (((integrable_finsetSum _ (fun j _ => hi.a j)).add hi.offset).add
    (hi.cap.mul_const _)).add (hi.rem.mul_const _)

theorem avg_eq (hφ : P.Candidate φ) (w : Bump.Point d) :
    P.avg φ w = P.G.evaluate P.ν (P.coeff φ) w := by
  have hz : Integrable (fun x => φ x - P.h₀ x) μ :=
    (bounded_integrable hφ.1 hφ.2).sub (bounded_integrable P.h₀_meas P.h₀_bdd)
  simp only [avg, H, Grid.branch_eval]
  exact P.G.xLaw_threshold P.balanced P.ν₀.le P.ν₁ hz
    (bounded_integrable P.t_meas P.t_bdd) P.K P.M w

theorem moment_eq (hφ : P.Candidate φ) (h : X → ℝ) (w : Bump.Point d) :
    P.moment h φ w = P.c * (P.avg φ w - P.avg h w) :=
  conditional_moment (g := fun x => P.H x w) P.τ P.c (fun x => P.regular x w)
    (fun x => abs_le.mp (hφ.2 x)) (P.H_integrable hφ w)

theorem npqiv (hh : P.Candidate h) (w : Bump.Point d) : P.moment h h w = 0 := by
  rw [P.moment_eq hh, sub_self, mul_zero]

theorem avgVector_rep (hφ : P.Candidate φ) :
    (⇑(P.avgVector φ)) =ᵐ[P.G.law] P.avg φ := by
  refine (P.G.expansion_rep P.ν (P.coeff φ)).trans ?_
  exact Filter.Eventually.of_forall fun w => (P.avg_eq hφ w).symm

theorem momentVector_rep (hh : P.Candidate h) (hφ : P.Candidate φ) :
    (⇑(P.momentVector h φ)) =ᵐ[P.G.law] P.moment h φ := by
  refine (Lp.coeFn_smul P.c (P.avgVector φ - P.avgVector h)).trans ?_
  have hsub := (Lp.coeFn_sub (P.avgVector φ) (P.avgVector h)).trans
    ((P.avgVector_rep hφ).sub (P.avgVector_rep hh))
  refine (hsub.const_smul P.c).trans ?_
  exact Filter.Eventually.of_forall fun w => (P.moment_eq hφ h w).symm

end Model
end AHT.LowerBound
