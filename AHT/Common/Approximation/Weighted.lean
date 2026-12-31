import AHT.Common.Approximation.Pull

/-! Transfer to a law with bounded density. The uniform Jackson
estimate uses only the upper density bound. For the weakened
inequality at arbitrary smoothness we use both bounds. -/
open MeasureTheory Real AHT.LowerBound.Bump
open AHT.Common.Support AHT.Common.Spline
noncomputable section
namespace AHT.Common.Approximation
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {d κ n : ℕ} {p : ℝ} {a b : ENNReal}
    [NeZero κ] (o : BRS.Order κ d) (P : Pull μ (uniformCube d))

abbrev prefixSpan (n : ℕ) : Submodule ℝ (Lp ℝ 2 μ) :=
  LinearMap.range (P.linear.comp ((brs o).frame n).toLinearMap)

def project (n : ℕ) := (prefixSpan o P n).starProjection

theorem minimal (m : Lp ℝ 2 μ) (y : BRS.Coords n) :
    ‖m - project o P n m‖ ≤ ‖m - P.linear ((brs o).frame n y)‖ := by
  rw [project,Submodule.starProjection_minimal]
  exact ciInf_le (show BddBelow (Set.range fun x : prefixSpan o P n => ‖m - x.val‖) from
    ⟨0,by rintro _ ⟨x,rfl⟩; exact norm_nonneg _⟩) ⟨_,y,rfl⟩

theorem pull_error (f : CubeL2 d) (y : BRS.Coords n) :
    ‖P.linear f - P.linear ((brs o).frame n y)‖ ≤
      √P.factor.toReal * ‖f - (brs o).frame n y‖ := by
  rw [← map_sub]
  exact P.upper _

variable [NeZero d]

theorem weighted_full (hS : Sande κ d) (hp : 0 ≤ p) (hk : p ≤ (κ:ℝ)+1)
    (M : ℝ) (a : ENNReal) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : Measure X} (P : Pull μ (uniformCube d)),
      P.factor = a → ∀ (n : ℕ), 0 < n → ∀ f : CubeL2 d, InBall p M f →
      ∃ y : BRS.Coords n,
        ‖P.linear f - P.linear ((brs o).frame n y)‖ ≤ C * (n:ℝ)^(-(p/d)) := by
  obtain ⟨B,hB,h⟩ := full_order o hS hp hk M
  refine ⟨√a.toReal * B,by positivity,?_⟩
  intro μ P hP n hn f hf
  obtain ⟨y,hy⟩ := h n hn f hf
  refine ⟨y,(pull_error o P f y).trans ?_⟩
  rw [hP,mul_assoc]
  exact mul_le_mul_of_nonneg_left hy (by positivity)

theorem weighted_weak (hS : Sande κ d) (he : Extension d p) (hp : 0 < p)
    (M : ℝ) (a : ENNReal) (hb : 0 < b) (hb' : b ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : Measure X} (P : Pull μ (uniformCube d)),
      P.factor = a → uniformCube d ≤ b • μ.map P.map →
      ∀ (n : ℕ), 0 < n → ∀ f : CubeL2 d, InBall p M f →
      ‖P.linear f - project o P n (P.linear f)‖ ≤
        (1/2:ℝ)*‖P.linear f‖ + C*(n:ℝ)^(-(p/d)) := by
  have hb₀ : 0 < √b.toReal := Real.sqrt_pos.mpr (ENNReal.toReal_pos hb.ne' hb')
  obtain ⟨B,hB,h⟩ := weak_order o hS he hp M
    (show 0 ≤ √b.toReal * √a.toReal by positivity)
  refine ⟨B/√b.toReal,by positivity,?_⟩
  intro μ P hP hν n hn f hf
  obtain ⟨y,hy⟩ := h n hn f hf
  apply (minimal o P (P.linear f) y).trans
  apply (pull_error o P f y).trans
  rw [hP]
  apply le_of_mul_le_mul_left _ hb₀
  rw [← mul_assoc]
  apply hy.trans
  have h1 := P.lower f hb' hν
  rw [mul_add,← mul_assoc _ (B/_),mul_div_cancel₀ _ hb₀.ne']
  linarith

omit [NeZero d]

theorem strong_lower (m : Lp ℝ 2 μ) {E : ℝ}
    (h : ∃ y : BRS.Coords n, ‖m - P.linear ((brs o).frame n y)‖ ≤ E) :
    ‖m‖ - E ≤ ‖project o P n m‖ := by
  obtain ⟨y,hy⟩ := h
  linarith [(norm_sub_norm_le _ _).trans ((minimal o P m y).trans hy)]

theorem weak_lower (m : Lp ℝ 2 μ) {E : ℝ}
    (h : ‖m - project o P n m‖ ≤ (1/2:ℝ)*‖m‖ + E) :
    (1/2:ℝ)*‖m‖ - E ≤ ‖project o P n m‖ := by
  linarith [(norm_sub_norm_le _ _).trans h]

end AHT.Common.Approximation
