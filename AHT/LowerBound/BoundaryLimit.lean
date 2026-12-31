import AHT.LowerBound.BoundaryResolution

/-! Keep the NPQIV problem fixed across dyadic levels while varying the laws. -/
noncomputable section
open MeasureTheory Filter Topology
namespace AHT.LowerBound
open Resolution

abbrev Candidates (X : Type*) [MeasurableSpace X] (B : ℝ) :=
  {φ : X → ℝ // Measurable φ ∧ ∀ x, |φ x| ≤ B}

variable {X : Type*} [MeasurableSpace X] {d D j n : ℕ} {μ : Measure X}
  {B τ s w a c cD : ℝ}

def design (d : ℕ) (X : Type*) [MeasurableSpace X] (B : ℝ)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0:ℝ) 1) :
    AHT.Design (Candidates X B) X (Bump.Point d) (Model.Obs d X) where
  τ := τ
  level := hτ
  Y z := z.2.2
  x z := z.2.1
  w := Prod.fst
  eval φ := φ.val
  Y_meas := measurable_snd.comp measurable_snd
  x_meas := measurable_fst.comp measurable_snd
  w_meas := measurable_fst
  eval_meas φ := φ.property.1

def atBound (C : Classes (Candidates X B)) {P : Model d j μ} (hB : P.B = B) :
    Classes P.Functions := by
  subst B
  exact C

variable [IsProbabilityMeasure μ]
    (C : Classes (Candidates X B)) (regular : ProbabilityMeasure (Model.Obs d X) → Prop)
    (hτ : τ ∈ Set.Ioo (0:ℝ) 1)

/-- Geometry and structural family at a given dyadic level. All levels have
the same τ, bound B, structural classes C, and admissibility predicate. -/
structure BoundaryAt (μ : Measure X) [IsProbabilityMeasure μ]
    (C : Classes (Candidates X B)) (regular : ProbabilityMeasure (Model.Obs d X) → Prop)
    (D : ℕ) (τ s w a c cD : ℝ) (n : ℕ) where
  P : Model d (J D (width s w) n) μ
  F : BoundaryFamily P
  fixed_B : P.B = B
  fixed_τ : P.τ = τ
  level : P.ν = attenuation s w (J D (width s w) n)
  height : F.δ = amplitude s a (J D (width s w) n)
  offset : F.Δ = delta (L n)
  strength : c ≤ P.c * Design.c₀ P.G.bound * cD / (P.V * √8)
  choices : F.Choices (atBound C fixed_B) regular cD

theorem boundary_at (hD : 0 < D) (hw : 0 < w) (ha : 0 < a) (ha₁ : a ≤ 1) (hc : 0 < c)
    (hx : 1 ≤ effective n) (hl : 1 ≤ Real.log n)
    (G : BoundaryAt μ C regular D τ s w a c cD n) :
    let j := J D (width s w) n
    1 - Real.exp (-((j:ℝ)/8)) - j * (1/(4:ℝ)^(L n + 1)) ≤
      ((design d X B hτ).problem C regular).randomized n
        (constant D s w a c * boundaryRate s w n) := by
  obtain ⟨P,F,hB,ht,hn,hd,he,hc',H⟩ := G
  subst B τ
  have hden : (L n:ℝ)/128 ≤ L n/(16 * Real.exp 1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith [Real.exp_one_lt_three])
  have hs : (n:ℝ) * (P.ν^2 * F.δ^2 / (32 * J D (width s w) n)) ≤ L n/128 := by
    rw [hn,hd]
    exact sample_size hD hw ha.le ha₁ hx hl
  have hr : constant D s w a c * boundaryRate s w n ≤ F.separationRate cD := by
    have hr := distance_scale (s := s) hD hw ha.le hc.le hx hl
    dsimp only at hr
    rw [← hn,← hd,← he] at hr
    exact hr.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc' P.ν₀.le) F.Δ_pos.le) F.δ_pos.le)
  exact BoundaryFamily.randomized_bound H (L_bounds hl).1 he (hs.trans hden) hr

/-- Boundary lower bound for the single core testing problem defined above.
The remaining premise is existence of the required geometric and structural
objects at each sufficiently large resolution. -/
theorem boundary_limit (hD : 0 < D) (hw : 0 < w) (ha : 0 < a) (ha₁ : a ≤ 1) (hc : 0 < c)
    (family : ∀ᶠ n in atTop, Nonempty (BoundaryAt μ C regular D τ s w a c cD n)) :
    ((design d X B hτ).problem C regular).riskToOne (boundaryRate s w) := by
  let M := (design d X B hτ).problem C regular
  refine ⟨constant D s w a c, constant_pos D s w ha hc, ?_⟩
  have hb : 1 ≤ width s w := by unfold width; linarith [le_max_right s w]
  apply convergence hD hb _ (fun n => (M.randomized_le_minimax n _).trans (M.minimax_le n _))
  filter_upwards [family,effective_tendsto.eventually (eventually_ge_atTop 1),
    log_n_tendsto.eventually (eventually_ge_atTop 1)] with n hn hx hl
  exact boundary_at C regular hτ hD hw ha ha₁ hc hx hl hn.some

end AHT.LowerBound
