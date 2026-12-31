import AHT.Size.FamilyRow

/-! # Deriving the size array from the simultaneous matrix theorem -/

open MeasureTheory Real Filter ContinuousLinearMap
open scoped RealInnerProductSpace Topology
noncomputable section
namespace AHT.Size.NullData
open Coupling Spectral

variable {ι H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan ι} {μ : ι → Measure Z} [∀ p, IsProbabilityMeasure (μ p)]
  {D : Design H X W Z} {G : RES.Family S μ} (U : NullData D G)

def point (m : ℕ) (p : ℕ → ι) (n : ℕ) := U.row m n (p n)

/-- The deterministic approximation, with minimization of the unrotated
sample objective against that comparator. -/
structure Approximation (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ᶠ n in atTop, ∀ p, ‖D.moment (μ p) (U.comparator n p)‖ ≤ C / √(n:ℝ)
  bad : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p, (Empirical.iid (μ p) n).real (U.badFit n p) ≤ ε
  minimum : ∀ᶠ n in atTop, ∀ p, ∀ i ≤ S.plus n p, ∀ x ∉ U.badFit n p,
    U.objective n p i x (U.fit n p i x) ≤ U.objective n p i x (U.comparator n p) + C^2 / n

theorem relaxed {C L : ℝ} (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hb : ∀ᶠ n in atTop, ∀ p, ‖D.moment (μ p) (U.comparator n p)‖ ≤ C / √(n:ℝ))
    (hbad : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p, (Empirical.iid (μ p) n).real (U.badFit n p) ≤ ε)
    (hmin : ∀ᶠ n in atTop, ∀ p, ∀ i ≤ S.plus n p, ∀ x ∉ U.badFit n p,
      U.objective n p i x (U.fit n p i x) ≤ U.objective n p i x (U.comparator n p) + L / n) :
    U.Approximation (max C (√L)) := by
  refine ⟨hc.trans (le_max_left _ _), ?_, hbad, ?_⟩
  · filter_upwards [hb] with n hn
    exact fun p => (hn p).trans (div_le_div_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _))
  · have he := pow_le_pow_left₀ (sqrt_nonneg L) (le_max_right C (√L)) 2
    rw [sq_sqrt hl] at he
    filter_upwards [hmin] with n hn
    exact fun p i hi x hx => (hn p i hi x hx).trans (add_le_add_right
      (div_le_div_of_nonneg_right he (Nat.cast_nonneg _)) _)

def budget (G : RES.Family S μ) := max (10 * Covariance.factor G.D) (3 * G.alignmentConstant)

theorem matrix (m n : ℕ) (p : ι) (ω : Space Z n)
    (h : ω ∉ (U.row m n p).exceptional) : G.MatrixEvent m n p (original ω) :=
  not_not.mp fun he => h (Or.inl he)

theorem bad {C : ℝ} (ha : U.Approximation C) (ht : G.TroppInput) {m : ℕ} (hm : S.Adequate m) (p : ℕ → ι) :
    Tendsto (fun n => (extension (μ (p n)) n).real (U.point m p n).exceptional)
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ he => Eventually.of_forall fun _ => he.trans_le measureReal_nonneg, ?_⟩
  intro ε he
  have hq : 0 < ε / 4 := by positivity
  filter_upwards [G.augmented_matrix_res_projector ht hm _ hq, ha.bad _ hq] with n hn hf
  exact ((Threshold.preimage _ _).trans ((measureReal_union_le _ _).trans
    (add_le_add (hn (p n)) (hf (p n))))).trans_lt (by linarith)

omit [∀ p, IsProbabilityMeasure (μ p)] in
theorem d_nonneg (G : RES.Family S μ) (n i : ℕ) :
    0 ≤ G.alignmentConstant * S.amplified n i := by
  have hp := G.constant_pos
  unfold RES.Scan.amplified RES.Scan.noise
  positivity

theorem valid {C : ℝ} (ha : U.Approximation C) (m : ℕ) (p : ℕ → ι) :
    ∀ᶠ n in atTop, ∀ i ∈ (Scan.reference S m p).slots n,
      (U.point m p n).Valid (Scan.reference S m p) i (G.D + 1) C := by
  filter_upwards [ha.bound, ha.minimum] with n hn hf
  intro i hi
  have hd := G.pos
  refine ⟨(Scan.rank S m p n i).symm, ?_, U.white n (p n) i, ?_, ?_, hn _, ?_, ?_⟩
  · change (analysisMap (G.pop n (p n) i).A).comp (adjoint (analysisMap _)) = _
    rw [analysisMap, analysisMap, adjoint_adjoint]
    exact (G.pop n (p n) i).A.adjoint_comp_self
  · exact fun w => le_sqrt_of_sq_le (U.bound n (p n) i w)
  · rw [Scan.rank]
    change (√(G.D * ↑(S.J n i))) ^ 2 ≤ _
    rw [sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · intro ω hω
    unfold point
    rw [objective_eq, objective_eq]
    exact hf (p n) i (Grid.mem_slots.mp hi) _ (fun hx => hω (Or.inr hx))
  · exact mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (d_nonneg G n i)

theorem array {C : ℝ} (ha : U.Approximation C) (ht : G.TroppInput)
    {m : ℕ} (hm : S.Adequate m) (p : ℕ → ι) :
    Scan.Array S m p (U.point m p) (G.D + 1) C (weight D.τ) (budget G) := by
  have hf := Covariance.factor_pos G.pos
  have hw : weight D.τ ≤ 1 := by
    unfold weight
    nlinarith [D.level.1, D.level.2]
  refine ⟨hm, weight_pos D, hw.trans (by linarith [G.pos]), ha.nonneg,
    lt_of_lt_of_le (by positivity) (le_max_left _ _), Eventually.of_forall fun _ => le_rfl,
    U.valid ha m p, ?_, ?_, ?_, U.bad ha ht hm p⟩
  · refine Eventually.of_forall fun n i _ => ⟨rfl, ?_⟩
    change 3 * (G.alignmentConstant * S.amplified n i) ≤ _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by
      unfold RES.Scan.amplified RES.Scan.noise
      positivity)
  · refine Eventually.of_forall fun n ω hω =>
      ⟨G.observed n (p n) (original ω), rfl, fun i hi => ?_⟩
    exact ((U.matrix m n (p n) ω hω).relative i hi).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqrt_nonneg _))
  · refine Eventually.of_forall fun n i hi ω hω => ?_
    have hh := (U.matrix m n (p n) ω hω).aligned i (Grid.mem_slots.mp hi)
    exact (rotation_error G hh).trans_eq
      (show _ = 3 * (G.alignmentConstant * S.amplified n i) / 3 by ring)

end AHT.Size.NullData
