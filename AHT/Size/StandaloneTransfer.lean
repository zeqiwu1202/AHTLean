import AHT.Size.StandaloneSample

/-! Lemma B.10. The bound on the candidate controls only the
finite-dimensional population coefficients. -/
open MeasureTheory ProbabilityTheory Real Filter ContinuousLinearMap Finset
open scoped RealInnerProductSpace Topology
noncomputable section
namespace AHT.Size.NullData
open Coupling Spectral

variable {ι H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan ι} {μ : ι → Measure Z} [∀ p, IsProbabilityMeasure (μ p)]
  {D : Design H X W Z} {G : RES.Family S μ} (U : NullData D G)

/-- Matrix geometry does not use a fit or an approximation rate.
To reuse the array's geometry estimates we put the known null
witness in both analytical slots. -/
def baseline : NullData D G :=
  { U with
    comparator := fun _ => U.h
    fit := fun _ p _ _ => U.h p
    badFit := fun _ _ => ∅ }

theorem baseline_ok {C : ℝ} (hc : 0 ≤ C) : U.baseline.Approximation C := by
  refine ⟨hc,Eventually.of_forall fun n p => ?_,fun _ he => Eventually.of_forall
    fun _ _ => by simpa [baseline] using he.le,Eventually.of_forall fun n p i _ x _ => ?_⟩
  · simp only [baseline,U.null,norm_zero]
    positivity
  · exact le_add_of_nonneg_right (by positivity)

/-- Smallness of the coefficients of the *whole* whitened instrument
dictionary at each deterministic slot. -/
def Small (C : ℝ) (n : ℕ) (p : ι) (h : H) :=
  ∀ i ≤ S.plus n p, ‖coefficient D (μ p) (U.z n p i) h‖ ≤ C / √(n:ℝ)

def transferEvent (M : ℝ) (n : ℕ) (p : ι) (h : H) :=
  {x : Fin n → Z | ∃ i ≤ S.plus n p,
    M / log (log (n:ℝ)) < |U.fixedStat n p i h x - U.oracleStat n p i h x|}

def transferCost (G : RES.Family S μ) (τ C : ℝ) :=
  Scan.Array.costFactor S (G.D+1) |C| (weight τ) (budget G)

theorem transfer_bound (ht : G.TroppInput) (C : ℝ) {M δ : ℝ} (hM : 0 < M) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ p, ∀ h : H, U.Small C n p h →
      (Empirical.iid (μ p) n).real (U.transferEvent M n p h) ≤
        transferCost G D.τ C / (1 - (1/2:ℝ)) / M + δ := by
  obtain ⟨m,hm⟩ := S.exists_buffer
  apply RES.uniform_along
  intro p
  let r := U.baseline.point m p
  let g := Scan.reference S m p
  let W := fun n => (r n).split g |C|
  have ha := U.baseline.array (U.baseline_ok (abs_nonneg C)) ht hm p
  filter_upwards [ha.valid,ha.endpoint,ha.operators.eventually (gt_mem_nhds hd),
    eventually_gt_atTop 0,logLogN.eventually (eventually_gt_atTop 0)] with n hv he ho hn hl
  intro h hh
  let err := fun i (ω : Space Z n) =>
    U.fixedStat n (p n) i h (original ω) - U.oracleStat n (p n) i h (original ω)
  have hb (i) (hi : i ∈ g.slots n) :
      Transfer.Majorized (extension (μ (p n)) n) (err i) ((W n).good i) ((W n).cost i) := by
    have hc := Row.approx_sq (norm_nonneg _) ((hh i (Grid.mem_slots.mp hi)).trans
      (div_le_div_of_nonneg_right (le_abs_self _) (sqrt_nonneg _)))
    have hx := (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hc
    rw [mul_comm] at hx
    have a := hv i hi
    have hs := a.whitened.majorized hn (g.law n i).spos a.d h hx
      ((r n).slot i).A ((r n).slot i).B
    have heq : err i = fun ω =>
        stat D (U.z n (p n) i) h (rotated G n (p n) i (original ω)) (√(S.J n i:ℝ)) ω -
        U.oracleStat n (p n) i h (original ω) := by
      funext ω
      rw [U.fixed_eq]
    rw [heq]
    exact hs
  have hrate := Transfer.transfer_rate (g.plus n) err (W n).good (W n).cost hb hl hM
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) ha.cost_nonneg he
  rw [← cylinder]
  refine le_trans (measureReal_mono ?_) (hrate.trans (add_le_add le_rfl ho.le))
  rintro ω ⟨i,hi,hx⟩
  exact ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),hx⟩

/-- Uniform O_P(1/log log n) on the original sample. The deterministic
candidate may vary with n and p. -/
theorem feasible_augmented_null_transfer (ht : G.TroppInput) (C : ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧
      ∀ᶠ n in atTop, ∀ p, ∀ h : H, U.Small C n p h →
        (Empirical.iid (μ p) n).real (U.transferEvent M n p h) ≤ ε := by
  intro ε hε
  have hd : 0 < ε/2 := by positivity
  let B := transferCost G D.τ C / (1-(1/2:ℝ))
  let M := |B| / (ε/2) + 1
  have hm : 0 < M := by unfold M; positivity
  have he : B / M ≤ ε/2 := by
    rw [div_le_iff₀ hm]
    unfold M
    rw [mul_add,mul_div_cancel₀ _ hd.ne']
    linarith [le_abs_self B]
  refine ⟨M,hm,?_⟩
  filter_upwards [U.transfer_bound ht C hm hd] with n hn
  exact fun p h hh => (hn p h hh).trans (show B / M + ε/2 ≤ ε by linarith)

end AHT.Size.NullData
