import AHT.Main.Size

/-! Theorem 3.2 and Proposition C.1 in common coordinates. -/
noncomputable section
open MeasureTheory Filter
open scoped Topology
namespace AHT.NPQIV
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
  {G : RES.Family S (fun p => (law p : Measure Z))} {A : Rule S D}
  {R : Coordinates A G} {H : Classes I} {T : ℕ → Set I} {s : Smoothness}
  {α b C : ℝ}

def Guarantees (D : Design I X W Z) (H : Classes I) (law : P → ProbabilityMeasure Z)
    (s : Smoothness) {A : Rule S D} {α : ℝ} (hm : A.IsTest α) :=
  let M := Power.experiment D H law
  let test := A.test hm
  (∀ n, (test n).binary) ∧ Tendsto s.δ atTop (𝓝 0) ∧
    limsup (fun n => M.size (test n)) atTop ≤ α ∧
    ∃ L : ℝ, 0 < L ∧ Tendsto (M.power test (fun n => L * s.δ n)) atTop (𝓝 1) ∧
      limsup (fun n => M.risk (test n) (L * s.δ n)) atTop ≤ α

section
variable [Nonempty X]

/-- The upper theorem uses only comparison with the penalized
objective of each feasible candidate. -/
theorem fit_comparison (h : Sieves R H T s) (ext : Inputs h b)
    (hs : Size.Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) (hm : A.IsTest α)
    {ν : Measure X} [IsProbabilityMeasure ν] {L : Set (X → ℝ)} {r : ℕ → ℝ}
    (fit : FitComparison A T ν L r) : Guarantees D H law s hm := by
  let M := Power.experiment D H law
  have hsize := h.size_of_comparison ext hs ha hm fit
  obtain ⟨m,hpos,hmiss⟩ := h.miss ext.power ext.tails ha ha' hm fit.feasible
  exact ⟨A.binary hm,s.tends_zero,hsize,m,hpos,M.power_tendsto _ _ hmiss,
    M.risk_limsup _ _ hsize hmiss⟩

/-- Appendix C. Normalized volume and the affine class can be replaced by
any probability measure and any class containing zero. -/
theorem regularized_restricted_fit (h : Sieves R H T s) (ext : Inputs h b)
    (hs : Size.Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) (hm : A.IsTest α)
    {ν : Measure X} [IsProbabilityMeasure ν] {L : Set (X → ℝ)} {r : ℕ → ℝ}
    (fit : Penalized A T ν L r) : Guarantees D H law s hm :=
  fit_comparison h ext hs ha ha' hm fit.comparison

end

/-- On the deterministic upper grid the exact minimizer can be compared
with each feasible function for every sample, with zero slack. -/
theorem Minimizer.null_fit (fit : Minimizer A T) (R : Coordinates A G) (H : Classes I) :
    (R.nullData H).Minimization T 0 := by
  refine ⟨le_rfl, ?_, ?_, ?_⟩
  · filter_upwards [fit.1] with n hn
    exact fun _ i _ z => hn i z
  · intro ε hε
    exact Eventually.of_forall fun n p => by simp [Coordinates.nullData, hε.le]
  · filter_upwards [fit.2] with n hn
    intro p i _ z _ f hf
    rw [R.objective_eq, R.objective_eq, zero_div, add_zero]
    exact hn i z f hf

theorem Sieves.exact_size (h : Sieves R H T s) (ext : Inputs h b)
    (hs : Size.Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (hm : A.IsTest α) (fit : Minimizer A T) :
    limsup (fun n => (Power.experiment D H law).size (A.test hm n)) atTop ≤ α := by
  by_cases he : (null D H law).Nonempty
  · haveI : Nonempty (null D H law) := he.to_subtype
    simp_rw [R.size_eq H hm]
    exact (R.nullData H).size_of_sieves hs (fit.null_fit R H) (h.smooth ext)
      ext.power.tropp ext.tails ext.dobler ha (R.rejection_meas H hm)
  · have he' : (Power.experiment D H law).null = ∅ := Set.not_nonempty_iff_eq_empty.mp he
    simpa [Problem.size,he'] using ha.le

/-- Theorem 3.2. Both parts use the same rejection event. -/
theorem conditional_moment_power [Nonempty X] (h : Sieves R H T s) (ext : Inputs h b)
    (hs : Size.Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) (hm : A.IsTest α)
    (fit : Minimizer A T) : Guarantees D H law s hm := by
  let M := Power.experiment D H law
  have hsize := h.exact_size ext hs ha hm fit
  obtain ⟨m,hpos,hmiss⟩ := h.miss ext.power ext.tails ha ha' hm fit.1
  exact ⟨A.binary hm,s.tends_zero,hsize,m,hpos,M.power_tendsto _ _ hmiss,
    M.risk_limsup _ _ hsize hmiss⟩

end AHT.NPQIV
