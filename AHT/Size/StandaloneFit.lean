import AHT.Size.StandaloneComparison
import AHT.Size.StandaloneSample

/-! Uniform restricted-fit comparison with an explicit auxiliary statistic
on the common extension for all true structural functions. -/
open MeasureTheory ProbabilityTheory Real Filter ContinuousLinearMap Finset
open scoped RealInnerProductSpace Topology
noncomputable section
namespace AHT.Size.NullData
open Coupling Spectral

variable {ι H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan ι} {μ : ι → Measure Z} [∀ p, IsProbabilityMeasure (μ p)]
  {D : Design H X W Z} {G : RES.Family S μ} (U : NullData D G)

abbrev AuxiliaryArray (ι Z : Type) := ∀ n : ℕ, ι → ℕ → Space Z n → ℝ

def comparisonEvent (star : AuxiliaryArray ι Z) (δ : ℝ) (n : ℕ) (p : ι) :=
  {ω : Space Z n | ∃ i ≤ S.plus n p,
    δ * shift n < max (U.feasible n p i (original ω) - star n p i ω) 0}

def comparisonProbability (star : AuxiliaryArray ι Z) (δ : ℝ) (n : ℕ) :=
  ⨆ p : ι, (extension (μ p) n).real (U.comparisonEvent star δ n p)

theorem comparison_along {m : ℕ} {p : ℕ → ι} (h : Scan.Model S m p (U.point m p))
    {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun n => (extension (μ (p n)) n).real
      (U.comparisonEvent U.starStat δ n (p n))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h.comparison hd) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [logLogN.eventually (eventually_gt_atTop 0)] with n hl
  have h0 : 0 ≤ δ * shift n := by unfold shift; positivity
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨i,hi,he⟩
  refine ⟨i,Grid.mem_slots.mpr hi,?_⟩
  have hx := (lt_max_iff.mp he).resolve_right (not_lt_of_ge h0)
  rw [← U.fitted m] at hx
  exact hx

theorem comparison_uniform {m : ℕ} (h : ∀ p, Scan.Model S m p (U.point m p))
    {δ : ℝ} (hd : 0 < δ) :
    Tendsto (U.comparisonProbability U.starStat δ) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun ε he => Eventually.of_forall fun _ => he.trans_le
    (Real.iSup_nonneg fun _ => measureReal_nonneg),?_⟩
  intro ε he
  have hu : ∀ᶠ n in atTop, ∀ p, (extension (μ p) n).real
      (U.comparisonEvent U.starStat δ n p) ≤ ε / 2 := by
    apply RES.uniform_along
    intro p
    exact ((U.comparison_along (h p) hd).eventually (gt_mem_nhds (half_pos he))).mono
      fun _ hn => hn.le
  filter_upwards [hu] with n hn
  exact (Real.iSup_le hn (half_pos he).le).trans_lt (half_lt_self he)

/-- B.11. The same auxiliary array works for all true h in the zero-moment
set. Thus the uniform probability bound, whose event never uses h, holds
over every restricted subset of that set as well. -/
theorem restricted_estimator_augmented_comparison {T : ℕ → Set H} {C L : ℝ}
    (s : Comparator.Sieves D μ T C) (h : U.Minimization T L)
    (hs : U.SmoothClass T) (ht : G.TroppInput) :
    ∃ star : AuxiliaryArray ι Z,
      (∀ n p i h, D.moment (μ p) h = 0 →
        IdentDistrib (star n p i) (U.oracleStat n p i h)
          (extension (μ p) n) (Empirical.iid (μ p) n)) ∧
      ∀ δ : ℝ, 0 < δ → Tendsto (U.comparisonProbability star δ) atTop (𝓝 0) := by
  obtain ⟨m,hm⟩ := S.exists_buffer
  let V := U.replace s
  refine ⟨V.starStat,fun n p i _ hh => V.star_law n p i hh,fun _ hd => ?_⟩
  exact V.comparison_uniform (V.model (U.approximation s h) ht hm (U.regularity s h hs)) hd

end AHT.Size.NullData
