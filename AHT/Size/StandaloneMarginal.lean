import AHT.Size.StandaloneTransfer
import AHT.External.ChiSquare

/-! Exact Kolmogorov distances in the original iid experiment.
Every zero-moment function has the same oracle law. -/
open MeasureTheory ProbabilityTheory Real Filter ContinuousLinearMap Finset
open scoped RealInnerProductSpace Topology
noncomputable section
namespace AHT.Size.NullData
open Coupling Spectral

variable {ι H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan ι} {μ : ι → Measure Z} [∀ p, IsProbabilityMeasure (μ p)]
  {D : Design H X W Z} {G : RES.Family S μ} (U : NullData D G)

theorem same_cdf (n : ℕ) (p : ℕ → ι) (i : ℕ) {h : H} (hh : D.moment (μ (p n)) h = 0) (t : ℝ) :
    (Empirical.iid (μ (p n)) n).real {x | U.oracleStat n (p n) i h x ≤ t} =
      Marginal.cdf ((U.point 0 p n).experiment (Scan.reference S 0 p)) i t := by
  let E := {x | U.oracleStat n (p n) i (U.h (p n)) x ≤ t}
  have h₁ := (U.star_law n (p n) i hh).measure_mem_eq (measurableSet_Iic (a := t))
  have h₂ := (U.star_law n (p n) i (U.null (p n))).measure_mem_eq (measurableSet_Iic (a := t))
  trans (Empirical.iid (μ (p n)) n).real E
  · exact congrArg ENNReal.toReal (h₁.symm.trans h₂)
  exact (cylinder (μ (p n)) E).symm

def kolmogorov (n : ℕ) (p : ι) (h : H) (i : ℕ) :=
  ⨆ t : ℝ, |(Empirical.iid (μ p) n).real {x | U.oracleStat n p i h x ≤ t} -
    (GammaLaw.law √(S.J n i : ℝ)).real
      {x | (x - (S.J n i : ℝ)) / √(S.J n i : ℝ) ≤ t}|

theorem chi_cdf {j : ℕ} (hj : 0 < j) (t : ℝ) :
    (GammaLaw.law √(j:ℝ)).real {x | (x-j) / √(j:ℝ) ≤ t} =
      1 - (GammaLaw.canonical (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hj))).tail t := by
  have hs : 0 < √(j:ℝ) := by positivity
  haveI := GammaLaw.probability hs
  have he : {x : ℝ | (x-j) / √(j:ℝ) ≤ t} = {x : ℝ | t < (x-√(j:ℝ)^2) / √(j:ℝ)}ᶜ := by
    ext x
    simp [sq_sqrt (Nat.cast_nonneg _)]
  rw [he,probReal_compl_eq_one_sub (measurableSet_lt measurable_const (by fun_prop)),
    GammaLaw.tail_probability hs]

/-- The central chi-square to normal comparison is used only at
degrees of freedom exceeding the deterministic diverging start. -/
theorem central (S : RES.Scan ι) (be : External.BerryEsseen) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ n in atTop, ∀ i : ℕ, ∀ t : ℝ,
      |Marginal.standardNormal.cdf (t / √2) -
        (1 - (GammaLaw.canonical (Scan.root_pos S n i)).tail t)| ≤ b / √(S.J n i:ℝ) := by
  obtain ⟨b,hb,ho⟩ := be.chi
  obtain ⟨m,hm⟩ := eventually_atTop.mp ho
  refine ⟨b,hb.le,?_⟩
  filter_upwards [(RES.start_top S.hd S.e).eventually (eventually_ge_atTop (m:ℝ))] with n hn
  intro i
  have hj : m ≤ S.J n i := (Nat.cast_le.mp hn).trans (S.Jmin _ _)
  apply Marginal.chi_normal
  intro t
  have hs := Scan.root_pos S n i
  have he : {x : ℝ | (x - √(S.J n i:ℝ)^2) / √(S.J n i:ℝ) ≤ t} =
      Set.Iic (t * √(S.J n i:ℝ) + S.J n i) := by
    ext x
    simp only [Set.mem_setOf_eq,Set.mem_Iic,sq_sqrt (Nat.cast_nonneg _),
      div_le_iff₀ hs,sub_le_iff_le_add]
  rw [he]
  have hc := hm _ hj (t * √(S.J n i:ℝ) + S.J n i)
  rw [add_sub_cancel_right,sqrt_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_div_mul_right _ _ hs.ne'] at hc
  exact hc

def marginalCost (G : RES.Family S μ) (τ b : ℝ) :=
  Marginal.constant (((G.D+1) / weight τ)^2) b

theorem marginal_bound (be : External.BerryEsseen) (hd : U.ExternalDobler) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ n in atTop, ∀ p, ∀ h, D.moment (μ p) h = 0 →
      ∀ i ≤ S.plus n p, U.kolmogorov n p h i ≤ marginalCost G D.τ b / √(S.J n i:ℝ) := by
  obtain ⟨b,hb,hc⟩ := central S be
  refine ⟨b,hb,?_⟩
  apply RES.uniform_along
  intro p
  have hτ := weight_pos D
  have hB : 1 ≤ (G.D+1) / weight D.τ :=
    (one_le_div hτ).mpr (by unfold weight; nlinarith [G.pos,D.level.1,D.level.2])
  filter_upwards [hc,Scan.dimensions S 0 p,
    U.baseline.valid (U.baseline_ok le_rfl) 0 p,
    U.baseline.dobler hd 0 p,eventually_ge_atTop 4] with n hN hJ hv hd' hn
  intro h hh i hi
  have hi' : i ∈ (Scan.reference S 0 p).slots n := Grid.mem_slots.mpr hi
  let T := (hv i hi').source hτ le_rfl (hd' i hi') (hN i)
  change U.baseline.kolmogorov n (p n) h i ≤ _
  apply ciSup_le
  intro t
  rw [U.baseline.same_cdf n p i hh t,chi_cdf (S.Jpos n i)]
  exact Marginal.distance hn (hJ i hi').2 (sq_nonneg _) (T.expansion hB) (T.comparisons hn) t

end AHT.Size.NullData
