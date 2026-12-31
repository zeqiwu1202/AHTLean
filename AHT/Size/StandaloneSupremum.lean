import AHT.Size.StandaloneMarginal

/-! Lemma B.12 including both outer suprema and the inner Kolmogorov supremum. -/
open MeasureTheory ProbabilityTheory Real Filter ContinuousLinearMap Finset
open scoped RealInnerProductSpace Topology
noncomputable section
namespace AHT.Size.NullData
open Coupling Spectral

variable {ι H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan ι} {μ : ι → Measure Z} [∀ p, IsProbabilityMeasure (μ p)]
  {D : Design H X W Z} {G : RES.Family S μ} (U : NullData D G)

/-- Restricted members of the zero-moment set at law P. -/
def Truth (D : Design H X W Z) (P : Measure Z) [IsProbabilityMeasure P] (T₀ : Set H) :=
  {h : H // D.moment P h = 0 ∧ h ∈ T₀}

def totalDistance (T₀ : Set H) (n : ℕ) :=
  ⨆ p : ι, ⨆ h : Truth D (μ p) T₀,
    ∑ i ∈ range (S.plus n p + 1), U.kolmogorov n p h.val i

theorem total_nonneg (T₀ : Set H) (n : ℕ) : 0 ≤ U.totalDistance T₀ n :=
  Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ =>
    sum_nonneg fun _ _ => Real.iSup_nonneg fun _ => abs_nonneg _

theorem augmented_marginal_dejong (be : External.BerryEsseen) (hd : U.ExternalDobler)
    (T₀ : Set H) : Tendsto (U.totalDistance T₀) atTop (𝓝 0) := by
  obtain ⟨b,hb,hh⟩ := U.marginal_bound be hd
  have hC : 0 ≤ marginalCost G D.τ b := by
    unfold marginalCost Marginal.constant
    positivity
  have hs : Tendsto (fun n => √(S.J n 0:ℝ)) atTop atTop := by
    simp only [RES.Scan.J,pow_zero,mul_one]
    exact Real.tendsto_sqrt_atTop.comp (RES.start_top S.hd S.e)
  have hu := ((tendsto_const_nhds (x := marginalCost G D.τ b)).div_atTop hs).mul_const
    (1 / (1 - Marginal.q))
  rw [zero_mul] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (U.total_nonneg T₀)) ?_
  filter_upwards [hh] with n hn
  have hq := sub_pos.mpr Marginal.q_range.2
  have h0 : 0 ≤ marginalCost G D.τ b / √(S.J n 0:ℝ) * (1 / (1 - Marginal.q)) := by
    positivity
  refine Real.iSup_le (fun p => Real.iSup_le (fun h => ?_) h0) h0
  refine le_trans ?_ (Marginal.dyadic (G := Scan.grid S 0 p) (n := n)
    hC (fun i _ => Scan.dyadic S 0 (fun _ => p) n i))
  exact sum_le_sum fun i hi => hn p h.val h.property.1 i (Nat.le_of_lt_succ (mem_range.mp hi))

end AHT.Size.NullData
