import AHT.Applications.Design.Segments
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration

/-! Equal marginals imply that the mean of a bounded difference is
zero, even when no individual integrability is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design.Gumbel

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]


def clip (n : ℕ) (x : ℝ) := min (n:ℝ) (max (-(n:ℝ)) x)

theorem clip_bound (n : ℕ) (x : ℝ) : ‖clip n x‖ ≤ (n:ℝ) := by
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩

theorem clip_diff (n : ℕ) (x y : ℝ) : |clip n x-clip n y| ≤ |x-y| := by
  have he (x y d a : ℝ) (hd : 0 ≤ d) (h : x-y ≤ d) :
      min a x - min a y ≤ d ∧ max a x - max a y ≤ d := by
    simp only [min_def,max_def]
    constructor <;> split_ifs <;> linarith
  exact abs_sub_le_iff.mpr
    ⟨(he _ _ _ _ (abs_nonneg _) (he _ _ _ _ (abs_nonneg _) (le_abs_self (x-y))).2).1,
     (he _ _ _ _ (abs_nonneg _) (he _ _ _ _ (abs_nonneg _)
       (by rw [abs_sub_comm x]; exact le_abs_self (y-x))).2).1⟩

theorem clip_eq (x : ℝ) : ∀ᶠ n : ℕ in atTop, clip n x = x := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop |x|)] with n hn
  exact (congrArg (min (n:ℝ)) (max_eq_right (abs_le.mp hn).1)).trans
    (min_eq_right (abs_le.mp hn).2)

theorem same_mean {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (he : μ.map X = μ.map Y) {D : ℝ} (hd : ∀ ω, |X ω-Y ω| ≤ D) :
    (∫ ω, X ω-Y ω ∂μ) = 0 := by
  have hm (n : ℕ) : Measurable (clip n) := by unfold clip; fun_prop
  have hi (n : ℕ) {Z : Ω → ℝ} (hz : Measurable Z) :
      Integrable (fun ω => clip n (Z ω)) μ :=
    Integrable.of_bound ((hm n).comp hz).aestronglyMeasurable n
      (.of_forall fun ω => clip_bound n _)
  have hl (n : ℕ) : (∫ ω, clip n (X ω)-clip n (Y ω) ∂μ) = 0 := by
    rw [integral_sub (hi n hx) (hi n hy),← integral_map hx.aemeasurable
      (hm n).aestronglyMeasurable,he,integral_map hy.aemeasurable
      (hm n).aestronglyMeasurable,sub_self]
  have ht := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n ω => clip n (X ω)-clip n (Y ω)) (f := fun ω => X ω-Y ω)
    (fun _ => D) (fun n => ((hi n hx).sub (hi n hy)).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun ω => by
      rw [Real.norm_eq_abs]; exact (clip_diff n _ _).trans (hd ω))
    (.of_forall fun ω => tendsto_const_nhds.congr' (by
      filter_upwards [clip_eq (X ω),clip_eq (Y ω)] with n h₁ h₂
      simp only [h₁,h₂]))
  simp_rw [hl] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem shift {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    (d : ℝ) (he : ∀ a, μ.real {ω | X ω ≤ a} = μ.real {ω | Y ω ≤ a-d})
    {D : ℝ} (hd : ∀ ω, |X ω-Y ω| ≤ D) :
    (∫ ω, X ω-Y ω ∂μ) = d := by
  have hm : μ.map X = μ.map (fun ω => Y ω + d) := by
    refine Measure.ext_of_Iic _ _ fun a => ?_
    rw [Measure.map_apply hx measurableSet_Iic,Measure.map_apply (hy.add_const d)
      measurableSet_Iic]
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    simpa only [measureReal_def,preimage,Iic,mem_setOf_eq,le_sub_iff_add_le] using he a
  have hi : Integrable (fun ω => X ω-Y ω) μ :=
    Integrable.of_bound (hx.sub hy).aestronglyMeasurable D
      (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hd ω))
  have hc := same_mean hx (hy.add_const d) hm (D := D+|d|) (fun ω => by
    rw [← sub_sub]; exact (abs_sub _ _).trans (add_le_add (hd _) le_rfl))
  simp_rw [← sub_sub] at hc
  rw [integral_sub hi (integrable_const _)] at hc
  simpa using sub_eq_zero.mp hc

end AHT.Applications.Design.Gumbel
