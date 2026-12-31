import AHT.Computation.Count
import AHT.UpperBound.Overlap
import Mathlib.Probability.Independence.Basic

/-! Independent pairs and a lower bound on separation without moment
assumptions on the outcome. Separation means a gap strictly larger than t. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
namespace AHT.Regularization
open Empirical

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
    {n : ℕ}

def left (i : Fin (n/2)) : Fin n := ⟨2*i.val,by omega⟩
def right (i : Fin (n/2)) : Fin n := ⟨2*i.val+1,by omega⟩
def pair (i : Fin (n/2)) (ω : Fin n → Z) := (ω (left i), ω (right i))
def block (i : Fin (n/2)) : Finset (Fin n) := {left i,right i}

theorem pair_meas (i : Fin (n/2)) : Measurable (pair (Z := Z) i) :=
  (measurable_pi_apply _).prodMk (measurable_pi_apply _)

theorem disjoint {i j : Fin (n/2)} (h : i ≠ j) : Disjoint (block i) (block j) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [block,Finset.mem_insert,Finset.mem_singleton,left,right,Fin.ext_iff] at ha hb
  omega

theorem coordinates (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ) :
    iIndepFun (fun (i : Fin n) (ω : Fin n → Z) => ω i) (iid μ n) :=
  iIndepFun_pi (X := fun _ => id) (fun _ => measurable_id.aemeasurable)

theorem independent {i j : Fin (n/2)} (h : i ≠ j) :
    IndepFun (pair i) (pair j) (iid μ n) := by
  let f (k : Fin (n/2)) (ω : block k → Z) :=
    (ω ⟨left k,by simp [block]⟩,ω ⟨right k,by simp [block]⟩)
  have hm (k) : Measurable (f k) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  exact ((coordinates μ n).indepFun_finset _ _ (disjoint h) measurable_pi_apply).comp (hm i) (hm j)

theorem pair_law (i : Fin (n/2)) : MeasurePreserving (pair i) (iid μ n) (μ.prod μ) := by
  have h : left i ≠ right i := by simp [left,right]
  have hm (a : Fin n) : MeasurePreserving (fun ω : Fin n → Z => ω a) (iid μ n) μ :=
    measurePreserving_eval (fun _ => μ) a
  have he := ((coordinates μ n).indepFun h).map_prod_eq_prod_map_map
    (hm _).measurable.aemeasurable (hm _).measurable.aemeasurable
  rw [(hm _).map_eq,(hm _).map_eq] at he
  exact ⟨pair_meas i, he⟩

def near (Y : Z → ℝ) (t : ℝ) := {z : Z × Z | |Y z.1 - Y z.2| ≤ t}
def far (Y : Z → ℝ) (t : ℝ) := (near Y t)ᶜ.indicator (fun _ => (1:ℝ))

theorem near_meas {Y : Z → ℝ} (hy : Measurable Y) (t : ℝ) : MeasurableSet (near Y t) :=
  measurableSet_le (continuous_abs.measurable.comp
    ((hy.comp measurable_fst).sub (hy.comp measurable_snd))) measurable_const

theorem far_meas {Y : Z → ℝ} (hy : Measurable Y) (t : ℝ) : Measurable (far Y t) :=
  measurable_const.indicator (near_meas hy t).compl

def width (B : ℝ) := 1/(4*B)

variable {I X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
  {D : Design I X W Z} {B : ℝ}

/-- Integrating the conditional density on the closed interval [c−t,c+t]
gives a marginal bound uniform in the center. -/
theorem marginal_interval (F : D.ConditionalDensity μ B) (c t : ℝ) (ht : 0 ≤ t) :
    μ.real {z | |c - D.Y z| ≤ t} ≤ 2*t*B := by
  let s : Set (X × W × ℝ) := {p | |c - p.2.2| ≤ t}
  have hs : MeasurableSet s :=
    measurableSet_le (continuous_abs.measurable.comp
      (measurable_const.sub measurable_snd.snd)) measurable_const
  have hm : MeasurableSet {z | |c - D.Y z| ≤ t} :=
    measurableSet_le (continuous_abs.measurable.comp
      (measurable_const.sub D.Y_meas)) measurable_const
  have hi : {y : ℝ | |c-y| ≤ t} = Icc (c-t) (c+t) := by
    ext y
    simp only [mem_setOf_eq,abs_le,mem_Icc]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [← integral_indicator_one hm, ← integral_condExp D.xwInfo_le]
  refine le_trans (b := ∫ _ : Z, 2*t*B ∂μ) ?_ (by simp)
  apply integral_mono_ae integrable_condExp (integrable_const _)
  filter_upwards [F.conditional s hs] with z hz
  change μ[({x | |c - D.Y x| ≤ t}.indicator (1 : Z → ℝ)) | D.xwInfo] z =
    ∫ y in {y | |c-y| ≤ t}, F.f (D.x z, D.w z, y) at hz
  rw [hz,hi]
  refine le_trans (b := ∫ _ in Icc (c-t) (c+t), B) ?_ ?_
  · exact integral_mono (F.integrable _ _).integrableOn (integrable_const _)
      (fun y => (F.bounds _ _ y).2)
  · rw [setIntegral_const,Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]
    exact le_of_eq (by ring)

theorem near_bound (F : D.ConditionalDensity μ B) (hb : 0 < B) :
    (μ.prod μ).real (near D.Y (width B)) ≤ 1/2 := by
  have he (z : Z) : μ.real (Prod.mk z ⁻¹' near D.Y (width B)) ≤ 1/2 := by
    have ht := marginal_interval F (D.Y z) (width B) (by unfold width; positivity)
    exact ht.trans_eq (by unfold width; field_simp; norm_num)
  rw [Measure.real,Measure.prod_apply (near_meas D.Y_meas _)]
  have hu : ∀ z, μ (Prod.mk z ⁻¹' near D.Y (width B)) ≤ ENNReal.ofReal (1/2) := by
    intro z
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by norm_num)).mpr (he z)
  have hi := lintegral_mono (μ := μ) hu
  rw [lintegral_const,measure_univ,mul_one] at hi
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hi).trans_eq (ENNReal.toReal_ofReal (by norm_num))

theorem separated_count (F : D.ConditionalDensity μ B) (hb : 0 < B) (hn : 2 ≤ n) :
    (iid μ n).real {ω | ∑ i : Fin (n/2), far D.Y (width B) (pair i ω) < ((n/2:ℕ):ℝ)/4} ≤
      4/((n/2:ℕ):ℝ) := by
  let f := far D.Y (width B)
  have hm := far_meas D.Y_meas (width B)
  apply count_failure (X := fun i => f ∘ pair i) (by omega) (fun i => hm.comp (pair_meas _))
  · intro i ω
    by_cases h : pair i ω ∈ near D.Y (width B) <;> simp [f,far,h]
  · intro i
    change 1/2 ≤ ∫ ω, f (pair i ω) ∂iid μ n
    rw [← integral_map (pair_meas i).aemeasurable hm.aestronglyMeasurable,(pair_law i).map_eq]
    unfold far
    rw [integral_indicator (near_meas D.Y_meas _).compl,setIntegral_const,smul_eq_mul,mul_one,
      measureReal_compl (near_meas D.Y_meas _),probReal_univ]
    linarith [near_bound F hb]
  · exact fun _ _ h => (independent h).comp hm hm

end AHT.Regularization
