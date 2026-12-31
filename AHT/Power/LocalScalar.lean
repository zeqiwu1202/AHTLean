import AHT.Power.LocalGap
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import AHT.Power.ThresholdBridge

/-!
# Common scalar tail and local scalar tail for the same score class

The local tail uses a strict population second moment restriction.
Integrate B.7(i) on the enlarged class before applying the local inequality.
-/

namespace AHT.Power

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real AHT.Empirical

universe u w
variable {I W : Type*} {X : Type w} {Z : Type u} [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace Z] (D : Design I X W Z) {μ : Measure Z} [IsProbabilityMeasure μ]
  {B q C K L V t : ℝ} {n : ℕ} {r : Z → ℝ} {S : Set I}

/-- Integrate the excess over the intercept of an affine exponential tail. -/
theorem integrate_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {a b : ℝ} (hi : Integrable X P) (hb : 0 < b)
    (ht : ∀ t : ℝ, 0 ≤ t → P.real {x | a+b*t < X x} ≤ exp (-t)) :
    ∫ x, X x ∂P ≤ a+b := by
  let Y := fun x => max ((X x-a)/b) 0
  have hy : Integrable Y P := (((hi.sub (integrable_const a)).div_const b).sup (integrable_const 0))
  have hu : ∫ x, Y x ∂P ≤ 1 := by
    rw [hy.integral_eq_integral_meas_lt (.of_forall fun _ => le_max_right _ _)]
    refine (integral_mono_of_nonneg (.of_forall fun _ => measureReal_nonneg)
      (integrableOn_exp_neg_Ioi 0) ?_).trans integral_exp_neg_Ioi_zero.le
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    have h₀ : 0 < t := ht'
    refine (measureReal_mono (μ := P) ?_).trans (ht t h₀.le)
    intro x hx
    have h := (lt_div_iff₀ hb).mp ((lt_max_iff.mp hx).resolve_right (not_lt.mpr h₀.le))
    change a+b*t < X x
    linarith
  refine (integral_mono hi ((integrable_const a).add (hy.const_mul b)) ?_).trans ?_
  · intro x
    have h := (div_le_iff₀ hb).mp (show (X x-a)/b ≤ Y x from le_max_left _ _)
    change X x ≤ a + b * Y x
    linarith
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const a) (hy.const_mul b),integral_const_mul]
    simp only [integral_const,probReal_univ,one_smul]
    exact add_le_add le_rfl (mul_le_of_le_one_right hb.le hu)

def meanCost (K q C L : ℝ) (n : ℕ) :=
  thresholdConstant K q C * (scalarRate q n L * n + √n) +
    thresholdConstant K q C * (√n + √L)

def localCost (K q C L : ℝ) (n : ℕ) (V t : ℝ) :=
  4 * meanCost K q C L n + √(2*t*n*V) + 16*(C*√L)*t

def direction (μ : Measure Z) (r : Z → ℝ) (h : I) :=
  center μ (Empirical.weighted D r id) h

def CellBound (D : Design I X W Z) (μ : Measure Z) (S : Set I)
    (r : Z → ℝ) (K q : ℝ) : Prop :=
  ∀ f : ℕ → I, (∀ i, f i ∈ S) → ∀ j, μ (Dyadic.cell r j) ≠ 0 → ∀ m : ℕ, 0 < m →
    (∫ x, supSum (weightedScore D (Dyadic.weight r j) f) m x
      ∂iid ((cond μ (Dyadic.cell r j)).prod coin) m) ≤ K * cellScale q m

theorem uniform_cell (hB : 0 ≤ B) (hq : 0 < q) {D₀ : ℝ} (hc : 0 ≤ D₀)
    (han₁ : HanOne.{u,0} q (max 1 (D₀ * (B+1)^q))) (vdw : VanDerVaartWellner.{u,0}) :
    ∃ K : ℝ, 0 < K ∧ ∀ (μ : Measure Z) [IsProbabilityMeasure μ]
      (_ : D.ConditionalDensity μ B) (S : Set I), entropy (D.eval '' S) D₀ q →
      ∀ r : Z → ℝ, Measurable[D.info] r → CellBound D μ S r K q := by
  obtain ⟨k,hk,hh⟩ := conditional_product_bound.{u,0,w,_,_} (H := I) (W := W)
    hq.le hB hc han₁ vdw
  refine ⟨k,hk,?_⟩
  intro μ _ F S he r hr f hf
  have hy : Set.range (D.eval ∘ f) ⊆ D.eval '' S := by
    rintro _ ⟨i,rfl⟩
    exact ⟨f i,hf i,rfl⟩
  exact hh Z μ X D F ℕ f (entropy_mono he hy) r hr

theorem local_scalar (hne : S.Nonempty) (hs : PointwiseMeasurable (D.score '' S))
    (bo : Bousquet Z ℕ) (hm : Measurable r) (hb : ∀ z, |r z| ≤ C*√L)
    (hiso : ∫ z, r z ^ 2 ∂μ = 1)
    (hc : 1 ≤ C) (hl : 1 ≤ L) (hk : 0 < K) (hn : 0 < n) (ht : 0 ≤ t)
    (hV : 0 < V) (bound : CellBound D μ S r K q) :
    (iid μ n).real {x | ∃ i ∈ S, ∃ j ∈ S,
      (∫ z, (direction D μ r i z - direction D μ r j z)^2 ∂μ < V) ∧
      localCost K q C L n V t <
        |∑ k, (direction D μ r i (x k)-direction D μ r j (x k))|} ≤ exp (-t) := by
  have hp : 0 < C*√L := mul_pos (by linarith) (Real.sqrt_pos.mpr (by linarith))
  obtain ⟨f,hf,hd⟩ := countable_scores D hne hs
  let g := fun i : S => Empirical.weighted D r id i.val
  let Y := fun i : S => direction D μ r i.val
  let a := fun i => (⟨f i,hf i⟩ : S)
  have hu : ∀ i z, |g i z| ≤ C*√L := fun i => weighted_abs D hb id i.val
  have hg : ∀ i, Measurable (g i) := fun i => weighted_measurable D hm id i.val
  have hY : ∀ i, Measurable (Y i) := fun i => (hg i).sub measurable_const
  have hb' : ∀ i z, |Y i z| ≤ 2*(C*√L) := norm_center hu
  have hz (i : S) : ∫ z, Y i z ∂μ = 0 := by
    have hi : Integrable (g i) μ := (integrable_const (C*√L)).mono'
      (hg i).aestronglyMeasurable (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hu i z)
    change ∫ z, (g i z - ∫ z', g i z' ∂μ) ∂μ = 0
    rw [integral_sub hi (integrable_const _)]
    simp
  have hd' (i : S) : ∃ k : ℕ → ℕ, ∀ z, Tendsto (fun j => Y (a (k j)) z)
      atTop (𝓝 (Y i z)) := by
    obtain ⟨k,ht'⟩ := hd _ i.property
    have he (z : Z) : Tendsto (fun j => g (a (k j)) z) atTop (𝓝 (g i z)) :=
      (ht' z).const_mul (r z)
    have hi := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := fun j => g (a (k j))) (f := g i) (fun _ => C*√L)
      (fun _ => (hg _).aestronglyMeasurable) (integrable_const _)
      (fun _ => .of_forall fun z => by rw [Real.norm_eq_abs]; exact hu _ z) (.of_forall he)
    exact ⟨k,fun z => (he z).sub hi⟩
  have hmean : ∫ x, supSum (Y ∘ a) n x ∂iid μ n ≤ meanCost K q C L n := by
    have h₀ := thresholdConstant_pos hk hc q
    unfold meanCost
    refine integrate_tail (supSum_integrable (fun i => hY (a i)) (fun i => hb' (a i)) n _)
      (by positivity) ?_
    intro u hu'
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
      (scalar_tail D μ hne hs bo hm hb hiso hc hl hk hn hu' bound)
    intro x hx
    obtain ⟨i,hi⟩ := exists_lt_of_lt_ciSup (f := fun i => |∑ k, Y (a i) (x k)|) hx
    refine ⟨f i,hf i,?_⟩
    unfold deviation
    rw [abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)),lt_div_iff₀ (by positivity)]
    refine lt_of_le_of_lt ?_ hi
    have hn' : 0 < (n:ℝ) := by positivity
    have hrt : √u ≤ 1+u := sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    have he : √(u/n)*n = √u*√n := by
      rw [sqrt_div hu']
      calc
        _ = √u/√n*(√n*√n) := by rw [mul_self_sqrt hn'.le]
        _ = _ := by have := sqrt_pos.mpr hn'; field_simp
    unfold Net.fluctuation
    rw [mul_assoc,add_mul,add_mul,he,div_mul_cancel₀ _ hn'.ne']
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrt (sqrt_nonneg n)) h₀.le]
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (localized_tail bo hY (by positivity) hb' hz hd' hmean hV hn ht)
  rintro x ⟨i,hi,j,hj,hv,hx⟩
  refine ⟨⟨i,hi⟩,⟨j,hj⟩,hv,?_⟩
  rw [show 8*(2*(C*√L))*t = 16*(C*√L)*t by ring]
  exact hx

end
end AHT.Power
