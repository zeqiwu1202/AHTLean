import AHT.Examples.LinearShapes
import AHT.Examples.SingleIndex
import AHT.LowerBound.Regional

/-! # From the concrete separating directions to the lower-bound geometry -/

open MeasureTheory Real AHT.LowerBound
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Geometry
open Bump

variable {m : ℕ} {X : Type*} [MeasurableSpace X] {μ ξ : Measure X}
  {U : Set (Point m)} {Q : Rectangle μ U} {B τ : ℝ} {D : Set X}

structure UniformDomain (Q : Rectangle μ U) (ξ : Measure X) (D : Set X) : Prop where
  law : μ = Uniform.law ξ D
  volume : Q.V = ξ.real D
  inside : Q.geo ⊆ D

theorem candidate_integrable (h : UniformDomain Q ξ D) (φ : Candidates X B) :
    Integrable φ.val (ξ.restrict Q.geo) := by
  have hv := Q.vol
  rw [h.volume] at hv
  have hi : ξ Q.geo < ⊤ :=
    lt_of_le_of_lt (measure_mono h.inside) (ENNReal.toReal_pos_iff.mp hv).2
  letI : IsFiniteMeasure (ξ.restrict Q.geo) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hi⟩
  exact Integrable.of_bound φ.property.1.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun x => by simpa only [norm_eq_abs] using φ.property.2 x)

theorem from_direction (h : UniformDomain Q ξ D) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hB : 0 < B) (h₀ : Candidates X B) (K : Classes (Candidates X B))
    {v : X → ℝ} (hm : Measurable v) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ x, |v x| ≤ M) (hs : ∀ x ∉ Q.geo, v x = 0)
    (hn : (∫ x in Q.geo, |v x| ∂ξ) = 1) {c : ℝ} (hc : 0 < c)
    (hl : ∀ t, 0 < t → t ≤ 1 → ∀ φ ∈ K.restricted,
      c * t ≤ distance (ξ.restrict Q.geo) φ.val h₀.val v t) :
    ∃ H : Baseline Q B τ, H.h = h₀ ∧ H.v = v ∧ LowerBound.Geometry H K c 1 := by
  have mass : (∫ x in Q.geo, |v x| ∂μ) = 1 / Q.V := by
    apply (congrArg (fun ρ => ∫ x in Q.geo, |v x| ∂ρ) h.law).trans
    rw [Uniform.integral h.inside,hn,h.volume]
  let H : Baseline Q B τ := ⟨hτ,hB,h₀,v,hm,M,hM,hb,hs,mass⟩
  exact ⟨H,rfl,rfl,LowerBound.Geometry.of_uniform hc one_pos h.law h.volume h.inside hl⟩

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X]

theorem smooth_direction (h : UniformDomain Q ξ D) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hB : 0 < B) (h₀ : Candidates X B) (K : Classes (Candidates X B))
    {v : X → ℝ} (hd : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (hs : tsupport v ⊆ Q.geo)
    (hn : (∫ x in Q.geo, |v x| ∂ξ) = 1) {c : ℝ} (hpos : 0 < c)
    (hl : ∀ t, 0 < t → t ≤ 1 → ∀ φ ∈ K.restricted,
      c * t ≤ distance (ξ.restrict Q.geo) φ.val h₀.val v t) :
    ∃ H : Baseline Q B τ, H.h = h₀ ∧ ContDiff ℝ ∞ H.v ∧ HasCompactSupport H.v ∧
      tsupport H.v ⊆ Q.geo ∧ LowerBound.Geometry H K c 1 := by
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous hd.continuous
  obtain ⟨H,he,hv,hg⟩ := from_direction h hτ hB h₀ K hd.continuous.measurable
    ((norm_nonneg _).trans (hM 0)) (fun x => by simpa only [norm_eq_abs] using hM x)
    (fun x hx => image_eq_zero_of_notMem_tsupport (mt (@hs x) hx)) hn hpos hl
  subst v
  exact ⟨H,he,hd,hc,hs,hg⟩

variable [FiniteDimensional ℝ X] [ξ.IsAddHaarMeasure] {u w : X} {l : X →L[ℝ] ℝ}

theorem linear (h : UniformDomain Q ξ D) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hB : 0 < B) (h₀ : Candidates X B) (K : Classes (Candidates X B))
    (ho : IsOpen Q.geo) (hne : Q.geo.Nonempty)
    (hu : l u = 1) (hw : l w = 1) (k : Shape.Order)
    (hz : ∀ x ∈ Q.geo, h₀.val x = 0)
    (hv : ∀ φ ∈ K.restricted, Shape.Valid ξ Q.geo u w φ.val k) :
    ∃ (c : ℝ) (H : Baseline Q B τ), H.h = h₀ ∧ ContDiff ℝ ∞ H.v ∧ HasCompactSupport H.v ∧
      tsupport H.v ⊆ Q.geo ∧ LowerBound.Geometry H K c 1 := by
  obtain ⟨v,hd,hc,hs,hn,c,hp,hl⟩ := Shape.direction ξ ho hne hu hw k
  exact ⟨c,smooth_direction h hτ hB h₀ K hd hc hs hn hp
    (fun t _ _ φ hφ => hl (candidate_integrable h φ) (hv φ hφ)
      (Filter.Eventually.mono (ae_restrict_mem Q.geo_meas) hz) t)⟩

theorem slutsky (h : UniformDomain Q ξ D) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hB : 0 < B) (h₀ : Candidates X B) (K : Classes (Candidates X B))
    (ho : IsOpen Q.geo) (hne : Q.geo.Nonempty)
    (hl : l u = -1) (w : X) (hz : ∀ x ∈ Q.geo, h₀.val x = 0)
    (hv : ∀ φ ∈ K.restricted, ∃ a b : X → ℝ, Weak ξ Q.geo u φ.val a ∧
      Weak ξ Q.geo w (fun x => exp (φ.val x)) (fun x => exp (φ.val x) * b x) ∧
      ∀ᵐ x ∂ξ.restrict Q.geo, a x + exp (φ.val x - l x) * b x ≤ 0) :
    ∃ (c : ℝ) (H : Baseline Q B τ), H.h = h₀ ∧ ContDiff ℝ ∞ H.v ∧ HasCompactSupport H.v ∧
      tsupport H.v ⊆ Q.geo ∧ LowerBound.Geometry H K c 1 := by
  obtain ⟨v,hd,hc,hs,hv',hn,c,hp,hs'⟩ := slutsky_direction ξ ho hne hl w B
  have he : (∫ x in Q.geo, |v x| ∂ξ) = 1 := by simpa only [abs_of_nonneg (hv' _)] using hn
  refine ⟨c,smooth_direction h hτ hB h₀ K hd hc hs he hp ?_⟩
  intro t ht ht' φ hφ
  obtain ⟨a,b,ha,hb,hh⟩ := hv φ hφ
  exact hs' (candidate_integrable h φ) (Filter.Eventually.of_forall fun x =>
    (le_abs_self _).trans (φ.property.2 x)) ha hb hh
    (Filter.Eventually.mono (ae_restrict_mem Q.geo_meas) hz) ht ht'

theorem transport (h : UniformDomain Q ξ D) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hB : 0 < B) (h₀ : Candidates X B) (K : Classes (Candidates X B))
    (hz : ∀ x ∈ Q.geo, h₀.val x = 0)
    {S : Set X} (ho : IsOpen S) (hne : S.Nonempty) (hS : S ⊆ Q.geo)
    (ht : ∀ φ ∈ K.restricted, ∃ T : X → X, MeasurePreserving T ξ ξ ∧
      MeasurableEmbedding T ∧ T '' S ⊆ Q.geo ∧ Disjoint S (T '' S) ∧
      ∀ x ∈ S, φ.val (T x) = φ.val x) :
    ∃ H : Baseline Q B τ, H.h = h₀ ∧ ContDiff ℝ ∞ H.v ∧ HasCompactSupport H.v ∧
      tsupport H.v ⊆ Q.geo ∧ LowerBound.Geometry H K 1 1 := by
  obtain ⟨v,hd,hc,hs,hv,hn⟩ := bump ξ ho hne ⊤
  have hx (x : X) (h : x ∉ S) : v x = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (@hs x) h)
  have h1 : (∫ x in S, |v x| ∂ξ) = 1 := by simpa only [abs_of_nonneg (hv _)] using hn
  have he : (∫ x in Q.geo, |v x| ∂ξ) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x ht =>
      by simp [hx x (mt (@hS x) ht)])]
    rwa [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x ht => by simp [hx x ht])] at h1
  refine smooth_direction h hτ hB h₀ K hd hc (hs.trans hS) he one_pos ?_
  intro t ht' _ φ hφ
  obtain ⟨T,hμ,hm,hu,ha,hi⟩ := ht φ hφ
  have hv' : Integrable v ξ := hd.continuous.integrable_of_hasCompactSupport hc
  rw [one_mul,distance_zero (Filter.Eventually.mono (ae_restrict_mem Q.geo_meas) hz)]
  exact separated_image ho.measurableSet hS hu ha hμ hm hi hx h1 hv'.integrableOn ht'
    ((candidate_integrable h φ).sub (hv'.integrableOn.const_mul _)).abs

theorem single_index (h : UniformDomain Q ξ D) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hB : 0 < B) (h₀ : Candidates X B) (K : Classes (Candidates X B))
    (hz : ∀ x ∈ Q.geo, h₀.val x = 0) (hd : 2 ≤ Module.finrank ℝ X)
    {r : ℝ} {c : X} (hr : 0 < r) (hS : Metric.ball c (4*r) ⊆ Q.geo)
    (hv : ∀ φ ∈ K.restricted, ∃ (β : X →ₗ[ℝ] ℝ) (g : ℝ → ℝ),
      ∀ x ∈ Q.geo, φ.val x = g (β x)) :
    ∃ H : Baseline Q B τ, H.h = h₀ ∧ ContDiff ℝ ∞ H.v ∧ HasCompactSupport H.v ∧
      tsupport H.v ⊆ Q.geo ∧ LowerBound.Geometry H K 1 1 := by
  have hsub := (Metric.ball_subset_ball (x := c) (by linarith : r ≤ 4*r)).trans hS
  refine transport h hτ hB h₀ K hz Metric.isOpen_ball (Metric.nonempty_ball.mpr hr) hsub ?_
  intro φ hφ
  obtain ⟨β,g,hg⟩ := hv φ hφ
  obtain ⟨u,hu,hunit⟩ := SingleIndex.unit_kernel hd β
  obtain ⟨hs,ha⟩ := SingleIndex.translate hr hunit c
  refine ⟨_,measurePreserving_add_right ξ ((3*r) • u),
    (Homeomorph.addRight _).measurableEmbedding,hs.trans hS,ha,?_⟩
  intro x hx
  rw [hg _ (hS (hs ⟨x,hx,rfl⟩)),hg _ (hsub hx)]
  simp only [map_add,map_smul,hu,smul_zero,add_zero]

end AHT.Examples.Geometry
