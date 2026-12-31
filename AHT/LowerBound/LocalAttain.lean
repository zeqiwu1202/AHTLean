import AHT.LowerBound.LocalScale

/-! Construct both local dyadic families from the same structural and
instrument spaces, and the same envelope. -/
noncomputable section
open MeasureTheory Filter
namespace AHT.LowerBound.Smoothness
open Bump Resolution

variable {d m : ℕ} {X E : Type*} [MeasurableSpace X] {μ ξ : Measure X}
    {ν : Measure (Point d)} {U : Set (Point m)} {Q : Rectangle μ U}
    {B τ cD δ₀ s w η Δ C : ℝ} {H : Baseline Q B τ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →ₗ[ℝ] Point d → ℝ}
    {K : Classes (Candidates X B)}
    {D : Domains U ν} {size : (Point m → ℝ) → ℝ} {S : Smoothness D Q A size s w}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : F →ₗ[ℝ] X → ℝ}
    {I : Interior H K Y} {L : LocalExtension I size}

namespace LocalScale
variable [IsProbabilityMeasure μ] (Z : LocalScale L S δ₀ η)
    (M : Geometry H K cD δ₀) (hs : 0 ≤ s)
    (hx : μ ≪ ξ) (hu : D.envelope H S.S ≤ C)
include Z M hs hx hu

theorem boundary : ∀ᶠ n in atTop, Nonempty
    (BoundaryAt μ K (originalRegular K H.level ξ ν A C) (m*d) τ s w η
      (D.strength H cD) cD n) := by
  filter_upwards [log_n_tendsto.eventually (eventually_ge_atTop 1)] with n hn
  let b := width s w
  let x := effective n
  have hl := (L_bounds hn).1
  have hΔ : delta (Resolution.L n) ∈ Set.Ioc (0:ℝ) 1 := ⟨delta_pos hl,delta_le_one hl⟩
  let r := rangeScales D b x hs w Z.valid hΔ
  let T := D.tiling b x
  let G := D.grid b x
  have ht : r.δ ≤ δ₀ := (scales_le T.count hs w Z.valid hΔ).trans Z.radius
  have hreg := S.regular_model H K hs Z.valid hΔ hx hu b x
  obtain ⟨V⟩ := (Z.budget b x hs hΔ).boundary G M ht hreg
  exact ⟨H.model T G r,H.family T G r 3,rfl,rfl,rfl,rfl,rfl,le_rfl,V⟩

theorem threshold (hc : cD ≤ 1) (n : ℕ) (W : Threshold.Pair (Threshold.order n)) :
    Nonempty (ThresholdAt μ K (originalRegular K H.level ξ ν A C)
      (m*d) τ s η (D.thresholdStrength H cD) cD n W) := by
  let b := s+1
  let x := 16 * effective n
  have hΔ : W.Δ / 4 ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨div_pos W.Δ_pos (by norm_num),by linarith [W.Δ_le]⟩
  have hd : cD ∈ Set.Ioc (0:ℝ) 1 := ⟨M.positive,hc⟩
  let r := rangeScales D b x hs w Z.valid hΔ
  let T := D.tiling b x
  let G := D.grid b x
  have ht : r.δ ≤ η := scales_le T.count hs w Z.valid hΔ
  have hC := Z.cdf_bound b x ht
  have hB := Z.margin_bound b x ht
  let P := H.setting T G r W rfl hd hC hB
  have hreg := S.regular_setting H K hx hu b x r P
  obtain ⟨V⟩ := (Z.budget b x hs hΔ).threshold G W rfl hd hC hB M (ht.trans Z.radius) hreg
  exact ⟨H.model T G r,P,rfl,rfl,rfl,le_rfl,V⟩

end LocalScale

variable [IsProbabilityMeasure μ]

theorem boundary_family (S : Smoothness D Q A size s w) (L : LocalExtension I size)
    (M : Geometry H K cD δ₀) (hs : 0 ≤ s)
    (regular : ProbabilityMeasure (Model.Obs d X) → Prop)
    (laws : ∀ {a Δ : ℝ} (ha : a ∈ Set.Ioc (0:ℝ) 1) (hΔ : Δ ∈ Set.Ioc (0:ℝ) 1)
      (b x : ℝ) (φ : Candidates X B), regular
        ⟨(H.model (D.tiling b x) (D.grid b x) (rangeScales D b x hs w ha hΔ)).obsLaw φ,
          inferInstance⟩) :
    ∃ a, 0 < a ∧ a ≤ 1 ∧ ∀ᶠ n in atTop, Nonempty
      (BoundaryAt μ K regular (m*d) τ s w a (D.strength H cD) cD n) := by
  let Cg := 2 * (S.M + S.M + 1)
  have hm := (S.structural 1 1).positive
  have hg : 0 < Cg := by unfold Cg; positivity
  have hg' : boundaryConstant S.M 0 S.M 0 ≤ Cg := by
    unfold boundaryConstant Cg
    linarith
  let a := boundaryHeight δ₀ L.ε L.C Cg (I.radius-‖I.h‖) ‖I.v‖
  obtain ⟨ha,hr,he,hv⟩ := boundary_height M.radius L.small L.pos hg
    (sub_pos.mpr I.interior) (norm_nonneg I.v)
  refine ⟨a,ha.1,ha.2,?_⟩
  filter_upwards [log_n_tendsto.eventually (eventually_ge_atTop 1)] with n hn
  let b := width s w
  let x := effective n
  have hl := (L_bounds hn).1
  have hΔ : delta (Resolution.L n) ∈ Set.Ioc (0:ℝ) 1 := ⟨delta_pos hl,delta_le_one hl⟩
  let r := rangeScales D b x hs w ha hΔ
  let T := D.tiling b x
  let G := D.grid b x
  have hsmall : r.Δ ≤ 1/4 := by
    change delta (Resolution.L n) ≤ 1/4
    have h : 1 ≤ (Resolution.L n:ℝ) := by exact_mod_cast hl
    unfold delta
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  have ht : r.δ ≤ δ₀ := (scales_le T.count hs w ha hΔ).trans hr
  have hreg := laws ha hΔ b x
  have Z : BoundaryBudget L T r :=
    BoundaryBudget.of_scale (S.structural b x) rfl hs ha.1.le hg' he hv
  obtain ⟨V⟩ := Z.boundary G hsmall M ht hreg
  exact ⟨H.model T G r,H.family T G r 3,rfl,rfl,rfl,rfl,rfl,le_rfl,V⟩

theorem boundary_amplitude (S : Smoothness D Q A size s w) (L : LocalExtension I size)
    (M : Geometry H K cD δ₀) (hs : 0 ≤ s) (hx : μ ≪ ξ) (hu : D.envelope H S.S ≤ C) :
    ∃ a, 0 < a ∧ a ≤ 1 ∧ ∀ᶠ n in atTop, Nonempty
      (BoundaryAt μ K (originalRegular K H.level ξ ν A C) (m*d) τ s w a
        (D.strength H cD) cD n) := by
  exact S.boundary_family L M hs _
    (fun ha hΔ b x => S.regular_model H K hs ha hΔ hx hu b x)

theorem finite (S : Smoothness D Q A size s w) (L : LocalExtension I size)
    (M : Geometry H K cD δ₀) (hs : 0 ≤ s) (hx : μ ≪ ξ) (hu : D.envelope H S.S ≤ C)
    (hb : ∃ ε : ℝ, 0 < ε ∧ ∀ x, H.h.val x + ε ≤ B)
    (hd : DenseLevels μ K (originalRegular K H.level ξ ν A C) τ w) :
    Nonempty (FiniteLevels μ K (originalRegular K H.level ξ ν A C) τ s w) := by
  obtain ⟨a,Z⟩ := S.local_scale L M.radius hb
  let c := min cD 1
  obtain ⟨a₀,hp,hs₀,hb₀⟩ := S.boundary_amplitude L M.shrink hs hx hu
  exact ⟨hd,m*d,D.positive,a₀,D.strength H c,c,hp,hs₀,D.strength_pos H M.shrink.positive,
    M.shrink.positive,a,D.thresholdStrength H c,D.thresholdStrength_pos H M.shrink.positive,
    Z.pos,Z.small,hb₀,
    Filter.Eventually.of_forall (Z.threshold M.shrink hs hx hu (min_le_right _ _))⟩

end AHT.LowerBound.Smoothness
