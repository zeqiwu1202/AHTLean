import AHT.Common.Generated
import AHT.LowerBound.LocalAttain

/-! The three families with the smaller, explicit law predicate needed in
Proposition A.1. All prior, support and likelihood proofs are shared. -/
noncomputable section
open MeasureTheory Filter AHT.LowerBound AHT.LowerBound.Bump
open AHT.LowerBound.Resolution AHT.LowerBound.Smoothness
namespace AHT.Common

variable {d m : ℕ} {X E : Type*} [MeasurableSpace X] {μ ξ : Measure X}
    {ν : Measure (Point d)} {U : Set (Point m)} {Q : Rectangle μ U}
    {B τ cD δ₀ s w η Δ C : ℝ} {H : Baseline Q B τ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →ₗ[ℝ] Point d → ℝ}
    {K : Classes (Candidates X B)}
    {D : Domains U ν} {size : (Point m → ℝ) → ℝ}
    [IsProbabilityMeasure μ]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : F →ₗ[ℝ] X → ℝ}
    {I : Interior H K Y} {L : LocalExtension I size}

namespace Generated
variable {old : ProbabilityMeasure (Model.Obs d X) → Prop}
    (inc : ∀ p, Generated D H s w p → old p)
include inc
theorem dense (S : LowerBound.Smoothness D Q A size s w) (I : Interior H K Y) (P : DirectLift Q Y size)
    (M : Geometry H K cD δ₀)
    (hs : 0 ≤ s) (hw : 0 < w) (hsw : s ≤ w) :
    Nonempty (DenseLevels μ K old τ w) := by
  have hc := (S.structural 1 1).positive
  let u := 7*S.M + ‖I.v‖
  have hv : 0 ≤ u := by unfold u; positivity
  let a := min (min 1 δ₀) ((I.radius - ‖I.h‖)/(u+1))
  have ha : 0 < a := by
    unfold a
    exact lt_min (lt_min one_pos M.radius)
      (div_pos (sub_pos.mpr I.interior) (by positivity))
  refine ⟨m*d,D.positive,s,hsw,a,D.strength H cD,cD,D.strength_pos H M.positive,ha,?_⟩
  intro η hη hη'
  have h₁ := (le_min_iff.mp (le_min_iff.mp hη').1)
  have h₂ : (u+1) * η ≤ I.radius - ‖I.h‖ :=
    (le_div_iff₀' (by positivity)).mp (le_min_iff.mp hη').2
  have h₃ : u * η ≤ I.radius - ‖I.h‖ := by linarith
  have he : η ∈ Set.Ioc (0:ℝ) 1 := ⟨hη,h₁.1⟩
  have hΔ : (1:ℝ) ∈ Set.Ioc (0:ℝ) 1 := ⟨one_pos,le_rfl⟩
  filter_upwards [eventually_gt_atTop 1] with n hn
  obtain ⟨N,⟨e⟩⟩ := Dense.pairable D.positive hw (by exact_mod_cast hn : 1 < (n:ℝ))
  let b := 4*w+1
  let x := (n:ℝ)^2
  let r := rangeScales D b x hs w he hΔ
  let T := D.tiling b x
  let G := D.grid b x
  have ht : r.δ ≤ δ₀ := (scales_le T.count hs w he hΔ).trans h₁.2
  have hreg := fun φ => inc _ (Generated.model (D := D) (H := H) (s := s) (w := w) b x hs he hΔ φ)
  obtain ⟨Z⟩ := Dense.choices e I P (S.structural b x)
    (r := r) rfl hs hη.le h₃ rfl G M ht hreg
  exact ⟨H.model T G r,H.family T G r 0,rfl,rfl,rfl,rfl,le_rfl,N,Z⟩

section Local
variable {S : LowerBound.Smoothness D Q A size s w} (Z : LocalScale L S δ₀ η)
    (M : Geometry H K cD δ₀) (hs : 0 ≤ s)
include Z M hs

theorem threshold_levels (hc : cD ≤ 1) (n : ℕ) (W : Threshold.Pair (Threshold.order n)) :
    Nonempty (ThresholdAt μ K old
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
  have hreg := fun θ hθ => inc _ (Generated.threshold (D := D) (H := H) (s := s) (w := w) b x r P θ hθ)
  obtain ⟨V⟩ := (Z.budget b x hs hΔ).threshold G W rfl hd hC hB M (ht.trans Z.radius) hreg
  exact ⟨H.model T G r,P,rfl,rfl,rfl,le_rfl,V⟩

end Local

theorem finite (S : LowerBound.Smoothness D Q A size s w) (L : LocalExtension I size)
    (M : Geometry H K cD δ₀) (hs : 0 ≤ s)
    (hb : ∃ ε : ℝ, 0 < ε ∧ ∀ x, H.h.val x + ε ≤ B)
    (hd : DenseLevels μ K old τ w) :
    Nonempty (FiniteLevels μ K old τ s w) := by
  obtain ⟨a,Z⟩ := S.local_scale L M.radius hb
  let c := min cD 1
  obtain ⟨a₀,hp,hs₀,hb₀⟩ := S.boundary_family L M.shrink hs old
    (fun ha hΔ b x φ => inc _ (Generated.model (D := D) (H := H)
      (s := s) (w := w) b x hs ha hΔ φ))
  exact ⟨hd,m*d,D.positive,a₀,D.strength H c,c,hp,hs₀,D.strength_pos H M.shrink.positive,
    M.shrink.positive,a,D.thresholdStrength H c,D.thresholdStrength_pos H M.shrink.positive,
    Z.pos,Z.small,hb₀,
    Filter.Eventually.of_forall (threshold_levels inc Z M.shrink hs (min_le_right _ _))⟩

end Generated
end AHT.Common
