import AHT.LowerBound.UniformRegular

/-! Produce the entire dense dyadic family for all sufficiently small
amplitudes from the fixed geometric and profile inequalities. -/
noncomputable section
open MeasureTheory Filter
namespace AHT.LowerBound.Smoothness
open Bump Resolution

variable {d m : ℕ} {X E : Type*} [MeasurableSpace X] {μ ξ : Measure X}
    {ν : Measure (Point d)} {U : Set (Point m)} {Q : Rectangle μ U}
    {B τ cD δ₀ s w η Δ C : ℝ} {H : Baseline Q B τ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →ₗ[ℝ] Point d → ℝ}
    {K : Classes (Candidates X B)}
    {D : Domains U ν} {size : (Point m → ℝ) → ℝ} (S : Smoothness D Q A size s w)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : F →ₗ[ℝ] X → ℝ}
    {I : Interior H K Y} {L : LocalExtension I size}

variable [IsProbabilityMeasure μ]

theorem dense (I : Interior H K Y) (P : DirectLift Q Y size)
    (M : Geometry H K cD δ₀)
    (hs : 0 ≤ s) (hw : 0 < w) (hsw : s ≤ w)
    (hx : μ ≪ ξ) (hu : D.envelope H S.S ≤ C) :
    Nonempty (DenseLevels μ K (originalRegular K H.level ξ ν A C) τ w) := by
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
  have hreg := S.regular_model H K hs he hΔ hx hu b x
  obtain ⟨Z⟩ := Dense.choices e I P (S.structural b x)
    (r := r) rfl hs hη.le h₃ rfl G M ht hreg
  exact ⟨H.model T G r,H.family T G r 0,rfl,rfl,rfl,rfl,le_rfl,N,Z⟩

end AHT.LowerBound.Smoothness
