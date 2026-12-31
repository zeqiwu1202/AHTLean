import AHT.LowerBound.UniformRegular

/-! One fixed positive amplitude can be used for both local experiments.
The pointwise margin comes from the common structural envelope. -/
noncomputable section
open MeasureTheory Filter Topology
namespace AHT.LowerBound.Smoothness
open Bump

variable {d m : ℕ} {X E : Type*} [MeasurableSpace X] {μ ξ : Measure X}
    {ν : Measure (Point d)} {U : Set (Point m)} {Q : Rectangle μ U}
    {B τ cD δ₀ s w η Δ C : ℝ} {H : Baseline Q B τ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →ₗ[ℝ] Point d → ℝ}
    {K : Classes (Candidates X B)}
    {D : Domains U ν} {size : (Point m → ℝ) → ℝ} (S : Smoothness D Q A size s w)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : F →ₗ[ℝ] X → ℝ}
    {I : Interior H K Y} {L : LocalExtension I size}

structure LocalScale (L : LocalExtension I size) (S : Smoothness D Q A size s w)
    (δ₀ η : ℝ) : Prop where
  pos : 0 < η
  small : η ≤ 1
  radius : η ≤ δ₀
  extension : 7*S.M*η ≤ L.ε
  interior : (L.C * (7*S.M) + ‖I.v‖)*η ≤ I.radius - ‖I.h‖
  cdf : 5 * η ≤ D.responseBound H * Q.V
  margin : ∀ x, H.h.val x + 2 * (η * D.height Q) ≤ B

private theorem small_mul {a : ℝ} (u : ℝ) (ha : 0 < a) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, u*x ≤ a := by
  have ht : Tendsto (fun x : ℝ => u*x) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := u)).mul
      (tendsto_nhdsWithin_of_tendsto_nhds (a := (0:ℝ)) (s := Set.Ioi (0:ℝ)) tendsto_id)
  exact (ht.eventually (eventually_lt_nhds ha)).mono (fun _ h => h.le)

theorem local_scale (L : LocalExtension I size) (hr : 0 < δ₀)
    (hb : ∃ ε : ℝ, 0 < ε ∧ ∀ x, H.h.val x + ε ≤ B) : ∃ η, LocalScale L S δ₀ η := by
  obtain ⟨ε,hε,hmargin⟩ := hb
  suffices h : ∀ᶠ η : ℝ in 𝓝[>] 0, LocalScale L S δ₀ η from h.exists
  filter_upwards [eventually_mem_nhdsWithin,
    small_mul 1 (by norm_num : (0:ℝ) < 1),small_mul 1 hr,
    small_mul (7*S.M) L.small,small_mul (L.C * (7*S.M) + ‖I.v‖) (sub_pos.mpr I.interior),
    small_mul 5 (mul_pos (D.response_pos H) Q.vol),
    small_mul (2*D.height Q) hε] with a ha h₁ h₂ h₃ h₄ h₅ h₆
  refine ⟨ha,by linarith,by linarith,h₃,h₄,h₅,fun x => ?_⟩
  linarith [hmargin x]

namespace LocalScale
variable {S : Smoothness D Q A size s w} (Z : LocalScale L S δ₀ η)

include Z

theorem valid : η ∈ Set.Ioc (0:ℝ) 1 := ⟨Z.pos,by linarith [Z.small]⟩

theorem budget (b x : ℝ) (hs : 0 ≤ s) (hΔ : Δ ∈ Set.Ioc (0:ℝ) 1) :
    LocalBudget L (D.tiling b x) (rangeScales D b x hs w Z.valid hΔ) :=
  LocalBudget.of_scale (S.structural b x) rfl hs Z.pos.le Z.extension Z.interior

theorem cdf_bound {r : Scales} (b x : ℝ) (hr : r.δ ≤ η) :
    5 * r.δ / Q.V ≤ (H.model (D.tiling b x) (D.grid b x) r).C :=
  (div_le_iff₀ Q.vol).mpr ((mul_le_mul_of_nonneg_left hr (by norm_num)).trans Z.cdf)

theorem margin_bound {r : Scales} (b x : ℝ) (hr : r.δ ≤ η) (y : X) :
    H.h.val y + 2 * (r.δ * Q.height (D.tiling b x)) ≤ B :=
  (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hr (D.height_pos Q).le) (by norm_num))).trans (Z.margin y)

end LocalScale
end AHT.LowerBound.Smoothness
