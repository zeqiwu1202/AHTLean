import AHT.LowerBound.Regional
import AHT.LowerBound.DenseRisk

/-! Full-dimensional structural lifts for the dense experiment.
Only the baseline is taken from the restricted class. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace AHT.LowerBound
open Bump Dense

variable {d m J : ℕ} {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set (Point m)} {Q : Rectangle μ U} {B τ cD δ₀ : ℝ} {H : Baseline Q B τ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →ₗ[ℝ] X → ℝ}
    {K : Classes (Candidates X B)} {I : Interior H K A}
    {size : (Point m → ℝ) → ℝ} {L : LocalExtension I size}
    {T : Tiling U J} {r : Scales} {G : Grid d J}
    {regular : ProbabilityMeasure (Model.Obs d X) → Prop}

structure DirectLift (Q : Rectangle μ U) (A : E →ₗ[ℝ] X → ℝ)
    (size : (Point m → ℝ) → ℝ) : Prop where
  outside : ∀ x ∈ Q.geo, Q.π x ∉ U
  lift : ∀ g : Point m → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
    ∃ f : E, ‖f‖ ≤ size g ∧ A f = g ∘ Q.π

namespace Dense
variable {N : ℕ} (e : Fin N × Bool ≃ Fin J) (θ : Fin N → Bool)

theorem paired_bounds (j : Fin J) : -(1:ℝ) ≤ paired e θ j ∧ paired e θ j ≤ 1 := by
  unfold paired sign
  split_ifs <;> norm_num

theorem correction_bound (hΔ : r.Δ = 1) :
    |(H.family T G r 0).adjust (paired e θ) 1| ≤ 5*r.δ := by
  let F := H.family T G r 0
  have hj : BoundaryFamily.mean (paired e θ) = 0 := by
    rw [BoundaryFamily.mean,paired_zero,zero_div]
  have hb := F.correction (s := 1) ⟨zero_le_one,le_rfl⟩
  have hs : F.baseline = 0 := rfl
  have hd : F.δ = r.δ := rfl
  have hh : F.Δ = 1 := hΔ
  change |F.adjust (paired e θ) 1| ≤ 5*r.δ
  rw [BoundaryFamily.adjust,hj,hh,hs]
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hb).1,(abs_le.mp hb).2,r.amplitude.1]

theorem null_trace (H : Baseline Q B τ) (T : Tiling U J) (G : Grid d J) (r : Scales) :
    (H.family T G r 0).Trace 0 0 H.h.val where
  candidate := H.h.property
  shift := ⟨le_rfl,zero_le_one⟩
  box _ := by simp
  on_first _ _ _ := by simp [Baseline.model]
  on_aux _ _ := by simp [Baseline.model,BoundaryFamily.adjust,BoundaryFamily.mean,Baseline.family]
  on_geo _ _ := by simp [Baseline.model]

variable {s C η : ℝ} (I : Interior H K A) (D : DirectLift Q A size)
    (S : SizeControl Q T size s C)
    (hδ : r.δ = Resolution.amplitude s η J) (hs : 0 ≤ s) (hη : 0 ≤ η)
    (hv : (7*C + ‖I.v‖)*η ≤ I.radius - ‖I.h‖) (hΔ : r.Δ = 1)
include D S hδ hs hη hv hΔ

theorem alternative_trace (G : Grid d J) :
    ∃ φ ∈ K.full, (H.family T G r 0).Trace (paired e θ) 1 φ.val := by
  let a := Baseline.weights r (paired e θ) 1
  let b := (H.family T G r 0).adjust (paired e θ) 1
  have hb (j : Fin J) : -(1:ℝ)*r.Δ ≤ paired e θ j ∧ paired e θ j ≤ 1 := by
    rw [hΔ,mul_one]
    exact paired_bounds e θ j
  have hu : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have ha (j : Fin J) : |a j| ≤ 2*r.δ := by
    have h := Baseline.weights_bounds hu hb j
    rw [abs_of_nonneg h.1]
    exact h.2
  have he := S.estimate hδ hs hη ha (show |b| ≤ 5*r.δ from correction_bound e θ hΔ)
  obtain ⟨hg,hsub⟩ := Q.combination_compact T a b
  obtain ⟨f,hf,hf'⟩ := D.lift _ (Q.combination_smooth T a b) hg hsub
  have hl : r.δ ≤ η := by
    rw [hδ,Resolution.amplitude]
    exact mul_le_of_le_one_right hη (Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast T.count) (neg_nonpos.mpr hs))
  have hr : 7*C*η + (r.δ*r.Δ)*‖I.v‖ ≤ I.radius - ‖I.h‖ := by
    linarith [mul_le_mul_of_nonneg_right (r.le.trans hl) (norm_nonneg I.v)]
  have hz (x : X) (hx : x ∈ Q.geo) : A f x = 0 := by
    rw [hf',Function.comp_apply]
    by_contra hn
    exact D.outside x hx (hsub (subset_tsupport _ hn))
  obtain ⟨φ,hφ,htrace⟩ := I.direct (g := Q.combination T a b) r.pos.le (hf.trans he) hr
    (fun _ _ => by rw [hf']; rfl) hz
  exact ⟨φ,hφ,Baseline.trace hu hb (by rw [one_mul]; exact htrace)⟩

variable [IsProbabilityMeasure μ]

include e in
theorem choices (G : Grid d J) (M : Geometry H K cD δ₀) (ht : r.δ ≤ δ₀)
    (hr : ∀ φ, regular ⟨(H.model T G r).obsLaw φ,inferInstance⟩) :
    Nonempty (Choices (H.family T G r 0) K regular cD N) := by
  choose f hf he using (fun θ => alternative_trace e θ I D S hδ hs hη hv hΔ G)
  refine ⟨e,H.h,f,hΔ,null_trace H T G r,he,I.restricted,hf,hr _,fun θ => hr (f θ),
    M.positive.le,?_⟩
  intro φ hφ
  have hg := M.lower _ r.pos (r.le.trans ht) φ hφ
  rw [hΔ,mul_one] at hg
  change cD * r.δ ≤ Q.V *
    ∫ x in Q.geo, |φ.val x - H.h.val x - r.δ*r.Δ*H.v x| ∂μ
  rw [hΔ,mul_one]
  exact hg

end Dense
end AHT.LowerBound
