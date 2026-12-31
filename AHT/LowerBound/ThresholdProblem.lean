import AHT.LowerBound.ThresholdTrace
import AHT.LowerBound.ThresholdLimit
import AHT.LowerBound.BoundaryLimit

/-! The threshold construction realizes the testing experiment in the
core NPQIV problem, given the geometry and structural traces. -/
noncomputable section
open MeasureTheory Filter Finset
namespace AHT.LowerBound.Threshold
open Design

variable {d J L : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P : Model d J μ} {Q : Pair L} {cD c : ℝ} {θ : Fin J → ℝ}

namespace Setting
variable (F : Setting P Q cD) (φ : P.Functions)

theorem weighted_clip (θ : Fin J → ℝ) :
    -F.δ * meanAbs θ ≤ P.V * ∑ j, θ j * F.clippedTerm φ j := by
  have he (j : Fin J) : -F.δ / J * |θ j| ≤ P.V * (θ j * F.clippedTerm φ j) := by
    have hu : |P.V * (θ j * F.clippedTerm φ j)| ≤ F.δ / J * |θ j| := by
      rw [abs_mul,abs_mul,abs_of_pos P.V₀]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (F.clip_bound φ j) (abs_nonneg _)) P.V₀.le).trans_eq ?_
      have hv := P.V₀
      field_simp
    rw [neg_div,neg_mul]
    exact (abs_le.mp hu).1
  rw [meanAbs, mul_sum]
  have h := sum_le_sum (s := univ) (fun j _ => he j)
  rw [← mul_sum] at h
  exact le_trans (by ring_nf; exact le_rfl) h

variable [IsProbabilityMeasure μ]

theorem separated (hθ : Box θ) (hg : Q.Good cD true θ)
    (hgeo : cD * (F.δ * Q.Δ / 4) ≤ P.V * geometricTerm φ)
    (hc : c ≤ P.c * c₀ P.G.bound * 5 * cD / (32 * P.V)) :
    c * F.δ * Q.Δ ≤ ‖P.core.moment (F.law θ) φ‖ := by
  have hs := Q.separation hg F.pos.le hgeo (F.weighted_clip φ θ)
  have hv := P.V₀
  have hb : 5*cD*F.δ*Q.Δ/32 / P.V ≤ F.coefficient θ φ := by
    unfold coefficient
    rw [div_le_iff₀ hv,add_mul,div_mul_cancel₀ _ hv.ne']
    linarith
  apply le_trans _ (F.slope_bound_norm hθ φ)
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc F.pos.le) Q.Δ_pos.le)
  unfold slope
  convert mul_le_mul_of_nonneg_left hb (mul_nonneg P.c_pos.le (c₀_pos P.G.bound).le)
    using 1
  ring

end Setting

variable [IsProbabilityMeasure μ]

structure Choices (F : Setting P Q cD) (C : Classes P.Functions)
    (regular : ProbabilityMeasure (Model.Obs d X) → Prop) where
  A : Auxiliary P
  null_trace : ∀ θ, Box θ → Q.Good cD false θ → ∃ φ ∈ C.restricted, F.Trace A false θ φ
  alt_trace : ∀ θ, Box θ → Q.Good cD true θ → ∃ φ ∈ C.full, F.Trace A true θ φ
  geometry : ∀ φ ∈ C.restricted, cD * (F.δ * Q.Δ / 4) ≤ P.V * Setting.geometricTerm φ
  regularity : ∀ i θ, Box θ → Q.Good cD i θ → regular ⟨F.law θ,inferInstance⟩

variable {F : Setting P Q cD} {C : Classes P.Functions}
    {regular : ProbabilityMeasure (Model.Obs d X) → Prop}

def realize (B : Choices F C regular) (hc : c ≤ P.c * c₀ P.G.bound * 5 * cD / (32 * P.V)) :
    Experiment (P.core.problem C regular) Q J cD (c * F.δ * Q.Δ) (F.δ / J) where
  law := F.law
  prob θ := F.probability θ
  shift j θ hθ := ⟨F.score j θ, F.score_mem j hθ, F.score_mean j hθ,
    F.score_second j hθ, fun _ ht =>
      ⟨F.score_positive j hθ (abs_le.mpr ht), F.shift j hθ (abs_le.mpr ht)⟩⟩
  null θ hθ hg := by
    obtain ⟨φ,hφ,ht⟩ := B.null_trace θ hθ hg
    have he := F.structural B.A hθ ht hg
    let p : P.core.admissible C regular := ⟨⟨F.law θ,inferInstance⟩,
      B.regularity false θ hθ hg, φ, C.subset hφ, he⟩
    exact ⟨p, ⟨φ,⟨C.subset hφ,he⟩,hφ⟩,rfl⟩
  alt θ hθ hg := by
    obtain ⟨φ,hφ,ht⟩ := B.alt_trace θ hθ hg
    let p : P.core.admissible C regular := ⟨⟨F.law θ,inferInstance⟩,
      B.regularity true θ hθ hg, φ, hφ, F.structural B.A hθ ht hg⟩
    refine ⟨p, ?_,rfl⟩
    change c * F.δ * Q.Δ ≤ C.separation (P.core.moment (F.law θ))
    exact (C.le_separation_iff _).mpr fun ψ hψ => F.separated ψ hθ hg (B.geometry ψ hψ) hc

end AHT.LowerBound.Threshold

namespace AHT.LowerBound
open Resolution

variable {X : Type*} [MeasurableSpace X] {d D n : ℕ} {μ : Measure X}
  {B τ s η c cD : ℝ}

structure ThresholdAt (μ : Measure X) [IsProbabilityMeasure μ]
    (C : Classes (Candidates X B)) (regular : ProbabilityMeasure (Model.Obs d X) → Prop)
    (D : ℕ) (τ s η c cD : ℝ) (n : ℕ) (Q : Threshold.Pair (Threshold.order n)) where
  P : Model d (Threshold.count D s n) μ
  F : Threshold.Setting P Q cD
  fixed_B : P.B = B
  fixed_τ : P.τ = τ
  height : F.δ = amplitude s η (Threshold.count D s n)
  strength : c ≤ P.c * Design.c₀ P.G.bound * 5 * cD / (32 * P.V)
  choices : Threshold.Choices F (atBound C fixed_B) regular

variable [IsProbabilityMeasure μ]
    (C : Classes (Candidates X B)) (regular : ProbabilityMeasure (Model.Obs d X) → Prop)
    (hτ : τ ∈ Set.Ioo (0:ℝ) 1)

theorem threshold_family (family : ∀ Q,
      Nonempty (ThresholdAt μ C regular D τ s η c cD n Q)) :
    Threshold.familyAt ((design d X B hτ).problem C regular) D s η c cD 1 n := by
  intro Q
  obtain ⟨⟨P,F,hB,ht,hd,hc,H⟩⟩ := family Q
  subst B τ
  rw [one_mul,← hd]
  exact ⟨Threshold.realize H hc⟩

theorem threshold_limit (h : CaiLow) (hD : 0 < D) (hs : 0 ≤ s) (hcD : 0 < cD)
    (hc : 0 < c) (hη : 0 < η) (hη' : η ≤ 1)
    (family : ∀ᶠ n in atTop, ∀ Q, Nonempty (ThresholdAt μ C regular D τ s η c cD n Q)) :
    ((design d X B hτ).problem C regular).riskToOne (thresholdRate s) :=
  Threshold.threshold_limit h hD hs hcD hc hη (C := 1) (by simpa using hη')
    (family.mono fun _ f => threshold_family C regular hτ f)

end AHT.LowerBound
