import AHT.Applications.Design.Thresholds
import AHT.Applications.Design.Monardo

/-! The recovered quality map has all properties needed for a unique
threshold. Prices, observed characteristics and all other log ratios
are fixed by X. The scale s is 1−ρ in the application. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design.Logit

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → I → ℝ} {q x y : I → ℝ}

variable [DecidableEq I] {X : Type} {s : ℝ}

omit [Fintype I] in
theorem move_cont (v : I → ℝ) (i : I) : Continuous (move v i) := by
  apply continuous_pi_iff.mpr
  intro j
  by_cases h : j = i
  · subst j; simp [move]; exact continuous_id
  simp [move,h]
  exact continuous_const

theorem scaled_cont (μ : Measure Ω) [IsProbabilityMeasure μ] (hF : Measurable F)
    (v : I → ℝ) (i j : I) (s : ℝ) :
    Continuous (fun t => s * decode μ F (move v i t) j) :=
  continuous_const.mul ((continuous_apply j).comp ((decode_cont μ hF).comp (move_cont v i)))

theorem scaled_onto (μ : Measure Ω) [IsProbabilityMeasure μ] (hF : Measurable F)
    (v : I → ℝ) (i : I) (hs : 0 < s) :
    Function.Surjective (fun t => s * decode μ F (move v i t) i) := by
  intro z
  obtain ⟨a,ha⟩ := below_target μ hF v i (z/s)
  obtain ⟨b,hb⟩ := above_target μ hF v i (z/s)
  exact intermediate_value_univ a b (scaled_cont μ hF v i i s)
    ⟨((lt_div_iff₀' hs).mp ha).le,((div_lt_iff₀' hs).mp hb).le⟩

theorem scaled_order (μ : Measure Ω) [IsProbabilityMeasure μ] (hF : Measurable F)
    (v : I → ℝ) (i j : I) (hs : 0 < s) {a b : ℝ} (hab : a < b) :
    s * decode μ F (move v i a) i < s * decode μ F (move v i b) i ∧
    s * decode μ F (move v i a) i - s * decode μ F (move v i a) j ≤
      s * decode μ F (move v i b) i - s * decode μ F (move v i b) j := by
  have ho := decode_own μ hF (v := move v i a) (w := move v i b) (i := i)
    (by simpa [move]) (fun k hk => by simp [move,hk])
  rw [← mul_sub,← mul_sub]
  exact ⟨mul_lt_mul_of_pos_left ho.1 hs,mul_le_mul_of_nonneg_left (ho.2 j) hs.le⟩

variable (μ : Measure Ω) [IsProbabilityMeasure μ]
  (T : X → Ω → I → ℝ) (hT : ∀ x, Measurable (T x))
  (v : X → I → ℝ) (i j : I) (hs : 0 < s)

def system : Market.Inverse X where
  first x t := s * decode μ (T x) (move (v x) i t) i
  second x t := s * decode μ (T x) (move (v x) i t) j
  continuous₁ x := scaled_cont μ (hT x) (v x) i i s
  continuous₂ x := scaled_cont μ (hT x) (v x) i j s
  increasing x := fun _ _ h => (scaled_order μ (hT x) (v x) i j hs h).1
  onto x := scaled_onto μ (hT x) (v x) i hs
  difference x := by
    intro a b h
    rcases h.eq_or_lt with h|h
    · subst b; exact le_rfl
    exact (scaled_order μ (hT x) (v x) i j hs h).2

theorem generate (x : ℝ × ℝ → X) (y : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → I → ℝ)
    (he : ∀ᵐ z ∂Market.quality.prod Market.quality,
      market μ (T (x z)) (fun k => ξ z k / s) = share (move (v (x z)) i (y z)) ∧
      ξ z i = z.1 ∧ ξ z j = z.2) :
    Market.Recovery (system μ T hT v i j hs) x y := by
  filter_upwards [he] with z hz
  simp only [system,decode_observed (hT _) _ hz.1,mul_div_cancel₀ _ hs.ne',hz.2.1,hz.2.2,and_self]

end AHT.Applications.Design.Logit
