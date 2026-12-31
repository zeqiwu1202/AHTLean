import AHT.UpperBound.SignedBracket

/-! Sharp L¹ and L² entropy exponents. Using ε^p divided by B+1
ensures strict bracket widths even when the density bound is attained. -/
open MeasureTheory Set Real
noncomputable section
namespace AHT.Empirical.Signed
open AHT.Power
variable {Ω X I : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (A : Signed Ω X)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : I → X → ℝ)

theorem wide {p ε b : ℝ} (hp : 0 < p) (he : 1 < ε) (hb : 0 ≤ b) :
    bracketBound μ (fun i => A.score (f i)) p ε b := by
  let g (t : ℝ) (z : Ω) := A.a z * (t - A.τ)
  let l (z : Ω) := min (g 0 z) (g 1 z)
  let r (z : Ω) := max (g 0 z) (g 1 z)
  have hm (t : ℝ) : Measurable (g t) := A.ma.mul measurable_const
  have hl : Measurable l := (hm _).min (hm _)
  have hr : Measurable r := (hm _).max (hm _)
  have ho (z : Ω) : l z ≤ r z := (min_le_left _ _).trans (le_max_left _ _)
  have hw (z : Ω) : (r z - l z)^p ≤ 1 := by
    have hd : r z - l z = |A.a z| := by
      unfold r l g
      rw [max_sub_min_eq_abs]
      congr 1
      ring
    rw [hd]
    exact rpow_le_one (abs_nonneg _) (A.bounded z) hp.le
  have hi : Integrable (fun z => (r z - l z)^p) μ := by
    refine (integrable_const (1:ℝ)).mono' ((hr.sub hl).pow_const p).aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (ho z)) _)]
    exact hw z
  refine ⟨1, by decide, by simpa using hb, fun _ => l, fun _ => r, ?_, ?_⟩
  · intro j
    refine ⟨hl, hr, ho, hi, ?_⟩
    have hh := integral_mono hi (integrable_const (1:ℝ)) hw
    simp only [integral_const, probReal_univ, one_smul] at hh
    exact hh.trans_lt (Real.one_lt_rpow he hp)
  · intro i
    refine ⟨0, ?_⟩
    intro z
    dsimp only [score]
    split
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
    · exact ⟨min_le_left _ _, le_max_left _ _⟩

def stripBound (B : ℝ) : Prop :=
  ∀ (b : Bracket X), b.lo ≤ b.hi → ∀ η : ℝ, 0 ≤ η → b.Narrow η → μ.real (A.strip b) ≤ B * η

theorem entropy_transfer [Nonempty I] {B C q : ℝ} (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hs : A.stripBound μ B) (he : entropy (Set.range f) C q)
    {p ε : ℝ} (hp : 0 < p) (hε : 0 < ε) :
    bracketBound μ (fun i => A.score (f i)) p ε
      (C * (B+1)^q * ε^(-p*q)) := by
  by_cases hle : ε ≤ 1
  · let η := ε^p / (B+1)
    have hη : 0 < η := by unfold η; positivity
    have hη' : η ≤ 1 := (div_le_one (by positivity)).mpr
      ((Real.rpow_le_one hε.le hle hp.le).trans (by linarith))
    obtain ⟨c, h⟩ := he η hη hη'
    let e := Fintype.equivFin c.Index
    let b := fun j => c.bracket (e.symm j)
    obtain ⟨i⟩ := (inferInstance : Nonempty I)
    obtain ⟨k, _⟩ := c.covers (f i) ⟨i, rfl⟩
    refine ⟨Fintype.card c.Index, Fintype.card_pos_iff.mpr ⟨k⟩, h.trans_eq ?_,
      (fun j => A.lower (b j)), (fun j => A.upper (b j)), ?_, ?_⟩
    · unfold η
      rw [div_rpow (by positivity) (by positivity), ← Real.rpow_mul hε.le, mul_neg, neg_mul,
        Real.rpow_neg (show 0 ≤ B+1 by positivity), div_inv_eq_mul]
      ring
    · intro j
      have ho := c.ordered (e.symm j)
      obtain ⟨hi, hw⟩ := A.width_moment μ (b j) ho hp
      refine ⟨A.low_meas _, A.up_meas _, A.ordered _, hi,
        hw.trans_lt ((hs _ ho η hη.le (c.width _)).trans_lt ?_)⟩
      have hx : (B+1)*η = ε^p := mul_div_cancel₀ _ (by positivity)
      linarith
    · intro i
      obtain ⟨j, hj⟩ := c.covers (f i) ⟨i, rfl⟩
      have he' : b (e j) = c.bracket j := by simp [b]
      exact ⟨e j, fun z => A.contains (show (b (e j)).Contains (f i) by rw [he']; exact hj) z⟩
  · exact A.wide μ f hp (lt_of_not_ge hle) (by positivity)

end AHT.Empirical.Signed
