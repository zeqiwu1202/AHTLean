import AHT.Consequences.LogGap

/-! The lower bound and entropy bound can use different smoothness parameters
and dimensions. Only the ratios enter the three powers of the sample size. -/
noncomputable section
open Real Filter
namespace AHT.Smoothness

variable (s : Smoothness)

theorem matched_powers {p₁ d₁ p₂ d₂ : ℝ} (hp : 0 < p₂) (hd : 0 < d₂)
    (hq : s.q = d₂ / p₂) (he : p₁ / d₁ = p₂ / d₂) :
    (∀ n : ℕ, 0 < n →
      s.dense n = (√(log (log (n:ℝ)))) ^ (2*s.w/(4*s.w+1)) * denseRate s.w n ∧
      s.composite n = (n:ℝ)^(-max (p₁/d₁) s.w / (2*max (p₁/d₁) s.w+1)) ∧
      s.threshold n = (n:ℝ)^(-(p₁/d₁) / (p₁/d₁+1))) ∧
    ∀ᶠ n : ℕ in atTop, gap n (lowerRate (p₁/d₁) s.w n) (s.δ n) := by
  have hw := s.wpos
  have hpos : 0 < s.q := hq.symm ▸ div_pos hd hp
  have hr : p₁/d₁ = 1/s.q := by rw [he,hq]; field_simp
  rw [hr]
  refine ⟨fun n hn => ⟨?_,?_,?_⟩,s.finite_gap hpos⟩
  · rw [s.dense_split hn,denseRate,show -1/(2+1/(2*s.w)) = -2*s.w/(4*s.w+1) by
      field_simp; ring]
  · unfold composite
    rcases le_total (1/s.q) s.w with h | h
    · rw [max_eq_right h, min_eq_right (by
        rw [div_le_iff₀ hw,mul_comm]; rwa [div_le_iff₀ hpos] at h)]
      congr 1
      field_simp
    · rw [max_eq_left h, min_eq_left (by
        rw [le_div_iff₀ hw,mul_comm]; rwa [le_div_iff₀ hpos] at h)]
      congr 1
      field_simp
  · unfold threshold
    congr 1
    field_simp

theorem limiting_powers (hq : s.q = 0) :
    (∀ n : ℕ, 0 < n →
      s.dense n = (√(log (log (n:ℝ)))) ^ (2*s.w/(4*s.w+1)) * denseRate s.w n ∧
      s.composite n = (n:ℝ)^((-1:ℝ)/2) ∧ s.threshold n = (n:ℝ)^(-1:ℝ)) ∧
    ∀ᶠ n : ℕ in atTop, gap n (simpleRate s.w n) (s.δ n) := by
  have hw := s.wpos
  refine ⟨fun n hn => ⟨?_,?_⟩,s.infinite_gap hq⟩
  · rw [s.dense_split hn,denseRate,show -1/(2+1/(2*s.w)) = -2*s.w/(4*s.w+1) by
      field_simp; ring]
  · rw [composite,threshold,hq,min_eq_left (by positivity : 0 ≤ 1/s.w),add_zero,add_zero,div_one]
    exact ⟨rfl,rfl⟩

end AHT.Smoothness
