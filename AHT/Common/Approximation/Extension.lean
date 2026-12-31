import AHT.Common.Approximation.Hilbert

/-! From a simultaneous extension estimate to interpolation for the
actual restrictions. The norm at order zero on the right is the
observed cube norm, not the norm of the original extension. -/
open FourierTransform MeasureTheory Real AHT.LowerBound
open AHT.Common.Support AHT.Common.Spline AHT.Examples FourierSpace
noncomputable section

namespace AHT.Common.Approximation
variable {κ d n : ℕ} {f : CubeL2 d} {w M s p : ℝ}

/-- Simultaneous estimates for interpolation of cube restrictions. -/
def Extension (d : ℕ) (p : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ (f : CubeL2 d) (F : Coeff d), Represents F f →
    Integrable (Fourier.energy p F) →
    ∃ G : Coeff d, Represents G f ∧ Integrable (Fourier.energy p G) ∧
      sobolev p G ≤ A * sobolev p F ∧ ‖G‖ ≤ A * ‖f‖

/-- Rychkov's universal extension on the unit cube, restricted to the
Hilbert scale 0 ≤ s ≤ p. One real-linear operator extends every input.
The frequency representation uses the project's reflected coordinates.
doi:10.1112/S0024610799007723 -/
def Rychkov (_hp : (d:ℝ) < 2*p) : Prop :=
  ∃ E : CubeL2 d →ₗ[ℝ] Coeff d, (∀ f, Represents (𝓕⁻ (E f)) f) ∧
    ∀ s ∈ Set.Icc (0:ℝ) p, ∃ C : ℝ, 0 ≤ C ∧ ∀ f : CubeL2 d,
      (∃ F : Coeff d, Represents F f ∧ Integrable (dyadicEnergy s F)) →
      Integrable (dyadicEnergy s (𝓕⁻ (E f))) ∧
      hilbertNorm s (𝓕⁻ (E f)) ≤ C * restrictionNorm s f

/-- Apply the same operator at zero and p. The infimum at order p is
bounded using the supplied representative. The infimum at zero equals
the observed L² norm by extension by zero and Plancherel. -/
theorem Rychkov.extension {hp : (d:ℝ) < 2*p} (he : Rychkov hp) : Extension d p := by
  have hp₀ : 0 ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨E,hr,h⟩ := he
  obtain ⟨C,hC,hpE⟩ := h p ⟨hp₀,le_rfl⟩
  obtain ⟨D,hD,h₀E⟩ := h 0 ⟨le_rfl,hp₀⟩
  refine ⟨max (√(4^p) * C) D,le_max_of_le_right hD,?_⟩
  intro f F hf hI
  obtain ⟨hd,hd'⟩ := to_dyadic hp₀ hI
  obtain ⟨hi,hn⟩ := hpE f ⟨F,hf,hd⟩
  obtain ⟨hb,hb'⟩ := to_bessel hp₀ hi
  have hz := (h₀E f ⟨F,hf,dyadic_zero F⟩).2
  rw [restriction_zero,hilbert_zero] at hz
  refine ⟨_,hr f,hb,hb'.trans ?_,hz.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  calc
    _ ≤ √(4^p) * (C * sobolev p F) :=
      mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_left
        ((restriction_le hf hd).trans hd') hC)) (sqrt_nonneg _)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sobolev_nonneg _ _)

theorem interpolate_cube (he : Extension d p) (hp : 0 < p) (hs : 0 < s)
    (hsp : s < p) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ f : CubeL2 d,
      InBall p M f → InBall s (B*‖f‖^(1-s/p)) f := by
  obtain ⟨A,hA,hE⟩ := he
  have hθ := div_pos hs hp
  have hθ' := sub_pos.mpr ((div_lt_one hp).mpr hsp)
  refine ⟨(A*|M|)^(s/p) * A^(1-s/p),by positivity,?_⟩
  rintro f ⟨F,hf,hI,hM⟩
  obtain ⟨G,hg,hJ,hpG,h₀⟩ := hE f F hf hI
  have ha := (Lp.memLp G).aestronglyMeasurable
  refine ⟨G,hg,energy_lower hsp.le ha hJ,(interpolate hp hs hsp ha hJ).trans ?_⟩
  rw [norm_zero,mul_assoc,← Real.mul_rpow hA (norm_nonneg _)]
  exact mul_le_mul (Real.rpow_le_rpow (sobolev_nonneg _ _) (hpG.trans
    (mul_le_mul_of_nonneg_left (hM.trans (le_abs_self _)) hA)) hθ.le)
    (Real.rpow_le_rpow (norm_nonneg _) h₀ hθ'.le) (by positivity) (by positivity)

variable [NeZero d] [NeZero κ] (o : BRS.Order κ d)

theorem low_degree (hS : Sande κ d) (he : Extension d p) (hp : 0 < p)
    (hk : (κ:ℝ)+1 < p) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ), 0 < n → ∀ f : CubeL2 d, InBall p M f →
      ∃ y : BRS.Coords n,
        ‖f - (brs o).frame n y‖ ≤ B * (n:ℝ)^(-(((κ:ℝ)+1)/d)) * ‖f‖^(1-((κ:ℝ)+1)/p) := by
  obtain ⟨B,hB,h⟩ := interpolate_cube he hp (by positivity) hk M
  refine ⟨cost κ d (((κ:ℝ)+1)/d) * B,mul_nonneg (cost_pos _ _ _).le hB,?_⟩
  intro n hn f hf
  obtain ⟨F,hf,hI,hM⟩ := h f hf
  obtain ⟨y,hy⟩ := jackson o hS (by positivity) le_rfl hf hI hn
  have hC := cost_pos κ d (((κ:ℝ)+1)/d)
  refine ⟨y,hy.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hM (by positivity)).trans_eq (by ring)

theorem full_order (hS : Sande κ d) (hp : 0 ≤ p) (hk : p ≤ (κ:ℝ)+1) (M : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ), 0 < n → ∀ f : CubeL2 d, InBall p M f →
      ∃ y : BRS.Coords n, ‖f - (brs o).frame n y‖ ≤ B * (n:ℝ)^(-(p/d)) := by
  refine ⟨cost κ d (p/d) * |M|,mul_nonneg (cost_pos _ _ _).le (abs_nonneg _),?_⟩
  rintro n hn f ⟨F,hf,hI,hM⟩
  obtain ⟨y,hy⟩ := jackson o hS hp hk hf hI hn
  have hC := cost_pos κ d (p/d)
  refine ⟨y,hy.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (hM.trans (le_abs_self _)) (by positivity)).trans_eq
    (by ring)

end AHT.Common.Approximation
