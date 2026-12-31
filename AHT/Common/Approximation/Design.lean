import AHT.Common.Approximation.Rectangle

/-! BRS approximation and its projection consequences on rectangles,
uniformly in laws with the stated fixed density bounds. -/
open MeasureTheory AHT.LowerBound AHT.LowerBound.Bump
open AHT.Common.Support AHT.Common.Spline AHT.Examples FourierSpace FourierTransform
noncomputable section
namespace AHT.Common.Approximation.Rectangle
open Affine
variable {d κ : ℕ} {μ : Measure (Point d)} {a b : ENNReal} {p M : ℝ} (R : Box d)

/-- A moment m in the original coordinates agrees almost everywhere
with a restriction of an H^p function. -/
def Moment (p M : ℝ) (m : Lp ℝ 2 μ) :=
  ∃ F : Coeff d, Integrable (Fourier.energy p F) ∧ sobolev p F ≤ M ∧
    ∀ᵐ x ∂μ, m x = ((𝓕 F : Coeff d) (reflect d x)).re

theorem transfer_ball (ha : a ≠ ⊤) (h : μ ≤ a • volume.restrict R.region)
    (hp : 0 ≤ p) {m : Lp ℝ 2 μ} (hm : Moment p M m) :
    ∃ f : CubeL2 d, InBall p (loss (dilation R) p * M) f ∧
      (design R ha h).linear f = m := by
  obtain ⟨F,hI,hM,he⟩ := hm
  let G := rescale (dilation R) (shift R) F
  obtain ⟨f,hf⟩ := restriction_exists G
  obtain ⟨hi,hb⟩ := rescale_bound (dilation R) (shift R) F hp hI
  refine ⟨f,⟨G,hf,hi,hb.trans (mul_le_mul_of_nonneg_left hM (Real.sqrt_nonneg _))⟩,?_⟩
  have hT : ∀ᵐ x ∂uniformCube d,
      f x = ((𝓕 F : Coeff d) (reflect d ((Box.unit d).change R x))).re := by
    have eq : (𝓕 G : Coeff d) =
        (composition (dilation R) (shift R)).op (𝓕 F : Coeff d) :=
      rescale_identity _ _ (dilation_symm R) F
    filter_upwards [hf,transfer ((composition (dilation R) (shift R)).op_ae
      (𝓕 F : Coeff d))] with x hx hx'
    rw [hx,eq,hx',← coordinate]; rfl
  apply Lp.ext
  filter_upwards [(design R ha h).linear_ae f,(design R ha h).quasi.ae hT,he]
    with x hx hy hz
  rw [hx,Function.comp_apply,hy,hz]
  change ((𝓕 F : Coeff d) (reflect d ((R.change (Box.unit d)).symm
    (R.change (Box.unit d) x)))).re = _
  rw [MeasurableEquiv.symm_apply_apply]

variable [NeZero d] [NeZero κ] (o : BRS.Order κ d)

/-- The high-degree approximation and the first, stronger projection
bound in the discussion of Assumption 3. -/
theorem strong (hS : Sande κ d) (hp : 0 ≤ p) (hk : p ≤ (κ:ℝ)+1)
    (M : ℝ) (ha : a ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : Measure (Point d)} (h : μ ≤ a • volume.restrict R.region)
      (n : ℕ), 0 < n → ∀ m : Lp ℝ 2 μ, Moment p M m →
      (∃ y : BRS.Coords n, ‖m - (design R ha h).linear ((brs o).frame n y)‖ ≤
        C*(n:ℝ)^(-(p/d))) ∧
      ‖m‖ - C*(n:ℝ)^(-(p/d)) ≤ ‖project o (design R ha h) n m‖ := by
  obtain ⟨C,hC,H⟩ := weighted_full (X := Point d) o hS hp hk
    (loss (dilation R) p * M) (a * jacobian R)
  refine ⟨C,hC,?_⟩
  intro μ h n hn m hm
  obtain ⟨f,hf,rfl⟩ := transfer_ball R ha h hp hm
  have hy := H (design R ha h) rfl n hn f hf
  exact ⟨hy,strong_lower o _ _ hy⟩

/-- For arbitrary positive degree, the weakened inequality retains
the full exponent p/d. In particular this covers κ=3 and p>4. -/
theorem weak (hS : Sande κ d) (he : Extension d p) (hp : 0 < p)
    (M : ℝ) (ha : a ≠ ⊤) (hb : 0 < b) (hb' : b ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : Measure (Point d)} (h : μ ≤ a • volume.restrict R.region),
      volume.restrict R.region ≤ b • μ → ∀ n : ℕ, 0 < n →
      ∀ m : Lp ℝ 2 μ, Moment p M m →
      ‖m - project o (design R ha h) n m‖ ≤ (1/2:ℝ)*‖m‖ + C*(n:ℝ)^(-(p/d)) ∧
      (1/2:ℝ)*‖m‖ - C*(n:ℝ)^(-(p/d)) ≤ ‖project o (design R ha h) n m‖ := by
  have hb₁ : 0 < (jacobian R)⁻¹ * b :=
    ENNReal.mul_pos (ENNReal.inv_pos.mpr (jacobian_top R)).ne' hb.ne'
  have hb₂ := ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (jacobian_pos R).ne') hb'
  obtain ⟨C,hC,H⟩ := weighted_weak (X := Point d) o hS he hp
    (loss (dilation R) p * M) (a * jacobian R) hb₁ hb₂
  refine ⟨C,hC,?_⟩
  intro μ h h' n hn m hm
  obtain ⟨f,hf,rfl⟩ := transfer_ball R ha h hp.le hm
  have hy := H (design R ha h) rfl (lower R h') n hn f hf
  exact ⟨hy,weak_lower o _ _ hy⟩

end AHT.Common.Approximation.Rectangle
