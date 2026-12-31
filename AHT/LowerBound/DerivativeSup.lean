import AHT.LowerBound.SobolevScaling

/-! The uniform bound on derivatives up to order r. The operator norm
of the full Fréchet derivative dominates each mixed coordinate partial. -/
noncomputable section
open MeasureTheory Finset
open scoped ContDiff
namespace AHT.LowerBound.Bump

variable {d J r : ℕ} {s : ℝ} {f g : Point d → ℝ} {P : Shape d}

def supNorm (r : ℕ) (f : Point d → ℝ) :=
  sSup {y | ∃ k ≤ r, ∃ x, derivativeSize k f x = y}

theorem supNorm_le {C : ℝ} (h : ∀ k ≤ r, ∀ x, derivativeSize k f x ≤ C) :
    supNorm r f ≤ C := by
  apply csSup_le
  · exact ⟨_,0,Nat.zero_le r,0,rfl⟩
  rintro _ ⟨k,hk,x,rfl⟩
  exact h k hk x

theorem derivative_uniform (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ r, ∀ x, derivativeSize k f x ≤ C := by
  induction r with
  | zero =>
    obtain ⟨C,hC,h⟩ := derivative_bounded hf hc 0
    exact ⟨C,hC,fun k hk => by rw [Nat.eq_zero_of_le_zero hk]; exact h⟩
  | succ r ih =>
    obtain ⟨C,hC,h⟩ := ih
    obtain ⟨B,hB,g⟩ := derivative_bounded hf hc (r+1)
    refine ⟨max C B,le_max_of_le_left hC,fun k hk x => ?_⟩
    rcases eq_or_lt_of_le hk with he|hl
    · rw [he]
      exact (g x).trans (le_max_right _ _)
    exact (h k (Nat.le_of_lt_succ hl) x).trans (le_max_left _ _)

theorem derivative_le_supNorm (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    {k : ℕ} (hk : k ≤ r) (x : Point d) : derivativeSize k f x ≤ supNorm r f := by
  apply le_csSup _ (show derivativeSize k f x ∈ {y | ∃ n ≤ r, ∃ z, derivativeSize n f z = y}
    from ⟨k,hk,x,rfl⟩)
  obtain ⟨C,_,h⟩ := derivative_uniform hf hc r
  refine ⟨C,?_⟩
  rintro _ ⟨i,hi,y,rfl⟩
  exact h i hi y

theorem supNorm_nonneg (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (r : ℕ) :
    0 ≤ supNorm r f :=
  (norm_nonneg _).trans (derivative_le_supNorm hf hc (Nat.zero_le r) 0)

theorem supNorm_add (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hd : HasCompactSupport g) (r : ℕ) (b : ℝ) :
    supNorm r (fun x => f x + b * g x) ≤ supNorm r f + |b| * supNorm r g := by
  apply supNorm_le
  intro k hk x
  have h₁ := (contDiff_infty.mp hf k).contDiffAt (x := x)
  have h₂ := (contDiff_infty.mp hg k).contDiffAt (x := x)
  have h₃ : ContDiffAt ℝ k (b • g) x := contDiffAt_const.smul h₂
  change ‖iteratedFDeriv ℝ k (f + b • g) x‖ ≤ _
  rw [iteratedFDeriv_add_apply h₁ h₃,iteratedFDeriv_const_smul_apply h₂]
  refine (norm_add_le _ _).trans (add_le_add (derivative_le_supNorm hf hc hk x) ?_)
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (derivative_le_supNorm hg hd hk x) (abs_nonneg _)

def Shape.derivativeConstant (P : Shape d) (r : ℕ) :=
  (max 1 P.r⁻¹)^r * supNorm r P.f

theorem Shape.derivativeConstant_nonneg (P : Shape d) (r : ℕ) :
    0 ≤ P.derivativeConstant r :=
  mul_nonneg (by positivity) (supNorm_nonneg P.smooth P.compact r)

theorem Block.sup_bound (D : Block P J) (u : Fin J → ℝ)
    (hr : (r:ℝ) ≤ d*s) {z : ℝ} (hz : 0 ≤ z) (hu : ∀ j, |u j| ≤ z) :
    supNorm r (D.series u) ≤ P.derivativeConstant r * (J:ℝ)^s * z := by
  apply supNorm_le
  intro k hk x
  have h₁ : (D.n:ℝ)^k ≤ (J:ℝ)^s := by
    have hn : 1 ≤ (D.n:ℝ) := by exact_mod_cast D.pos
    rw [← D.resolution,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn (le_trans (by exact_mod_cast hk) hr)
  have h₂ : (P.r⁻¹)^k ≤ (max 1 P.r⁻¹)^r :=
    (pow_le_pow_left₀ (inv_nonneg.mpr P.pos.le) (le_max_right _ _) k).trans
      (pow_le_pow_right₀ (le_max_left _ _) hk)
  have h₃ := supNorm_nonneg P.smooth P.compact r
  have hp := P.pos
  refine (D.series_bound u k (derivative_le_supNorm P.smooth P.compact hk) hu x).trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hz)
    (mul_le_mul_of_nonneg_right h₂ h₃) (by positivity) (by positivity)).trans_eq ?_
  unfold Shape.derivativeConstant
  ring

end AHT.LowerBound.Bump
