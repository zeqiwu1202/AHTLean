import AHT.Common.Approximation.Dyadic

/-! Every positive prefix length, without a complete-level or
asymptotic size requirement. -/
open MeasureTheory Real AHT.LowerBound AHT.LowerBound.Bump
open AHT.Common.Support AHT.Common.Spline AHT.Examples FourierSpace
noncomputable section

namespace AHT.Common.Approximation
variable {κ d n : ℕ} {F : Coeff d} {f : CubeL2 d} {w s p : ℝ}

theorem norm_le_sobolev (hs : 0 ≤ s) (hI : Integrable (Fourier.energy s F)) :
    ‖F‖ ≤ sobolev s F := by
  rw [← norm_zero F]
  exact Real.sqrt_le_sqrt (integral_mono_of_nonneg
    (Filter.Eventually.of_forall (energy_nn 0 F)) hI
    (Filter.Eventually.of_forall (energy_mono hs F)))

def cost (κ d : ℕ) (w : ℝ) :=
  (1+(d:ℝ)*2^(κ+1)) * overhead κ d ^ w

theorem cost_pos (κ d : ℕ) (w : ℝ) : 0 < cost κ d w := by
  have h := overhead_pos κ d
  unfold cost
  positivity

theorem prefix_error [NeZero d] [NeZero κ] (o : BRS.Order κ d)
    (hS : Sande κ d) (hw : 0 ≤ w) (hk : (d:ℝ)*w ≤ (κ:ℝ)+1)
    (hf : Represents F f) (hI : Integrable (Fourier.energy (d*w) F)) (hn : 0 < n) :
    ∃ y : BRS.Coords n,
      ‖f - (brs o).frame n y‖ ≤ cost κ d w * (n:ℝ)^(-w) * sobolev (d*w) F := by
  have hs : 0 ≤ (d:ℝ)*w := by positivity
  have hp := overhead_pos κ d
  have hm := sobolev_nonneg (d*w) F
  by_cases h : BRS.factor κ d 0 ≤ n
  · obtain ⟨q,hq,hq'⟩ := depth h
    obtain ⟨v,hv,he⟩ := dyadic_error hS hs hk hf hI q
    obtain ⟨y,rfl⟩ := frame_rep o hq hv
    refine ⟨y,he.trans ?_⟩
    unfold cost
    rw [mul_assoc (1+(d:ℝ)*2^(κ+1)) (overhead κ d ^ w)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rate hn hw hp (scale_pos q) hq') (by positivity)) hm
  have hu : (n:ℝ) ≤ overhead κ d * 1^d := by
    rw [one_pow,mul_one]
    exact (Nat.cast_le.mpr (le_of_not_ge h)).trans (le_mul_of_one_le_right
      (by positivity) (one_le_pow₀ (by norm_num)))
  have he := rate hn hw hp one_pos hu
  rw [Real.one_rpow] at he
  refine ⟨0,?_⟩
  rw [map_zero,sub_zero]
  apply (hf.bound.trans (norm_le_sobolev hs hI)).trans
  apply le_mul_of_one_le_left hm
  rw [cost,mul_assoc]
  exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) he

/-- Equivalent unit-cube statement for orders that are not
parameterized in advance by a ratio to the dimension. -/
theorem jackson [NeZero d] [NeZero κ] (o : BRS.Order κ d)
    (hS : Sande κ d) (hs : 0 ≤ s) (hk : s ≤ (κ:ℝ)+1)
    (hf : Represents F f) (hI : Integrable (Fourier.energy s F)) (hn : 0 < n) :
    ∃ y : BRS.Coords n,
      ‖f - (brs o).frame n y‖ ≤ cost κ d (s/d) * (n:ℝ)^(-(s/d)) * sobolev s F := by
  have hd : (0:ℝ) < d := Nat.cast_pos.mpr (NeZero.pos _)
  have he : (d:ℝ)*(s/d) = s := mul_div_cancel₀ _ hd.ne'
  simpa only [he] using prefix_error o hS (div_nonneg hs hd.le)
    (he.trans_le hk) hf (he.symm ▸ hI) hn

/-- A restriction of a function in the closed full-space H^s ball.
The witness is its L² spectrum and the norm is the weighted L² norm. -/
def InBall (s M : ℝ) (f : CubeL2 d) :=
  ∃ F : Coeff d, Represents F f ∧ Integrable (Fourier.energy s F) ∧ sobolev s F ≤ M

theorem cube_ball {hp : (d:ℝ) < 2*p} {e : CubeSpace hp} {M : ℝ} (he : ‖e‖ ≤ M)
    (hf : ⇑f =ᵐ[uniformCube d] onCube hp e) : InBall p M f := by
  let F := (Spectrum.raw_sq hp e.val).toLp _
  have hF : Fourier.energy p (⇑F) =ᵐ[volume] Fourier.energy p (Spectrum.raw hp e.val) := by
    filter_upwards [(Spectrum.raw_sq hp e.val).coeFn_toLp] with x hx
    simp only [Fourier.energy,hx,F]
  refine ⟨F,represents_cube hp hf,(Spectrum.energy_integrable hp e.val).congr hF.symm,?_⟩
  have hs : sobolev p F = sobolev p (Spectrum.raw hp e.val) :=
    congrArg Real.sqrt (integral_congr_ae hF)
  rw [hs,sobolev_raw]
  exact he

end AHT.Common.Approximation
