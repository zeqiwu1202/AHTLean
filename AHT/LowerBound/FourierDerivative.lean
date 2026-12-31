import AHT.LowerBound.Blocks
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
/-! Plancherel and directional Fourier multipliers on Euclidean space,
with explicit transport to the coordinate norm used by the profiles. -/
open MeasureTheory Finset FourierTransform SchwartzMap
open scoped ContDiff Real
open LineDeriv
noncomputable section
namespace AHT.LowerBound.Bump

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ} {f : Point d → ℝ}

def coordinates (d : ℕ) : Euclidean d ≃L[ℝ] Point d :=
  PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)

def toSchwartz (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    𝓢(Euclidean d, ℂ) :=
  ((hc.comp_homeomorph (coordinates d).toHomeomorph).comp_left
    (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (hf.comp (coordinates d).contDiff))

def spectral (f : Point d → ℝ) (x : Euclidean d) :=
  ‖𝓕 (fun t : Euclidean d => (f t.ofLp : ℂ)) x‖ ^ 2

theorem spectral_eq (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : Euclidean d) :
    spectral f x = ‖𝓕 (toSchwartz hf hc) x‖ ^ 2 := rfl

theorem squared_integrable (g : 𝓢(Euclidean d, ℂ)) :
    Integrable (fun x => ‖g x‖^2) volume := (g.memLp 2).integrable_norm_pow (by norm_num)

theorem spectral_integrable (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (spectral f) volume := squared_integrable (𝓕 (toSchwartz hf hc))

theorem coord_integral_eq (g : Point d → ℝ) : (∫ x : Euclidean d, g x.ofLp) = ∫ x, g x :=
  (PiLp.volume_preserving_ofLp (Fin d)).integral_comp
    (coordinates d).toHomeomorph.measurableEmbedding g

theorem spectral_integral (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∫ x, spectral f x = energy 0 f := by
  change (∫ x, ‖𝓕 (toSchwartz hf hc) x‖ ^ 2) = _
  rw [SchwartzMap.integral_norm_sq_fourier,energy,← coord_integral_eq]
  change (∫ x : Euclidean d, ‖(f x.ofLp : ℂ)‖ ^ 2) = _
  simp only [derivativeSize,norm_iteratedFDeriv_zero,Complex.norm_real]

def basis (i : Fin d) : Euclidean d := EuclideanSpace.single i 1

theorem direction_bound (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (k : ℕ) (i : Fin d) (x : Euclidean d) :
    ‖∂^{fun _ : Fin k => basis i} (toSchwartz hf hc) x‖ ≤ derivativeSize k f x.ofLp := by
  rw [iteratedLineDerivOp_eq_iteratedFDeriv]
  let L := (coordinates d).toContinuousLinearMap
  have h := contDiff_infty.mp hf k
  change ‖iteratedFDeriv ℝ k (Complex.ofRealCLM ∘ (f ∘ L)) x (fun _ => basis i)‖ ≤ _
  rw [Complex.ofRealCLM.iteratedFDeriv_comp_left (h.comp L.contDiff).contDiffAt le_rfl]
  change ‖((iteratedFDeriv ℝ k (f ∘ L) x (fun _ => basis i)) : ℂ)‖ ≤ _
  rw [L.iteratedFDeriv_comp_right h _ le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hv : ‖L (basis i)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    refine (PiLp.norm_apply_le (basis i) j).trans ?_
    simp [basis]
  rw [Complex.norm_real]
  exact ((iteratedFDeriv ℝ k f (L x)).le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hv)))

theorem frequency (g : 𝓢(Euclidean d, ℂ)) (i : Fin d) (x : Euclidean d) :
    ‖𝓕 (∂_{basis i} g) x‖ = 2 * π * ‖x.ofLp i‖ * ‖𝓕 g x‖ := by
  have h : (inner ℝ · (basis i)).HasTemperateGrowth :=
    ((innerSL ℝ).flip (basis i)).hasTemperateGrowth
  rw [fourier_lineDerivOp_eq,SchwartzMap.smul_apply,smulLeftCLM_apply h,norm_smul,
    norm_smul,basis,EuclideanSpace.inner_single_right]
  simp [Real.pi_pos.le,mul_assoc]

theorem frequency_power (g : 𝓢(Euclidean d, ℂ)) (i : Fin d) (k : ℕ) (x : Euclidean d) :
    ‖𝓕 (∂^{fun _ : Fin k => basis i} g) x‖ =
      (2 * π * ‖x.ofLp i‖)^k * ‖𝓕 g x‖ := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [iteratedLineDerivOp_succ_left,frequency]
    change 2 * π * ‖x.ofLp i‖ * ‖𝓕 (∂^{fun _ : Fin n => basis i} g) x‖ = _
    rw [ih,pow_succ]
    ring

def directional (g : 𝓢(Euclidean d, ℂ)) (k : ℕ) (i : Fin d) (x : Euclidean d) :=
  ‖𝓕 (∂^{fun _ : Fin k => basis i} g) x‖^2

theorem directional_integrable (g : 𝓢(Euclidean d, ℂ)) (k : ℕ) (i : Fin d) :
    Integrable (directional g k i) volume :=
  squared_integrable (𝓕 (∂^{fun _ : Fin k => basis i} g))

theorem direction_energy (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (k : ℕ) (i : Fin d) :
    ∫ x, directional (toSchwartz hf hc) k i x ≤ energy k f := by
  let g := ∂^{fun _ : Fin k => basis i} (toSchwartz hf hc)
  change (∫ x, ‖𝓕 g x‖^2) ≤ _
  rw [SchwartzMap.integral_norm_sq_fourier,energy,← coord_integral_eq]
  refine integral_mono (squared_integrable g) ?_ (fun x => pow_le_pow_left₀ (norm_nonneg _)
    (direction_bound hf hc k i x) _)
  exact (PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_of_integrable
    (derivative_integrable hf hc k)

end AHT.LowerBound.Bump
