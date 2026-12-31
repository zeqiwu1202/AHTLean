import AHT.Examples.Tangent
import AHT.Examples.Projection

/-! Uniform Sobolev estimates after the change of coordinates at an
endpoint. Constants are independent of the normalized index and sign. -/

open MeasureTheory AHT.LowerBound Real Finset
noncomputable section
namespace AHT.Examples.SingleIndex
open Bump Spectrum FourierSpace

variable {n d : ℕ} {β : Point d} {σ p : ℝ}

theorem first_bound (e : Axes 1 n d) (β : Point d) (hσ : |σ| = 1) (x : Euclidean d) :
    ‖(dual e β σ x).1‖ ≤ d * ‖x‖ := by
  rw [← sqrt_sq (norm_nonneg _),EuclideanSpace.norm_sq_eq,Fin.sum_univ_one,
    sqrt_sq (norm_nonneg _),norm_eq_abs,dual_fst e hσ,abs_neg]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ : Fin d, ‖x‖ := sum_le_sum fun i _ => by
      rw [abs_mul,center_abs β hσ,mul_one,← norm_eq_abs]
      exact PiLp.norm_apply_le x i
    _ = _ := by simp

def factor (n d : ℕ) := 1 + (d:ℝ)^2 + n * (1 + (d:ℝ))^2

theorem factor_pos (n d : ℕ) : 0 < factor n d := by unfold factor; positivity

theorem scaled_bound (e : Axes 1 n d) (hb : UnitOne β) (hσ : |σ| = 1) (x : Euclidean d) :
    1 + ‖(dual e β σ x).1‖^2 + ‖(dual e β σ x).2‖^2 ≤ factor n d * (1 + ‖x‖^2) := by
  have h := first_bound e β hσ x
  have hs : ‖(dual e β σ x).2‖^2 ≤ n * ((1 + (d:ℝ))*‖x‖)^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin n, ((1 + (d:ℝ))*‖x‖)^2 := sum_le_sum fun i _ => by
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [dual_snd,norm_eq_abs,add_mul,one_mul]
        apply (abs_sub _ _).trans
        rw [abs_mul,abs_mul,abs_neg,hσ,one_mul,← norm_eq_abs,← norm_eq_abs]
        have ht : |tail e β i| ≤ 1 :=
          (single_le_sum (f := fun j => |β j|) (fun _ _ => abs_nonneg _)
            (mem_univ (e (.inr i)))).trans hb.le
        exact add_le_add (PiLp.norm_apply_le _ _)
          ((mul_le_of_le_one_right (norm_nonneg _) ht).trans ((PiLp.norm_apply_le _ _).trans h))
      _ = _ := by simp
  apply (add_le_add (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) h 2)) hs).trans
  unfold factor
  nlinarith [sq_nonneg ‖x‖,sq_nonneg (d:ℝ),mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
    (sq_nonneg (1+(d:ℝ)))]

def rotateSpectrum (e : Axes 1 n d) (β : Point d) (σ : ℝ)
    (F : Euclidean d → ℂ) := F ∘ (dual e β σ).symm

theorem dual_energy (e : Axes 1 n d) (hb : UnitOne β) (hσ : |σ| = 1)
    (hp : (d:ℝ) < 2*p) (y : Coeff d) :
    let G := rotateSpectrum e β σ (raw hp y)
    Integrable G (volume.prod volume) ∧ MemLp G 2 (volume.prod volume) ∧
      Integrable (Fourier.joint p G) (volume.prod volume) ∧
      (∫ z, Fourier.joint p G z ∂volume.prod volume) ≤ factor n d ^ p * ‖y‖^2 := by
  intro G
  have hs := dual_volume e β σ
  have he := hs.symm (dual e β σ)
  have hi := (he.integrable_comp_emb (dual e β σ).symm.measurableEmbedding).mpr
    (raw_integrable hp y)
  have hm := (raw_sq hp y).comp_measurePreserving he
  have hpos := factor_pos n d
  have hp' : 0 ≤ p := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have ht (x : Euclidean d) : Fourier.joint p G (dual e β σ x) ≤
      factor n d ^ p * Fourier.energy p (raw hp y) x := by
    simp only [Fourier.joint,Fourier.energy,G,rotateSpectrum,Function.comp_apply,
      MeasurableEquiv.symm_apply_apply,← mul_assoc,← mul_rpow hpos.le (by positivity :
        0 ≤ 1 + ‖x‖^2)]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow (by positivity)
      (scaled_bound e hb hσ x) hp') (sq_nonneg _)
  have hc : Continuous (fun z : Euclidean 1 × Euclidean n =>
      (1 + ‖z.1‖^2 + ‖z.2‖^2)^p) :=
    (show Continuous (fun z : Euclidean 1 × Euclidean n =>
      (1:ℝ) + ‖z.1‖^2 + ‖z.2‖^2) by fun_prop).rpow_const (fun _ => Or.inl (by positivity))
  have hmeas : AEStronglyMeasurable (Fourier.joint p G) (volume.prod volume) :=
    hc.aestronglyMeasurable.mul (hm.aestronglyMeasurable.norm.pow 2)
  have hs' := (energy_integrable hp y).const_mul (factor n d ^ p)
  refine ⟨hi,hm,?_,?_⟩
  · rw [← hs.integrable_comp_emb (dual e β σ).measurableEmbedding]
    apply hs'.mono' (hmeas.comp_quasiMeasurePreserving hs.quasiMeasurePreserving)
    filter_upwards with x
    rw [Function.comp_apply,norm_eq_abs,abs_of_nonneg (by unfold Fourier.joint; positivity)]
    exact ht x
  rw [← hs.integral_comp (dual e β σ).measurableEmbedding,← energy_norm hp y,
    ← integral_const_mul]
  exact integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => by change 0 ≤ Fourier.joint _ _ _; unfold Fourier.joint; positivity)
    hs' (Filter.Eventually.of_forall ht)

end AHT.Examples.SingleIndex
