import AHT.Examples.Shape
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Constructing normalized compactly supported directions -/

open MeasureTheory Real
open scoped ContDiff
noncomputable section
namespace AHT.Examples

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
  {D : Set V}

theorem bump (ho : IsOpen D) (hne : D.Nonempty) (n : ℕ∞) :
    ∃ v : V → ℝ, ContDiff ℝ n v ∧ HasCompactSupport v ∧ tsupport v ⊆ D ∧
      (∀ x, 0 ≤ v x) ∧ (∫ x in D, v x ∂μ) = 1 := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨f,hs,hc,hd,hr,hv⟩ := exists_contDiff_tsupport_subset (n := n) (ho.mem_nhds hx)
  have hn (y : V) : 0 ≤ f y := (hr (Set.mem_range_self y)).1
  let N := ∫ y in D, f y ∂μ
  have hN : 0 < N := by
    rw [show N = ∫ y, f y ∂μ from setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => image_eq_zero_of_notMem_tsupport (mt (@hs y) hy))]
    exact hd.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hc hn
      (hv.trans_ne one_ne_zero)
  refine ⟨fun y => f y / N,hd.div_const _,hc.comp_left (g := fun t => t / N) (by simp),
    ?_,fun y => div_nonneg (hn y) hN.le, ?_⟩
  · have he : (fun y => f y / N) = fun y => f y * N⁻¹ := funext fun _ => div_eq_mul_inv _ _
    rw [he]
    exact tsupport_mul_subset_left.trans hs
  rw [integral_div]
  exact div_self hN.ne'

open Slutsky

theorem centered (ho : IsOpen D) (hne : D.Nonempty) {l : V →L[ℝ] ℝ} {u : V}
    (hu : l u = 1) :
    ∃ v : V → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ D ∧
      (∫ x in D, v x ∂μ) = 0 ∧ 0 < ∫ x in D, |v x| ∂μ := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨f,hs,hc,hd,hr,hv⟩ := exists_contDiff_tsupport_subset (n := ⊤) (ho.mem_nhds hx)
  have hn (y : V) : 0 ≤ f y := (hr (Set.mem_range_self y)).1
  have hd2 : ContDiff ℝ 2 f := hd.of_le (WithTop.coe_le_coe.mpr (show (2:ℕ∞) ≤ ⊤ from le_top))
  obtain ⟨⟨y,hy⟩,_⟩ := Shape.derivatives_nonzero μ l hu hu hc hd2 hn
    ⟨x,hv.trans_ne one_ne_zero⟩
  have hs' : tsupport (derivative f u) ⊆ D :=
    (tsupport_fderiv_apply_subset ℝ u).trans hs
  have hd' : ContDiff ℝ ∞ (derivative f u) :=
    (hd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hc' : HasCompactSupport (derivative f u) := hc.fderiv_apply ℝ u
  have hz (z : V) (hz : z ∉ D) : derivative f u z = 0 :=
    image_eq_zero_of_notMem_tsupport (mt (@hs' z) hz)
  refine ⟨derivative f u,hd',hc',hs',?_,?_⟩
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    exact integral_derivative μ (hd2.of_le (by norm_num)) hc u
  · rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z h => by simp [hz z h])]
    exact hd'.continuous.abs.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hc'.comp_left (g := (|·|)) (by simp)) (fun _ => abs_nonneg _) (abs_ne_zero.mpr hy)

theorem slutsky_direction (ho : IsOpen D) (hne : D.Nonempty)
    {l : V →L[ℝ] ℝ} {u : V} (hl : l u = -1) (w : V) (K : ℝ) :
    ∃ v : V → ℝ, ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ D ∧
      (∀ x, 0 ≤ v x) ∧ (∫ x in D, v x ∂μ) = 1 ∧
      ∃ c : ℝ, 0 < c ∧ ∀ {φ h a b : V → ℝ} {δ : ℝ},
        Integrable φ (μ.restrict D) → (∀ᵐ x ∂μ.restrict D, φ x ≤ K) →
        Weak μ D u φ a →
        Weak μ D w (fun x => exp (φ x)) (fun x => exp (φ x) * b x) →
        (∀ᵐ x ∂μ.restrict D, a x + exp (φ x - l x) * b x ≤ 0) →
        (∀ᵐ x ∂μ.restrict D, h x = 0) → 0 < δ → δ ≤ 1 →
        c * δ ≤ distance (μ.restrict D) φ h v δ := by
  obtain ⟨v,hv,hc,hs,hn,h⟩ := bump μ ho hne ⊤
  have h1 : ContDiff ℝ 1 v := hv.of_le (by exact_mod_cast (show (1:ℕ∞) ≤ ⊤ from le_top))
  exact ⟨v,hv,hc,hs,hn,h,Slutsky.separation h1 hc hs hn h hl w K⟩

end AHT.Examples
