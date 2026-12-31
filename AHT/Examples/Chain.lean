import AHT.Examples.ChainLimit

/-! Chain rule for the weak directional derivative of the exponential,
proved by interior mollification and two dominated limits. -/

open MeasureTheory Metric Real Filter Topology
noncomputable section
namespace AHT.Examples.Weak
open Slutsky

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure V} [μ.IsAddHaarMeasure] {D : Set V} {u : V}
  {f g a : V → ℝ} {B : ℝ}

theorem chain_test (ho : IsOpen D) (hf : Continuous f) (hb : ∀ x, |f x| ≤ B)
    (hg : Integrable g μ) (hw : Weak μ D u f g)
    (ha : ContDiff ℝ 1 a) (hc : HasCompactSupport a) (hs : tsupport a ⊆ D) :
    (∫ x, a x * exp (f x) * g x ∂μ) = -∫ x, derivative a u x * exp (f x) ∂μ := by
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous ha.continuous
  obtain ⟨δ,hδ,ht⟩ := (show IsCompact (tsupport a) from hc).exists_cthickening_subset_open ho hs
  have ha' := (cont ha u).integrable_of_hasCompactSupport (μ := μ) (hc.fderiv_apply ℝ u)
  apply tendsto_nhds_unique_of_eventuallyEq (paired_limit hf hb ha.continuous hM hg)
    (direct_limit hf hb ha').neg
  filter_upwards [(shrinks (V := V)).eventually (gt_mem_nhds hδ)] with n hn
  let b := kernel V n
  let F := mollify μ b f
  have hF : ContDiff ℝ 1 F := regular b hf
  have hT : Continuous (fun x => a x * exp (F x)) := ha.continuous.mul hF.continuous.rexp
  change (∫ x, mollify μ b (fun y => a y * exp (F y)) x * g x ∂μ) =
    -∫ x, derivative a u x * exp (F x) ∂μ
  rw [← dual b hT (test_bound μ hb hM n) hg]
  have hw' : Weak μ D u (fun x => exp (F x)) (derivative (fun x => exp (F x)) u) :=
    smooth hF.exp
  rw [← ibp hw' ha hc hs]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport a
  · have hsub : closedBall x b.rOut ⊆ D := fun y hy =>
      ht (mem_cthickening_of_dist_le y x δ _ hx ((mem_closedBall.mp hy).trans hn.le))
    have he : derivative F u x = mollify μ b g x := mollify_derivative b hf hw hsub
    have hder : derivative (fun x => exp (F x)) u x = exp (F x) * derivative F u x := by
      unfold derivative
      rw [((hF.differentiable one_ne_zero x).hasFDerivAt.exp).fderiv]
      rfl
    rw [hder,he,mul_assoc]
  simp [image_eq_zero_of_notMem_tsupport hx]

theorem chain (ho : IsOpen D) (hf : Continuous f) (hb : ∀ x, |f x| ≤ B)
    (hg : Integrable g μ) (hw : Weak μ D u f g) :
    Weak μ D u (fun x => exp (f x)) (fun x => exp (f x) * g x) := by
  intro a ha hc hs
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous ha.continuous
  have hi := hg.bdd_mul (ha.continuous.mul hf.rexp).aestronglyMeasurable
    (c := M * exp B) (Eventually.of_forall fun x => by
      rw [Pi.mul_apply,norm_mul,norm_eq_abs (exp _),abs_of_pos (exp_pos _)]
      exact mul_le_mul (hM _) (exp_le_exp.mpr ((le_abs_self _).trans (hb _)))
        (exp_pos _).le ((norm_nonneg _).trans (hM x)))
  have hj := (cont ha u |>.mul hf.rexp).integrable_of_hasCompactSupport (μ := μ)
    (hc.fderiv_apply ℝ u).mul_right
  refine ⟨by simpa only [Pi.mul_apply,mul_assoc] using hi.integrableOn (s := D),hj.integrableOn,?_⟩
  rw [full hs,full (a := derivative a u) ((tsupport_fderiv_apply_subset ℝ u).trans hs)]
  simpa only [mul_assoc] using chain_test ho hf hb hg hw ha hc hs

theorem chain_eqOn (ho : IsOpen D) {F : V → ℝ} (he : Set.EqOn f F D)
    (hf : Continuous F) (hb : ∀ x, |F x| ≤ B)
    (hg : IntegrableOn g D μ) (hw : Weak μ D u f g) :
    Weak μ D u (fun x => exp (f x)) (fun x => exp (f x) * g x) := by
  have h1 : f =ᵐ[μ.restrict D] F := (ae_restrict_mem ho.measurableSet).mono fun _ hx => he hx
  have h2 : g =ᵐ[μ.restrict D] D.indicator g :=
    (ae_restrict_mem ho.measurableSet).mono fun _ hx => (Set.indicator_of_mem hx _).symm
  apply (chain ho hf hb (hg.integrable_indicator ho.measurableSet) (congr hw h1 h2)).congr
  · exact h1.symm.mono fun _ hx => congrArg exp hx
  filter_upwards [h1,h2] with x hx hy
  rw [← hx,← hy]

end AHT.Examples.Weak
