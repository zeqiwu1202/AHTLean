import AHT.Examples.TestFunctions

/-! Weak derivative identities, change of representative and restriction
to smaller open subsets. -/

open MeasureTheory Real
noncomputable section
namespace AHT.Examples.Weak
open Slutsky

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V]
  {μ : Measure V} {D S : Set V} {u : V} {f g a f' g' : V → ℝ}

omit [NormedSpace ℝ V] in
theorem full (hs : tsupport a ⊆ D) :
    (∫ x in D, a x * g x ∂μ) = ∫ x, a x * g x ∂μ := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport (mt (@hs x) hx),zero_mul]

theorem ibp (h : Weak μ D u f g) (hd : ContDiff ℝ 1 a) (hc : HasCompactSupport a)
    (hs : tsupport a ⊆ D) :
    (∫ x, a x * g x ∂μ) = -∫ x, derivative a u x * f x ∂μ := by
  have he := (h a hd hc hs).2.2
  rwa [full hs,full (a := derivative a u) ((tsupport_fderiv_apply_subset ℝ u).trans hs)] at he

theorem mono (h : Weak μ D u f g) (hs : S ⊆ D) : Weak μ S u f g := by
  intro v hd hc hv
  obtain ⟨hi,hj,_⟩ := h v hd hc (hv.trans hs)
  refine ⟨hi.mono_measure (Measure.restrict_mono hs le_rfl),
    hj.mono_measure (Measure.restrict_mono hs le_rfl),?_⟩
  rw [full hv,full (a := derivative v u) ((tsupport_fderiv_apply_subset ℝ u).trans hv)]
  exact ibp h hd hc (hv.trans hs)

theorem congr (h : Weak μ D u f g) (hf : f =ᵐ[μ.restrict D] f')
    (hg : g =ᵐ[μ.restrict D] g') : Weak μ D u f' g' := by
  intro v hd hc hv
  obtain ⟨hi,hj,he⟩ := h v hd hc hv
  have hp : (fun x => v x * g x) =ᵐ[μ.restrict D] (fun x => v x * g' x) :=
    hg.mono fun _ hx => congrArg (_ * ·) hx
  have hq : (fun x => derivative v u x * f x) =ᵐ[μ.restrict D]
      (fun x => derivative v u x * f' x) := hf.mono fun _ hx => congrArg (_ * ·) hx
  exact ⟨hi.congr hp,hj.congr hq,by rwa [← integral_congr_ae hp,← integral_congr_ae hq]⟩

variable [FiniteDimensional ℝ V] [BorelSpace V] [μ.IsAddHaarMeasure]

theorem smooth (hd : ContDiff ℝ 1 f) : Weak μ D u f (derivative f u) := by
  intro v hv hc hs
  refine ⟨((hv.continuous.mul (cont hd u)).integrable_of_hasCompactSupport
    hc.mul_right).integrableOn,((cont hv u |>.mul hd.continuous).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ u).mul_right).integrableOn,?_⟩
  rw [full hs,full (a := derivative v u) ((tsupport_fderiv_apply_subset ℝ u).trans hs)]
  simpa only [mul_comm,neg_neg] using congrArg Neg.neg (compact_ibp μ u hd hv hc).symm

end AHT.Examples.Weak
