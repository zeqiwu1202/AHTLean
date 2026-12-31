import AHT.Size.StandaloneGamma
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.Moments.MGFAnalytic

/-! Integer chi-square laws as sums of independent one-degree chi-squares.
The density used for the critical values is kept throughout. -/
open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology
noncomputable section
namespace AHT.Size.GammaLaw

theorem mgf_formula {k t : ℝ} (hk : 0 < k) (ht : t < 1/2) :
    mgf id (law √k) t = exp (-(k/2)*log (1-2*t)) := by
  have ha : 0 < k/2 := by positivity
  have hr : 0 < 1-2*t := by linarith
  have hr' : 0 < (1-2*t)/2 := by positivity
  have he : (∫ z, gammaPDFReal (k/2) ((1-2*t)/2) z) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (gammaPDFReal_nonneg ha hr'))
      (measurable_gammaPDFReal _ _).aestronglyMeasurable]
    change (∫⁻ z, gammaPDF (k/2) ((1-2*t)/2) z).toReal = 1
    rw [lintegral_gammaPDF_eq_one ha hr',ENNReal.toReal_one]
  rw [mgf,law,sq_sqrt hk.le,gammaMeasure,integral_withDensity_eq_integral_toReal_smul (f := gammaPDF (k/2) (1/2))
    (by unfold gammaPDF; exact (measurable_gammaPDFReal _ _).ennreal_ofReal)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  trans ∫ z, exp (-(k/2)*log (1-2*t)) * gammaPDFReal (k/2) ((1-2*t)/2) z
  · refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change (gammaPDF (k/2) (1/2) z).toReal • exp (t * id z) = _
    rw [gammaPDF,ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha (by norm_num) _),
      smul_eq_mul,tilt_eq hr,id_eq,mul_right_comm,← exp_add]
    ring_nf
  · rw [integral_const_mul,he,mul_one]

private theorem interior_mgf {μ : Measure ℝ} {k : ℝ}
    (h : ∀ t : ℝ, t < 1/2 → mgf id μ t = exp (-(k/2)*log (1-2*t))) :
    Iio (1/2 : ℝ) ⊆ interior (integrableExpSet id μ) := by
  apply interior_maximal _ isOpen_Iio
  intro t ht
  by_contra hn
  exact (exp_pos _).ne' ((h t ht).symm.trans (integral_undef hn))

private theorem unique {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {k : ℝ} (hμ : ∀ t : ℝ, t < 1/2 → mgf id μ t = exp (-(k/2)*log (1-2*t)))
    (hν : ∀ t : ℝ, t < 1/2 → mgf id ν t = exp (-(k/2)*log (1-2*t))) : μ = ν := by
  let S := {z : ℂ | z.re ∈ Iio (1/2 : ℝ)}
  have hX : AnalyticOnNhd ℂ (complexMGF id μ) S :=
    analyticOnNhd_complexMGF.mono (fun _ hz => interior_mgf hμ hz)
  have hY : AnalyticOnNhd ℂ (complexMGF id ν) S :=
    analyticOnNhd_complexMGF.mono (fun _ hz => interior_mgf hν hz)
  have hh : Set.EqOn (complexMGF id μ) (complexMGF id ν) S := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq hX hY
      ((convex_Iio (1/2 : ℝ)).linear_preimage Complex.reLm).isPreconnected
      (z₀ := 0) (by simp [S]) ?_
    have h_real : ∃ᶠ (x : ℝ) in 𝓝[≠] 0, complexMGF id μ x = complexMGF id ν x := by
      apply Eventually.frequently
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
        with t ht
      rw [complexMGF_ofReal,complexMGF_ofReal,hμ t ht,hν t ht]
    rw [frequently_iff_seq_forall] at h_real ⊢
    obtain ⟨xs, hx, he⟩ := h_real
    refine ⟨fun n => xs n, ?_, he⟩
    rw [tendsto_nhdsWithin_iff] at hx ⊢
    exact ⟨by simpa using Complex.continuous_ofReal.continuousAt.tendsto.comp hx.1,
      by simpa using hx.2⟩
  apply Measure.ext_of_charFun
  funext t
  have he := hh (show (t:ℂ)*Complex.I ∈ S by simp [S])
  simpa only [complexMGF_mul_I aemeasurable_id,Measure.map_id] using he

def unitChi := law √(1:ℝ)

instance : IsProbabilityMeasure unitChi := probability (by positivity : 0 < √(1:ℝ))

def sumLaw (k : ℕ) (μ : Measure ℝ) :=
  (Measure.pi fun _ : Fin k => μ).map (fun z => ∑ i, z i)

theorem sum_chi {k : ℕ} (hk : 0 < k) : sumLaw k unitChi = law √(k:ℝ) := by
  have hkm : 0 < (k:ℝ) := by positivity
  haveI := probability (by positivity : 0 < √(k:ℝ))
  haveI : IsProbabilityMeasure (sumLaw k unitChi) :=
    Measure.isProbabilityMeasure_map (by fun_prop)
  refine unique ?_ (fun _ ht => mgf_formula hkm ht)
  intro t ht
  let X (i : Fin k) (z : Fin k → ℝ) := z i
  have hi : iIndepFun X (Measure.pi fun _ => unitChi) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have he (i : Fin k) : mgf (X i) (Measure.pi fun _ => unitChi) t =
      exp (-(1/2)*log (1-2*t)) := by
    rw [← mgf_id_map (X := X i) (measurable_pi_apply i).aemeasurable,
      show Measure.map (X i) (Measure.pi fun _ => unitChi) = unitChi from (measurePreserving_eval (fun _ => unitChi) i).map_eq]
    exact mgf_formula one_pos ht
  rw [sumLaw,mgf_id_map (by fun_prop),
    show (fun z : Fin k → ℝ => ∑ i, z i) = ∑ i, X i by ext; simp [X],
    hi.mgf_sum (fun _ => by unfold X; fun_prop)]
  simp_rw [he]
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_nat_mul]
  congr 1
  ring

theorem moments :
    Integrable (fun x : ℝ => x^3) unitChi ∧ (∫ x, x ∂unitChi) = 1 ∧
    (∫ x, x^2 ∂unitChi) = 3 := by
  have hi : 0 ∈ interior (integrableExpSet id unitChi) :=
    interior_mgf (k := 1) (fun _ h => mgf_formula one_pos h) (by norm_num)
  refine ⟨integrable_pow_of_mem_interior_integrableExpSet hi 3,?_⟩
  have hd (t : ℝ) (ht : t < 1/2) : HasDerivAt (mgf id unitChi)
      (mgf id unitChi t / (1-2*t)) t := by
    have hn : 1-2*t ≠ 0 := by linarith
    have ha := (((((hasDerivAt_id' t).const_mul 2).const_sub 1).log hn).const_mul (-(1/2))).exp
    have he : mgf id unitChi =ᶠ[𝓝 t] fun x => exp (-(1/2)*log (1-2*x)) :=
      (gt_mem_nhds ht).mono fun _ h => mgf_formula one_pos h
    rw [he.eq_of_nhds]
    convert ha.congr_of_eventuallyEq he using 1
    ring
  have h0 := hd 0 (by norm_num)
  have hu : mgf id unitChi 0 = 1 := by simp [mgf]
  constructor
  · have hx := h0.deriv
    rw [deriv_mgf_zero hi,hu] at hx
    simpa using hx
  · have h2 := h0.div (((hasDerivAt_id' (0:ℝ)).const_mul 2).const_sub 1) (by norm_num)
    have he : deriv (mgf id unitChi) =ᶠ[𝓝 0] fun t => mgf id unitChi t / (1-2*t) :=
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)).mono fun t ht => (hd t ht).deriv
    have h3 := (h2.congr_of_eventuallyEq he).deriv
    rw [hu] at h3
    have hh := iteratedDeriv_mgf_zero hi 2
    rw [iteratedDeriv_succ,iteratedDeriv_one,h3] at hh
    norm_num at hh
    exact hh.symm
