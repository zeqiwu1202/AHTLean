import AHT.Size.StandaloneComparison
import AHT.RES.Critical

/-! Lemmas B.8 and B.9 for the deterministic RES endpoints.
The raw chi-square quantile is the generalized inverse of the CDF of
Gamma(J/2, rate 1/2). The band probabilities are for closed events. -/
open MeasureTheory ProbabilityTheory Real Filter Set Asymptotics
open scoped Topology
noncomputable section
namespace AHT.Size

def chiQuantile (a : ℝ) (J : ℕ) :=
  sInf {x : ℝ | 1-a ≤ cdf (gammaMeasure ((J:ℝ)/2) (1/2)) x}

theorem chiQuantile_spec {J : ℕ} (hJ : 0 < J) {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    cdf (gammaMeasure ((J:ℝ)/2) (1/2)) (chiQuantile a J) = 1-a ∧
      (chiQuantile a J - J) / √(J:ℝ) =
        (GammaLaw.canonical (sqrt_pos.mpr (Nat.cast_pos.mpr hJ))).critical a := by
  let s := √(J:ℝ)
  have hs : 0 < s := sqrt_pos.mpr (Nat.cast_pos.mpr hJ)
  have he : s^2 = (J:ℝ) := sq_sqrt (Nat.cast_nonneg J)
  let D := GammaLaw.canonical hs
  let q := s * (s + D.critical a)
  let F := cdf (gammaMeasure ((J:ℝ)/2) (1/2))
  have hq : F q = 1-a := by
    have h := D.quantile a ha ha'
    change 1 - cdf (gammaMeasure (s^2/2) (1/2)) q = a at h
    rw [he] at h
    exact (sub_right_inj.mp (h.trans (sub_sub_cancel 1 a).symm))
  have hp : 0 < (J:ℝ)/2 := by positivity
  have hr : (0:ℝ) < 1/2 := by norm_num
  have hstrict : StrictMonoOn (fun x => F x) (Ioi (0:ℝ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi _) (fun x hx =>
      (GammaLaw.cdf_deriv hp hr hx).continuousAt.continuousWithinAt)
    intro x hx
    have hx' : 0 < x := interior_subset hx
    rw [(GammaLaw.cdf_deriv hp hr hx').deriv]
    exact gammaPDFReal_pos hp hr hx'
  have hmin : IsLeast {x : ℝ | 1-a ≤ F x} q := by
    refine ⟨hq.ge,?_⟩
    intro x hx
    change 1-a ≤ F x at hx
    have hx' : 0 < x := by
      by_contra! hu
      have hz : F x = 0 := by
        unfold F
        rw [cdf_gammaMeasure_eq_integral hp hr,integral_Iic_eq_integral_Iio]
        exact setIntegral_eq_zero_of_forall_eq_zero fun y hy =>
          if_neg (not_le.mpr ((show y < x from hy).trans_le hu))
      linarith
    by_contra! hxq
    exact (hstrict hx' (hx'.trans hxq) hxq).not_ge (hq.trans_le hx)
  have eq : chiQuantile a J = q := hmin.csInf_eq
  rw [eq]
  refine ⟨hq,?_⟩
  change (q - J)/s = D.critical a
  rw [div_eq_iff hs.ne',← he]
  unfold q
  ring

namespace Scan
variable {ι : Type} (S : RES.Scan ι) (m : ℕ) {α : ℝ} {η : ℕ → ℝ}

/-- Lemma B.8. The constant 8 works for the full grid and every law. -/
theorem bonferroni_chisquare_quantile_bound (hα : 0 < α) :
    ∀ᶠ n in atTop, ∀ p,
      (Finset.range (S.plus n p + 1)).sup' (Finset.nonempty_range_iff.mpr (by omega))
        (fun i => (chiQuantile (α / S.plus n p) (S.J n i) - S.J n i) / √(S.J n i : ℝ))
        ≤ 8 * √(log (log (n:ℝ))) := by
  apply RES.uniform_along
  intro p
  have g := reference_growth S 0 p
  filter_upwards [Grid.quantile_bound g hα,
    g.diverges.eventually (eventually_gt_atTop α)] with n hn ht
  have hp : α < (S.plus n (p n):ℝ) := ht
  have hp' := hα.trans hp
  refine Finset.sup'_le _ _ ?_
  intro i hi
  rw [(chiQuantile_spec (S.Jpos n i) (div_pos hα hp') ((div_lt_one hp').mpr hp)).2]
  exact hn i hi

/-- The exact sum of the closed-band probabilities under the
corresponding marginal chi-square laws. -/
def chiBand (n : ℕ) (p : ι) (α η : ℝ) :=
  ∑ i ∈ Finset.range (S.plus n p + 1),
    (gammaMeasure ((S.J n i:ℝ)/2) (1/2)).real
      {z : ℝ | |(z - S.J n i) / √(S.J n i:ℝ) -
        (chiQuantile (α / S.minus m n p) (S.J n i) - S.J n i) / √(S.J n i:ℝ)| ≤ η}

theorem chiBand_eq (p : ℕ → ι) (n : ℕ) (hα : 0 < α) {w : ℝ} (hw : 0 ≤ w)
    (hr : Grid.Ready (reference S m p) n α w) :
    chiBand S m n (p n) α w = (reference S m p).totalBand n α w := by
  have ha : 0 < α / S.minus m n (p n) := div_pos hα hr.minus_pos
  have hb : α / (reference S m p).minus n < 1 := by linarith [hr.small,exp_pos (-1)]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [(chiQuantile_spec (S.Jpos n i) ha hb).2]
  have he := GammaLaw.band_eq (root_pos S n i) (α / S.minus m n (p n)) hw
  rw [GammaLaw.law,sq_sqrt (Nat.cast_nonneg _)] at he
  exact he.symm

/-- Lemma B.9 with the fixed finite constant 2 exp(20). -/
theorem shifted_max_bound (hα : 0 < α) (hp : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη : Tendsto (fun n => η n * scale n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ p, chiBand S m n p α (η n) ≤
      2 * exp 20 * α * (((S.plus n p:ℝ)+1) / S.minus m n p) * (η n * scale n) := by
  apply RES.uniform_along
  intro p
  filter_upwards [hp,Grid.ready (reference_growth S m p) (buffer S m p) hα hη] with n hn hr
  rw [chiBand_eq S m p n hα hn hr]
  exact Grid.band_sum hr hα hn

private theorem uniform_zero {f : ℕ → ι → ℝ}
    (hn : ∀ᶠ n in atTop, ∀ p, 0 ≤ f n p)
    (h : ∀ p : ℕ → ι, Tendsto (fun n => f n (p n)) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ p, f n p) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · filter_upwards [hn] with n hu using ha.trans_le (Real.iSup_nonneg hu)
  obtain ⟨c,hc,hcb⟩ := exists_between hb
  have hu : ∀ᶠ n in atTop, ∀ p, f n p < c :=
    RES.uniform_along fun p => (h p).eventually (gt_mem_nhds hc)
  filter_upwards [hu] with n hu' using (Real.iSup_le (fun p => (hu' p).le) hc.le).trans_lt hcb

theorem shifted_max_limit (hα : 0 < α) (hp : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη : Tendsto (fun n => η n * scale n) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ p, chiBand S m n p α (η n)) atTop (𝓝 0) := by
  apply uniform_zero (.of_forall fun n p => Finset.sum_nonneg fun _ _ => measureReal_nonneg)
  intro p
  have g := reference_growth S m p
  have b := buffer S m p
  refine (Grid.anti_concentration g b hα hp hη).congr' ?_
  filter_upwards [hp,Grid.ready g b hα hη] with n hn hr using (chiBand_eq S m p n hα hn hr).symm

theorem shifted_max_bound_limit (hα : 0 < α) (hp : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη : Tendsto (fun n => η n * scale n) atTop (𝓝 0)) :
    Tendsto (fun n => ⨆ p, 2 * exp 20 * α * (((S.plus n p:ℝ)+1) / S.minus m n p) *
      (η n * scale n)) atTop (𝓝 0) := by
  apply uniform_zero
  · filter_upwards [hp] with n hn
    intro p
    unfold scale
    positivity
  intro p
  have hr := Grid.ratio_one (reference_growth S m p) (buffer S m p)
  have h := ((tendsto_const_nhds (x := 2 * exp 20 * α)).mul hr).mul hη
  rw [mul_zero] at h
  exact h

/-- Lemma B.9. Uniformity includes the vanishing upper bound itself.
For each fixed buffer width the required endpoint ratio follows from RES. -/
theorem augmented_bonferroni_shifted_max_anti (hα : 0 < α)
    (hp : ∀ᶠ n in atTop, 0 ≤ η n)
    (hη : η =o[atTop] (fun n => (√(log (log (n:ℝ))))⁻¹)) :
    (∀ᶠ n in atTop, ∀ p, chiBand S m n p α (η n) ≤
      2 * exp 20 * α * (((S.plus n p:ℝ)+1) / S.minus m n p) * (η n * √(log (log (n:ℝ))))) ∧
    Tendsto (fun n => ⨆ p, chiBand S m n p α (η n)) atTop (𝓝 0) ∧
    Tendsto (fun n => ⨆ p, 2 * exp 20 * α * (((S.plus n p:ℝ)+1) / S.minus m n p) *
      (η n * √(log (log (n:ℝ))))) atTop (𝓝 0) := by
  have hz : Tendsto (fun n => η n * scale n) atTop (𝓝 0) := by
    simpa only [div_inv_eq_mul,scale] using hη.tendsto_div_nhds_zero
  exact ⟨shifted_max_bound S m hα hp hz,shifted_max_limit S m hα hp hz,
    shifted_max_bound_limit S m hα hp hz⟩

end Scan
end AHT.Size
