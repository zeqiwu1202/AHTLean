import AHT.Applications.Design.Window

/-! Two sufficient criteria for classifying Zhu's designs. The null
criterion constructs a possibly discontinuous monotone alternative to f.
The rejection criterion only needs the equation for almost every w. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design

namespace Zhu
open intervalIntegral
variable {f h : ℝ → ℝ} {a b : ℝ}

def matchMean (f : ℝ → ℝ) (x : ℝ) :=
  window f 0 / 2 + if x ≤ 1 then 0 else contrast f (x-1)

theorem match_mono (ho : MonotoneOn (contrast f) (Icc 0 1)) (hp : 0 ≤ contrast f 0) :
    MonotoneOn (matchMean f) (Icc (-1) 2) := by
  intro x hx y hy hxy
  have hu (z : ℝ) (hz : 1 < z) (hh : z ≤ 2) : z-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
  unfold matchMean
  apply add_le_add_right
  split_ifs with h h'
  · exact le_rfl
  · exact hp.trans (ho (by simp) (hu y (by linarith) hy.2) (by linarith))
  · linarith
  · exact ho (hu x (lt_of_not_ge h) hx.2) (hu y (by linarith) hy.2) (by linarith)

theorem match_window (hf : Continuous f) (hm : MonotoneOn (matchMean f) (Icc (-1) 2))
    (ha : a ∈ Icc (0:ℝ) 1) : window (matchMean f) a = window f a := by
  have hl : IntervalIntegrable (matchMean f) volume (a-1) 1 := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le (by linarith [ha.2] : a-1 ≤ 1)]
    exact hm.mono (Icc_subset_Icc (by linarith [ha.1]) (by norm_num))
  have hr : IntervalIntegrable (matchMean f) volume 1 (a+1) := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le (by linarith [ha.1] : 1 ≤ a+1)]
    exact hm.mono (Icc_subset_Icc (by norm_num) (by linarith [ha.2]))
  have he : (∫ x in a-1..1, matchMean f x) = ∫ _ in a-1..1, window f 0/2 := by
    apply integral_congr
    rw [uIcc_of_le (by linarith [ha.2] : a-1 ≤ 1)]
    exact fun x hx => by simp [matchMean,hx.2]
  have hh : (∫ x in 1..a+1, matchMean f x) =
      ∫ x in 1..a+1, window f 0/2 + contrast f (x-1) := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le (by linarith [ha.1] : 1 ≤ a+1)]
    exact .of_forall fun x hx => by simp [matchMean,not_le.mpr hx.1]
  have hc : Continuous (fun x => contrast f (x-1)) := by unfold contrast; fun_prop
  rw [window,← integral_add_adjacent_intervals hl hr,he,hh,
    intervalIntegral.integral_add intervalIntegral.intervalIntegrable_const (hc.intervalIntegrable _ _),integral_comp_sub_right,
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,sub_self,add_sub_cancel_right,
    ← increment hf]
  ring

theorem null_of_increasing (hf : Continuous f) (ho : MonotoneOn (contrast f) (Icc 0 1))
    (hp : 0 ≤ contrast f 0) : null f := by
  have hm := match_mono ho hp
  refine ⟨matchMean f,hm,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc] with w hw
  rw [mean_eq hf hm hw,match_window hf hm hw,sub_self,zero_div]

theorem some_solution (h : ∀ᵐ w ∂volume.restrict (Icc (0:ℝ) 1), f w = 0)
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) : ∃ w ∈ Ioo a b, f w = 0 := by
  by_contra! hh
  have he := (ae_restrict_iff' measurableSet_Icc).mp h
  have hn := ae_iff.mp he
  have hs : Ioo a b ⊆ {w | ¬ (w ∈ Icc (0:ℝ) 1 → f w = 0)} :=
    fun w hw hw' => hh w hw (hw' ⟨ha.trans hw.1.le,hw.2.le.trans hb⟩)
  exact (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hab)).ne'
    (measure_mono_null hs hn)

theorem alternative (hf : Continuous f) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (h : ∀ w ∈ Icc a b, contrast f w < 0) : ¬ null f := by
  rintro ⟨g,hg,he⟩
  obtain ⟨x,hx,h₁⟩ := some_solution he ha (show (a+b)/2 ≤ 1 by linarith) (by linarith)
  obtain ⟨y,hy,h₂⟩ := some_solution he (show 0 ≤ (a+b)/2 by linarith) hb (by linarith)
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hy' : y ∈ Icc (0:ℝ) 1 := ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hxy := hx.2.trans hy.1
  rw [mean_eq hf hg hx'] at h₁
  rw [mean_eq hf hg hy'] at h₂
  have hn : 0 < ∫ t in x..y, -(contrast f t) := by
    have hn (t : ℝ) (ht : t ∈ Icc x y) := neg_pos.mpr
      (h t ⟨hx.1.le.trans ht.1,ht.2.trans hy.2.le⟩)
    exact integral_pos hxy (by unfold contrast; fun_prop) (fun t ht =>
      (hn t (Ioc_subset_Icc_self ht)).le) ⟨x,left_mem_Icc.mpr hxy.le,hn x (left_mem_Icc.mpr hxy.le)⟩
  rw [intervalIntegral.integral_neg,← increment hf] at hn
  linarith [window_mono hg hx' hy' hxy.le]

end Zhu
end AHT.Applications.Design
