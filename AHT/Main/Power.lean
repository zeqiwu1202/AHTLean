import AHT.Main.Sieves
import AHT.Main.Adaptive

/-! Theorem 3.2(ii) for the adaptive rule. The proof uses feasibility of
the selected fit only, allowing the regularized criterion as well. -/
noncomputable section
open MeasureTheory Filter Real
open scoped Topology
namespace AHT.NPQIV
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
  {G : RES.Family S (fun p => (law p : Measure Z))} {A : Rule S D}
  {R : Coordinates A G} {H : Classes I} {T : ℕ → Set I} {s : Smoothness}
  {α b : ℝ}

def Feasible (A : Rule S D) (T : ℕ → Set I) :=
  ∀ᶠ n in atTop, ∀ i z, A.fit n i z ∈ restricted S T n i

namespace Sieves
variable (h : Sieves R H T s)

include h in
theorem selected (ht : G.TroppInput) (tails : Size.Tails b) (ha : 0 < α) (ha' : α < 1)
    (L : ℕ → Set P) : (Power.experiment D H law).high L (fun n _ =>
      {z | S.chosen s n ∈ S.slots n (A.singular n z) ∧
        S.critical α n (S.chosen s n) (A.singular n z) ≤ 8 * Adaptive.band n}) := by
  obtain ⟨m,hm⟩ := S.exists_buffer
  intro ε hε
  filter_upwards [G.selected_critical hm ht s h.hw ha ha' tails hε] with n hn
  intro p _
  refine (measureReal_mono (Set.compl_subset_compl.mpr ?_) (measure_ne_top _ _)).trans (hn p)
  intro z hz
  simp only [Set.mem_setOf_eq, R.singular n p]
  exact hz.2

include h in
theorem miss_selected [Nonempty X] (ht : Power.Inputs D G s) (tails : Size.Tails b)
    (ha : 0 < α) (ha' : α < 1) (hm : A.IsTest α)
    (hf : ∀ᶠ n in atTop, ∀ z, ∀ i ∈ S.slots n (A.singular n z),
      A.fit n i z ∈ restricted S T n i) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => (Power.experiment D H law).miss
      (A.test hm n) (L*s.δ n)) atTop (𝓝 0) := by
  let M := Power.experiment D H law
  let Y := h.powerModel
  obtain ⟨m₀,hs⟩ := eventually_atTop.1 (Y.feasible_lower ht)
  have hp : (0:ℝ) < 1/2 := by norm_num
  have hc : (0:ℝ) < 1/16 := by norm_num
  obtain ⟨m,hm',hu,hl,hsep⟩ := Adaptive.choose_constant hp hc 8 (h.C*h.b^(-s.w)) m₀
  refine ⟨m/h.c,div_pos hm' h.hc,?_⟩
  simp_rw [div_mul_eq_mul_div]
  apply M.miss_tendsto _ _ (A.binary hm)
  apply M.high_mono (M.high_inter (h.selected ht.tropp tails ha ha' _) (hs m hu))
  filter_upwards [S.selected_signal s h.hw, Y.selected m, hf,
    Adaptive.band_pos, eventually_gt_atTop 0] with n hg hs' hf' hb hn
  intro p halt z hz
  rw [A.rejects hm]
  let i := S.chosen s n
  let f := A.fit n i z
  have hmem : f ∈ Y.S n p := hf' z i hz.1.1
  have hd := s.positive hn
  have hv := hs' p halt f hmem
  have hw := hz.2 f hmem
  have he : (1/2) * Adaptive.band n ≤ ((n:ℝ) / √(S.dimension s n : ℝ)) * s.δ n^2 := by
    rw [div_mul_eq_mul_div (n:ℝ)]
    exact (mul_le_mul_of_nonneg_left hg.2.2 hp.le).trans hg.1
  have hh : (1/16) * ((n:ℝ) / √(S.dimension s n : ℝ)) * Y.size n p f^2 ≤
      A.statistic i z f := by
    rw [R.statistic_eq p]
    exact (by ring : (1/16) * ((n:ℝ) / √(S.dimension s n : ℝ)) * Y.size n p f^2 =
      1/16 * (n * Y.size n p f^2 / √(S.dimension s n : ℝ))).trans_le hw
  exact ⟨i,hz.1.1,Adaptive.beats_critical hc hb (by positivity) hd.le hl hsep he hv hh hz.1.2⟩

include h in
theorem miss [Nonempty X] (ht : Power.Inputs D G s) (tails : Size.Tails b)
    (ha : 0 < α) (ha' : α < 1) (hm : A.IsTest α) (hf : Feasible A T) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => (Power.experiment D H law).miss
      (A.test hm n) (L*s.δ n)) atTop (𝓝 0) :=
  h.miss_selected ht tails ha ha' hm (hf.mono fun _ hn z i _ => hn i z)

end Sieves
end AHT.NPQIV
