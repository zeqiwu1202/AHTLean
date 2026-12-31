import AHT.RES.SelectedRates
import AHT.RES.MatrixEvent
import AHT.Size.ScanBridge

/-! The critical value for the selected pair. No independence between
the choice of the upper endpoint and the observations is used. -/
noncomputable section
open Filter Real MeasureTheory
namespace AHT.RES

theorem uniform_along {P : Type*} {A : ℕ → P → Prop}
    (h : ∀ p : ℕ → P, ∀ᶠ n in atTop, A n (p n)) :
    ∀ᶠ n in atTop, ∀ p, A n p := by
  classical
  rcases isEmpty_or_nonempty P with he | hp
  · exact Eventually.of_forall fun _ p => isEmptyElim p
  obtain ⟨p₀⟩ := hp
  let f (n : ℕ) : P := if hn : ∃ p, ¬A n p then Classical.choose hn else p₀
  filter_upwards [h f] with n hn
  intro p
  by_contra hx
  have hi : ∃ p, ¬A n p := ⟨p,hx⟩
  exact (Classical.choose_spec hi) (by simpa only [f,dif_pos hi] using hn)

namespace Scan
variable {P : Type*} (S : Scan P)

def critical (α : ℝ) (n i : ℕ) (f : ℕ → ℝ) :=
  (Size.GammaLaw.canonical (Size.Scan.root_pos S n i)).critical
    (α / (S.slots n f).card)

theorem critical_upper {α C : ℝ} (hα : 0 < α) (hα' : α < 1) (tails : Size.Tails C) :
    ∀ᶠ n in atTop, ∀ p f, (S.slots n f).card ≤ S.plus n p →
      ∀ i ∈ S.slots n f, i ≤ S.plus n p → S.critical α n i f ≤ 8*Size.scale n := by
  apply uniform_along
  intro p
  have hg := Size.Scan.growth S 1 p tails
  filter_upwards [Size.Grid.quantile_bound hg hα] with n h
  intro f hk i hi hidx
  have hm : 1 ≤ ((S.slots n f).card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨i,hi⟩)
  have hc : ((S.slots n f).card : ℝ) ≤ S.plus n (p n) := by exact_mod_cast hk
  have ht := h i (Size.Grid.mem_slots.mpr hidx)
  have hp : 0 < ((S.slots n f).card : ℝ) := by linarith
  have ha := div_pos hα (hp.trans_le hc)
  have hb : α / (S.slots n f).card < 1 := (div_lt_iff₀ hp).mpr (by linarith)
  exact ((Size.GammaLaw.canonical (Size.Scan.root_pos S n i)).critical_antitone
    ha hb (div_le_div_of_nonneg_left hα.le hp hc)).trans ht

end Scan
namespace Family
variable {P Z : Type*} [MeasurableSpace Z] {S : Scan P} {μ : P → Measure Z}
    [∀ p, IsProbabilityMeasure (μ p)] (G : Family S μ)

theorem selected_critical {b : ℕ} (hb : S.Adequate b) (ht : G.TroppInput)
    (s : Smoothness) (hw : 3/4 + S.a < s.w) {α C : ℝ}
    (hα : 0 < α) (hα' : α < 1) (tails : Size.Tails C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, (Empirical.iid (μ p) n).real
      {z | G.MatrixEvent b n p z ∧ S.chosen s n ∈ S.slots n (G.observed n p z) ∧
        S.critical α n (S.chosen s n) (G.observed n p z) ≤ 8*Size.scale n}ᶜ ≤ ε := by
  filter_upwards [G.augmented_matrix_res_projector ht hb ε hε, S.selection_of_law s b hw,
    S.critical_upper hα hα' tails] with n hm hs hc
  intro p
  refine (measureReal_mono (Set.compl_subset_compl.mpr ?_) (measure_ne_top _ _)).trans (hm p)
  intro z hz
  have he := hs.selected (MatrixEvent.scan hz)
  exact ⟨hz,he.1,hc p _ he.2 _ he.1
    ((hs.lower_grid p).le.trans (hz.scan.lo.trans hz.scan.hi))⟩

end Family
end AHT.RES
