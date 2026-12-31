import AHT.Raw.Regular

/-! The Step 1 convention for singular sample Grams. The regular event
covers the entire deterministic upper grid, including the dimension
which stops the scan. -/
noncomputable section
open MeasureTheory Filter Topology
namespace AHT.Raw
open Covariance RES NPQIV

namespace Ridge
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (T : F →L[ℝ] F) (ε : ℝ)

open Classical in
def adjustWith := if Function.Injective T then T else T + ε • (1 : F →L[ℝ] F)

theorem unchanged_with (h : Function.Injective T) : adjustWith T ε = T := if_pos h

theorem regular_with (h : T.IsPositive) (he : 0 < ε) :
    Function.Injective (adjustWith T ε) := by
  unfold adjustWith
  split
  · assumption
  · exact shifted_injective T ε h he

theorem implemented : adjustWith T amount = adjust T := rfl

end Ridge

variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
  {U : System S X W} {A B : Rule S D} {α : ℝ} {H : Classes I} {s : Smoothness}

/-- The event is simultaneous in the adjustment size. The retained
matrix is the leading block of the full instrument Gram used by the rule. -/
def RegularWindow (U : System S X W) (D : Design I X W Z) (n : ℕ) (p : P) (z : Fin n → Z) :=
  S.cutoff n (fun i => (U.slot D n i).singular z) ≤ S.plus n p ∧
  ∀ i ≤ S.plus n p,
    let d := U.slot D n i
    Regular d z ∧ ∀ ε : ℝ, 0 < ε →
      Ridge.adjustWith (empirical d.X d.X z) ε = empirical d.X d.X z ∧
      Ridge.adjustWith (empirical d.Y d.Y z) ε = empirical d.Y d.Y z ∧
      block d.ι (Ridge.adjustWith (empirical d.Y d.Y z) ε) = empirical d.W d.W z

namespace RegularWindow
variable {n : ℕ} {p : P} {z : Fin n → Z}

theorem cutoff {f g : ℕ → ℝ} (h : S.cutoff n f ≤ S.plus n p)
    (he : ∀ i ≤ S.plus n p, f i = g i) : S.cutoff n f = S.cutoff n g := by
  classical
  have hb : S.plus n p ≤ S.bar n := by
    unfold Scan.plus
    split
    · exact (Nat.find_spec ‹∃ i, S.cross n p i›).1
    · exact le_rfl
  have hf : ∃ i, S.eligible n f i := by
    by_contra hn
    rw [Scan.cutoff,dif_neg hn] at h
    exact Nat.not_succ_le_self _ (h.trans hb)
  rw [Scan.cutoff,dif_pos hf] at h
  have hg : S.eligible n g (Nat.find hf) := by
    have hx := Nat.find_spec hf
    exact ⟨hx.1,hx.2.1,(he _ h).symm.trans_le hx.2.2⟩
  have hex : ∃ i, S.eligible n g i := ⟨_,hg⟩
  have hl := Nat.find_min' hex hg
  rw [Scan.cutoff,dif_pos hf,Scan.cutoff,dif_pos hex]
  refine le_antisymm (Nat.find_min' hf ?_) hl
  have hy := Nat.find_spec hex
  exact ⟨hy.1,hy.2.1,(he _ (hl.trans h)).trans_le hy.2.2⟩

/-- Agreement of singular values through the trigger fixes the selected
set and all critical values. Only selected statistics enter rejection. -/
theorem rejection_iff (hz : RegularWindow U D n p z) (α : ℝ)
    (ha : ∀ i, Regular (U.slot D n i) z →
      A.singular n z i = (U.slot D n i).singular z)
    (hb : ∀ i, Regular (U.slot D n i) z →
      B.singular n z i = (U.slot D n i).singular z)
    (hs : ∀ i ∈ S.slots n (A.singular n z), Regular (U.slot D n i) z →
      A.statistic i z (A.fit n i z) = B.statistic i z (B.fit n i z)) :
    z ∈ A.rejection α n ↔ z ∈ B.rejection α n := by
  have ea := cutoff hz.1 (g := A.singular n z) (fun i hi => (ha _ (hz.2 i hi).1).symm)
  have eb := cutoff hz.1 (g := B.singular n z) (fun i hi => (hb _ (hz.2 i hi).1).symm)
  have eq : S.slots n (A.singular n z) = S.slots n (B.singular n z) := by
    rw [Scan.slots,Scan.slots,← ea,← eb]
  have hr (i : ℕ) (hi : i ∈ S.slots n (A.singular n z)) : Regular (U.slot D n i) z := by
    have hl := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    rw [← ea] at hl
    exact (hz.2 i (hl.le.trans hz.1)).1
  simp only [Rule.rejection,Set.mem_setOf_eq,Scan.critical,← eq]
  constructor
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,(hs i hi (hr i hi)) ▸ h⟩
  · rintro ⟨i,hi,h⟩
    exact ⟨i,hi,(hs i hi (hr i hi)).symm ▸ h⟩

end RegularWindow

namespace PopulationData
variable (G : PopulationData U D law) (Q : U.Selection D)

theorem adjustment_uniform (ht : (G.family Q).TroppInput) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, (Empirical.iid (law p) n).real
      {z | RegularWindow U D n p z}ᶜ ≤ ε := by
  obtain ⟨b,hb⟩ := S.exists_buffer
  filter_upwards [S.small G.pos,(G.family Q).augmented_matrix_res_projector ht hb ε he]
    with n hs hm
  intro p
  refine le_trans (measureReal_mono (Set.compl_subset_compl.mpr ?_)) (hm p)
  intro z hz
  have eq : (fun i => (U.slot D n i).singular z) = (G.family Q).observed n p z := by
    funext i
    exact congrArg Spectral.minStretch ((G.pair n p i).sample_eq (Q n i) z).symm
  refine ⟨by rw [eq]; exact hz.scan.hi,?_⟩
  intro i hi
  have hr := G.regular Q (hs p i hi) (hz.primitive i hi)
  refine ⟨hr,fun t _ => ?_⟩
  let d := U.slot D n i
  have hk := Ridge.unchanged_with _ t hr.2.1
  exact ⟨Ridge.unchanged_with _ t hr.1,hk,
    (congrArg (block d.ι) hk).trans (empirical_first d.ι d.Y z).symm⟩

/-- The worst change in rejection probability is bounded by the probability
that the regular event fails. -/
theorem adjustment_difference (ht : (G.family Q).TroppInput)
    (ha : A.IsTest α) (hb : B.IsTest α)
    (heq : ∀ n p z, RegularWindow U D n p z → (z ∈ A.rejection α n ↔ z ∈ B.rejection α n))
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, |(A.test ha n).mean (Empirical.iid (law p) n) -
      (B.test hb n).mean (Empirical.iid (law p) n)| ≤ ε := by
  filter_upwards [G.adjustment_uniform Q ht ε he] with n hn
  intro p
  rw [Rule.test,Rule.test,Test.mean_event,Test.mean_event]
  refine (abs_measureReal_sub_le_measureReal_symmDiff
    (ha n).nullMeasurableSet (hb n).nullMeasurableSet).trans
    ((measureReal_mono ?_).trans (hn p))
  intro z hz hr
  rcases hz with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · exact hy ((heq n p z hr).mp hx)
  · exact hx ((heq n p z hr).mpr hy)

/-- Modifying a measurable test outside the regular event preserves the
size bound, the separation rate and the same separation multiplier. -/
theorem adjustment_guarantees (ht : (G.family Q).TroppInput)
    (ha : A.IsTest α) (hb : B.IsTest α)
    (heq : ∀ n p z, RegularWindow U D n p z → (z ∈ A.rejection α n ↔ z ∈ B.rejection α n))
    (h : Guarantees D H law s ha) : Guarantees D H law s hb := by
  let M := Power.experiment D H law
  let T := A.test ha
  let V := B.test hb
  have near (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ n in atTop, ∀ p, |(T n).mean (M.sample p n) - (V n).mean (M.sample p n)| ≤ ε :=
    G.adjustment_difference Q ht ha hb heq ε he
  obtain ⟨_,hδ,hs,m,hm,hp,_⟩ := h
  let δ := fun n => m * s.δ n
  have size_bdd (R : ∀ n, Test (Fin n → Z)) :
      IsBoundedUnder (· ≤ ·) atTop (fun n => M.size (R n)) :=
    isBoundedUnder_of_eventually_le (.of_forall fun n =>
      M.size_le (R n) zero_le_one (fun _ _ => ((R n).mean_mem _).2))
  have hsize : limsup (fun n => M.size (V n)) atTop ≤ α := by
    apply (limsup_le_iff (isCoboundedUnder_le_of_le atTop (fun n => M.size_nonneg (V n)))
      (size_bdd V)).mpr
    intro y hy
    obtain ⟨x,hx,hxy⟩ := exists_between hy
    have hs' := (limsup_le_iff (isCoboundedUnder_le_of_le atTop (fun n => M.size_nonneg (T n)))
      (size_bdd T)).mp hs x hx
    filter_upwards [hs',near _ (sub_pos.mpr hxy)] with n hn hn'
    refine lt_of_le_of_lt (M.size_le (V n)
      (add_nonneg (M.size_nonneg (T n)) (sub_pos.mpr hxy).le) ?_) (by linarith)
    intro p hp
    linarith [(abs_le.mp (hn' p)).1,M.le_size (T n) hp]
  have hmiss : Tendsto (fun n => M.miss (V n) (δ n)) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun _ he => .of_forall fun n => he.trans_le (M.miss_nonneg _ _),?_⟩
    intro ε he
    filter_upwards [hp.eventually_const_lt (by linarith : 1-ε/2 < 1),
      near _ (half_pos he)] with n hn hn'
    change 1-ε/2 < M.power T δ n at hn
    rw [M.power_eq] at hn
    refine lt_of_le_of_lt (M.miss_le (V n)
      (add_nonneg (M.miss_nonneg (T n) (δ n)) (half_pos he).le) ?_) (by linarith)
    intro p hp
    linarith [(abs_le.mp (hn' p)).2,M.le_miss (T n) hp]
  exact ⟨B.binary hb,hδ,hsize,m,hm,M.power_tendsto V δ hmiss,M.risk_limsup V δ hsize hmiss⟩

end PopulationData
end AHT.Raw
