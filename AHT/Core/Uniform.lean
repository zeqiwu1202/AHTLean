import AHT.Core.Testing

/-! Uniform probability bounds with a law class varying with n. -/
open Filter MeasureTheory Topology
noncomputable section
namespace AHT.Problem
variable {P Z : Type*} [MeasurableSpace Z] (M : Problem P Z)

abbrev Events (P Z : Type*) := ∀ n : ℕ, P → Set (Fin n → Z)

def high (S : ℕ → Set P) (A : Events P Z) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p ∈ S n, (M.sample p n).real (A n p)ᶜ ≤ ε

variable {S : ℕ → Set P} {A B : Events P Z}

theorem high_mono (ha : M.high S A) (hab : ∀ᶠ n in atTop, ∀ p ∈ S n, A n p ⊆ B n p) :
    M.high S B := by
  intro ε he
  filter_upwards [ha ε he, hab] with n hn hs
  exact fun p hp => (measureReal_mono (Set.compl_subset_compl.mpr (hs p hp))).trans (hn p hp)

theorem high_inter (ha : M.high S A) (hb : M.high S B) :
    M.high S (fun n p => A n p ∩ B n p) := by
  intro ε he
  filter_upwards [ha (ε/2) (half_pos he), hb (ε/2) (half_pos he)] with n hn hm
  intro p hp
  rw [Set.compl_inter]
  exact (measureReal_union_le _ _).trans ((add_le_add (hn p hp) (hm p hp)).trans_eq
    (add_halves ε))

variable (T : ∀ n, Test (Fin n → Z)) (δ : ℕ → ℝ)

/-- Infimum in the probability interval. Inserting one has no effect on
nonempty alternative classes and assigns one to a vacuous power bound. -/
def power (n : ℕ) :=
  sInf (insert 1 ((fun p => (T n).mean (M.sample p n)) '' M.alternative (δ n)))

theorem power_eq (n : ℕ) : M.power T δ n = 1 - M.miss (T n) (δ n) := by
  have h : BddBelow (insert 1 ((fun p => (T n).mean (M.sample p n)) '' M.alternative (δ n))) := by
    refine ⟨0, ?_⟩
    rintro _ (rfl | ⟨p, _, rfl⟩)
    · exact zero_le_one
    · exact ((T n).mean_mem _).1
  have hp : M.power T δ n ≤ 1 := csInf_le h (Set.mem_insert _ _)
  apply le_antisymm
  · rw [le_sub_comm]
    apply M.miss_le _ (sub_nonneg.mpr hp)
    intro p ha
    exact sub_le_sub_left (csInf_le h (Set.mem_insert_of_mem _ ⟨p, ha, rfl⟩)) _
  · apply le_csInf (Set.insert_nonempty _ _)
    rintro _ (rfl | ⟨p, ha, rfl⟩)
    · exact sub_le_self _ (M.miss_nonneg _ _)
    · exact sub_le_comm.mp (M.le_miss _ ha)

theorem miss_tendsto (binary : ∀ n, (T n).binary)
    (hr : M.high (fun n => M.alternative (δ n)) (fun n _ => {x | (T n).reject x = 1})) :
    Tendsto (fun n => M.miss (T n) (δ n)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ h => .of_forall fun n => h.trans_le (M.miss_nonneg _ _), ?_⟩
  intro ε he
  filter_upwards [hr (ε/2) (half_pos he)] with n hn
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply M.miss_le _ (half_pos he).le
  intro p hp
  rw [(T n).mean_binary _ (binary n), ← probReal_compl_eq_one_sub
    (show MeasurableSet {x | (T n).reject x = 1} from (T n).measurable (measurableSet_singleton 1))]
  exact hn p hp

theorem power_tendsto (hm : Tendsto (fun n => M.miss (T n) (δ n)) atTop (𝓝 0)) :
    Tendsto (M.power T δ) atTop (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hm
  rw [sub_zero] at h
  exact h.congr' (.of_forall fun n => (M.power_eq T δ n).symm)

theorem risk_limsup {α : ℝ}
    (hs : limsup (fun n => M.size (T n)) atTop ≤ α)
    (hm : Tendsto (fun n => M.miss (T n) (δ n)) atTop (𝓝 0)) :
    limsup (fun n => M.risk (T n) (δ n)) atTop ≤ α := by
  apply (limsup_le_iff
    (isCoboundedUnder_le_of_le atTop fun n => M.risk_nonneg _ _)
    (isBoundedUnder_of_eventually_le (.of_forall fun n => M.risk_le _ _))).mpr
  intro y hy
  obtain ⟨x, hx, hxy⟩ := exists_between hy
  have hs' := (limsup_le_iff
    (isCoboundedUnder_le_of_le atTop fun n => M.size_nonneg (T n))
    (isBoundedUnder_of_eventually_le (.of_forall fun n =>
      M.size_le (T n) zero_le_one (fun _ _ => ((T n).mean_mem _).2)))).mp hs x hx
  filter_upwards [hs', hm.eventually_lt_const (sub_pos.mpr hxy)] with n hn hn'
  unfold risk
  linarith

end AHT.Problem
