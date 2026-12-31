import AHT.Common.Pairing.JointRecursion

/-! Joint law of the selected frontier in the root test. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace AHT.Common.Pairing.Tree.Joint
variable {K ι A : Type} [DecidableEq ι] [TopologicalSpace A]
  (path : K → List ι)

theorem graft_continuous (l : List K) :
    Continuous (fun z : Tree ι A × Forest K ι A => graft path l z.2 z.1) := by
  induction l with
  | nil => exact continuous_fst
  | cons i l ih =>
    exact (continuous_replace (path i)).comp
      (ih.prodMk ((continuous_apply i).comp continuous_snd))

variable [Fintype K] [DecidableEq K] [Fintype ι] [Fintype A] [Nonempty A]
    [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A]

theorem frontier (l : List K) (hl : l.Nodup) {s : ℕ} (hp : ∀ i, (path i).length = s)
    (U : Measure (Tree ι A)) [IsProbabilityMeasure U] :
    MeasurePreserving (fun z : Tree ι A × Forest K ι A => graft path l z.2 z.1)
      ((growM U s).prod (Measure.pi fun _ : K => U)) (growM U s) := by
  let M := growM U s
  let N := Measure.pi fun _ : K => U
  induction l with
  | nil => exact measurePreserving_fst
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have h₀ := ih hl
    let f (j : K) := if j = i then (Prod.snd : Tree ι A × Tree ι A → _) else Prod.fst
    have hf (j : K) : MeasurePreserving (f j) (U.prod U) U := by
      unfold f
      split
      · exact measurePreserving_snd
      · exact measurePreserving_fst
    have hh := refresh (μ := fun _ : K => U) (ν := fun _ : K => U) f hf
    have ha := ((MeasurePreserving.id M).prod hh).comp (measurePreserving_prodAssoc M N N)
    have hr := resampleM U (path i)
    rw [hp] at hr
    have hb := hr.comp (h₀.prod (measurePreserving_eval (fun _ : K => U) i))
    have he (x y : Forest K ι A) :
        (fun j => f j (x j,y j)) = Function.update x i (y i) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [f]
      · simp [f,hj]
    have hm := (graft_continuous (A := A) path (i::l)).measurable
    refine ⟨hm,?_⟩
    change (M.prod N).map (fun z => graft path (i::l) z.2 z.1) = M
    rw [← ha.map_eq,Measure.map_map hm ha.measurable]
    convert hb.map_eq using 2
    funext z
    change graft path (i::l) (fun j => f j (z.1.2 j,z.2 j)) z.1.1 =
      replace (path i) (graft path l z.1.2 z.1.1) (z.2 i)
    rw [he,graft,Function.update_self,graft_other path l _ _ _ hi]

omit [DecidableEq ι] [TopologicalSpace A] [DiscreteTopology A] [BorelSpace A] in
theorem root_cost {p : ℝ} {j s : ℕ} {G : Set (Tree ι A)} (hg : MeasurableSet G)
    (hp : 0 ≤ p) (hp' : p < 1) (H : Success G p j) (S : Set (Tree ι A)) :
    (step (Q G j)).real S ≤ ((1-p)⁻¹)^(Fintype.card ι * nodes (Fintype.card ι) s) *
      (growM (Q G (j-s)) (s+1)).real S := by
  have h := step_le (μ := Q G j) (ν := growM (Q G (j-s)) s) (by finiteness)
    (expand G hg hp hp' H s j le_rfl) S
  have ht := ENNReal.toReal_mono (by finiteness) h
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (by exact inv_nonneg.mpr (by linarith)),← pow_mul,Nat.mul_comm] at ht
  exact ht

omit [DecidableEq ι] in
theorem viable {p : ℝ} {G : Set (Tree ι A)} (hg : IsClosed G)
    (hp : p < 1) (H : ∀ j, Success G p j → (step (Q G j)).real Gᶜ ≤ p) :
    ∃ t, ∀ a, atPath t a ∈ G := by
  have hall (j : ℕ) : Success G p j := by
    induction j with
    | zero => intro m hm; omega
    | succ j ih =>
      intro m hm
      rcases (Nat.le_of_lt_succ hm).eq_or_lt with rfl|hlt
      · exact H _ ih
      · exact ih m hlt
  have hs (j : ℕ) : ∀ᵐ t ∂Q G j, t ∈ Safe G j := by
    induction j with
    | zero => exact ae_of_all _ fun _ _ ha => False.elim (Nat.not_lt_zero _ ha)
    | succ j ih =>
      let U := uniformOn (univ : Set A)
      let M := Measure.pi fun _ : ι => Q G j
      let split (t : Tree ι A) := (t [],child t)
      have hm : Measurable split := (measurable_pi_apply []).prodMk
        (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun w => measurable_pi_apply (i::w))
      have hh : MeasurePreserving split (step (Q G j)) (U.prod M) := by
        refine ⟨hm,?_⟩
        rw [step,Measure.map_map hm meas_join]
        exact Measure.map_id
      have hb := H j (hall j)
      rw [probReal_compl_eq_one_sub hg.measurableSet] at hb
      have hpos : step (Q G j) G ≠ 0 := by
        intro hn
        rw [Measure.real,hn,ENNReal.toReal_zero] at hb
        linarith
      have hc (i : ι) : ∀ᵐ t ∂step (Q G j), child t i ∈ Safe G j :=
        (((measurePreserving_eval (fun _ : ι => Q G j) i).comp
          (measurePreserving_snd.comp hh)).quasiMeasurePreserving).ae ih
      rw [Q,if_neg hpos]
      have hc' : ∀ᵐ t ∂cond (step (Q G j)) G, ∀ i, child t i ∈ Safe G j :=
        cond_absolutelyContinuous.ae_le (ae_all_iff.mpr hc)
      filter_upwards [hc',ae_cond_mem hg.measurableSet] with t ht h0
      rintro (_|⟨i,a⟩) ha
      · exact h0
      · exact ht i a (Nat.lt_of_succ_lt_succ ha)
  exact infinite_viability hg fun j => (hs j).exists
