import AHT.Common.Pairing.Grafting
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn

/-! The conditional laws in Proposition A.1, Step 8. All trees are infinite. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section
namespace AHT.Common.Pairing.Tree.Joint

variable {I X Y : Type} [Fintype I] [MeasurableSpace X] [MeasurableSpace Y]

theorem pi_le {μ ν : I → Measure X} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {c : ℝ≥0∞} (hc : c ≠ ∞) (h : ∀ i S, μ i S ≤ c * ν i S) (S : Set (I → X)) (hs : MeasurableSet S) :
    Measure.pi μ S ≤ c ^ Fintype.card I * Measure.pi ν S := by
  classical
  have he : Measure.pi (fun i => c • ν i) = (c ^ Fintype.card I) • Measure.pi ν := by
    haveI (i : I) : IsFiniteMeasure (c • ν i) := Measure.smul_finite _ hc
    refine Measure.pi_eq fun s _ => ?_
    simp [Measure.smul_apply, Measure.pi_pi, Finset.prod_mul_distrib]
  rw [← smul_eq_mul, ← Measure.smul_apply, ← he]
  conv_rhs => rw [Measure.pi, toMeasure_apply _ _ hs]
  let m := fun i => (c • ν i).toOuterMeasure
  have hh : (Measure.pi μ).toOuterMeasure ≤ OuterMeasure.pi m := by
    refine OuterMeasure.le_pi.mpr fun s _ => ?_
    rw [Measure.toOuterMeasure_apply, Measure.pi_pi]
    exact Finset.prod_le_prod' fun i _ => h i _
  exact hh S

theorem refresh {μ : I → Measure X} {ν : I → Measure Y}
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (f : I → X × Y → X) (hf : ∀ i, MeasurePreserving (f i) ((μ i).prod (ν i)) (μ i)) :
    MeasurePreserving (fun z : (I → X) × (I → Y) => fun i => f i (z.1 i,z.2 i))
      ((Measure.pi μ).prod (Measure.pi ν)) (Measure.pi μ) := by
  have hp := measurePreserving_arrowProdEquivProdArrow X Y I μ ν
  have hg : Measurable (fun z : I → X × Y => fun i => f i (z i)) :=
    measurable_pi_lambda _ fun i => (hf i).measurable.comp (measurable_pi_apply i)
  have H : MeasurePreserving (fun z : I → X × Y => fun i => f i (z i))
      (Measure.pi fun i => (μ i).prod (ν i)) (Measure.pi μ) := by
    refine ⟨hg,?_⟩
    haveI (i : I) : IsProbabilityMeasure (((μ i).prod (ν i)).map (f i)) := by
      rw [(hf i).map_eq]; infer_instance
    rw [Measure.pi_map_pi (f := f) (fun i => (hf i).measurable.aemeasurable)]
    simp_rw [fun i => (hf i).map_eq]
  exact H.comp hp.symm

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace A]
  [Fintype A] [Nonempty A] [MeasurableSingletonClass A]

def join (z : A × (ι → Tree ι A)) := node z.1 z.2

omit [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
@[fun_prop] theorem meas_join : Measurable (join (ι := ι) (A := A)) := by
  apply measurable_pi_iff.mpr
  rintro (_|⟨i,p⟩)
  · exact measurable_fst
  · exact ((measurable_snd.eval (a := i)).eval (a := p))

def step (μ : Measure (Tree ι A)) :=
  ((uniformOn (univ : Set A)).prod (Measure.pi fun _ : ι => μ)).map join

instance (μ : Measure (Tree ι A)) [IsProbabilityMeasure μ] : IsProbabilityMeasure (step μ) :=
  Measure.isProbabilityMeasure_map meas_join.aemeasurable

def growM (μ : Measure (Tree ι A)) : ℕ → Measure (Tree ι A)
  | 0 => μ
  | h+1 => step (growM μ h)

instance grow_prob (μ : Measure (Tree ι A)) [IsProbabilityMeasure μ] (h : ℕ) :
    IsProbabilityMeasure (growM μ h) := by
  induction h with
  | zero => exact ‹IsProbabilityMeasure μ›
  | succ h ih => rw [growM]; infer_instance

omit [MeasurableSingletonClass A] in
/-- One specified descendant of each independent tree may be resampled
from its own frontier law, jointly across all trees. -/
theorem resampleM (μ : Measure (Tree ι A)) [IsProbabilityMeasure μ] (p : List ι) :
    MeasurePreserving (fun z : Tree ι A × Tree ι A => replace p z.1 z.2)
      ((growM μ p.length).prod μ) (growM μ p.length) := by
  induction p with
  | nil => exact measurePreserving_snd
  | cons i p ih =>
    let M := growM μ p.length
    let V := Measure.pi fun _ : ι => M
    let U := uniformOn (univ : Set A)
    let f (j : ι) (z : Tree ι A × Tree ι A) :=
      if j = i then replace p z.1 z.2 else z.1
    have hf (j : ι) : MeasurePreserving (f j) (M.prod μ) M := by
      by_cases hj : j = i
      · simpa only [f,if_pos hj] using ih
      · simp only [f,if_neg hj]; exact measurePreserving_fst
    have h := refresh (μ := fun _ : ι => M) (ν := fun _ => μ) f hf
    have h' : MeasurePreserving (fun z : (ι → Tree ι A) × Tree ι A =>
        Function.update z.1 i (replace p (z.1 i) z.2)) (V.prod μ) V := by
      have he := (MeasurePreserving.id V).prod (measurePreserving_eval (fun _ : ι => μ) i)
      refine ⟨?_,?_⟩
      · apply measurable_pi_iff.mpr
        intro j
        by_cases hj : j = i
        · subst j; simp only [Function.update_self]
          exact ih.measurable.comp (f := fun z : (ι → Tree ι A) × Tree ι A => (z.1 i,z.2)) (by fun_prop)
        · simp only [Function.update_of_ne hj]; exact measurable_fst.eval
      · rw [← he.map_eq,Measure.map_map _ he.measurable]
        · convert h.map_eq using 2
          funext z j
          by_cases hj : j = i
          · subst j; simp [f]
          · simp [f,hj]
        · apply measurable_pi_iff.mpr
          intro j
          by_cases hj : j = i
          · subst j; simp only [Function.update_self]
            exact ih.measurable.comp (f := fun z : (ι → Tree ι A) × Tree ι A => (z.1 i,z.2)) (by fun_prop)
          · simp only [Function.update_of_ne hj]; exact measurable_fst.eval
    have hj : MeasurePreserving join (U.prod V) (step M) := ⟨meas_join,rfl⟩
    have he := hj.comp (((MeasurePreserving.id U).prod h').comp
      (measurePreserving_prodAssoc U V μ))
    let split (t : Tree ι A) := (t [],child t)
    have hs : MeasurePreserving split (step M) (U.prod V) := by
      have hm : Measurable split := (measurable_pi_apply []).prodMk
        (measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun w => measurable_pi_apply (j::w))
      refine ⟨hm,?_⟩
      rw [← hj.map_eq,Measure.map_map hm hj.measurable]
      exact Measure.map_id
    exact he.comp (hs.prod (MeasurePreserving.id μ))

omit [DecidableEq ι] in
theorem prefix_mass (μ : Measure (Tree ι A)) [IsProbabilityMeasure μ] (h : ℕ) (r : Tree ι A) :
    (growM μ h) {t | Agree h r t} =
      ((Fintype.card A : ℝ≥0∞)⁻¹)^nodes (Fintype.card ι) h := by
  have hm (n : ℕ) (u : Tree ι A) : MeasurableSet {t | Agree n u t} := by
    simp only [Agree,setOf_forall]
    exact MeasurableSet.iInter fun w => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun measurable_const (measurable_pi_apply w)
  induction h generalizing r with
  | zero =>
    have he : {t | Agree 0 r t} = univ := by ext; simp [Agree]
    rw [he,measure_univ,nodes,pow_zero]
  | succ h ih =>
    rw [growM,step,Measure.map_apply meas_join (hm _ _)]
    have he : join ⁻¹' {t | Agree (h+1) r t} = {r []} ×ˢ
        univ.pi (fun i => {t | Agree h (child r i) t}) := by
      ext z; simp [join,Agree.step,Set.mem_pi,eq_comm]
    rw [he,Measure.prod_prod,uniformOn_univ,Measure.count_singleton,one_div,Measure.pi_pi]
    simp_rw [ih]
    rw [Finset.prod_const,Finset.card_univ,nodes,pow_add,pow_one,← pow_mul,Nat.mul_comm]

omit [DecidableEq ι] [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem step_le {μ ν : Measure (Tree ι A)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ≥0∞} (hc : c ≠ ∞) (h : ∀ S, μ S ≤ c * ν S) (S : Set (Tree ι A)) :
    step μ S ≤ c ^ Fintype.card ι * step ν S := by
  suffices step μ ≤ (c ^ Fintype.card ι) • step ν from this S
  refine Measure.le_iff.mpr fun T ht => ?_
  rw [Measure.smul_apply,smul_eq_mul,step,step,Measure.map_apply meas_join ht,
      Measure.map_apply meas_join ht, Measure.prod_apply (ht.preimage meas_join),
      Measure.prod_apply (ht.preimage meas_join),← lintegral_const_mul' _ _ (by finiteness)]
  exact lintegral_mono fun x => pi_le hc (fun _ => h) _
    ((ht.preimage meas_join).preimage (measurable_const.prodMk measurable_id))

theorem option_pi {T : Type} (U : Measure X) [IsProbabilityMeasure U] :
    MeasurePreserving (fun z : X × (T → X) => fun i : Option T => i.elim z.1 z.2)
      (U.prod (Measure.infinitePi fun _ : T => U)) (Measure.infinitePi fun _ : Option T => U) := by
  classical
  let f (z : X × (T → X)) (i : Option T) := i.elim z.1 z.2
  have hf : Measurable f := by
    apply measurable_pi_iff.mpr
    rintro (_|i)
    · exact measurable_fst
    · exact measurable_snd.eval
  refine ⟨hf,Measure.eq_infinitePi _ fun S t ht => ?_⟩
  rw [Measure.map_apply hf (MeasurableSet.pi S.countable_toSet fun i _ => ht i)]
  let R := Finset.eraseNone S
  have hR : Measure.infinitePi (fun _ : T => U) ((R : Set T).pi (fun i => t (some i))) =
      ∏ i ∈ R, U (t (some i)) := Measure.infinitePi_pi _ fun i _ => ht _
  by_cases h : none ∈ S
  · have he : f ⁻¹' ((S : Set (Option T)).pi t) =
        t none ×ˢ (R : Set T).pi (fun i => t (some i)) := by
      ext z
      simp only [mem_preimage,mem_pi,mem_prod,Finset.mem_coe,R,Finset.mem_eraseNone]
      exact ⟨fun H => ⟨H none h,fun i hi => H (some i) hi⟩,fun H i hi => by
        cases i with
        | none => exact H.1
        | some i => exact H.2 i hi⟩
    have eq : Finset.insertNone R = S :=
      (Finset.insertNone_eraseNone S).trans (Finset.insert_eq_of_mem h)
    rw [he,Measure.prod_prod,hR,← eq,Finset.prod_insertNone]
  · have he : f ⁻¹' ((S : Set (Option T)).pi t) =
        univ ×ˢ (R : Set T).pi (fun i => t (some i)) := by
      ext z
      simp only [mem_preimage,mem_pi,mem_prod,Finset.mem_coe,R,Finset.mem_eraseNone]
      exact ⟨fun H => ⟨trivial,fun i hi => H (some i) hi⟩,fun H i hi => by
        cases i with
        | none => exact False.elim (h hi)
        | some i => exact H.2 i hi⟩
    have eq : R.map Function.Embedding.some = S :=
      (Finset.map_some_eraseNone S).trans (Finset.erase_eq_of_notMem h)
    rw [he,Measure.prod_prod,hR,measure_univ,one_mul,← eq,Finset.prod_map]
    rfl

def iidTree (ι A : Type) [MeasurableSpace A] : Measure (Tree ι A) :=
  Measure.infinitePi fun _ : List ι => uniformOn (univ : Set A)

instance : IsProbabilityMeasure (iidTree ι A) := by unfold iidTree; infer_instance

omit [DecidableEq ι] [MeasurableSingletonClass A] in
theorem iid_step : step (iidTree ι A) = iidTree ι A := by
  let U := uniformOn (univ : Set A)
  let e : Option (ι × List ι) ≃ List ι :=
    ⟨fun o => o.elim [] (fun z => z.1 :: z.2),
     fun w => match w with | [] => none | i::v => some (i,v),
     by rintro (_|⟨i,w⟩) <;> rfl,by rintro (_|⟨i,w⟩) <;> rfl⟩
  have H : MeasurePreserving (MeasurableEquiv.curry ι (List ι) A).symm
      (Measure.pi fun _ : ι => iidTree ι A) (Measure.infinitePi fun _ : ι × List ι => U) := by
    refine ⟨by fun_prop,?_⟩
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_curry_symm (fun _ _ => U)
  have G : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => A) e)
      (Measure.infinitePi fun _ => U) (iidTree ι A) :=
    ⟨by fun_prop,Measure.infinitePi_map_piCongrLeft (fun _ => U) e⟩
  have ht := G.comp ((option_pi U).comp ((MeasurePreserving.id U).prod H))
  unfold step
  convert ht.map_eq using 2
  funext z w
  cases w <;> rfl
