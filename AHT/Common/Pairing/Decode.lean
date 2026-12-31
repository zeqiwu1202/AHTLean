import AHT.Common.Pairing.Split

/-! # The digit decoder transports cube volume to the i.i.d. address law -/

namespace AHT.Common.Pairing.Grid
noncomputable section

open MeasureTheory Set AHT.Common.Support AHT.LowerBound.Bump Address Function

variable {d q : ℕ} {ι : Type} (e : ι ≃ (Fin d → Fin q)) (hq : 1 < q)
    [MeasurableSpace ι]

def decode (x : Point d) : Address ι := fun n => first e hq ((rest q)^[n] x)

omit [MeasurableSpace ι] in
theorem decode_cons (x : Point d) :
    decode e hq x = cons (first e hq x,decode e hq (rest q x)) := by
  funext n
  cases n with
  | zero => rfl
  | succ n => exact congrArg (first e hq) (iterate_succ_apply (rest q) n x)

theorem measurable_decode : Measurable (decode e hq) := by
  have hm := measurable_split e hq
  exact measurable_pi_lambda _ fun n => hm.fst.comp (hm.snd.iterate n)

omit [MeasurableSpace ι] in
theorem decode_preimage (s : Finset ℕ) (U : ℕ → Set ι) :
    decode e hq ⁻¹' ((s:Set ℕ).pi U) = split e hq ⁻¹'
      (headEvent s U ×ˢ (decode e hq ⁻¹' ((↑(tailSet s) : Set ℕ).pi (fun n => U (n+1))))) := by
  ext x
  rw [Set.mem_preimage,decode_cons e hq x]
  exact Set.ext_iff.mp (cons_event s U) (first e hq x,decode e hq (rest q x))

variable [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]

theorem decode_preserving : MeasurePreserving (decode e hq) (uniformCube d) (law ι) := by
  have h (n : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, i < n)
      (U : ℕ → Set ι) (hU : ∀ i, MeasurableSet (U i)) :
      uniformCube d (decode e hq ⁻¹' ((s : Set ℕ).pi U)) = ∏ i ∈ s, atom ι (U i) := by
    induction n generalizing s U with
    | zero =>
      have he : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => Nat.not_lt_zero _ (hs i hi))
      simp [he]
    | succ n ih =>
      have hm : MeasurableSet (headEvent s U) := by
        unfold headEvent; split
        · exact hU _
        · exact MeasurableSet.univ
      have ht := (measurable_decode e hq) (MeasurableSet.pi
        (s := (tailSet s : Set ℕ)) (Set.to_countable _)
        (t := fun i => U (i+1)) (fun i _ => hU _))
      rw [decode_preimage,(split_preserving e hq).measure_preimage
        (hm.prod ht).nullMeasurableSet,Measure.prod_prod,
        ih _ (fun i hi => Nat.lt_of_succ_lt_succ (hs _ (mem_tailSet.mp hi))) _
          (fun _ => hU _)]
      exact event_product s U
  refine ⟨measurable_decode e hq,Measure.eq_infinitePi _ ?_⟩
  intro s U hU
  rw [Measure.map_apply (measurable_decode e hq) (MeasurableSet.pi
    (Set.to_countable _) (fun i _ => hU i))]
  exact h (s.sup id+1) s (fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) U hU

theorem join_split_ae : ∀ᵐ x ∂uniformCube d, join e (split e hq x) = x := by
  have hm : MeasurableSet {x | join e (split e hq x) = x} := measurableSet_eq_fun ((measurable_join e hq).comp (measurable_split e hq))
    (measurable_id (α := Point d))
  have hu : ∀ᵐ x ∂uniformCube d, x ∈ (Box.unit d).region := by
    rw [← unit_eq]
    exact ae_restrict_mem (Box.unit d).opened.measurableSet
  rw [← (join_preserving e hq).map_eq,ae_map_iff (measurable_join e hq).aemeasurable hm]
  filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hu] with z hz
  rw [split_join e hq z.1 hz]

theorem coding_decode : ∀ᵐ x ∂uniformCube d, coding e (decode e hq x) = x := by
  have hr : MeasurePreserving (rest q) (uniformCube d) (uniformCube d) :=
    measurePreserving_snd.comp (split_preserving e hq)
  have hu : ∀ᵐ x ∂uniformCube d, x ∈ cube d := ae_restrict_mem measurableSet_Icc
  have H (n : ℕ) : ∀ᵐ x ∂uniformCube d, ∀ k,
      |coding e (decode e hq x) k - x k| ≤ ((q:ℝ)⁻¹)^n := by
    induction n with
    | zero =>
      filter_upwards [hu] with x hx k
      have h1 := coding_range e hq (decode e hq x) k
      have h2 : x k ∈ Icc (0:ℝ) 1 := ⟨hx.1 k,hx.2 k⟩
      rw [pow_zero,abs_le]
      exact ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩
    | succ n ih =>
      filter_upwards [join_split_ae e hq,hr.quasiMeasurePreserving.ae ih] with x hx hh k
      have he : (((e (first e hq x) k).val:ℝ) + rest q x k) / q = x k := congrFun hx k
      rw [decode_cons e hq x,coding_cons e hq,rescale]
      conv_lhs => rhs; rhs; rw [← he]
      rw [← sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos (show (0:ℝ) < q by positivity),
        div_eq_mul_inv,pow_succ]
      exact mul_le_mul_of_nonneg_right (hh k) (by positivity)
  filter_upwards [ae_all_iff.mpr H] with x hx
  funext k
  by_contra! he
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr he))
    (inv_lt_one_of_one_lt₀ (show (1:ℝ) < q by exact_mod_cast hq))
  exact (not_lt.mpr (hx n k)) hn

end
end AHT.Common.Pairing.Grid
