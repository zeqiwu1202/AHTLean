import AHT.Common.Pairing.ChildCube

/-! # A uniform point splits into an independent digit and uniform remainder -/

namespace AHT.Common.Pairing.Grid
noncomputable section

open MeasureTheory Set AHT.Common.Support AHT.LowerBound.Bump Address
open scoped ENNReal

variable {d q : ℕ} {ι : Type} (e : ι ≃ (Fin d → Fin q))

def join (z : ι × Point d) := rescale (e z.1) z.2

def floorDigits (q : ℕ) (x : Point d) (k : Fin d) := ⌊(q:ℝ) * x k⌋₊

def first (hq : 1 < q) (x : Point d) : ι :=
  e.symm (fun k => ⟨floorDigits q x k % q,Nat.mod_lt _ (Nat.zero_lt_of_lt hq)⟩)

def rest (q : ℕ) (x : Point d) : Point d := fun k => (q:ℝ) * x k - (floorDigits q x k : ℝ)

def split (hq : 1 < q) (x : Point d) := (first e hq x,rest q x)

theorem split_join (hq : 1 < q) (i : ι) {x : Point d} (hx : x ∈ (Box.unit d).region) :
    split e hq (join e (i,x)) = (i,x) := by
  have hp : (q:ℝ) ≠ 0 := by positivity
  have H (k : Fin d) : (q:ℝ) * join e (i,x) k = ((e i k).val:ℝ) + x k := by
    rw [join,rescale,mul_div_cancel₀ _ hp]
  have hf (k : Fin d) : floorDigits q (join e (i,x)) k = (e i k).val := by
    have hk : x k ∈ Ioo (0:ℝ) 1 := hx k trivial
    rw [floorDigits,H,Nat.floor_eq_iff (add_nonneg (Nat.cast_nonneg _) hk.1.le)]
    exact ⟨le_add_of_nonneg_right hk.1.le,add_lt_add_right hk.2 _⟩
  apply Prod.ext
  · unfold split first
    dsimp only
    apply e.symm_apply_eq.mpr
    funext k
    exact Fin.ext ((Nat.mod_eq_of_lt (by rw [hf]; exact (e i k).isLt)).trans (hf k))
  · funext k
    change (q:ℝ) * join e (i,x) k - (floorDigits q (join e (i,x)) k : ℝ) = x k
    rw [H,hf,add_sub_cancel_left]

variable [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]

omit [Nonempty ι] in
theorem measurable_join (hq : 1 < q) : Measurable (join e) :=
  measurable_from_prod_countable_right fun i => (box_transport hq (e i)).measurable

omit [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι] in
theorem measurable_split (hq : 1 < q) : Measurable (split e hq) := by
  have hf : Measurable (floorDigits (d := d) q) := by
    refine measurable_pi_lambda _ fun k => ?_
    exact (show Monotone (fun x : ℝ => ⌊x⌋₊) from
      fun _ _ h => Nat.floor_mono h).measurable.comp (measurable_const.mul (measurable_pi_apply k))
  refine Measurable.prodMk ?_ ?_
  · exact (measurable_of_countable (fun v : Fin d → ℕ =>
      e.symm (fun k => ⟨v k % q,Nat.mod_lt _ (Nat.zero_lt_of_lt hq)⟩))).comp hf
  · refine measurable_pi_lambda _ fun k => ?_
    exact (measurable_const.mul (measurable_pi_apply k)).sub
      ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp ((measurable_pi_apply k).comp hf))

theorem join_preserving (hq : 1 < q) :
    MeasurePreserving (join e) ((atom ι).prod (uniformCube d)) (uniformCube d) := by
  have hm := measurable_join e hq
  let μ := ((atom ι).prod (uniformCube d)).map (join e)
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hm.aemeasurable
  have he : μ = volume.restrict (⋃ i : ι, (box hq (e i)).region) := by
    ext s hs
    unfold μ
    rw [Measure.map_apply hm hs,Measure.prod_apply (hm hs),lintegral_fintype,
      Measure.restrict_iUnion_apply (s := fun i => (box hq (e i)).region)
        (fun _ _ hij => box_disjoint hq (e.injective.ne hij))
        (fun i => (box hq (e i)).opened.measurableSet) hs,tsum_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    change uniformCube d (rescale (e i) ⁻¹' s) * atom ι {i} = _
    rw [(box_transport hq (e i)).measure_preimage hs.nullMeasurableSet,Measure.smul_apply,
      smul_eq_mul,atom,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton i),
      PMF.uniformOfFintype_apply,Fintype.card_congr e,mul_comm,← mul_assoc,box_cancel,one_mul]
  refine ⟨hm,Measure.eq_of_le_of_measure_univ_eq (μ := μ) ?_ (by rw [measure_univ,measure_univ])⟩
  rw [he]
  exact Measure.restrict_mono (Set.iUnion_subset fun i => box_sub hq (e i)) le_rfl

theorem split_preserving (hq : 1 < q) :
    MeasurePreserving (split e hq) (uniformCube d) ((atom ι).prod (uniformCube d)) := by
  have hm := measurable_split e hq
  have hu : ∀ᵐ x ∂uniformCube d, x ∈ (Box.unit d).region := by
    rw [← unit_eq]
    exact ae_restrict_mem (Box.unit d).opened.measurableSet
  have he : split e hq ∘ join e =ᵐ[(atom ι).prod (uniformCube d)] id := by
    filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae hu] with z hz
    exact split_join e hq z.1 hz
  refine ⟨hm,?_⟩
  conv_lhs => rw [← (join_preserving e hq).map_eq]
  rw [Measure.map_map hm (measurable_join e hq),Measure.map_congr he,Measure.map_id]

end
end AHT.Common.Pairing.Grid
