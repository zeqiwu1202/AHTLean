import AHT.Power.MeasurableMatrix

/-!
# Measurable selection from a closed graph with a compact metric target

For each precision choose the first point of one dense list close to the
fiber and close to the preceding point. Closedness of the projected
constraint makes the index measurable. The resulting geometric Cauchy
sequence has a Borel limit in the fiber.
-/

namespace AHT.Power
noncomputable section
open MeasureTheory TopologicalSpace Filter Topology

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

namespace ClosedChoice
variable (P : X → Y → Prop) (hs : IsClosed {p : X × Y | P p.1 p.2})

private def near (n : ℕ) (x : X) (y : Y) := ∃ v, P x v ∧ dist y v ≤ (1/2:ℝ)^n

include hs in
omit [MeasurableSpace Y] [BorelSpace Y] in
private theorem measurable_near (n : ℕ) (y : Y) : MeasurableSet {x | near P n x y} := by
  have he : {x | near P n x y} = Prod.fst ''
      ({p : X × Y | P p.1 p.2} ∩ {p | dist y p.2 ≤ (1/2:ℝ)^n}) := by
    ext x
    exact ⟨fun ⟨v,hv,hd⟩ => ⟨(x,v),⟨hv,hd⟩,rfl⟩,by
      rintro ⟨⟨z,v⟩,⟨hv,hd⟩,rfl⟩
      exact ⟨v,hv,hd⟩⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace _ (hs.inter
    (isClosed_le (continuous_const.dist continuous_snd) continuous_const))).measurableSet

private structure Step (n : ℕ) where
  pt : X → Y
  meas : Measurable pt
  close : ∀ x, near P n x (pt x)

variable (u : ℕ → Y) (hu : DenseRange u)

include hs hu in
omit [BorelSpace Y] in
private theorem first (he : ∀ x, ∃ y, P x y) : Nonempty (Step P 0) := by
  classical
  let Q (x : X) (i : ℕ) := near P 0 x (u i)
  have hx (x : X) : ∃ i, Q x i := by
    obtain ⟨v,hv⟩ := he x
    obtain ⟨i,hi⟩ := hu.exists_dist_lt v (show 0 < (1/2:ℝ)^0 by positivity)
    exact ⟨i,v,hv,(dist_comm _ _).trans_le hi.le⟩
  exact ⟨⟨_,(measurable_of_countable u).comp
    (measurable_find hx fun i => measurable_near P hs _ (u i)),fun x => Nat.find_spec (hx x)⟩⟩

include hs hu in
private theorem refine_step (n : ℕ) (a : Step P n) :
    ∃ b : Step P (n+1), ∀ x, dist (a.pt x) (b.pt x) ≤ 2 * (1/2:ℝ)^n := by
  classical
  let Q (x : X) (i : ℕ) := near P (n+1) x (u i) ∧ dist (a.pt x) (u i) ≤ 2 * (1/2:ℝ)^n
  have hx (x : X) : ∃ i, Q x i := by
    obtain ⟨v,hv,hd⟩ := a.close x
    obtain ⟨i,hi⟩ := hu.exists_dist_lt v (show 0 < (1/2:ℝ)^(n+1) by positivity)
    refine ⟨i,⟨v,hv,(dist_comm _ _).trans_le hi.le⟩,(dist_triangle _ v _).trans ?_⟩
    rw [pow_succ] at hi
    linarith [show 0 ≤ dist v (u i) from dist_nonneg]
  have hm (i : ℕ) : MeasurableSet {x | Q x i} :=
    (measurable_near P hs _ (u i)).inter
      (measurableSet_le (a.meas.dist measurable_const) measurable_const)
  exact ⟨⟨_,(measurable_of_countable u).comp (measurable_find hx hm),
    fun x => (Nat.find_spec (hx x)).1⟩,fun x => (Nat.find_spec (hx x)).2⟩

include hs in
theorem exists_measurable (he : ∀ x, ∃ y, P x y) :
    ∃ f : X → Y, Measurable f ∧ ∀ x, P x (f x) := by
  classical
  rcases isEmpty_or_nonempty X with h | h
  · exact ⟨fun x => isEmptyElim x,measurable_of_empty _,fun x => isEmptyElim x⟩
  haveI : Nonempty Y := (he (Classical.choice h)).nonempty
  let u := denseSeq Y
  have hu : DenseRange u := denseRange_denseSeq Y
  obtain ⟨a⟩ := first P hs u hu he
  choose nextStep hstep using refine_step P hs u hu
  let seq (n : ℕ) : Step P n := Nat.rec (motive := Step P) a nextStep n
  have ht (x : X) : CauchySeq (fun n => (seq n).pt x) :=
    cauchySeq_of_le_geometric (1/2) 2 (by norm_num) (fun n => hstep n (seq n) x)
  choose f hf using fun x => cauchySeq_tendsto_of_complete (ht x)
  refine ⟨f,measurable_of_tendsto_metrizable (fun n => (seq n).meas)
    (tendsto_pi_nhds.mpr hf),fun x => ?_⟩
  choose v hv hd using fun n => (seq n).close x
  have hv' : Tendsto v atTop (𝓝 (f x)) :=
    tendsto_of_tendsto_of_dist (hf x) (squeeze_zero (fun _ => dist_nonneg) hd
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)))
  exact hs.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds hv') (Eventually.of_forall hv)

end ClosedChoice
end
end AHT.Power
