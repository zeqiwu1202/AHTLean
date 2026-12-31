import AHT.UpperBound.CellAverage

/-! Symmetrization for a countable family. The proof uses a ghost
sample, coordinatewise swaps, then averaging over independent signs. -/
open MeasureTheory Filter
noncomputable section
namespace AHT.Empirical
variable {Ω I : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f : I → Ω → ℝ} {B : ℝ}

theorem transport_integral {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {ν : Measure X} {π : Measure Y} {e : X → Y} (he : MeasurePreserving e ν π)
    {g : Y → ℝ} (hg : Measurable g) : ∫ x, g (e x) ∂ν = ∫ y, g y ∂π := by
  rw [← integral_map he.measurable.aemeasurable hg.aestronglyMeasurable, he.map_eq]

omit [MeasurableSpace Ω] in
theorem sum_le_supSum (hb : ∀ i z, |f i z| ≤ B) (n : ℕ) (x : Fin n → Ω) (i : I) :
    |∑ k, f i (x k)| ≤ supSum f n x :=
  le_ciSup ⟨n*B, by rintro _ ⟨j,rfl⟩; exact bound_sum hb n x j⟩ i

def difference (f : I → Ω → ℝ) (i : I) (w : Ω × Ω) := f i w.1 - f i w.2

theorem difference_meas (hm : ∀ i, Measurable (f i)) (i : I) : Measurable (difference f i) :=
  ((hm i).comp measurable_fst).sub ((hm i).comp measurable_snd)

omit [MeasurableSpace Ω] in
theorem difference_bound (hb : ∀ i z, |f i z| ≤ B) (i : I) (w : Ω × Ω) :
    |difference f i w| ≤ 2*B := by
  rw [difference, two_mul]
  exact (abs_sub _ _).trans (add_le_add (hb i _) (hb i _))

variable [Countable I] [Nonempty I]

theorem ghost_sample (hm : ∀ i, Measurable (f i)) (hb : ∀ i z, |f i z| ≤ B) (n : ℕ) :
    (∫ x, supSum (center μ f) n x ∂iid μ n) ≤
    ∫ u, supSum (difference f) n u ∂iid (μ.prod μ) n := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Ω Ω (Fin n)
  have he : MeasurePreserving e (iid (μ.prod μ) n) ((iid μ n).prod (iid μ n)) :=
    measurePreserving_arrowProdEquivProdArrow _ _ _ _ _
  let g := supSum (difference f) n
  have hg := supSum_integrable (difference_meas hm) (difference_bound hb) n (iid (μ.prod μ) n)
  have hi : Integrable (g ∘ e.symm) ((iid μ n).prod (iid μ n)) :=
    ((he.symm).integrable_comp hg.aestronglyMeasurable).mpr hg
  have hc (i : I) : Measurable (center μ f i) := (hm i).sub measurable_const
  have hr : (∫ u, g u ∂iid (μ.prod μ) n) =
      ∫ x, ∫ y, g (e.symm (x,y)) ∂iid μ n ∂iid μ n :=
    ((he.symm).integral_comp e.symm.measurableEmbedding g).symm.trans (integral_prod _ hi)
  rw [hr]
  apply integral_mono_ae (supSum_integrable hc (norm_center hb) n _) hi.integral_prod_left
  filter_upwards [hi.prod_right_ae] with x hx
  apply ciSup_le
  intro i
  have hf : Integrable (f i) μ := (integrable_const B).mono' (hm i).aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb i z)
  let d (k : Fin n) (y : Fin n → Ω) := f i (x k) - f i (y k)
  have hd (k : Fin n) : Integrable (d k) (iid μ n) := by
    have h := measurePreserving_eval (fun _ : Fin n => μ) k
    exact (integrable_const _).sub ((h.integrable_comp hf.aestronglyMeasurable).mpr hf)
  have hj (k : Fin n) : (∫ y, d k y ∂iid μ n) = center μ f i (x k) := by
    have h := measurePreserving_eval (fun _ : Fin n => μ) k
    have ha : Integrable (fun y => f i (y k)) (iid μ n) :=
      (h.integrable_comp hf.aestronglyMeasurable).mpr hf
    unfold d
    rw [integral_sub (integrable_const _) ha,
      show (∫ y, f i (y k) ∂iid μ n) = ∫ z, f i z ∂μ from transport_integral h (hm i)]
    simp [center]
  have hh : (∫ y, ∑ k, d k y ∂iid μ n) = ∑ k, center μ f i (x k) := by
    rw [integral_finsetSum _ (fun k _ => hd k)]
    simp_rw [hj]
  rw [← hh]
  exact abs_integral_le_integral_abs.trans
    (integral_mono (integrable_finsetSum _ (fun k _ => hd k)).abs hx
      (fun y => sum_le_supSum (difference_bound hb) n (e.symm (x,y)) i))


def signed (f : I → Ω → ℝ) (i : I) (z : Ω × Bool) := sign z.2 * f i z.1

omit [Countable I] [Nonempty I] in
theorem signed_meas (hm : ∀ i, Measurable (f i)) (i : I) : Measurable (signed f i) :=
  (sign_meas.comp measurable_snd).mul ((hm i).comp measurable_fst)

omit [MeasurableSpace Ω] [Countable I] [Nonempty I] in
theorem signed_bound (hb : ∀ i z, |f i z| ≤ B) (i : I) (u : Ω × Bool) : |signed f i u| ≤ B := by
  rw [signed, abs_mul, abs_sign, one_mul]
  exact hb i _

private def flipPair (b : Bool) : Ω × Ω → Ω × Ω := if b then id else Prod.swap

private theorem flip_preserves (b : Bool) :
    MeasurePreserving (flipPair b) (μ.prod μ) (μ.prod μ) := by
  cases b
  · exact Measure.measurePreserving_swap
  · exact MeasurePreserving.id _

theorem swap_bound (hm : ∀ i, Measurable (f i)) (hb : ∀ i z, |f i z| ≤ B)
    {n : ℕ} (b : Fin n → Bool) :
    (∫ w, supSum (difference f) n w ∂iid (μ.prod μ) n) ≤
    2 * ∫ x, supSum (signed f) n (fun k => (x k,b k)) ∂iid μ n := by
  let A (x : Fin n → Ω) := supSum (signed f) n (fun k => (x k,b k))
  have hmA : Measurable A := (supSum_meas (signed_meas hm) n).comp
    (measurable_pi_lambda _ fun k => (measurable_pi_apply k).prodMk measurable_const)
  have hiA : Integrable A (iid μ n) := by
    refine (integrable_const (n*B)).mono' hmA.aestronglyMeasurable ?_
    filter_upwards with x
    unfold A
    rw [Real.norm_of_nonneg (supSum_nonneg _ _ _)]
    exact ciSup_le (bound_sum (signed_bound hb) _ _)
  have h₁ : MeasurePreserving (fun w : Fin n → Ω × Ω => fun k => (w k).1)
      (iid (μ.prod μ) n) (iid μ n) :=
    measurePreserving_pi _ _ (f := fun _ => Prod.fst) (fun _ => measurePreserving_fst)
  have h₂ : MeasurePreserving (fun w : Fin n → Ω × Ω => fun k => (w k).2)
      (iid (μ.prod μ) n) (iid μ n) :=
    measurePreserving_pi _ _ (f := fun _ => Prod.snd) (fun _ => measurePreserving_snd)
  have h₃ : MeasurePreserving (fun w : Fin n → Ω × Ω => fun k => flipPair (b k) (w k))
      (iid (μ.prod μ) n) (iid (μ.prod μ) n) := measurePreserving_pi (fun _ : Fin n => μ.prod μ) (fun _ => μ.prod μ)
    (fun k => flip_preserves μ (b k))
  rw [← transport_integral h₃ (supSum_meas (difference_meas hm) n)]
  have he (w : Fin n → Ω × Ω) :
      supSum (difference f) n (fun k => flipPair (b k) (w k)) ≤
      A (fun k => (w k).1) + A (fun k => (w k).2) := by
    apply ciSup_le
    intro i
    have hw (k : Fin n) : difference f i (flipPair (b k) (w k)) =
        signed f i ((w k).1, b k) - signed f i ((w k).2, b k) := by
      cases hk : b k <;> simp [flipPair, difference, signed, sign]
      ring
    simp_rw [hw, Finset.sum_sub_distrib]
    exact (abs_sub _ _).trans (add_le_add
      (sum_le_supSum (signed_bound hb) n (fun k => ((w k).1,b k)) i)
      (sum_le_supSum (signed_bound hb) n (fun k => ((w k).2,b k)) i))
  have ha : Integrable (fun w : Fin n → Ω × Ω => A (fun k => (w k).1)) (iid (μ.prod μ) n) :=
    (h₁.integrable_comp hmA.aestronglyMeasurable).mpr hiA
  have hb' : Integrable (fun w : Fin n → Ω × Ω => A (fun k => (w k).2)) (iid (μ.prod μ) n) :=
    (h₂.integrable_comp hmA.aestronglyMeasurable).mpr hiA
  have hc := integral_mono_of_nonneg (.of_forall fun _ => supSum_nonneg _ _ _)
    (ha.add hb') (.of_forall he)
  simp only [Pi.add_apply] at hc
  rw [integral_add ha hb', transport_integral h₁ hmA, transport_integral h₂ hmA, ← two_mul] at hc
  exact hc


/-- The factor of two follows from the two marginals
of the swapped pair. There is no symmetrization axiom. -/
theorem symmetrization (hm : ∀ i, Measurable (f i)) (hb : ∀ i z, |f i z| ≤ B) (n : ℕ) :
    (∫ x, supSum (center μ f) n x ∂iid μ n) ≤
      2 * ∫ u, supSum (signed f) n u ∂iid (μ.prod coin) n := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow Ω Bool (Fin n)
  have he : MeasurePreserving e (iid (μ.prod coin) n) ((iid μ n).prod (iid coin n)) :=
    measurePreserving_arrowProdEquivProdArrow _ _ _ _ _
  let g := supSum (signed f) n
  have hg := supSum_integrable (signed_meas hm) (signed_bound hb) n (iid (μ.prod coin) n)
  have hi : Integrable (g ∘ e.symm) ((iid μ n).prod (iid coin n)) :=
    (he.symm.integrable_comp hg.aestronglyMeasurable).mpr hg
  have hr : (∫ u, g u ∂iid (μ.prod coin) n) =
      ∫ b, ∫ x, g (e.symm (x,b)) ∂iid μ n ∂iid coin n :=
    (he.symm.integral_comp e.symm.measurableEmbedding g).symm.trans (integral_prod_symm _ hi)
  apply (ghost_sample μ hm hb n).trans
  rw [hr, ← integral_const_mul]
  have hu := integral_mono (μ := iid coin n) (integrable_const _)
    (hi.integral_prod_right.const_mul 2) (fun b => swap_bound μ hm hb b)
  simpa only [integral_const, probReal_univ, one_smul] using hu

end AHT.Empirical
