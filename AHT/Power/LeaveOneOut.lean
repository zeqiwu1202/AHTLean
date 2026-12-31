import AHT.Power.Terminal

/-!
# Leave-one-out directions

An independent random direction may be inserted in a bound that only
holds for each deterministic unit vector. The family of relevant lower
endpoints is finite. Integrating the sections of the joint event avoids
selecting versions of conditional probabilities.
-/

namespace AHT.Power

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω E ι Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {P : Measure Ω} [IsProbabilityMeasure P] {b δ G : ℝ} {n : ℕ}

theorem independent_direction [Countable ι] {v : Ω → E} {W : Ω → ι → E}
    (hv : Measurable v) (hw : Measurable W) (hi : IndepFun v W P)
    (hδ : 0 ≤ δ)
    (ht : ∀ a : E, ‖a‖ = 1 → P.real {ω | ∃ j, b < |⟪a,W ω j⟫|} ≤ δ) :
    P.real {ω | ∃ j, ‖v ω‖ * b < |⟪v ω,W ω j⟫|} ≤ δ := by
  let A := {z : E × (ι → E) | ∃ j, ‖z.1‖ * b < |⟪z.1,z.2 j⟫|}
  have hm : MeasurableSet A := by
    rw [show A = ⋃ j : ι, {z : E × (ι → E) | ‖z.1‖ * b < |⟪z.1,z.2 j⟫|} by
      ext z; simp [A]]
    apply MeasurableSet.iUnion
    intro j
    have hx : Measurable (fun z : E × (ι → E) => z.2 j) :=
      (measurable_pi_apply _).comp measurable_snd
    have hj : Measurable (fun z : E × (ι → E) => |⟪z.1,z.2 j⟫|) := by
      simp only [← Real.norm_eq_abs]
      exact (measurable_fst.stronglyMeasurable.inner (𝕜 := ℝ) hx.stronglyMeasurable).measurable.norm
    exact measurableSet_lt (measurable_fst.norm.mul measurable_const) hj
  have hs (a : E) : P.map W (Prod.mk a ⁻¹' A) ≤ ENNReal.ofReal δ := by
    have ha : Measurable (Prod.mk a : (ι → E) → E × (ι → E)) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply hw (hm.preimage ha)]
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) hδ).mpr
    by_cases ha₀ : a = 0
    · subst a
      simp [A,hδ]
    have hp := norm_pos_iff.mpr ha₀
    have hu : ‖‖a‖⁻¹ • a‖ = 1 := by
      rw [norm_smul,norm_inv,Real.norm_of_nonneg hp.le,inv_mul_cancel₀ hp.ne']
    refine (measureReal_mono ?_ (measure_ne_top P _)).trans (ht _ hu)
    rintro ω ⟨j,hj⟩
    refine ⟨j,?_⟩
    rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_eq_div,lt_div_iff₀' hp]
    exact hj
  change P.real ((fun ω => (v ω,W ω)) ⁻¹' A) ≤ δ
  apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) hδ).mp
  rw [← Measure.map_apply (hv.prodMk hw) hm,hi.map_prod_eq_prod_map_map
    hv.aemeasurable hw.aemeasurable, Measure.prod_apply hm]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal δ) hs).trans ?_
  rw [lintegral_const,Measure.map_apply hv MeasurableSet.univ,Set.preimage_univ,
    measure_univ,mul_one]

variable {z : Fin n → Ω → Z} {w : Z → E} {f : ι → Z → E}

def omitted (z : Fin n → Ω → Z) (f : ι → Z → E) (i : Fin n) (ω : Ω) (j : ι) :=
  ∑ k ∈ Finset.univ.erase i, f j (z k ω)

omit [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P] in
theorem omitted_indep [MeasurableAdd₂ E]
    (hz : ∀ i, Measurable (z i)) (hi : iIndepFun z P) (hw : Measurable w)
    (hf : ∀ j, Measurable (f j)) (i : Fin n) :
    IndepFun (w ∘ z i) (omitted z f i) P := by
  let T := Finset.univ.erase i
  let ii : ({i} : Finset (Fin n)) := ⟨i,Finset.mem_singleton_self _⟩
  let F := fun x : T → Z => fun j => ∑ k : T, f j (x k)
  have hm : Measurable F := measurable_pi_iff.mpr fun j =>
    Finset.measurable_fun_sum _ (fun k _ => (hf j).comp (measurable_pi_apply k))
  have he : omitted z f i = F ∘ (fun ω (k : T) => z k.val ω) := by
    funext ω j
    exact (Finset.sum_attach T (fun k => f j (z k ω))).symm
  rw [he]
  have hd : Disjoint ({i} : Finset (Fin n)) T := by simp [T]
  exact (hi.indepFun_finset {i} T hd hz).comp (hw.comp (measurable_pi_apply ii)) hm

theorem leave_one_out [Countable ι]
    (hz : ∀ i, Measurable (z i)) (hi : iIndepFun z P) (hw : Measurable w)
    (hf : ∀ j, Measurable (f j)) (hg : ∀ u, ‖w u‖ ≤ G) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (ht : ∀ i, ∀ a : E, ‖a‖ = 1 → P.real {ω | ∃ j, b < |⟪a,omitted z f i ω j⟫|} ≤ δ) :
    P.real {ω | ∃ i j, G * b < |⟪w (z i ω),omitted z f i ω j⟫|} ≤ n * δ := by
  let A := fun i => {ω | ∃ j, ‖w (z i ω)‖ * b < |⟪w (z i ω),omitted z f i ω j⟫|}
  have he (i : Fin n) : P.real (A i) ≤ δ := by
    have hm : Measurable (omitted z f i) := measurable_pi_iff.mpr fun j =>
      Finset.measurable_fun_sum _ (fun k _ => (hf j).comp (hz k))
    exact independent_direction (hw.comp (hz i)) hm (omitted_indep hz hi hw hf i) hδ (ht i)
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans
    ((measureReal_iUnion_fintype_le A).trans ((Finset.sum_le_sum (fun i _ => he i)).trans ?_))
  · rintro ω ⟨i,j,hj⟩
    exact Set.mem_iUnion.mpr ⟨i,j,lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hg _) hb) hj⟩
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

end
end AHT.Power
