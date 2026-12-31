import AHT.Power.OffDiagonal

/-!
# Second moments of canonical quadratic sums

A term indexed by two ordered pairs integrates to zero as soon as one
index occurs just once. We group the surviving terms by each original
ordered pair and its reversal. The final estimate uses the directional
variance bound with one observation held fixed.
-/

namespace AHT.Power

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {n : ℕ} {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Fin n → Ω → E} {G : ℝ}

structure CenteredSample (P : Measure Ω) (Z : Fin n → Ω → E) (G : ℝ) : Prop where
  meas : ∀ i, Measurable (Z i)
  indep : iIndepFun Z P
  centered : ∀ i, ∫ ω, Z i ω ∂P = 0
  bound : ∀ i ω, ‖Z i ω‖ ≤ G
  variance : ∀ i v, ∫ ω, ⟪v, Z i ω⟫^2 ∂P ≤ ‖v‖^2

namespace CenteredSample

omit [CompleteSpace E] in
theorem int (h : CenteredSample P Z G) (i : Fin n) : Integrable (Z i) P :=
  (integrable_const G).mono' (h.meas i).aestronglyMeasurable (.of_forall (h.bound i))

omit [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure P] in
theorem pair_bound (h : CenteredSample P Z G) (i j : Fin n) (ω : Ω) :
    |⟪Z i ω,Z j ω⟫| ≤ G^2 := by
  rw [sq]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (h.bound i ω) (h.bound j ω) (norm_nonneg _) ((norm_nonneg _).trans (h.bound i ω)))

omit [CompleteSpace E] in
theorem prod_int (h : CenteredSample P Z G) (i j k l : Fin n) :
    Integrable (fun ω => ⟪Z i ω,Z j ω⟫ * ⟪Z k ω,Z l ω⟫) P := by
  have hm (a b : Fin n) : StronglyMeasurable (fun ω => ⟪Z a ω,Z b ω⟫) :=
    (h.meas a).stronglyMeasurable.inner (h.meas b).stronglyMeasurable
  refine (integrable_const (G^2 * G^2)).mono'
    ((hm i j).mul (hm k l)).aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (h.pair_bound i j ω) (h.pair_bound k l ω) (abs_nonneg _) (sq_nonneg _)

/-- An unpaired index is independent of the entire remaining expression. -/
theorem singleton_zero (h : CenteredSample P Z G) {i j k l : Fin n}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) :
    ∫ ω, ⟪Z i ω,Z j ω⟫ * ⟪Z k ω,Z l ω⟫ ∂P = 0 := by
  let T := Finset.univ.erase i
  let jj : T := ⟨j,Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩⟩
  let kk : T := ⟨k,Finset.mem_erase.mpr ⟨hik.symm,Finset.mem_univ _⟩⟩
  let ll : T := ⟨l,Finset.mem_erase.mpr ⟨hil.symm,Finset.mem_univ _⟩⟩
  let W (ω : Ω) := ⟪Z k ω,Z l ω⟫ • Z j ω
  have hw : Integrable W P := by
    have hm : StronglyMeasurable W :=
      ((h.meas k).stronglyMeasurable.inner (h.meas l).stronglyMeasurable).smul
        (h.meas j).stronglyMeasurable
    refine (integrable_const (G^2 * G)).mono' hm.aestronglyMeasurable (.of_forall fun ω => ?_)
    rw [show W ω = _ from rfl,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul (h.pair_bound k l ω) (h.bound j ω) (norm_nonneg _) (sq_nonneg _)
  have hd : Disjoint ({i} : Finset (Fin n)) T := by simp [T]
  have hi : IndepFun (Z i) W P := by
    let ii : ({i} : Finset (Fin n)) := ⟨i,Finset.mem_singleton_self _⟩
    have ma (j : T) : StronglyMeasurable (fun z : T → E => z j) :=
      (measurable_pi_apply j).stronglyMeasurable
    have hm : Measurable (fun z : T → E => ⟪z kk,z ll⟫ • z jj) :=
      (((ma kk).inner (𝕜 := ℝ) (ma ll)).smul (ma jj)).measurable
    exact (h.indep.indepFun_finset {i} T hd h.meas).comp (measurable_pi_apply ii) hm
  have hv := hi.integral_bilin (𝕜 := ℝ) (h.int i) hw (innerSL ℝ)
  change (∫ ω, ⟪Z i ω,W ω⟫ ∂P) = ⟪∫ ω, Z i ω ∂P,∫ ω, W ω ∂P⟫ at hv
  simp only [h.centered,inner_zero_left,W,real_inner_smul_right] at hv
  simpa only [mul_comm] using hv

omit [CompleteSpace E] in
theorem pair_sq (h : CenteredSample P Z G) {i j : Fin n} (hij : i ≠ j) :
    ∫ ω, ⟪Z i ω,Z j ω⟫^2 ∂P ≤ G^2 := by
  let F := fun z : E × E => ⟪z.1,z.2⟫^2
  have hm : Measurable F :=
    ((measurable_fst.stronglyMeasurable.inner measurable_snd.stronglyMeasurable).pow 2).measurable
  have hp := (h.meas i).prodMk (h.meas j)
  have hi : Integrable F (P.map fun ω => (Z i ω,Z j ω)) := by
    rw [integrable_map_measure hm.aestronglyMeasurable hp.aemeasurable]
    simpa only [F,Function.comp_def,sq] using h.prod_int i j i j
  have he := (h.indep.indepFun hij).map_prod_eq_prod_map_map
    (h.meas i).aemeasurable (h.meas j).aemeasurable
  rw [he] at hi
  have hx : Integrable (fun v => ‖v‖^2) (P.map (Z i)) := by
    have hm' : Measurable fun v : E => ‖v‖^2 := measurable_norm.pow_const _
    rw [integrable_map_measure hm'.aestronglyMeasurable (h.meas i).aemeasurable]
    refine (integrable_const (G^2)).mono' (hm'.comp (h.meas i)).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (h.bound i ω) _
  change ∫ ω, F (Z i ω,Z j ω) ∂P ≤ G^2
  rw [← integral_map hp.aemeasurable hm.aestronglyMeasurable,he,integral_prod _ hi]
  refine (integral_mono_of_nonneg (.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _)
    hx (.of_forall fun v => ?_)).trans ?_
  · have hv : Measurable fun z => F (v,z) := hm.comp (measurable_const.prodMk measurable_id)
    dsimp only
    rw [integral_map (h.meas j).aemeasurable hv.aestronglyMeasurable]
    exact h.variance j v
  · have hm' : Measurable fun v : E => ‖v‖^2 := measurable_norm.pow_const _
    rw [integral_map (h.meas i).aemeasurable hm'.aestronglyMeasurable]
    exact (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (integrable_const (G^2)) (.of_forall fun ω =>
        pow_le_pow_left₀ (norm_nonneg _) (h.bound i ω) 2)).trans (by simp)

/-- Only the original pair and its reverse survive in the expansion. -/
theorem pair_product (h : CenteredSample P Z G) (p q : Fin n × Fin n)
    (hp : p.1 ≠ p.2) (hq : q.1 ≠ q.2) :
    (∫ ω, ⟪Z p.1 ω,Z p.2 ω⟫ * ⟪Z q.1 ω,Z q.2 ω⟫ ∂P) ≤
      (if q = p then G^2 else 0) + (if q = p.swap then G^2 else 0) := by
  obtain ⟨i,j⟩ := p
  obtain ⟨k,l⟩ := q
  dsimp only [Prod.swap] at *
  have hz : 0 ≤ (if (k,l) = (i,j) then G^2 else 0) +
      (if (k,l) = (j,i) then G^2 else 0) := by split_ifs <;> positivity
  by_cases hik : i = k
  · subst k
    by_cases hjl : j = l
    · subst l
      simpa [hp,sq] using h.pair_sq hp
    · rw [show (∫ ω, ⟪Z i ω,Z j ω⟫ * ⟪Z i ω,Z l ω⟫ ∂P) = 0 from ?_]
      · exact hz
      simp_rw [real_inner_comm (Z j _) (Z i _)]
      exact h.singleton_zero hp.symm hp.symm hjl
  · by_cases hil : i = l
    · subst l
      by_cases hjk : j = k
      · subst k
        simp_rw [real_inner_comm (Z i _) (Z j _)]
        simpa [hp,hp.symm,sq] using h.pair_sq hp
      · rw [show (∫ ω, ⟪Z i ω,Z j ω⟫ * ⟪Z k ω,Z i ω⟫ ∂P) = 0 from ?_]
        · exact hz
        simp_rw [real_inner_comm (Z j _) (Z i _)]
        exact h.singleton_zero hp.symm hjk hp.symm
    · exact (h.singleton_zero hp hik hil).le.trans hz

def pairs (n : ℕ) := Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem quadratic_pairs (z : Fin n → E) :
    quadratic z = ∑ p ∈ pairs n, ⟪z p.1,z p.2⟫ := by
  rw [quadratic,off_sum,pairs,Finset.sum_filter,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have he : Finset.univ.erase i = Finset.univ.filter (fun j : Fin n => i ≠ j) := by
    ext j
    simp [ne_comm]
  rw [he,Finset.sum_filter]

omit [CompleteSpace E] in
theorem quadratic_int (h : CenteredSample P Z G) :
    Integrable (fun ω => (quadratic (fun i => Z i ω))^2) P := by
  simp_rw [quadratic_pairs,sq,Finset.sum_mul_sum]
  exact integrable_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ =>
    h.prod_int p.1 p.2 q.1 q.2)

/-- The raw second moment is bounded by twice the number of ordered
pairs times the squared envelope. -/
theorem quadratic_variance (h : CenteredSample P Z G) :
    ∫ ω, (quadratic (fun i => Z i ω))^2 ∂P ≤ (n:ℝ)^2 * (2 * G^2) := by
  simp_rw [quadratic_pairs,sq,Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ fun q _ =>
    h.prod_int p.1 p.2 q.1 q.2)]
  have hcard : (pairs n).card ≤ n*n := by
    simpa [pairs] using (Finset.card_filter_le Finset.univ (fun p : Fin n × Fin n => p.1 ≠ p.2))
  refine (Finset.sum_le_card_nsmul _ _ (2*G^2) ?_).trans ?_
  · intro p hp
    rw [integral_finsetSum _ (fun q _ => h.prod_int p.1 p.2 q.1 q.2)]
    have hswap : p.swap ∈ pairs n := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(Finset.mem_filter.mp hp).2.symm⟩
    refine (Finset.sum_le_sum fun q hq => h.pair_product p q
      (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hq).2).trans ?_
    unfold pairs at hp hswap
    rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq',if_pos hp,if_pos hswap]
    linarith
  · rw [nsmul_eq_mul,← sq G]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

end CenteredSample
end
end AHT.Power
