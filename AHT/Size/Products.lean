import AHT.Size.Contraction

/-! # Product moments on the five surviving edge patterns -/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size.Graph.Sample

variable {n : ℕ} {Ω V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace Ω] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → V} {G J : ℝ}
  {a b c d : Fin n}

theorem disjoint (h : Sample P X G J) (hd : [a,b,c,d].Nodup) :
    (∫ ω, ⟪X a ω,X b ω⟫ * (⟪X a ω,X b ω⟫ * (⟪X c ω,X d ω⟫ * ⟪X c ω,X d ω⟫)) ∂P) = J^2 := by
  simp at hd
  have h1 := h.contract (a := a) (v := b) (b := a) (by grind) (by grind)
    [(c,d), (c,d)] (by simp; grind)
  have h2 := h.contract (a := c) (v := d) (b := c) (by grind) (by grind)
    [(a,a)] (by simp; grind)
  simp only [terms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    dot, sample] at h1 h2
  rw [h1, ← h.loop (a := a) (b := c) (by grind)]
  convert h2 using 1
  · apply integral_congr_ae
    exact Eventually.of_forall (fun _ => by ring)
  · apply integral_congr_ae
    exact Eventually.of_forall (fun _ => by ring)

theorem cycle (h : Sample P X G J) (hd : [a,b,c,d].Nodup) :
    (∫ ω, ⟪X a ω,X b ω⟫ * (⟪X b ω,X c ω⟫ * (⟪X c ω,X d ω⟫ * ⟪X d ω,X a ω⟫)) ∂P) = J := by
  simp at hd
  have h1 := h.contract (a := a) (v := b) (b := c) (by grind) (by grind)
    [(c,d), (d,a)] (by simp; grind)
  have h2 := h.contract (a := a) (v := d) (b := c) (by grind) (by grind)
    [(a,c)] (by simp; grind)
  simp only [terms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    dot, sample] at h1 h2
  simp_rw [real_inner_comm (X c _) (X b _), real_inner_comm (X a _) (X d _)]
  simp_rw [real_inner_comm (X a _) (X d _)] at h1
  rw [h1, ← h.pair (a := a) (b := c) (by grind)]
  convert h2 using 1
  · apply integral_congr_ae
    exact Eventually.of_forall (fun _ => by ring)
  · simp only [sq]

theorem shared (h : Sample P X G J) (hd : [a,b,c].Nodup) :
    |∫ ω, ⟪X a ω,X b ω⟫ * (⟪X a ω,X b ω⟫ * (⟪X a ω,X c ω⟫ * ⟪X a ω,X c ω⟫)) ∂P| ≤
      G^2 * J := by
  simp at hd
  have h1 := h.contract (a := a) (v := b) (b := a) (by grind) (by grind)
    [(a,c), (a,c)] (by simp; grind)
  have h2 := h.contract (a := a) (v := c) (b := a) (by grind) (by grind)
    [(a,a)] (by simp; grind)
  have hi := h.integrable_terms [(a,a)]
  simp only [terms, Function.comp_def, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, dot, sample] at h1 h2 hi
  rw [h1]
  have hh : (∫ ω, ⟪X a ω,X a ω⟫ * (⟪X a ω,X c ω⟫ * ⟪X a ω,X c ω⟫) ∂P) =
      ∫ ω, ⟪X a ω,X a ω⟫ ^ 2 ∂P := by
    convert h2 using 1
    · apply integral_congr_ae
      exact Eventually.of_forall (fun _ => by ring)
    · simp only [sq]
  rw [hh, abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  have hb (ω : Ω) : ⟪X a ω,X a ω⟫ ∈ Set.Icc (0 : ℝ) (G^2) := by
    rw [real_inner_self_eq_norm_sq]
    exact ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (h.bound a ω) 2⟩
  have hu := Moments.bounded_second hi hb
  simpa only [real_inner_self_eq_norm_sq, h.norm_sq] using hu

theorem edge_power (h : Sample P X G J) (hab : a ≠ b) (m : ℕ) :
    |∫ ω, ⟪X a ω,X b ω⟫ ^ (m + 2) ∂P| ≤ (G^2)^m * J := by
  have hi := h.integrable_terms [(a,b), (a,b)]
  simp only [terms, Function.comp_def, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, dot, sample, ← sq] at hi
  refine (abs_integral_le_integral_abs).trans ?_
  have hb (ω : Ω) : |⟪X a ω,X b ω⟫ ^ (m + 2)| ≤ (G ^ 2) ^ m * ⟪X a ω,X b ω⟫ ^ 2 := by
    rw [abs_pow, pow_add, sq_abs]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
      (h.dot_bound (a,b) ω) m) (sq_nonneg _)
  refine (integral_mono_of_nonneg (Eventually.of_forall (fun _ => abs_nonneg _))
    (hi.const_mul _) (Eventually.of_forall hb)).trans ?_
  rw [integral_const_mul, h.pair hab]


theorem edge_third (h : Sample P X G J) (hab : a ≠ b) :
    |∫ ω, ⟪X a ω,X b ω⟫ ^ 3 ∂P| ≤ G^2 * J := by
  let f := fun ω => ⟪X a ω,X b ω⟫
  have hm : Measurable f :=
    ((h.meas a).stronglyMeasurable.inner (𝕜 := ℝ) (h.meas b).stronglyMeasurable).measurable
  have h₂ : MemLp f 2 P :=
    (memLp_const (G^2)).mono' hm.aestronglyMeasurable
      (.of_forall fun ω => by rw [Real.norm_eq_abs]; exact h.dot_bound (a,b) ω)
  have h₄ : MemLp (fun ω => f ω ^ 2) 2 P :=
    (memLp_const ((G^2)^2)).mono' (hm.pow_const 2).aestronglyMeasurable
      (.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (h.dot_bound (a,b) ω) 2)
  have hs : (∫ ω, f ω ^ 2 ∂P) = J := h.pair hab
  have hj : 0 ≤ J := hs ▸ integral_nonneg fun ω => sq_nonneg (f ω)
  have hf : (∫ ω, (f ω ^ 2)^2 ∂P) ≤ (G^2)^2 * J := by
    simp_rw [← pow_mul (f _) 2 2]
    exact (le_abs_self _).trans (h.edge_power hab 2)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (μ := P) (f := fun ω => |f ω|) (g := fun ω => f ω ^ 2)
    (.of_forall fun _ => abs_nonneg _) (.of_forall fun _ => sq_nonneg _)
    (by simpa using h₂.abs) (by simpa using h₄)
  simp only [← Real.sqrt_eq_rpow,Real.rpow_two,sq_abs,hs] at hcs
  refine abs_integral_le_integral_abs.trans ?_
  change (∫ ω, |f ω ^ 3| ∂P) ≤ _
  simp_rw [show ∀ t : ℝ, |t^3| = |t| * t^2 by
    intro t; rw [show t^3 = t*t^2 by ring,abs_mul,abs_of_nonneg (sq_nonneg t)]]
  refine hcs.trans ((mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hf)
    (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _),mul_left_comm,
    Real.mul_self_sqrt hj]

theorem triangle (h : Sample P X G J) (hd : [a,b,c].Nodup) :
    |∫ ω, ⟪X a ω,X b ω⟫ * (⟪X a ω,X b ω⟫ * (⟪X a ω,X c ω⟫ * ⟪X b ω,X c ω⟫)) ∂P| ≤
      G^2 * J := by
  simp at hd
  have h1 := h.contract (a := a) (v := c) (b := b) (by grind) (by grind)
    [(a,b), (a,b)] (by simp; grind)
  simp only [terms, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    dot, sample] at h1
  have he : (∫ ω, ⟪X a ω,X b ω⟫ * (⟪X a ω,X b ω⟫ * (⟪X a ω,X c ω⟫ * ⟪X b ω,X c ω⟫)) ∂P) =
      ∫ ω, ⟪X a ω,X b ω⟫ ^ (1 + 2) ∂P := by
    convert h1 using 1 <;> apply integral_congr_ae <;> exact Eventually.of_forall (fun _ => by ring)
  rw [he]
  exact h.edge_third (by grind)

theorem pattern4 (h : Sample P X G J) {s : Finset (Fin n)} {q : Quad (Fin n)}
    (hs : s.card = 4) (hq : q ∈ survive s) :
    (∫ ω, monomial q (sample X ω) ∂P) = if repeated q then J^2 else J := by
  obtain ⟨i,j,k,l,hN,hL⟩ := shape_four hs hq
  simp_rw [fun ω => perm_monomial (sample X ω) hL]
  by_cases hr : repeated q
  · simp only [shape4, if_pos hr, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, dot_link, sample]
    exact h.disjoint hN
  · simp only [shape4, if_neg hr, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      mul_one, dot_link, sample]
    exact h.cycle hN

theorem pattern3 (h : Sample P X G J) {s : Finset (Fin n)} {q : Quad (Fin n)}
    (hs : s.card = 3) (hq : q ∈ survive s) :
    |∫ ω, monomial q (sample X ω) ∂P| ≤ G^2 * J := by
  obtain ⟨i,j,k,r,hN,hL⟩ := shape_three hs hq
  simp_rw [fun ω => perm_monomial (sample X ω) hL]
  cases r <;> simp [shape3, dot_link, sample]
  · exact h.triangle hN
  · exact h.shared hN

theorem pattern2 (h : Sample P X G J) {s : Finset (Fin n)} {q : Quad (Fin n)}
    (hs : s.card = 2) (hq : q ∈ survive s) :
    |∫ ω, monomial q (sample X ω) ∂P| ≤ (G^2)^2 * J := by
  obtain ⟨i,j,hN,hL⟩ := shape_two hs hq
  simp_rw [fun ω => perm_monomial (sample X ω) hL]
  simp only [shape2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      dot_link, sample]
  convert h.edge_power hN 2 using 3
  funext ω
  ring

theorem patterns [CompleteSpace V] (h : Sample P X G J) {C : ℝ}
    (hJ : 0 < J) (hC : 1 ≤ C) (hG : G^2 ≤ C * J) :
    Patterns univ (fun q => ∫ ω, monomial q (sample X ω) ∂P) J (C^2) := by
  refine ⟨fun q _ _ hi => h.leaf q hi, fun _ ht _ hq =>
    h.pattern4 (mem_powersetCard.mp ht).2 hq, ?_, ?_⟩
  · intro t ht q hq
    refine (h.pattern3 (mem_powersetCard.mp ht).2 hq).trans ?_
    have hu : G^2 ≤ C^2 * J :=
      hG.trans (mul_le_mul_of_nonneg_right (by nlinarith) hJ.le)
    exact (mul_le_mul_of_nonneg_right hu hJ.le).trans (le_of_eq (by ring))
  · intro t ht q hq
    refine (h.pattern2 (mem_powersetCard.mp ht).2 hq).trans ?_
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) hG 2) hJ.le).trans
      (le_of_eq (by ring))


/-- The operator-projected, standardized sample vectors determine all
single-product inputs of the fourth-moment expansion. -/
theorem oracle_expansion [CompleteSpace V] {E : Experiment} {i : ℕ}
    {Z : Fin n → E.Ω → V} (h : Sample E.P Z G J) {C : ℝ}
    (hJ : 0 < J) (hC : 1 ≤ C) (hG : G^2 ≤ C * J)
    (ho : E.oracle i = fun ω =>
      (∑ k, ∑ l ∈ univ.erase k, ⟪Z k ω,Z l ω⟫) / (n * √J)) :
    Moments.Expansion n J (C^2) (Marginal.fourth E i) := by
  let H (e : Edge (Fin n)) (ω : E.Ω) := dot (sample Z ω) e
  have he : E.oracle i = statistic univ H J := by
    rw [ho]
    funext ω
    have hs (k l : Fin n) : H (k,l) ω = H (l,k) ω := real_inner_comm _ _
    have hu := ordered_pairs univ (fun e => H e ω) hs
    rw [statistic, card_univ, Fintype.card_fin, ← hu]
    rfl
  exact from_products (H := H) (E := E) hJ.le (fun q _ => h.integral_monomial q) he (h.patterns hJ hC hG)

end AHT.Size.Graph.Sample
