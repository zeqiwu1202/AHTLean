import AHT.Applications.Design.Inverse

/-! Range of the focal inverse quality when only its own observed
log share ratio varies. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design.Logit

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → I → ℝ} {q x y : I → ℝ}


variable [DecidableEq I]

def move (v : I → ℝ) (i : I) (t : ℝ) := Function.update v i t

theorem scale_move (v : I → ℝ) (i : I) (t : ℝ) :
    scale (move v i t) = scale v - exp (v i) + exp t := by
  have he : (∑ j ∈ Finset.univ.erase i, exp (move v i t j)) =
      ∑ j ∈ Finset.univ.erase i, exp (v j) := by
    exact Finset.sum_congr rfl (fun j hj => by simp [move,(Finset.mem_erase.mp hj).1])
  rw [scale,scale,← Finset.add_sum_erase _ (fun j => exp (move v i t j)) (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => exp (v j)) (Finset.mem_univ i),he]
  simp only [move,Function.update_self]
  ring

theorem small_share (v : I → ℝ) (i : I) {p : ℝ} (hp : 0 < p) :
    ∃ t ≤ v i, share (move v i t) i < p := by
  let t := min (v i) (log p-1)
  refine ⟨t,min_le_left _ _,?_⟩
  rw [share,show move v i t i = t from Function.update_self ..]
  exact (div_le_self (exp_pos _).le (show 1 ≤ scale (move v i t) from
    le_add_of_nonneg_right (by positivity))).trans_lt ((lt_log_iff_exp_lt hp).mp
      (by unfold t; linarith [min_le_right (v i) (log p-1)]))

theorem large_share (v : I → ℝ) (i : I) {p : ℝ} (hp : p < 1) (hn : 0 ≤ p) :
    ∃ t, p < share (move v i t) i := by
  have h := scale_pos v
  let t := log (scale v / (1-p))
  have hs : 0 < 1-p := by linarith
  have ht : exp t = scale v / (1-p) := exp_log (by positivity)
  have he := (eq_div_iff hs.ne').mp ht
  refine ⟨t,?_⟩
  rw [share,lt_div_iff₀ (scale_pos _),scale_move,
    show move v i t i = t from Function.update_self ..]
  nlinarith [exp_pos (v i)]

omit [DecidableEq I] in
theorem ceiling (μ : Measure Ω) [IsProbabilityMeasure μ] (hF : Measurable F) (i : I) (b : ℝ) :
    ∃ p ∈ Ico (0:ℝ) 1, ∀ x : I → ℝ, x i ≤ b → market μ F x i ≤ p := by
  let f (ω : Ω) := exp (b+F ω i)/(1+exp (b+F ω i))
  have hp (ω : Ω) : 0 < f ω := by unfold f; positivity
  have hl (ω : Ω) : f ω < 1 :=
    (div_lt_one (by positivity : 0 < 1+exp (b+F ω i))).mpr (by linarith)
  have hi : Integrable f μ := Integrable.of_bound (by
    apply Measurable.aestronglyMeasurable
    unfold f
    fun_prop) 1
    (.of_forall fun ω => (Real.norm_of_nonneg (hp ω).le).trans_le (hl ω).le)
  refine ⟨∫ ω, f ω ∂μ,⟨integral_nonneg (fun ω => (hp ω).le),?_⟩,?_⟩
  · simpa using integral_strict hi (integrable_const (1:ℝ)) hl
  intro x hx
  apply integral_mono (integrable μ hF x i) hi
  intro ω
  have he : exp ((x+F ω) i) ≤ exp (b+F ω i) := exp_le_exp.mpr (add_le_add hx le_rfl)
  have hle := Finset.single_le_sum (s := Finset.univ) (f := fun j => exp ((x+F ω) j))
    (fun _ _ => (exp_pos _).le) (Finset.mem_univ i)
  change share _ _ ≤ f ω
  unfold f
  rw [share,div_le_div_iff₀ (scale_pos _) (by positivity),scale]
  nlinarith [exp_pos (b+F ω i)]

theorem below_target (μ : Measure Ω) [IsProbabilityMeasure μ] (hF : Measurable F)
    (v : I → ℝ) (i : I) (b : ℝ) :
    ∃ t : ℝ, decode μ F (move v i t) i < b := by
  obtain ⟨n,hn⟩ := universal_upper (μ := μ) hF (one_div_pos.mpr (scale_pos v))
  let u := fun _ : I => (n:ℝ)
  have hu := (properties μ hF u).1 i
  obtain ⟨t,ht,he⟩ := small_share v i (mul_pos (exp_pos (b-u i)) hu)
  refine ⟨t,?_⟩
  let x := decode μ F (move v i t)
  have hx : market μ F x = share (move v i t) := decode_share μ hF _
  have hs : scale (move v i t) ≤ scale v := by
    rw [scale_move]; linarith [exp_le_exp.mpr ht]
  have hz : x ≤ u := fun j => (hn x (by
    rw [hx,outside_formula]
    exact one_div_le_one_div_of_le (scale_pos _) hs) j).le
  by_contra! hb
  have h := compare (μ := μ) hF hz i
  rw [hx] at h
  exact he.not_ge ((mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (sub_le_sub hb le_rfl)) hu.le).trans h)

theorem above_target (μ : Measure Ω) [IsProbabilityMeasure μ] (hF : Measurable F)
    (v : I → ℝ) (i : I) (b : ℝ) :
    ∃ t : ℝ, b < decode μ F (move v i t) i := by
  obtain ⟨p,hp,h⟩ := ceiling μ hF i b
  obtain ⟨t,ht⟩ := large_share v i hp.2 hp.1
  refine ⟨t,?_⟩
  by_contra! hb
  have hu := h _ hb
  rw [decode_share μ hF] at hu
  exact ht.not_ge hu

end AHT.Applications.Design.Logit
