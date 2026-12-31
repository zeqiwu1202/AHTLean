import AHT.Applications.Design.Limits

/-! Existence of mixed-logit inverse demand. The componentwise
supremum of quality vectors with excess supply clears every market. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design.Logit

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {F : Ω → I → ℝ} {q x y : I → ℝ}


theorem order (hF : Measurable F) (h : market μ F x ≤ market μ F y) : x ≤ y := by
  intro i
  by_contra! hi
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun k => x k - y k)
    ⟨i,Finset.mem_univ i⟩
  have hm k := hj k (Finset.mem_univ k)
  have ha : market μ F y j < market μ F x j :=
    integral_strict (integrable μ hF _ _) (integrable μ hF _ _)
      (fun ω => stronger (by linarith [hm i]) hm (F ω))
  exact (h j).not_gt ha

theorem scale_mono (h : x ≤ y) : scale x ≤ scale y :=
  add_le_add le_rfl (Finset.sum_le_sum fun j _ => exp_le_exp.mpr (h j))

theorem compare (hF : Measurable F) (h : x ≤ y) (i : I) :
    exp (x i-y i) * market μ F y i ≤ market μ F x i := by
  rw [market,market,← integral_const_mul]
  apply integral_mono ((integrable μ hF _ _).const_mul _) (integrable μ hF _ _)
  intro ω
  dsimp only
  rw [share,share,← mul_div_assoc,← exp_add]
  rw [show x i-y i + (y+F ω) i = (x+F ω) i by simp only [Pi.add_apply]; ring]
  exact div_le_div_of_nonneg_left (exp_pos _).le (scale_pos _)
    (scale_mono (add_le_add h le_rfl))

def step (μ : Measure Ω) (F : Ω → I → ℝ) (q x : I → ℝ) (i : I) :=
  x i + log (q i / market μ F x i)

theorem step_iff (hF : Measurable F) (hq : ∀ i, 0 < q i) (i : I) :
    x i ≤ step μ F q y i ↔ exp (x i-y i) * market μ F y i ≤ q i := by
  have hp := (properties μ hF y).1 i
  rw [step,← sub_le_iff_le_add',le_log_iff_exp_le (div_pos (hq i) hp),le_div_iff₀ hp]

theorem clearing (hF : Measurable F) (hq : ∀ i, 0 < q i) (hs : ∑ i, q i < 1) :
    ∃ x, market μ F x = q := by
  let S := {x | market μ F x ≤ q}
  have hne : S.Nonempty := by
    have h (i : I) : ∀ᶠ n : ℕ in atTop, (∫ ω, cap n (F ω i) ∂μ) < q i :=
      (cap_zero ((measurable_pi_apply i).comp hF)).eventually (gt_mem_nhds (hq i))
    obtain ⟨n,hn⟩ := (eventually_all.mpr h).exists
    exact ⟨fun _ => -(n:ℝ),fun i => (inside_tail hF _ i n le_rfl).trans (hn i).le⟩
  obtain ⟨n,hn⟩ := universal_upper (μ := μ) hF (sub_pos.mpr hs)
  let u (i : I) := sSup ((fun x : I → ℝ => x i) '' S)
  have he (x : I → ℝ) (hx : x ∈ S) : x ≤ u := by
    intro i
    apply le_csSup _ (mem_image_of_mem _ hx)
    refine ⟨n,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact (hn y (sub_le_sub le_rfl (Finset.sum_le_sum (fun j _ => hy j))) i).le
  have ht : u ≤ step μ F q u := by
    intro i
    apply csSup_le (hne.image _)
    rintro _ ⟨x,hx,rfl⟩
    exact (step_iff hF hq i).mpr ((compare hF (he x hx) i).trans (hx i))
  have ht' : step μ F q u ∈ S := by
    intro i
    have hh : exp (u i-step μ F q u i)*market μ F (step μ F q u) i ≤ market μ F u i :=
      compare hF ht i
    have hp := (properties μ hF u).1 i
    rw [step,sub_add_cancel_left,exp_neg,exp_log (div_pos (hq i) hp),inv_div] at hh
    field_simp at hh
    exact (div_le_one (hq i)).mp hh
  have hf := le_antisymm (he _ ht') ht
  refine ⟨u,funext fun i => ?_⟩
  have ha := congrFun hf i
  have hp := (properties μ hF u).1 i
  rw [step,add_eq_left] at ha
  have hb := exp_log (div_pos (hq i) hp)
  rw [ha,exp_zero,eq_div_iff hp.ne',one_mul] at hb
  exact hb

end AHT.Applications.Design.Logit
