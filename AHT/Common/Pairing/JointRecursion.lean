import AHT.Common.Pairing.JointCondition
import AHT.Common.Pairing.JointPoly

/-! The joint small-ball recursion in Proposition A.1, Step 8. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace AHT.Common.Pairing.Tree.Joint
variable {ι A K V : Type} [Fintype ι] [Fintype K] [Fintype A] [Nonempty A]
  [MeasurableSpace A] [TopologicalSpace A]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {P : Submodule ℝ C(Forest K ι A,ℝ)} (e : P ≃L[ℝ] V) (G : Set (Tree ι A))

def values (j : ℕ) (t : ℝ) : Set ℝ :=
  insert 0 {v | ∃ m : ℕ, m ≤ j ∧ ∃ f : P, ‖e f‖ = 1 ∧
    v = (Measure.pi fun _ : K => Q G m).real {x | |f.val x| ≤ t}}

def q (j : ℕ) (t : ℝ) := sSup (values e G j t)

theorem cap (j : ℕ) (t : ℝ) : 1 ∈ upperBounds (values e G j t) := by
  rintro v (rfl|⟨_,_,_,_,rfl⟩)
  · exact zero_le_one
  · exact measureReal_le_one

theorem nonneg (j : ℕ) (t : ℝ) : 0 ≤ q e G j t :=
  le_csSup ⟨1,cap e G j t⟩ (mem_insert _ _)

theorem upper (j : ℕ) (t : ℝ) : q e G j t ≤ 1 :=
  csSup_le (insert_nonempty _ _) (fun _ h => cap e G j t h)

theorem normalize {j : ℕ} (m : ℕ) (hm : m ≤ j) (f : P)
    {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) (hf : ρ ≤ ‖e f‖) :
    (Measure.pi fun _ : K => Q G m).real {x | |f.val x| ≤ t} ≤ q e G j (t/ρ) := by
  have h := hρ.trans_le hf
  let g : P := ‖e f‖⁻¹ • f
  have hg : ‖e g‖ = 1 := by
    unfold g; rw [map_smul,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity),inv_mul_cancel₀ h.ne']
  refine le_trans ?_ (le_csSup (s := values e G j (t/ρ)) ⟨1,cap e G j _⟩
    (Or.inr ⟨m,hm,g,hg,rfl⟩))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  change |‖e f‖⁻¹ * f.val x| ≤ t/ρ
  rw [abs_mul,abs_of_pos (by positivity),← div_eq_inv_mul]
  exact (div_le_div_of_nonneg_right hx h.le).trans
    (div_le_div_of_nonneg_left ht hρ hf)

variable [DecidableEq ι] [DiscreteTopology A] [BorelSpace A]
  [FiniteDimensional ℝ V]

def gamma (ι K A : Type) [Fintype ι] [Fintype K] [Fintype A] (p : ℝ) (h : ℕ) :=
  ((1-p)⁻¹)^cost ι K h * (1-((Fintype.card A : ℝ)⁻¹)^cost ι K h)

theorem recursion [Nonempty ι] (hs : JointStable P) :
    ∃ h : ℕ, 0 < h ∧ ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ G : Set (Tree ι A), MeasurableSet G → ∀ p : ℝ, 0 ≤ p → p < 1 →
    ∀ j : ℕ, Success G p j → ∀ t : ℝ, 0 < t → t < δ →
      q e G j t ≤ gamma ι K A p h * q e G j (t/ρ) := by
  obtain ⟨h,hh,δ,hd,hc⟩ := cylinder_all e
  let a := List.replicate h (Classical.choice (inferInstance : Nonempty ι))
  have ha : a.length = h := List.length_replicate
  obtain ⟨ρ,hr,hr',hl⟩ := lower_all e hs a
  refine ⟨h,hh,δ,ρ,hd,hr,hr',?_⟩
  intro G hg p hp hp' j H t ht ht'
  let b := ((Fintype.card A : ℝ)⁻¹)^cost ι K h
  have hb : 0 ≤ 1-b := sub_nonneg.mpr (pow_le_one₀ (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast (Fintype.card_pos (α := A)))))
  have hq := nonneg e G j (t/ρ)
  have hp1 : 0 < 1-p := sub_pos.mpr hp'
  refine csSup_le (insert_nonempty _ _) ?_
  rintro v (rfl|⟨m,hm,f,hf,rfl⟩)
  · exact mul_nonneg (mul_nonneg (by positivity) hb) hq
  obtain ⟨r,hr₀⟩ := hc f hf
  let U (_ : K) := Q G (m-h)
  let M (i : K) := growM (U i) h
  let S := {x | |f.val x| ≤ t}
  let T := univ.pi fun i => {x | Agree h (r i) x}
  have hmS : MeasurableSet S := measurableSet_le f.val.continuous.abs.measurable measurable_const
  have hmT : MeasurableSet T := by
    apply MeasurableSet.pi countable_univ
    intro i _
    simp only [Agree,setOf_forall]
    exact MeasurableSet.iInter fun w => MeasurableSet.iInter fun _ =>
      measurableSet_eq_fun measurable_const (measurable_pi_apply w)
  have hT : (Measure.pi M).real T = b := by
    unfold Measure.real T M
    rw [Measure.pi_pi]
    simp_rw [prefix_mass]
    rw [Finset.prod_const,Finset.card_univ,← pow_mul,Nat.mul_comm,ENNReal.toReal_pow,
      ENNReal.toReal_inv,ENNReal.toReal_natCast]
    rfl
  have Hm (i : K) : MeasurePreserving (fun z : Tree ι A × Tree ι A => replace a z.1 z.2)
      ((M i).prod (U i)) (M i) := by
    have hh' := resampleM (U i) a
    rw [ha] at hh'
    exact hh'
  have Hf := refresh (μ := M) (ν := U) _ Hm
  refine (expand_all G hg hp hp' H h (fun _ => m) (fun _ => hm) hmS).trans ?_
  unfold gamma
  rw [mul_assoc,show ((Fintype.card A : ℝ)⁻¹)^cost ι K h = b from rfl,← hT]
  refine mul_le_mul_of_nonneg_left (avoid Hf hmS hmT hq ?_ ?_) (by positivity)
  · intro x hx y
    change ¬ |f.val (fun i => replace a (x i) (y i))| ≤ t
    apply not_le.mpr
    apply ht'.trans
    apply hr₀
    intro i w hw
    exact (hx i trivial w hw).trans (agree_replace a (x i) (y i) w (ha.symm ▸ hw))
  · intro x
    exact normalize e G (m-h) ((Nat.sub_le _ _).trans hm)
      (substAll hs a f x) hr ht.le (hl f hf x)

/-- At a common depth the recursion applies m times below δρ^m. -/
theorem joint_iterate (f : ℝ → ℝ) {δ γ ρ : ℝ} (hd : 0 < δ)
    (hg : 0 ≤ γ) (hr : 0 < ρ) (hr' : ρ < 1)
    (cap : ∀ t, f t ≤ 1)
    (step : ∀ t, 0 < t → t < δ → f t ≤ γ * f (t/ρ))
    (m : ℕ) (t : ℝ) (ht : 0 < t) (ht' : t < δ * ρ^m) :
    f t ≤ γ^m * f (t/ρ^m) ∧ γ^m * f (t/ρ^m) ≤ γ^m := by
  refine ⟨?_,mul_le_of_le_one_right (by positivity) (cap _)⟩
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    have h := ht'.trans_le (mul_le_of_le_one_right hd.le (pow_le_one₀ hr.le hr'.le))
    rw [pow_succ,← mul_assoc] at ht'
    rw [pow_succ' γ,pow_succ' ρ,← div_div,mul_assoc]
    exact (step t ht h).trans (mul_le_mul_of_nonneg_left
      (ih _ (div_pos ht hr) ((div_lt_iff₀ hr).mpr ht')) hg)

theorem small_ball [Nontrivial ι] {E : Type} [AddCommGroup E] [Module ℝ E]
    {Z : Tree ι A → E} (R : Recurrence Z) (hz : spanDiff Z = ⊤) (n : ℕ)
    (coord : polySpace (fun x : Forest K ι A => fun i => Z (x i)) n ≃L[ℝ] V) :
    ∃ h : ℕ, 0 < h ∧ ∃ δ ρ p : ℝ, 0 < δ ∧ 0 < ρ ∧ ρ < 1 ∧ 0 < p ∧ p < 1 ∧
      0 ≤ gamma ι K A p h ∧ gamma ι K A p h < 1 ∧
      ∀ G : Set (Tree ι A), MeasurableSet G → ∀ j, Success G p j →
      ∀ t : ℝ, 0 < t → t < δ →
      q coord G j t ≤ gamma ι K A p h * q coord G j (t/ρ) ∧
      ∀ m : ℕ, t < δ * ρ^m → q coord G j t ≤ gamma ι K A p h ^ m := by
  obtain ⟨h,hh,δ,ρ,hd,hr,hr',H⟩ := recursion coord (joint_stable R hz n)
  let N := cost ι K h
  let a := (Fintype.card A : ℝ)
  have ha : 1 ≤ a := by unfold a; exact_mod_cast (Fintype.card_pos (α := A))
  have ha' : 0 < a := by linarith
  let F (c : ℝ) := c ^ N * (1 - a⁻¹ ^ N)
  have hc : Continuous F := by unfold F; fun_prop
  have h1 : F 1 < 1 := by
    unfold F; rw [one_pow,one_mul]; exact sub_lt_self _ (by positivity)
  have hnear : ∀ᶠ c in 𝓝[>] (1:ℝ), 1 < c ∧ F c < 1 :=
    (show ∀ᶠ c in 𝓝[>] (1:ℝ), 1 < c from self_mem_nhdsWithin).and
      (hc.continuousWithinAt.eventually (gt_mem_nhds h1))
  obtain ⟨c,hc',hc1⟩ := hnear.exists
  let p := 1-c⁻¹
  have cp : 0 < c := by linarith
  have hp : 0 < p := sub_pos.mpr (inv_lt_one_of_one_lt₀ hc')
  have hp' : p < 1 := sub_lt_self _ (by positivity)
  have he : gamma ι K A p h = F c := by unfold gamma p; rw [sub_sub_cancel,inv_inv]
  have hg : 0 ≤ gamma ι K A p h := by
    rw [he]; exact mul_nonneg (by positivity)
      (sub_nonneg.mpr (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ ha)))
  refine ⟨h,hh,δ,ρ,p,hd,hr,hr',hp,hp',hg,he.trans_lt hc1,?_⟩
  intro G hm j hj t ht ht'
  have hs := H G hm p hp.le hp' j hj
  refine ⟨hs t ht ht',fun m hlt => ?_⟩
  exact (joint_iterate _ hd hg hr hr' (upper coord G j) hs m t ht hlt).1.trans
    (joint_iterate _ hd hg hr hr' (upper coord G j) hs m t ht hlt).2
