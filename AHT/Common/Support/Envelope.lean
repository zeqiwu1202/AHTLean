import AHT.Common.BRS.Ratio
import AHT.Common.Support.Cell
import AHT.Common.Support.Dictionary

/-! A pointwise envelope for the balanced spline sieve. Apply the polynomial
cell inequality to successive coordinates and integrate over the remaining cube. -/
noncomputable section
open MeasureTheory Set Module Submodule AHT.Common.Spline AHT.Common.BRS Finset
open AHT.LowerBound.Bump
open scoped RealInnerProductSpace
namespace AHT.Common.Support

variable {κ q j d n : ℕ}

theorem grid_point [NeZero κ] {C : ℝ} (hc : 0 ≤ C)
    (hC : ∀ (g : C(ℝ,ℝ)), rep g ∈ spline κ 0 →
      ∀ x ∈ Icc (0:ℝ) 1, g x ^ 2 ≤ C * ‖rep g‖^2)
    {f : C(ℝ,ℝ)} (h : f ∈ gridSpace κ q) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    f x ^ 2 ≤ C * 2^q * ∫ t, (f t)^2 ∂unitLaw := by
  obtain ⟨a,ha,y,hy,eq⟩ := choose_cell q hx
  have hi := (hC _ (cell_spline a h) y hy).trans
    (mul_le_mul_of_nonneg_left (cell_norm ha f) hc)
  change f (y / 2^q + grid q a) ^ 2 ≤ C * (2^q * ‖rep f‖^2) at hi
  rw [eq,← mul_assoc,← real_inner_self_eq_norm_sq,Spline.inner_eq] at hi
  simpa only [sq] using hi

theorem kernel_mem (h : n ≤ κ + 2^q) (x : ℝ) :
    (∑ i ∈ range n, ψ κ i x • ψ κ i) ∈ gridSpace κ q := by
  refine sum_mem fun i hi => smul_mem _ _ ?_
  refine (show rawSpace κ (i+1) ≤ gridSpace κ q from ?_) (ψ_mem κ i)
  exact span_mono (image_mono (Iio_subset_Iio (le_trans (mem_range.mp hi) h)))

theorem grid_envelope [NeZero κ] {C : ℝ} (hc : 0 ≤ C)
    (hC : ∀ (g : C(ℝ,ℝ)), rep g ∈ spline κ 0 →
      ∀ x ∈ Icc (0:ℝ) 1, g x ^ 2 ≤ C * ‖rep g‖^2)
    (h : n ≤ κ + 2^q) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∑ i ∈ range n, ψ κ i x ^ 2 ≤ C * 2^q := by
  let f := ∑ i ∈ range n, ψ κ i x • ψ κ i
  have he : f x = (∑ i ∈ range n, ψ κ i x ^ 2) := by
    simp [f,ContinuousMap.sum_apply,sq]
  have hn : ‖rep f‖^2 = f x := by
    rw [← real_inner_self_eq_norm_sq,he]
    unfold f
    rw [map_sum]
    simp only [map_smul]
    simpa [sq] using (ψ_orth κ).inner_sum (fun i => ψ κ i x) (fun i => ψ κ i x) (range n)
  have hi := grid_point hc hC (kernel_mem h x) hx
  change f x ^ 2 ≤ _ * ∫ t, f t ^ 2 ∂unitLaw at hi
  have hs : (∫ t, f t ^ 2 ∂unitLaw) = f x := by
    rw [← real_inner_self_eq_norm_sq,Spline.inner_eq] at hn
    simpa only [sq] using hn
  rw [hs,sq] at hi
  rw [← he]
  by_cases hp : 0 < f x
  · exact le_of_mul_le_mul_right hi hp
  exact (le_of_not_gt hp).trans (by positivity)

theorem univariate_envelope (κ : ℕ) [NeZero κ] : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n : ℕ, 0 < n → ∀ x ∈ Icc (0:ℝ) 1, ∑ i ∈ range n, ψ κ i x ^ 2 ≤ C * n := by
  obtain ⟨C,hc,hC⟩ := unit_bound κ
  refine ⟨C*2,by positivity,?_⟩
  intro n hn x hx
  have h : n < 2^(Nat.log 2 n+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine (grid_envelope hc hC (h.le.trans (Nat.le_add_left _ _)) hx).trans ?_
  rw [pow_succ,mul_comm _ (2:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.pow_log_le_self 2 hn.ne') (by norm_num)) hc

def sectionSum (f : Fin n → Fin d → C(ℝ,ℝ)) (c : Fin n → ℝ) (x : Point d) :=
  ∑ i, c i * ∏ a, f i a (x a)

theorem sectionSum_int (f : Fin n → Fin d → C(ℝ,ℝ)) (c : Fin n → ℝ) :
    Integrable (fun x => sectionSum f c x ^ 2) (uniformCube d) := by
  apply ContinuousOn.integrableOn_compact isCompact_Icc
  apply Continuous.continuousOn
  unfold sectionSum
  fun_prop

theorem tensor_grid_point [NeZero κ] {C : ℝ} (hc : 0 ≤ C)
    (hC : ∀ (g : C(ℝ,ℝ)), rep g ∈ spline κ 0 →
      ∀ x ∈ Icc (0:ℝ) 1, g x ^ 2 ≤ C * ‖rep g‖^2)
    (f : Fin n → Fin d → C(ℝ,ℝ)) (hf : ∀ i a, f i a ∈ gridSpace κ q)
    (c : Fin n → ℝ) {x : Point d} (hx : x ∈ cube d) :
    sectionSum f c x ^ 2 ≤ (C * 2^q)^d * ∫ y, sectionSum f c y ^ 2 ∂uniformCube d := by
  induction d generalizing c with
  | zero =>
    have he (y : Point 0) : sectionSum f c y = sectionSum f c x :=
      congrArg (sectionSum f c) (Subsingleton.elim _ _)
    simp_rw [he]
    simp [cube_pi,measureReal_def]
  | succ d ih =>
    let g := fun (i : Fin n) (a : Fin d) => f i a.succ
    let y := fun a : Fin d => x a.succ
    let b := fun (t : ℝ) (i : Fin n) => c i * f i 0 t
    let H := fun z : ℝ × Point d => sectionSum g (b z.1) z.2 ^ 2
    let F := ∑ i, (c i * ∏ a : Fin d, g i a (y a)) • f i 0
    have hF : F ∈ gridSpace κ q :=
      sum_mem (fun i _ => smul_mem _ _ (hf i 0))
    have hF' (t : ℝ) : F t = sectionSum g (b t) y := by
      simp only [F,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,sectionSum,b]
      exact sum_congr rfl fun _ _ => by ring
    have hfx : sectionSum f c x = F (x 0) := by
      rw [hF']
      simp only [sectionSum,Fin.prod_univ_succ,b,g,y,mul_assoc]
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => unitLaw) 0).symm
    have hh : Integrable H (unitLaw.prod (uniformCube d)) := by
      have hu := sectionSum_int f c
      rw [cube_pi] at hu
      have hh := hp.integrable_comp_of_integrable hu
      rw [cube_pi]
      simpa only [H,sectionSum,Function.comp_apply,MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv,Fin.prod_univ_succ,Fin.insertNth_zero,Equiv.coe_fn_mk,
        Fin.cons_succ,Fin.zero_succAbove,cast_eq,Fin.cons_zero,g,b,mul_assoc] using hh
    have he : (∫ v, sectionSum f c v ^ 2 ∂uniformCube (d+1)) =
        ∫ t, ∫ v, sectionSum g (b t) v ^ 2 ∂uniformCube d ∂unitLaw := by
      rw [← integral_prod H hh,cube_pi,cube_pi,← hp.integral_comp']
      simp only [H,sectionSum,MeasurableEquiv.piFinSuccAbove_symm_apply,
        Fin.insertNthEquiv,Fin.prod_univ_succ,Fin.insertNth_zero,Equiv.coe_fn_mk,
        Fin.cons_succ,Fin.zero_succAbove,cast_eq,Fin.cons_zero,g,b,mul_assoc]
    have hy : y ∈ cube d := ⟨fun a => hx.1 a.succ,fun a => hx.2 a.succ⟩
    rw [hfx,he,pow_succ' (C * 2^q) d,mul_assoc,← integral_const_mul]
    refine (grid_point hc hC hF ⟨hx.1 0,hx.2 0⟩).trans (mul_le_mul_of_nonneg_left ?_
      (by positivity))
    apply integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
      (hh.integral_prod_left.const_mul _)
    filter_upwards with t
    rw [hF']
    exact ih g (fun i a => hf i a.succ) (b t) hy

theorem series_integral [NeZero κ] (o : BRS.Order κ d) (c : Fin n → ℝ) :
    (∫ x, sectionSum (fun i a => ψ κ (o.e i a)) c x ^ 2 ∂uniformCube d) = ∑ i, (c i)^2 := by
  let f := fun (i : Fin n) a => ψ κ (o.e i a)
  let G := ∑ i, c i • product (f i)
  have hG (x : Point d) : G x = sectionSum f c x := by
    simp only [G,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,sectionSum,product]
    rfl
  change (∫ x, sectionSum f c x ^ 2 ∂uniformCube d) = _
  simp_rw [← hG,sq]
  rw [← cube_inner]
  unfold G
  rw [map_sum]
  simp only [map_smul]
  exact ((brs o).orth_col n).inner_sum c c univ

theorem tensor_cell_bound [NeZero κ] [NeZero d] (o : BRS.Order κ d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) x, x ∈ cube d → ∀ c : Fin n → ℝ,
      (∑ i : Fin n, c i * ∏ a, ψ κ (o.e i a) (x a))^2 ≤ M*n * ∑ i, (c i)^2 := by
  obtain ⟨C,hc,hC⟩ := unit_bound κ
  refine ⟨(C*2)^d * (((4*d+1:ℕ):ℝ)^d),by positivity,?_⟩
  intro n x hx c
  by_cases hn : n = 0
  · subst n; simp
  let N := 2*o.cutoff n + 1
  let q := Nat.log 2 N + 1
  have hq : N ≤ κ + 2^q := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans
    (Nat.le_add_left _ _)
  have hf (i : Fin n) (a : Fin d) : ψ κ (o.e i a) ∈ gridSpace κ q := by
    have hi : o.e i ∈ o.first n := mem_image.mpr ⟨i,mem_range.mpr i.isLt,rfl⟩
    have hj := mem_box.mp (mem_filter.mp (o.first_sub n hi)).1 a
    refine (show rawSpace κ (o.e i a+1) ≤ gridSpace κ q from ?_) (ψ_mem _ _)
    exact span_mono (image_mono (Iio_subset_Iio (le_trans hj hq)))
  have hh := tensor_grid_point hc hC _ hf c hx
  rw [series_integral] at hh
  refine hh.trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  have hm : C * 2^q ≤ C * 2 * N := by
    unfold q
    rw [pow_succ,mul_comm _ (2:ℝ),← mul_assoc]
    have hN := Nat.pow_log_le_self 2 (show N ≠ 0 from Nat.succ_ne_zero _)
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hN) (by positivity)
  refine (pow_le_pow_left₀ (by positivity) hm d).trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (by exact_mod_cast o.cutoff_power (Nat.pos_of_ne_zero hn)) (by positivity)

theorem tensor_envelope [NeZero κ] [NeZero d] (o : BRS.Order κ d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (n : ℕ) x, x ∈ cube d →
      (∑ i : Fin n, (∏ a, ψ κ (o.e i a) (x a))^2) ≤ M*n := by
  obtain ⟨M,hM,h⟩ := tensor_cell_bound o
  refine ⟨M,hM,fun n x hx => ?_⟩
  let c := fun i : Fin n => ∏ a, ψ κ (o.e i a) (x a)
  have he := h n x hx c
  change (∑ i, c i * c i)^2 ≤ _ at he
  simp_rw [← sq] at he
  rw [sq] at he
  by_cases hp : 0 < ∑ i, (c i)^2
  · exact le_of_mul_le_mul_right he hp
  exact (le_of_not_gt hp).trans (by positivity)

theorem brs_representatives [NeZero κ] [NeZero d] (o : BRS.Order κ d) :
    ∃ M : ℝ, Nonempty (Representatives (brs o) M) := by
  obtain ⟨M,hm,h⟩ := tensor_envelope o
  refine ⟨M,⟨fun i => product (fun a => ψ κ (i a)),?_,?_,hm,h⟩⟩
  · exact fun _ => (product _).continuous.measurable
  · exact fun _ => (embed_ae isCompact_Icc _).symm

end AHT.Common.Support
