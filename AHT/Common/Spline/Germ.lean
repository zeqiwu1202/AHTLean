import AHT.Common.Spline.Continuous

/-! Linear independence in the actual L² space. A missing monomial is
detected at the origin. A missing knot is detected by its polynomial germs. -/
noncomputable section
open MeasureTheory Set Module
open scoped RealInnerProductSpace
namespace AHT.Common.Spline
variable {κ j q n m : ℕ}
open Filter Topology Polynomial
open Submodule

def germ (a : ℝ) (S : Set ℕ) : Submodule ℝ UnitSpace where
  carrier := {u | ∃ f : C(ℝ,ℝ), rep f = u ∧ ∃ p : ℝ[X],
    (∀ i ∈ S, p.coeff i = 0) ∧ ∀ᶠ x in 𝓝 a, f x = p.eval x}
  zero_mem' := ⟨0,map_zero _,0,by simp,by simp⟩
  add_mem' := by
    rintro x y ⟨f,rfl,p,hp,hf⟩ ⟨g,rfl,q,hq,hg⟩
    refine ⟨f+g,map_add _ _ _,p+q,fun i hi => by simp [hp i hi,hq i hi],?_⟩
    filter_upwards [hf,hg] with x hx hy
    simp [hx,hy]
  smul_mem' := by
    rintro c x ⟨f,rfl,p,hp,hf⟩
    refine ⟨c • f,map_smul _ _ _,c • p,fun i hi => by simp [hp i hi],?_⟩
    filter_upwards [hf] with x hx
    simp [hx, Polynomial.smul_eq_C_mul]

theorem germ_local {f : C(ℝ,ℝ)} {a : ℝ} {S : Set ℕ} (h : rep f ∈ germ a S) :
    ∃ p : ℝ[X], (∀ i ∈ S, p.coeff i = 0) ∧ ∃ l u, a ∈ Ioo l u ∧
      ∀ x ∈ Ioo l u, x ∈ Icc (0:ℝ) 1 → f x = p.eval x := by
  obtain ⟨g,hg,p,hp,h⟩ := h
  obtain ⟨l,u,ha,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp h
  exact ⟨p,hp,l,u,ha,fun _ hx hx' => (rep_agree hg.symm hx').trans (hu hx)⟩

theorem no_power (n : ℕ) : rep (power n) ∉ germ 0 {n} := by
  intro h
  obtain ⟨p,hp,l,u,⟨hl,hu⟩,he⟩ := germ_local h
  have he' : p = X^n := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Ioo_infinite (lt_min hu one_pos)).mono
    intro x hx
    obtain ⟨ha,hb⟩ := lt_min_iff.mp hx.2
    change p.eval x = _
    rw [← he x ⟨hl.trans hx.1,ha⟩ ⟨hx.1.le,hb.le⟩,eval_pow,eval_X]
    rfl
  simpa [he'] using hp n rfl

theorem no_knot {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) [NeZero κ] :
    rep (trunc κ a) ∉ germ a ∅ := by
  intro h
  obtain ⟨p,_,l,u,⟨hl,hu⟩,he⟩ := germ_local h
  have he' : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Ioo_infinite (max_lt hl ha.1)).mono
    intro x hx
    obtain ⟨hb,hc⟩ := max_lt_iff.mp hx.1
    change p.eval x = _
    rw [← he x ⟨hb,hx.2.trans hu⟩ ⟨hc.le,(hx.2.trans ha.2).le⟩,trunc_left hx.2.le,eval_zero]
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hu ha.2)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx'
  have hs := he x ⟨hl.trans hx,h₁⟩ ⟨(ha.1.trans hx).le,h₂.le⟩
  rw [trunc_right hx.le,he',eval_zero] at hs
  exact (pow_pos (sub_pos.mpr hx) κ).ne' hs

theorem power_germ (n : ℕ) {S : Set ℕ} (hn : n ∉ S) (a : ℝ) :
    rep (power n) ∈ germ a S :=
  ⟨power n,rfl,X^n,fun i hi => by rw [coeff_X_pow,if_neg (by rintro rfl; contradiction)],
    Eventually.of_forall fun x => by rw [eval_pow,eval_X]; rfl⟩

theorem trunc_germ_left [NeZero κ] {a b : ℝ} (h : a < b) (S : Set ℕ) :
    rep (trunc κ b) ∈ germ a S :=
  ⟨trunc κ b,rfl,0,by simp,(gt_mem_nhds h).mono fun x hx => by
    rw [eval_zero,trunc_left (le_of_lt hx)]⟩

theorem trunc_germ_right {a b : ℝ} (h : b < a) :
    rep (trunc κ b) ∈ germ a ∅ :=
  ⟨trunc κ b,rfl,(X-C b)^κ,by simp,(lt_mem_nhds h).mono fun x hx => by
    rw [trunc_right (le_of_lt hx),eval_pow,eval_sub,eval_X,eval_C]⟩

end AHT.Common.Spline
