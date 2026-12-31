import AHT.Applications.Engel.Afriat

/-! A utility representation of finite revealed preference. Neighborhoods
are in the ambient Euclidean space, with alternatives in the positive orthant. -/
noncomputable section
open MeasureTheory Set AHT.Size
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel.Demand
open Relation Filter Topology
variable {A G : Type} [Fintype A] [Fintype G]
    (p h : A → G → ℝ) (x : A → ℝ)

def outlay (a : A) (q : G → ℝ) := ∑ g, p a g * q g

def nonsatiated (U : (G → ℝ) → ℝ) :=
  ∀ y, 0 ≤ y → ∀ V ∈ 𝓝 y, ∃ z ∈ V, 0 ≤ z ∧ U y < U z

def rational :=
  ∃ U : (G → ℝ) → ℝ, nonsatiated U ∧
    ∀ a q, 0 ≤ q → outlay p a q ≤ x a → U q ≤ U (bundle p h x a)

omit [Fintype A] in
theorem cost_eq (hp : ∀ a g, 0 < p a g) (hh : ∀ a, ∑ g, h a g = 1)
    (a b : A) : cost p h x a b = outlay p a (bundle p h x b) - x a := by
  simp only [cost,outlay,mul_sub,Finset.sum_sub_distrib,budget p h x hp hh]

omit [Fintype A] in
theorem necessary (hp : ∀ a g, 0 < p a g) (hh : ∀ a, ∑ g, h a g = 1)
    (hq : ∀ a, 0 ≤ bundle p h x a) (hu : rational p h x) : GARP (cost p h x) := by
  obtain ⟨U,hU,hm⟩ := hu
  intro a b hab
  have he : U (bundle p h x b) ≤ U (bundle p h x a) := by
    induction hab with
    | refl => exact le_rfl
    | @tail i j _ hij ih =>
      change cost p h x i j ≤ 0 at hij
      rw [cost_eq p h x hp hh,sub_nonpos] at hij
      exact (hm i _ (hq _) hij).trans ih
  rw [cost_eq p h x hp hh,sub_nonneg]
  by_contra! hl
  have hc : Continuous (outlay p b) := by unfold outlay; fun_prop
  obtain ⟨z,hz,hz',hu'⟩ := hU _ (hq a) _ (hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds hl))
  exact hu'.not_ge ((hm b z hz' (le_of_lt hz)).trans he)

variable [Nonempty A] [Nonempty G]

theorem sufficient (hp : ∀ a g, 0 < p a g) (hh : ∀ a, ∑ g, h a g = 1)
    (hG : GARP (cost p h x)) : rational p h x := by
  obtain ⟨u,r,hr,hu⟩ := construct _ hG
  let v := fun (y : G → ℝ) (a : A) => u a + r a * (outlay p a y - x a)
  let U := fun y => Finset.univ.inf' Finset.univ_nonempty (v y)
  refine ⟨U,?_,fun a y _ hy => ?_⟩
  · intro y hy V hV
    let f := fun (t : ℝ) (i : G) => y i + t
    have ht : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 y) := by
      have hh : Continuous f := by unfold f; fun_prop
      simpa [show f 0 = y by ext; simp [f]] using
        (hh.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    obtain ⟨t,ht,hv⟩ := ((eventually_mem_nhdsWithin.and (ht.eventually (eventually_mem_set.mpr hV)))).exists
    change 0 < t at ht
    refine ⟨f t,hv,fun i => add_nonneg (hy i) ht.le,?_⟩
    obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (v (f t))
    refine (Finset.inf'_le (v y) ha).trans_lt (lt_of_lt_of_eq ?_ he.symm)
    have hl : outlay p a y < outlay p a (f t) := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      exact fun i _ => mul_lt_mul_of_pos_left (lt_add_of_pos_right _ ht) (hp _ _)
    exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hl _) (hr a)) _
  · have he : U y ≤ u a := (Finset.inf'_le (v y) (Finset.mem_univ a)).trans
      (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (hr a).le (sub_nonpos.mpr hy)))
    apply he.trans
    refine Finset.le_inf' _ _ fun b _ => ?_
    by_cases hab : b = a
    · subst b
      simp [v,outlay,budget p h x hp hh]
    · simpa only [v,← cost_eq p h x hp hh] using hu b a hab

end AHT.Applications.Engel.Demand
