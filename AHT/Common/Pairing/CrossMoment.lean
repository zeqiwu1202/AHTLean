import AHT.Common.Pairing.RandomRoute

/-! # Actual centered monomial cross moments of a routed uniform address -/

namespace AHT.Common.Pairing.Grid
noncomputable section

open Address MeasureTheory Matrix Tree.Joint
open scoped Matrix.Norms.Elementwise

variable {ι δ τ : Type} [Fintype δ] [DecidableEq δ] [Fintype τ] [DecidableEq τ]
    {q r κ κ' : ℕ} (e : ι ≃ (δ → Fin q)) (d : ι ≃ (τ → Fin r))
    [TopologicalSpace ι] [DiscreteTopology ι] [MeasurableSpace ι]
    [MeasurableSingletonClass ι] [Fintype ι] [Nonempty ι]
    [TopologicalSpace (Equiv.Perm ι)] [DiscreteTopology (Equiv.Perm ι)]

def moment (t : PermTree ι) : Matrix (Index τ κ') (Index δ κ) ℝ :=
  Matrix.of fun a b => ∫ x, signal d (route t x) a * signal e x b ∂law ι

omit [DecidableEq δ] [DecidableEq τ] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [Nonempty ι] in
theorem continuous_cross (hq : 1 < q) (hr : 1 < r) (a : Index τ κ') (b : Index δ κ) :
    Continuous (fun z : PermTree ι × Address ι =>
      signal d (route z.1 z.2) a * signal e z.2 b) :=
  ((continuous_signal d hr a).comp continuous_route).mul
    ((continuous_signal e hq b).comp continuous_snd)

omit [DecidableEq δ] [DecidableEq τ] in
theorem continuous_moment (hq : 1 < q) (hr : 1 < r) :
    Continuous (moment (κ := κ) (κ' := κ') e d) := by
  refine continuous_matrix fun a b => ?_
  have h := continuous_parametric_integral_of_continuous (μ := law ι)
    (f := fun t x => signal d (route t x) a * signal e x b)
    (continuous_cross e d hq hr a b) isCompact_univ
  simpa only [Measure.restrict_univ] using h

set_option maxHeartbeats 320000 in
theorem equation (hq : 1 < q) (hr : 1 < r) :
    MomentEquation (moment (κ := κ) (κ' := κ') e d)
      (fun i => childMean (e i)) (fun i => childMean (d i))
      (fun i => childMatrix (e i)) (fun i => childMatrix (d i)) := by
  intro σ u
  refine Matrix.ext fun a b => ?_
  have ht : Continuous (fun x => signal d (route (Tree.node σ u) x) a * signal e x b) :=
    ((continuous_signal d hr a).comp (continuous_route_fixed (Tree.node σ u))).mul (continuous_signal e hq b)
  rw [moment,Matrix.of_apply,integral_cons ht,Matrix.smul_apply,smul_eq_mul,Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [route_cons,Tree.node_nil,Tree.child_node,signal_cons d hr,signal_cons e hq,
    Matrix.add_apply,Matrix.vecMulVec_apply,Matrix.mul_apply,Matrix.transpose_apply,
    moment,Matrix.of_apply]
  exact integral_centered (X := fun x => signal e x) (Y := fun x => signal d (route (u i) x))
    (continuous_signal e hq) (fun a => (continuous_signal d hr a).comp (continuous_route_fixed _))
    (signal_zero e hq) (routed_zero d hr (u i)) (childMean (e i) b) (childMean (d (σ i)) a)
      (childMatrix (e i) b) (childMatrix (d (σ i)) a)

/-- Under Q₀ the image of every fixed address has uniform law.
Fubini and centering give the vanishing of every cross moment. -/
theorem iid_moment [DecidableEq ι] [MeasurableSpace (Equiv.Perm ι)] [BorelSpace (Equiv.Perm ι)]
    (hq : 1 < q) (hr : 1 < r) :
    (∫ t, moment (κ := κ) (κ' := κ') e d t ∂iidTree ι (Equiv.Perm ι)) = 0 := by
  let μ := iidTree ι (Equiv.Perm ι)
  have hi := (continuous_moment (κ := κ) (κ' := κ') e d hq hr).integrable_of_hasCompactSupport
    (μ := μ) (HasCompactSupport.of_compactSpace _)
  ext a b
  let L := (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap
  change L (∫ t, moment e d t ∂μ) = 0
  erw [← L.integral_comp_comm hi]
  change (∫ t, ∫ x, signal d (route t x) a * signal e x b ∂law ι ∂μ) = 0
  rw [integral_integral_swap ((continuous_cross e d hq hr a b).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]
  apply integral_eq_zero_of_ae
  filter_upwards with x
  have hm : Measurable (fun t : PermTree ι => route t x) :=
    (continuous_route.comp (continuous_id.prodMk (continuous_const (y := x)))).measurable
  rw [integral_mul_const]
  have hz : ∫ t, signal d (route t x) a ∂μ = 0 := by
    have hh := (continuous_signal d hr a).stronglyMeasurable
    rw [← integral_map hm.aemeasurable hh.aestronglyMeasurable]
    unfold μ
    rw [random_route,signal_zero d hr]
  rw [hz,zero_mul,Pi.zero_apply]

/-- Concrete Step 7 theorem. The two spatial dimensions and the
polynomial degree limits can be different. The child labellings are
arbitrary bijections with the respective Cartesian grids. -/
theorem select_grid [DecidableEq ι] [Nontrivial ι]
    (hq : 1 < q) (hr : 1 < r) (hk : κ < q) (hl : κ' < r)
    {K J : Type} [Fintype K] [DecidableEq K] [Fintype J]
    (path : K → List ι) (l : List K) (hlist : l.Nodup) {s : ℕ}
    (hp : ∀ i, (path i).length = s+1)
    {rows cols : J → ℕ} (N : ∀ j : J, PermTree ι → Mat (rows j) (cols j))
    (hc : ∀ j, Continuous (N j))
    (H : ∀ j, Tree.FullVariation path (moment (κ := κ) (κ' := κ') e d) l (N j))
    (C : ∀ j, OrthoChart (N j)) :
    ∃ b : ℝ, 0 < b ∧ ∃ t, ∀ p j (v : EuclideanSpace ℝ (Fin (C j).cols)),
      b * ‖v‖ ≤ ‖((C j).change (N j (Tree.atPath t p))).toLpLin 2 2 v‖ := by
  letI : MeasurableSpace (Equiv.Perm ι) := borel _
  letI : BorelSpace (Equiv.Perm ι) := ⟨rfl⟩
  exact select_permutations (moment e d)
    ((continuous_moment e d hq hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (iid_moment e d hq hr)
    (sum_cells e (Nat.zero_lt_of_lt hq)) (sum_cells d (Nat.zero_lt_of_lt hr))
    (span_cells e hk) (span_cells d hl) (triangular e hq) (triangular d hr)
    (equation e d hq hr) path l hlist hp N hc H C

end
end AHT.Common.Pairing.Grid
