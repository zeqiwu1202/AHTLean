import AHT.Common.Pairing.Centering
import Mathlib.Probability.Independence.InfinitePi

/-! A.1 Step 7. With iid uniform permutations, every fixed input
address has uniform output law. Different depths use different nodes. -/
namespace AHT.Common.Pairing.Address
noncomputable section
open MeasureTheory ProbabilityTheory Tree.Joint Set
open scoped ENNReal

variable {ι : Type}

def visited (x : Address ι) : ℕ → List ι
  | 0 => []
  | n+1 => x 0 :: visited (tail x) n

theorem visited_length (x : Address ι) (n : ℕ) : (visited x n).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [visited,ih]

theorem visit (t : PermTree ι) (x : Address ι) (n : ℕ) :
    route t x n = t (visited x n) (x n) := by
  induction n generalizing t x with
  | zero => rfl
  | succ n ih => exact ih (Tree.child t (x 0)) (tail x)

variable [Fintype ι] [Nonempty ι] [DecidableEq ι]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [MeasurableSpace (Equiv.Perm ι)] [MeasurableSingletonClass (Equiv.Perm ι)]

theorem partner_law (i : ι) :
    (uniformOn (univ : Set (Equiv.Perm ι))).map (fun σ => σ i) = atom ι := by
  let μ := (uniformOn (univ : Set (Equiv.Perm ι))).map (fun σ => σ i)
  haveI : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map
    (Measurable.of_discrete (f := fun σ : Equiv.Perm ι => σ i)).aemeasurable
  apply Measure.ext_of_singleton
  intro a
  have he (b : ι) : μ {b} = μ {a} := by
    unfold μ
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
      uniformOn_univ,uniformOn_univ,Measure.count_apply (.of_discrete),
      Measure.count_apply (.of_discrete)]
    congr 2
    apply Set.encard_congr
    exact (Equiv.mulLeft (Equiv.swap b a)).subtypeEquiv (fun σ => by
      change σ i = b ↔ Equiv.swap b a (σ i) = a
      exact ⟨fun h => by rw [h,Equiv.swap_apply_left],fun h =>
        (Equiv.swap b a).injective (h.trans (Equiv.swap_apply_left _ _).symm)⟩)
  rw [atom,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
    PMF.uniformOfFintype_apply,← one_div,ENNReal.eq_div_iff (by simp) (by simp)]
  have hh := sum_measure_singleton (μ := μ) (s := Finset.univ)
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Finset.coe_univ,measure_univ] at hh
  exact hh

theorem random_route (x : Address ι) :
    (iidTree ι (Equiv.Perm ι)).map (fun t => route t x) = law ι := by
  let P := uniformOn (univ : Set (Equiv.Perm ι))
  have hj : Function.Injective (visited x) := fun i j h =>
    (visited_length x i).symm.trans ((congrArg List.length h).trans (visited_length x j))
  have hi : iIndepFun (fun n (t : PermTree ι) => route t x n)
      (iidTree ι (Equiv.Perm ι)) := by
    simp_rw [visit]
    exact ((iIndepFun_infinitePi (P := fun _ : List ι => P)
      (X := fun _ => id) (fun _ => measurable_id)).precomp hj).comp
        (fun n σ => σ (x n)) (fun _ => Measurable.of_discrete)
  have hm (n : ℕ) : Measurable (fun t : PermTree ι => route t x n) := by
    simp_rw [visit]
    exact (Measurable.of_discrete (f := fun σ : Equiv.Perm ι => σ (x n))).comp (measurable_pi_apply _)
  have hp (n : ℕ) : (iidTree ι (Equiv.Perm ι)).map (fun t => route t x n) = atom ι := by
    simp_rw [visit]
    have hx := Measure.infinitePi_map_eval (fun _ : List ι => P) (visited x n)
    have ha := congrArg (Measure.map (fun σ : Equiv.Perm ι => σ (x n))) hx
    rw [Measure.map_map (Measurable.of_discrete (f := fun σ : Equiv.Perm ι => σ (x n))) (show Measurable (fun t : PermTree ι => t (visited x n)) from measurable_pi_apply _)] at ha
    exact ha.trans (partner_law _)
  have h := (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mp hi
  simp_rw [hp] at h
  exact h

end
end AHT.Common.Pairing.Address
