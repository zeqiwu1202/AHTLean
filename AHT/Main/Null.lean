import AHT.Main.Power

/-! Restrict the common model to the null, choosing any identified
restricted function. The comparator need not attain its population infimum. -/
noncomputable section
open MeasureTheory Filter Real ContinuousLinearMap
open scoped Topology RealInnerProductSpace
namespace AHT.NPQIV
open Size

variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
  {G : RES.Family S (fun p => (law p : Measure Z))} {A : Rule S D}

abbrev null (D : Design I X W Z) (H : Classes I) (law : P → ProbabilityMeasure Z) :=
  (Power.experiment D H law).null

abbrev underNull (D : Design I X W Z) (H : Classes I) (law : P → ProbabilityMeasure Z)
    (p : null D H law) := (law p.val : Measure Z)

def identified (D : Design I X W Z) (H : Classes I) (law : P → ProbabilityMeasure Z)
    (p : null D H law) : I := Classical.choose (show H.isNull (D.moment (law p.val : Measure Z))
      from p.property)

theorem identified_zero (D : Design I X W Z) (H : Classes I) (law : P → ProbabilityMeasure Z)
    (p : null D H law) : D.moment (underNull D H law p) (identified D H law p) = 0 :=
  (Classical.choose_spec (show H.isNull (D.moment (law p.val : Measure Z))
    from p.property)).1.2

abbrev nullFamily (D : Design I X W Z) (H : Classes I)
    (G : RES.Family S (fun p => (law p : Measure Z))) :
    RES.Family (S.reindex (fun p : null D H law => p.val)) (underNull D H law) :=
  G.reindex (fun p : null D H law => p.val)

namespace Coordinates
variable (R : Coordinates A G) (H : Classes I)

def nullData : NullData D (nullFamily D H G) where
  z n p := R.basis n p.val
  meas n p := R.measurable n p.val
  basis n p := R.same n p.val
  bound n p := R.envelope n p.val
  h := identified D H law
  null := identified_zero D H law
  comparator _ := identified D H law
  fit n _ := A.fit n

theorem objective_eq (n i : ℕ) (p : null D H law) (z : Fin n → Z) (f : I) :
    (R.nullData H).objective n p i z f = A.objective i z f := by
  unfold NullData.objective Transfer.avg Rule.objective
  rw [map_smul,map_sum]
  congr 3
  apply Finset.sum_congr rfl
  exact fun k _ => (R.scores_eq p.val i z f k).symm

theorem feasible_eq (n i : ℕ) (p : null D H law) (z : Fin n → Z) :
    (R.nullData H).feasible n p i z = A.statistic i z (A.fit n i z) := by
  rw [Rule.statistic_eq]
  have he := funext (R.scores_eq p.val i z (A.fit n i z))
  rw [he]
  rfl

theorem rejection_eq (α : ℝ) (n : ℕ) (p : null D H law) :
    (R.nullData H).rejection α n p = A.rejection α n := by
  ext z
  simp only [NullData.rejection, Rule.rejection, Set.mem_setOf_eq,
    R.singular n p.val, R.feasible_eq]
  rfl

theorem rejection_meas {α : ℝ} (hm : A.IsTest α) (n : ℕ) (p : null D H law) :
    MeasurableSet ((R.nullData H).rejection α n p) := by rw [R.rejection_eq]; exact hm n

include R in
theorem size_eq {α : ℝ} (hm : A.IsTest α) (n : ℕ) :
    (Power.experiment D H law).size (A.test hm n) =
      ⨆ p : null D H law, (Empirical.iid (underNull D H law p) n).real
        ((R.nullData H).rejection α n p) := by
  simp only [R.rejection_eq, Problem.size, Rule.test, Test.mean_event, iSup]
  congr 1
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩; exact ⟨⟨p,hp⟩,rfl⟩
  · rintro ⟨p,rfl⟩; exact ⟨p.val,p.property,rfl⟩

end Coordinates
end AHT.NPQIV
