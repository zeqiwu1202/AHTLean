import AHT.LowerBound.ThresholdCalibration

/-! Testing via the full symmetric product priors, allowing exceptional
sets for both the null and alternative constructions. -/
noncomputable section
open MeasureTheory Finset Function
namespace AHT.LowerBound.Threshold

variable {Z Y : Type*} [MeasurableSpace Z] {M : Problem Y Z} {J L n : ℕ}
    {Q : Pair L} {cD r v : ℝ}

def Box (θ : Fin J → ℝ) : Prop := ∀ j, θ j ∈ Set.Icc (-1:ℝ) 1

/-- The likelihood requirement concerns one observation and one changed
coordinate. Each good vector must represent a law of the common problem. -/
structure Experiment (M : Problem Y Z) (Q : Pair L) (J : ℕ) (cD r v : ℝ) where
  law : (Fin J → ℝ) → Measure Z
  prob : ∀ θ, IsProbabilityMeasure (law θ)
  shift : ∀ j θ, Box θ → ∃ U : Z → ℝ,
    MemLp U 2 (law (update θ j 0)) ∧
    (∫ z, U z ∂law (update θ j 0)) = 0 ∧
    (∫ z, U z^2 ∂law (update θ j 0)) ≤ v ∧
    ∀ t ∈ Set.Icc (-1:ℝ) 1, (∀ z, 0 ≤ 1 + t * U z) ∧
      law (update θ j t) = (law (update θ j 0)).withDensity
        (fun z => ENNReal.ofReal (1+t*U z))
  null : ∀ θ, Box θ → Q.Good cD false θ → ∃ p ∈ M.null, (M.law p : Measure Z) = law θ
  alt : ∀ θ, Box θ → Q.Good cD true θ → ∃ p ∈ M.alternative r, (M.law p : Measure Z) = law θ

namespace Experiment
variable (E : Experiment M Q J cD r v) (T : Test (Fin n → Z))

instance (θ : Fin J → ℝ) : IsProbabilityMeasure (E.law θ) := E.prob θ

def power (θ : Fin J → ℝ) := T.mean (Measure.pi (fun _ => E.law θ))

theorem compare_series {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ Set.Icc (-1:ℝ) 1)
    (hρ : ∀ᵐ t ∂Q.ρ, t ∈ (S : Set ℝ)) (hη : ∀ᵐ t ∂Q.η, t ∈ (S : Set ℝ)) :
    letI := Q.left.prob
    letI := Q.right.prob
    |(Prior.ofMeasure hρ).iid (fun θ : Fin J → S => E.power T (fun i => (θ i).val)) -
      (Prior.ofMeasure hη).iid (fun θ : Fin J → S => E.power T (fun i => (θ i).val))| ≤
        J * (Real.sqrt (Match.tail L ((n:ℝ) * v))) := by
  haveI := Q.left.prob
  haveI := Q.right.prob
  apply Prior.telescope_box (Prior.ofMeasure hρ) (Prior.ofMeasure hη)
    (fun t : S => (⟨t.val,hS t.property⟩ : Set.Icc (-1:ℝ) 1))
    (fun R : Test (Fin n → Z) => fun θ => E.power R (fun i => (θ i).val))
    _ T
  intro j θ R
  let u (t : ℝ) := update (fun i => (θ i).val) j t
  obtain ⟨U,hU,hmean,hv,hl⟩ := E.shift j (fun i => (θ i).val) (fun i => (θ i).property)
  have he : |(∫ t, E.power R (u t) ∂Q.ρ) - ∫ t, E.power R (u t) ∂Q.η| ≤ Real.sqrt (Match.tail L ((n:ℝ) * v)) := by
    apply Match.coordinate_test_series (Set.Subset.refl _) Q.left.support Q.right.support
      hU hmean Q.moments (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg n)) R
    intro t ht
    obtain ⟨hn,hs⟩ := hl t ht
    have hi : Integrable (fun z => 1 + t*U z) (E.law (u 0)) :=
      (integrable_const _).add ((hU.integrable (by norm_num)).const_mul _)
    exact Match.change_test R hU (product_density hi hn hs n)
      (fun z => prod_nonneg (fun i _ => hn (z i)))
  rw [Match.weighted_sum hρ, Match.weighted_sum hη] at he
  have h' (t : S) : (fun i => (update θ j (⟨t.val,hS t.property⟩ : Set.Icc (-1:ℝ) 1) i).val) = u t.val := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [u]
    simp [u, update_of_ne hi]
  simp only [h']
  exact he

theorem compare {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ Set.Icc (-1:ℝ) 1)
    (hρ : ∀ᵐ t ∂Q.ρ, t ∈ (S : Set ℝ)) (hη : ∀ᵐ t ∂Q.η, t ∈ (S : Set ℝ))
    (hsize : (n:ℝ) * v ≤ L/(16 * Real.exp 1)) :
    letI := Q.left.prob
    letI := Q.right.prob
    |(Prior.ofMeasure hρ).iid (fun θ : Fin J → S => E.power T (fun i => (θ i).val)) -
      (Prior.ofMeasure hη).iid (fun θ : Fin J → S => E.power T (fun i => (θ i).val))| ≤
        J * (1/4^(L+1)) := by
  haveI := Q.left.prob
  haveI := Q.right.prob
  refine (E.compare_series T hS hρ hη).trans ?_
  by_cases hJ : J = 0
  · simp [hJ]
  obtain ⟨U,_,_,hv,_⟩ := E.shift ⟨0,Nat.pos_of_ne_zero hJ⟩ (fun _ => 0)
    (fun _ => by constructor <;> norm_num)
  have hv₀ : 0 ≤ v := (integral_nonneg fun _ => sq_nonneg _).trans hv
  exact mul_le_mul_of_nonneg_left (Match.tail_root (by positivity) hsize) (Nat.cast_nonneg J)

include E in
theorem finite_risk (hJ : 0 < J) (hc : 0 < cD) (hsize : (n:ℝ) * v ≤ L/(16 * Real.exp 1)) :
    1 - 4 * Real.exp (-2*J*(Q.radius cD)^2) - J * (1/4^(L+1)) ≤ M.risk T r := by
  haveI := Q.left.prob
  haveI := Q.right.prob
  obtain ⟨A,hA,ha⟩ := Q.left.support
  obtain ⟨B,hB,hb⟩ := Q.right.support
  let S := A ∪ B
  have hS : (S : Set ℝ) ⊆ Set.Icc (-1:ℝ) 1 := fun _ ht =>
    (mem_union.mp ht).elim (fun h => hA h) (fun h => hB h)
  have hρ : ∀ᵐ t ∂Q.ρ, t ∈ (S : Set ℝ) := (show ∀ᵐ t ∂Q.ρ, t ∈ (A : Set ℝ) from
    ae_iff.mpr ha).mono fun _ h => mem_union_left _ h
  have hη : ∀ᵐ t ∂Q.η, t ∈ (S : Set ℝ) := (show ∀ᵐ t ∂Q.η, t ∈ (B : Set ℝ) from
    ae_iff.mpr hb).mono fun _ h => mem_union_right _ h
  let p := Prior.ofMeasure hρ
  let q := Prior.ofMeasure hη
  let a (x : S) := |x.val|
  have hu : ∀ x, a x ∈ Set.Icc (0:ℝ) 1 := fun x =>
    ⟨abs_nonneg _, abs_le.mpr (hS x.property)⟩
  have hp : p.expectation a = absMoment Q.ρ := (Match.weighted_sum hρ (fun t => |t|)).symm
  have hq : q.expectation a = absMoment Q.η := (Match.weighted_sum hη (fun t => |t|)).symm
  let f (θ : Fin J → S) := E.power T (fun j => (θ j).val)
  have hdiff : |p.iid f - q.iid f| ≤ J * (1/4^(L+1)) := E.compare T hS hρ hη hsize
  have hn : p.iid f ≤ M.size T + 2 * Real.exp (-2*J*(Q.radius cD)^2) := by
    apply p.average_bound a hJ hu (Q.radius_pos hc) (M.size_nonneg T) f
      (fun θ => (T.mean_mem _).2)
    intro θ hθ
    rw [hp] at hθ
    obtain ⟨y,hy,he⟩ := E.null (fun j => (θ j).val) (fun j => hS (θ j).property) hθ
    have h := M.le_size T hy
    unfold Problem.sample at h
    rw [he] at h
    exact h
  have hm : q.iid (fun θ => 1-f θ) ≤ M.miss T r + 2 * Real.exp (-2*J*(Q.radius cD)^2) := by
    apply q.average_bound a hJ hu (Q.radius_pos hc) (M.miss_nonneg T r) _
      (fun θ => sub_le_self _ (T.mean_mem _).1)
    intro θ hθ
    rw [hq] at hθ
    obtain ⟨y,hy,he⟩ := E.alt (fun j => (θ j).val) (fun j => hS (θ j).property) hθ
    have h := M.le_miss T hy
    unfold Problem.sample at h
    rw [he] at h
    exact h
  rw [Prior.iid, Prior.avg_sub, Prior.avg_const] at hm
  unfold Prior.iid at hdiff hn
  unfold Problem.risk
  linarith [(abs_le.mp hdiff).1]

include E in
theorem randomized_bound (hJ : 0 < J) (hc : 0 < cD) (hsize : (n:ℝ) * v ≤ L/(16 * Real.exp 1))
    {r' : ℝ} (hr : r' ≤ r) :
    1 - 4 * Real.exp (-2*J*(Q.radius cD)^2) - J * (1/4^(L+1)) ≤ M.randomized n r' :=
  le_ciInf fun S => (finite_risk E S hJ hc hsize).trans (M.risk_antitone _ hr)

end Experiment
end AHT.LowerBound.Threshold
