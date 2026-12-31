import AHT.LowerBound.AtomCount

/-! Finite-sample testing inequality from both boundary traces. -/
noncomputable section
open MeasureTheory Finset Function
namespace AHT.LowerBound
open Design Bump

namespace BoundaryFamily
variable {d J n L : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {P : Model d J μ} (F : BoundaryFamily P)

def box : Set ℝ := Set.Icc (-F.Δ) 1

omit [IsProbabilityMeasure μ] in
theorem box_subset : F.box ⊆ Set.Icc (-1) 1 := by
  exact Set.Icc_subset_Icc (by linarith [F.Δ_le]) le_rfl

omit [IsProbabilityMeasure μ] in
theorem box_null : Set.Icc (0:ℝ) 1 ⊆ F.box :=
  Set.Icc_subset_Icc (neg_nonpos.mpr F.Δ_pos.le) le_rfl

omit [IsProbabilityMeasure μ] in
theorem box_left : -F.Δ ∈ F.box :=
  ⟨le_rfl,by linarith [F.Δ_pos]⟩

def power (g : (Fin J → ℝ) → P.Functions) (T : Test (Fin n → Model.Obs d X))
    (θ : Fin J → ℝ) := T.mean (Measure.pi (fun _ : Fin n => P.obsLaw (g θ)))

theorem compare_series {ρ η : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]
    {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ F.box)
    (hρ : ∀ᵐ t ∂ρ, t ∈ (S : Set ℝ)) (hη : ∀ᵐ t ∂η, t ∈ (S : Set ℝ))
    (hm : MatchMoments L ρ η)
    (g : (Fin J → ℝ) → P.Functions) (hg : ∀ θ, (∀ j, θ j ∈ F.box) → F.Trace θ 1 (g θ).val)
    (T : Test (Fin n → Model.Obs d X)) :
    |(Prior.ofMeasure hρ).iid (fun θ : Fin J → S => power g T (fun i => (θ i).val)) -
      (Prior.ofMeasure hη).iid (fun θ : Fin J → S => power g T (fun i => (θ i).val))| ≤
        J * (Real.sqrt (Match.tail L ((n:ℝ) * (P.ν^2 * F.δ^2 / (32 * J))))) := by
  apply Prior.telescope_box (Prior.ofMeasure hρ) (Prior.ofMeasure hη)
    (fun t : S => (⟨t.val,hS t.property⟩ : F.box))
    (fun R : Test (Fin n → Model.Obs d X) => fun θ => power g R (fun i => (θ i).val))
    _ T
  intro j θ R
  let v (t : ℝ) := update (fun i => (θ i).val) j t
  have hv (t : ℝ) (ht : t ∈ F.box) : ∀ i, v t i ∈ F.box := by
    intro i
    by_cases h : i = j
    · subst i
      simpa only [v, update_self] using ht
    rw [show v t i = (θ i).val from update_of_ne h _ _]
    exact (θ i).property
  have hx : FiniteOn ρ F.box := ⟨S,hS,ae_iff.mp hρ⟩
  have hy : FiniteOn η F.box := ⟨S,hS,ae_iff.mp hη⟩
  have he := F.one_coordinate_series j F.box_subset (F.box_null ⟨le_rfl,zero_le_one⟩)
    hx hy hm v (fun t => g (v t)) (fun t ht => hg _ (hv t ht))
    (fun _ _ => update_self _ _ _)
    (fun _ _ _ hi => (update_of_ne hi _ _).trans (update_of_ne hi (0:ℝ) (fun i => (θ i).val)).symm) R
  rw [Match.weighted_sum hρ, Match.weighted_sum hη] at he
  have h' (t : S) : (fun i => (update θ j (⟨t.val,hS t.property⟩ : F.box) i).val) = v t.val := by
    funext i
    by_cases hi : i = j
    · subst i
      simp [v]
    simp [v, update_of_ne hi]
  simp only [h']
  exact he

theorem compare {ρ η : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]
    {S : Finset ℝ} (hS : (S : Set ℝ) ⊆ F.box)
    (hρ : ∀ᵐ t ∂ρ, t ∈ (S : Set ℝ)) (hη : ∀ᵐ t ∂η, t ∈ (S : Set ℝ))
    (hm : MatchMoments L ρ η) (hsize : (n:ℝ) * (P.ν^2 * F.δ^2 / (32 * J)) ≤ L/(16 * Real.exp 1))
    (g : (Fin J → ℝ) → P.Functions) (hg : ∀ θ, (∀ j, θ j ∈ F.box) → F.Trace θ 1 (g θ).val)
    (T : Test (Fin n → Model.Obs d X)) :
    |(Prior.ofMeasure hρ).iid (fun θ : Fin J → S => power g T (fun i => (θ i).val)) -
      (Prior.ofMeasure hη).iid (fun θ : Fin J → S => power g T (fun i => (θ i).val))| ≤
        J * (1/4^(L+1)) := by
  exact (F.compare_series hS hρ hη hm g hg T).trans
    (mul_le_mul_of_nonneg_left (Match.tail_root (by positivity) hsize) (Nat.cast_nonneg J))

variable (C : Classes P.Functions) (regular : ProbabilityMeasure (Model.Obs d X) → Prop)

def admissibleLaw (h : P.Functions) (hc : h ∈ C.full)
    (hr : regular ⟨P.obsLaw h,inferInstance⟩) : P.core.admissible C regular :=
  ⟨⟨P.obsLaw h, inferInstance⟩,hr,h,hc,P.structural h⟩

def separationRate (cD : ℝ) :=
  P.c * c₀ P.G.bound * cD / (P.V * √8) * P.ν * F.Δ * F.δ

/-- The two structural choices required of the geometry and smoothness
construction. The regularity predicate is the one used in the core problem. -/
structure Choices (F : BoundaryFamily P) (C : Classes P.Functions)
    (regular : ProbabilityMeasure (Model.Obs d X) → Prop) (cD : ℝ) where
  g₀ : (Fin J → ℝ) → P.Functions
  g₁ : (Fin J → ℝ) → P.Functions
  null_trace : ∀ θ, (∀ j, θ j ∈ Set.Icc 0 1) → F.Trace θ 0 (g₀ θ).val
  alt_trace : ∀ θ, (∀ j, θ j ∈ F.box) → F.Trace θ 1 (g₁ θ).val
  restricted : ∀ θ, (∀ j, θ j ∈ Set.Icc 0 1) → g₀ θ ∈ C.restricted
  full : ∀ θ, (∀ j, θ j ∈ F.box) → g₁ θ ∈ C.full
  law_regular : ∀ θ, (∀ j, θ j ∈ F.box) → regular ⟨P.obsLaw (g₁ θ),inferInstance⟩
  positive : 0 ≤ cD
  geometry : ∀ φ ∈ C.restricted, cD * F.Δ * F.δ ≤ P.V *
    ∫ x in P.A.geo, |φ.val x - P.h₀ x - P.t x| ∂μ

variable {F C regular} {cD : ℝ} (B : F.Choices C regular cD)
  (T : Test (Fin n → Model.Obs d X))

include B in
theorem null_power {θ : Fin J → ℝ} (hθ : ∀ j, θ j ∈ Set.Icc 0 1) :
    power B.g₁ T θ ≤ (P.core.problem C regular).size T := by
  have hb : ∀ j, θ j ∈ F.box := fun j => F.box_null (hθ j)
  have he : P.obsLaw (B.g₀ θ) = P.obsLaw (B.g₁ θ) :=
    F.same_law (B.null_trace θ hθ) (B.alt_trace θ hb)
  have hc := B.restricted θ hθ
  let p := admissibleLaw C regular (B.g₁ θ) (B.full θ hb) (B.law_regular θ hb)
  have hp : p ∈ (P.core.problem C regular).null := by
    change C.isNull (P.core.moment (P.obsLaw (B.g₁ θ)))
    have e : (⟨P.obsLaw (B.g₀ θ), inferInstance⟩ : ProbabilityMeasure (Model.Obs d X)) =
        ⟨P.obsLaw (B.g₁ θ), inferInstance⟩ := Subtype.ext he
    exact congrArg (fun m : ProbabilityMeasure (Model.Obs d X) =>
      C.isNull (P.core.moment (m : Measure _))) e ▸ P.null C hc
  exact (P.core.problem C regular).le_size T hp

include B in
theorem alt_miss {θ : Fin J → ℝ} (hθ : ∀ j, θ j ∈ F.box)
    (S : Finset (Fin J)) (hs : (J:ℝ)/4 ≤ S.card)
    (hz : ∀ j ∈ S, θ j = -F.Δ) :
    1 - power B.g₁ T θ ≤ (P.core.problem C regular).miss T (F.separationRate cD) := by
  let p := admissibleLaw C regular (B.g₁ θ) (B.full θ hθ) (B.law_regular θ hθ)
  have hp : p ∈ (P.core.problem C regular).alternative (F.separationRate cD) :=
    F.separated (B.alt_trace θ hθ) C B.positive B.geometry S hs hz
  exact (P.core.problem C regular).le_miss T hp

include B in
theorem finite_risk (hL : 1 ≤ L) (hΔ : F.Δ = delta L)
    (hsize : (n:ℝ) * (P.ν^2 * F.δ^2 / (32 * J)) ≤ L/(16 * Real.exp 1)) :
    1 - Real.exp (-((J:ℝ)/8)) - J * (1/4^(L+1)) ≤ (P.core.problem C regular).risk T
      (F.separationRate cD) := by
  classical
  obtain ⟨ρ,η,hp,hq,hr,he,_,_,hm,_,ha,hb⟩ := priors L hL
  haveI := hp
  haveI := hq
  rw [← hΔ] at he ha
  obtain ⟨S,hS,hs⟩ := hr
  obtain ⟨U,hU,hu⟩ := he
  let R := insert (-F.Δ) (S ∪ U)
  have hR : (↑R : Set ℝ) ⊆ F.box := by
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact F.box_left
    rcases mem_union.mp ht with h | h
    · exact F.box_null (hS h)
    rcases hU h with ht | ht
    · exact F.box_null ht
    rw [Set.mem_singleton_iff.mp ht]
    exact F.box_left
  have hr' : ∀ᵐ t ∂ρ, t ∈ (R : Set ℝ) := (show ∀ᵐ t ∂ρ, t ∈ (S : Set ℝ)
    from ae_iff.mpr hs).mono fun _ h => mem_insert_of_mem (mem_union_left _ h)
  have he' : ∀ᵐ t ∂η, t ∈ (R : Set ℝ) := (show ∀ᵐ t ∂η, t ∈ (U : Set ℝ)
    from ae_iff.mpr hu).mono fun _ h => mem_insert_of_mem (mem_union_right _ h)
  let p := Prior.ofMeasure hr'
  let q := Prior.ofMeasure he'
  let a : R := ⟨-F.Δ,mem_insert_self _ _⟩
  let M := P.core.problem C regular
  let f (θ : Fin J → R) := power B.g₁ T (fun j => (θ j).val)
  have hdiff : |p.iid f - q.iid f| ≤ J * (1/4^(L+1)) :=
    F.compare hR hr' he' hm hsize B.g₁ B.alt_trace T
  have hnull : p.iid f ≤ M.size T := by
    apply le_trans _ (Prior.avg_const (fun _ : Fin J => p) (M.size T)).le
    apply sum_le_sum
    intro θ _
    by_cases ht : ∀ j, (θ j).val ∈ Set.Icc (0:ℝ) 1
    · exact mul_le_mul_of_nonneg_left (null_power B T ht) (Prior.weight_nonneg _ _)
    obtain ⟨j,hj⟩ := not_forall.mp ht
    have hzero : p.p (θ j) = 0 := by
      change ρ.real {(θ j).val} = 0
      have hx : {(θ j).val} ⊆ (↑S : Set ℝ)ᶜ := Set.singleton_subset_iff.mpr
        (fun h => hj (hS h))
      rw [Measure.real_def,measure_mono_null hx hs, ENNReal.toReal_zero]
    have hw : Prior.weight (fun _ : Fin J => p) θ = 0 := prod_eq_zero (mem_univ j) hzero
    rw [hw,zero_mul,zero_mul]
  have hmiss := q.miss_bound a P.G.count hb.le ha f
    (fun _ => (T.mean_mem _).1) (M.miss_nonneg T (F.separationRate cD))
    (fun θ hs => alt_miss B T (θ := fun j => (θ j).val) (fun j => hR (θ j).property)
      (Prior.hits a θ) hs (fun _ hj => congrArg Subtype.val (mem_filter.mp hj).2))
  change _ ≤ M.size T + M.miss T (F.separationRate cD)
  linarith [(abs_le.mp hdiff).1]

include B in
theorem randomized_bound (hL : 1 ≤ L) (hΔ : F.Δ = delta L)
    (hsize : (n:ℝ) * (P.ν^2 * F.δ^2 / (32 * J)) ≤ L/(16 * Real.exp 1)) {r : ℝ}
    (hr : r ≤ F.separationRate cD) :
    1 - Real.exp (-((J:ℝ)/8)) - J * (1/4^(L+1)) ≤ (P.core.problem C regular).randomized n r :=
  le_ciInf fun S => (finite_risk B S hL hΔ hsize).trans
    ((P.core.problem C regular).risk_antitone _ hr)

end BoundaryFamily
end AHT.LowerBound
