import AHT.LowerBound.CoordinateTest

/-! Finite product priors, coordinate replacement and the telescoping bound. -/
noncomputable section
open MeasureTheory Finset Function
namespace AHT.LowerBound

structure Prior (ι : Type*) [Fintype ι] where
  p : ι → ℝ
  nonneg : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

namespace Prior
variable {ι : Type*} [Fintype ι] {J : ℕ}

def ofMeasure {ρ : Measure ℝ} [IsProbabilityMeasure ρ] {S : Finset ℝ}
    (h : ∀ᵐ t ∂ρ, t ∈ (S : Set ℝ)) : Prior S where
  p x := ρ.real {x.val}
  nonneg _ := ENNReal.toReal_nonneg
  total := by simpa using (Match.weighted_sum h (fun _ => 1)).symm

def weight (p : Fin J → Prior ι) (θ : Fin J → ι) := ∏ j, (p j).p (θ j)

def avg (p : Fin J → Prior ι) (f : (Fin J → ι) → ℝ) := ∑ θ, weight p θ * f θ

def iid (p : Prior ι) (f : (Fin J → ι) → ℝ) := avg (fun _ => p) f

theorem weight_nonneg (p : Fin J → Prior ι) (θ : Fin J → ι) : 0 ≤ weight p θ :=
  prod_nonneg fun j _ => (p j).nonneg _

theorem weights_sum (p : Fin J → Prior ι) : ∑ θ, weight p θ = 1 := by
  rw [show (∑ θ, weight p θ) = ∏ j, ∑ t, (p j).p t from
    (Fintype.prod_sum (κ := fun _ => ι) (fun j t => (p j).p t)).symm]
  simp [total]

theorem avg_const (p : Fin J → Prior ι) (c : ℝ) : avg p (fun _ => c) = c := by
  rw [avg, ← sum_mul, weights_sum, one_mul]

theorem avg_le {p : Fin J → Prior ι} {f g : (Fin J → ι) → ℝ}
    (h : ∀ θ, f θ ≤ g θ) : avg p f ≤ avg p g :=
  sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (h θ) (weight_nonneg _ _)

theorem avg_sub (p : Fin J → Prior ι) (f g : (Fin J → ι) → ℝ) :
    avg p (fun θ => f θ - g θ) = avg p f - avg p g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem avg_add (p : Fin J → Prior ι) (f g : (Fin J → ι) → ℝ) :
    avg p (fun θ => f θ + g θ) = avg p f + avg p g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem avg_mul (p : Fin J → Prior ι) (a : ℝ) (f : (Fin J → ι) → ℝ) :
    avg p (fun θ => a * f θ) = a * avg p f := by
  rw [avg, avg, mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem avg_sum {κ : Type*} (p : Fin J → Prior ι) (s : Finset κ)
    (f : κ → (Fin J → ι) → ℝ) :
    avg p (fun θ => ∑ j ∈ s, f j θ) = ∑ j ∈ s, avg p (f j) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem avg_abs_le {p : Fin J → Prior ι} {f : (Fin J → ι) → ℝ} {c : ℝ}
    (h : ∀ θ, |f θ| ≤ c) : |avg p f| ≤ c := by
  rw [abs_le]
  constructor
  · exact (avg_const p (-c)).symm.le.trans (avg_le fun θ => (abs_le.mp (h θ)).1)
  exact (avg_le (p := p) (g := fun _ => c) fun θ => (abs_le.mp (h θ)).2).trans_eq
    (avg_const p c)

private def exchange (j : Fin J) : ((Fin J → ι) × ι) ≃ ((Fin J → ι) × ι) where
  toFun z := (update z.1 j z.2, z.1 j)
  invFun z := (update z.1 j z.2, z.1 j)
  left_inv z := by simp [update_idem, update_eq_self]
  right_inv z := by simp [update_idem, update_eq_self]

theorem resample (p : Fin J → Prior ι) (j : Fin J) (q : Prior ι) (f : (Fin J → ι) → ℝ) :
    avg p (fun θ => ∑ t, q.p t * f (update θ j t)) = avg (update p j q) f := by
  let L (z : (Fin J → ι) × ι) := weight p z.1 * (q.p z.2 * f (update z.1 j z.2))
  let R (z : (Fin J → ι) × ι) := weight (update p j q) z.1 * ((p j).p z.2 * f z.1)
  have he : ∑ z, L z = ∑ z, R z := by
    apply Fintype.sum_equiv (exchange j)
    rintro ⟨θ,t⟩
    have hh : (∏ i ∈ univ.erase j, (update p j q i).p (update θ j t i)) =
        ∏ i ∈ univ.erase j, (p i).p (θ i) := by
      apply prod_congr rfl
      intro i hi
      rw [update_of_ne (mem_erase.mp hi).1, update_of_ne (mem_erase.mp hi).1]
    unfold L R
    change weight p θ * (q.p t * f (update θ j t)) =
      weight (update p j q) (update θ j t) * ((p j).p (θ j) * f (update θ j t))
    rw [weight, weight, ← mul_prod_erase _ _ (mem_univ j), ← mul_prod_erase _ _ (mem_univ j),
      hh, update_self, update_self]
    ring
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at he
  simp only [L, R, ← mul_sum, ← sum_mul, total, one_mul] at he
  exact he

def hybrid (p q : Prior ι) (k : ℕ) (i : Fin J) : Prior ι :=
  if i.val < k then q else p

def coordinateGap (p q : Prior ι) (f : (Fin J → ι) → ℝ) (j : Fin J) (θ : Fin J → ι) :=
  |(∑ t, p.p t * f (update θ j t)) - ∑ t, q.p t * f (update θ j t)|

theorem telescope_average (p q : Prior ι) (f : (Fin J → ι) → ℝ) :
    |p.iid f - q.iid f| ≤ ∑ j : Fin J, avg (hybrid p q j.val) (coordinateGap p q f j) := by
  let E (k : ℕ) := avg (hybrid p q k) f
  have hstep (j : Fin J) : |E (j.val+1) - E j.val| ≤
      avg (hybrid p q j.val) (coordinateGap p q f j) := by
    let k := j.val
    have ht : update (hybrid p q k) j q = hybrid p q (k+1) := by
      funext i
      by_cases hij : i = j
      · subst i
        simp [hybrid, k]
      rw [update_of_ne hij]
      have hne : i.val ≠ k := fun he => hij (Fin.ext he)
      simp only [hybrid, show (i.val < k+1) = (i.val < k) by exact propext (by omega)]
    have hl : update (hybrid p q k) j p = hybrid p q k := by
      have hb : hybrid p q k j = p := by simp [hybrid, k]
      have h' := update_eq_self j (hybrid p q k)
      rw [hb] at h'
      exact h'
    let g := fun θ => (∑ t, p.p t * f (update θ j t)) - ∑ t, q.p t * f (update θ j t)
    have he : |avg (hybrid p q k) g| ≤ avg (hybrid p q k) (coordinateGap p q f j) := by
      unfold avg
      apply le_trans (abs_sum_le_sum_abs _ _)
      apply sum_le_sum
      intro θ _
      rw [abs_mul, abs_of_nonneg (weight_nonneg _ _)]
      exact le_rfl
    unfold g at he
    rw [avg_sub, resample, resample, hl, ht, abs_sub_comm] at he
    exact he
  have h₀ : E 0 = p.iid f := by
    unfold E hybrid iid
    simp
  have hJ : E J = q.iid f := by
    unfold E hybrid iid
    simp
  rw [← h₀, ← hJ, abs_sub_comm, ← sum_range_sub]
  apply le_trans (abs_sum_le_sum_abs _ _)
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_le_sum (fun j _ => hstep j)

/-- The supremum over remaining coordinates is taken separately for each j. -/
theorem telescope_sup (p q : Prior ι) (f : (Fin J → ι) → ℝ) :
    |p.iid f - q.iid f| ≤ ∑ j : Fin J, ⨆ θ, coordinateGap p q f j θ := by
  apply le_trans (telescope_average p q f)
  apply sum_le_sum
  intro j _
  exact (avg_le (g := fun _ => ⨆ θ, coordinateGap p q f j θ)
    (fun θ => le_ciSup (Set.finite_range _).bddAbove θ)).trans_eq (avg_const _ _)

theorem telescope (p q : Prior ι) (f : (Fin J → ι) → ℝ) {ε : ℝ}
    (h : ∀ j θ, |(∑ t, p.p t * f (update θ j t)) -
      ∑ t, q.p t * f (update θ j t)| ≤ ε) :
    |p.iid f - q.iid f| ≤ J * ε := by
  haveI : Nonempty ι := by
    by_contra! h0
    have hu := p.total
    simp at hu
  refine (telescope_sup p q f).trans ?_
  calc
    _ ≤ ∑ _j : Fin J, ε := sum_le_sum fun j _ => ciSup_le (h j)
    _ = _ := by simp

section
variable {Ω κ : Type*} (p q : Prior ι) (u : ι → κ)
  (f : Ω → (Fin J → κ) → ℝ)

def coordinateVariation (j : Fin J) (θ : Fin J → κ) :=
  ⨆ T : Ω, |(∑ t, p.p t * f T (update θ j (u t))) -
    ∑ t, q.p t * f T (update θ j (u t))|

def productVariation :=
  ⨆ T : Ω, |p.iid (fun θ => f T (u ∘ θ)) - q.iid (fun θ => f T (u ∘ θ))|

variable {ε : ℝ} (h : ∀ j θ T,
  |(∑ t, p.p t * f T (update θ j (u t))) - ∑ t, q.p t * f T (update θ j (u t))| ≤ ε)

private theorem bounded_range {α : Type*} {g : α → ℝ} {a : ℝ} (ha : ∀ t, g t ≤ a) :
    BddAbove (Set.range g) := by
  refine ⟨a,?_⟩
  rintro _ ⟨t,rfl⟩
  exact ha t

include h

theorem variation_bounds [Nonempty Ω] :
    productVariation p q u f ≤
      ∑ j : Fin J, avg (hybrid p q j.val) (fun θ => coordinateVariation p q u f j (u ∘ θ)) ∧
    (∑ j : Fin J, avg (hybrid p q j.val) (fun θ => coordinateVariation p q u f j (u ∘ θ))) ≤
      ∑ j : Fin J, ⨆ θ, coordinateVariation p q u f j θ ∧
    (∑ j : Fin J, ⨆ θ, coordinateVariation p q u f j θ) ≤ J * ε := by
  haveI : Nonempty ι := by
    by_contra! h0
    have hu := p.total
    simp at hu
  haveI : Nonempty κ := Nonempty.map u ‹Nonempty ι›
  have hc (j : Fin J) (θ : Fin J → κ) : coordinateVariation p q u f j θ ≤ ε :=
    ciSup_le (h j θ)
  refine ⟨ciSup_le fun T => (telescope_average p q _).trans ?_, ?_, ?_⟩
  · apply sum_le_sum
    intro j _
    apply avg_le
    intro θ
    have he (t : ι) : u ∘ update θ j t = update (u ∘ θ) j (u t) := by
      funext i
      by_cases hi : i = j
      · subst i
        simp
      simp [update_of_ne hi]
    unfold coordinateGap
    simp only [he]
    exact le_ciSup (bounded_range (h j (u ∘ θ))) T
  · apply sum_le_sum
    intro j _
    exact (avg_le (g := fun _ => ⨆ θ, coordinateVariation p q u f j θ)
      (fun θ => le_ciSup (bounded_range (hc j)) (u ∘ θ))).trans_eq
      (avg_const _ _)
  calc
    _ ≤ ∑ _j : Fin J, ε := sum_le_sum fun j _ => ciSup_le (hc j)
    _ = _ := by simp

theorem telescope_box (T : Ω) :
    |p.iid (fun θ => f T (u ∘ θ)) - q.iid (fun θ => f T (u ∘ θ))| ≤ J * ε := by
  haveI : Nonempty Ω := ⟨T⟩
  obtain ⟨h₁,h₂,h₃⟩ := variation_bounds p q u f h
  have hu (S : Ω) :
      |p.iid (fun θ => f S (u ∘ θ)) - q.iid (fun θ => f S (u ∘ θ))| ≤ J * ε := by
    apply telescope
    intro j θ
    have he (t : ι) : u ∘ update θ j t = update (u ∘ θ) j (u t) := by
      funext i
      by_cases hi : i = j
      · subst i
        simp
      simp [update_of_ne hi]
    simp only [he]
    exact h j (u ∘ θ) S
  exact (le_ciSup (bounded_range hu) T).trans (h₁.trans (h₂.trans h₃))

end

end Prior
end AHT.LowerBound
