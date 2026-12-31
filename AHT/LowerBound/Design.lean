import AHT.LowerBound.Profiles

/-! Positivity and both marginal identities for the design density. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound.Design

variable {J : ℕ} {X W : Type*}

def c₀ (B : ℝ) : ℝ := 1 / (8 * max 1 B)

theorem c₀_pos (B : ℝ) : 0 < c₀ B := by unfold c₀; positivity

theorem c₀_bound (B : ℝ) : c₀ B * B ≤ 1/8 := by
  have hm : 0 < max 1 B := by positivity
  rw [c₀, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith [le_max_right (1 : ℝ) B]

/-- Structural cells and their two subregions. -/
structure Regions (J : ℕ) (X : Type*) where
  E : Fin J → Set X
  E₁ : Fin J → Set X
  E₂ : Fin J → Set X
  first : ∀ j, E₁ j ⊆ E j
  second : ∀ j, E₂ j ⊆ E j
  disjoint : ∀ j k, j ≠ k → Disjoint (E j) (E k)

def ind (U : Set X) (x : X) : ℝ := U.indicator 1 x

def diff (A : Regions J X) (j : Fin J) (x : X) := ind (A.E₁ j) x - ind (A.E₂ j) x

theorem ind_bounds (U : Set X) (x : X) : 0 ≤ ind U x ∧ ind U x ≤ 1 := by
  by_cases h : x ∈ U <;> simp [ind, h]

theorem diff_bound (A : Regions J X) (j : Fin J) (x : X) : |diff A j x| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := ind_bounds (A.E₁ j) x
  obtain ⟨h₃,h₄⟩ := ind_bounds (A.E₂ j) x
  unfold diff
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem outside {A : Regions J X} {j : Fin J} {x : X} (hx : x ∉ A.E j) :
    ind (A.E j) x = 0 ∧ diff A j x = 0 := by
  have hl : x ∉ A.E₁ j := fun h => hx (A.first j h)
  have hr : x ∉ A.E₂ j := fun h => hx (A.second j h)
  simp [ind, diff, hx, hl, hr]

def contrast (b : Fin J → W → ℝ) (j : Fin J) (w : W) :=
  (J : ℝ) * b j w - ∑ k, b k w

def p (A : Regions J X) (b u : Fin J → W → ℝ) (B ν : ℝ) (x : X) (w : W) : ℝ :=
  1 + (ν / 2) * (∑ j, ind (A.E j) x * contrast b j w) +
    c₀ B * ν * √J * (∑ j, diff A j x * u j w)

variable {A : Regions J X} {b u : Fin J → W → ℝ} {B ν : ℝ} {x : X} {w : W}

theorem p_outside (hx : ∀ j, x ∉ A.E j) : p A b u B ν x w = 1 := by
  have hi (j : Fin J) := (outside (hx j)).1
  have hd (j : Fin J) := (outside (hx j)).2
  simp [p, hi, hd]

theorem p_inside {j : Fin J} (hx : x ∈ A.E j) : p A b u B ν x w =
    1 + (ν/2) * contrast b j w + c₀ B * ν * √J * (diff A j x * u j w) := by
  have h (k : Fin J) (hk : k ≠ j) : x ∉ A.E k :=
    fun h' => Set.disjoint_left.mp (A.disjoint k j hk) h' hx
  rw [p, sum_eq_single_of_mem j (mem_univ j)
      (fun k _ hk => by rw [(outside (h k hk)).1, zero_mul]),
    sum_eq_single_of_mem j (mem_univ j)
      (fun k _ hk => by rw [(outside (h k hk)).2, zero_mul])]
  simp [ind, hx]

theorem perturbation_bound (hν : 0 ≤ ν) (j : Fin J) (hb : 0 ≤ b j w)
    (hu : |u j w| ≤ B * √J * b j w) :
    |c₀ B * ν * √J * (diff A j x * u j w)| ≤ ν * J * b j w / 8 := by
  have hc := c₀_pos B
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ c₀ B * ν * √J), abs_mul]
  calc
    _ ≤ c₀ B * ν * √J * (B * √J * b j w) :=
      mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (abs_nonneg _) (diff_bound _ _ _)).trans hu) (by positivity)
    _ = (c₀ B * B) * (ν * J * b j w) := by
      rw [show c₀ B * ν * √J * (B * √J * b j w) =
        (c₀ B * B) * (ν * (√J)^2 * b j w) by ring, Real.sq_sqrt (by positivity)]
    _ ≤ (1/8) * (ν * J * b j w) :=
      mul_le_mul_of_nonneg_right (c₀_bound _) (by positivity)
    _ = _ := by ring

theorem p_lower (hν : 0 ≤ ν) (hν' : ν ≤ 1/4)
    (hb : ∀ j, 0 ≤ b j w) (hs : ∑ j, b j w ≤ 1)
    (hu : ∀ j, |u j w| ≤ B * √J * b j w) : 7/8 ≤ p A b u B ν x w := by
  by_cases h : ∃ j, x ∈ A.E j
  · obtain ⟨j, hj⟩ := h
    have he := (abs_le.mp
      (perturbation_bound (A := A) (x := x) hν j (hb j) (hu j))).1
    rw [p_inside hj, contrast]
    have hn : 0 ≤ ν * J * b j w := mul_nonneg (by positivity) (hb j)
    linarith [mul_le_mul_of_nonneg_left hs hν]
  rw [p_outside (not_exists.mp h)]
  norm_num

theorem sum_contrast (b : Fin J → W → ℝ) (w : W) : ∑ j, contrast b j w = 0 := by
  unfold contrast
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self]

section Marginals
variable [MeasurableSpace X] [MeasurableSpace W] {μ : Measure X} {ρ : Measure W}


theorem contrast_integrable (hb : ∀ j, Integrable (b j) ρ) (j : Fin J) :
    Integrable (contrast b j) ρ :=
  ((hb j).const_mul _).sub (integrable_finsetSum _ (fun k _ => hb k))

theorem contrast_mean (hb : ∀ j, Integrable (b j) ρ)
    (he : ∀ j k, ∫ w, b j w ∂ρ = ∫ w, b k w ∂ρ) (j : Fin J) :
    ∫ w, contrast b j w ∂ρ = 0 := by
  unfold contrast
  rw [integral_sub ((hb j).const_mul _) (integrable_finsetSum _ (fun k _ => hb k)),
    integral_const_mul, integral_finsetSum _ (fun k _ => hb k)]
  have h := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun k _ => he k j)
  rw [h, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self]

private theorem integrate_three [IsProbabilityMeasure ρ] {f g : W → ℝ}
    (hf : Integrable f ρ) (hg : Integrable g ρ) :
    ∫ w, 1 + f w + g w ∂ρ = 1 + (∫ w, f w ∂ρ) + (∫ w, g w ∂ρ) := by
  have h : Integrable (fun w => 1 + f w) ρ := (integrable_const _).add hf
  rw [integral_add h hg, integral_add (integrable_const _) hf]
  simp

omit [MeasurableSpace X] in
theorem integrate_W [IsProbabilityMeasure ρ] (hb : ∀ j, Integrable (b j) ρ) (hu : ∀ j, Integrable (u j) ρ)
    (he : ∀ j k, ∫ w, b j w ∂ρ = ∫ w, b k w ∂ρ)
    (hz : ∀ j, ∫ w, u j w ∂ρ = 0) (x : X) :
    ∫ w, p A b u B ν x w ∂ρ = 1 := by
  have h₁ (j : Fin J) (_ : j ∈ univ) :=
    (contrast_integrable hb j).const_mul (ind (A.E j) x)
  have h₂ (j : Fin J) (_ : j ∈ univ) := (hu j).const_mul (diff A j x)
  have hi := (integrable_finsetSum _ h₁).const_mul (ν/2)
  have hj := (integrable_finsetSum _ h₂).const_mul (c₀ B * ν * √J)
  unfold p
  rw [integrate_three hi hj,
    integral_const_mul, integral_const_mul, integral_finsetSum _ h₁, integral_finsetSum _ h₂]
  simp [integral_const_mul, contrast_mean hb he, hz]

theorem ind_integrable [IsFiniteMeasure μ] {U : Set X} (h : MeasurableSet U) : Integrable (ind U) μ :=
  (integrable_const (1 : ℝ)).indicator h

theorem ind_mean {U : Set X} (h : MeasurableSet U) : ∫ x, ind U x ∂μ = μ.real U :=
  integral_indicator_one h

omit [MeasurableSpace W] in
theorem integrate_X [IsProbabilityMeasure μ] (hE : ∀ j, MeasurableSet (A.E j)) (h₁ : ∀ j, MeasurableSet (A.E₁ j))
    (h₂ : ∀ j, MeasurableSet (A.E₂ j)) {v : ℝ} (he : ∀ j, μ.real (A.E j) = v)
    (hz : ∀ j, μ.real (A.E₁ j) = μ.real (A.E₂ j)) (w : W) :
    ∫ x, p A b u B ν x w ∂μ = 1 := by
  have hd (j : Fin J) : Integrable (diff A j) μ :=
    (ind_integrable (h₁ j)).sub (ind_integrable (h₂ j))
  have hdm (j : Fin J) : ∫ x, diff A j x ∂μ = 0 := by
    rw [show diff A j = fun x => ind (A.E₁ j) x - ind (A.E₂ j) x from rfl,
      integral_sub (ind_integrable (h₁ j)) (ind_integrable (h₂ j)),
      ind_mean (h₁ j), ind_mean (h₂ j), hz j, sub_self]
  have h₃ (j : Fin J) (_ : j ∈ univ) :=
    (ind_integrable (μ := μ) (hE j)).mul_const (contrast b j w)
  have h₄ (j : Fin J) (_ : j ∈ univ) := (hd j).mul_const (u j w)
  have hi := (integrable_finsetSum _ h₃).const_mul (ν/2)
  have hj := (integrable_finsetSum _ h₄).const_mul (c₀ B * ν * √J)
  unfold p
  rw [integrate_three hi hj,
    integral_const_mul, integral_const_mul, integral_finsetSum _ h₃, integral_finsetSum _ h₄]
  have hm (j : Fin J) : ∫ x, ind (A.E j) x ∂μ = v := (ind_mean (hE j)).trans (he j)
  simp [integral_mul_const, hm, hdm, ← mul_sum, sum_contrast]

end Marginals
end AHT.LowerBound.Design
