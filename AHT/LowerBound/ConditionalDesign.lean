import AHT.LowerBound.Expansion
import AHT.LowerBound.Density

/-! Conditional design measure and the four branches of the response threshold. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound
open Design Separation Response

variable {J d : ℕ} {X : Type*} [MeasurableSpace X]

structure Balanced (A : Placement J X) (μ : Measure X) : Prop where
  measurable : ∀ j, MeasurableSet (A.E j)
  first : ∀ j, MeasurableSet (A.E₁ j)
  second : ∀ j, MeasurableSet (A.E₂ j)
  aux : MeasurableSet A.aux
  geo : MeasurableSet A.geo
  equal : ∃ v, ∀ j, μ.real (A.E j) = v
  matched : ∀ j, μ.real (A.E₁ j) = μ.real (A.E₂ j)

namespace Grid
variable (G : Grid d J) {A : Placement J X} {μ : Measure X} [IsProbabilityMeasure μ]
  {ν : ℝ}

theorem design_integral_X (hA : Balanced A μ) (ν : ℝ) (w : Bump.Point d) :
    ∫ x, G.design A.toRegions ν x w ∂μ = 1 := by
  obtain ⟨v,hv⟩ := hA.equal
  exact Design.integrate_X hA.measurable hA.first hA.second hv hA.matched w

theorem design_integrable_X (hA : Balanced A μ) (ν : ℝ) (w : Bump.Point d) :
    Integrable (fun x => G.design A.toRegions ν x w) μ := by
  by_contra hi
  have h := G.design_integral_X hA ν w
  rw [integral_undef hi] at h
  exact zero_ne_one h

/-- The reference probability μ is uniform on the structural domain. -/
def xLaw (A : Placement J X) (μ : Measure X) (ν : ℝ) (w : Bump.Point d) :=
  μ.withDensity (fun x => ENNReal.ofReal (G.design A.toRegions ν x w))

theorem xLaw_prob (hA : Balanced A μ) (hν : 0 ≤ ν) (hν' : ν ≤ 1/4) (w : Bump.Point d) :
    IsProbabilityMeasure (G.xLaw A μ ν w) := by
  constructor
  have hn (x : X) : 0 ≤ G.design A.toRegions ν x w :=
    (by norm_num : (0:ℝ) ≤ 7/8).trans (G.design_pos _ hν hν' x w)
  rw [xLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (G.design_integrable_X hA ν w)
      (Filter.Eventually.of_forall hn), G.design_integral_X hA, ENNReal.ofReal_one]

theorem xLaw_integral (hA : Balanced A μ) (hν : 0 ≤ ν) (hν' : ν ≤ 1/4)
    (w : Bump.Point d) (f : X → ℝ) :
    ∫ x, f x ∂G.xLaw A μ ν w = ∫ x, f x * G.design A.toRegions ν x w ∂μ := by
  have hn (x : X) : 0 ≤ G.design A.toRegions ν x w :=
    (by norm_num : (0:ℝ) ≤ 7/8).trans (G.design_pos _ hν hν' x w)
  have hm := (G.design_integrable_X hA ν w).aemeasurable.ennreal_ofReal
  rw [xLaw, integral_withDensity_eq_integral_toReal_smul₀ hm
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by
    simp only [ENNReal.toReal_ofReal (hn x), smul_eq_mul, mul_comm]

theorem xLaw_threshold (hA : Balanced A μ) (hν : 0 ≤ ν) (hν' : ν ≤ 1/4)
    {z t : X → ℝ} (hz : Integrable z μ) (ht : Integrable t μ)
    (K M : ℝ) (w : Bump.Point d) :
    ∫ x, G.threshold A ν z t K M x w ∂G.xLaw A μ ν w =
      G.evaluate ν (integrateCoeff μ (pointCoeff A z t K M)) w := by
  rw [G.xLaw_integral hA hν hν']
  exact G.average_threshold A ν z t K M
    (integrableCoeff_of_measurable A hz ht hA.first hA.aux hA.geo) w

end Grid

namespace Grid
variable {Y : Type*} (G : Grid d J) (A : Placement J Y) (ν : ℝ)
  (t h : Y → ℝ) (K M : ℝ) (x : Y) (w : Bump.Point d)

def branch (y : ℝ) := G.threshold A ν (fun _ => y - h x) t K M x w

theorem branch_eval (φ : Y → ℝ) : G.branch A ν t h K M x w (φ x) =
    G.threshold A ν (fun z => φ z - h z) t K M x w := by
  rfl

theorem no_first (hx : ∀ j, x ∉ A.E₁ j) (y : ℝ) :
    (∑ j, (pointCoeff A (fun _ => y) t K M x).a j) = 0 := by
  simp [pointCoeff, hx]

theorem branch_geo (hx : x ∈ A.geo) :
    G.branch A ν t h K M x w = perturbed (h x) (h x + t x) M
      (G.capSlope ν w) (G.remSlope w) := by
  have h₁ : ∀ j, x ∉ A.E₁ j := fun j h' =>
    Set.disjoint_left.mp (A.away j) (Or.inr hx) (A.first j h')
  funext y
  simp only [branch, threshold, no_first A t K M x h₁, zero_add]
  simp only [pointCoeff,
    Set.indicator_of_mem (Set.mem_union_right _ hx), Set.indicator_of_mem hx, perturbed,
    cap, excess, sub_add_eq_sub_sub]
  ring

theorem branch_first {j : Fin J} (hx : x ∈ A.E₁ j) :
    G.branch A ν t h K M x w = clipped (h x) K := by
  have hn : x ∉ A.aux ∪ A.geo := fun h' =>
    Set.disjoint_left.mp (A.away j) h' (A.first j hx)
  have hg : x ∉ A.geo := fun h' => hn (Or.inr h')
  have hk (k : Fin J) (hkj : k ≠ j) : x ∉ A.E₁ k := fun h' =>
    Set.disjoint_left.mp (A.disjoint k j hkj) (A.first k h') (A.first j hx)
  funext y
  simp only [branch, threshold, pointCoeff, Set.indicator_of_notMem hn,
    Set.indicator_of_notMem hg, zero_mul, add_zero]
  rw [sum_eq_single_of_mem j (mem_univ j)
    (fun k _ hkj => Set.indicator_of_notMem (hk k hkj) _), Set.indicator_of_mem hx]
  simp [clipped]

theorem branch_aux (hx : x ∈ A.aux) :
    G.branch A ν t h K M x w = fun y => y - h x := by
  have hn : x ∉ A.geo := fun h' => Set.disjoint_left.mp A.separate hx h'
  have h₁ : ∀ j, x ∉ A.E₁ j := fun j h' =>
    Set.disjoint_left.mp (A.away j) (Or.inl hx) (A.first j h')
  funext y
  simp only [branch, threshold, no_first A t K M x h₁, zero_add]
  simp only [pointCoeff,
    Set.indicator_of_mem (Set.mem_union_left _ hx), Set.indicator_of_notMem hn, zero_mul, add_zero]

theorem branch_else (hn : x ∉ A.aux ∪ A.geo) (h₁ : ∀ j, x ∉ A.E₁ j) :
    G.branch A ν t h K M x w = fun _ => 0 := by
  have hg : x ∉ A.geo := fun h' => hn (Or.inr h')
  funext y
  simp only [branch, threshold, no_first A t K M x h₁, zero_add]
  simp only [pointCoeff,
    Set.indicator_of_notMem hn, Set.indicator_of_notMem hg, zero_mul, add_zero]

theorem branch_regular (hν : 0 ≤ ν) (hν' : ν ≤ 1/4) :
    Regular (G.branch A ν t h K M x w) := by
  by_cases hx : x ∈ A.aux ∪ A.geo
  · rcases hx with hx | hx
    · rw [branch_aux _ _ _ _ _ _ _ _ _ hx]
      exact regular_linear _
    rw [branch_geo _ _ _ _ _ _ _ _ _ hx]
    apply regular_perturbed
    exact (G.response_coeff hν hν' w).trans (by norm_num)
  by_cases hj : ∃ j, x ∈ A.E₁ j
  · obtain ⟨j,hj⟩ := hj
    rw [branch_first _ _ _ _ _ _ _ _ _ hj]
    exact regular_clipped _ _
  rw [branch_else _ _ _ _ _ _ _ _ _ hx (not_exists.mp hj)]
  exact regular_zero


theorem branch_size (hν : 0 ≤ ν) (hν' : ν ≤ 1/4) (hM : 0 ≤ M)
    {y B T Amax : ℝ} (hy : |y| ≤ B) (hh : |h x| ≤ B) (ht : |t x| ≤ T)
    (hK : 0 ≤ K) (hK' : K ≤ Amax) :
    |G.branch A ν t h K M x w y| ≤ Amax + 3*B + T + 1 := by
  have hB := (abs_nonneg y).trans hy
  have hT := (abs_nonneg _).trans ht
  have hb : |y-h x| ≤ 2*B := by linarith [abs_sub y (h x)]
  by_cases hx : x ∈ A.aux ∪ A.geo
  · rcases hx with hx | hx
    · rw [branch_aux _ _ _ _ _ _ _ _ _ hx]
      linarith
    rw [branch_geo _ _ _ _ _ _ _ _ _ hx]
    have ha : |G.capSlope ν w| + |G.remSlope w| ≤ 1/4 :=
      (G.response_coeff hν hν' w).trans (by norm_num)
    have hp := perturbed_size ha hM hb
      (show |h x + t x - h x| ≤ T by simpa only [add_sub_cancel_left] using ht)
    linarith [abs_sub_abs_le_abs_sub
      (perturbed (h x) (h x + t x) M (G.capSlope ν w) (G.remSlope w) y) (y - h x)]
  by_cases hj : ∃ j, x ∈ A.E₁ j
  · obtain ⟨j,hj⟩ := hj
    rw [branch_first _ _ _ _ _ _ _ _ _ hj, clipped,
      abs_of_nonneg (le_min (le_max_right _ _) hK)]
    linarith [min_le_right (max (y - h x) 0) K]
  rw [branch_else _ _ _ _ _ _ _ _ _ hx (not_exists.mp hj), abs_zero]
  linarith

end Grid
end AHT.LowerBound
