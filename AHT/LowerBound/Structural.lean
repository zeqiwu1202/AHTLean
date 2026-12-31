import AHT.LowerBound.Uniform

/-! Structural functions on the first coordinate block and their traces
on the active regions of X. -/
noncomputable section
open MeasureTheory Finset
open scoped ContDiff
namespace AHT.LowerBound.Rectangle
open Bump

variable {d J : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set (Point d)} (Q : Rectangle μ U) (T : Tiling U J)

def height := 8^d / (T.s^d * mass d * Q.R)
def auxHeight := 1 / (T.s^d * mass d * Q.R)

theorem height_pos : 0 < Q.height T := by
  have h₁ := T.pos
  have h₂ := mass_pos d
  have h₃ := Q.factor
  unfold height
  positivity

theorem auxHeight_pos : 0 < Q.auxHeight T := by
  have h₁ := T.pos
  have h₂ := mass_pos d
  have h₃ := Q.factor
  unfold auxHeight
  positivity

def profileAt (j : Fin J) := structural (T.offset j (1/8)) (T.width/8) (Q.height T)
def profileAux := structural T.b T.s (Q.auxHeight T)

theorem profileAt_nonneg (j : Fin J) (x : Point d) : 0 ≤ Q.profileAt T j x :=
  mul_nonneg (Q.height_pos T).le (profile_nonneg _)

theorem profileAux_nonneg (x : Point d) : 0 ≤ Q.profileAux T x :=
  mul_nonneg (Q.auxHeight_pos T).le (profile_nonneg _)

theorem profileAt_le (j : Fin J) (x : Point d) : Q.profileAt T j x ≤ Q.height T :=
  mul_le_of_le_one_right (Q.height_pos T).le (profile_le_one _)

theorem profileAt_outside (j : Fin J) {x : Point d} (hx : x ∉ T.subcell j (1/8)) :
    Q.profileAt T j x = 0 := by
  rw [profileAt,structural, local_outside (div_pos T.width_pos (by norm_num))
      (Set.Subset.refl _) hx,mul_zero]

theorem profileAux_outside {x : Point d} (hx : x ∉ T.auxiliary) :
    Q.profileAux T x = 0 := by
  rw [profileAux,structural,local_outside T.pos (Set.Subset.refl _) hx,mul_zero]

def localBump (j : Fin J) := Q.region.indicator (Q.profileAt T j ∘ Q.π)
def auxBump := Q.region.indicator (Q.profileAux T ∘ Q.π)

theorem bump_meas (j : Fin J) : Measurable (Q.localBump T j) :=
  ((measurable_const.mul (local_smooth _ _).continuous.measurable).comp Q.meas).indicator
    Q.region_meas

theorem bump_outside (j : Fin J) {x : X} (hx : x ∉ (Q.placement T).E₁ j) :
    Q.localBump T j x = 0 := by
  by_cases h : x ∈ Q.region
  · rw [localBump,Set.indicator_of_mem h]
    exact Q.profileAt_outside T j (fun hi => hx ⟨h,hi⟩)
  exact Set.indicator_of_notMem h _

theorem aux_outside {x : X} (hx : x ∉ (Q.placement T).aux) : Q.auxBump T x = 0 := by
  by_cases h : x ∈ Q.region
  · rw [auxBump,Set.indicator_of_mem h]
    exact Q.profileAux_outside T (fun hi => hx ⟨h,hi⟩)
  exact Set.indicator_of_notMem h _

theorem bump_bounds (j : Fin J) (x : X) : Q.localBump T j x ∈ Set.Icc 0 (Q.height T) := by
  by_cases h : x ∈ Q.region
  · rw [localBump,Set.indicator_of_mem h]
    exact ⟨Q.profileAt_nonneg T j _,Q.profileAt_le T j _⟩
  rw [localBump,Set.indicator_of_notMem h]
  exact ⟨le_rfl,(Q.height_pos T).le⟩

theorem bump_mass (j : Fin J) :
    ∫ x in (Q.placement T).E₁ j, Q.localBump T j x ∂μ = 1/(Q.V * J) := by
  have he : Set.EqOn (Q.localBump T j) (Q.profileAt T j ∘ Q.π) ((Q.placement T).E₁ j) :=
    fun _ hx => Set.indicator_of_mem hx.1 _
  rw [setIntegral_congr_fun ((Q.balanced T).first j) he]
  refine (Q.integral _ (cell_measurable _ _) (T.first_sub j) (Q.profileAt T j)).trans ?_
  have hp := div_pos T.width_pos (by norm_num : (0:ℝ) < 8)
  have h₁ := T.pos
  have h₂ := mass_pos d
  have h₃ := Q.factor
  have h₄ := Q.vol
  have h₅ := T.count
  simp only [profileAt,structural,integral_const_mul,local_integral hp (Set.Subset.refl _),
    height,div_pow,T.width_power]
  field_simp

theorem aux_mass : ∫ x in (Q.placement T).aux, Q.auxBump T x ∂μ = 1/Q.V := by
  have he : Set.EqOn (Q.auxBump T) (Q.profileAux T ∘ Q.π) (Q.placement T).aux :=
    fun _ hx => Set.indicator_of_mem hx.1 _
  rw [setIntegral_congr_fun (Q.balanced T).aux he]
  refine (Q.integral _ (cell_measurable _ _) T.aux_sub (Q.profileAux T)).trans ?_
  have h₁ := T.pos
  have h₂ := mass_pos d
  have h₃ := Q.factor
  have h₄ := Q.vol
  simp only [profileAux,structural,integral_const_mul,local_integral T.pos (Set.Subset.refl _),
    auxHeight]
  field_simp

def combination (a : Fin J → ℝ) (b : ℝ) (x : Point d) :=
  (∑ j, a j * Q.profileAt T j x) + b * Q.profileAux T x

theorem combination_nonneg {a : Fin J → ℝ} {b : ℝ} (ha : ∀ j, 0 ≤ a j) (hb : 0 ≤ b)
    (x : Point d) : 0 ≤ Q.combination T a b x :=
  add_nonneg (sum_nonneg (fun j _ => mul_nonneg (ha j) (Q.profileAt_nonneg T j x)))
    (mul_nonneg hb (Q.profileAux_nonneg T x))

theorem combination_eq (a : Fin J → ℝ) (b : ℝ) {x : X} (hx : x ∈ Q.region) :
    Q.combination T a b (Q.π x) =
      (∑ j, a j * Q.localBump T j x) + b * Q.auxBump T x := by
  simp only [combination,localBump,auxBump,Set.indicator_of_mem hx,Function.comp_apply]

theorem combination_first (a : Fin J → ℝ) (b : ℝ) {j : Fin J} {x : X}
    (hx : x ∈ (Q.placement T).E₁ j) :
    Q.combination T a b (Q.π x) = a j * Q.localBump T j x := by
  have hc := (Q.placement T).first j hx
  have hu : x ∉ (Q.placement T).aux :=
    fun h => Set.disjoint_left.mp ((Q.placement T).away j) (Or.inl h) hc
  rw [Q.combination_eq T a b hx.1,Q.aux_outside T hu,mul_zero,add_zero,sum_eq_single j]
  · intro k _ hk
    have h : x ∉ (Q.placement T).E₁ k :=
      fun hn => Set.disjoint_left.mp ((Q.placement T).disjoint k j hk)
        ((Q.placement T).first k hn) hc
    rw [Q.bump_outside T k h,mul_zero]
  simp

theorem combination_aux (a : Fin J → ℝ) (b : ℝ) {x : X} (hx : x ∈ (Q.placement T).aux) :
    Q.combination T a b (Q.π x) = b * Q.auxBump T x := by
  have hn (j : Fin J) : x ∉ (Q.placement T).E₁ j :=
    fun h => Set.disjoint_left.mp ((Q.placement T).away j)
      (Or.inl hx) ((Q.placement T).first j h)
  rw [Q.combination_eq T a b hx.1]
  simp [Q.bump_outside T _ (hn _)]

theorem combination_smooth (a : Fin J → ℝ) (b : ℝ) :
    ContDiff ℝ ∞ (Q.combination T a b) := by
  unfold combination profileAt profileAux structural
  exact (ContDiff.sum (fun _ _ => contDiff_const.mul
    (contDiff_const.mul (local_smooth _ _)))).add
      (contDiff_const.mul (contDiff_const.mul (local_smooth _ _)))

theorem combination_compact (a : Fin J → ℝ) (b : ℝ) :
    HasCompactSupport (Q.combination T a b) ∧ tsupport (Q.combination T a b) ⊆ U := by
  have hp := div_pos T.width_pos (by norm_num : (0:ℝ) < 8)
  let L (j : Fin J) := localProfile (T.offset j (1/8)) (T.width/8)
  let B := localProfile T.b T.s
  let D := (⋃ j, tsupport (L j)) ∪ tsupport B
  have hd : IsCompact D :=
    (isCompact_iUnion (fun j => local_compact (T.offset j (1/8)) hp)).union
      (local_compact T.b T.pos)
  have hu : D ⊆ U := Set.union_subset
    (Set.iUnion_subset (fun j => (local_support _ hp).trans (T.first_sub j)))
    ((local_support _ T.pos).trans T.aux_sub)
  have hs : Function.support (Q.combination T a b) ⊆ D := by
    intro x hx
    by_contra h
    have hm (j : Fin J) : L j x = 0 := by
      by_contra hn
      exact h (Or.inl (Set.mem_iUnion.mpr ⟨j,subset_tsupport _ hn⟩))
    have hb : B x = 0 := by
      by_contra hn
      exact h (Or.inr (subset_tsupport _ hn))
    apply hx
    change (∑ j, a j * (Q.height T * L j x)) + b * (Q.auxHeight T * B x) = 0
    simp [hm,hb]
  have hh : tsupport (Q.combination T a b) ⊆ D := closure_minimal hs hd.isClosed
  exact ⟨hd.of_isClosed_subset (isClosed_tsupport _) hh,hh.trans hu⟩

end AHT.LowerBound.Rectangle
