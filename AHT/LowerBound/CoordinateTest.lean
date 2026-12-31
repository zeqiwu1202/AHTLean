import AHT.LowerBound.MixtureMoment

/-! One-step mixture comparison, uniform over all measurable [0,1]-valued tests. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound.Match

variable {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {U : Z → ℝ} {n L : ℕ} {ρ η : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]

def ratio (U : Z → ℝ) (t : ℝ) (z : Fin n → Z) := ∏ i, (1 + t * U (z i))

theorem ratio_mem (hu : MemLp U 2 μ) (t : ℝ) :
    MemLp (ratio U t) 2 (Measure.pi (fun _ : Fin n => μ)) := by
  have hi : Integrable (fun z => 1 + t * U z) μ :=
    (integrable_const _).add ((hu.integrable (by norm_num)).const_mul _)
  have h : Integrable (ratio U t) (Measure.pi (fun _ : Fin n => μ)) :=
    Integrable.fintype_prod (f := fun _ z => 1 + t*U z) (fun _ => hi)
  apply (memLp_two_iff_integrable_sq h.aestronglyMeasurable).mpr
  have hs : Integrable (fun z => (1 + t * U z)^2) μ :=
    ((memLp_const (1 : ℝ)).add (hu.const_mul _)).integrable_sq
  simp only [ratio, ← prod_pow]
  exact Integrable.fintype_prod (f := fun _ z => (1+t*U z)^2) (fun _ => hs)

theorem difference_mem (hρ : FiniteOn ρ (Set.Icc (-1) 1)) (hη : FiniteOn η (Set.Icc (-1) 1))
    (hu : MemLp U 2 μ) :
    MemLp (difference ρ η U n) 2 (Measure.pi (fun _ : Fin n => μ)) := by
  have hmem {π : Measure ℝ} [IsProbabilityMeasure π] (hp : FiniteOn π (Set.Icc (-1) 1)) :
      MemLp (fun z => ∫ t, ratio U t z ∂π) 2 (Measure.pi (fun _ : Fin n => μ)) := by
    obtain ⟨S,_,hs⟩ := hp
    have ha : ∀ᵐ t ∂π, t ∈ (S : Set ℝ) := ae_iff.mpr hs
    simp only [weighted_sum ha]
    exact memLp_finsetSum _ fun i _ => (ratio_mem hu i.val).const_mul _
  exact (hmem hρ).sub (hmem hη)

theorem change_test (T : Test (Fin n → Z)) (hu : MemLp U 2 μ)
    {R : Measure (Fin n → Z)} [IsProbabilityMeasure R] {t : ℝ}
    (he : R = (Measure.pi (fun _ : Fin n => μ)).withDensity
      (fun z => ENNReal.ofReal (ratio U t z)))
    (hn : ∀ z : Fin n → Z, 0 ≤ ratio U t z) :
    T.mean R - 1/2 = ∫ z, ratio U t z * (T.reject z - 1/2) ∂Measure.pi (fun _ : Fin n => μ) := by
  have hm := (ratio_mem (n := n) hu t).aestronglyMeasurable.aemeasurable
  have hc : T.mean R - 1/2 = ∫ z, T.reject z - 1/2 ∂R := by
    rw [integral_sub (T.integrable R) (integrable_const _)]
    simp [Test.mean]
  rw [hc, he, integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z => by
    simp only [ENNReal.toReal_ofReal (hn z), smul_eq_mul])

private theorem prior_integral {D : Set ℝ} (hρ : FiniteOn ρ D) (hu : MemLp U 2 μ)
    (A : ℝ → ℝ) (T : Test (Fin n → Z))
    (he : ∀ t ∈ D, A t = ∫ z, ratio U t z * (T.reject z - 1/2) ∂Measure.pi (fun _ : Fin n => μ)) :
    ∫ t, A t ∂ρ =
      ∫ z, (∫ t, ratio U t z ∂ρ) * (T.reject z - 1/2) ∂Measure.pi (fun _ : Fin n => μ) := by
  obtain ⟨S,hS,hs⟩ := hρ
  have ha : ∀ᵐ t ∂ρ, t ∈ (S : Set ℝ) := ae_iff.mpr hs
  have hi (t : ℝ) :
      Integrable (fun z => ratio U t z * (T.reject z - 1/2)) (Measure.pi (fun _ : Fin n => μ)) :=
    ((ratio_mem hu t).integrable (by norm_num)).mul_bdd
      (T.measurable.sub measurable_const).aestronglyMeasurable
      (c := 1/2) (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [(T.bounds z).1, (T.bounds z).2])
  simp only [weighted_sum ha, sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (hi i.val).const_mul (ρ.real {i.val}))]
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul, he _ (hS i.property)]

theorem abs_mean_le {a : ℝ} (ha : 0 < a) (hi : MemLp U 2 μ)
    (h₂ : (∫ z, U z^2 ∂μ) ≤ a^2) : (∫ z, |U z| ∂μ) ≤ a := by
  have h := integral_mono (((hi.integrable (by norm_num)).abs).const_mul (2*a))
    (hi.integrable_sq.add (integrable_const (a^2))) (fun z => by
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (|U z|-a), sq_abs (U z)])
  rw [integral_const_mul, integral_add' hi.integrable_sq (integrable_const _)] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  nlinarith

theorem difference_L1_series (hρ : FiniteOn ρ (Set.Icc (-1) 1)) (hη : FiniteOn η (Set.Icc (-1) 1))
    (hu : MemLp U 2 μ) (hm : ∫ z, U z ∂μ = 0) {x : ℝ}
    (hmatch : MatchMoments L ρ η) (hx : (n:ℝ) * (∫ z, U z^2 ∂μ) ≤ x) :
    (∫ z, |difference ρ η U n z| ∂Measure.pi (fun _ : Fin n => μ)) ≤
      2 * Real.sqrt (tail L x) := by
  let y := 2 * Real.sqrt (tail L x)
  have ht : 0 ≤ tail L x := tail_nonneg L ((mul_nonneg (Nat.cast_nonneg n)
    (integral_nonneg fun _ => sq_nonneg _)).trans hx)
  have h₂ := second_series hρ hη hu hm hmatch hx
  have hj : y^2 = 4 * tail L x := by
    unfold y
    rw [mul_pow, Real.sq_sqrt ht]
    norm_num
  rw [← hj] at h₂
  apply le_of_forall_pos_le_add
  intro ε he
  exact abs_mean_le (by positivity) (difference_mem hρ hη hu)
    (h₂.trans (pow_le_pow_left₀ (by unfold y; positivity) (le_add_of_nonneg_right he.le) 2))

theorem difference_L1 (hρ : FiniteOn ρ (Set.Icc (-1) 1)) (hη : FiniteOn η (Set.Icc (-1) 1))
    (hu : MemLp U 2 μ) (hm : ∫ z, U z ∂μ = 0)
    (hmatch : MatchMoments L ρ η) (hsize : (n:ℝ) * (∫ z, U z^2 ∂μ) ≤ L/(16 * Real.exp 1)) :
    (∫ z, |difference ρ η U n z| ∂Measure.pi (fun _ : Fin n => μ)) ≤ 2/4^(L+1) := by
  refine (difference_L1_series hρ hη hu hm hmatch le_rfl).trans ?_
  rw [← mul_one_div]
  exact mul_le_mul_of_nonneg_left
    (tail_root (mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun _ => sq_nonneg _)) hsize)
    (by norm_num)

private theorem integrate_test {D : Set ℝ} (hρ : FiniteOn ρ D) (hu : MemLp U 2 μ)
    (A : ℝ → ℝ) (T : Test (Fin n → Z))
    (he : ∀ t ∈ D, A t - 1/2 = ∫ z, ratio U t z * (T.reject z-1/2)
      ∂Measure.pi (fun _ : Fin n => μ)) :
    (∫ t, A t ∂ρ) - 1/2 =
      ∫ z, (∫ t, ratio U t z ∂ρ) * (T.reject z-1/2)
        ∂Measure.pi (fun _ : Fin n => μ) := by
  have hp := prior_integral hρ hu (fun t => A t - 1/2) T he
  rw [integral_sub (hρ.integrable _) (integrable_const _)] at hp
  simpa using hp

/-- The coordinate comparison for a randomized test. It is enough to
identify its rejection probability at support points of the priors. -/
theorem coordinate_test_series {x : ℝ} {D : Set ℝ} (hd : D ⊆ Set.Icc (-1) 1)
    (hρ : FiniteOn ρ D) (hη : FiniteOn η D)
    (hu : MemLp U 2 μ) (hm : ∫ z, U z ∂μ = 0) (hmatch : MatchMoments L ρ η)
    (hsize : (n:ℝ) * (∫ z, U z^2 ∂μ) ≤ x) (T : Test (Fin n → Z)) (A : ℝ → ℝ)
    (he : ∀ t ∈ D, A t - 1/2 = ∫ z, ratio U t z * (T.reject z-1/2)
      ∂Measure.pi (fun _ : Fin n => μ)) :
    |(∫ t, A t ∂ρ) - ∫ t, A t ∂η| ≤ Real.sqrt (tail L x) := by
  have h₁ := integrate_test hρ hu A T he
  have h₂ := integrate_test hη hu A T he
  have hp := hρ.mono hd
  have hq := hη.mono hd
  have hT (z : Fin n → Z) : |T.reject z - 1/2| ≤ 1/2 := by
    rw [abs_le]
    constructor <;> linarith [(T.bounds z).1, (T.bounds z).2]
  have hi {π : Measure ℝ} [IsProbabilityMeasure π] (hπ : FiniteOn π D) :
      Integrable (fun z => (∫ t, ratio U t z ∂π) * (T.reject z-1/2))
        (Measure.pi (fun _ : Fin n => μ)) := by
    obtain ⟨S,_,hs⟩ := hπ
    have hS : ∀ᵐ t ∂π, t ∈ (S : Set ℝ) := ae_iff.mpr hs
    simp only [weighted_sum hS]
    apply Integrable.mul_bdd _ (T.measurable.sub measurable_const).aestronglyMeasurable
      (c := 1/2) (Filter.Eventually.of_forall fun z => by
        simpa only [Real.norm_eq_abs] using hT z)
    exact integrable_finsetSum _ fun i _ =>
      ((ratio_mem hu i.val).integrable (by norm_num)).const_mul _
  have hdif := (difference_mem (n := n) hp hq hu).integrable (by norm_num)
  rw [← sub_sub_sub_cancel_right _ _ (1/2), h₁, h₂, ← integral_sub (hi hρ) (hi hη)]
  simp only [← sub_mul]
  apply le_trans abs_integral_le_integral_abs
  have hit := ((hi hρ).sub (hi hη)).abs
  simp only [Pi.sub_apply, ← sub_mul] at hit
  apply le_trans (integral_mono hit (hdif.abs.mul_const (1/2)) ?_)
  · rw [integral_mul_const]
    exact (mul_le_mul_of_nonneg_right (difference_L1_series hp hq hu hm hmatch hsize)
      (by norm_num : (0 : ℝ) ≤ 1/2)).trans_eq (by ring)
  intro z
  dsimp only
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hT z) (abs_nonneg _)

theorem coordinate_test {D : Set ℝ} (hd : D ⊆ Set.Icc (-1) 1)
    (hρ : FiniteOn ρ D) (hη : FiniteOn η D)
    (hu : MemLp U 2 μ) (hm : ∫ z, U z ∂μ = 0) (hmatch : MatchMoments L ρ η)
    (hsize : (n:ℝ) * (∫ z, U z^2 ∂μ) ≤ L/(16 * Real.exp 1)) (T : Test (Fin n → Z)) (A : ℝ → ℝ)
    (he : ∀ t ∈ D, A t - 1/2 = ∫ z, ratio U t z * (T.reject z-1/2)
      ∂Measure.pi (fun _ : Fin n => μ)) :
    |(∫ t, A t ∂ρ) - ∫ t, A t ∂η| ≤ 1/4^(L+1) := by
  exact (coordinate_test_series hd hρ hη hu hm hmatch le_rfl T A he).trans
    (tail_root (mul_nonneg (Nat.cast_nonneg n) (integral_nonneg fun _ => sq_nonneg _)) hsize)

end AHT.LowerBound.Match

namespace AHT.LowerBound.BoundaryFamily
variable {d J n L : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {P : Model d J μ} (F : BoundaryFamily P)
  {ρ η : Measure ℝ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure η]

theorem one_coordinate_series (j : Fin J) {D : Set ℝ} (hd : D ⊆ Set.Icc (-1) 1) (hz : 0 ∈ D)
    (hρ : FiniteOn ρ D) (hη : FiniteOn η D) (hmatch : MatchMoments L ρ η)
    (θ : ℝ → Fin J → ℝ) (g : ℝ → P.Functions)
    (hg : ∀ t ∈ D, F.Trace (θ t) 1 (g t).val)
    (hj : ∀ t ∈ D, θ t j = t)
    (he : ∀ t ∈ D, ∀ i, i ≠ j → θ t i = θ 0 i)
    (T : Test (Fin n → Model.Obs d X)) :
    |(∫ t, T.mean (Measure.pi (fun _ : Fin n => P.obsLaw (g t))) ∂ρ) -
      ∫ t, T.mean (Measure.pi (fun _ : Fin n => P.obsLaw (g t))) ∂η| ≤
        Real.sqrt (Match.tail L ((n:ℝ) * (P.ν^2 * F.δ^2 / (32 * J)))) := by
  have hs := (mul_le_mul_of_nonneg_left (F.coordinate_second_moment (g 0) j)
    (Nat.cast_nonneg n))
  apply Match.coordinate_test_series hd hρ hη (F.score_mem (g 0) j) (F.score_mean (g 0) j)
    hmatch hs T
  intro t ht
  have h' := F.affine_update (h := (g t).val) (g := (g 0).val) (t := t)
    (hg t ht) (hg 0 hz) (show θ t j - θ 0 j = t by rw [hj t ht, hj 0 hz, sub_zero]) (he t ht)
  exact Match.change_test T (F.score_mem (g 0) j) (F.iid_shift h' n)
    (fun z => prod_nonneg (fun i _ => F.ratio_nonneg h' (z i)))

theorem one_coordinate (j : Fin J) {D : Set ℝ} (hd : D ⊆ Set.Icc (-1) 1) (hz : 0 ∈ D)
    (hρ : FiniteOn ρ D) (hη : FiniteOn η D) (hmatch : MatchMoments L ρ η)
    (hsize : (n:ℝ) * (P.ν^2 * F.δ^2 / (32 * J)) ≤ L/(16 * Real.exp 1))
    (θ : ℝ → Fin J → ℝ) (g : ℝ → P.Functions)
    (hg : ∀ t ∈ D, F.Trace (θ t) 1 (g t).val)
    (hj : ∀ t ∈ D, θ t j = t)
    (he : ∀ t ∈ D, ∀ i, i ≠ j → θ t i = θ 0 i)
    (T : Test (Fin n → Model.Obs d X)) :
    |(∫ t, T.mean (Measure.pi (fun _ : Fin n => P.obsLaw (g t))) ∂ρ) -
      ∫ t, T.mean (Measure.pi (fun _ : Fin n => P.obsLaw (g t))) ∂η| ≤ 1/4^(L+1) := by
  exact (F.one_coordinate_series j hd hz hρ hη hmatch θ g hg hj he T).trans
    (Match.tail_root (by positivity) hsize)

end AHT.LowerBound.BoundaryFamily
