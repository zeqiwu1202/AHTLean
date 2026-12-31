import AHT.LowerBound.Bumps
import Mathlib.Tactic.FieldSimp

/-! Exact changes of variables for the structural and instrument profiles. -/
noncomputable section
open MeasureTheory Finset
open scoped ContDiff
namespace AHT.LowerBound.Bump

variable {d : ℕ}

def cell (a : Point d) (s : ℝ) : Set (Point d) :=
  Set.univ.pi fun i => Set.Ioo (a i) (a i + s)

def coord (a : Point d) (s : ℝ) (x : Point d) : Point d := s⁻¹ • (x-a)

def localProfile (a : Point d) (s : ℝ) (x : Point d) : ℝ := profile (coord a s x)

def localOdd (i : Fin d) (a : Point d) (s V : ℝ) (x : Point d) : ℝ :=
  √(V/s^d) * odd i (coord a s x)

variable {a : Point d} {s V : ℝ} {D : Set (Point d)}

theorem cell_volume (a : Point d) (hs : 0 < s) : volume.real (cell a s) = s^d := by
  rw [Measure.real_def, cell, Real.volume_pi_Ioo (a := a) (b := fun i => a i + s)]
  simp [ENNReal.toReal_ofReal hs.le]

theorem coord_smooth (a : Point d) (s : ℝ) : ContDiff ℝ ∞ (coord a s) :=
  (contDiff_const (c := s⁻¹)).smul (contDiff_id.sub (contDiff_const (c := a)))

theorem local_smooth (a : Point d) (s : ℝ) : ContDiff ℝ ∞ (localProfile a s) :=
  profile_smooth.comp (coord_smooth a s)

theorem localOdd_smooth (i : Fin d) (a : Point d) (s V : ℝ) :
    ContDiff ℝ ∞ (localOdd i a s V) :=
  contDiff_const.mul ((odd_smooth i).comp (coord_smooth a s))

theorem local_mem (hs : 0 < s) {x : Point d} (hx : localProfile a s x ≠ 0) (i : Fin d) :
    a i + s/4 < x i ∧ x i < a i + 3*s/4 := by
  have h := profile_mem (x := coord a s x) hx i
  simp only [coord, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    Set.mem_Ioo, ← div_eq_inv_mul, lt_div_iff₀ hs, div_lt_iff₀ hs] at h
  constructor <;> linarith [h.1, h.2]

theorem local_support (a : Point d) (hs : 0 < s) :
    tsupport (localProfile a s) ⊆ cell a s := by
  let K := Set.Icc (fun i => a i + s/4) (fun i => a i + 3*s/4)
  have hk : Function.support (localProfile a s) ⊆ K := by
    intro x hx
    exact ⟨fun i => (local_mem hs hx i).1.le, fun i => (local_mem hs hx i).2.le⟩
  refine (closure_minimal hk isClosed_Icc).trans ?_
  intro x hx i _
  exact ⟨by linarith [show a i + s/4 ≤ x i from hx.1 i],
    by linarith [show x i ≤ a i + 3*s/4 from hx.2 i]⟩

theorem local_outside (hs : 0 < s) (hD : cell a s ⊆ D) {x : Point d} (hx : x ∉ D) :
    localProfile a s x = 0 := by
  by_contra h
  exact hx (hD (local_support a hs (subset_tsupport _ h)))

theorem localOdd_zero (i : Fin d) {x : Point d} (hx : localProfile a s x = 0) :
    localOdd i a s V x = 0 := by
  unfold localProfile at hx
  simp [localOdd, odd, hx]

theorem localOdd_support (i : Fin d) (a : Point d) (hs : 0 < s) (V : ℝ) :
    tsupport (localOdd i a s V) ⊆ cell a s := by
  apply Set.Subset.trans _ (local_support a hs)
  apply closure_mono
  intro x hx
  exact mt (localOdd_zero i) hx

theorem local_compact (a : Point d) (hs : 0 < s) : HasCompactSupport (localProfile a s) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := a) (b := fun i => a i + s))
  intro x hx
  exact local_outside (a := a) (D := Set.Icc a (fun i => a i + s)) hs (fun _ h => ⟨fun i => (h i trivial).1.le, fun i => (h i trivial).2.le⟩) hx

theorem localOdd_compact (i : Fin d) (a : Point d) (hs : 0 < s) (V : ℝ) :
    HasCompactSupport (localOdd i a s V) := by
  apply HasCompactSupport.intro (isCompact_Icc (a := a) (b := fun i => a i + s))
  intro x hx
  exact localOdd_zero i
    (local_outside (a := a) (D := Set.Icc a (fun i => a i + s)) hs (fun _ h => ⟨fun i => (h i trivial).1.le, fun i => (h i trivial).2.le⟩) hx)

theorem coord_integral (f : Point d → ℝ) (a : Point d) (hs : 0 < s) :
    ∫ x, f (coord a s x) = s^d * ∫ x, f x := by
  rw [show (fun x => f (coord a s x)) = fun x => (fun y => f (s⁻¹ • y)) (x-a) from rfl,
    integral_sub_right_eq_self (fun y => f (s⁻¹ • y)) a, Measure.integral_comp_inv_smul,
    Module.finrank_pi, Fintype.card_fin, abs_of_nonneg (pow_nonneg hs.le _), smul_eq_mul]

def sqMass (d : ℕ) : ℝ := ∫ x : Point d, profile x ^ 2

theorem sqMass_pos (d : ℕ) : 0 < sqMass d := by
  have hk : HasCompactSupport (fun x : Point d => profile x ^ 2) := by
    simp only [pow_two]
    exact HasCompactSupport.mul_left profile_compact
  apply (profile_smooth.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (x := fun _ => 1/2) hk (fun _ => sq_nonneg _)
  rw [profile_center, one_pow]
  exact one_ne_zero

theorem sqMass_le_one (d : ℕ) : sqMass d ≤ 1 := by
  let K : Set (Point d) := Set.Icc 0 1
  have hz : ∀ x ∉ K, profile x ^ 2 = 0 := by
    intro x hx
    by_contra h
    have hm := profile_mem (mt (fun he => by rw [he]; norm_num) h : profile x ≠ 0)
    apply hx
    exact ⟨fun i => show (0 : ℝ) ≤ x i by linarith [(hm i).1],
      fun i => show x i ≤ 1 by linarith [(hm i).2]⟩
  have hv : volume K = 1 := by simp [K, Real.volume_Icc_pi]
  have hb : ∀ x ∈ K, ‖profile x ^ 2‖ ≤ 1 := by
    intro x _
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (profile_nonneg _) (profile_le_one _)
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := K) (by rw [hv]; simp) hb
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz, Measure.real_def, hv,
    ENNReal.toReal_one, one_mul, Real.norm_eq_abs] at hi
  exact (le_abs_self _).trans hi

theorem local_integral (hs : 0 < s) (hD : cell a s ⊆ D) :
    ∫ x in D, localProfile a s x = s^d * mass d := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hx => local_outside hs hD hx)]
  exact coord_integral profile a hs

theorem local_sq (hs : 0 < s) (hD : cell a s ⊆ D) :
    ∫ x in D, localProfile a s x ^ 2 = s^d * sqMass d := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact coord_integral (fun x => profile x ^ 2) a hs
  intro x hx
  rw [local_outside hs hD hx]
  norm_num

theorem localOdd_mean (i : Fin d) (V : ℝ) (hs : 0 < s) (hD : cell a s ⊆ D) :
    ∫ x in D, localOdd i a s V x = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun _ hx => localOdd_zero i (local_outside hs hD hx))]
  simp only [localOdd, integral_const_mul, coord_integral (odd i) a hs, odd_mean,
    mul_zero]

theorem localOdd_norm (i : Fin d) (hs : 0 < s) (hV : 0 < V) (hD : cell a s ⊆ D) :
    (∫ x in D, localOdd i a s V x ^ 2) / V = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp only [localOdd, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ V/s^d), integral_const_mul,
      coord_integral (fun x => odd i x ^ 2) a hs, odd_norm]
    field_simp
  intro x hx
  rw [localOdd_zero i (local_outside hs hD hx)]
  norm_num

theorem local_inner (i : Fin d) (V : ℝ) (hs : 0 < s) (hD : cell a s ⊆ D) :
    ∫ x in D, localProfile a s x * localOdd i a s V x = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simp only [localProfile, localOdd, mul_left_comm (profile _ : ℝ) (√(V/s^d)),
      integral_const_mul, coord_integral (fun x => profile x * odd i x) a hs, profile_odd_inner,
      mul_zero]
  intro x hx
  rw [local_outside hs hD hx, zero_mul]

end AHT.LowerBound.Bump
