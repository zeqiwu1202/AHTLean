import AHT.LowerBound.PriorConcentration

/-! Calibrating the common offset on the two concentration events. -/
noncomputable section
open MeasureTheory Finset Real
namespace AHT.LowerBound.Threshold

structure Pair (L : ℕ) where
  ρ : Measure ℝ
  η : Measure ℝ
  left : SymmetricLaw ρ
  right : SymmetricLaw η
  moments : MatchMoments L ρ η
  half : 1/2 ≤ absMoment η
  gap : 0 < absMoment ρ - absMoment η

variable {J L : ℕ} {cD : ℝ} (Q : Pair L)

def meanAbs (θ : Fin J → ℝ) : ℝ := (∑ j, |θ j|)/J

theorem abs_le_one (μ : Measure ℝ) (h : SymmetricLaw μ) : absMoment μ ≤ 1 := by
  haveI := h.prob
  have h' := integral_mono_ae (h.support.integrable fun t => |t|)
    (integrable_const (1:ℝ)) (h.support.ae_mem.mono fun _ ht => abs_le.mpr ht)
  simpa [absMoment] using h'

namespace Pair

def Δ := absMoment Q.ρ - absMoment Q.η

def radius (cD : ℝ) := cD * Q.Δ/32

def center (cD : ℝ) := absMoment Q.η - cD * Q.Δ/16

def Good (cD : ℝ) (i : Bool) (θ : Fin J → ℝ) :=
  |meanAbs θ - (if i then absMoment Q.η else absMoment Q.ρ)| ≤ Q.radius cD

def target (cD : ℝ) (i : Bool) := Q.center cD + if i then 0 else Q.Δ/4

def ratio (cD : ℝ) (i : Bool) (θ : Fin J → ℝ) := Q.target cD i / meanAbs θ

theorem Δ_pos : 0 < Q.Δ := Q.gap

theorem Δ_le : Q.Δ ≤ 1/2 := by unfold Δ; linarith [Q.half,abs_le_one Q.ρ Q.left]

theorem center_lower (hc : cD ≤ 1) : 15/32 ≤ Q.center cD := by
  unfold center
  linarith [Q.half,Q.Δ_le,mul_le_mul_of_nonneg_right hc Q.Δ_pos.le]

theorem radius_pos (hc : 0 < cD) : 0 < Q.radius cD :=
  div_pos (mul_pos hc Q.Δ_pos) (by norm_num)

theorem disjoint (hc : cD ≤ 1) (θ : Fin J → ℝ) : ¬(Q.Good cD false θ ∧ Q.Good cD true θ) := by
  simp only [Good, Bool.false_eq_true, if_false, if_true, abs_le, radius]
  rintro ⟨h,g⟩
  have he : absMoment Q.ρ - absMoment Q.η = Q.Δ := rfl
  linarith [mul_le_mul_of_nonneg_right hc Q.Δ_pos.le,Q.Δ_pos]

variable {i : Bool} {θ : Fin J → ℝ}

theorem target_gap (h : Q.Good cD i θ) :
    (if i then cD/32 else 3/4+cD/32) * Q.Δ ≤ meanAbs θ - Q.target cD i := by
  have he : absMoment Q.ρ - absMoment Q.η = Q.Δ := rfl
  cases i <;> simp only [Good, Bool.false_eq_true, if_false, if_true, abs_le, radius,
    target, center] at h ⊢ <;> linarith

theorem target_bounds (hc : 0 < cD) (hc' : cD ≤ 1) (h : Q.Good cD i θ) :
    0 < Q.target cD i ∧ Q.target cD i < meanAbs θ := by
  have hh := Q.center_lower hc'
  have hd := Q.Δ_pos
  constructor
  · cases i <;> simp only [target, Bool.false_eq_true, if_false, if_true] <;> linarith
  · apply sub_pos.mp
    apply lt_of_lt_of_le _ (Q.target_gap h)
    split <;> positivity

theorem ratio_bounds (hc : 0 < cD) (hc' : cD ≤ 1) (h : Q.Good cD i θ) :
    0 < Q.ratio cD i θ ∧ Q.ratio cD i θ ≤ 1 := by
  obtain ⟨ha,hb⟩ := Q.target_bounds hc hc' h
  exact ⟨div_pos ha (ha.trans hb), (div_le_one (ha.trans hb)).mpr hb.le⟩

theorem common_offset (hc : 0 < cD) (hc' : cD ≤ 1) (h : Q.Good cD i θ) (a : ℝ) :
    -a * Q.ratio cD i θ * meanAbs θ + (if i then 0 else a * Q.Δ / 4) = -a * Q.center cD := by
  obtain ⟨ha,hb⟩ := Q.target_bounds hc hc' h
  rw [ratio, mul_assoc,div_mul_cancel₀ _ (ha.trans hb).ne', target]
  cases i <;> simp
  ring

theorem separation (h : Q.Good cD true θ) {a d t : ℝ} (ha : 0 ≤ a)
    (hd : cD * (a * Q.Δ / 4) ≤ d) (ht : -a * meanAbs θ ≤ t) :
    5*cD*a*Q.Δ/32 ≤ a * Q.center cD + d + t := by
  have hu : meanAbs θ - absMoment Q.η ≤ Q.radius cD := (abs_le.mp h).2
  unfold radius at hu
  unfold center
  linarith [mul_le_mul_of_nonneg_left hu ha]

end Pair
end AHT.LowerBound.Threshold
