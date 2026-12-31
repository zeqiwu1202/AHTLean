import AHT.Covariance.Tail

/-! The cross matrix and the three separate Gram matrices at a fixed pair. -/
noncomputable section
open MeasureTheory Real Module
namespace AHT.Covariance

structure Dictionaries {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
    (E F R : Type*) [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup R]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ R] (D J : ℝ) where
  X : Z → E
  Y : Z → F
  W : Z → R
  wx : White μ X (D*J)
  wy : White μ Y (D*J)
  ww : White μ W (D*J)
  ex : (finrank ℝ E : ℝ) ≤ D*J/2
  ey : (finrank ℝ F : ℝ) ≤ D*J/2
  ew : (finrank ℝ R : ℝ) ≤ D*J/2

def Tropp (Z E F R : Type*) [MeasurableSpace Z]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup R]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ R] : Prop :=
  Empirical.MatrixBernstein Z E F ∧ Empirical.MatrixBernstein Z E E ∧
    Empirical.MatrixBernstein Z F F ∧ Empirical.MatrixBernstein Z R R

namespace Dictionaries
variable {Z E F R : Type*} [MeasurableSpace Z] {μ : Measure Z}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup R]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ R]
    {D J : ℝ} (d : Dictionaries μ E F R D J) {n : ℕ}

def Good (z : Fin n → Z) : Prop :=
  ‖empirical d.X d.Y z - cross μ d.X d.Y‖ ≤ radius n J D ∧
  ‖empirical d.X d.X z - 1‖ ≤ radius n J D ∧
  ‖empirical d.Y d.Y z - 1‖ ≤ radius n J D ∧
  ‖empirical d.W d.W z - 1‖ ≤ radius n J D

def totalError (z : Fin n → Z) :=
  ‖empirical d.X d.Y z - cross μ d.X d.Y‖ +
  ‖empirical d.Y d.Y z - 1‖ +
  ‖empirical d.W d.W z - 1‖ +
  ‖empirical d.X d.X z - 1‖

theorem normalized (hn : 0 < n) (hj : 1 < J) (z : Fin n → Z) (hz : d.Good z) :
    √((n : ℝ) / (J * log J)) * d.totalError z ≤ 4 * factor D := by
  have hl := log_pos hj
  have hj0 : 0 < J := by linarith
  have he : d.totalError z ≤ 4 * radius n J D := by
    unfold totalError; linarith [hz.1,hz.2.1,hz.2.2.1,hz.2.2.2]
  apply (mul_le_mul_of_nonneg_left he (sqrt_nonneg _)).trans_eq
  rw [radius, ← mul_assoc 4, mul_left_comm, ← sqrt_mul (by positivity),
    div_mul_div_cancel₀ (by positivity), div_self (by positivity), sqrt_one, mul_one]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ R]
    [IsProbabilityMeasure μ]

theorem failure (tropp : Tropp Z E F R) (hn : 0 < n) (hj : 1 < J)
    (hd : 0 < D) (hr : radius n J D ≤ 1) :
    (Empirical.iid μ n).real {z | d.Good z}ᶜ ≤ 4*D / J^2 := by
  have h1 := d.wx.tail d.wy tropp.1 hn hj hd (by linarith [d.ex,d.ey]) hr
  have h2 := d.wx.tail d.wx tropp.2.1 hn hj hd (by linarith [d.ex]) hr
  have h3 := d.wy.tail d.wy tropp.2.2.1 hn hj hd (by linarith [d.ey]) hr
  have h4 := d.ww.tail d.ww tropp.2.2.2 hn hj hd (by linarith [d.ew]) hr
  rw [d.wx.gram] at h2
  rw [d.wy.gram] at h3
  rw [d.ww.gram] at h4
  have hu {A B : Set (Fin n → Z)} {a b : ℝ} (ha : (Empirical.iid μ n).real A ≤ a)
      (hb : (Empirical.iid μ n).real B ≤ b) :
      (Empirical.iid μ n).real (A ∪ B) ≤ a+b :=
    (measureReal_union_le _ _).trans (add_le_add ha hb)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    ((hu h1 (hu h2 (hu h3 h4))).trans_eq (by ring))
  intro z hz
  simp only [Set.mem_compl_iff, Set.mem_setOf_eq, Good] at hz
  simp only [Set.mem_union, Set.mem_setOf_eq, lt_iff_not_ge]
  tauto

end Dictionaries
end AHT.Covariance
