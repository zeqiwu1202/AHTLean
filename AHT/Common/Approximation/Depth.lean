import AHT.Common.Spline.Products
import AHT.Common.Support.Approx

/-! A complete tensor spline grid fits among the first n BRS products.
The choice of depth works for every ordering inside ties. -/

open MeasureTheory AHT.Common.Support AHT.Common.Spline AHT.LowerBound.Bump
noncomputable section

namespace AHT.Common.Approximation

variable {κ d n q : ℕ}

/-- The tensor product of the ordinary maximal-smoothness spaces on
the dyadic grid, before applying the BRS ordering. -/
def dyadic (κ d q : ℕ) : Submodule ℝ (CubeL2 d) :=
  Submodule.span ℝ {u | ∃ f : Fin d → C(ℝ,ℝ),
    (∀ i, f i ∈ gridSpace κ q) ∧ tensor f = u}

theorem small_box [NeZero d] (o : BRS.Order κ d)
    (hn : BRS.factor κ d 0 * 2^(q*d) ≤ n) :
    BRS.box d (κ + 2^q) ⊆ o.first n := by
  have hp : 0 < κ + 2^q := by positivity
  have ht : d*(κ + 2^q - 1) < BRS.band κ d 0 q :=
    Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hp one_pos) (NeZero.pos d)
  intro i hi
  have h := BRS.tensor (κ := κ) ht
  rw [Nat.sub_add_cancel hp] at h
  apply o.included ((BRS.band_size κ d 0 q).2.trans hn)
  exact BRS.mem_complete.mpr (BRS.mem_below.mp (h hi)).le

theorem dyadic_le [NeZero d] [NeZero κ] (o : BRS.Order κ d)
    (hn : BRS.factor κ d 0 * 2^(q*d) ≤ n) :
    dyadic κ d q ≤ (brs o).space (o.first n) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨f,hf,rfl⟩
  apply tensor_span (g := fun _ => ψ κ) (S := fun _ => Set.Iio (κ + 2^q))
  · intro i
    simp only [ψ_rep,nested_span]
    exact spline_of_raw (hf i)
  intro k hk
  exact Submodule.subset_span ⟨k,small_box o hn (BRS.mem_box.mpr hk),rfl⟩

theorem frame_rep [NeZero d] [NeZero κ] (o : BRS.Order κ d)
    (hn : BRS.factor κ d 0 * 2^(q*d) ≤ n) {u : CubeL2 d} (hu : u ∈ dyadic κ d q) :
    ∃ y : BRS.Coords n, (brs o).frame n y = u := by
  show u ∈ Set.range ((brs o).frame n)
  rw [BRS.Dictionary.range_frame]
  exact dyadic_le o hn hu

def scale (q : ℕ) := (2:ℝ)^q

theorem scale_one (q : ℕ) : 1 ≤ scale q := one_le_pow₀ (by norm_num)
theorem scale_pos (q : ℕ) : 0 < scale q := one_pos.trans_le (scale_one q)

def overhead (κ d : ℕ) : ℝ := BRS.factor κ d 0 * (2:ℝ)^d

theorem factor_pos (κ d : ℕ) : 0 < BRS.factor κ d 0 := by
  unfold BRS.factor
  positivity

theorem overhead_pos (κ d : ℕ) : 0 < overhead κ d :=
  mul_pos (Nat.cast_pos.mpr (factor_pos κ d)) (by positivity)

theorem depth [NeZero d] (hn : BRS.factor κ d 0 ≤ n) :
    ∃ q : ℕ, BRS.factor κ d 0 * 2^(q*d) ≤ n ∧
      (n:ℝ) ≤ overhead κ d * scale q ^ d := by
  let A := BRS.factor κ d 0
  have ha : 0 < A := factor_pos _ _
  have h : 1 ≤ n / A := (Nat.le_div_iff_mul_le ha).mpr (by rwa [one_mul])
  obtain ⟨q,hq,hq'⟩ := exists_nat_pow_near h (show 1 < (2:ℕ)^d from
    one_lt_pow₀ (by decide) (NeZero.ne _))
  refine ⟨q,?_,?_⟩
  · rw [mul_comm, mul_comm q, pow_mul]
    exact (Nat.le_div_iff_mul_le ha).mp hq
  have hi : n < A * 2^d * (2^q)^d := by
    rw [Nat.div_lt_iff_lt_mul ha, pow_succ, ← pow_mul, mul_comm d q, pow_mul] at hq'
    exact hq'.trans_eq (by ring)
  unfold overhead scale
  exact_mod_cast hi.le

theorem rate {A R w : ℝ} (hn : 0 < n) (hw : 0 ≤ w) (hA : 0 < A) (hR : 0 < R)
    (h : (n:ℝ) ≤ A * R ^ d) :
    R ^ (-((d:ℝ)*w)) ≤ A ^ w * (n:ℝ)^(-w) := by
  rw [Real.rpow_neg hR.le,Real.rpow_neg (by positivity),Real.rpow_natCast_mul hR.le,
    ← div_eq_mul_inv,le_div_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm]
  rw [← Real.mul_rpow hA.le (by positivity)]
  exact Real.rpow_le_rpow (by positivity) h hw

end AHT.Common.Approximation
