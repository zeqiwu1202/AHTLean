import AHT.Applications.Engel.Trace

/-! The sign change in the mean-system statistic matters for the
normalization inequality. The two branches agree at equality. -/
noncomputable section
open MeasureTheory Set AHT.Size
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel.Mean
open Real

def cap (Q D R : ℝ) := if Q < D then Q/D-1 else R*(Q/D-1)

theorem ratio_upper {q d v Q D R : ℝ} (hq : 0 ≤ q) (hq' : q ≤ Q)
    (hd : 0 < D) (hd' : D ≤ d) (hr : 0 < R)
    (hl : d ≤ R*v) (hu : v ≤ d) : (q-d)/v ≤ cap Q D R := by
  have hv : 0 < v := pos_of_mul_pos_right ((hd.trans_le hd').trans_le hl) hr.le
  have hd0 := hd.trans_le hd'
  rw [cap]
  split
  next h =>
    calc
      _ ≤ (q-d)/d := by
        rw [div_le_div_iff₀ hv hd0]
        exact mul_le_mul_of_nonpos_left hu (by linarith)
      _ = q/d-1 := by rw [sub_div,div_self hd0.ne']
      _ ≤ _ := sub_le_sub (div_le_div₀ (hq.trans hq') hq' hd hd') le_rfl
  next h =>
    have hDQ := sub_nonneg.mpr (not_lt.mp h)
    calc
      _ ≤ (Q-D)/v := div_le_div_of_nonneg_right (sub_le_sub hq' hd') hv.le
      _ ≤ (Q-D)/(D/R) := div_le_div_of_nonneg_left hDQ (div_pos hd hr)
        ((div_le_iff₀ hr).mpr (by rw [mul_comm]; exact hd'.trans hl))
      _ = _ := by field_simp

end AHT.Applications.Engel.Mean
