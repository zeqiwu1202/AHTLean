import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-! The compensated own-price elasticity on the log scale, with the
quantile index and household controls held fixed. -/
noncomputable section
open Real
namespace AHT.Applications.Design.Gasoline

variable {p m y : ℝ} {h : ℝ × ℝ → ℝ} {H : (ℝ × ℝ) →L[ℝ] ℝ}

def compensation (p m y t : ℝ) := log (exp m + (exp t - exp p) * exp y)

theorem initial (p m y : ℝ) : compensation p m y p = m := by simp [compensation]

theorem income (p m y : ℝ) : HasDerivAt (compensation p m y) (exp (p+y-m)) p := by
  have he := (((hasDerivAt_exp p).sub_const (exp p)).mul_const (exp y)).const_add (exp m)
  simpa only [sub_self,zero_mul,add_zero,compensation,exp_sub,exp_add] using
    he.log (by simp)

def elasticity (h : ℝ × ℝ → ℝ) (p m : ℝ) :=
  deriv (fun t => h (t,m)) p + exp (p + h (p,m) - m) * deriv (fun t => h (p,t)) m

theorem slutsky (hh : HasFDerivAt h H (p,m)) :
    HasDerivAt (fun t => h (t,compensation p m (h (p,m)) t)) (elasticity h p m) p := by
  have hp : HasDerivAt (fun t => h (t,m)) (H (1,0)) p :=
    hh.comp_hasDerivAt p ((hasDerivAt_id' p).prodMk (hasDerivAt_const _ _))
  have hm : HasDerivAt (fun t => h (p,t)) (H (0,1)) m :=
    hh.comp_hasDerivAt m ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' m))
  have ha : HasFDerivAt h H (p,compensation p m (h (p,m)) p) := by rwa [initial]
  have he (a : ℝ) : H (1,a) = H (1,0) + a * H (0,1) := by
    rw [show ((1,a) : ℝ × ℝ) = (1,0) + a • ((0,1) : ℝ × ℝ) by ext <;> simp,
      map_add,map_smul,smul_eq_mul]
  rw [elasticity,hp.deriv,hm.deriv,← he]
  exact ha.comp_hasDerivAt p ((hasDerivAt_id' p).prodMk (income _ _ _))

theorem inequality (hh : HasFDerivAt h H (p,m)) :
    deriv (fun t => h (t,compensation p m (h (p,m)) t)) p ≤ 0 ↔ elasticity h p m ≤ 0 := by
  rw [(slutsky hh).deriv]

end AHT.Applications.Design.Gasoline
