import AHT.LowerBound.Instruments

/-! Expansion coefficients on each structural region. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound
open Design Separation

variable {J d : ℕ} {X : Type*}

/-- Cells, auxiliary region, and region on which the geometric inequality applies. -/
structure Placement (J : ℕ) (X : Type*) extends Regions J X where
  aux : Set X
  geo : Set X
  subregions : ∀ j, Disjoint (E₁ j) (E₂ j)
  away : ∀ j, Disjoint (aux ∪ geo) (E j)
  separate : Disjoint aux geo

namespace Grid
variable (G : Grid d J) (A : Placement J X) (ν : ℝ)

def multiplier (w : Bump.Point d) (j : Fin J) : ℝ :=
  1 + ν/2 * contrast G.b j w + c₀ G.bound * ν * √J * G.u (some j) w

def capSlope (w : Bump.Point d) : ℝ :=
  c₀ G.bound * ν / √J * ∑ j : Fin J, G.u (some j) w

def remSlope (w : Bump.Point d) : ℝ := c₀ G.bound * G.u none w

def evaluate (q : Coeff J) (w : Bump.Point d) : ℝ :=
  (∑ j, q.a j * G.multiplier ν w j) + q.offset + q.cap * G.capSlope ν w +
    q.rem * G.remSlope w

theorem on_first {x : X} {j : Fin J} (hx : x ∈ A.E₁ j) (w : Bump.Point d) :
    G.design A.toRegions ν x w = G.multiplier ν w j := by
  have hn : x ∉ A.E₂ j := fun h => Set.disjoint_left.mp (A.subregions j) hx h
  rw [design, p_inside (A.first j hx)]
  simp [diff, ind, hx, hn, multiplier]

theorem on_aux_geo {x : X} (hx : x ∈ A.aux ∪ A.geo) (w : Bump.Point d) :
    G.design A.toRegions ν x w = 1 :=
  p_outside (fun j h => Set.disjoint_left.mp (A.away j) hx h)

def pointCoeff (A : Placement J X) (z t : X → ℝ) (K M : ℝ) (x : X) : Coeff J where
  a j := (A.E₁ j).indicator (fun y => Response.clipped 0 K (z y)) x
  offset := (A.aux ∪ A.geo).indicator z x
  cap := A.geo.indicator (fun y => Response.cap (t y) M (z y)) x
  rem := A.geo.indicator (fun y => Response.excess (t y) M (z y)) x

/-- Here z is the response minus the baseline and t is the displacement
on the geometric region. Only the argument z is varied in the CDF. -/
def threshold (z t : X → ℝ) (K M : ℝ) (x : X) (w : Bump.Point d) : ℝ :=
  let q := pointCoeff A z t K M x
  (∑ j, q.a j) + q.offset + q.cap * G.capSlope ν w + q.rem * G.remSlope w

theorem weighted_threshold (z t : X → ℝ) (K M : ℝ) (x : X) (w : Bump.Point d) :
    G.threshold A ν z t K M x w * G.design A.toRegions ν x w =
      G.evaluate ν (pointCoeff A z t K M x) w := by
  let p := G.design A.toRegions ν x w
  let q := pointCoeff A z t K M x
  have h₁ (j : Fin J) : q.a j * p = q.a j * G.multiplier ν w j := by
    by_cases hx : x ∈ A.E₁ j
    · rw [show p = _ from G.on_first A ν hx w]
    simp [q, pointCoeff, hx]
  have h₂ : q.offset * p = q.offset := by
    by_cases hx : x ∈ A.aux ∪ A.geo
    · rw [show p = 1 from G.on_aux_geo A ν hx w, mul_one]
    simp only [q, pointCoeff, Set.indicator_of_notMem hx, zero_mul]
  have h₃ : q.cap * p = q.cap ∧ q.rem * p = q.rem := by
    by_cases hx : x ∈ A.geo
    · rw [show p = 1 from G.on_aux_geo A ν (Or.inr hx) w, mul_one, mul_one]
      exact ⟨rfl,rfl⟩
    simp [q, pointCoeff, hx]
  change ((∑ j, q.a j) + q.offset + q.cap * G.capSlope ν w + q.rem * G.remSlope w) * p =
    (∑ j, q.a j * G.multiplier ν w j) + q.offset + q.cap * G.capSlope ν w + q.rem * G.remSlope w
  rw [add_mul, add_mul, add_mul, sum_mul, h₂, mul_right_comm q.cap, h₃.1,
    mul_right_comm q.rem, h₃.2]
  simp only [h₁]

theorem evaluate_eq (q : Coeff J) (w : Bump.Point d) :
    G.evaluate ν q w =
      ((∑ j, q.a j) + q.offset) +
      ∑ j, (ν / 2 * (J * q.a j - ∑ k, q.a k)) * G.b j w +
      ∑ i, oddCoeff q (c₀ G.bound) ν i * G.u i w := by
  have hs : (0 : ℝ) < J := by exact_mod_cast G.count
  have hscale : c₀ G.bound * ν / √J * J = c₀ G.bound * ν * √J := by
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity), mul_assoc (c₀ G.bound * ν),
      ← pow_two, Real.sq_sqrt hs.le]
  have hsum (j : Fin J) :
      q.a j * G.multiplier ν w j = q.a j +
        ν/2 * (J*q.a j - ∑ k, q.a k) * G.b j w +
        (ν/2 * (∑ k, q.a k) * G.b j w - ν/2 * (∑ k, G.b k w) * q.a j) +
        (oddCoeff q (c₀ G.bound) ν (some j) * G.u (some j) w -
          (c₀ G.bound * ν / √J * q.cap) * G.u (some j) w) := by
    rw [multiplier, contrast, oddCoeff, ← hscale]
    ring
  rw [evaluate, Fintype.sum_option]
  simp only [hsum, sum_add_distrib, sum_sub_distrib, ← mul_sum,
    capSlope, remSlope, oddCoeff]
  ring

section Integrated
variable [MeasurableSpace X] {μ : Measure X} {f : X → Coeff J}

def integrateCoeff (μ : Measure X) (f : X → Coeff J) : Coeff J where
  a j := ∫ x, (f x).a j ∂μ
  offset := ∫ x, (f x).offset ∂μ
  cap := ∫ x, (f x).cap ∂μ
  rem := ∫ x, (f x).rem ∂μ

structure IntegrableCoeff (μ : Measure X) (f : X → Coeff J) : Prop where
  a : ∀ j, Integrable (fun x => (f x).a j) μ
  offset : Integrable (fun x => (f x).offset) μ
  cap : Integrable (fun x => (f x).cap) μ
  rem : Integrable (fun x => (f x).rem) μ

theorem evaluate_integral (hf : IntegrableCoeff μ f) (w : Bump.Point d) :
    ∫ x, G.evaluate ν (f x) w ∂μ = G.evaluate ν (integrateCoeff μ f) w := by
  have ha (j : Fin J) (_ : j ∈ univ) := (hf.a j).mul_const (G.multiplier ν w j)
  have hi := integrable_finsetSum _ ha
  have hj : Integrable
      (fun x => (∑ j, (f x).a j * G.multiplier ν w j) + (f x).offset) μ := hi.add hf.offset
  have hk := hf.cap.mul_const (G.capSlope ν w)
  have hl := hf.rem.mul_const (G.remSlope w)
  have hm : Integrable (fun x => (∑ j, (f x).a j * G.multiplier ν w j) +
      (f x).offset + (f x).cap * G.capSlope ν w) μ := hj.add hk
  unfold evaluate
  rw [integral_add hm hl, integral_add hj hk, integral_add hi hf.offset, integral_finsetSum _ ha]
  simp only [integral_mul_const, integrateCoeff]

theorem average_threshold (z t : X → ℝ) (K M : ℝ)
    (hi : IntegrableCoeff μ (pointCoeff A z t K M)) (w : Bump.Point d) :
    ∫ x, G.threshold A ν z t K M x w * G.design A.toRegions ν x w ∂μ =
      G.evaluate ν (integrateCoeff μ (pointCoeff A z t K M)) w := by
  simp only [weighted_threshold]
  exact G.evaluate_integral ν hi w

theorem integrableCoeff_of_measurable [IsFiniteMeasure μ] {z t : X → ℝ} {K M : ℝ}
    (hz : Integrable z μ) (ht : Integrable t μ) (hA : ∀ j, MeasurableSet (A.E₁ j))
    (haux : MeasurableSet A.aux) (hgeo : MeasurableSet A.geo) :
    IntegrableCoeff μ (pointCoeff A z t K M) where
  a j := (((hz.sub (integrable_const _)).sup (integrable_const _)).inf
    (integrable_const _)).indicator (hA j)
  offset := hz.indicator (haux.union hgeo)
  cap := ((hz.sub ht).abs.inf (integrable_const _)).indicator hgeo
  rem := (((hz.sub ht).abs.sub (integrable_const _)).sup (integrable_const _)).indicator hgeo

end Integrated

private theorem sum_rep {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → Bump.Point d → ℝ) (hf : ∀ i, MemLp (f i) 2 G.law) :
    (⇑(∑ i ∈ s, c i • (hf i).toLp (f i))) =ᵐ[G.law] fun w => ∑ i ∈ s, c i * f i w := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Lp.coeFn_zero _ _ _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (Lp.coeFn_add _ _).trans (((Lp.coeFn_smul _ _).trans
      ((hf i).coeFn_toLp.const_smul (c i))).add ih)

theorem expansion_rep (q : Coeff J) :
    (⇑(expansion G.profiles q (c₀ G.bound) ν)) =ᵐ[G.law] G.evaluate ν q := by
  have h₀ := (memLp_const (μ := G.law) (p := 2) (1 : ℝ)).coeFn_toLp
  have h₁ := G.sum_rep univ (fun j => ν / 2 * (J * q.a j - ∑ k, q.a k)) G.b G.b_mem
  have h₂ := G.sum_rep univ (oddCoeff q (c₀ G.bound) ν) G.u G.u_mem
  refine (Lp.coeFn_add _ _).trans ?_
  refine Filter.EventuallyEq.trans (g := _)
    (((Lp.coeFn_add _ _).trans (((Lp.coeFn_smul _ _).trans
      (h₀.const_smul ((∑ j, q.a j) + q.offset))).add h₁)).add h₂) ?_
  exact Filter.Eventually.of_forall fun w => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, evaluate_eq]

end Grid
end AHT.LowerBound
