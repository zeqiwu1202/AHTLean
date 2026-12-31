import AHT.Consequences.Weighted

/-! # Spectral sufficient condition for the conditional moment ball

Indices start at zero. A finite-energy assumption always includes
summability, since Lean's totalized infinite sum alone would not do so.
-/
namespace AHT.Consequences
noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def energy (e : HilbertBasis ℕ ℝ U) (s : ℝ) (u : U) (j : ℕ) :=
  ((j:ℝ)+1)^(2*s) * ⟪u,e j⟫^2

def ball (e : HilbertBasis ℕ ℝ U) (s M : ℝ) : Set U :=
  {u | Summable (energy e s u) ∧ ∑' j, energy e s u j ≤ M^2}

/-- Two members of the structural ball give a source radius of 2R. -/
theorem ball_sub {e : HilbertBasis ℕ ℝ U} {s R : ℝ} {φ h : U}
    (hφ : φ ∈ ball e s R) (hh : h ∈ ball e s R) :
    φ - h ∈ ball e s (2*R) := by
  have hb (j : ℕ) : energy e s (φ-h) j ≤ 2 * (energy e s φ j + energy e s h j) := by
    unfold energy
    rw [inner_sub_left,← mul_add,mul_left_comm (2:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [sq_nonneg (⟪φ,e j⟫ + ⟪h,e j⟫)]
  have hs := (hφ.1.add hh.1).mul_left (2:ℝ)
  have ht := Summable.of_nonneg_of_le (fun j => by unfold energy; positivity) hb hs
  refine ⟨ht,(ht.tsum_le_tsum hb hs).trans ?_⟩
  rw [tsum_mul_left,hφ.1.tsum_add hh.1]
  nlinarith [hφ.2,hh.2]

def smooths (e : HilbertBasis ℕ ℝ U) (f : HilbertBasis ℕ ℝ V)
    (T : U →L[ℝ] V) (s t C : ℝ) :=
  ∀ u, Summable (energy e s u) → Summable (energy f t (T u)) ∧
    ∑' j, energy f t (T u) j ≤ C^2 * ∑' j, energy e s u j

theorem maps_ball {e : HilbertBasis ℕ ℝ U} {f : HilbertBasis ℕ ℝ V}
    {T : U →L[ℝ] V} {s t C M N : ℝ}
    (hs : smooths e f T s t C) (hc : 0 ≤ C) (hm : 0 ≤ M) (hn : C*M ≤ N) :
    Set.MapsTo T (ball e s M) (ball f t N) := by
  intro u hu
  obtain ⟨hi,he⟩ := hs _ hu.1
  refine ⟨hi,he.trans ((mul_le_mul_of_nonneg_left hu.2 (sq_nonneg C)).trans ?_)⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg hc hm) hn 2

theorem smoothness_thresholds {px dx dw aq a r : ℝ} (hd : 0 < dw)
    (hp : 3/4 < px/dx) (ha : a/dx ≤ aq/dx) (hr : px/dx ≤ r) :
    dw*(3/4 + a/dx) < dw*(px/dx + aq/dx) ∧ 3/4 ≤ r :=
  ⟨mul_lt_mul_of_pos_left (add_lt_add_of_lt_of_le hp ha) hd, hp.le.trans hr⟩

variable {H X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {D : Design H X W Z} {μ : Measure Z} [IsProbabilityMeasure μ]
    {B : ℝ} (F : D.ConditionalDensity μ B)

theorem moment_ball {h φ : H} (hh : D.moment μ h = 0)
    (hu : MemLp (D.eval φ - D.eval h) 2 (μ.map D.x))
    {e : HilbertBasis ℕ ℝ (Lp ℝ 2 (μ.map D.x))}
    {f : HilbertBasis ℕ ℝ (Lp ℝ 2 (μ.map D.w))}
    {px dx aq C M N : ℝ}
    (hs : smooths e f (secantOperator F h φ) (px/dx) (px/dx + aq/dx) C)
    (hc : 0 ≤ C) (hm : 0 ≤ M) (hn : C*M ≤ N)
    (hx : hu.toLp _ ∈ ball e (px/dx) M) :
    ∃ m ∈ ball f (px/dx + aq/dx) N, ⇑(D.moment μ φ) =ᵐ[μ] m ∘ D.w := by
  refine ⟨_,maps_ball hs hc hm hn hx,?_⟩
  rw [secant_pullback F hh hu]
  exact Lp.coeFn_compMeasurePreserving _ _

/-- Apply the weighted operator to the difference of two original
structural functions with the same radius. -/
theorem moment_ball_of_pair {h φ : H} (hh : D.moment μ h = 0)
    (hφ : MemLp (D.eval φ) 2 (μ.map D.x)) (h₀ : MemLp (D.eval h) 2 (μ.map D.x))
    {e : HilbertBasis ℕ ℝ (Lp ℝ 2 (μ.map D.x))}
    {f : HilbertBasis ℕ ℝ (Lp ℝ 2 (μ.map D.w))}
    {px dx aq C R N : ℝ}
    (hs : smooths e f (secantOperator F h φ) (px/dx) (px/dx + aq/dx) C)
    (hc : 0 ≤ C) (hr : 0 ≤ R) (hn : 2*R*C ≤ N)
    (hu : hφ.toLp _ ∈ ball e (px/dx) R) (hv : h₀.toLp _ ∈ ball e (px/dx) R) :
    ∃ m ∈ ball f (px/dx + aq/dx) N, ⇑(D.moment μ φ) =ᵐ[μ] m ∘ D.w := by
  apply moment_ball F hh (hφ.sub h₀) hs hc (M := 2*R) (by positivity)
    (by rwa [mul_comm])
  rw [MemLp.toLp_sub hφ h₀]
  exact ball_sub hu hv

end
end AHT.Consequences
