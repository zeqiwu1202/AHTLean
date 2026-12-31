import AHT.Common.Support.Original
import AHT.Common.Support.Prefix

/-! The population singular value normalizations in the RES scan are
consequences of the common bounds for the conditional expectation. -/
noncomputable section
open MeasureTheory AHT.Common.BRS AHT.Spectral AHT.LowerBound AHT.LowerBound.Bump
namespace AHT.Common.Support

structure Tuning where
  C : ℝ
  ρ : ℝ
  hC : 0 < C
  hρ : ρ ∈ Set.Ioo (0:ℝ) 1

variable {κ θ d k : ℕ} {X P : Type} [MeasurableSpace X] {μ : Measure X}
    {ξ : Measure (Point d)} {D : Dictionary κ k (CubeL2 k)} {E : Dictionary θ d (CubeL2 d)}
    {v c M B τ : ℝ} {S : Iso μ (uniformCube k)} {T : Iso ξ (uniformCube d)}
    {law : P → ProbabilityMeasure (Model.Obs d X)}

structure SpectralClass (D : Dictionary κ k (CubeL2 k)) (E : Dictionary θ d (CubeL2 d))
    (S : Iso μ (uniformCube k)) (T : Iso ξ (uniformCube d))
    (law : P → ProbabilityMeasure (Model.Obs d X)) (v c M : ℝ) : Prop where
  dim : 0 < k
  nonneg : 0 ≤ v
  lower : 0 < c
  upper : 0 < M
  marg : ∀ p, Marginals (law p) μ ξ
  good : ∀ p, Good D E ((marg p).op S T) v c M

namespace SpectralClass
variable (A : SpectralClass D E S T law v c M) (a : Tuning)

def matrix (p : P) (n : ℕ) :=
  Geometry.compress (D.frame n) (E.frame (10*n)) ((A.marg p).op S T)

def scan : RES.Scan P where
  d := k
  e := d
  K j := 10*j
  σ p n := minStretch (A.matrix p n)
  a := v
  C := a.C
  ρ := a.ρ
  D := 10
  c := c
  B := M
  hd := A.dim
  ha := A.nonneg
  hC := a.hC
  hρ := a.hρ.1
  ρ_lt := a.hρ.2
  hD := by norm_num
  hc := A.lower
  hB := A.upper
  extra j hj := by omega
  size j _ := by simp
  lower p _ hn := (scalar_bounds D E (A.good p) hn).1
  upper p _ hn := (scalar_bounds D E (A.good p) hn).2

theorem retained_lt (n i : ℕ) :
    retained ((A.scan a).J n i) < (A.scan a).J n i := by
  have hd := (A.scan a).hd
  have h : 2 * (A.scan a).d + 1 ≤ (A.scan a).J n i :=
    (le_max_left _ _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  unfold retained
  omega

variable [MeasurableEq X] {N L : ℝ} (R : Representatives D N) (F : Representatives E L)

def system (R : Representatives D N) (F : Representatives E L) :
    Raw.System (A.scan a) X (Point d) where
  ψ := R.basis S
  b := F.basis T
  mψ := R.measurable S
  mb := F.measurable T
  nested := F.nested T
  r := retained
  pos j _ := by unfold retained; omega
  le := A.retained_lt a

variable (ht : τ ∈ Set.Ioo (0:ℝ) 1)

include A in
omit [MeasurableEq X] in
theorem structural (B : ℝ) (p : P) :
    MeasurePreserving (design d X B ht).x (law p) μ := ⟨measurable_snd.fst,(A.marg p).x⟩

include A in
omit [MeasurableEq X] in
theorem instrument (B : ℝ) (p : P) :
    MeasurePreserving (design d X B ht).w (law p) ξ := ⟨measurable_fst,(A.marg p).w⟩

def grams (B : ℝ) : Raw.Grams (A.system a R F) (design d X B ht) law where
  x _ p _ := R.positive S (A.structural ht B p) _
  k _ p _ := F.positive T (A.instrument ht B p) _

theorem moment (B : ℝ) (n : ℕ) (p : P) (i : ℕ) :
    (A.grams a R F ht B).moment n p i = A.matrix p ((A.scan a).J n i) := by
  rw [Raw.Grams.moment,
    white_id ((A.grams a R F ht B).x n p i) (R.gram S (A.structural ht B p) ((A.scan a).J n i)),
    white_id ((A.grams a R F ht B).k n p i) (F.gram T (A.instrument ht B p) ((A.scan a).k n i))]
  exact R.compression F S T (A.structural ht B p) (A.instrument ht B p) _ _

theorem guided (B : ℝ) (n : ℕ) (p : P) (i : ℕ) :
    c ≤ minStretch ((analysisMap ((A.grams a R F ht B).V n p i)).comp
      (synth ((A.grams a R F ht B).B n p i))) := by
  let g := A.grams a R F ht B
  let U := A.system a R F
  let j := (A.scan a).J n i
  have h := A.good p j ((A.scan a).Jpos n i) (g.B n p i)
    (kept_sub E ((U.le n i).trans ((A.scan a).more n i)).le (g.k n p i)
      (F.gram T (A.instrument ht B p) (10*j)))
  apply h.guided (g.V n p i)
  change Set.range (A.matrix p j) ⊆ Set.range (g.V n p i)
  rw [show A.matrix p j = g.moment n p i from (A.moment a R F ht B n p i).symm]
  exact AHT.Power.MatrixOps.completion_spans _ _

def geometry (B : ℝ) : Raw.Geometry (A.grams a R F ht B) where
  M := max N L
  nonneg := R.nonneg.trans (le_max_left _ _)
  structural n p i x := by
    let j := (A.scan a).J n i
    have he := inv_id ((A.grams a R F ht B).x n p i).pos (R.gram S (A.structural ht B p) j)
    change ‖(Raw.rootOf ((A.grams a R F ht B).x n p i).pos).N (R.basis S j x)‖^2 ≤ max N L * j
    rw [he,ContinuousLinearMap.one_apply]
    exact (R.envelope _ _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
  instrument n p i w := by
    let j := (A.scan a).k n i
    have he := inv_id ((A.grams a R F ht B).k n p i).pos (F.gram T (A.instrument ht B p) j)
    change ‖(Raw.rootOf ((A.grams a R F ht B).k n p i).pos).N (F.basis T j w)‖^2 ≤ max N L * j
    rw [he,ContinuousLinearMap.one_apply]
    exact (F.envelope _ _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  singular n p i := by rw [A.moment]; rfl
  guided := A.guided a R F ht B

end SpectralClass
end AHT.Common.Support
