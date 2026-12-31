import AHT.Common.Support.Scan
import AHT.Raw.Span

/-! All positive dimensions, including those outside the RES grid.
The hypotheses below are on the raw Gram matrices and their whitened
cross matrix. The definition does not require uniform marginals. -/
noncomputable section
open MeasureTheory AHT.Common.BRS AHT.Spectral AHT.Covariance
open AHT.LowerBound AHT.LowerBound.Bump
open scoped RealInnerProductSpace
namespace AHT.Common.Support

variable {κ θ d k : ℕ} {X Z : Type} [MeasurableSpace X] [MeasurableSpace Z]
    {μ : Measure X} {ξ : Measure (Point d)}
    {D : Dictionary κ k (CubeL2 k)} {E : Dictionary θ d (CubeL2 d)}
    {N U v c M : ℝ}

structure Grams (ρ : Measure Z) (x : ∀ n, Z → Coords n) (N : ℝ) : Prop where
  positive : ∀ n : ℕ, Raw.Positive ρ (x n)
  envelope : ∀ n z, ‖(positive n).standard.N (x n z)‖^2 ≤ N*n
  square : ∀ n : ℕ, Raw.SquareIntegrable ρ (x n)

def crossAt {ρ : Measure Z} {x w : ∀ n, Z → Coords n}
    (hx : Grams ρ x N) (hw : Grams ρ w U) (n : ℕ) :=
  cross ρ (hx.positive n).standard.white (hw.positive (10*n)).standard.white

def guidedAt {ρ : Measure Z} [IsProbabilityMeasure ρ] {x w : ∀ n, Z → Coords n}
    (hx : Grams ρ x N) (hw : Grams ρ w U) {n : ℕ} (hn : 0 < n) (c : ℝ) :=
  ∀ V : Coords n →ₗᵢ[ℝ] Coords (10*n), Set.range (crossAt hx hw n) ⊆ Set.range V →
    c ≤ minStretch ((analysisMap V).comp (synth
      ((hw.positive (10*n)).standard.kept (Raw.includeFirst (retained_aux hn)))))

def GeometryAt {ρ : Measure Z} [IsProbabilityMeasure ρ] {x w : ∀ n, Z → Coords n}
    (hx : Grams ρ x N) (hw : Grams ρ w U) (v c M : ℝ) :=
  ∀ n : ℕ, ∀ hn : 0 < n, c * decay v n ≤ minStretch (crossAt hx hw n) ∧
    minStretch (crossAt hx hw n) ≤ M * decay v n ∧ guidedAt hx hw hn c

theorem dimensions {j : ℕ} (hj : 0 < j) :
    j ≤ 20 * retained j ∧ retained j ≤ j ∧ j < 10*j := by
  unfold retained
  omega

theorem Representatives.grams [MeasurableEq X] {ρ : Measure Z} [IsProbabilityMeasure ρ]
    (R : Representatives D N) (S : Iso μ (uniformCube k))
    {x : Z → X} (h : MeasurePreserving x ρ μ) : Grams ρ (fun j => R.basis S j ∘ x) N := by
  refine ⟨R.positive S h,?_,?_⟩
  · intro j z
    change ‖(Raw.rootOf (R.positive S h j).pos).N (R.basis S j (x z))‖^2 ≤ _
    rw [inv_id _ (R.gram S h j),ContinuousLinearMap.one_apply]
    exact R.envelope _ _ _
  intro j a
  have hm := ((R.measurable S j).comp h.measurable).stronglyMeasurable
  exact MemLp.of_bound (stronglyMeasurable_const.inner hm).aestronglyMeasurable
    (‖a‖ * Real.sqrt (N*j)) (.of_forall fun z => (norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (R.envelope S j (x z))) (norm_nonneg _)))

variable [MeasurableEq X] {ρ : Measure (Model.Obs d X)} [IsProbabilityMeasure ρ]
    (S : Iso μ (uniformCube k)) (T : Iso ξ (uniformCube d))
    (R : Representatives D N) (F : Representatives E U)

theorem all_geometry (h : Marginals ρ μ ξ) (hg : Good D E (h.op S T) v c M) :
    ∃ hx : Grams ρ (fun j => R.basis S j ∘ (fun z => z.2.1)) N,
    ∃ hw : Grams ρ (fun j => F.basis T j ∘ Prod.fst) U, GeometryAt hx hw v c M := by
  have x : MeasurePreserving (fun z : Model.Obs d X => z.2.1) ρ μ := ⟨measurable_snd.fst,h.x⟩
  have w : MeasurePreserving Prod.fst ρ ξ := ⟨measurable_fst,h.w⟩
  let hx := R.grams S x
  let hw := F.grams T w
  refine ⟨hx,hw,?_⟩
  intro n hn
  have he : crossAt hx hw n = Geometry.compress (D.frame n) (E.frame (10*n)) (h.op S T) := by
    rw [crossAt,white_id (hx.positive n) (R.gram S x n),
      white_id (hw.positive (10*n)) (F.gram T w (10*n))]
    exact R.compression F S T x w _ _
  have hb := hg n hn _ (kept_sub E (retained_aux hn) (hw.positive (10*n)) (F.gram T w _))
  rw [he]
  refine ⟨hb.lower,hb.upper,?_⟩
  intro V hV
  rw [he] at hV
  exact hb.guided V hV

end AHT.Common.Support
