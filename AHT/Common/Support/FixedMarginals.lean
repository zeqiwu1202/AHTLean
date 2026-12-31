import AHT.Common.Support.Frame
import AHT.LowerBound.AeRestriction

/-! The three randomized lower bounds for fixed marginal supports.
Every predicate on the marginal laws that holds for the two uniform
distributions may be imposed on the class. -/
noncomputable section
open MeasureTheory AHT.LowerBound AHT.LowerBound.Bump
namespace AHT.LowerBound.FourierSpace
open AHT.Common

section
variable {d m : ℕ} {X E : Type*} [MeasurableSpace X] {μ ξ : Measure X}
    {ν : Measure (Point d)} {U : Set (Point m)} {Q : Rectangle μ U}
    {B τ s w C f M r : ℝ} {H : Baseline Q B τ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →ₗ[ℝ] Point d → ℝ}
    {K : Classes (Candidates X B)} {ht : τ ∈ Set.Ioo (0:ℝ) 1}
    {D : Domains U ν} {size : (Point m → ℝ) → ℝ} [IsProbabilityMeasure μ]

def marginalCondition (P : Measure X → Measure (Point d) → Prop)
    (p : ProbabilityMeasure (Model.Obs d X)) :=
  P ((p : Measure (Model.Obs d X)).map (fun z => z.2.1)) ((p : Measure (Model.Obs d X)).map Prod.fst)

variable {P : Measure X → Measure (Point d) → Prop}

theorem original_marginals (S : LowerBound.Smoothness D Q A size s w)
    (hx : μ ≪ ξ) (hc : D.envelope H S.S ≤ C)
    (hP : P μ (D.grid 1 1).law) (p : ProbabilityMeasure (Model.Obs d X))
    (h : Generated D H s w p) :
    originalRegular K ht ξ ν A C p ∧ marginalCondition P p := by
  refine ⟨?_,?_⟩
  · cases h with
    | model b x hs ha hb φ => exact S.regular_model H K hs ha hb hx hc b x φ
    | threshold b x r T θ hθ => exact S.regular_setting H K hx hc b x r T θ hθ
  rw [marginalCondition,h.x_law,h.w_law]
  exact hP

def transfer_marginals (V : Replacement B τ r) (hf : r*(C+1) ≤ f) (hM : r*C ≤ M) :
    Transfer (V.channel d X)
      ((design d X B ht).problem K (fun p => originalRegular K ht ξ ν A C p ∧ marginalCondition P p))
      ((design d X B ht).problem K (fun p => regular K ht ξ ν A f M p ∧ marginalCondition P p)) r := by
  refine V.transfer K _ _ fun p => ⟨V.close hf hM ⟨p.val,p.property.1.1,p.property.2⟩,?_⟩
  change P (((V.channel d X).law p.val).map (fun z => z.2.1))
    (((V.channel d X).law p.val).map Prod.fst)
  rw [V.invariant _ (g := fun z : Model.Obs d X => z.2.1)
      (measurable_fst.comp measurable_snd) (fun _ _ => rfl),(V.projection _).map_eq]
  exact p.property.1.2

end

variable {m n d r : ℕ} {X : Set (ProductPoint m n)} {W : Set (Point d)}
    {R cD δ₀ u w s τ M f α : ℝ}
    {D : StructuralDomain X}
    {hp : ((m+n:ℕ):ℝ) < 2*((m+n:ℕ)*u)}
    {H : Ball X (flatten m n) hp R}

def marginalProblem (H : Ball X (flatten m n) hp R) (I : Instruments W)
    (ht : τ ∈ Set.Ioo (0:ℝ) 1) (hw : 1/2 < w) (f M : ℝ)
    (P : Measure (ProductPoint m n) → Measure (Point d) → Prop) :=
  (design d (ProductPoint m n) (bound hp R) ht).problem H.classes (fun p =>
    regular H.classes ht (volume.restrict X) (volume.restrict W)
      (I.realization hw) f M p ∧ marginalCondition P p)

variable (Z : Primitives D H cD δ₀) (I : Instruments W)
    (ht : τ ∈ Set.Ioo (0:ℝ) 1)
    (hu : 1/2 < u) (huw : u ≤ w)
    (hf : 0 < f) (hM : 0 < M)
    {P : Measure (ProductPoint m n) → Measure (Point d) → Prop}
    (hP : P (Uniform.law volume X) (Uniform.law volume W))

include Z hf hM hP

theorem marginal_dense (hα : α < 1) :
    (marginalProblem H I ht (hu.trans_le huw) f M P).randomBound (denseRate w) α := by
  haveI := Uniform.probability D.positive
  have hB := bound_pos hp (norm_nonneg Z.h |>.trans Z.interior.le)
  have h₀ : 0 ≤ u := by linarith
  have hw : 0 < w := by linarith
  have hk := Nat.add_pos_left D.dimension n
  obtain ⟨F⟩ := Support.Frame.exists_frame I
  obtain ⟨J⟩ := window_exists hk
    (rectangleImage_interior D.openU D.openV D.nonemptyU D.nonemptyV)
  obtain ⟨S⟩ := F.control J (hu.trans_le huw) D.wholeRectangle h₀ (r := 0) (by simp; positivity)
  let Y := Z.data.baseline hB ht D.wholeRectangle rfl rfl
  have he := (F.domain J).envelope_one Y S.S
  obtain ⟨a,ha,h₁,h₂⟩ := Replacement.choose hf hM he
  let V : Replacement (bound hp R) τ a := ⟨hB,ht,ha⟩
  have B := transfer_marginals (P := P) (ht := ht) (K := H.classes)
    (ξ := volume.restrict X) (ν := volume.restrict W) (A := I.realization (hu.trans_le huw))
    V h₁ h₂
  refine B.randomBound ?_
  obtain ⟨L⟩ := Generated.dense
    (original_marginals (K := H.classes) (ht := ht) (H := Y) S Uniform.ac (le_refl _) hP)
    S (Z.data.maintained hB ht D.wholeRectangle rfl rfl) (D.direct (smooth X (flatten m n) hp hk))
    (Z.data.geometry hB ht D.wholeRectangle rfl rfl) h₀ hw huw
  exact L.original ht hw hα

theorem marginal_individual (L : Local Z (m*s) r) (hr : (r:ℝ) ≤ m*s) :
    Individual (marginalProblem H I ht (hu.trans_le huw) f M P) s w := by
  haveI := Uniform.probability D.positive
  have hB := bound_pos hp (norm_nonneg Z.h |>.trans Z.interior.le)
  have h₀ : 0 ≤ u := by linarith
  have hw : 0 < w := by linarith
  have hk := Nat.add_pos_left D.dimension n
  have hm : 0 < (m:ℝ) := by exact_mod_cast D.dimension
  have hs : 0 ≤ s := nonneg_of_mul_nonneg_right ((Nat.cast_nonneg r).trans hr) hm
  obtain ⟨F⟩ := Support.Frame.exists_frame I
  obtain ⟨J⟩ := window_exists hk
    (rectangleImage_interior D.openU D.openV D.nonemptyU D.nonemptyV)
  obtain ⟨K⟩ := window_exists D.dimension (by rw [D.openU.interior_eq]; exact D.nonemptyU)
  obtain ⟨S⟩ := F.control J (hu.trans_le huw) D.wholeRectangle h₀ (r := 0) (by simp; positivity)
  obtain ⟨U⟩ := F.control K (hu.trans_le huw) D.partialRectangle hs hr
  let Y := Z.data.baseline hB ht D.wholeRectangle rfl rfl
  let Y' := Z.data.baseline hB ht D.partialRectangle rfl rfl
  let C := max ((F.domain J).envelope Y S.S) ((F.domain K).envelope Y' U.S)
  have h₃ : (F.domain J).envelope Y S.S ≤ C := le_max_left _ _
  have h₄ : (F.domain K).envelope Y' U.S ≤ C := le_max_right _ _
  have he := ((F.domain J).envelope_one Y S.S).trans h₃
  obtain ⟨a,ha,h₁,h₂⟩ := Replacement.choose hf hM he
  let V : Replacement (bound hp R) τ a := ⟨hB,ht,ha⟩
  have B := transfer_marginals (P := P) (ht := ht) (K := H.classes)
    (ξ := volume.restrict X) (ν := volume.restrict W) (A := I.realization (hu.trans_le huw))
    V h₁ h₂
  obtain ⟨N⟩ := Generated.dense
    (original_marginals (K := H.classes) (ht := ht) (H := Y) S Uniform.ac h₃ hP)
    S (Z.data.maintained hB ht D.wholeRectangle rfl rfl) (D.direct (smooth X (flatten m n) hp hk))
    (Z.data.geometry hB ht D.wholeRectangle rfl rfl) h₀ hw huw
  obtain ⟨T⟩ := Generated.finite
    (original_marginals (K := H.classes) (ht := ht) (H := Y') U Uniform.ac h₄ hP)
    U ((Z.localNull L).extension hB ht) (Z.data.geometry hB ht D.partialRectangle rfl rfl)
    hs Z.margin N
  exact ⟨B.toOne (boundary_limit H.classes _ ht T.D_pos hw T.a_pos T.a_small T.cB_pos T.boundary),
    fun _ h => B.randomBound (T.dense.original ht hw h),
    fun h => B.toOne (threshold_limit H.classes _ ht h T.D_pos hs T.cD_pos T.cT_pos T.η_pos
      T.η_small T.threshold)⟩

theorem marginal_minimax_finite (L : Local Z (m*s) r) (hr : (r:ℝ) ≤ m*s)
    (h : CaiLow) (hα : α < 1) :
    (marginalProblem H I ht (hu.trans_le huw) f M P).lowerBound (lowerRate s w) α := by
  have T := marginal_individual Z I ht hu huw hf hM hP L hr
  exact Problem.finite_lower_reduction _ hα (T.dense α hα) T.boundary (T.threshold h)

theorem marginal_minimax_infinite (hα : α < 1) :
    (marginalProblem H I ht (hu.trans_le huw) f M P).lowerBound (denseRate w) α :=
  Problem.lowerBound_of_randomBound _ (marginal_dense Z I ht hu huw hf hM hP hα)

omit Z hf hM hP in
/-- For exact topological supports it suffices that there can be a law
with the stipulated supports admitting Lebesgue densities. -/
theorem fixed_supports (D : StructuralDomain X) (I : Instruments W)
    {μ : Measure (ProductPoint m n)} {ν : Measure (Point d)}
    (hx : μ ≪ volume.restrict X) (hw : ν ≪ volume.restrict W)
    (hs : μ.support = X) (ht : ν.support = W) :
    (Uniform.law volume X).support = X ∧ (Uniform.law volume W).support = W :=
  ⟨(Uniform.support D.positive).trans (support_restrict hx hs),
    (Uniform.support I.positive).trans (support_restrict hw ht)⟩

end AHT.LowerBound.FourierSpace
