import AHT.Raw.Family

/-! Equivalence of the retained space and the span of the original functions. -/
noncomputable section
open MeasureTheory ContinuousLinearMap
open AHT.Spectral AHT.Covariance AHT.RES AHT.NPQIV
namespace AHT.Raw
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
open scoped RealInnerProductSpace
open Filter

section
variable {k : ℕ} {μ : Measure Z} {g : Z → Space k}
def SquareIntegrable (μ : Measure Z) (g : Z → Space k) : Prop :=
  ∀ v : Space k, MemLp (fun z => ⟪v,g z⟫) 2 μ

def linearForm (h : SquareIntegrable μ g) : Space k →ₗ[ℝ] Lp ℝ 2 μ where
  toFun v := (h v).toLp _
  map_add' v u := by
    apply Lp.ext
    filter_upwards [(h (v+u)).coeFn_toLp,(h v).coeFn_toLp,(h u).coeFn_toLp,
      Lp.coeFn_add ((h v).toLp _) ((h u).toLp _)] with z h1 h2 h3 he
    rw [h1,he,Pi.add_apply,h2,h3,inner_add_left]
  map_smul' a v := by
    apply Lp.ext
    filter_upwards [(h (a • v)).coeFn_toLp,(h v).coeFn_toLp,
      Lp.coeFn_smul a ((h v).toLp _)] with z h1 h2 he
    rw [h1,RingHom.id_apply,he,Pi.smul_apply,h2,real_inner_smul_left,smul_eq_mul]

abbrev spanOf (h : SquareIntegrable μ g) := LinearMap.range (linearForm h)
end

namespace PopulationData
variable {U : System S X W} (H : PopulationData U D law) (Q : U.Selection D)
  (fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I) (n : ℕ) (p : P) (i : ℕ)

def scale := ((H.pair n p i).k.sub (U.slot D n i).ι)

theorem direction (v : Space (U.r (S.J n i))) (z : Z) :
    ⟪(H.pair n p i).population.B v, (H.pair n p i).k.N (U.b (S.k n i) (D.w z))⟫ =
      ⟪(H.scale n p i).N v,U.b (U.r (S.J n i)) (D.w z)⟫ := by
  change ⟪synth (H.pair n p i).population.B v,_⟫ = _
  rw [← adjoint_inner_right (synth (H.pair n p i).population.B)]
  change ⟪v,analysisMap (H.pair n p i).population.B _⟫ = _
  rw [(H.pair n p i).kept_eq,U.first_eq]
  exact ((adjoint_inner_left (H.scale n p i).N _ _).symm.trans (by
    rw [(H.scale n p i).Nsymm]))

include H in
theorem square :
    SquareIntegrable (law p) (U.b (U.r (S.J n i)) ∘ D.w) := by
  intro v
  let t := H.scale n p i
  have hm := ((U.mb (U.r (S.J n i))).comp D.w_meas).stronglyMeasurable
  refine MemLp.of_bound (stronglyMeasurable_const.inner hm).aestronglyMeasurable
    (‖t.P v‖ * Real.sqrt (H.L * S.J n i)) (.of_forall fun z => ?_)
  have he := H.direction n p i (t.P v) z
  change _ = ⟪t.N (t.P v),_⟫ at he
  rw [t.cancel' t.regular] at he
  rw [Function.comp_apply,← he]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [LinearIsometry.norm_map]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (H.envelope n p i _)) (norm_nonneg _)

theorem synthesis_eq (v : Space (U.r (S.J n i))) :
    ((H.coordinates Q fit).dictionary n p i).synthesis ((H.pair n p i).population.B v) =
      linearForm (H.square n p i) ((H.scale n p i).N v) := by
  apply Lp.ext
  refine (((H.coordinates Q fit).dictionary n p i).synthesis_ae _).trans ?_
  refine EventuallyEq.trans ?_ ((H.square n p i _).coeFn_toLp.symm)
  exact .of_forall (H.direction n p i v)

theorem space_eq :
    (H.coordinates Q fit).space n p i = spanOf (H.square n p i) := by
  apply SetLike.ext
  intro g
  constructor
  · rintro ⟨v,rfl⟩
    exact ⟨_,(H.synthesis_eq Q fit n p i v).symm⟩
  · rintro ⟨v,rfl⟩
    let t := H.scale n p i
    refine ⟨t.P v, (H.synthesis_eq Q fit n p i (t.P v)).trans ?_⟩
    exact congrArg (linearForm (H.square n p i)) (t.cancel' t.regular v)

end PopulationData
end AHT.Raw
