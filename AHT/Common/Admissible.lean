import AHT.Common.Density

/-! Preservation of both marginals, the prescribed density bound and
the uniform moment ball under both successive replacements. -/
noncomputable section
open MeasureTheory Filter AHT.LowerBound AHT.LowerBound.Bump
namespace AHT.Common
variable {d : ℕ} {X : Type*} [MeasurableSpace X] {B τ r ω : ℝ}
variable {μ : Measure (Model.Obs d X)} [IsProbabilityMeasure μ]
    {K : Replacement (Model.Obs d X) ω} {C b L : ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →ₗ[ℝ] Point d → ℝ} {H : Classes (Candidates X B)}
    {ht : τ ∈ Set.Ioo (0:ℝ) 1}

theorem Compatible.ball (hc : Compatible (design d X B ht) K μ) (hL : 0 ≤ L)
    (h : momentBall H ht A L μ) : momentBall H ht A L (K.law μ) := by
  intro φ hφ
  obtain ⟨f,hf,hm,he⟩ := h φ hφ
  obtain ⟨g,hg,eq⟩ := Compatible.factor (design d X B ht) μ φ
  rw [eq] at he
  have hmap : A f =ᵐ[μ.map Prod.fst] g :=
    (ae_map_iff measurable_fst.aemeasurable (measurableSet_eq_fun hm hg)).mpr he
  change A f =ᵐ[μ.map (design d X B ht).w] g at hmap
  rw [← hc.preserve.map_eq] at hmap
  have hnew := ae_of_ae_map (design d X B ht).w_meas.aemeasurable hmap
  refine ⟨ω • f,?_,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos K.weight.1]
    exact (mul_le_mul_of_nonneg_left hf K.weight.1.le).trans
      (mul_le_of_le_one_left hL K.weight.2.le)
  · rw [map_smul]
    exact (measurable_const (a := ω)).smul hm
  refine EventuallyEq.trans ?_ (hc.conditional φ)
  rw [map_smul,eq]
  filter_upwards [hnew] with z hz
  exact congrArg (ω • ·) hz

namespace Fresh
variable (R : LowerBound.Replacement B τ r)
    (π : Measure (Point d × X)) [IsProbabilityMeasure π] (ho : ω ∈ Set.Ioo (0:ℝ) 1)

def transform (p : ProbabilityMeasure (Model.Obs d X)) : ProbabilityMeasure (Model.Obs d X) :=
  ⟨(channel R π ho).law (replaced R p),inferInstance⟩

theorem compatible_replacement (p : ProbabilityMeasure (Model.Obs d X))
    (hw : π.map Prod.fst = (p : Measure (Model.Obs d X)).map Prod.fst) :
    Compatible (R.model d X) (channel R π ho) (replaced R p) :=
  compatible R π ho (hw.trans (R.projection (p : Measure (Model.Obs d X))).map_eq.symm)

theorem same_x (p : ProbabilityMeasure (Model.Obs d X))
    (hx : π.map Prod.snd = (p : Measure (Model.Obs d X)).map (fun z => z.2.1)) :
    (transform R π ho p : Measure (Model.Obs d X)).map (fun z => z.2.1) =
      (p : Measure (Model.Obs d X)).map (fun z => z.2.1) := by
  have hm : Measurable (fun z : Model.Obs d X => z.2.1) := measurable_snd.fst
  have hi : (replaced R p : Measure (Model.Obs d X)).map (fun z => z.2.1) =
      (p : Measure (Model.Obs d X)).map (fun z => z.2.1) := R.invariant _ hm (fun _ _ => rfl)
  refine Eq.trans ((channel R π ho).marginal (replaced R p) hm ?_) hi
  change (channel R π ho).tail.map (Prod.snd ∘ joint) = _
  rw [← Measure.map_map measurable_snd joint_meas,joint_law,hx,hi]

theorem same_w (p : ProbabilityMeasure (Model.Obs d X))
    (hw : π.map Prod.fst = (p : Measure (Model.Obs d X)).map Prod.fst) :
    (transform R π ho p : Measure (Model.Obs d X)).map Prod.fst = (p : Measure (Model.Obs d X)).map Prod.fst :=
  (compatible_replacement R π ho p hw).preserve.map_eq.trans (R.projection _).map_eq

theorem regular_law {ξ : Measure X} {ν : Measure (Point d)}
    {p : ProbabilityMeasure (Model.Obs d X)}
    (hp : originalRegular H R.level ξ ν A C p)
    (hx : π.map Prod.snd = (p : Measure (Model.Obs d X)).map (fun z => z.2.1))
    (hw : π.map Prod.fst = (p : Measure (Model.Obs d X)).map Prod.fst)
    (hc : 0 ≤ C) (hb : r * (C+1) ≤ b) (hl : r*C ≤ L) :
    regular H R.level ξ ν A b L (transform R π ho p) := by
  obtain ⟨⟨hx',hw'⟩,⟨F⟩,h⟩ := hp
  have hr : r ≤ b := by nlinarith [mul_nonneg R.keep.1.le hc]
  have hm := compatible_replacement R π ho p hw
  refine ⟨?_,⟨(Replacement.density (R.density F hb) (density R π ho) hr).coreDensity R.level B⟩,
    hm.ball ((mul_nonneg R.keep.1.le hc).trans hl) (R.ball hl h)⟩
  unfold marginals
  rw [same_x R π ho p hx,same_w R π ho p hw]
  exact ⟨hx',hw'⟩

end Fresh
end AHT.Common
