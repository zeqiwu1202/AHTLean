import AHT.LowerBound.Kernels
import AHT.Core.Quantile
open ProbabilityTheory

/-! Connect the constructed lower-bound law to the common NPQIV model. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound.Model
open Bump
variable {d J : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
variable (P : Model d J μ)

abbrev Functions := {φ : X → ℝ // P.Candidate φ}

abbrev Obs (d : ℕ) (X : Type*) := Point d × (X × ℝ)

def core : AHT.Design P.Functions X (Point d) (Obs d X) where
  τ := P.τ
  level := ⟨P.τ₀, P.τ₁⟩
  Y z := z.2.2
  x z := z.2.1
  w := Prod.fst
  eval φ := φ.val
  Y_meas := measurable_snd.comp measurable_snd
  x_meas := measurable_fst.comp measurable_snd
  w_meas := measurable_fst
  eval_meas φ := φ.property.1

variable [IsProbabilityMeasure μ]

def obsLaw (h : P.Functions) : Measure (Obs d X) := P.joint h.val

instance (h : P.Functions) : IsProbabilityMeasure (P.obsLaw h) :=
  P.joint_probability h.property

theorem projection (h : P.Functions) : MeasurePreserving Prod.fst (P.obsLaw h) P.G.law :=
  ⟨measurable_fst, P.joint_W h.property⟩

theorem moment_measurable (h φ : P.Functions) : Measurable (P.moment h.val φ.val) := by
  have he : P.moment h.val φ.val = fun w => P.c * (P.avg φ.val w - P.avg h.val w) :=
    funext (P.moment_eq φ.property h.val)
  rw [he]
  exact measurable_const.mul ((P.avg_measurable φ.property).sub (P.avg_measurable h.property))

theorem moment_integrable (h φ : P.Functions) :
    Integrable (P.moment h.val φ.val ∘ Prod.fst) (P.obsLaw h) := by
  have hm := MemLp.ae_eq (P.momentVector_rep h.property φ.property)
    (Lp.memLp (P.momentVector h.val φ.val))
  exact (P.projection h).integrable_comp_of_integrable (hm.integrable (by norm_num))

/-- The conditional expectation in the core design equals the computed
conditional moment composed with W, up to the joint law's null sets. -/
theorem conditional_expectation (h φ : P.Functions) :
    (P.moment h.val φ.val ∘ Prod.fst) =ᵐ[P.obsLaw h]
      (P.obsLaw h)[P.core.score φ | P.core.info] := by
  haveI := P.conditional_markov h.property
  have hi := (P.core.score_mem (P.obsLaw h) φ).integrable (by norm_num)
  have hm := P.moment_integrable h φ
  apply ae_eq_condExp_of_forall_setIntegral_eq P.core.info_le hi
    (fun _ _ _ => hm.integrableOn)
  · rintro _ ⟨U,hU,rfl⟩ _
    change (∫ z in Prod.fst ⁻¹' U, (P.moment h.val φ.val ∘ Prod.fst) z ∂P.obsLaw h) =
      ∫ z in Prod.fst ⁻¹' U, P.core.score φ z ∂P.obsLaw h
    rw [← Set.prod_univ]
    unfold obsLaw joint at hi hm ⊢
    rw [Measure.setIntegral_compProd hU MeasurableSet.univ hm.integrableOn,
      Measure.setIntegral_compProd hU MeasurableSet.univ hi.integrableOn]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro w
    simp only [Measure.restrict_univ, Function.comp_apply, integral_const, probReal_univ,
      one_smul]
    exact (P.score_mean h.property φ.property w).symm
  · have hw : Measurable[P.core.info] (Prod.fst : Obs d X → Point d) :=
      Measurable.of_comap_le le_rfl
    exact ((P.moment_measurable h φ).comp hw).aestronglyMeasurable

theorem core_norm (h φ : P.Functions) :
    ‖P.core.moment (P.obsLaw h) φ‖ = (eLpNorm (P.moment h.val φ.val) 2 P.G.law).toReal := by
  rw [Lp.norm_def, eLpNorm_congr_ae ((P.core.moment_ae (P.obsLaw h) φ).trans
    (P.conditional_expectation h φ).symm), eLpNorm_comp_measurePreserving
      (P.moment_measurable h φ).aestronglyMeasurable (P.projection h)]

theorem structural (h : P.Functions) : P.core.moment (P.obsLaw h) h = 0 := by
  rw [P.core.moment_zero_iff]
  exact (P.conditional_expectation h h).symm.trans
    (Filter.Eventually.of_forall fun z => P.npqiv h.property z.1)

theorem null (C : Classes P.Functions) {h : P.Functions} (hh : h ∈ C.restricted) :
    C.isNull (P.core.moment (P.obsLaw h)) :=
  ⟨h, ⟨C.subset hh, P.structural h⟩, hh⟩

theorem alternative (C : Classes P.Functions) (h : P.Functions)
    {cD Δ δ : ℝ} (hD : 0 ≤ cD * Δ * δ)
    (geo : ∀ φ ∈ C.restricted, cD * Δ * δ ≤ P.V *
      ∫ x in P.A.geo, |φ.val x - P.h₀ x - P.t x| ∂μ)
    (hgeo : ∀ x ∈ P.A.geo, h.val x = P.h₀ x + P.t x)
    (S : Finset (Fin J)) (hs : (J:ℝ)/4 ≤ S.card)
    (hz : ∀ j ∈ S, ∀ x ∈ P.A.E₁ j, h.val x ≤ P.h₀ x) :
    P.c * Design.c₀ P.G.bound * cD / (P.V * √8) * P.ν * Δ * δ ≤
      C.separation (P.core.moment (P.obsLaw h)) := by
  rw [C.le_separation_iff]
  intro φ hφ
  rw [P.core_norm]
  have hbound := P.distance (fun _ : Unit => φ.val) h.property (fun _ => φ.property)
    hD (fun _ => geo φ hφ) hgeo S hs hz
  simpa using hbound

end AHT.LowerBound.Model
