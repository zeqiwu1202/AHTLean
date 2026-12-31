import AHT.LowerBound.FourierSmooth

/-! The real restriction space with its minimum-extension norm.
Two ambient coefficient vectors give the same element exactly when
their inverse transforms have the same real part on the domain.
Representatives are set to zero outside the domain. -/
noncomputable section
open MeasureTheory
open scoped ContDiff InnerProductSpace
namespace AHT.LowerBound.FourierSpace
open Bump

variable {d : ℕ} {p : ℝ} {X : Type*}
    (Ω : Set X) (π : X → Point d) (hp : (d:ℝ) < 2*p)

def restrict : Coeff d →L[ℝ] X → ℝ where
  toFun F := Ω.indicator (value hp F ∘ π)
  map_add' F G := by
    rw [map_add]
    exact Set.indicator_add' Ω (value hp F ∘ π) (value hp G ∘ π)
  map_smul' c F := by
    rw [map_smul]
    exact Set.indicator_const_smul Ω c (value hp F ∘ π)
  cont := by
    apply continuous_pi
    intro x
    by_cases hx : x ∈ Ω
    · simp only [Set.indicator_of_mem hx,Function.comp_apply]
      exact ((LinearMap.proj (π x) ∘ₗ value hp).mkContinuous (constant hp)
        (fun F => embedding hp F (π x))).continuous
    simp only [Set.indicator_of_notMem hx]
    exact continuous_const

abbrev Space : Submodule ℝ (Coeff d) := (restrict Ω π hp).kerᗮ

def eval : Space Ω π hp →ₗ[ℝ] X → ℝ :=
  (restrict Ω π hp).toLinearMap.comp (Space Ω π hp).subtype

theorem eval_eq (f : Space Ω π hp) :
    eval Ω π hp f = Ω.indicator (value hp f.val ∘ π) := rfl

theorem eval_measurable [MeasurableSpace X] (hΩ : MeasurableSet Ω)
    (hπ : Measurable π) (f : Space Ω π hp) : Measurable (eval Ω π hp f) :=
  ((continuous_value hp f.val).measurable.comp hπ).indicator hΩ

theorem eval_bound (f : Space Ω π hp) (x : X) :
    |eval Ω π hp f x| ≤ constant hp * ‖f‖ := by
  rw [eval_eq]
  by_cases hx : x ∈ Ω
  · rw [Set.indicator_of_mem hx]
    exact embedding hp f.val (π x)
  rw [Set.indicator_of_notMem hx,abs_zero]
  exact mul_nonneg (constant_nonneg hp) (norm_nonneg _)

theorem eval_injective : Function.Injective (eval Ω π hp) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  have h : f.val ∈ (restrict Ω π hp).ker := hf
  have hz := (Submodule.mem_orthogonal' _ _).mp f.property _ h
  exact Subtype.ext (inner_self_eq_zero.mp hz)

def project := (Space Ω π hp).orthogonalProjection

theorem project_eval (F : Coeff d) :
    eval Ω π hp (project Ω π hp F) = restrict Ω π hp F := by
  have h := Submodule.sub_starProjection_mem_orthogonal (K := Space Ω π hp) F
  change _ ∈ (restrict Ω π hp).kerᗮᗮ at h
  haveI := (restrict Ω π hp).isClosed_ker
  haveI : CompleteSpace (restrict Ω π hp).ker := IsClosed.completeSpace_coe
  rw [Submodule.orthogonal_orthogonal] at h
  have hz := LinearMap.mem_ker.mp h
  rw [map_sub,sub_eq_zero] at hz
  exact hz.symm

theorem project_norm (F : Coeff d) : ‖project Ω π hp F‖ ≤ ‖F‖ :=
  (Space Ω π hp).norm_orthogonalProjection_apply_le F

theorem minimum (f : Space Ω π hp) :
    IsLeast ((fun F : Coeff d => ‖F‖) '' {F | restrict Ω π hp F = eval Ω π hp f}) ‖f‖ := by
  refine ⟨⟨f.val,rfl,rfl⟩,?_⟩
  rintro _ ⟨F,hF,rfl⟩
  have h := eval_injective Ω π hp ((project_eval Ω π hp F).trans hF)
  rw [← h]
  exact project_norm Ω π hp F

theorem smooth (hd : 0 < d) (g : Point d → ℝ)
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ f : Space Ω π hp, ‖f‖ ≤ fourierNorm p g ∧ eval Ω π hp f = Ω.indicator (g ∘ π) := by
  refine ⟨project Ω π hp (coefficients hg hc hd hp),
    (project_norm Ω π hp _).trans_eq (coefficients_norm hg hc hd hp),?_⟩
  rw [project_eval]
  change Ω.indicator (value hp (coefficients hg hc hd hp) ∘ π) = _
  rw [smooth_value]

end AHT.LowerBound.FourierSpace
