import AHT.LowerBound.FourierMinimax
import Mathlib.MeasureTheory.Measure.Support

/-! Sobolev extensions with equality almost everywhere. On a marginal
support the pointwise extension norm is the same. On any larger domain
projection onto the support selects a minimum-norm representative. -/
noncomputable section
open MeasureTheory AHT.LowerBound AHT.LowerBound.Bump AHT.LowerBound.FourierSpace
namespace AHT.Common.Support

variable {d m n : ℕ} {X : Type*} [MeasurableSpace X] [TopologicalSpace X]
  {Ω : Set X} {π : X → Point d} {p : ℝ} {hp : (d:ℝ) < 2*p} {μ ρ : Measure X}

theorem continuous_flatten (m n : ℕ) : Continuous (flatten m n) :=
  ((Homeomorph.sumPiEquivProdPi (Fin m) (Fin n) (fun _ => ℝ)).symm.trans
    (Homeomorph.piCongrLeft (Y := fun _ => ℝ) finSumFinEquiv)).continuous

theorem support_eq (hΩ : MeasurableSet Ω) (hπ : Continuous π)
    (f : Space Ω π hp) (F : Coeff d)
    (he : value hp F ∘ π =ᵐ[μ.restrict Ω] eval Ω π hp f) :
    Set.EqOn (value hp F ∘ π) (value hp f.val ∘ π) (μ.restrict Ω).support := by
  apply Measure.support_subset_of_isClosed
    (isClosed_eq ((continuous_value hp F).comp hπ) ((continuous_value hp f.val).comp hπ))
  filter_upwards [he,ae_restrict_mem hΩ] with x hx hx'
  exact hx.trans (Set.indicator_of_mem hx' _)

theorem minimum_ae (hΩ : MeasurableSet Ω) (hπ : Continuous π)
    (hs : Ω ⊆ (μ.restrict Ω).support) (f : Space Ω π hp) :
    IsLeast ((fun F : Coeff d => ‖F‖) ''
      {F | value hp F ∘ π =ᵐ[μ.restrict Ω] eval Ω π hp f}) ‖f‖ := by
  constructor
  · refine ⟨f.val,?_,rfl⟩
    filter_upwards [ae_restrict_mem hΩ] with x hx
    exact (Set.indicator_of_mem hx _).symm
  rintro _ ⟨F,hF,rfl⟩
  have he := support_eq hΩ hπ f F (μ := μ) hF
  apply (minimum Ω π hp f).2
  refine ⟨F,?_,rfl⟩
  exact Set.indicator_congr fun _ hx => he (hs hx)

theorem minimum_on_marginal (hΩ : MeasurableSet Ω) (hπ : Continuous π)
    (hs : Ω ⊆ ρ.support) (ha : ρ ≪ μ.restrict Ω) (f : Space Ω π hp) :
    IsLeast ((fun F : Coeff d => ‖F‖) ''
      {F | value hp F ∘ π =ᵐ[μ.restrict Ω] eval Ω π hp f}) ‖f‖ :=
  minimum_ae hΩ hπ (hs.trans ha.support_mono) f

def supportRepresentative (μ : Measure X) (f : Space Ω π hp) : Space Ω π hp :=
  project Ω π hp (project (μ.restrict Ω).support π hp f.val).val

theorem representative_on (μ : Measure X) (f : Space Ω π hp) :
    Set.EqOn (eval Ω π hp (supportRepresentative μ f)) (eval Ω π hp f)
      (μ.restrict Ω).support := by
  intro x hx
  rw [supportRepresentative,project_eval]
  let S := (μ.restrict Ω).support
  have he := congrFun (project_eval S π hp f.val) x
  rw [eval_eq] at he
  change S.indicator _ x = S.indicator _ x at he
  rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx] at he
  change Ω.indicator _ x = Ω.indicator _ x
  by_cases h : x ∈ Ω
  · rw [Set.indicator_of_mem h,Set.indicator_of_mem h]
    exact he
  rw [Set.indicator_of_notMem h,Set.indicator_of_notMem h]

theorem representative_minimum [HereditarilyLindelofSpace X]
    (hΩ : MeasurableSet Ω) (hπ : Continuous π) (μ : Measure X) (f : Space Ω π hp) :
    IsLeast ((fun F : Coeff d => ‖F‖) ''
      {F | value hp F ∘ π =ᵐ[μ.restrict Ω] eval Ω π hp f}) ‖supportRepresentative μ f‖ := by
  constructor
  · refine ⟨(supportRepresentative μ f).val,?_,rfl⟩
    filter_upwards [Measure.support_mem_ae,ae_restrict_mem hΩ] with x hx hx'
    exact (Set.indicator_of_mem hx' (value hp (supportRepresentative μ f).val ∘ π)).symm.trans
      (representative_on μ f hx)
  rintro _ ⟨F,hF,rfl⟩
  have he := support_eq hΩ hπ f F (μ := μ) hF
  let S := (μ.restrict Ω).support
  let y := project S π hp f.val
  change ‖project Ω π hp y.val‖ ≤ ‖F‖
  refine (project_norm Ω π hp y.val).trans ((minimum S π hp y).2 ?_)
  refine ⟨F,?_,rfl⟩
  unfold y
  rw [project_eval]
  exact Set.indicator_congr he

theorem representative_ae [HereditarilyLindelofSpace X]
    (μ : Measure X) (f : Space Ω π hp) :
    eval Ω π hp (supportRepresentative μ f) =ᵐ[μ.restrict Ω] eval Ω π hp f :=
  Filter.Eventually.mono Measure.support_mem_ae fun _ hx => representative_on μ f hx

theorem representative_le (μ : Measure X) (f : Space Ω π hp) :
    ‖supportRepresentative μ f‖ ≤ ‖f‖ :=
  (project_norm Ω π hp (project (μ.restrict Ω).support π hp f.val).val).trans
    (project_norm (μ.restrict Ω).support π hp f.val)

theorem representative_sub (μ : Measure X) (f g : Space Ω π hp) :
    supportRepresentative μ (f-g) = supportRepresentative μ f - supportRepresentative μ g := by
  unfold supportRepresentative
  rw [Submodule.coe_sub,map_sub,Submodule.coe_sub,map_sub]

theorem structural_minimum {X : Set (ProductPoint m n)} {p : ℝ}
    {hp : ((m+n:ℕ):ℝ) < 2*p} {ρ : Measure (ProductPoint m n)}
    (hX : MeasurableSet X) (hs : X ⊆ ρ.support) (ha : ρ ≪ volume.restrict X)
    (f : Space X (flatten m n) hp) :
    IsLeast ((fun F : Coeff (m+n) => ‖F‖) ''
      {F | value hp F ∘ flatten m n =ᵐ[volume.restrict X] eval X (flatten m n) hp f}) ‖f‖ :=
  minimum_on_marginal hX (continuous_flatten m n) hs ha f

theorem instrument_minimum {W : Set (Point d)} {ρ : Measure (Point d)}
    (hW : MeasurableSet W) (hs : W ⊆ ρ.support) (ha : ρ ≪ volume.restrict W)
    (f : Space W id hp) :
    IsLeast ((fun F : Coeff d => ‖F‖) ''
      {F | value hp F =ᵐ[volume.restrict W] eval W id hp f}) ‖f‖ :=
  minimum_on_marginal hW continuous_id hs ha f

end AHT.Common.Support
