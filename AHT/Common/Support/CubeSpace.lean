import AHT.Common.Support.Windows
import AHT.Common.Support.AffineSeries
import AHT.LowerBound.FourierRestriction

/-! Pull the unit cube Sobolev representatives back to the observed
instrument coordinates. On the bump supports this uses only the affine
part of the map, up to a null set. -/
noncomputable section
open MeasureTheory Set Filter Function AHT.LowerBound AHT.LowerBound.Bump
open scoped ContDiff
namespace AHT.Common.Support
open FourierSpace
variable {d J : ℕ} {p w : ℝ} {W : Set (Point d)}
    {R S : Box d} {g : Point d → ℝ}

abbrev CubeSpace (hp : (d:ℝ) < 2*p) := Space (cube d) id hp

abbrev onCube (hp : (d:ℝ) < 2*p) := FourierSpace.eval (cube d) id hp

namespace Chart
variable (U : Chart W (idPoint d) R S) (hp : (d:ℝ) < 2*p)

def target : CubeSpace hp →ₗ[ℝ] Point d → ℝ where
  toFun f := onCube hp f ∘ U.toFun
  map_add' f g := by rw [map_add]; rfl
  map_smul' a f := by rw [map_smul]; rfl

theorem target_measurable (f : CubeSpace hp) : Measurable (U.target hp f) :=
  (eval_measurable _ _ hp measurableSet_Icc measurable_id f).comp U.forward.measurable

theorem into : ∀ᵐ x ∂Uniform.law volume W, U.toFun x ∈ cube d :=
  U.forward.quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Icc)

theorem fixed (hd : 0 < d) : Represented (U.target hp) (Uniform.law volume W)
    (fun _ => 1) (fourierNorm p (cutoff d 1)) := by
  obtain ⟨f,hf,he⟩ := FourierSpace.smooth (cube d) id hp hd _
    (cutoff_smooth d 1) (cutoff_compact d 1)
  refine ⟨f,hf,U.target_measurable hp f,?_⟩
  filter_upwards [U.into] with x hx
  change FourierSpace.eval (cube d) id hp f (U.toFun x) = 1
  rw [he,Set.indicator_of_mem hx]
  apply cutoff_one
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [id,Real.norm_eq_abs,abs_of_nonneg (hx.1 i)]
  exact hx.2 i

theorem outside (hs : ∀ x, x ∉ R.region → g x = 0) :
    ∀ᵐ x ∂Uniform.law volume W, g (S.change R (U.toFun x)) = g x := by
  filter_upwards [U.left] with x hx
  by_cases h : x ∈ R.region
  · have he : U.toFun x = R.change S x := U.forward_on (x := x) h
    rw [he,← Box.change_symm,MeasurableEquiv.symm_apply_apply]
  have hn : U.toFun x ∉ S.region := by
    intro hy
    have he : U.invFun (U.toFun x) = S.change R (U.toFun x) := U.backward_on hy
    exact h ((hx.symm.trans he).symm ▸ (S.maps R hy))
  have hi : S.change R (U.toFun x) ∉ R.region :=
    fun hh => hn (by rw [← Box.preimage S R]; exact hh)
  rw [hs _ hi,hs _ h]

theorem represent (hd : 0 < d) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (hs : ∀ x, x ∉ R.region → g x = 0) :
    Represented (U.target hp) (Uniform.law volume W) g
      (fourierNorm p (g ∘ S.change R)) := by
  obtain ⟨f,hf,he⟩ := FourierSpace.smooth (cube d) id hp hd _
    (hg.comp (S.smooth R)) (S.compact R hc)
  refine ⟨f,hf,U.target_measurable hp f,?_⟩
  filter_upwards [U.into,U.outside hs] with x hx he'
  change FourierSpace.eval (cube d) id hp f (U.toFun x) = _
  rw [he,Set.indicator_of_mem hx]
  exact he'

end Chart
end AHT.Common.Support
