import AHT.Raw.MixedPenalty

/-! In the annual univariate spline space, the best affine approximation
error is the squared norm of a linear residual in the reference L² space. -/
noncomputable section
open MeasureTheory AHT.Regularization
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel.Quantile
namespace Affine

abbrev Domain := Fin 1 → ℝ

def line : (Fin 2 → ℝ) →ₗ[ℝ] (Domain → ℝ) where
  toFun c x := c 0 + c 1 * x 0
  map_add' := by intro c d; funext x; simp; ring
  map_smul' := by intro a c; funext x; simp; ring

theorem lines (f : Domain → ℝ) : f ∈ affineClass id ↔ ∃ c, line c = f := by
  constructor
  · rintro ⟨a,b,rfl⟩
    exact ⟨![a,b 0], by funext x; simp [line]⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c 0,fun _ => c 1,by funext x; simp [line]⟩

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ν : Measure Domain}

def lift (V : E →ₗ[ℝ] (Domain → ℝ)) (h : ∀ x, MemLp (V x) 2 ν) :
    E →ₗ[ℝ] Lp ℝ 2 ν where
  toFun x := (h x).toLp _
  map_add' x y := by
    have e := h (x+y)
    simp only [map_add] at e ⊢
    exact MemLp.toLp_add (h x) (h y)
  map_smul' c x := by
    simp only [map_smul, RingHom.id_apply]
    exact MemLp.toLp_const_smul c (h x)

theorem norm_diff {f g : Domain → ℝ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    ‖hf.toLp f - hg.toLp g‖^2 = ∫ x, (f x - g x)^2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (hf.toLp f) (hg.toLp g),hf.coeFn_toLp,hg.coeFn_toLp]
    with x h h₁ h₂
  simp only [h,Pi.sub_apply,h₁,h₂,Real.inner_apply,sq]

theorem best (V : E →ₗ[ℝ] (Domain → ℝ)) (h : ∀ x, MemLp (V x) 2 ν)
    (hl : ∀ c, MemLp (line c) 2 ν) :
    ∃ B : E →ₗ[ℝ] Lp ℝ 2 ν, ∀ x, sInf (costs ν (affineClass id) (V x)) = ‖B x‖^2 := by
  let F := lift V h
  let G : (Fin 2 → ℝ) →ₗ[ℝ] Lp ℝ 2 ν := {
    toFun := fun c => (hl c).toLp _
    map_add' := by
      intro c d
      simpa only [map_add] using (MemLp.toLp_add (hl c) (hl d))
    map_smul' := by
      intro a c
      simpa only [map_smul,RingHom.id_apply] using (MemLp.toLp_const_smul a (hl c)) }
  let L := LinearMap.range G
  refine ⟨F - L.starProjection.toLinearMap.comp F, fun x => ?_⟩
  change sInf _ = ‖F x - L.starProjection (F x)‖^2
  have eq (c) : ‖F x - G c‖^2 = ∫ t, (V x t - line c t)^2 ∂ν :=
    norm_diff (h x) (hl c)
  obtain ⟨c,hc⟩ := L.starProjection_apply_mem (F x)
  have hm : ‖F x - L.starProjection (F x)‖^2 ∈ costs ν (affineClass id) (V x) :=
    ⟨line c,(lines _).2 ⟨c,rfl⟩,((h x).sub (hl c)).integrable_sq,by rw [← hc,eq]⟩
  refine le_antisymm (csInf_le ⟨0,costs_nonneg _ _ _⟩ hm) (le_csInf ⟨_,hm⟩ ?_)
  rintro _ ⟨g,hg,_,rfl⟩
  obtain ⟨v,rfl⟩ := (lines g).mp hg
  rw [← eq]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [Submodule.starProjection_minimal]
  exact ciInf_le ⟨0,by rintro _ ⟨u,rfl⟩; exact norm_nonneg _⟩ (⟨G v,v,rfl⟩ : L)

end Affine
end AHT.Applications.Engel.Quantile
