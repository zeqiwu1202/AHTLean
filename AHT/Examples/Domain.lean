import AHT.Examples.Flatten

/-! Converting the separating directions and the local perturbations into
the same structural data on the original domain with its volume measure. -/

open AHT.LowerBound MeasureTheory
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Domain
open Bump FourierSpace

variable {m n r : ℕ} {X : Set (ProductPoint m n)}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : E →ₗ[ℝ] ProductPoint m n → ℝ} {p c B R τ C ε : ℝ}
    {K : Classes (Candidates (ProductPoint m n) B)}
    {D : StructuralDomain X}

theorem uniform (D : StructuralDomain X) :
    Geometry.UniformDomain D.partialRectangle volume X := ⟨rfl,rfl,D.geo⟩

theorem data (hr : StructuralDomain.restricts X Y p)
    {e : E} {φ : Candidates (ProductPoint m n) B}
    (he : Y e = φ.val) (hi : ‖e‖ < R) (hφ : φ ∈ K.restricted)
    (hK : ∀ f : E, ‖f‖ ≤ R → ∃ ψ ∈ K.full, Y f = ψ.val)
    {H : Baseline D.partialRectangle B τ} (hh : H.h = φ)
    (hd : ContDiff ℝ ∞ H.v) (hc : HasCompactSupport H.v) (hs : tsupport H.v ⊆ D.G)
    (hg : LowerBound.Geometry H K c 1) :
    ∃ Z : StructuralData D K Y c 1, Z.base = e ∧ Z.h = φ ∧ Z.radius = R := by
  obtain ⟨v,hv⟩ := test hr hd hc (hs.trans D.geo)
  refine ⟨⟨R,φ,e,v,he,hi,hφ,hK,by rw [hv]; exact H.measurable,H.T,H.nonneg,
    by rw [hv]; exact H.bounded,by rw [hv]; exact H.support,?_,hg.positive,hg.radius,?_⟩,
    rfl,rfl,rfl⟩
  · rw [hv]
    have h : (∫ x in D.G, |H.v x| ∂Uniform.law volume X) = 1 / volume.real X := H.mass
    rw [Uniform.integral D.geo] at h
    exact (div_left_inj' D.positive.ne').mp h
  intro t ht ht' ψ hψ
  have h : c * t ≤ volume.real X * ∫ x in D.G,
      |ψ.val x - H.h.val x - t * H.v x| ∂Uniform.law volume X := hg.lower t ht ht' ψ hψ
  rw [Uniform.integral D.geo,mul_div_cancel₀ _ D.positive.ne',hh] at h
  rwa [hv]

theorem extension (Z : StructuralData D K Y c 1) (hC : 0 < C) (hε : 0 < ε)
    (hl : ∀ g : Point m → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ D.U → (∀ x, 0 ≤ g x) → fourierNorm p g + coordinateNorm r g ≤ ε →
      ∃ e : E, ‖e‖ ≤ C * fourierNorm p g ∧
      (∀ x ∈ D.U ×ˢ D.V, Y e x = g x.1) ∧ (∀ x ∈ D.G, Y e x = 0) ∧
      (∀ ψ ∈ K.full, Y (Z.base+e) = ψ.val → ψ ∈ K.restricted)) :
    Nonempty (LocalNull Z p r) := by
  refine ⟨⟨min ε ((Z.radius - ‖Z.base‖) / C),C,
    lt_min hε (div_pos (sub_pos.mpr Z.interior) hC),hC,?_⟩⟩
  intro g hd hc hs hn hb
  obtain ⟨e,he,hU,hG,hK⟩ := hl g hd hc hs hn (hb.trans (min_le_left _ _))
  have hg := (le_add_of_nonneg_right (Shape.coordinate_nonneg hd hc r)).trans
    (hb.trans (min_le_right _ _))
  have hf : ‖Z.base + e‖ ≤ Z.radius := by
    apply (norm_add_le _ _).trans
    have hu := (le_div_iff₀ hC).mp hg
    linarith
  obtain ⟨ψ,hψ,hy⟩ := Z.ball _ hf
  refine ⟨ψ,hK ψ hψ hy,_,hy,by simpa using he,?_,?_⟩
  · intro x hx
    rw [← hy,map_add,Z.base_eq,Pi.add_apply,hU x hx]
  intro x hx
  rw [← hy,map_add,Z.base_eq,Pi.add_apply,hG x hx,add_zero]

abbrev Sobolev (X : Set (ProductPoint m n)) (hp : ((m+n : ℕ) : ℝ) < 2*p) :=
  Space X (flatten m n) hp

abbrev observation (X : Set (ProductPoint m n)) (hp : ((m+n : ℕ) : ℝ) < 2*p) :=
  eval X (flatten m n) hp

def subclass (hX : MeasurableSet X) (hp : ((m+n : ℕ) : ℝ) < 2*p)
    (P : (ProductPoint m n → ℝ) → Prop) (e : Sobolev X hp)
    (he : ‖e‖ ≤ R) (hP : P (observation X hp e)) :
    Ball X (flatten m n) hp R where
  domain := hX
  coordinates := (flatten m n).measurable
  null := {f | ‖f‖ ≤ R ∧ P (observation X hp f)}
  subset _ hf := hf.1
  inhabited := ⟨e,he,hP⟩

variable {hX : MeasurableSet X} {hp : ((m+n : ℕ) : ℝ) < 2*p}
    {P : (ProductPoint m n → ℝ) → Prop} {e : Sobolev X hp}
    {he : ‖e‖ ≤ R} {hP : P (observation X hp e)}

theorem mem {φ : Candidates (ProductPoint m n) (bound hp R)} :
    φ ∈ (subclass hX hp P e he hP).classes.restricted ↔
    φ ∈ (subclass hX hp P e he hP).classes.full ∧ P φ.val := by
  constructor
  · rintro ⟨f,⟨hf,hf'⟩,hy⟩
    exact ⟨⟨f,hf,hy⟩,hy ▸ hf'⟩
  rintro ⟨⟨f,hf,hy⟩,h⟩
  exact ⟨f,⟨hf,hy.symm ▸ h⟩,hy⟩

end AHT.Examples.Domain
