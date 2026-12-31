import AHT.Examples.Fourier
import AHT.Examples.Permutation
import AHT.LowerBound.StructuralClass

/-! # Local extensions in the normed structural class -/

open MeasureTheory AHT.LowerBound Real
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Lift
open Bump

variable {m : ℕ} {X E : Type*} [MeasurableSpace X] {μ : Measure X}
  {U : Set (Point m)} {Q : Rectangle μ U} {B τ L r : ℝ} {H : Baseline Q B τ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →ₗ[ℝ] X → ℝ}
  {K : Classes (Candidates X B)} (I : Interior H K A)
  {size : (Point m → ℝ) → ℝ}

def build (hL : 0 < L) (hr : 0 < r)
    (realize : ∀ g : Point m → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ U → (∀ x, 0 ≤ g x) → size g ≤ r →
      ∃ e : E, ‖e‖ ≤ L * size g ∧
        (∀ x ∈ Q.region, A e x = g (Q.π x)) ∧ (∀ x ∈ Q.geo, A e x = 0) ∧
        ∀ φ ∈ K.full, φ.val = H.h.val + A e → φ ∈ K.restricted) :
    LocalExtension I size where
  ε := min r ((I.radius - ‖I.h‖) / L)
  C := L
  small := lt_min hr (div_pos (sub_pos.mpr I.interior) hL)
  pos := hL
  extend := by
    intro g hd hc hs hn hb
    obtain ⟨h1,h2⟩ := le_min_iff.mp hb
    obtain ⟨e,he,hl,hg,hk⟩ := realize g hd hc hs hn h1
    have ht := (le_div_iff₀' hL).mp h2
    have hf : ‖I.h + e‖ ≤ I.radius :=
      (norm_add_le _ _).trans (by linarith)
    obtain ⟨φ,hφ,heq⟩ := I.ball _ hf
    have hh := heq
    rw [map_add,I.h_eq] at hh
    refine ⟨φ,hk φ hφ hh.symm,I.h + e,heq,by simpa using he,?_,?_⟩
    · intro x hx
      simp only [← hh,Pi.add_apply,hl x hx]
    intro x hx
    simp only [← hh,Pi.add_apply,hg x hx,add_zero]

def Restriction (Q : Rectangle μ U) (A : E →ₗ[ℝ] X → ℝ)
    (size : (Point m → ℝ) → ℝ) (L : ℝ) :=
  ∀ g : Point m → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
    ∃ e : E, A e = g ∘ Q.π ∧ ‖e‖ ≤ L * size g

/-- For additivity take the largest block, for partial linearity set the
linear coefficients to zero, and for a single index use the first coordinate. -/
def coordinate (hL : 0 < L) (hl : Restriction Q A size L)
    (hz : H.h.val = 0) (hD : ∀ x ∈ Q.geo, Q.π x ∉ U)
    (hk : ∀ φ ∈ K.full, ∀ g : Point m → ℝ, φ.val = g ∘ Q.π → φ ∈ K.restricted) :
    LocalExtension I size := by
  refine build I hL one_pos ?_
  intro g hd hc hs _ _
  obtain ⟨e,he,hg⟩ := hl g hd hc hs
  refine ⟨e,hg,fun x _ => congrFun he x,?_,?_⟩
  · intro x hx
    rw [he,Function.comp_apply]
    exact image_eq_zero_of_notMem_tsupport (fun h => hD x hx (hs h))
  intro φ hφ hh
  rw [hz,zero_add,he] at hh
  exact hk φ hφ g hh

/-- The projected lift is represented by the product of the two Fourier
transforms, one from g and one from a fixed cutoff. -/
theorem tensor {Y Z : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    [MeasurableSpace Y] [MeasurableSpace Z] {ρ : Measure Y} {ν : Measure Z}
    [SFinite ρ] [SFinite ν] {p q : ℝ} (hp : 0 ≤ p) (hq : p ≤ q)
    {χ : Z → ℂ} (hχ : Integrable (Fourier.energy p χ) ν)
    (hL : 0 < L) (hc : (∫ z, Fourier.energy p χ z ∂ν) ≤ L^2)
    (h : ∀ g : Point m → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∃ (e : E) (F : Y → ℂ), A e = g ∘ Q.π ∧
        Integrable (Fourier.energy q F) ρ ∧ 0 ≤ size g ∧
        (∫ y, Fourier.energy q F y ∂ρ) ≤ size g ^ 2 ∧
        ‖e‖ ^ 2 ≤ ∫ z, Fourier.joint p (fun w => F w.1 * χ w.2) z ∂ρ.prod ν) :
    Restriction Q A size L := by
  intro g hd hi hs
  obtain ⟨e,F,he,hF,hn,hb,hr⟩ := h g hd hi hs
  refine ⟨e,he,le_of_sq_le_sq ?_ (mul_nonneg hL.le hn)⟩
  apply (hr.trans (Fourier.lift hp hq hF hχ)).trans
  rw [mul_comm L,mul_pow]
  exact mul_le_mul hb hc (integral_nonneg fun _ => by unfold Fourier.energy; positivity)
    (sq_nonneg _)

def permutation {G : Type*} [Group G] [Fintype G] [MulAction G X]
    (hL : 0 < L) (hl : Restriction Q A size L)
    (hz : H.h.val = 0) {S : Set X} (hU : ∀ x ∉ S, Q.π x ∉ U) (hs : Q.region ⊆ S)
    (hd : ∀ a : G, a ≠ 1 → Disjoint S ((a • ·) '' S))
    (hD : ∀ a : G, Disjoint Q.geo ((a • ·) '' S))
    (hact : ∀ e : E, ∀ a : G, ∃ e' : E, (∀ x, A e' x = A e (a⁻¹ • x)) ∧ ‖e'‖ = ‖e‖)
    (hk : ∀ φ ∈ K.full, (∀ a : G, ∀ x, φ.val (a • x) = φ.val x) → φ ∈ K.restricted) :
    LocalExtension I size := by
  have hG : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  refine build I (mul_pos hG hL) one_pos ?_
  intro g hgd hc hgs _ _
  obtain ⟨e,he,hg⟩ := hl g hgd hc hgs
  choose p hp hi using hact e
  obtain ⟨v,hv,hn⟩ := Permutation.lift A e p hp hi
  have hoff (x : X) (hx : x ∉ S) : A e x = 0 := by
    rw [he,Function.comp_apply]
    exact image_eq_zero_of_notMem_tsupport (fun h => hU x hx (hgs h))
  refine ⟨v,hn.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hg hG.le),?_,?_,?_⟩
  · intro x hx
    rw [hv,symmetrize_local hoff hd (hs hx),he]
    rfl
  · intro x hx
    rw [hv]
    exact symmetrize_off hoff hD hx
  intro φ hφ hh
  rw [hz,zero_add,hv] at hh
  apply hk φ hφ
  rw [hh]
  exact invariant _

end AHT.Examples.Lift
