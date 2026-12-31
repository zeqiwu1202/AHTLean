import AHT.LowerBound.Construction

/-! An interior baseline, the maintained norm ball and the local null
extension in Assumption 3.2(i). A version of each structural function
is fixed by a linear realization on X. -/
noncomputable section
open MeasureTheory
open scoped ContDiff
namespace AHT.LowerBound
open Bump

variable {m J : ℕ} {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set (Point m)} {Q : Rectangle μ U} {B τ : ℝ} {H : Baseline Q B τ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →ₗ[ℝ] X → ℝ}
    {K : Classes (Candidates X B)}

structure Interior (H : Baseline Q B τ) (K : Classes (Candidates X B))
    (A : E →ₗ[ℝ] X → ℝ) where
  radius : ℝ
  h : E
  v : E
  h_eq : A h = H.h.val
  v_eq : A v = H.v
  interior : ‖h‖ < radius
  restricted : H.h ∈ K.restricted
  ball : ∀ f : E, ‖f‖ ≤ radius → ∃ φ ∈ K.full, A f = φ.val

structure LocalExtension (I : Interior H K A) (size : (Point m → ℝ) → ℝ) where
  ε : ℝ
  C : ℝ
  small : 0 < ε
  pos : 0 < C
  extend : ∀ g : Point m → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    tsupport g ⊆ U → (∀ x, 0 ≤ g x) → size g ≤ ε →
    ∃ φ ∈ K.restricted, ∃ f : E, A f = φ.val ∧ ‖f - I.h‖ ≤ C * size g ∧
      (∀ x ∈ Q.region, φ.val x = H.h.val x + g (Q.π x)) ∧
      (∀ x ∈ Q.geo, φ.val x = H.h.val x)

structure Regional (H : Baseline Q B τ) (g : Point m → ℝ) (t : ℝ)
    (φ : Candidates X B) : Prop where
  local_eq : ∀ x ∈ Q.region, φ.val x - H.h.val x = g (Q.π x)
  geo_eq : ∀ x ∈ Q.geo, φ.val x - H.h.val x = t * H.v x

namespace Interior
variable (I : Interior H K A) {f : E} {t : ℝ} {g : Point m → ℝ} {M : ℝ}

theorem perturb (ht : 0 ≤ t) (hf : ‖f - I.h‖ ≤ M)
    (hs : M + t*‖I.v‖ ≤ I.radius - ‖I.h‖)
    (hl : ∀ x ∈ Q.region, A f x = H.h.val x + g (Q.π x))
    (hg : ∀ x ∈ Q.geo, A f x = H.h.val x) :
    ∃ φ ∈ K.full, Regional H g t φ := by
  have hb : ‖f + t • I.v‖ ≤ I.radius := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    linarith [norm_sub_le f I.h,norm_le_norm_sub_add f I.h]
  obtain ⟨φ,hφ,he⟩ := I.ball _ hb
  rw [map_add,map_smul,I.v_eq] at he
  refine ⟨φ,hφ,?_,?_⟩
  · intro x hx
    have hv := H.support x (fun hn => Set.disjoint_left.mp Q.apart hx hn)
    simp [← he,hl x hx,hv]
  intro x hx
  simp [← he,hg x hx]

theorem direct (ht : 0 ≤ t) (hf : ‖f‖ ≤ M) (hs : M + t*‖I.v‖ ≤ I.radius - ‖I.h‖)
    (hl : ∀ x ∈ Q.region, A f x = g (Q.π x)) (hg : ∀ x ∈ Q.geo, A f x = 0) :
    ∃ φ ∈ K.full, Regional H g t φ := by
  apply I.perturb (f := I.h + f) ht (by simpa using hf) hs
  · intro x hx
    simp [I.h_eq,hl x hx]
  intro x hx
  simp [I.h_eq,hg x hx]

end Interior

namespace LocalExtension
variable {I : Interior H K A} {size : (Point m → ℝ) → ℝ}
    (L : LocalExtension I size) (T : Tiling U J)
    {a : Fin J → ℝ} {b t : ℝ}

theorem apply (ha : ∀ j, 0 ≤ a j) (hb : 0 ≤ b) (hs : size (Q.combination T a b) ≤ L.ε) :
    ∃ φ ∈ K.restricted, ∃ f : E, A f = φ.val ∧ ‖f - I.h‖ ≤ L.C * size (Q.combination T a b) ∧
      (∀ x ∈ Q.region, φ.val x = H.h.val x + Q.combination T a b (Q.π x)) ∧
      (∀ x ∈ Q.geo, φ.val x = H.h.val x) :=
  L.extend _ (Q.combination_smooth T a b) (Q.combination_compact T a b).1
    (Q.combination_compact T a b).2 (Q.combination_nonneg T ha hb) hs

theorem null (ha : ∀ j, 0 ≤ a j) (hb : 0 ≤ b) (hs : size (Q.combination T a b) ≤ L.ε) :
    ∃ φ ∈ K.restricted, Regional H (Q.combination T a b) 0 φ := by
  obtain ⟨φ,hφ,_,_,_,hl,hg⟩ := L.apply T ha hb hs
  exact ⟨φ,hφ,fun x hx => by simp [hl x hx],fun x hx => by simp [hg x hx]⟩

theorem alternative (ha : ∀ j, 0 ≤ a j) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hs : size (Q.combination T a b) ≤ L.ε)
    (hu : L.C * size (Q.combination T a b) + t*‖I.v‖ ≤ I.radius - ‖I.h‖) :
    ∃ φ ∈ K.full, Regional H (Q.combination T a b) t φ := by
  obtain ⟨φ,_,f,he,hf,hl,hg⟩ := L.apply T ha hb hs
  apply I.perturb ht hf hu
  · rwa [he]
  rwa [he]

end LocalExtension
end AHT.LowerBound
