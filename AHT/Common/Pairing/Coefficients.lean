import AHT.Common.Pairing.RankSum
import AHT.Common.Pairing.FormExpansion

/-! # A sufficient condition on the actual two coefficient arrays -/

namespace AHT.Common.Pairing
noncomputable section

open Module Matrix Tree
open scoped RealInnerProductSpace

variable {K X Y : Type} [Fintype K] {m n : ℕ}

def FreeCoefficients (B : K → Matrix X (Fin n) ℝ) (e : Fin n → ℝ) :=
  (∀ i, B i *ᵥ e = 0) ∧
  ∃ (C : (Fin n → ℝ) →ₗ[ℝ] ℝ) (gs : List (Group K (Fin n → ℝ))),
    C e = 1 ∧ (gs.map Group.p).sum ≤ n - 1 ∧
    Eliminates (fun i => (B i).toLin') gs (LinearMap.ker C)

def TestCoefficients (A : K → Matrix Y (Fin m) ℝ) :=
  ∃ a : Group K (Fin m → ℝ), m = a.p ∧ Function.Injective a.D ∧
    ∀ x i, A i *ᵥ x = 0 → ⟪a.W.row i,a.D x⟫ = 0

theorem FreeCoefficients.of_blocks {δ : Type} [Fintype δ]
    {B : K → Matrix X (Fin n) ℝ} {e : Fin n → ℝ}
    (C : (Fin n → ℝ) →ₗ[ℝ] ℝ) (he : C e = 1) (hb : ∀ i, B i *ᵥ e = 0)
    (l : List (Block K (Fin n → ℝ) δ))
    (hs : l.Pairwise fun b c =>
      b.order ≠ c.order ∧ ∑ d, c.order d ≤ ∑ d, b.order d)
    (hc : (l.map (fun b => b.group.p)).sum ≤ n - 1)
    (hD : ∀ x, C x = 0 → (∀ b ∈ l, b.group.D x = 0) → x = 0)
    (hB : ∀ x i, B i *ᵥ x = 0 → ∀ γ ≠ 0, Block.total l x i γ = 0) :
    FreeCoefficients B e := by
  refine ⟨hb,C,l.map Block.group,he,?_,Block.eliminates _ _ _ hs hD
    (fun x _ i hi => hB x i hi)⟩
  rwa [List.map_map]

theorem TestCoefficients.of_block {δ : Type} [Fintype δ]
    {A : K → Matrix Y (Fin m) ℝ}
    (a : Block K (Fin m → ℝ) δ)
    (hd : m = a.group.p) (hi : Function.Injective a.group.D)
    (ha : ∀ x i, A i *ᵥ x = 0 → ∀ γ ≠ 0, a.coeff x i γ = 0) :
    TestCoefficients A :=
  ⟨a.group,hd,hi,a.test (fun i => (A i).toLin') ha⟩

variable [Nonempty K] [Fintype X] [Fintype Y] [DecidableEq Y]

theorem full_with_constant {M : Mat m n} {A : K → Matrix (Fin m) Y ℝ}
    {B : K → Matrix X (Fin n) ℝ} {e : Fin n → ℝ} {w : ℝ}
    (hw : w ≠ 0) (hm : 2 * n ≤ m) (he : M *ᵥ e ≠ 0)
    (ha : TestCoefficients (fun i => (A i)ᵀ)) (hb : FreeCoefficients B e) :
    ∃ z, Function.Injective (pencil M.toLin' (fun i => (w • A i).toLin')
      (fun i => (B i).toLin') z) := by
  obtain ⟨hz,_,_,_,hg,hel⟩ := hb
  obtain ⟨a,hd,hi,ha⟩ := ha
  refine rank_sum_full_rank _ _ _ (e := e) he hz hm (fun I => ?_)
    (fun I => all_test_rank _ a hd hi ?_ I)
  · exact (free_with_constant hel I).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hg) _)
  intro x i hx
  rw [Matrix.transpose_smul,Matrix.smul_mulVec] at hx
  exact ha x i ((smul_eq_zero.mp hx).resolve_left hw)

variable {ι T V : Type} [AddCommGroup V] [Module ℝ V]
    [DecidableEq ι]

theorem variation_of_coefficients (path : K → List ι) (l : List K)
    (Z : Tree ι T → V) (N : Tree ι T → Mat m n)
    (D : V ≃ₗ[ℝ] ((X → ℝ) →ₗ[ℝ] (Y → ℝ)))
    {w : ℝ} (hw : w ≠ 0) (hm : 2 * n ≤ m)
    (H : ∀ t, ∃ (M : Mat m n) (A : K → Matrix (Fin m) Y ℝ)
        (B : K → Matrix X (Fin n) ℝ) (e : Fin n → ℝ),
      TestCoefficients (fun i => (A i)ᵀ) ∧ FreeCoefficients B e ∧ N t *ᵥ e ≠ 0 ∧
      ∀ y v, N (graft path l y t) *ᵥ v =
        M *ᵥ v + ∑ i, (w • A i) *ᵥ D (Z (y i)) (B i *ᵥ v)) :
    FullVariation path Z l N := by
  intro t
  obtain ⟨M,A,B,e,ha,hb,he,h⟩ := H t
  have hM : M *ᵥ e ≠ 0 := by
    have hl := h (fun i => atPath t (path i)) e
    rw [graft_self] at hl
    simpa [hl,hb.1] using he
  obtain ⟨L,hL,hh⟩ := variation_of_pencil M D _ _
    (full_with_constant hw hm hM ha hb)
  refine ⟨M,L,hL,fun y => Matrix.toLin'.injective ?_⟩
  rw [hh]
  apply LinearMap.ext
  intro v
  rw [pencil_apply]
  exact h y v

end
end AHT.Common.Pairing
