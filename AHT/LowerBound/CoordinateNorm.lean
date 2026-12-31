import AHT.LowerBound.StructuralDomain

/-! Coordinate partial derivatives in Assumption 3.2(i), and the
implication from bounds for the full Fréchet derivative. -/
noncomputable section
open MeasureTheory Finset
open scoped ContDiff
namespace AHT.LowerBound
open Bump

variable {m n d r : ℕ} {X : Set (ProductPoint m n)} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {B τ s u w cD δ₀ : ℝ} {K : Classes (Candidates (ProductPoint m n) B)}
    {Y : F →ₗ[ℝ] ProductPoint m n → ℝ} {A : E →ₗ[ℝ] Point d → ℝ}

def axis (i : Fin m) : Point m := fun j => if i = j then 1 else 0

theorem axis_le (i : Fin m) : ‖axis i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  by_cases h : i = j <;> simp [axis,h]

def coordinateNorm (r : ℕ) (g : Point m → ℝ) :=
  sSup {z | ∃ k ≤ r, ∃ a : Fin k → Fin m, ∃ x : Point m,
    ‖iteratedFDeriv ℝ k g x (fun j => axis (a j))‖ = z}

theorem coordinate_le {g : Point m → ℝ} (hg : ContDiff ℝ ∞ g)
    (hc : HasCompactSupport g) (r : ℕ) : coordinateNorm r g ≤ supNorm r g := by
  apply csSup_le
  · exact ⟨_,0,Nat.zero_le _,Fin.elim0,0,rfl⟩
  rintro _ ⟨k,hk,a,x,rfl⟩
  exact ((iteratedFDeriv ℝ k g x).le_opNorm _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _)
      (fun _ _ => axis_le _))).trans (derivative_le_supNorm hg hc hk x))

variable {D : StructuralDomain X} {Z : StructuralData D K Y cD δ₀}

structure LocalNull (Z : StructuralData D K Y cD δ₀) (p : ℝ) (r : ℕ) where
  ε : ℝ
  C : ℝ
  small : 0 < ε
  pos : 0 < C
  extend : ∀ g : Point m → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
    tsupport g ⊆ D.U → (∀ x, 0 ≤ g x) → fourierNorm p g + coordinateNorm r g ≤ ε →
    ∃ φ ∈ K.restricted, ∃ f : F, Y f = φ.val ∧ ‖f - Z.base‖ ≤ C * fourierNorm p g ∧
      (∀ x ∈ D.U ×ˢ D.V, φ.val x = Z.h.val x + g x.1) ∧
      (∀ x ∈ D.G, φ.val x = Z.h.val x)

def LocalNull.extension {p : ℝ} (L : LocalNull Z p r)
    (hB : 0 < B) (ht : τ ∈ Set.Ioo (0:ℝ) 1) :
    LocalExtension (Z.maintained hB ht D.partialRectangle rfl rfl) (localSize p r) where
  ε := L.ε
  C := L.C
  small := L.small
  pos := L.pos
  extend g hg hc hs hn hu := by
    obtain ⟨φ,hφ,f,he,hf,hl,hd⟩ := L.extend g hg hc hs hn
      ((add_le_add le_rfl (coordinate_le hg hc r)).trans hu)
    exact ⟨φ,hφ,f,he,hf.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (supNorm_nonneg hg hc r)) L.pos.le),hl,hd⟩

end AHT.LowerBound
