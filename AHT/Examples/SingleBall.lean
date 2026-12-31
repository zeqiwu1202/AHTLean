import AHT.Examples.ZeroBall
import AHT.Examples.Direction

/-! The single-index null class with Euclidean unit directions. -/

open MeasureTheory Finset AHT.LowerBound
noncomputable section
namespace AHT.Examples.Domain
open Bump SingleIndex Shape

variable {m n : ℕ} {X : Set (ProductPoint 1 n)} {D : StructuralDomain X}
    {p R r : ℝ} {z : ProductPoint 1 n}

def singleIndex (X : Set (ProductPoint m n)) (φ : ProductPoint m n → ℝ) : Prop :=
  ∃ (β : Point (m+n)) (g : ℝ → ℝ), (∑ i, β i ^ 2) = 1 ∧
    ∀ x ∈ X, φ x = g (index β (flatten m n x))

def projection (β : Point (m+n)) : ProductPoint m n →ₗ[ℝ] ℝ where
  toFun x := index β (linear m n x)
  map_add' x y := by simp [index,mul_add,sum_add_distrib]
  map_smul' c x := by simp [index,mul_sum,mul_left_comm]

theorem coordinate_is_index {φ : ProductPoint 1 n → ℝ} {g : Point 1 → ℝ}
    (he : Set.EqOn φ (g ∘ Prod.fst) X) : singleIndex X φ := by
  let j := Fin.castAdd n (0 : Fin 1)
  refine ⟨Pi.single j 1,fun t => g (fun _ => t),?_,?_⟩
  · simp [Pi.single_apply]
  intro x hx
  rw [he hx,Function.comp_apply]
  apply congrArg g
  funext i
  have h : i = 0 := Subsingleton.elim i 0
  simp [index,Pi.single_apply,j,left,h]

theorem single_ball (hX : MeasurableSet X) (hb : Bornology.IsBounded X)
    (hn : 0 < n) (hp : ((1+n:ℕ):ℝ) < 2*p) (hR : 0 < R)
    (hG : ∀ x ∈ D.G, x.1 ∉ D.U) (hr : 0 < r) (hS : Metric.ball z (4*r) ⊆ D.G) :
    realizes D hp R (singleIndex X) := by
  apply coordinate_ball hX hb hn hp hR hG _ (fun _ _ => coordinate_is_index)
  intro B K φ hz hB hP
  have hd : 2 ≤ Module.finrank ℝ (ProductPoint 1 n) := by
    simp only [ProductPoint,Point,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin]
    omega
  refine ⟨1,Geometry.single_index (uniform D)
    (show (1/2:ℝ) ∈ Set.Ioo 0 1 from ⟨by norm_num,by norm_num⟩) hB φ K
    (fun x _ => by rw [hz]; rfl) hd hr hS ?_⟩
  intro ψ hψ
  obtain ⟨β,g,_,he⟩ := hP ψ hψ
  exact ⟨projection β,g,fun x hx => he x (D.geo hx)⟩

end AHT.Examples.Domain
