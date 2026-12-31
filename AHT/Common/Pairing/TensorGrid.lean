import AHT.Common.Pairing.Primitive
import AHT.Common.Pairing.TensorTable
import AHT.Common.Pairing.FlatCell
import AHT.Common.Spline.Tensor

/-! # The local tensor families on both Cartesian grids -/

namespace AHT.Common.Pairing.Walsh
noncomputable section

open MeasureTheory AHT.Common.Support AHT.LowerBound.Bump Tree Grid AHT.Common.BRS

variable {d n κ u s L : ℕ} {ι : Type} [Fintype ι]

def column (κ L : ℕ) (b : BRS.Index d) : C(Point d,ℝ) :=
  Spline.product (fun a => factor κ L (b a))

theorem column_zero [NeZero κ] (L : ℕ) (x : Point d) : column κ L 0 x = 1 := by
  change (∏ a, factor κ L 0 (x a)) = 1
  simp [factor_zero]

def word (U : Finset (BRS.Index d)) (i : Fin U.card) : BRS.Index d :=
  (U.equivFin.symm i).val

theorem word_mem (U : Finset (BRS.Index d)) (i : Fin U.card) : word U i ∈ U :=
  (U.equivFin.symm i).property

theorem word_injective (U : Finset (BRS.Index d)) : Function.Injective (word U) :=
  fun _ _ he => U.equivFin.symm.injective (Subtype.ext he)

theorem word_surj {U : Finset (BRS.Index d)} {v : BRS.Index d} (hv : v ∈ U) :
    ∃ i, word U i = v := ⟨U.equivFin ⟨v,hv⟩,by simp [word]⟩

def columns (κ L : ℕ) (U : Finset (BRS.Index d)) (i : Fin U.card) : Point d → ℝ :=
  column κ L (word U i)

theorem columns_continuous (κ L : ℕ) (U : Finset (BRS.Index d)) (i : Fin U.card) :
    Continuous (columns κ L U i) := (column κ L (word U i)).continuous

def Fits (κ L : ℕ) (U : Finset (BRS.Index d)) :=
  ∀ v ∈ U, ∀ a, v a - κ < 2^L

variable (e : ι ≃ (Fin d → Fin (2^u))) (hq : 1 < 2^u)
    (σ : Equiv.Perm (Fin s → ι)) (r : (Fin s → ι) → ι)
    {U : Finset (BRS.Index d)} (h : Fits κ (u*s) U)

def system : TensorTable (Fin s → ι) d U.card κ where
  ord j a := order κ (word U j a)
  sign i j a := value (word U j a-κ) (number e (σ i) a)
  square _ _ _ := value_sq _ _
  orth j k hn he := tensor_orth (σ.trans (numbering e hq s))
    (h _ (word_mem U j)) (h _ (word_mem U k)) ((word_injective U).ne hn) (congrFun he)
  scale := scaleFactor (u*s) (2^u)
  nz := scaleFactor_nonzero _ (by positivity)
  C i j a := factorCoeff κ (word U j a) (number e (σ i) a) (e (r i) a)
  top _ _ _ := factor_top _ _ _ _
  higher _ _ _ _ := factor_higher _ _ _ _

def parentCell (i : Fin s → ι) : Set (Point d) :=
  Set.univ.pi (fun a => parent (e (r i) a))

omit [Fintype ι] in
theorem parentCell_open (i : Fin s → ι) : IsOpen (parentCell e r i) :=
  isOpen_set_pi (Set.finite_univ) (fun _ _ => parent_open _)

omit [Fintype ι] in
theorem child_in_parent (i : Fin s → ι) : (Box.unit d).region ⊆ parentCell e r i :=
  fun _ hx a ha => child_subset _ (hx a ha)

theorem system_rep [NeZero κ] (i : Fin s → ι) (j : Fin U.card) (x : Point d)
    (hx : x ∈ parentCell e r i) :
    columns κ (u*s) U j (inCell e (picked (r i) (σ i)) x) =
      ∏ a, ∑ k, (system e hq σ r h).C i j a k * x a ^ k.val := by
  change (∏ a, factor κ (u*s) (word U j a) (inCell e (picked (r i) (σ i)) x a)) = _
  apply Finset.prod_congr rfl
  intro a _
  change factor κ (u*s) (word U j a) (inCell e (picked (r i) (σ i)) x a) = _
  rw [picked_coord e hq]
  have he := factor_piece (κ := κ) (word U j a) (number e (σ i) a) (e (r i) a)
    (hx a trivial)
  rw [point,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at he
  exact he

include h hq in
theorem system_free [NeZero κ] (hu : 0 ∈ U) :
    FreeOn e κ (fun i => picked (r i) (σ i)) (columns κ (u*s) U) := by
  obtain ⟨j,hj⟩ := word_surj hu
  haveI : Nonempty ι := ⟨e.symm (fun _ => 0)⟩
  apply (system e hq σ r h).free e _ _ (parentCell e r) (parentCell_open e r)
    (child_in_parent e r) (system_rep e hq σ r h) j
  · exact Filter.Eventually.of_forall fun x => by rw [columns,hj,column_zero]
  · intro k
    constructor
    · intro hk
      apply word_injective U
      rw [hj]
      funext a
      have ho : order κ (word U k a) = 0 := congrFun hk a
      have hv := Fin.ext_iff.mp ho
      simp only [order,Fin.val_zero] at hv
      have := NeZero.pos κ
      change word U k a = 0
      omega
    · rintro rfl
      funext a
      change order κ (word U k a) = 0
      rw [hj]
      exact Fin.ext (by simp [order])

include h hq in
theorem system_test [NeZero κ] [NeZero d] (hu : ∀ b ∈ U, ∀ a, κ ≤ b a)
    {v : BRS.Index d} (hv : v ∈ U) (hm : (∫ x, column κ (u*s) v x ∂uniformCube d) ≠ 0) :
    TestOn e κ (fun i => picked (r i) (σ i)) (columns κ (u*s) U) := by
  obtain ⟨j,hj⟩ := word_surj hv
  apply (system e hq σ r h).test e _ _ (parentCell e r) (parentCell_open e r)
    (child_in_parent e r) (system_rep e hq σ r h) j (a := fun _ => Fin.last κ)
  · rwa [columns,hj]
  · intro hz
    exact NeZero.ne κ (Fin.ext_iff.mp (congrFun hz 0))
  · exact fun b => funext fun a => Fin.ext (min_eq_left (hu _ (word_mem U b) a))

end
end AHT.Common.Pairing.Walsh
