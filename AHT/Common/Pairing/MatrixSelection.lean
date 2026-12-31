import AHT.Common.Pairing.JointSelection
import AHT.Common.Pairing.GramThreshold

/-! # Simultaneous conditioning of local projection matrices -/

namespace AHT.Common.Pairing.Tree
noncomputable section

variable {ι A K E : Type} [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
    {m n : ℕ} (path : K → List ι) (Z : Tree ι A → E) (l : List K)

/-- For each choice of the fixed subtrees, the local matrix is affine
in the remaining moments and has a full-rank witness in the ambient
matrix space. No witness in the attainable moment set is required. -/
def FullVariation (N : Tree ι A → Mat m n) :=
  ∀ t, ∃ (M : Mat m n) (D : (K → E) →ₗ[ℝ] Mat m n),
    (∃ z, Function.Injective (M + D z).mulVec) ∧
    ∀ x, N (graft path l x t) = M + D (fun i => Z (x i))

variable [TopologicalSpace A]

def criterion {N : Tree ι A → Mat m n} (h : Continuous N) : C(Tree ι A,ℝ) :=
  ⟨fun t => gramDet (N t),(h.matrix_transpose.matrix_mul h).matrix_det⟩

theorem polynomial_of_variation {N : Tree ι A → Mat m n} (h : Continuous N)
    (H : FullVariation path Z l N) {d : ℕ} (hd : 2*n ≤ d) :
    LocalPolynomial path Z l d (criterion h) := by
  intro t
  obtain ⟨M,D,⟨z,hz⟩,he⟩ := H t
  have hp (i : Fin m) (j : Fin n) : Poly 1 (fun v => (M + D v) i j) := by
    let f : (K → E) →ₗ[ℝ] ℝ :=
      { toFun := fun v => D v i j
        map_add' := by intros; rw [map_add]; rfl
        map_smul' := by intros; rw [map_smul]; rfl }
    exact (Poly.constant 1 (M i j)).plus (Poly.linear f)
  exact ⟨_,(poly_gramDet (fun v => M + D v) hp).mono hd,
    ⟨z,(gramDet_ne_zero _).mpr hz⟩,fun x => congrArg gramDet (he x)⟩

/-- Polynomial separation realizes full rank somewhere in each graft
family. The span coordinates therefore preserve a full rank witness. -/
theorem chart_variation [Fintype K] [DecidableEq K] (hs : Separates Z)
    {N : Tree ι A → Mat m n} (hc : Continuous N)
    (H : FullVariation path Z l N) (C : OrthoChart N) :
    FullVariation path Z l (fun t => C.change (N t)) := by
  intro t
  obtain ⟨M,D,_,he⟩ := H t
  have hr : ∃ x, Function.Injective (N (graft path l x t)).mulVec := by
    obtain ⟨f,hf,⟨z,hz⟩,h⟩ := polynomial_of_variation path Z l hc H (le_refl _) t
    by_contra! hh
    apply hz
    apply hs.product hf _ z
    intro x
    rw [← h]
    exact not_ne_iff.mp (fun hne => hh x ((gramDet_ne_zero _).mp hne))
  obtain ⟨x,hx⟩ := hr
  refine ⟨C.change M,C.change.comp D,⟨fun i => Z (x i),?_⟩,fun y => ?_⟩
  · simpa only [he,map_add,LinearMap.comp_apply] using C.rank (graft path l x t) hx
  · simp only [he,map_add,LinearMap.comp_apply]

/-- A single uniform lower bound in the Euclidean norms, simultaneously
for every path and all local matrices, with their individual dimensions. -/
theorem select_matrices [DiscreteTopology A] [Fintype A] [Nonempty A] [Fintype ι] [Nontrivial ι]
    [Fintype K] [DecidableEq K] [FiniteDimensional ℝ E]
    {σ : Type} [Fintype σ] (v : (K → E) ≃ₗ[ℝ] (σ → ℝ))
    (R : Recurrence Z) (hspan : spanDiff Z = ⊤)
    (hl : l.Nodup) {s : ℕ} (hp : ∀ i, (path i).length = s+1)
    {J : Type} [Fintype J] {rows cols : J → ℕ}
    (N : ∀ j : J, Tree ι A → Mat (rows j) (cols j))
    (hc : ∀ j, Continuous (N j)) (H : ∀ j, FullVariation path Z l (N j))
    (C : ∀ j, OrthoChart (N j)) :
    ∃ b : ℝ, 0 < b ∧ ∃ t, ∀ p j (x : EuclideanSpace ℝ (Fin (C j).cols)),
      b * ‖x‖ ≤ ‖((C j).change (N j (atPath t p))).toLpLin 2 2 x‖ := by
  let M := fun j t => (C j).change (N j t)
  have cont (j) : Continuous (M j) :=
    (C j).change.continuous_of_finiteDimensional.comp (hc j)
  have var (j) : FullVariation path Z l (M j) :=
    chart_variation path Z l (R.separates hspan) (hc j) (H j) (C j)
  let d := Finset.univ.sup (fun j => 2 * (C j).cols)
  have hh (j : J) : 2 * (C j).cols ≤ d := Finset.le_sup
    (f := fun j => 2 * (C j).cols) (Finset.mem_univ j)
  obtain ⟨e,he,hs⟩ := Joint.select path Z l (fun j => criterion (cont j)) v R hspan hl hp
    (fun j => polynomial_of_variation path Z l (cont j) (var j) (hh j))
  let b := Real.sqrt e
  have hb : 0 < b := Real.sqrt_pos.mpr he
  let G := {t : Tree ι A | ∀ j (x : EuclideanSpace ℝ (Fin (C j).cols)),
    b * ‖x‖ ≤ ‖(M j t).toLpLin 2 2 x‖}
  have hg : IsClosed G := by
    simp only [G,Set.setOf_forall]
    refine isClosed_iInter fun j => isClosed_iInter fun x => isClosed_le continuous_const ?_
    simp only [Matrix.toLpLin_apply]
    exact ((PiLp.continuous_toLp 2 _).comp ((cont j).matrix_mulVec continuous_const)).norm
  have safe (t) (ht : ∀ j, e ≤ |criterion (cont j) t|) : t ∈ G := by
    intro j x
    by_contra! hx
    have hf := gram_failure (M j t) ((C j).contract t) hx
    rw [show b^2 = e from Real.sq_sqrt he.le] at hf
    exact hf.not_ge (ht j)
  obtain ⟨t,ht⟩ := hs G hg safe
  exact ⟨b,hb,t,ht⟩

end
end AHT.Common.Pairing.Tree
