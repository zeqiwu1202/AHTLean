import AHT.Examples.AdditiveGeometry
import AHT.Examples.AdditiveAverage

/-! # Partial linearity and permutation symmetry in the lower-bound interface -/

open MeasureTheory Finset AHT.LowerBound
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Geometry
open Bump Additive

variable {m n : ℕ} {U : Set (Point m)} {μ : Measure (Point n)}
  {Q : Rectangle μ U} {D : Set (Point n)} {B τ : ℝ}
  {R : Type*} [Fintype R] {J : Fin n → Set ℝ}

theorem partially_linear [Nonempty (Fin n)]
    (h : UniformDomain Q volume D) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hB : 0 < B) (h₀ : Candidates (Point n) B) (K : Classes (Candidates (Point n) B))
    (hz : ∀ x ∈ Q.geo, h₀.val x = 0) (hJ : Q.geo = rectangle J)
    (ho : ∀ i, IsOpen (J i)) (hne : ∀ i, (J i).Nonempty) (hf : ∀ i, 0 < volume.real (J i))
    {S : Finset (Fin n)} (hs : S.Nonempty) (hn : S ≠ univ) (j : R → Fin n)
    (hK : ∀ φ ∈ K.restricted, ∃ (f : Point n → ℝ) (b : R → ℝ), Depends f S ∧
      ∀ x ∈ Q.geo, φ.val x = f x + ∑ k, b k * x (j k)) :
    ∃ (c : ℝ) (H : Baseline Q B τ), H.h = h₀ ∧ ContDiff ℝ ∞ H.v ∧ HasCompactSupport H.v ∧
      tsupport H.v ⊆ Q.geo ∧ LowerBound.Geometry H K c 1 := by
  apply blocks (R := Option R) h hτ hB h₀ K hz hJ ho hne hf
  intro φ hφ
  obtain ⟨f,b,hd,he⟩ := hK φ hφ
  let F (i : Option R) := i.elim f (fun k x => b k * x (j k))
  let t (i : Option R) := i.elim S (fun k => {j k})
  refine ⟨0,F,t,?_,.partialLinear S hs hn ?_,?_⟩
  · rintro (_|k)
    · exact hd
    intro x y heq
    exact congrArg (b k * ·) (heq (j k) (mem_singleton_self _))
  · rintro (_|k)
    · exact Or.inl (Subset.refl _)
    by_cases hk : j k ∈ S
    · exact Or.inl (singleton_subset_iff.mpr hk)
    · exact Or.inr (singleton_subset_iff.mpr (mem_compl.mpr hk))
  intro x hx
  simpa [sumBlocks,Fintype.sum_option,F] using he x hx

def reindex (a : Equiv.Perm (Fin n)) : Point n ≃ᵐ Point n :=
  MeasurableEquiv.piCongrLeft (fun _ => ℝ) a

theorem disjoint_reindex {a : Equiv.Perm (Fin n)} (ha : a ≠ 1)
    {S : Set (Point n)} (hs : S ⊆ rectangle J)
    (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j)) :
    Disjoint S (reindex a '' S) := by
  rw [Set.disjoint_left]
  rintro _ hS ⟨x,hx,rfl⟩
  apply ha
  apply Equiv.ext
  intro i
  change a i = i
  by_contra hi
  have he : reindex a x (a i) = x i := MeasurableEquiv.piCongrLeft_apply_apply _ _ _
  have hy := Set.mem_univ_pi.mp (hs hS) (a i)
  rw [he] at hy
  exact Set.disjoint_left.mp (hd _ _ hi) hy (Set.mem_univ_pi.mp (hs hx) i)

theorem permutation (h : UniformDomain Q volume D) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hB : 0 < B) (h₀ : Candidates (Point n) B) (K : Classes (Candidates (Point n) B))
    (hz : ∀ x ∈ Q.geo, h₀.val x = 0) {a : Equiv.Perm (Fin n)} (ha : a ≠ 1)
    {S : Set (Point n)} (ho : IsOpen S) (hne : S.Nonempty)
    (hs : S ⊆ rectangle J) (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j))
    (hu : Q.geo = S ∪ reindex a '' S)
    (hK : ∀ φ ∈ K.restricted, ∀ x ∈ S, φ.val (reindex a x) = φ.val x) :
    ∃ H : Baseline Q B τ, H.h = h₀ ∧ ContDiff ℝ ∞ H.v ∧ HasCompactSupport H.v ∧
      tsupport H.v ⊆ Q.geo ∧ LowerBound.Geometry H K 1 1 := by
  refine transport h hτ hB h₀ K hz ho hne (by rw [hu]; exact Set.subset_union_left) ?_
  intro φ hφ
  exact ⟨reindex a,volume_measurePreserving_piCongrLeft (fun _ => ℝ) a,
    (reindex a).measurableEmbedding,by rw [hu]; exact Set.subset_union_right,
    disjoint_reindex ha hs hd,hK φ hφ⟩

end AHT.Examples.Geometry
