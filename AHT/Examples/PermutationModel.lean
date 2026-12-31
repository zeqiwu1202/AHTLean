import AHT.Examples.Models
import AHT.Examples.PermutationBall

/-! Choice of the separating region for an arbitrary nontrivial subgroup
of permutations preserving the support. -/

open MeasureTheory Metric AHT.LowerBound
noncomputable section
namespace AHT.Examples.Domain
open Bump Box Shape Additive Geometry

variable {m : ℕ} {X : Set (ProductPoint m 0)} {p R : ℝ}

theorem distinct_box (hi : (interior X).Nonempty) :
    ∃ J : Fin m → Set ℝ, IsOpen (rectangle J) ∧ (rectangle J).Nonempty ∧
      (∀ i j, i ≠ j → Disjoint (J i) (J j)) ∧ flatten m 0 ⁻¹' rectangle J ⊆ X := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨a,ha,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨c,r,hr,hs,hd⟩ := disjoint_coordinates
    (a := fun i => x.1 i - a) (b := fun i => x.1 i + a) (fun _ => by linarith)
  let J := fun i => ball (c i) (r i)
  refine ⟨J,isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_ball),
    ⟨c,Set.mem_univ_pi.mpr fun i => mem_ball_self (hr i)⟩,
    fun i j hij => (hd i j hij).mono ball_subset_closedBall ball_subset_closedBall,?_⟩
  intro y hy
  apply h
  apply (flatten m 0).injective.mem_set_image.mp
  rw [flat_ball x ha]
  apply Set.mem_univ_pi.mpr
  intro i
  have ht := hs i (ball_subset_closedBall (Set.mem_univ_pi.mp (show flatten m 0 y ∈ rectangle J
    from hy) i))
  rw [flat_zero,flat_zero,mem_ball,Real.dist_eq,abs_lt]
  rw [flat_zero] at ht
  obtain ⟨h1,h2⟩ := ht
  constructor <;> linarith

theorem permutation_model (hm : 0 < m) (hX : MeasurableSet X)
    (hi : (interior X).Nonempty) (hb : Bornology.IsBounded X)
    (hp : ((m+0:ℕ):ℝ) < 2*p) (hR : 0 < R)
    {G : Subgroup (Equiv.Perm (Fin m))} (hn : ∃ a : G, a.val ≠ 1)
    (hinv : ∀ b : G, ∀ x ∈ X, (reindex b.val x.1,0) ∈ X) :
    Model X hp R (symmetric X G) 0 := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨J,ho,hne,hd,hsub⟩ := distinct_box hi
  let Q := flatten m 0 ⁻¹' rectangle J
  have hQ : IsOpen Q := ho.preimage (linear m 0).continuous
  have hn' : (interior Q).Nonempty := by
    rw [hQ.interior_eq]
    exact hne.preimage (flatten m 0).surjective
  obtain ⟨D,_,z,r,_,_,_,hag,hr,he⟩ := choose hm hn' (hb.subset hsub)
  let S := flatten m 0 '' D.G
  have hs : S ⊆ rectangle J := by
    rintro _ ⟨x,hx,rfl⟩
    exact D.geo hx
  have hS : S.Nonempty := by
    unfold S
    rw [he]
    exact (nonempty_ball.mpr hr).image _
  have hu : D.U ⊆ rectangle J := by
    intro x hx
    obtain ⟨y,hy⟩ := D.nonemptyV
    have hh : flatten m 0 (x,y) ∈ rectangle J := D.sub ⟨hx,hy⟩
    rwa [flat_zero] at hh
  have hdis : Disjoint S D.U := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩
    rw [flat_zero]
    exact hag x hx
  let T := S ∪ reindex a.val '' S
  let B := flatten m 0 ⁻¹' T
  have hB : B ⊆ X := by
    intro y hy
    rcases (show flatten m 0 y ∈ T from hy) with h|h
    · exact hsub (D.geo ((flatten m 0).injective.mem_set_image.mp h))
    obtain ⟨_,⟨x,hx,rfl⟩,he⟩ := h
    have hy' : (reindex a.val x.1,0) = y := by
      rw [flat_zero,flat_zero] at he
      exact Prod.ext he (Subsingleton.elim _ _)
    rw [← hy']
    exact hinv a x (hsub (D.geo hx))
  have hopen : IsOpen S := flatten_open m 0 _ D.openG
  have hBo : IsOpen B := (hopen.union ((permute a.val).isOpenMap _ hopen)).preimage
    (linear m 0).continuous
  have ha' : Disjoint (D.U ×ˢ D.V) B := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have hx'' : x.1 ∈ T := by
      change flatten m 0 x ∈ T at hx'
      rwa [flat_zero] at hx'
    rcases hx'' with h|h
    · exact Set.disjoint_left.mp hdis h hx.1
    exact Set.disjoint_left.mp (disjoint_reindex ha (Set.Subset.refl (rectangle J)) hd)
      (hu hx.1) (Set.image_mono hs h)
  let D' : StructuralDomain X := ⟨hm,positive hb hi,D.U,D.V,B,D.openU,D.openV,hBo,
    D.nonemptyU,D.nonemptyV,D.volumeV,D.sub.trans hsub,hB,ha'⟩
  have ht : flatten m 0 '' D'.G = T := Set.image_preimage_eq T (flatten m 0).surjective
  exact from_zero (permutation_ball (D := D') hX hp hR ha hopen hS hs hd hu hdis ht hinv)

end AHT.Examples.Domain
