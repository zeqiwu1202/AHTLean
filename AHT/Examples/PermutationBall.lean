import AHT.Examples.ZeroBall
import AHT.Examples.PermutationFourier
import AHT.Examples.Permutation

/-! The permutation-invariant submodel for a finite subgroup of coordinate
permutations. The local lift is obtained by summing ambient extensions. -/

open MeasureTheory Finset AHT.LowerBound
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Domain
open Bump Geometry Additive

variable {m : ℕ} {X : Set (ProductPoint m 0)} {D : StructuralDomain X}
    {p R : ℝ} {J : Fin m → Set ℝ} {S : Set (Point m)}

abbrev action (G : Subgroup (Equiv.Perm (Fin m))) : MulAction G (Point m) where
  smul a x := reindex a.val x
  one_smul x := by
    change reindex (1 : Equiv.Perm (Fin m)) x = _
    funext i
    rw [reindex_at]
    rfl
  mul_smul a b x := by
    change reindex (a.val * b.val) x = reindex a.val (reindex b.val x)
    funext i
    rw [reindex_at,reindex_at,reindex_at]
    rfl

def symmetric (X : Set (ProductPoint m 0)) (G : Subgroup (Equiv.Perm (Fin m)))
    (φ : ProductPoint m 0 → ℝ) : Prop :=
  ∀ a : G, ∀ x ∈ X, φ (reindex a.val x.1,0) = φ x

theorem unflat (x : Point m) : (flatten m 0).symm x = (x,0) := by
  apply (flatten m 0).injective
  rw [MeasurableEquiv.apply_symm_apply,flat_zero]

variable {G : Subgroup (Equiv.Perm (Fin m))} {a : G}

theorem symmetric_separates (hX : MeasurableSet X)
    (ha : a.val ≠ 1) (ho : IsOpen S) (hne : S.Nonempty)
    (hs : S ⊆ rectangle J) (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j))
    (hG : flatten m 0 '' D.G = S ∪ reindex a.val '' S) : separates D (symmetric X G) := by
  intro B K φ hz hB hr
  obtain ⟨F,hh,hv,hc,ht,hg⟩ := Geometry.permutation (flat_uniform D hX)
    (show (1/2:ℝ) ∈ Set.Ioo 0 1 from ⟨by norm_num,by norm_num⟩) hB
    (flatCandidate φ) (flatClasses K) (by simp [flatCandidate,hz]) ha ho hne hs hd hG (by
      rintro _ ⟨ψ,hψ,rfl⟩ x hx
      have hx' : (x,0) ∈ X := by
        have hx' : x ∈ flatten m 0 '' D.G := hG.symm ▸ Set.mem_union_left _ hx
        obtain ⟨z,hz',rfl⟩ := hx'
        rw [flat_zero,show ((z.1,0) : ProductPoint m 0) = z from
          Prod.ext rfl (Subsingleton.elim _ _)]
        exact D.geo hz'
      simpa only [flatCandidate,Function.comp_apply,unflat] using hr ψ hψ a _ hx')
  exact ⟨1,pullback hX hh hv hc ht hg⟩

theorem permuted_lift (hp : ((m+0:ℕ):ℝ) < 2*p) (hm : 0 < m)
    {g : Point m → ℝ} (hd : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (a : Equiv.Perm (Fin m)) :
    ∃ e : Sobolev X hp, ‖e‖ ≤ fourierNorm p g ∧
      ∀ x ∈ X, observation X hp e x = g (reindex a x.1) := by
  have h1 : ContDiff ℝ ∞ (g ∘ reindex a) := hd.comp (permute a).contDiff
  have h2 : HasCompactSupport (g ∘ reindex a) := hc.comp_homeomorph (permute a).toHomeomorph
  obtain ⟨e,he,hy⟩ := reduced (restricts (X := X) hp hm) h1 h2
  refine ⟨e,he.trans_eq (permute_norm a g p),?_⟩
  intro x hx
  rw [hy,Set.indicator_of_mem hx]
  rfl

set_option maxHeartbeats 600000 in
theorem permutation_ball (hX : MeasurableSet X) (hp : ((m+0:ℕ):ℝ) < 2*p) (hR : 0 < R)
    (ha : a.val ≠ 1) (ho : IsOpen S) (hne : S.Nonempty) (hs : S ⊆ rectangle J)
    (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j)) (hu : D.U ⊆ rectangle J)
    (hdis : Disjoint S D.U) (hG : flatten m 0 '' D.G = S ∪ reindex a.val '' S)
    (hm : ∀ b : G, ∀ x ∈ X, (reindex b.val x.1,0) ∈ X) :
    realizes D hp R (symmetric X G) := by
  classical
  letI : MulAction G (Point m) := action G
  apply zero_ball hX hp hR (fun _ _ _ => rfl) (symmetric_separates hX ha ho hne hs hd hG)
  have hsep : ∀ b c : G, b ≠ c → Disjoint ((b • ·) '' rectangle J) ((c • ·) '' rectangle J) := by
    intro b c hbc
    refine Permutation.disjoint_images (Q := rectangle J) (r := fun b : G => (b.val.symm : Fin m → Fin m))
      (coord := fun (x : Point m) i => x i) ?_ ?_ hd (fun _ hx => Set.mem_univ_pi.mp hx) hbc
    · intro b c he
      apply Subtype.ext
      have hs : b.val.symm = c.val.symm := Equiv.ext (congrFun he)
      simpa using congrArg Equiv.symm hs
    exact fun b x i => reindex_at b.val x i
  refine ⟨Fintype.card G,by positivity,?_⟩
  intro g hg hc ht
  obtain ⟨hin,hU,hD⟩ := Permutation.localized hsep hu hs hdis a
    (g := g) (fun x hx => image_eq_zero_of_notMem_tsupport (mt (@ht x) hx))
  choose e he hy using fun b : G =>
    permuted_lift (X := X) hp D.dimension hg hc (b⁻¹).val
  have heval (x : ProductPoint m 0) (hx : x ∈ X) :
      observation X hp (∑ b, e b) x = symmetrize G g x.1 := by
    rw [map_sum,Finset.sum_apply,symmetrize]
    exact sum_congr rfl fun b _ => hy b x hx
  refine ⟨∑ b, e b,?_,?_,?_,?_⟩
  · apply (norm_sum_le _ _).trans
    exact (sum_le_sum (fun b _ => he b)).trans_eq (by simp)
  · intro x hx
    exact (heval x (D.sub hx)).trans (hU x.1 hx.1)
  · intro x hx
    rw [heval x (D.geo hx)]
    apply hD
    have h : flatten m 0 x ∈ S ∪ reindex a.val '' S := hG ▸ Set.mem_image_of_mem _ hx
    rwa [flat_zero] at h
  intro b x hx
  rw [heval _ (hm b x hx),heval x hx]
  exact hin b x.1

end AHT.Examples.Domain
