import AHT.Examples.ZeroBall

/-! The additive and partially linear submodels of the structural ball.
An additive representation is required only on X. Individual components
may be nonmeasurable on their coordinate spaces. -/

open MeasureTheory Finset AHT.LowerBound
noncomputable section
namespace AHT.Examples.Domain
open Bump Additive

variable {m n : ℕ} {X : Set (ProductPoint m n)} {D : StructuralDomain X}
    {p R : ℝ} {J : Fin (m+n) → Set ℝ} {I : Type*} [Fintype I]

def additive (X : Set (ProductPoint m n)) (s : I → Finset (Fin (m+n)))
    (φ : ProductPoint m n → ℝ) : Prop :=
  ∃ (a : ℝ) (f : I → Point (m+n) → ℝ), (∀ i, Depends (f i) (s i)) ∧
    ∀ x ∈ X, φ x = sumBlocks a f (flatten m n x)

def partialLinear (X : Set (ProductPoint m n)) (φ : ProductPoint m n → ℝ) : Prop :=
  ∃ (g : Point m → ℝ) (β : Point n), ∀ x ∈ X, φ x = g x.1 + ∑ i, β i * x.2 i

def firstBlock (m n : ℕ) : Finset (Fin (m+n)) :=
  univ.image (Fin.castAdd n : Fin m → Fin (m+n))

def initial (m n : ℕ) (x : Point (m+n)) (i : Fin m) := x (i.castAdd n)

theorem initial_flat (x : ProductPoint m n) : initial m n (flatten m n x) = x.1 :=
  funext fun i => left x i

theorem depends_initial (g : Point m → ℝ) :
    Depends (g ∘ initial m n) (firstBlock m n) := by
  intro x y h
  exact congrArg g (funext fun i => h _ (mem_image_of_mem _ (mem_univ i)))

theorem additive_ball (hX : MeasurableSet X) (hb : Bornology.IsBounded X)
    (hn : 0 < n) (hp : ((m+n:ℕ):ℝ) < 2*p) (hR : 0 < R)
    (hG : ∀ x ∈ D.G, x.1 ∉ D.U) (hJ : flatten m n '' D.G = rectangle J)
    (ho : ∀ i, IsOpen (J i)) (hne : ∀ i, (J i).Nonempty) (hf : ∀ i, 0 < volume.real (J i))
    {s : I → Finset (Fin (m+n))} (hs : ∀ i, s i ≠ univ)
    (hi : ∃ i, s i = firstBlock m n) : realizes D hp R (additive X s) := by
  classical
  obtain ⟨i,hi⟩ := hi
  haveI : Nonempty (Fin (m+n)) := ⟨⟨0,by omega⟩⟩
  apply coordinate_ball hX hb hn hp hR hG
  · intro B K φ hz hB hr
    obtain ⟨b,H,hh,hd,hc,ht,hg⟩ := Geometry.additive (R := I) (flat_uniform D hX)
      (show (1/2:ℝ) ∈ Set.Ioo 0 1 from ⟨by norm_num,by norm_num⟩) hB
      (flatCandidate φ) (flatClasses K) (by simp [flatCandidate,hz]) hJ ho hne hf (by
        rintro _ ⟨ψ,hψ,rfl⟩
        obtain ⟨a,f,hf',he⟩ := hr ψ hψ
        refine ⟨a,f,s,hf',hs,?_⟩
        rintro _ ⟨x,hx,rfl⟩
        simpa [flatCandidate] using he x (D.geo hx))
    exact ⟨b,pullback hX hh hd hc ht hg⟩
  intro φ g he
  let f (j : I) := if j = i then g ∘ initial m n else (0 : Point (m+n) → ℝ)
  refine ⟨0,f,?_,?_⟩
  · intro j
    by_cases hj : j = i
    · subst j
      simpa only [f,if_true,hi] using (depends_initial (n := n) g)
    simp only [f,if_neg hj]
    exact fun _ _ _ => rfl
  intro x hx
  rw [he hx,sumBlocks,sum_eq_single i]
  · simp [f,initial_flat]
  · intro j _ hj
    simp [f,hj]
  simp

theorem partial_ball (hX : MeasurableSet X) (hb : Bornology.IsBounded X)
    (hn : 0 < n) (hp : ((m+n:ℕ):ℝ) < 2*p) (hR : 0 < R)
    (hG : ∀ x ∈ D.G, x.1 ∉ D.U) (hJ : flatten m n '' D.G = rectangle J)
    (ho : ∀ i, IsOpen (J i)) (hne : ∀ i, (J i).Nonempty) (hf : ∀ i, 0 < volume.real (J i)) :
    realizes D hp R (partialLinear X) := by
  haveI : Nonempty (Fin (m+n)) := ⟨⟨0,by omega⟩⟩
  apply coordinate_ball hX hb hn hp hR hG
  · intro B K φ hz hB hr
    have hs : (firstBlock m n).Nonempty := by
      let i : Fin m := ⟨0,D.dimension⟩
      exact ⟨_,mem_image_of_mem (Fin.castAdd n) (mem_univ i)⟩
    have hproper : firstBlock m n ≠ univ := by
      intro he
      have hc := card_image_le (s := (univ : Finset (Fin m))) (f := Fin.castAdd n)
      change (firstBlock m n).card ≤ _ at hc
      rw [he,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin] at hc
      omega
    obtain ⟨b,H,hh,hd,hc,ht,hg⟩ := Geometry.partially_linear (flat_uniform D hX)
      (show (1/2:ℝ) ∈ Set.Ioo 0 1 from ⟨by norm_num,by norm_num⟩) hB
      (flatCandidate φ) (flatClasses K) (by simp [flatCandidate,hz]) hJ ho hne hf
      hs hproper (Fin.natAdd m) (by
        rintro _ ⟨ψ,hψ,rfl⟩
        obtain ⟨g,β,he⟩ := hr ψ hψ
        refine ⟨_,β,depends_initial g,?_⟩
        rintro _ ⟨x,hx,rfl⟩
        simpa [flatCandidate,initial_flat,right] using he x (D.geo hx))
    exact ⟨b,pullback hX hh hd hc ht hg⟩
  intro φ g he
  exact ⟨g,0,fun x hx => by simp [he hx]⟩

end AHT.Examples.Domain
