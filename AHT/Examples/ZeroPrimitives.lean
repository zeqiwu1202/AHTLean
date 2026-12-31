import AHT.Examples.OtherGeometry
import AHT.Examples.Lift

/-! # Common zero-baseline construction for the four remaining examples -/

open MeasureTheory AHT.LowerBound Finset
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Zero
open Bump Additive

variable {m n : ℕ} {U : Set (Point m)} {μ : Measure (Point n)}
  {Q : Rectangle μ U} {D : Set (Point n)} {B τ : ℝ}
  {K : Classes (Candidates (Point n) B)}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : E →ₗ[ℝ] Point n → ℝ} {size : (Point m → ℝ) → ℝ}

/-- Maintained ball, smooth realization, and coordinate restriction. -/
structure Space (Q : Rectangle μ U) (K : Classes (Candidates (Point n) B))
    (A : E →ₗ[ℝ] Point n → ℝ) (size : (Point m → ℝ) → ℝ) where
  R : ℝ
  pos : 0 < R
  ball : ∀ e : E, ‖e‖ ≤ R → ∃ φ ∈ K.full, A e = φ.val
  test : ∀ v : Point n → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
    tsupport v ⊆ Q.geo → ∃ b : E, A b = v
  L : ℝ
  c : 0 < L
  restriction : Lift.Restriction Q A size L

def Primitives (Q : Rectangle μ U) (K : Classes (Candidates (Point n) B))
    (A : E →ₗ[ℝ] Point n → ℝ) (size : (Point m → ℝ) → ℝ) (τ : ℝ) :=
  ∃ (b : ℝ) (H : Baseline Q B τ) (I : Interior H K A),
    H.h.val = 0 ∧ LowerBound.Geometry H K b 1 ∧ Nonempty (LocalExtension I size)

theorem realize (S : Space Q K A size)
    (geo : ∀ φ : Candidates (Point n) B, φ.val = 0 →
      ∃ (b : ℝ) (H : Baseline Q B τ), H.h = φ ∧ ContDiff ℝ ∞ H.v ∧ HasCompactSupport H.v ∧
        tsupport H.v ⊆ Q.geo ∧ LowerBound.Geometry H K b 1)
    (accept : ∀ φ ∈ K.full, φ.val = 0 → φ ∈ K.restricted)
    (localize : ∀ {H : Baseline Q B τ}, H.h.val = 0 → ∀ I : Interior H K A,
      LocalExtension I size) :
    Primitives Q K A size τ := by
  have hz : ‖(0:E)‖ < S.R := by simpa using S.pos
  obtain ⟨φ,hφ,he⟩ := S.ball 0 hz.le
  have he' : φ.val = 0 := he.symm.trans (map_zero A)
  obtain ⟨b,H,hH,hd,hc,hs,hg⟩ := geo φ he'
  obtain ⟨v,hv⟩ := S.test _ hd hc hs
  subst φ
  let I : Interior H K A := ⟨S.R,0,v,he,hv,hz,accept _ hφ he',S.ball⟩
  exact ⟨b,H,I,he',hg,⟨localize he' I⟩⟩

def Coordinate (Q : Rectangle μ U) (K : Classes (Candidates (Point n) B)) :=
  ∀ φ ∈ K.full, ∀ g : Point m → ℝ, φ.val = g ∘ Q.π → φ ∈ K.restricted

theorem coordinate (S : Space Q K A size) (ha : Coordinate Q K)
    (hD : ∀ x ∈ Q.geo, Q.π x ∉ U)
    (geo : ∀ φ : Candidates (Point n) B, φ.val = 0 →
      ∃ (b : ℝ) (H : Baseline Q B τ), H.h = φ ∧ ContDiff ℝ ∞ H.v ∧ HasCompactSupport H.v ∧
        tsupport H.v ⊆ Q.geo ∧ LowerBound.Geometry H K b 1) :
    Primitives Q K A size τ :=
  realize S geo (fun φ hφ he => ha φ hφ 0 he)
    (fun he I => Lift.coordinate I S.c S.restriction he hD ha)

variable {R : Type*} [Fintype R] {J : Fin n → Set ℝ}

theorem additive [Nonempty (Fin n)]
    (S : Space Q K A size) (ha : Coordinate Q K) (hD : ∀ x ∈ Q.geo, Q.π x ∉ U)
    (h : Geometry.UniformDomain Q volume D) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hB : 0 < B) (hJ : Q.geo = rectangle J)
    (ho : ∀ i, IsOpen (J i)) (hne : ∀ i, (J i).Nonempty) (hf : ∀ i, 0 < volume.real (J i))
    (hK : ∀ φ ∈ K.restricted, ∃ (a : ℝ) (f : R → Point n → ℝ) (s : R → Finset (Fin n)),
      (∀ k, Depends (f k) (s k)) ∧ (∀ k, s k ≠ univ) ∧
      ∀ x ∈ Q.geo, φ.val x = sumBlocks a f x) :
    Primitives Q K A size τ := by
  apply coordinate S ha hD
  intro φ he
  exact Geometry.additive h hτ hB φ K (fun x _ => congrFun he x) hJ ho hne hf hK

theorem partially_linear [Nonempty (Fin n)]
    (S : Space Q K A size) (ha : Coordinate Q K) (hD : ∀ x ∈ Q.geo, Q.π x ∉ U)
    (h : Geometry.UniformDomain Q volume D) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hB : 0 < B) (hJ : Q.geo = rectangle J)
    (ho : ∀ i, IsOpen (J i)) (hne : ∀ i, (J i).Nonempty) (hf : ∀ i, 0 < volume.real (J i))
    {T : Finset (Fin n)} (hs : T.Nonempty) (hn : T ≠ univ) (j : R → Fin n)
    (hK : ∀ φ ∈ K.restricted, ∃ (f : Point n → ℝ) (b : R → ℝ), Depends f T ∧
      ∀ x ∈ Q.geo, φ.val x = f x + ∑ k, b k * x (j k)) :
    Primitives Q K A size τ := by
  apply coordinate S ha hD
  intro φ he
  exact Geometry.partially_linear h hτ hB φ K (fun x _ => congrFun he x)
    hJ ho hne hf hs hn j hK

theorem single_index (S : Space Q K A size) (ha : Coordinate Q K)
    (hD : ∀ x ∈ Q.geo, Q.π x ∉ U)
    (h : Geometry.UniformDomain Q volume D) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hB : 0 < B) (hd : 2 ≤ n) {r : ℝ} {c : Point n} (hr : 0 < r)
    (hS : Metric.ball c (4*r) ⊆ Q.geo)
    (hv : ∀ φ ∈ K.restricted, ∃ (β : Point n →ₗ[ℝ] ℝ) (g : ℝ → ℝ),
      ∀ x ∈ Q.geo, φ.val x = g (β x)) :
    Primitives Q K A size τ := by
  apply coordinate S ha hD
  intro φ he
  exact ⟨1,Geometry.single_index h hτ hB φ K (fun x _ => congrFun he x)
    (by simpa only [Point,Module.finrank_pi,Fintype.card_fin] using hd) hr hS hv⟩

theorem permutation {G : Type*} [Group G] [Fintype G] [MulAction G (Point n)]
    (S : Space Q K A size) (h : Geometry.UniformDomain Q volume D)
    (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (hB : 0 < B) {a : Equiv.Perm (Fin n)} (ha : a ≠ 1)
    {T : Set (Point n)} (ho : IsOpen T) (hne : T.Nonempty)
    (hs : T ⊆ rectangle J) (hd : ∀ i j, i ≠ j → Disjoint (J i) (J j))
    (hu : Q.geo = T ∪ Geometry.reindex a '' T)
    (hK : ∀ φ ∈ K.restricted, ∀ x ∈ T, φ.val (Geometry.reindex a x) = φ.val x)
    {F : Set (Point n)} (hU : ∀ x ∉ F, Q.π x ∉ U) (hF : Q.region ⊆ F)
    (hdis : ∀ a : G, a ≠ 1 → Disjoint F ((a • ·) '' F))
    (hD : ∀ a : G, Disjoint Q.geo ((a • ·) '' F))
    (hact : ∀ e : E, ∀ a : G, ∃ e' : E, (∀ x, A e' x = A e (a⁻¹ • x)) ∧ ‖e'‖ = ‖e‖)
    (hk : ∀ φ ∈ K.full, (∀ a : G, ∀ x, φ.val (a • x) = φ.val x) → φ ∈ K.restricted) :
    Primitives Q K A size τ := by
  apply realize S
  · intro φ he
    exact ⟨1,Geometry.permutation h hτ hB φ K (fun x _ => congrFun he x) ha ho hne hs hd hu hK⟩
  · intro φ hφ he
    exact hk φ hφ (by rw [he]; exact fun _ _ => rfl)
  intro H hh I
  exact Lift.permutation I S.c S.restriction hh hU hF hdis hD hact hk

end AHT.Examples.Zero
