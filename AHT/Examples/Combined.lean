import AHT.Examples.PermutationModel

/-! A single structural class witnesses the lower-bound primitives and
the upper-bound entropy inequality on the cube. -/

open MeasureTheory AHT.LowerBound AHT.Power
noncomputable section
namespace AHT.Examples.Domain
open Bump FourierSpace Spectrum

variable {m n r : ℕ} {X : Set (ProductPoint m n)} {p R q : ℝ}
    {hp : ((m+n:ℕ):ℝ) < 2*p} {P : (ProductPoint m n → ℝ) → Prop}

def Combined (X : Set (ProductPoint m n)) (hp : ((m+n:ℕ):ℝ) < 2*p) (R : ℝ)
    (P : (ProductPoint m n → ℝ) → Prop) (r : ℕ) (q : ℝ) : Prop :=
  ∃ (D : StructuralDomain X) (H : Ball X (flatten m n) hp R) (b : ℝ)
    (Z : StructuralData D H.classes (observation X hp) b 1),
    (∀ ψ, ψ ∈ H.classes.restricted ↔ ψ ∈ H.classes.full ∧ P ψ.val) ∧
    Z.radius = R ∧ Nonempty (LocalNull Z p r) ∧
    (∀ x, Z.h.val x + 1 ≤ FourierSpace.bound hp R) ∧
    ∃ A : ℝ, 0 ≤ A ∧ entropy (family H) A q

theorem combine (h : Model X hp R P r)
    (he : ∀ H : Ball X (flatten m n) hp R, (∀ ψ ∈ H.classes.restricted, P ψ.val) →
      ∃ A : ℝ, 0 ≤ A ∧ entropy (family H) A q) : Combined X hp R P r q := by
  obtain ⟨D,H,b,Z,hm,hr,hl⟩ := h
  exact ⟨D,H,b,Z,hm,hr,hl,H.margin Z.h (H.classes.subset Z.restricted),
    he H (fun ψ hψ => ((hm ψ).mp hψ).2)⟩

theorem cube_facts (hX : isCube X) :
    MeasurableSet X ∧ (interior X).Nonempty ∧ Bornology.IsBounded X := by
  have he : X = Metric.closedBall 0 1 := by
    ext x
    rw [hX,Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,
      pi_norm_le_iff_of_nonneg zero_le_one,pi_norm_le_iff_of_nonneg zero_le_one]
    simp only [Real.norm_eq_abs]
    constructor
    · intro h
      exact ⟨fun i => by simpa only [left] using h (i.castAdd n),
        fun i => by simpa only [right] using h (i.natAdd m)⟩
    rintro ⟨h1,h2⟩ i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    cases j with
    | inl j => simpa [left] using h1 j
    | inr j => simpa [right] using h2 j
  rw [he]
  exact ⟨Metric.isClosed_closedBall.measurableSet,
    (Metric.nonempty_ball.mpr zero_lt_one).mono Metric.ball_subset_interior_closedBall,
    Metric.isBounded_closedBall⟩

theorem additive_combined (hNP : NicklPoetscher) (hX : isCube X) (hm : 0 < m) (hn : 0 < n)
    (hp : ((m+n:ℕ):ℝ) < 2*p) (hR : 0 < R) {I : Type*} [Fintype I]
    {s : I → Finset (Fin (m+n))} (hs : ∀ i, s i ≠ Finset.univ)
    (ht : ∃ i, s i = firstBlock m n) (hk : ∀ i, (s i).card ≤ m) :
    Combined X hp R (additive X s) 0 (m/p) := by
  obtain ⟨h1,h2,h3⟩ := cube_facts hX
  exact combine (additive_model hm hn h1 h2 h3 hp hR hs ht)
    (fun _ => additive_upper hNP hX hR.le hm hk)

theorem partial_combined (hNP : NicklPoetscher) (hX : isCube X) (hm : 0 < m) (hn : 0 < n)
    (hp : ((m+n:ℕ):ℝ) < 2*p) (hR : 0 < R) :
    Combined X hp R (partialLinear X) 0 (m/p) := by
  obtain ⟨h1,h2,h3⟩ := cube_facts hX
  exact combine (partial_model hm hn h1 h2 h3 hp hR) (fun _ => partial_upper hNP hX hR.le hm)

theorem single_combined {X : Set (ProductPoint 1 n)} (hNP : NicklPoetscher) (hX : isCube X)
    (hn : 0 < n) (hp : ((1+n:ℕ):ℝ) < 2*p) (hR : 0 < R) :
    Combined X hp R (singleIndex X) 0 (1/p) := by
  obtain ⟨h1,h2,h3⟩ := cube_facts hX
  exact combine (single_model hn h1 h2 h3 hp hR)
    (fun _ => single_upper hNP hX hR.le (by omega))

end AHT.Examples.Domain
