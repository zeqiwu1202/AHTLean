import AHT.Common.Minimax
import AHT.Common.Support.FixedMarginals
import AHT.Raw.MixedPenalty
import AHT.Raw.Universal

/-!
# Adaptive hypothesis testing

Theorem 3.1 gives the minimax lower bound. Theorem 3.2 gives size, power
and risk bounds for the adaptive test. Proposition A.1 puts the two
bounds on a common class of laws. Proposition C.1 allows a penalty and
an optimization error of order 1/n in the restricted fit.
-/

noncomputable section
open Filter MeasureTheory Topology
namespace AHT

section LowerBound
open LowerBound LowerBound.Bump LowerBound.FourierSpace

variable {m n d r : ℕ} {X : Set (ProductPoint m n)} {W : Set (Point d)}
    {R cD δ₀ u w s τ M f α : ℝ}
    {D : StructuralDomain X}
    {hp : ((m+n:ℕ):ℝ) < 2*((m+n:ℕ)*u)}
    {H : Ball X (flatten m n) hp R}

variable (Z : Primitives D H cD δ₀) (I : Instruments W)
    (ht : τ ∈ Set.Ioo (0:ℝ) 1)
    (hu : 1/2 < u) (huw : u ≤ w)
    (hf : 0 < f) (hM : 0 < M)
    {P : Measure (ProductPoint m n) → Measure (Point d) → Prop}
    (hP : P (Uniform.law volume X) (Uniform.law volume W))

include Z hf hM hP

/-- Theorem 3.1, finite smoothness. The predicate on the two marginals
may be any restriction satisfied by the uniform laws on X and W. -/
theorem theorem31_finite (L : Local Z (m*s) r) (hr : (r:ℝ) ≤ m*s)
    (moments : CaiLow) (hα : α ∈ Set.Ioo (0:ℝ) 1) :
    ∃ c > (0:ℝ), α < liminf (fun k =>
      (marginalProblem H I ht (hu.trans_le huw) f M P).minimax k (c * lowerRate s w k)) atTop :=
  marginal_minimax_finite Z I ht hu huw hf hM hP L hr moments hα.2

/-- Theorem 3.1, infinite smoothness. The dense experiment gives the lower bound. -/
theorem theorem31_infinite (hα : α ∈ Set.Ioo (0:ℝ) 1) :
    ∃ c > (0:ℝ), α < liminf (fun k =>
      (marginalProblem H I ht (hu.trans_le huw) f M P).minimax k (c * denseRate w k)) atTop :=
  marginal_minimax_infinite Z I ht hu huw hf hM hP hα.2

end LowerBound

section AdaptiveTest
open Raw RES NPQIV
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
  {U : Raw.System S X W} {g : Grams U D law} {H : Classes I} {T : ℕ → Set I}
  {s : Smoothness} {α C : ℝ}

/-- The three displayed probability claims of Theorem 3.2.
The extra element 1 is neutral whenever the alternatives are nonempty.
The comparison quantity is a single constant shared by power and risk. -/
def paperConclusion (D : Design I X W Z) (H : Classes I) (law : P → ProbabilityMeasure Z)
    (s : Smoothness) (A : Rule S D) (α : ℝ) : Prop :=
  let reject := fun (n : ℕ) (p : P) =>
    (Empirical.iid (law p : Measure Z) n).real (A.rejection α n)
  let accept := fun (n : ℕ) (p : P) =>
    (Empirical.iid (law p : Measure Z) n).real (A.rejection α n)ᶜ
  let P₀ := {p : P | ∃ f ∈ H.restricted, D.moment (law p : Measure Z) f = 0}
  let P₁ := fun δ : ℝ => {p : P | ∀ f ∈ H.restricted, δ ≤ ‖D.moment (law p : Measure Z) f‖}
  (limsup (fun n => sSup (reject n '' P₀)) atTop ≤ α) ∧
    ∃ M : ℝ, 0 < M ∧
      Tendsto (fun n => sInf (insert 1 (reject n '' P₁ (M * s.δ n)))) atTop (𝓝 1) ∧
      limsup (fun n => sSup (reject n '' P₀) + sSup (accept n '' P₁ (M * s.δ n))) atTop ≤ α

theorem probability_translation {A : Rule S D} (hm : A.IsTest α) :
    paperConclusion D H law s A α ↔ Guarantees D H law s hm := by
  let E := Power.experiment D H law
  have h₀ : {p : P | ∃ f ∈ H.restricted, D.moment (law p : Measure Z) f = 0} = E.null := by
    ext p
    change (∃ f ∈ H.restricted, D.moment (law p : Measure Z) f = 0) ↔
      (H.identified (D.moment (law p : Measure Z)) ∩ H.restricted).Nonempty
    exact ⟨fun ⟨f,hf,he⟩ => ⟨f,⟨H.subset hf,he⟩,hf⟩, fun ⟨f,hf,hr⟩ => ⟨f,hr,hf.2⟩⟩
  have h₁ (δ : ℝ) :
      {p : P | ∀ f ∈ H.restricted, δ ≤ ‖D.moment (law p : Measure Z) f‖} = E.alternative δ := by
    ext p
    exact (H.le_separation_iff (D.moment (law p : Measure Z))).symm
  have hr (n : ℕ) (p : P) : (Empirical.iid (law p : Measure Z) n).real (A.rejection α n) =
      (A.test hm n).mean (E.sample p n) :=
    (Test.mean_event (E.sample p n) _ (hm n)).symm
  have ha (n : ℕ) (p : P) : (Empirical.iid (law p : Measure Z) n).real (A.rejection α n)ᶜ =
      1 - (A.test hm n).mean (E.sample p n) := by
    rw [probReal_compl_eq_one_sub (hm n),hr]
  unfold paperConclusion
  simp only [h₀,h₁,hr,ha]
  exact ⟨fun h => ⟨A.binary hm,s.tends_zero,h⟩, fun h => h.2.2⟩

/-- Theorem 3.2 for any measurable test built from exact restricted fits
at the selected dimensions. -/
theorem theorem32 [Nonempty X] (p : Published X W Z) (a : Raw.Geometry g)
    (h : Conditions a.data H T s) (hs : Size.Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) (Q : U.Selection D)
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I} (hm : (U.rule Q fit).IsTest α)
    (hf : ∀ᶠ n in Filter.atTop, ∀ z, ∀ i ∈ S.slots n ((U.rule Q fit).singular n z),
      fit n i z ∈ restricted S T n i ∧ ∀ f ∈ restricted S T n i,
      (U.rule Q fit).objective i z (fit n i z) ≤ (U.rule Q fit).objective i z f) :
    paperConclusion D H law s (U.rule Q fit) α :=
  (probability_translation hm).mpr (conditional_moment_power_any p a h hs ha ha' Q hm hf)

/-- Theorem 3.2 with a measurable choice of test and exact restricted fits. -/
theorem theorem32_exists [Nonempty X] (p : Published X W Z) (a : Raw.Geometry g)
    (h : Conditions a.data H T s) (hs : Size.Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) :
    ∃ (Q : U.Selection D) (fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I),
      (∀ n i z, fit n i z ∈ restricted S T n i) ∧
      (∀ n i z, ∀ f ∈ restricted S T n i,
        (U.rule Q fit).objective i z (fit n i z) ≤ (U.rule Q fit).objective i z f) ∧
      (U.rule Q fit).IsTest α ∧ paperConclusion D H law s (U.rule Q fit) α := by
  obtain ⟨fit,hf,hmin,hm,hg⟩ := Raw.conditional_moment_power p a h hs ha ha'
  exact ⟨U.choose D, fit, hf, hmin, hm, (probability_translation hm).mpr hg⟩

end AdaptiveTest

section CommonClass
open LowerBound LowerBound.Bump LowerBound.FourierSpace
open Common Common.BRS Common.Spline Common.Support

variable {κ θ m n d : ℕ} [NeZero κ] [NeZero θ] {X : Set (ProductPoint m n)} {W : Set (Point d)}
    {R cD δ₀ u τ f L C C₁ η : ℝ} {hp : ((m+n:ℕ):ℝ) < 2*((m+n:ℕ)*u)}
    {D : StructuralDomain X} {H : Ball X (flatten m n) hp R}
    {ht : τ ∈ Set.Ioo (0:ℝ) 1} {s : AHT.Smoothness}
    {T : ℕ → Set (Candidates (ProductPoint m n) (bound hp R))}
    {O : Order κ (m+n)} {P : Order θ d}
variable (I : Instruments W) (Z : Primitives D H cD δ₀)
    (hu : 1/2 < u) (huw : u ≤ s.w) (hf : 0 < f) (hL : 0 < L)
    (hc : 0 ≤ C₁) (he : Empirical.sieveEntropy
      (design d (ProductPoint m n) (bound hp R) ht) H.classes.restricted C₁ s.q)
    (hs : ∀ j, 1 ≤ j → T j ⊆ H.classes.restricted)
    (hm : ∀ j, 1 ≤ j → Power.PointwiseMeasurable
      ((design d (ProductPoint m n) (bound hp R) ht).score '' T j))
    (fit : SieveFit (Uniform.law volume X) H.classes T C) (hη : 0 ≤ η)
    (locality : 0 < η →
      ∃ r : ℕ, (r:ℝ) ≤ m*(1/η) ∧ Nonempty (Local Z (m*(1/η)) r))
    (moments : 0 < η → CaiLow)
    (hspline : @Approximation.Sande θ d _ ⟨I.dimension.ne'⟩)
    (hext : Approximation.Rychkov (order I.dimension (hu.trans_le huw)))

include hf hL hc he hs hm fit hη locality moments hspline hext

/-- Proposition A.1. The sieve bases are fixed before choosing the degree
of ill-posedness. The inverse smoothness index η may differ from s.q. -/
theorem propositionA1 :
    ∃ (F : Frame W) (J : Coordinates D), ∃ N U : ℝ,
    ∃ Y : Representatives (brs O) N, ∃ G : Representatives (brs P) U,
      Columns Y ∧ Columns G ∧
        ConclusionAt η F H ht T (hu.trans_le huw) f L C (Y.basis J.chart.toIso) (G.basis F.chart.toIso) :=
  minimax_common_class_indices I Z hu huw hf hL hc he hs hm fit hη locality moments hspline hext

/-- Proposition A.1 on rectangles, with the prescribed spline orders. -/
theorem propositionA1_rectangles {A : Box (m+n)} {B : Box d}
    (hx : Rectangular X (flatten m n) A) (hy : Rectangular W (idPoint d) B) :
    ∃ (F : Frame W) (x : ∀ j, ProductPoint m n → Coords j) (b : ∀ j, Point d → Coords j),
      (∀ j (i : Fin j), ∀ z ∈ X, x j z i = column O i (A.change (Box.unit _) (flatten m n z))) ∧
      (∀ j (i : Fin j), ∀ z ∈ W, b j z i = column P i (B.change (Box.unit _) z)) ∧
      ConclusionAt η F H ht T (hu.trans_le huw) f L C x b :=
  minimax_rectangles_indices I Z hu huw hf hL hc he hs hm fit hη locality moments hspline hext hx hy

end CommonClass

section RegularizedFit
open Raw Regularization RES NPQIV Size
open scoped ENNReal

variable {P I W Z : Type} [MeasurableSpace W] [MeasurableSpace Z]
  {d : ℕ} {S : Scan P} {D : Design I (Fin d → ℝ) W Z} {law : P → ProbabilityMeasure Z}
  {U : System S (Fin d → ℝ) W} {g : Grams U D law} {H : Classes I} {T : ℕ → Set I}
  {s : Smoothness} {α A C : ℝ} {discrete : Finset (Fin d)} {X : Set (Fin d → ℝ)}

/-- Proposition C.1. A single tolerance C/n applies to all selected pairs
and all competitors in the restricted sieve. -/
theorem propositionC1 (p : Published (Fin d → ℝ) W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Comparator.Sieves D (underNull D H law) T A)
    (ha : 0 < α) (ha' : α < 1) (Q : U.Selection D)
    (hvol : 0 < mixedVolume discrete X) (hfin : mixedVolume discrete X < ∞)
    {lam : ℕ → ℝ} (hlam : ∀ n > 0, 0 ≤ lam n)
    (hrate : lam =O[atTop] (fun n : ℕ => (1 : ℝ) / n))
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I}
    (hm : (U.rule Q fit).MeasurableSelectedValues) (hC : 0 < C)
    (hf : ∀ n > 0, ∀ z, ∀ i ∈ S.slots n ((U.rule Q fit).singular n z),
      fit n i z ∈ restricted S T n i ∧
      (∀ φ ∈ restricted S T n i,
        (U.rule Q fit).objective i z (fit n i z) +
          lam n * mixedPenalty discrete X D z (fit n i z) ≤
        (U.rule Q fit).objective i z φ +
          lam n * mixedPenalty discrete X D z φ + C/n)) :
    (U.rule Q fit).IsTest α ∧ paperConclusion D H law s (U.rule Q fit) α := by
  obtain ⟨ht, hg⟩ := mixed_volume_selected p a h hs ha ha' Q hvol hfin hlam hrate hm hC hf
  exact ⟨ht, (probability_translation ht).mpr hg⟩

end RegularizedFit
end AHT
