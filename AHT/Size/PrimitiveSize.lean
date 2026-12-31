import AHT.Size.Comparator

/-! # Uniform size from the original deterministic sieve approximation hypothesis -/

open MeasureTheory Real Filter
noncomputable section
namespace AHT.Size.NullData
open Coupling Spectral

variable {ι H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan ι} {μ : ι → Measure Z} [∀ p, IsProbabilityMeasure (μ p)]
  {D : Design H X W Z} {G : RES.Family S μ} (U : NullData D G)
  {T : ℕ → Set H} {C L : ℝ}

/-- Choosing a different analysis comparator does not change the rejection
event, which uses only the fitted residuals. -/
def replace (s : Comparator.Sieves D μ T C) : NullData D G :=
  { U with comparator := Comparator.select S s }

def classes (S : RES.Scan ι) (T : ℕ → Set H) (n i : ℕ) :=
  T (Comparator.dimension S n i)

structure Minimization (T : ℕ → Set H) (L : ℝ) : Prop where
  nonneg : 0 ≤ L
  feasible : ∀ᶠ n in atTop, ∀ p, ∀ i ≤ S.plus n p, ∀ x, U.fit n p i x ∈ classes S T n i
  bad : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ p, (Empirical.iid (μ p) n).real (U.badFit n p) ≤ ε
  compare : ∀ᶠ n in atTop, ∀ p, ∀ i ≤ S.plus n p, ∀ x ∉ U.badFit n p, ∀ h ∈ classes S T n i,
    U.objective n p i x (U.fit n p i x) ≤ U.objective n p i x h + L / n

theorem approximation (s : Comparator.Sieves D μ T C) (h : U.Minimization T L) :
    (U.replace s).Approximation (max (Comparator.scale S C) (√L)) := by
  have hc := s.nonneg
  have hd := Comparator.positive S
  refine (U.replace s).relaxed (by unfold Comparator.scale; positivity) h.nonneg ?_ h.bad ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact Comparator.bound S s hn
  · filter_upwards [h.compare] with n hn
    exact fun p i hi x hx => hn p i hi x hx _ (Comparator.member S s n p i)

def SmoothClass (T : ℕ → Set H) : Prop :=
  D.τ = 1/2 ∨ ∃ (T₀ : Set H) (q F M : ℝ), 0 ≤ q ∧ q ≤ 4/3 ∧ 0 ≤ F ∧ 0 ≤ M ∧
    (∀ p, Nonempty (D.ConditionalDensity (μ p) F)) ∧ Empirical.sieveEntropy D T₀ M q ∧
    (∀ k, 1 ≤ k → T k ⊆ T₀ ∧ Power.PointwiseMeasurable (D.score '' T k)) ∧
    U.Smooth (classes S T) ∧ Process Z q F M

theorem regularity_of_feasible (s : Comparator.Sieves D μ T C)
    (hfit : ∀ᶠ n in atTop, ∀ p, ∀ i ≤ S.plus n p, ∀ x, U.fit n p i x ∈ classes S T n i)
    (hs : U.SmoothClass T) : (U.replace s).Regularity := by
  rcases hs with hτ | ⟨T₀,q,F,M,hq,hq',hf,hm,hden,hent,hmeas,hsm,hproc⟩
  · exact Or.inl hτ
  refine Or.inr ⟨classes S T,T₀,q,F,M,
    ⟨hq,hq',hf,hm,hden,hent,?_,hsm⟩,hproc⟩
  filter_upwards [hfit] with n hn
  intro p i hi
  obtain ⟨hx,hy⟩ := hmeas (Comparator.dimension S n i)
    ((S.Jpos n i).trans_le (le_max_left _ _))
  exact ⟨hx,hy,Comparator.member S s n p i,hn p i hi⟩

theorem regularity (s : Comparator.Sieves D μ T C) (h : U.Minimization T L)
    (hs : U.SmoothClass T) : (U.replace s).Regularity :=
  U.regularity_of_feasible s h.feasible hs

/-- Döbler’s inequality for a deterministic dot-product kernel at
each dimension. The moment and degeneracy conditions are established
in the Graph namespace. -/
def ExternalDobler : Prop :=
  ∀ n p i, Graph.Dobler (extension (μ p) n)
    (nullSample D (analysisMap (G.pop n p i).A ∘ U.z n p i) (U.h p)) (S.J n i)

theorem dobler (hd : U.ExternalDobler) (m : ℕ) (p : ℕ → ι) :
    Scan.Array.Dobler S m p (U.point m p) := by
  refine Eventually.of_forall fun n i _ => ?_
  rw [Scan.rank]
  exact hd n (p n) i

/-- The original upper bound, with the exact numerical J_R, a possibly
unattained population infimum and the order 1/n objective allowance. -/
theorem size_of_sieves [Nonempty ι] {α b : ℝ} (s : Comparator.Sieves D μ T C)
    (h : U.Minimization T L) (hs : U.SmoothClass T)
    (ht : G.TroppInput) (tail : Tails b) (hd : U.ExternalDobler)
    (hα : 0 < α) (hr : ∀ n p, MeasurableSet (U.rejection α n p)) :
    limsup (fun n => ⨆ p, (Empirical.iid (μ p) n).real (U.rejection α n p)) atTop ≤ α :=
  (U.replace s).size (U.approximation s h) ht (U.regularity s h hs) tail
    (fun m _ p => U.dobler hd m p) hα hr

end AHT.Size.NullData
