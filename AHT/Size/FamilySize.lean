import AHT.Size.FamilyGeometry

/-! # Size for the unrotated statistic on the original iid sample -/

open MeasureTheory Real Filter ContinuousLinearMap Finset
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size.NullData
open Coupling Spectral

variable {ι H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : RES.Scan ι} {μ : ι → Measure Z} [∀ p, IsProbabilityMeasure (μ p)]
  {D : Design H X W Z} {G : RES.Family S μ} (U : NullData D G)

/-- Primitive sieve conditions shared by all laws at every sample size.
F bounds the conditional density, M bounds the entropy and q is d_R/p_R. -/
structure Regular (T : ℕ → ℕ → Set H) (T₀ : Set H) (q F M : ℝ) : Prop where
  qlo : 0 ≤ q
  qhi : q ≤ 4/3
  hF : 0 ≤ F
  hM : 0 ≤ M
  density : ∀ p, Nonempty (D.ConditionalDensity (μ p) F)
  entropy : Empirical.sieveEntropy D T₀ M q
  sieves : ∀ᶠ n in atTop, ∀ p, ∀ i ≤ S.plus n p, T n i ⊆ T₀ ∧
    Power.PointwiseMeasurable (D.score '' T n i) ∧ U.comparator n p ∈ T n i ∧
    ∀ x, U.fit n p i x ∈ T n i
  smooth : U.Smooth T

/-- Published inequalities required by the B.7 threshold lemma. -/
def Process (Z : Type) [MeasurableSpace Z] (q F M : ℝ) : Prop :=
  Empirical.Bousquet Z ℕ ∧ Empirical.VanDerVaartWellner.{0,0} ∧
    Empirical.HanOne.{0,0} (Empirical.powerIndex q)
      (max 1 (Empirical.entropyConstant q M * (F+1)^(Empirical.powerIndex q)))

def Regularity : Prop :=
  D.τ = 1/2 ∨ ∃ T T₀ q F M, U.Regular T T₀ q F M ∧ Process Z q F M

theorem model {C : ℝ} (ha : U.Approximation C) (ht : G.TroppInput)
    {m : ℕ} (hm : S.Adequate m) (h : U.Regularity) (p : ℕ → ι) :
    Scan.Model S m p (U.point m p) := by
  refine ⟨⟨_,_,_,_,U.array ha ht hm p⟩,?_⟩
  rcases h with he | ⟨T,T₀,q,F,M,hs,hb,h₂,h₁⟩
  · exact Or.inl (Eventually.of_forall fun _ => he)
  right
  refine ⟨T,T₀,q,F,?_,⟨hs.hF,hb,h₂,D,M,hs.hM,Eventually.of_forall fun _ => rfl,
    hs.entropy,h₁⟩, U.bridge ha hs.smooth m p⟩
  refine ⟨hs.qlo, hs.qhi, Eventually.of_forall (fun n => hs.density (p n)), ?_, ?_, ?_, ?_⟩
  · filter_upwards [hs.sieves] with n hn
    exact fun i hi => (hn (p n) i (Grid.mem_slots.mp hi)).1
  · filter_upwards [hs.sieves] with n hn
    exact fun i hi => (hn (p n) i (Grid.mem_slots.mp hi)).2.1
  · filter_upwards [hs.sieves] with n hn
    exact fun i hi => (hn (p n) i (Grid.mem_slots.mp hi)).2.2.1
  · filter_upwards [hs.sieves] with n hn
    exact fun i hi ω => (hn (p n) i (Grid.mem_slots.mp hi)).2.2.2 (original ω)

def feasible (n : ℕ) (p : ι) (i : ℕ) (x : Fin n → Z) :=
  let V := fun k => Λ G n p i x (obs D (U.z n p i) (U.fit n p i x) (x k))
  (∑ k, ∑ l ∈ univ.erase k, ⟪V k,V l⟫) / n / (weight D.τ * √(S.J n i : ℝ))

def cutoffRejection (α : ℝ) (n : ℕ) (p : ι) :=
  {x : Fin n → Z | ∃ i ∈ S.slots n (G.observed n p x),
    (GammaLaw.canonical (Scan.root_pos S n i)).critical
      (α / S.cutoff n (G.observed n p x)) < U.feasible n p i x}

theorem fitted (m n : ℕ) (p : ι) (i : ℕ) (ω : Space Z n) :
    ((U.row m n p).experiment (Scan.grid S m p)).feasible i ω =
      U.feasible n p i (original ω) := by
  change stat D (U.z n p i) (U.fit n p i (original ω)) (rotated G n p i (original ω))
    √(S.J n i : ℝ) ω = _
  simp only [feasible, stat, observed, rotated_apply, LinearIsometryEquiv.inner_map_map]
  rfl

theorem rejection_eq (m n : ℕ) (p : ι) (α : ℝ) :
    ((U.row m n p).experiment (Scan.grid S m p)).reject (Scan.grid S m p) n α =
      original ⁻¹' U.cutoffRejection α n p := by
  ext ω
  simp only [Experiment.reject, Set.mem_setOf_eq, fitted]
  rfl

theorem probability (m n : ℕ) (p : ι) (α : ℝ)
    (hr : MeasurableSet (U.cutoffRejection α n p)) :
    ((U.row m n p).experiment (Scan.grid S m p)).rejectionProb (Scan.grid S m p) n α =
      (Empirical.iid (μ p) n).real (U.cutoffRejection α n p) := by
  rw [Experiment.rejectionProb, U.rejection_eq]
  exact congrArg ENNReal.toReal ((preserve (μ p) n).measure_preimage hr.nullMeasurableSet)

/-- Exactly the rejection rule of Step 3, including the cardinality
of the filtered grid when K is not monotone and no crossing occurs. -/
def rejection (α : ℝ) (n : ℕ) (p : ι) :=
  {x : Fin n → Z | ∃ i ∈ S.slots n (G.observed n p x),
    (GammaLaw.canonical (Scan.root_pos S n i)).critical
      (α / (S.slots n (G.observed n p x)).card) < U.feasible n p i x}

theorem on_matrix_event {m n : ℕ} {p : ι} {x : Fin n → Z} (α : ℝ)
    (hx : G.MatrixEvent m n p x) :
    x ∈ U.rejection α n p ↔ x ∈ U.cutoffRejection α n p := by
  have hc := congrArg Finset.card hx.scan.grid
  rw [card_range] at hc
  simp only [rejection, cutoffRejection, Set.mem_setOf_eq, hc]

theorem rejection_bound (m n : ℕ) (p : ι) (α : ℝ)
    (hr : MeasurableSet (U.rejection α n p)) :
    (Empirical.iid (μ p) n).real (U.rejection α n p) ≤
      ((U.row m n p).experiment (Scan.grid S m p)).rejectionProb (Scan.grid S m p) n α +
        (Empirical.iid (μ p) n).real {x | G.MatrixEvent m n p x}ᶜ := by
  have he : (Empirical.iid (μ p) n).real (U.rejection α n p) =
      (extension (μ p) n).real (original ⁻¹' U.rejection α n p) :=
    congrArg ENNReal.toReal ((preserve (μ p) n).measure_preimage hr.nullMeasurableSet).symm
  have hs : original ⁻¹' U.rejection α n p ⊆ original ⁻¹' U.cutoffRejection α n p ∪
      original ⁻¹' {x | G.MatrixEvent m n p x}ᶜ := by
    intro ω hω
    by_cases hx : G.MatrixEvent m n p (original ω)
    · exact Or.inl ((U.on_matrix_event α hx).mp hω)
    · exact Or.inr hx
  rw [he, Experiment.rejectionProb, U.rejection_eq]
  exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
    (add_le_add_right (Threshold.preimage _ _) _))

/-- Uniform size of the sample statistic without the analytical rotation,
artificial Bernoulli observations, comparator or oracle in the event. -/
theorem size [Nonempty ι] {C α b : ℝ} (ha : U.Approximation C)
    (ht : G.TroppInput) (h : U.Regularity) (tail : Tails b)
    (hd : ∀ m, S.Adequate m → ∀ p : ℕ → ι, Scan.Array.Dobler S m p (U.point m p))
    (hα : 0 < α) (hr : ∀ n p, MeasurableSet (U.rejection α n p)) :
    limsup (fun n => ⨆ p, (Empirical.iid (μ p) n).real (U.rejection α n p)) atTop ≤ α := by
  obtain ⟨m, hm⟩ := S.exists_buffer
  let E := fun n p => (U.row m n p).experiment (Scan.grid S m p)
  let u := fun n => ⨆ p, (E n p).rejectionProb (Scan.grid S m p) n α
  let v := fun n => ⨆ p, (Empirical.iid (μ p) n).real (U.rejection α n p)
  have he : limsup u atTop ≤ α := size_from_finite_bounds E
    (Scan.grid S m) (fun p => (U.model ha ht hm h p).conditions tail (hd m hm p)) hα
  have hlo (n : ℕ) : 0 ≤ u n := Real.iSup_nonneg fun _ => measureReal_nonneg
  have hup (n : ℕ) : u n ≤ 1 := ciSup_le fun p => (E n p).rejectionProb_le_one α
  have hv (n : ℕ) : 0 ≤ v n := Real.iSup_nonneg fun _ => measureReal_nonneg
  have hv' (n : ℕ) : v n ≤ 1 := ciSup_le fun p =>
    (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
  apply (limsup_le_iff (isCoboundedUnder_le_of_le atTop hv)
    (isBoundedUnder_of_eventually_le (Eventually.of_forall hv'))).mpr
  intro y hy
  obtain ⟨z,hz,hz'⟩ := exists_between hy
  have hx := (limsup_le_iff (isCoboundedUnder_le_of_le atTop hlo)
    (isBoundedUnder_of_eventually_le (Eventually.of_forall hup))).mp he z hz
  filter_upwards [hx, G.augmented_matrix_res_projector ht hm _ (sub_pos.mpr hz')] with n hn hf
  refine lt_of_le_of_lt (show v n ≤ u n + (y-z) from ciSup_le fun p =>
    (U.rejection_bound m n p α (hr n p)).trans (add_le_add ?_ (hf p))) (by linarith)
  exact le_ciSup (f := fun p => (E n p).rejectionProb (Scan.grid S m p) n α)
    ⟨1, by rintro _ ⟨a,rfl⟩; exact (E n a).rejectionProb_le_one α⟩ p

end AHT.Size.NullData
