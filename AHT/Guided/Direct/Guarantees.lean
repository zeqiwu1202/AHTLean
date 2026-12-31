import AHT.Guided.EqualRange
import AHT.Raw.Theorems

/-! The unguided rule keeps the same RES scan and uses the span of the
first J instruments. This span contains the first r instruments used in
the approximation bound of Lemma B.5. -/
noncomputable section
open MeasureTheory ContinuousLinearMap
namespace AHT.Guided.Direct
open Raw Spectral Covariance RES NPQIV

variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
  {U : System S X W} {g : Grams U D law} {H : Classes I} {T : ℕ → Set I}
  {s : Smoothness} {α C : ℝ}

section
variable (G : PopulationData U D law) (n : ℕ) (p : P) (i : ℕ)

/-- Population whitening preserves inclusion of the two prefixes. -/
theorem retains :
    Set.range (G.pair n p i).population.B ⊆
      Set.range ((G.pair n p i).k.kept (slot U D n i).ι) := by
  let k := (G.pair n p i).k
  let d := U.slot D n i
  let η := (slot U D n i).ι
  rintro _ ⟨u,rfl⟩
  let v := (k.sub d.ι).N u
  refine ⟨(k.sub η).P (includeFirst (U.le n i).le v),?_⟩
  change k.P (η ((k.sub η).N ((k.sub η).P (includeFirst (U.le n i).le v)))) = k.P (d.ι v)
  rw [(k.sub η).cancel' (k.sub η).regular]
  exact congrArg k.P (prefix_nested (U.le n i).le (S.more n i).le v).symm

def population : Population (G.pair n p i).dictionary S.c :=
  { (G.pair n p i).population with
    A := (G.pair n p i).k.kept (slot U D n i).ι
    chosen := Or.inr (retains G n p i) }

/-- On the regular event, the sample J-frame spans the population
J-frame in sample coordinates. This uses no rank condition on the
projection of the structural directions onto the first J instruments. -/
theorem sample_span (z : Fin n → Z)
    (hk : Function.Injective (empirical (U.slot D n i).Y (U.slot D n i).Y z)) :
    Set.range (((G.pair n p i).k.sample ((U.slot D n i).k z)).L.comp
      (synth (population G n p i).A)) ⊆ Set.range ((slot U D n i).B z) := by
  let k := (G.pair n p i).k
  let e := slot U D n i
  change Function.Injective (empirical e.Y e.Y z) at hk
  have hr : Function.Injective (empirical e.W e.W z) := by
    rw [Bases.W, empirical_first]
    exact block_regular e.ι (e.k z) hk
  rintro _ ⟨x,rfl⟩
  let v := (k.sub e.ι).N x
  refine ⟨(e.r z).P v,?_⟩
  change synth (e.B z) ((e.r z).P v) = (e.k z).P (k.N (k.P (e.ι v)))
  rw [e.B_eq z hk,k.cancel' k.regular]
  change (e.k z).P (e.ι ((e.r z).N ((e.r z).P v))) = _
  rw [(e.r z).cancel' hr]

def sample (z : Fin n → Z) : EmpiricalPair (G.pair n p i).dictionary (population G n p i) z :=
  let a := G.pair n p i
  let q := a.sample (U.choose D n i) z
  { x := q.x
    k := q.k
    r := q.r
    V := q.V
    B := q.B
    A := (slot U D n i).B z
    spans := q.spans
    retained := q.retained
    chosen := fun _ hk _ => Or.inr
      (sample_span G n p i z (a.k.sample_regular ((U.slot D n i).k z) hk)) }

def family : Family S (fun p => (law p : Measure Z)) where
  D := G.L
  pos := G.pos
  retained := U.r
  nonempty := U.pos
  dict n p i := (G.pair n p i).dictionary
  pop := population G
  sample := sample G
  singular := G.singular

def coordinates (fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I) :
    Coordinates (rule U D fit) (family G) where
  basis n p i w := (G.pair n p i).k.N (U.b (S.k n i) w)
  measurable n p i := (G.pair n p i).k.N.continuous.measurable.comp (U.mb _)
  same _ _ _ := rfl
  envelope := G.envelope
  singular n p z := by
    funext i
    exact congrArg minStretch ((G.pair n p i).sample_eq (U.choose D n i) z).symm
  convert n p i z w := by
    rw [instrument_eq]
    let k := (G.pair n p i).k
    change _ = adjoint ((k.adjusted ((U.slot D n i).k z)).N.comp
      (synth ((slot U D n i).B z))) (k.N (U.b (S.k n i) w))
    rw [adjoint_comp,comp_apply,k.unscale_adjusted]
    rfl

end

variable {G : PopulationData U D law}

def sieves (h : Conditions G H T s) (fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I) :
    Sieves (coordinates G fit) H T s where
  B := h.B
  M := h.M
  b := h.b
  c := h.c
  C := h.C
  hB := h.hB
  hM := h.hM
  hb := h.hb
  hc := h.hc
  hC := h.hC
  hw := h.hw
  F := h.density
  entropy := h.entropy
  subset := h.subset
  measurable := h.measurable
  retained := h.retained
  approximation := (h.sieves (U.choose D) fit).approximation

theorem inputs (p : Published X W Z) (h : Conditions G H T s)
    (fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I) : ∃ b, Inputs (sieves h fit) b := by
  obtain ⟨b,ext⟩ := p.provides h (U.choose D)
  exact ⟨b,⟨ext.power.bousquet,ext.power.hanOne,ext.power.vdw,ext.power.gine,ext.power.tropp⟩,
    ext.process,ext.tails,fun _ _ _ => p.dobler _ _ _ _ _⟩

variable [Nonempty X]

/-- The unguided test admits a measurable exact fit and satisfies the
uniform size, power and risk conclusions of Theorem 3.2 at the same rate. -/
theorem conditional_moment_power (p : Published X W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Size.Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1) :
    ∃ fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I,
      (∀ n i z, fit n i z ∈ restricted S T n i) ∧
      (∀ n i z, ∀ f ∈ restricted S T n i,
        (rule U D fit).objective i z (fit n i z) ≤ (rule U D fit).objective i z f) ∧
      ∃ hm : (rule U D fit).IsTest α, Guarantees D H law s hm := by
  let f := Conditions.initial H (Z := Z)
  obtain ⟨_,ext⟩ := inputs p h f
  let b := (sieves h f).fitConditions hs.nonempty (measurable_gram f) (measurable_singular f)
  exact ⟨b.rule.fit,b.mem,b.optimal,b.isTest α,
    NPQIV.conditional_moment_power (b.sieves (sieves h f)) (b.inputs _ ext)
      hs ha ha' (b.isTest α) b.minimizer⟩

/-- Any measurable test using a minimizer at the selected pairs has the
same guarantees, including when the minimizer is not unique. -/
theorem conditional_moment_power_selected (p : Published X W Z) (a : Geometry g)
    (h : Conditions a.data H T s) (hs : Size.Comparator.Sieves D (underNull D H law) T C)
    (ha : 0 < α) (ha' : α < 1)
    {fit : ∀ n : ℕ, ℕ → (Fin n → Z) → I} (hm : (rule U D fit).IsTest α)
    (hf : ∀ᶠ n in Filter.atTop, ∀ z, ∀ i ∈ S.slots n ((rule U D fit).singular n z),
      fit n i z ∈ restricted S T n i ∧ ∀ f ∈ restricted S T n i,
      (rule U D fit).objective i z (fit n i z) ≤ (rule U D fit).objective i z f) :
    Guarantees D H law s hm := by
  obtain ⟨_,ext⟩ := inputs p h fit
  let b := (sieves h fit).fitConditions hs.nonempty (measurable_gram fit) (measurable_singular fit)
  exact NPQIV.exact_selected_fit (sieves h fit) ext hs ha ha' hm hf b.rule.fit b.mem b.optimal

end AHT.Guided.Direct
