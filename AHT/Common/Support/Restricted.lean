import AHT.Common.Support.Original
import AHT.UpperBound.Lipschitz
import AHT.Size.Comparator

/-! The second approximation inequality follows from the primitive
uniform L² approximation assumption, without requiring an optimizer. -/
noncomputable section
open MeasureTheory AHT.LowerBound AHT.LowerBound.Bump
namespace AHT.Common.Support

variable {d : ℕ} {X : Type} [MeasurableSpace X] {μ : Measure X}
    {ρ : Measure (Model.Obs d X)} [IsProbabilityMeasure ρ]
    {B τ f M : ℝ} {K : Classes (Candidates X B)} {ht : τ ∈ Set.Ioo (0:ℝ) 1}
    {U : ℕ → Set (Candidates X B)}

def distance (μ : Measure X) (a b : Candidates X B) :=
  (eLpNorm (a.val - b.val) 2 μ).toReal

structure SieveFit (μ : Measure X) (K : Classes (Candidates X B))
    (U : ℕ → Set (Candidates X B)) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  nonempty : ∀ j, 1 ≤ j → (U j).Nonempty
  approximation : ∀ j, 1 ≤ j → ∀ h ∈ K.restricted,
    sInf ((fun φ => distance μ φ h) '' U j) ≤ M * (j:ℝ)^(-(3/4:ℝ))

theorem moment_distance [IsProbabilityMeasure μ] (a b : Candidates X B)
    (h : ρ.map (fun z => z.2.1) = μ) (hf : 0 ≤ f)
    (F : (design d X B ht).ConditionalDensity ρ f) :
    ‖(design d X B ht).moment ρ a - (design d X B ht).moment ρ b‖ ≤ f * distance μ a b := by
  have hx : MeasurePreserving (fun z : Model.Obs d X => z.2.1) ρ μ :=
    ⟨measurable_snd.fst,h⟩
  have ha (g : Candidates X B) : MemLp g.val 2 μ :=
    MemLp.of_bound g.property.1.aestronglyMeasurable B (.of_forall fun x => g.property.2 x)
  have hm := (ha a).sub (ha b)
  have hl := F.moment_lipschitz a b hf (hm.comp_measurePreserving hx)
  refine hl.trans_eq (congrArg (f * ·) ?_)
  exact (Lp.norm_compMeasurePreserving (hm.toLp _) hx).trans (Lp.norm_toLp _ _)

theorem SieveFit.null_bound [IsProbabilityMeasure μ] (H : SieveFit μ K U M)
    (h : ρ.map (fun z => z.2.1) = μ) (hf : 0 < f)
    (F : (design d X B ht).ConditionalDensity ρ f)
    (hn : K.isNull ((design d X B ht).moment ρ)) (j : ℕ) (hj : 1 ≤ j) :
    sInf ((fun φ => ‖(design d X B ht).moment ρ φ‖) '' U j) ≤
      (f * M) * (j:ℝ)^(-(3/4:ℝ)) := by
  obtain ⟨g,⟨_,hg⟩,hr⟩ := hn
  rw [mul_assoc,← div_le_iff₀' hf]
  refine le_trans ?_ (H.approximation j hj g hr)
  apply le_csInf ((H.nonempty j hj).image _)
  rintro _ ⟨φ,hφ,rfl⟩
  rw [div_le_iff₀' hf]
  have hl := moment_distance φ g h hf.le F
  rw [hg,sub_zero] at hl
  refine le_trans (csInf_le ?_ ⟨φ,hφ,rfl⟩) hl
  exact ⟨0,by rintro _ ⟨a,_,rfl⟩; exact norm_nonneg _⟩

theorem SieveFit.comparator [IsProbabilityMeasure μ] (H : SieveFit μ K U M)
    {P : Type} {law : P → ProbabilityMeasure (Model.Obs d X)}
    (hx : ∀ p, (law p : Measure (Model.Obs d X)).map (fun z => z.2.1) = μ) (hf : 0 < f)
    (F : ∀ p, (design d X B ht).ConditionalDensity (law p : Measure (Model.Obs d X)) f)
    (hn : ∀ p, K.isNull ((design d X B ht).moment (law p : Measure (Model.Obs d X))))
    (hu : ∀ j l, 1 ≤ j → j ≤ l → U j ⊆ U l) :
    Size.Comparator.Sieves (design d X B ht) (fun p => (law p : Measure (Model.Obs d X))) U (f*M) :=
  ⟨mul_nonneg hf.le H.nonneg,H.nonempty,hu,fun p => H.null_bound (hx p) hf (F p) (hn p)⟩

end AHT.Common.Support
