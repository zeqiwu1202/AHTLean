import AHT.Consequences.Structural
import AHT.Main.ConditionalMoment

/-! # Theorem 3.2 under point identification and a structural link -/

namespace AHT.NPQIV
noncomputable section

open MeasureTheory Filter
open scoped Topology

variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {S : RES.Scan P} (D : Design I X W Z) (H : Classes I)
    (law : P → ProbabilityMeasure Z) {s : Smoothness}
    (hX : ∀ p, ∀ φ ∈ H.full, MemLp (D.eval φ) 2 ((law p : Measure Z).map D.x))

/- Values outside the maintained class never enter either infimum. -/
open Classical in
def structuralValue (p : P) (φ : I) : Lp ℝ 2 ((law p : Measure Z).map D.x) :=
  if h : φ ∈ H.full then (hX p φ h).toLp _ else 0

theorem structuralValue_ae (p : P) {φ : I} (hφ : φ ∈ H.full) :
    ⇑(structuralValue D H law hX p φ) =ᵐ[(law p : Measure Z).map D.x] D.eval φ := by
  rw [structuralValue,dif_pos hφ]
  exact MemLp.coeFn_toLp _

def structuralDistance (p : P) :=
  sInf ((fun φ => sInf ((fun h => ‖structuralValue D H law hX p φ -
      structuralValue D H law hX p h‖) '' H.identified (D.moment (law p : Measure Z))))
    '' H.restricted)

theorem point_distance (p : P) (h : I)
    (hi : H.identified (D.moment (law p : Measure Z)) = {h}) :
    structuralDistance D H law hX p = H.structural (structuralValue D H law hX p) h := by
  simp only [structuralDistance,hi,Set.image_singleton,csInf_singleton]
  rfl

variable {D H law} {A : Rule S D} {α : ℝ} {hm : A.IsTest α}

theorem Guarantees.structural_power (g : Guarantees D H law s hm)
    (hX : ∀ p, ∀ φ ∈ H.full, MemLp (D.eval φ) 2 ((law p : Measure Z).map D.x))
    (h : P → I) (hi : ∀ p, H.identified (D.moment (law p : Measure Z)) = {h p})
    {C px aq : ℝ} (hC : 0 < C) (hp : 0 < px) (ha : 0 ≤ aq)
    (link : ∀ p, ∀ φ ∈ H.restricted, ‖structuralValue D H law hX p φ -
      structuralValue D H law hX p (h p)‖ ≤
        C * ‖D.moment (law p : Measure Z) φ‖^(px/(px+aq))) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (((Power.experiment D H law).withDistance
      (structuralDistance D H law hX)).power (A.test hm)
        (fun n => L * (s.δ n)^(px/(px+aq)))) atTop (𝓝 1) := by
  obtain ⟨_,_,_,M,hM,hpower,_⟩ := g
  refine ⟨C*M^(px/(px+aq)),by positivity,?_⟩
  rw [show structuralDistance D H law hX =
      (fun p => H.structural (structuralValue D H law hX p) (h p)) from
    funext fun p => point_distance D H law hX p (h p) (hi p)]
  have hδ : ∀ᶠ n in atTop, 0 ≤ s.δ n :=
    (eventually_gt_atTop 0).mono fun _ hn => (s.positive hn).le
  exact H.linked_power law (structuralValue D H law hX)
    (fun p => D.moment (law p : Measure Z)) h (A.test hm) hδ hC (by positivity) hM link hpower

end
end AHT.NPQIV
