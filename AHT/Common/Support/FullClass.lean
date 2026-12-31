import AHT.Common.Support.AllDimensions
import AHT.Common.Support.Combined
import AHT.Common.Support.Enlarge

/-! The minimax risk comparison with the entire class. The ambient class
uses marginal absolute continuity and bounds on raw sieve quantities.
It imposes no coupling, uniform distribution or mixture representation. -/
noncomputable section
open MeasureTheory AHT.LowerBound AHT.LowerBound.Bump AHT.LowerBound.FourierSpace
open AHT.Common.BRS
namespace AHT.Common.Support

variable {κ θ d k : ℕ} {X : Type} [MeasurableSpace X]
    {W : Set (Point d)} {B τ : ℝ} {s : AHT.Smoothness}

def fullClass (F : Frame W) (x : ∀ n, X → Coords n) (b : ∀ n, Point d → Coords n)
    (K : Classes (Candidates X B)) (ht : τ ∈ Set.Ioo (0:ℝ) 1)
    (H : ℕ → Set (Candidates X B)) (ξ : Measure X)
    (hw : 1/2 < s.w) (f L N U C v c M Cw : ℝ) (p : ProbabilityMeasure (Model.Obs d X)) :=
  regular K ht ξ (volume.restrict W) (F.I.realization hw) f L p ∧
  (∃ hx : Grams (p : Measure (Model.Obs d X)) (fun n => x n ∘ (fun z => z.2.1)) N,
    ∃ hb : Grams (p : Measure (Model.Obs d X)) (fun n => b n ∘ Prod.fst) U,
    GeometryAt hx hb v c M ∧
    ∀ j : ℕ, 0 < j → ∀ φ ∈ K.restricted,
      1/2 * ‖(design d X B ht).moment (p : Measure (Model.Obs d X)) φ‖ - Cw * (j:ℝ)^(-s.w) ≤
        ‖(Raw.spanOf (hb.square j)).starProjection
          ((design d X B ht).moment (p : Measure (Model.Obs d X)) φ)‖) ∧
  (K.isNull ((design d X B ht).moment (p : Measure (Model.Obs d X))) →
    ∀ j : ℕ, 1 ≤ j →
      sInf ((fun φ => ‖(design d X B ht).moment (p : Measure (Model.Obs d X)) φ‖) '' H j)
        ≤ (f*C) * (j:ℝ)^(-(3/4:ℝ)))

variable [MeasurableEq X] {μ ξ : Measure X} {S : Iso μ (uniformCube k)} {F : Frame W}
    {D : Dictionary κ k (CubeL2 k)} {E : Dictionary θ d (CubeL2 d)}
    {v C N U f L : ℝ} {R : Representatives D N} {Y : Representatives E U}
    {K : Classes (Candidates X B)} {ht : τ ∈ Set.Ioo (0:ℝ) 1}
    {H : ℕ → Set (Candidates X B)} {hw : 1/2 < s.w} {rate : ℕ → ℝ}

theorem Verified.full (G : Verified S F R Y K ht H ξ hw f L C v rate) :
    ∃ c M Cw : ℝ, 0 < c ∧ c < M ∧ 0 ≤ Cw ∧ ∀ α : ℝ, α < 1 →
    ((design d X B ht).problem K (fullClass F (R.basis S) (Y.basis F.chart.toIso) K ht H ξ hw
      f L N U C v c M Cw)).lowerBound rate α := by
  obtain ⟨Cw,hC,ha⟩ := G.approximation
  refine ⟨G.c,G.M+G.c,Cw,G.spectrum.lower,lt_add_of_pos_left _ G.spectrum.upper,hC,?_⟩
  intro α hα
  refine enlarge ?_ (G.lower.2 α hα)
  intro p hp
  let Q : Subtype G.family := ⟨p,hp⟩
  obtain ⟨hx,hb,hh⟩ := all_geometry S F.chart.toIso R Y (G.spectrum.marg Q) (G.spectrum.good Q)
  refine ⟨G.lower.1 _ hp,⟨hx,hb,?_,fun j hj => ha Q j hj (hb.square j)⟩,G.restricted Q⟩
  intro j hj
  obtain ⟨hl,hu,hg⟩ := hh j hj
  exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right G.spectrum.lower.le)
    (decay_unit G.spectrum.nonneg hj).1.le),hg⟩

end AHT.Common.Support
