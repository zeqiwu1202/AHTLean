import AHT.Common.Support.Profiles
import AHT.LowerBound.FourierMinimax
import AHT.Common.Lower

/-! Fix one instrument window and one support map for every dyadic
experiment. Both Sobolev controls use the same generated models. -/
noncomputable section
open MeasureTheory AHT.LowerBound AHT.LowerBound.Bump AHT.LowerBound.FourierSpace
namespace AHT.Common.Support

variable {d m r : ℕ} {X : Type*} [MeasurableSpace X] {μ ξ : Measure X}
    {W : Set (Point d)} {U : Set (Point m)} {Q : Rectangle μ U}
    {B τ cD δ₀ s w C : ℝ} {H : Baseline Q B τ} {K : Classes (Candidates X B)}

structure Frame (W : Set (Point d)) where
  I : Instruments W
  R : Box d
  S : Box d
  chart : Chart W (idPoint d) R S
  Y : Window W
  located : Located Y R

namespace Frame

theorem exists_frame (I : Instruments W) : Nonempty (Frame W) := by
  obtain ⟨Y,R,S,hY,_,_,⟨T⟩⟩ := instruments I.dimension I.positive I.inside
  exact ⟨I,R,S,T,Y,hY⟩

def rectangle (I : Instruments W) (R : Box d) (he : W = R.region) (Y : Window W) :
    Frame W where
  I := I
  R := R
  S := Box.unit d
  chart := Chart.rectangle (MeasurePreserving.id volume) he
  Y := Y
  located := ⟨Y.local_sub.trans he.subset,Y.aux_sub.trans he.subset⟩

variable (F : Frame W) (P : Window U)

abbrev domain : Domains U (volume.restrict W) :=
  ⟨P,W,F.Y,F.I.positive,Measure.AbsolutelyContinuous.rfl⟩

variable (hw : 1/2 < w)

abbrev target := F.chart.target (order F.I.dimension hw)

def cubeControl (Q : Rectangle μ U) (hs : 0 ≤ s) (hr : (r:ℝ) ≤ m*s) :
    Smoothness (F.domain P) Q (F.target hw) (localSize (m*s) r) s w where
  S := Bounds.all F.Y F.R F.S w
  M := Q.sizeConstant ((F.domain P).tiling 1 1) s r
  profiles b x := cube_profiles (F.Y.dyadic m (Nat.mul_comm d m).symm x b)
    F.I.positive F.located F.chart (order F.I.dimension hw) (by linarith)
  structural b x := Q.size_control ((F.domain P).tiling b x) hs hr

theorem control (Q : Rectangle μ U) (hs : 0 ≤ s) (hr : (r:ℝ) ≤ m*s) :
    Nonempty (Smoothness (F.domain P) Q (F.I.realization hw) (localSize (m*s) r) s w) := by
  let Z := F.I.domain hw
  obtain ⟨C₀,h₀⟩ := Z.restriction.one Z.measurable Z.bounded
  let M := max (max 0 C₀)
    (max (F.Y.evenConstant w) (max (F.Y.oddConstant w) (F.Y.auxConstant w)))
  have h₁ : 0 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have h₂ : C₀ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have h₃ : F.Y.evenConstant w ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have h₄ : F.Y.oddConstant w ≤ M :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have h₅ : F.Y.auxConstant w ≤ M :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨M,Q.sizeConstant ((F.domain P).tiling 1 1) s r,?_,?_⟩
  · intro b x
    let T := F.Y.dyadic m (Nat.mul_comm d m).symm x b
    exact T.localProfiles Z.positive Z.measurable Z.restriction (by linarith) h₁
      (fun ρ hρ => (h₀ ρ hρ).mono h₂) h₃ h₄ h₅
  exact fun b x => Q.size_control ((F.domain P).tiling b x) hs hr

end Frame
end AHT.Common.Support
