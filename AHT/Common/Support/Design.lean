import AHT.Common.Support.Original
import AHT.Common.Support.Minimax

/-! One common region suffices for both kinds of original experiment. -/
noncomputable section
open MeasureTheory AHT.LowerBound AHT.LowerBound.Bump AHT.LowerBound.FourierSpace
namespace AHT.Common.Support

variable {d k m : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {ν ξ : Measure (Point d)} {U : Set (Point m)} {Q : Rectangle μ U}
    {B τ s w : ℝ} {H : Baseline Q B τ} {D : Domains U ν}
    {p : ProbabilityMeasure (Model.Obs d X)}

structure Original (S : Iso μ (uniformCube k)) (T : Iso ξ (uniformCube d))
    (V : Set (Point k)) (p : ProbabilityMeasure (Model.Obs d X)) : Prop where
  law : Marginals p μ ξ
  killed : ∀ f, Off V f → law.op S T f = 0

theorem original [IsProbabilityMeasure μ] (hp : Generated D H s w p)
    (S : Iso μ (uniformCube k)) (T : Iso (Uniform.law volume D.W) (uniformCube d))
    {V : Set (Point k)} (hV : Set.MapsTo S.toFun Q.region V) :
    Original S T V p :=
  ⟨generated_marginals hp,fun _ => kill hp S T hV⟩

namespace Coordinates
variable {n : ℕ} {A : Set (ProductPoint m n)} {W : Set (Point d)}
    {R cD δ₀ u : ℝ} {hp : ((m+n:ℕ):ℝ) < 2*((m+n:ℕ)*u)}
    {G : StructuralDomain A} {K : Ball A (flatten m n) hp R}
    (J : Coordinates G) (F : Frame W) (Z : Primitives G K cD δ₀)
    (ht : τ ∈ Set.Ioo (0:ℝ) 1) {l : ProbabilityMeasure (Model.Obs d (ProductPoint m n))}

theorem dense_original (h : J.denseFamily F Z ht w l) :
    Original J.chart.toIso F.chart.toIso J.target.region l := by
  letI := Uniform.probability G.positive
  exact original h _ _ (fun {x} => J.image x)

theorem full_original (h : J.fullFamily F Z ht s w l) :
    Original J.chart.toIso F.chart.toIso J.target.region l := by
  letI := Uniform.probability G.positive
  rcases h with h|h
  · exact original h _ _ (fun {x} => J.image x)
  exact J.dense_original F Z ht h

theorem away_from_zero :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ J.target.region, ε ≤ ‖x‖ := by
  let i : Fin (m+n) := ⟨0,Nat.add_pos_left G.dimension n⟩
  have ha : J.target.a ∈ Set.Icc J.target.a J.target.b :=
    ⟨le_rfl,fun j => (J.target.lt j).le⟩
  refine ⟨J.target.a i,(J.away ha i trivial).1,?_⟩
  intro x hx
  exact ((hx i trivial).1.le.trans (le_abs_self _)).trans (norm_le_pi_norm x i)

end Coordinates
end AHT.Common.Support
