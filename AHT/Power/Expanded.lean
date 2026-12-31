import AHT.Power.LocalScalar
import AHT.Power.AdaptiveLinear
import AHT.Power.Rough
import AHT.Power.Smooth
import AHT.Power.KernelTails

/-!
# All endpoints as indices in the original design

The enlarged design keeps X, W, Y and the original observation space.
Its evaluation is the identity on all measurable functions, in particular
on the starting class and on the entire set of bracket endpoints.
-/

namespace AHT.Power
noncomputable section
open MeasureTheory ProbabilityTheory Blocks
open scoped RealInnerProductSpace

variable {I X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  (D : Design I X W Z) {μ : Measure Z} [IsProbabilityMeasure μ] {B : ℝ}
  {S : Set I} {n J : ℕ}

open Classical in
def expanded : Design (X → ℝ) X W Z where
  τ := D.τ
  level := D.level
  Y := D.Y
  x := D.x
  w := D.w
  eval f := if Measurable f then f else 0
  Y_meas := D.Y_meas
  x_meas := D.x_meas
  w_meas := D.w_meas
  eval_meas f := by split <;> first | assumption | exact measurable_const

theorem expanded_eval {f : X → ℝ} (h : Measurable f) : (expanded D).eval f = f := by
  simp [expanded,h]

variable {D}

def expandedDensity (F : D.ConditionalDensity μ B) :
    (expanded D).ConditionalDensity μ B :=
  ⟨F.f,F.measurable,F.bounds,F.integrable,F.mass,F.conditional⟩

variable (A : Tree (D.eval '' S))

theorem extended_meas : ∀ f ∈ A.extended, Measurable f := by
  rintro f (hf | hf)
  · exact image_meas D S _ hf
  · exact A.points_measurable hf

theorem expanded_image : (expanded D).eval '' A.extended = A.extended :=
  Set.image_congr (g := id) (fun f h => expanded_eval D (extended_meas A f h)) |>.trans
    (Set.image_id _)

theorem expanded_pointwise (hs : PointwiseMeasurable (D.score '' S)) :
    PointwiseMeasurable ((expanded D).score '' A.extended) := by
  apply A.pointwiseMeasurable_extended _ _ (fun f _ => (expanded D).score_meas f)
  have he : (expanded D).score ∘ D.eval = D.score := by
    funext i z
    simp only [Function.comp_apply,Design.score,Design.below,expanded_eval D (D.eval_meas i)]
    rfl
  rwa [Set.image_image,show (fun i => (expanded D).score (D.eval i)) = D.score from he]

theorem obs_meas (D : Design I X W Z) (i : Fin n) : Measurable (obs D i) :=
  D.observation_meas.comp (measurable_pi_apply i)

theorem obs_indep (D : Design I X W Z) (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ) :
    iIndepFun (obs D) (Empirical.iid μ n) :=
  iIndepFun_pi (X := fun _ => D.observation) (fun _ => D.observation_meas.aemeasurable)

theorem obs_law (F : D.ConditionalDensity μ B) (i : Fin n) :
    (Empirical.iid μ n).map (obs D i) = (μ.map D.state) ⊗ₘ F.outcomeKernel := by
  change Measure.map (D.observation ∘ Function.eval i) (Measure.pi (fun _ => μ)) = _
  rw [← Measure.map_map D.observation_meas (measurable_pi_apply i),
    (measurePreserving_eval (fun _ => μ) i).map_eq,F.joint_law]

def instrumentWeight (D : Design I X W Z) (Q : W → Vec J) (v : Vec J) (z : Z) :=
  ⟪v,Q (D.w z)⟫

def residual (F : D.ConditionalDensity μ B) (Q : W → Vec J) (f : X → ℝ) :=
  centered (μ.map D.state) F.outcomeKernel (selected X Q) Prod.fst D.τ f

def sampleResidual (F : D.ConditionalDensity μ B) (Q : W → Vec J) :=
  residuals (μ.map D.state) F.outcomeKernel (selected X Q) Prod.fst D.τ (obs (n := n) D)

def statistic (F : D.ConditionalDensity μ B) (Q : W → Vec J) (d : ℝ) :=
  canonical (μ.map D.state) F.outcomeKernel (selected X Q) Prod.fst D.τ (obs (n := n) D) d

theorem direction_eq (F : D.ConditionalDensity μ B) {Q : W → Vec J}
    (hw : Instruments (μ.map D.state) (selected X Q)) (v : Vec J)
    {f : X → ℝ} (hf : Measurable f) (z : Z) :
    direction (expanded D) μ (instrumentWeight D Q v) f z =
      ⟪v,residual F Q f (D.observation z)⟫ := by
  have hi := projected_inner (expandedDensity F) hw f v
  rw [show (expanded D).eval f = f from expanded_eval _ hf] at hi
  unfold direction Empirical.center Empirical.weighted residual centered
  rw [inner_sub_right,real_inner_smul_right]
  change ⟪v,Q (D.w z)⟫ * (expanded D).score f z - _ =
    quantile D.τ (f (D.x z)) (D.Y z) * ⟪v,Q (D.w z)⟫ - ⟪v,projected (expandedDensity F) Q f⟫
  rw [hi,(expanded D).power_score,expanded_eval D hf,mul_comm]
  rfl

end
end AHT.Power
