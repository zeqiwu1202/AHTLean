import AHT.Common.Support.Part

/-! Splitting the bilinear form and squared norm over all cells at a
fixed depth. The number of cells compensates for local normalization. -/
noncomputable section
open MeasureTheory Filter Set AHT.Common.Pairing AHT.Common.Pairing.Grid AHT.LowerBound.Bump
open AHT.Common.Pairing.Tree AHT.Common.Kernel
open scoped RealInnerProductSpace
namespace AHT.Common.Support

variable {ι : Type} {d q : ℕ} (e : ι ≃ (Fin d → Fin q)) (hq : 1 < q)
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι] [Nonempty ι]

theorem part_step (f g : CubeL2 d) :
    (∑ i : ι, ⟪part e hq [i] f,part e hq [i] g⟫) =
      (Fintype.card ι : ℝ) * ⟪f,g⟫ := by
  have h := join_preserving e hq
  let a (x : Point d) := f x * g x
  have ha : Integrable a (uniformCube d) := (Lp.memLp f).integrable_mul (Lp.memLp g)
  have hh : (∫ x, a x ∂uniformCube d) = (Fintype.card ι : ℝ)⁻¹ *
      ∑ i : ι, ∫ y, a (Grid.join e (i,y)) ∂uniformCube d := by
    have hm : Measurable a :=
      (Lp.stronglyMeasurable f).measurable.mul (Lp.stronglyMeasurable g).measurable
    conv_lhs => rw [← h.map_eq,integral_map h.measurable.aemeasurable hm.aestronglyMeasurable]
    have hi : Integrable (fun z => a (Grid.join e z)) _ := h.integrable_comp_of_integrable ha
    rw [integral_prod _ hi,Address.integral_atom]
  rw [show ⟪f,g⟫ = ∫ x, a x ∂uniformCube d by rw [L2.inner_def]; simp only [a,Real.inner_apply],hh,
    mul_inv_cancel_left₀ (by positivity : (Fintype.card ι : ℝ) ≠ 0)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [part_ae e hq [i] f,part_ae e hq [i] g] with x hx hy
  rw [Real.inner_apply]
  exact congrArg₂ (· * ·) hx hy

theorem part_inner (l : ℕ) (f g : CubeL2 d) :
    (∑ p : Fin l → ι, ⟪part e hq (List.ofFn p) f,part e hq (List.ofFn p) g⟫) =
      (Fintype.card ι : ℝ)^l * ⟪f,g⟫ := by
  induction l generalizing f g with
  | zero => simp [part_nil]
  | succ l ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (l+1) => ι)),Fintype.sum_prod_type,
      pow_succ,mul_assoc,← part_step e hq,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ih]
    refine Finset.sum_congr rfl fun p _ => ?_
    have he : List.ofFn ((Fin.consEquiv (fun _ : Fin (l+1) => ι)) (i,p)) =
        [i] ++ List.ofFn p := by simp [List.ofFn_succ]
    rw [he,part_append,part_append]

theorem part_energy (l : ℕ) (f : CubeL2 d) :
    (∑ p : Fin l → ι, ‖part e hq (List.ofFn p) f‖^2) = (Fintype.card ι : ℝ)^l * ‖f‖^2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact part_inner e hq l f f

end AHT.Common.Support
