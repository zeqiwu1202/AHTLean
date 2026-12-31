import AHT.Common.Pairing.CubeIso

/-! # Continuity of the local forms in the permutation labels -/

namespace AHT.Common.Pairing.Grid
noncomputable section

open MeasureTheory Set AHT.Common.Support AHT.LowerBound.Bump Address Filter

variable {d q d' r : ℕ} {ι : Type} (e : ι ≃ (Fin d → Fin q)) (hq : 1 < q)
    (g : ι ≃ (Fin d' → Fin r)) (hr : 1 < r)
    [MeasurableSpace ι] [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace (Equiv.Perm ι)] [DiscreteTopology (Equiv.Perm ι)]

theorem continuous_pairing (x : Point d) :
    Continuous (fun t => (pairing e hq g hr t).toFun x) := by
  simp only [pairing_apply]
  exact (continuous_coding g hr).comp (continuous_route.comp
    (continuous_id.prodMk (continuous_const (y := decode e hq x))))

def form (f : Point d → ℝ) (h : Point d' → ℝ) (t : PermTree ι) :=
  ∫ x, h ((pairing e hq g hr t).toFun x) * f x ∂uniformCube d

theorem continuous_form {f : Point d → ℝ} {h : Point d' → ℝ}
    (hf : Integrable f (uniformCube d)) (hh : Continuous h) :
    Continuous (form e hq g hr f h) := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : Point d')) (b := 1)).exists_bound_of_continuousOn
    hh.continuousOn
  unfold form
  refine continuous_of_dominated (bound := fun x => C * ‖f x‖) ?_ ?_
    (hf.norm.const_mul C) (Eventually.of_forall fun x =>
      (hh.comp (continuous_pairing e hq g hr x)).mul continuous_const)
  · exact fun t => (hh.measurable.comp
      (pairing e hq g hr t).forward.measurable).aestronglyMeasurable.mul hf.aestronglyMeasurable
  · intro t
    exact Eventually.of_forall fun x => by
      rw [norm_mul,pairing_apply]
      exact mul_le_mul_of_nonneg_right
        (hC _ ⟨fun i => (coding_range g hr _ i).1,fun i => (coding_range g hr _ i).2⟩)
        (norm_nonneg _)

def localMatrix {m n : ℕ} (f : Fin n → Point d → ℝ) (h : Fin m → Point d' → ℝ)
    (t : PermTree ι) : Mat m n :=
  Matrix.of fun a b => form e hq g hr (f b) (h a) t

theorem continuous_localMatrix {m n : ℕ} {f : Fin n → Point d → ℝ}
    {h : Fin m → Point d' → ℝ} (hf : ∀ b, Integrable (f b) (uniformCube d))
    (hh : ∀ a, Continuous (h a)) :
    Continuous (localMatrix e hq g hr f h) :=
  continuous_matrix fun a b => continuous_form e hq g hr (hf b) (hh a)

end
end AHT.Common.Pairing.Grid
