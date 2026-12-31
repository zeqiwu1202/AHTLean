import AHT.Common.Support.Operator

/-! The closed subspace of functions constant almost everywhere on a set. -/
noncomputable section
open MeasureTheory Filter Set Submodule
namespace AHT.Common.Kernel
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}

def cut (μ : Measure X) (s : Set X) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.restrict s) :=
  LinearMap.mkContinuous
    { toFun := fun f => ((Lp.memLp f).restrict s).toLp f
      map_add' := by
        intro f g
        exact (MemLp.toLp_congr ((Lp.memLp _).restrict s)
          (((Lp.memLp f).restrict s).add ((Lp.memLp g).restrict s))
          (ae_restrict_of_ae (Lp.coeFn_add f g))).trans (MemLp.toLp_add _ _)
      map_smul' := by
        intro c f
        exact (MemLp.toLp_congr ((Lp.memLp _).restrict s)
          (((Lp.memLp f).restrict s).const_smul c)
          (ae_restrict_of_ae (Lp.coeFn_smul c f))).trans (MemLp.toLp_const_smul _ _) }
    1 (fun f => by
      change ‖((Lp.memLp f).restrict s).toLp f‖ ≤ _
      rw [one_mul,Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (MemLp.coeFn_toLp _)]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ Measure.restrict_le_self))

theorem cut_ae (f : Lp ℝ 2 μ) : ⇑(cut μ s f) =ᵐ[μ.restrict s] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).restrict s)

variable [IsFiniteMeasure μ]

def ones (μ : Measure X) [IsFiniteMeasure μ] : Lp ℝ 2 μ :=
  (memLp_const (μ := μ) (p := 2) (1:ℝ)).toLp _

theorem ones_ae (μ : Measure X) [IsFiniteMeasure μ] :
    ⇑(ones μ) =ᵐ[μ] (fun _ => 1) := MemLp.coeFn_toLp _

def flat (μ : Measure X) [IsFiniteMeasure μ] (s : Set X) :=
  (ℝ ∙ ones (μ.restrict s)).comap (cut μ s).toLinearMap

theorem closed_flat : IsClosed ((flat μ s) : Set (Lp ℝ 2 μ)) :=
  (ℝ ∙ ones (μ.restrict s)).closed_of_finiteDimensional.preimage (cut μ s).continuous

theorem flat_iff (f : Lp ℝ 2 μ) :
    f ∈ flat μ s ↔ ∃ c : ℝ, ∀ᵐ x ∂μ.restrict s, f x = c := by
  rw [flat,Submodule.mem_comap,mem_span_singleton]
  constructor
  · rintro ⟨c,he⟩
    refine ⟨c,?_⟩
    change c • ones _ = cut μ s f at he
    filter_upwards [cut_ae (s := s) f,ones_ae (μ.restrict s),
      Lp.coeFn_smul c (ones (μ.restrict s))] with x hx hy hz
    rw [← hx,← he,hz,Pi.smul_apply,hy,smul_eq_mul,mul_one]
  · rintro ⟨c,he⟩
    refine ⟨c,Lp.ext ?_⟩
    filter_upwards [cut_ae (s := s) f,ones_ae (μ.restrict s),
      Lp.coeFn_smul c (ones (μ.restrict s)),he] with x hx hy hz h
    exact (hz.trans (by rw [Pi.smul_apply,hy,smul_eq_mul,mul_one])).trans (h.symm.trans hx.symm)

end AHT.Common.Kernel
