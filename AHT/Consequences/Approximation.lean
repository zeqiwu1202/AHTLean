import AHT.Size.Comparator
import AHT.UpperBound.Lipschitz

/-! # Null approximation via a single structural witness -/

namespace AHT.Consequences
noncomputable section

open MeasureTheory

variable {I H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {D : Design H X W Z} {B C : ℝ}

theorem null_moment {μ : Measure Z} [IsProbabilityMeasure μ]
    (F : D.ConditionalDensity μ B) (hB : 0 ≤ B)
    {h φ : H} (hh : D.moment μ h = 0)
    (hx : MemLp (D.eval φ - D.eval h) 2 (μ.map D.x)) :
    ‖D.moment μ φ‖ ≤ B * ‖hx.toLp _‖ := by
  have hm : MeasurePreserving D.x μ (μ.map D.x) := ⟨D.x_meas,rfl⟩
  have hl := F.moment_lipschitz φ h hB (hx.comp_measurePreserving hm)
  rw [hh,sub_zero] at hl
  exact hl.trans_eq (congrArg (B * ·) (Lp.norm_compMeasurePreserving (hx.toLp _) hm))

theorem null_approximation {μ : I → Measure Z} [∀ p, IsProbabilityMeasure (μ p)]
    (F : ∀ p, D.ConditionalDensity (μ p) B) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (T : ℕ → Set H) (hT : ∀ k, 1 ≤ k → (T k).Nonempty)
    (hn : ∀ k l, 1 ≤ k → k ≤ l → T k ⊆ T l)
    (ha : ∀ p k, 1 ≤ k → ∃ h, D.moment (μ p) h = 0 ∧ ∃ φ ∈ T k,
      ∃ hx : MemLp (D.eval φ - D.eval h) 2 ((μ p).map D.x),
        ‖hx.toLp _‖ ≤ C * (k:ℝ)^(-(3/4:ℝ))) :
    Size.Comparator.Sieves D μ T (B*C) := by
  refine ⟨mul_nonneg hB hC,hT,hn,?_⟩
  intro p k hk
  obtain ⟨h,hh,φ,hφ,hx,he⟩ := ha p k hk
  rw [mul_assoc]
  refine le_trans ?_ ((null_moment (F p) hB hh hx).trans (mul_le_mul_of_nonneg_left he hB))
  exact csInf_le ⟨0,by rintro _ ⟨g,_,rfl⟩; exact norm_nonneg _⟩ ⟨φ,hφ,rfl⟩

theorem exact_null {μ : I → Measure Z} [∀ p, IsProbabilityMeasure (μ p)]
    (H₀ : Classes H) (hn : ∀ p, H₀.isNull (D.moment (μ p))) :
    Size.Comparator.Sieves D μ (fun _ => H₀.restricted) 0 := by
  refine ⟨le_rfl,fun _ _ => H₀.inhabited,fun _ _ _ _ => Set.Subset.rfl,?_⟩
  intro p k _
  obtain ⟨_,_,_,hz⟩ := H₀.null_attains_zero _ (hn p)
  rw [zero_mul]
  exact hz.le

end
end AHT.Consequences
