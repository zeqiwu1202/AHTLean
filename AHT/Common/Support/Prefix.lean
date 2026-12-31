import AHT.Common.Support.Matrix
import AHT.Common.BRS.Singular

/-! The retained frame in the raw procedure uses the first r columns,
even with a separate square root for the retained block. -/
noncomputable section
open MeasureTheory AHT.Common.BRS AHT.Raw AHT.Spectral AHT.Covariance
open ContinuousLinearMap
namespace AHT.Common.Support

variable {κ d j l : ℕ} {Z : Type} [MeasurableSpace Z] {ρ : Measure Z} [IsProbabilityMeasure ρ]
    {f : Z → Coords l} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (D : Dictionary κ d H)

theorem prefix_eval (h : j ≤ l) (y : Coords j) :
    D.frame l (includeFirst h y) = D.frame j y := by
  have hs (i : Fin l) : D.frame l (EuclideanSpace.single i 1) = D.col l i := by
    change ∑ a, (EuclideanSpace.single i (1:ℝ) : Coords l) a • D.col l a = _
    simp [EuclideanSpace.single,PiLp.single_apply,ite_smul]
  change D.frame l (∑ i : Fin j, y i • EuclideanSpace.single (Fin.castLE h i) 1) = _
  simp only [map_sum,map_smul,hs]
  rfl

theorem prefix_sub (h : j ≤ l) :
    Set.range (fun y => D.frame l (includeFirst h y)) ⊆ Set.range (D.frame j) := by
  rintro _ ⟨y,rfl⟩
  exact ⟨y,(prefix_eval D h y).symm⟩

theorem kept_sub (h : j ≤ l) (p : Positive ρ f) (he : cross ρ f f = 1) :
    Set.range (fun y => D.frame l (p.standard.kept (includeFirst h) y)) ⊆
      Set.range (D.frame j) := by
  rintro _ ⟨y,rfl⟩
  let u := (p.standard.sub (includeFirst h)).N y
  refine prefix_sub D h ⟨u,?_⟩
  change D.frame l (includeFirst h u) =
    D.frame l ((Raw.rootOf p.pos).P (includeFirst h u))
  rw [root_id p.pos he,one_apply]

theorem retained_aux {n : ℕ} (hn : 0 < n) : retained n ≤ 10*n := by
  unfold retained
  omega

theorem scalar_bounds {θ k : ℕ} {L : Type} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
    [CompleteSpace H] [CompleteSpace L] (E : Dictionary θ k L) {P : H →L[ℝ] L}
    {v c M : ℝ} (h : Good D E P v c M) {n : ℕ} (hn : 0 < n) :
    c ≤ minStretch (Geometry.compress (D.frame n) (E.frame (10*n)) P) * (n:ℝ)^v ∧
      minStretch (Geometry.compress (D.frame n) (E.frame (10*n)) P) * (n:ℝ)^v ≤ M := by
  have hb := h n hn (includeFirst (retained_aux hn)) (prefix_sub E _)
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm (x : ℝ) : x * decay v n * (n:ℝ)^v = x := by
    rw [decay,Real.rpow_neg hp.le,mul_assoc,inv_mul_cancel₀ (Real.rpow_pos_of_pos hp v).ne',
      mul_one]
  exact ⟨(hm c).symm.trans_le (mul_le_mul_of_nonneg_right hb.lower (by positivity)),
    (mul_le_mul_of_nonneg_right hb.upper (by positivity : 0 ≤ (n:ℝ)^v)).trans_eq (hm M)⟩

end AHT.Common.Support
