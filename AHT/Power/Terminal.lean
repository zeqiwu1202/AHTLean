import AHT.Power.EdgeRates

/-!
# Terminal comparison for the canonical statistic

Either terminal argument takes three inputs on a realized sample. The
band count controls the diagonal. The other two vector or directional
events are left explicit, so their failure probabilities can be estimated
independently of the deterministic comparison.
-/

namespace AHT.Power

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {n L : ℕ} {Ω E S X : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
  [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure S} [IsProbabilityMeasure ν]
  {K : Kernel S ℝ} [IsMarkovKernel K] {H : Set (X → ℝ)}
  {w : S → E} {a : S → X} {Z : Fin n → Ω → S × ℝ} {τ F G d M J T t : ℝ}

def residuals (ν : Measure S) (K : Kernel S ℝ) (w : S → E) (a : S → X)
    (τ : ℝ) (Z : Fin n → Ω → S × ℝ) (ω : Ω) (f : X → ℝ) :=
  centered ν K w a τ f ∘ (fun i => Z i ω)

def smoothError (n : ℕ) (G M J T r : ℝ) :=
  2 * (M * J + |(n:ℝ)-1| * (r * T)) + 2 * (G^2 * M + n * r^2)

def roughError (n : ℕ) (G M T t r : ℝ) :=
  T*t + (2*(G+1) * (G*M + n*r) + 2 * (G^2*M + n*r^2))

variable (A : Tree H)

omit [MeasurableSpace Ω] in
theorem Tree.smooth_terminal (hw : Instruments ν w) (h : BoundedDensity K F)
    (hF : 0 ≤ F) (ha : Measurable a) (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (hG : 0 ≤ G) (hg : ∀ s, ‖w s‖ ≤ G) (hn : 0 < n) (hd : 0 < d)
    (f : H) (hf : Measurable f.val) (ω : Ω)
    (hM : ∑ i, (A.band L f).hit a (Z i ω) ≤ M)
    (hJ : 0 ≤ J) (hdir : ∀ i, |⟪w (Z i ω).1,rest
      (residuals ν K w a τ Z ω (A.lower L f)) i⟫| ≤ J)
    (ht : ‖∑ i, residuals ν K w a τ Z ω (A.lower L f) i‖ ≤ T) :
    canonical ν K w a τ Z d ω (A.lower L f) - canonical ν K w a τ Z d ω f.val ≤
      smoothError n G M J T (F*eta L) / (n*d) := by
  have hm := (A.band L f).gap hw h hF ha hf hτ (eta_pos L).le (A.width L f)
    (A.member L f) (fun i => Z i ω) hG hg hM
  have hl := hm.lower hJ hdir ht
  unfold canonical
  rw [← sub_div]
  have hneg := neg_le_neg hl
  rw [neg_sub,neg_neg] at hneg
  exact div_le_div_of_nonneg_right hneg (by positivity)

theorem Instruments.centered_norm (hw : Instruments ν w) (K : Kernel S ℝ)
    [IsMarkovKernel K] (ha : Measurable a) (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (hg : ∀ s, ‖w s‖ ≤ G) {f : X → ℝ} (hf : Measurable f) (z : S × ℝ) :
    ‖centered ν K w a τ f z‖ ≤ G+1 := by
  refine (norm_sub_le _ _).trans (add_le_add ?_ (hw.moment_norm K ha hf hτ))
  rw [norm_smul,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) (quantile_bound hτ _ _)).trans (hg _)

omit [MeasurableSpace Ω] in
theorem Tree.rough_terminal (hw : Instruments ν w) (h : BoundedDensity K F)
    (hF : 0 ≤ F) (ha : Measurable a) (hτ : τ ∈ Set.Icc (0:ℝ) 1)
    (hG : 0 ≤ G) (hg : ∀ s, ‖w s‖ ≤ G) (hn : 0 < n) (hd : 0 < d)
    (f : H) (hf : Measurable f.val) (ω : Ω)
    (hM : ∑ i, (A.band L f).hit a (Z i ω) ≤ M)
    (hT : 0 ≤ T) (ht : ‖∑ i, residuals ν K w a τ Z ω f.val i‖ +
      ‖∑ i, residuals ν K w a τ Z ω (A.lower L f) i‖ ≤ T)
    (ht' : ‖∑ i, (residuals ν K w a τ Z ω f.val i -
      residuals ν K w a τ Z ω (A.lower L f) i)‖ ≤ t) :
    |canonical ν K w a τ Z d ω (A.lower L f) - canonical ν K w a τ Z d ω f.val| ≤
      roughError n G M T t (F*eta L) / (n*d) := by
  have hm := (A.band L f).gap hw h hF ha hf hτ (eta_pos L).le (A.width L f)
    (A.member L f) (fun i => Z i ω) hG hg hM
  have hb (i : Fin n) : ‖residuals ν K w a τ Z ω (A.lower L f) i‖ ≤ G+1 :=
    hw.centered_norm K ha hτ hg (A.band L f).lo_meas _
  have hl := hm.difference (by positivity) hb hT ht ht'
  unfold canonical
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)*d),abs_sub_comm]
  exact div_le_div_of_nonneg_right hl (by positivity)

def countThreshold (F : ℝ) (n L : ℕ) := (F+1) * n * eta L

def negativeBad (U : Ω → (X → ℝ) → ℝ) (H : Set (X → ℝ)) (r : ℝ) :=
  {ω | ∃ f : H, r < -U ω f.val}

def absoluteBad (U : Ω → (X → ℝ) → ℝ) (H : Set (X → ℝ)) (r : ℝ) :=
  {ω | ∃ f : H, r < |U ω f.val|}

variable {D q R b e : ℝ}

/-- Combine a bound on the terminal endpoints and the terminal
replacement with the actual band-count probability. -/
theorem Tree.terminal_union
    (hc : Real.log (Fintype.card (A.Node L)) ≤ D * eta L ^ (-q))
    (ha : Measurable a) (hm : ∀ i, Measurable (Z i)) (hi : iIndepFun Z P)
    (hz : ∀ i, P.map (Z i) = ν ⊗ₘ K) (h : BoundedDensity K F) (hF : 0 ≤ F)
    (U : Ω → (X → ℝ) → ℝ) (V : Set Ω)
    (hend : P.real {ω | ∃ f, b < -U ω (A.lower L f)} ≤ R)
    (herr : ∀ ω ∉ V, ∀ f, ∑ i, (A.band L f).hit a (Z i ω) ≤ countThreshold F n L →
      U ω (A.lower L f) - U ω f.val ≤ e) :
    P.real (negativeBad U H (b+e)) ≤ R +
      (Real.exp (D * eta L ^ (-q) - countRate F * (n * eta L)) + P.real V) := by
  have hp := A.terminal_band a Z L hc ha hm hi hz h hF
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans ((measureReal_union_le _ _).trans
    (add_le_add hend ((measureReal_union_le _ _).trans (add_le_add hp (le_refl _)))))
  rintro ω ⟨f,hf⟩
  by_contra hn
  have h₁ : -U ω (A.lower L f) ≤ b := le_of_not_gt fun ht => hn (.inl ⟨f,ht⟩)
  have h₂ := herr ω (fun ht => hn (.inr (.inr ht))) f
    (le_of_not_gt fun ht => hn (.inr (.inl ⟨f,ht⟩)))
  linarith

/-- A one-sided tail at each lower endpoint, as needed in the rough regime. -/
theorem Tree.endpoint_one_sided (U : Ω → (X → ℝ) → ℝ)
    (hc : Real.log (Fintype.card (A.Node L)) ≤ D * eta L ^ (-q))
    (hend : ∀ f, P.real {ω | b < -U ω (A.lower L f)} ≤ Real.exp (-t)) :
    P.real {ω | ∃ f, b < -U ω (A.lower L f)} ≤ Real.exp (D * eta L ^ (-q) - t) := by
  let E (j : A.Node L) := {ω | b < -U ω (A.lower L (A.rep L j))}
  refine (measureReal_mono ?_ (measure_ne_top P _)).trans (entropy_union P E hc
    (fun j => hend (A.rep L j)))
  rintro ω ⟨f,hf⟩
  apply Set.mem_iUnion.mpr
  refine ⟨A.node L f,?_⟩
  simpa only [E,Set.mem_setOf_eq,A.lower_eq le_rfl (A.node_rep _ (A.node L f))] using hf

end
end AHT.Power
