import AHT.Size.Coupling

/-!
# A probability-space extension for Lemma B.11

The affine draw is uniform on the observed subinterval. Its conditional
CDF recovers the row probabilities, including the degenerate endpoints.
-/

open Filter Set MeasureTheory ProbabilityTheory Real
noncomputable section
namespace AHT.Size.Coupling

def uniform : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

instance : IsProbabilityMeasure uniform where
  measure_univ := by rw [uniform, Measure.restrict_apply_univ, volume_Ioc]; simp

def threshold (p u : ℝ) : Bool := if u ∈ Ioc (0 : ℝ) p then true else false

def mix (p a b : ℝ) := p * a + (1 - p) * b

theorem mix_range {p a b : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : mix p a b ∈ Icc (0 : ℝ) 1 := by
  have hp' := sub_nonneg.mpr hp.2
  exact ⟨add_nonneg (mul_nonneg hp.1 ha.1) (mul_nonneg hp' hb.1),
    (add_le_add (mul_le_of_le_one_right hp.1 ha.2) (mul_le_of_le_one_right hp' hb.2)).trans
      (by linarith)⟩

theorem integrate_draw {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (f : Bool → ℝ) :
    (∫ u, f (threshold p u) ∂uniform) = mix p (f true) (f false) := by
  have hs : uniform.real (Ioc 0 p) = p := by
    rw [uniform, measureReal_def, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc_right hp.2), volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hp.1]
  have he (u : ℝ) : f (threshold p u) =
      (Ioc 0 p).indicator (fun _ => f true - f false) u + f false := by
    by_cases h : u ∈ Ioc (0 : ℝ) p <;> simp [threshold, h]
  simp_rw [he]
  rw [integral_add ((integrable_const _).indicator measurableSet_Ioc) (integrable_const _),
    integral_indicator_const _ measurableSet_Ioc, hs, integral_const, probReal_univ, one_smul,
    smul_eq_mul, mix]
  ring

def row (p τ : ℝ) (b : Bool) := if b then afterSuccess p τ else afterFailure p τ

theorem row_range {p τ : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (ht : τ ∈ Icc (0 : ℝ) 1) (b : Bool) :
    row p τ b ∈ Icc (0 : ℝ) 1 := by
  cases b
  · exact (kernel hp ht).2.1
  · exact (kernel hp ht).1

theorem mix_row {p τ : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (ht : τ ∈ Icc (0 : ℝ) 1) (a b : ℝ) :
    mix p (mix (row p τ true) a b) (mix (row p τ false) a b) = mix τ a b := by
  have he := congrArg (fun z => z * (a-b)) (marginal hp ht)
  simp only [mix, row, if_true, Bool.false_eq_true, if_false]
  dsimp only at he
  linarith only [he]

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W] {P : Measure Ω}
  [IsProbabilityMeasure P] {X : Ω → W} {A B : Ω → Bool} {p : W → ℝ} {τ : ℝ}

/-- Conditional Bernoulli law formulated via test functions taking values
in the unit interval. X represents the instrument. -/
structure Conditional (P : Measure Ω) (X : Ω → W) (A : Ω → Bool) (p : W → ℝ) : Prop where
  mx : Measurable X
  ma : Measurable A
  mp : Measurable p
  range : ∀ w, p w ∈ Icc (0 : ℝ) 1
  test : ∀ f : W × Bool → ℝ, Measurable f → (∀ x, f x ∈ Icc (0 : ℝ) 1) →
    (∫ ω, f (X ω, A ω) ∂P) = ∫ ω, mix (p (X ω)) (f (X ω,true)) (f (X ω,false)) ∂P

def draw (p : ℝ) (a : Bool) (v : ℝ) := if a then p*v else p+(1-p)*v

def Ustar (X : Ω → W) (A : Ω → Bool) (p : W → ℝ) (z : Ω × ℝ) :=
  draw (p (X z.1)) (A z.1) z.2

def star (X : Ω → W) (A : Ω → Bool) (p : W → ℝ) (τ : ℝ) (z : Ω × ℝ) :=
  if Ustar X A p z ≤ τ then true else false

theorem Conditional.support (h : Conditional P X A p) :
    ∀ᵐ ω ∂P, 0 < (if A ω then p (X ω) else 1 - p (X ω)) := by
  let f (z : W × Bool) : ℝ :=
    if (if z.2 then p z.1 else 1-p z.1) ≤ 0 then 1 else 0
  have hm : Measurable f := by
    have hh : Measurable (fun z : W × Bool => if z.2 then p z.1 else 1 - p z.1) := Measurable.ite (measurableSet_eq_fun (measurable_snd (α := W) (β := Bool))
      (measurable_const (a := true))) (h.mp.comp measurable_fst)
      (measurable_const.sub (h.mp.comp measurable_fst))
    exact Measurable.ite (measurableSet_le hh measurable_const) measurable_const measurable_const
  have hb (z) : f z ∈ Icc (0:ℝ) 1 := by unfold f; split_ifs <;> simp
  have hi : Integrable (fun ω => f (X ω,A ω)) P := by
    refine (integrable_const (1:ℝ)).mono' (hm.comp (h.mx.prodMk h.ma)).aestronglyMeasurable
      (.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (hb _).1]
    exact (hb _).2
  have hz (w) : mix (p w) (f (w,true)) (f (w,false)) = 0 := by
    have hw := h.range w
    simp only [mix,f,if_true,Bool.false_eq_true,if_false]
    split_ifs <;> linarith [hw.1,hw.2]
  have he := h.test f hm hb
  simp only [hz,integral_zero] at he
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => (hb _).1) hi).mp he] with ω hω
  by_contra! hn
  change f (X ω,A ω) = 0 at hω
  simp [f,hn] at hω

theorem draw_threshold {r v : ℝ} {a : Bool}
    (hs : 0 < (if a then r else 1-r)) (hv : v ∈ Ioc (0:ℝ) 1) (τ : ℝ) :
    (if draw r a v ≤ τ then true else false) = threshold (row r τ a) v := by
  cases a
  · have hp : 0 < 1-r := hs
    simp only [draw,row,Bool.false_eq_true,if_false,afterFailure,threshold,mem_Ioc,hv.1,true_and,
      le_div_iff₀ hp]
    rcases le_total r τ with h|h
    · rw [min_eq_left h]
      congr 1
      exact propext (by constructor <;> intro hh <;> linarith)
    · rw [min_eq_right h,if_neg (by nlinarith [mul_pos hp hv.1]),if_neg (by nlinarith [mul_pos hp hv.1])]
  · have hp : 0 < r := hs
    simp only [draw,row,if_true,afterSuccess,threshold,mem_Ioc,hv.1,true_and,le_div_iff₀ hp,
      le_min_iff,mul_le_of_le_one_left hp.le hv.2,true_and,mul_comm r v]

theorem Conditional.recover (h : Conditional P X A p) :
    ∀ᵐ z ∂P.prod uniform, star X A p (p (X z.1)) z = A z.1 := by
  have hu : ∀ᵐ v ∂uniform, v ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.support,
    Measure.quasiMeasurePreserving_snd.ae hu] with z hs hv
  simp only [star,Ustar,draw]
  by_cases ha : A z.1 = false
  · rw [ha] at hs
    have hp : 0 < 1-p (X z.1) := hs
    simp [ha,not_le.mpr (lt_add_of_pos_right (p (X z.1)) (mul_pos hp hv.1))]
  · simp [Bool.eq_true_of_not_eq_false ha,mul_le_of_le_one_right (h.range (X z.1)).1 hv.2]

theorem measurable_row (τ : ℝ) : Measurable (fun y : ℝ × Bool => row y.1 τ y.2) := by
  unfold row afterSuccess afterFailure
  exact Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    (by fun_prop) (by fun_prop)

omit [IsProbabilityMeasure P] in
theorem Conditional.star_meas (h : Conditional P X A p) (τ : ℝ) :
    Measurable (star X A p τ) := by
  have mp := (h.mp.comp h.mx).comp (measurable_fst : Measurable (fun z : Ω × ℝ => z.1))
  have mu : Measurable (Ustar X A p) :=
    Measurable.ite (measurableSet_eq_fun (h.ma.comp measurable_fst) measurable_const)
      (mp.mul measurable_snd) (mp.add ((measurable_const.sub mp).mul measurable_snd))
  exact Measurable.ite (measurableSet_le mu measurable_const) measurable_const measurable_const

def averaged (p : W → ℝ) (τ : ℝ) (f : (W × Bool) × Bool → ℝ) (z : W × Bool) :=
  mix (row (p z.1) τ z.2) (f (z,true)) (f (z,false))

theorem Conditional.joint (h : Conditional P X A p) (ht : τ ∈ Icc (0 : ℝ) 1)
    (f : (W × Bool) × Bool → ℝ) (hf : Measurable f) (hb : ∀ z, f z ∈ Icc (0 : ℝ) 1) :
    (∫ z, f ((X z.1, A z.1), star X A p τ z) ∂P.prod uniform) =
      ∫ ω, mix (p (X ω)) (averaged p τ f (X ω,true)) (averaged p τ f (X ω,false)) ∂P := by
  have hm : Measurable (averaged p τ f) := by
    have hr := (measurable_row τ).comp
      (((h.mp.comp measurable_fst).prodMk measurable_snd) :
        Measurable (fun z : W × Bool => (p z.1,z.2)))
    unfold averaged mix
    exact (hr.mul (hf.comp (measurable_id.prodMk measurable_const))).add
      ((measurable_const.sub hr).mul (hf.comp (measurable_id.prodMk measurable_const)))
  have ha : ∀ z, averaged p τ f z ∈ Icc (0 : ℝ) 1 :=
    fun z => mix_range (row_range (h.range _) ht _) (hb _) (hb _)
  have hi : Integrable (fun z : Ω × ℝ => f ((X z.1, A z.1), star X A p τ z)) (P.prod uniform) := by
    have hm' := hf.comp (((h.mx.prodMk h.ma).comp measurable_fst).prodMk (h.star_meas τ))
    refine (integrable_const (1 : ℝ)).mono' hm'.aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hb _).1]
    exact (hb _).2
  rw [integral_prod _ hi, ← h.test (averaged p τ f) hm ha]
  refine integral_congr_ae ?_
  filter_upwards [h.support] with ω hω
  refine Eq.trans ?_ (integrate_draw (row_range (h.range (X ω)) ht (A ω)) (fun b => f ((X ω,A ω),b)))
  refine integral_congr_ae ?_
  filter_upwards [show ∀ᵐ v ∂uniform, v ∈ Ioc (0:ℝ) 1 from ae_restrict_mem measurableSet_Ioc] with v hv
  exact congrArg (fun b => f ((X ω,A ω),b)) (draw_threshold hω hv τ)

theorem Conditional.expected_mismatch (h : Conditional P X A p)
    (ht : τ ∈ Icc (0 : ℝ) 1) :
    (∫ z, (if A z.1 = star X A p τ z then (0:ℝ) else 1) ∂P.prod uniform) =
      ∫ ω, |p (X ω) - τ| ∂P := by
  let f := fun z : (W × Bool) × Bool => if z.1.2 = z.2 then (0:ℝ) else 1
  have hf : Measurable f := Measurable.ite (measurableSet_eq_fun measurable_fst.snd measurable_snd)
    measurable_const measurable_const
  have hb : ∀ z, f z ∈ Icc (0 : ℝ) 1 := by intro z; unfold f; split <;> simp
  refine (h.joint ht f hf hb).trans ?_
  refine integral_congr_ae (.of_forall fun ω => ?_)
  simp only [averaged, f, row, mix, Bool.false_eq_true, Bool.true_eq_false, if_true,
    if_false, mul_zero, mul_one, add_zero, zero_add]
  exact mismatch (h.range _) ht

/-- Conditional CDF of U* at every cutoff in [0,1], tested jointly with W. -/
theorem Conditional.uniform_cdf (h : Conditional P X A p) (ht : τ ∈ Icc (0:ℝ) 1)
    (f : W × Bool → ℝ) (hf : Measurable f) (hb : ∀ x, f x ∈ Icc (0:ℝ) 1) :
    (∫ z, f (X z.1, star X A p τ z) ∂P.prod uniform) =
      ∫ ω, mix τ (f (X ω,true)) (f (X ω,false)) ∂P := by
  let g := fun z : (W × Bool) × Bool => f (z.1.1,z.2)
  have hg : Measurable g := hf.comp (measurable_fst.fst.prodMk measurable_snd)
  refine (h.joint ht g hg (fun _ => hb _)).trans ?_
  exact integral_congr_ae (.of_forall fun ω => mix_row (h.range (X ω)) ht _ _)

theorem Conditional.law (h : Conditional P X A p) (ht : τ ∈ Icc (0 : ℝ) 1)
    (hB : Conditional P X B (fun _ => τ)) :
    IdentDistrib (fun z => (X z.1, star X A p τ z)) (fun ω => (X ω, B ω)) (P.prod uniform) P := by
  classical
  have hm : Measurable (fun z => (X z.1, star X A p τ z)) := (h.mx.comp (measurable_fst : Measurable (fun z : Ω × ℝ => z.1))).prodMk (h.star_meas τ)
  have hm' := h.mx.prodMk hB.ma
  refine ⟨hm.aemeasurable, hm'.aemeasurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hm hs, Measure.map_apply hm' hs]
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P.prod uniform) _),
    ← ENNReal.ofReal_toReal (measure_ne_top P _)]
  congr 1
  let f := s.indicator (fun _ => (1 : ℝ))
  have hf : Measurable f := measurable_const.indicator hs
  have hb (x : W × Bool) : f x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ s <;> simp [f, hx]
  have he := (h.uniform_cdf ht f hf hb).trans (hB.test _ hf hb).symm
  rw [← measureReal_def, ← measureReal_def, ← integral_indicator_one (hs.preimage hm),
    ← integral_indicator_one (hs.preimage hm')]
  exact he


/-- The common extension consists of independent copies of the original
observation and its auxiliary uniform variate. -/
def extension (P : Measure Ω) (n : ℕ) := Measure.pi (fun _ : Fin n => P.prod uniform)

theorem Conditional.sample_law (h : Conditional P X A p) (ht : τ ∈ Icc (0 : ℝ) 1)
    (hB : Conditional P X B (fun _ => τ)) (n : ℕ) :
    IdentDistrib (fun z : Fin n → Ω × ℝ => fun i => (X (z i).1, star X A p τ (z i)))
      (fun z : Fin n → Ω × ℝ => fun i => (X (z i).1, B (z i).1))
      (extension P n) (extension P n) := by
  let f := fun z : Ω × ℝ => (X z.1, star X A p τ z)
  let g := fun ω => (X ω, B ω)
  have hf : Measurable f := (h.mx.comp measurable_fst).prodMk (h.star_meas τ)
  have hg : Measurable g := h.mx.prodMk hB.ma
  let μ := fun _ : Fin n => P.prod uniform
  let U := fun i : Fin n => f ∘ (Function.eval i : (Fin n → Ω × ℝ) → Ω × ℝ)
  let V := fun i : Fin n => (g ∘ Prod.fst) ∘ (Function.eval i : (Fin n → Ω × ℝ) → Ω × ℝ)
  have he (i : Fin n) : IdentDistrib (U i) (V i) (Measure.pi μ) (Measure.pi μ) := by
    have hv := measurePreserving_eval μ i
    have ht' : (P.prod uniform).map f = P.map g := (h.law ht hB).map_eq
    refine ⟨(hf.comp hv.measurable).aemeasurable,
      ((hg.comp measurable_fst).comp hv.measurable).aemeasurable, ?_⟩
    unfold U V
    rw [← Measure.map_map hf hv.measurable, ← Measure.map_map (hg.comp measurable_fst) hv.measurable,
      hv.map_eq]
    unfold μ
    rw [ht', ← Measure.map_map hg measurable_fst, measurePreserving_fst.map_eq]
  exact IdentDistrib.pi he
    (iIndepFun_pi (μ := μ) (X := fun _ => f) (fun _ => hf.aemeasurable))
    (iIndepFun_pi (μ := μ) (X := fun _ => g ∘ Prod.fst)
      (fun _ => (hg.comp measurable_fst).aemeasurable))

end AHT.Size.Coupling
