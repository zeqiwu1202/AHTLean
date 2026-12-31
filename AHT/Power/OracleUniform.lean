import AHT.Power.SelectedModel

/-!
# B.14 Step 1, both ranges of the smoothness parameters
-/

namespace AHT.Power.Model
noncomputable section
open Real MeasureTheory Filter Blocks Empirical
open scoped RealInnerProductSpace

universe u
variable {P I X W : Type*} {Z : Type u} [MeasurableSpace X] [MeasurableSpace W]
  [MeasurableSpace Z] {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
  {H : Classes I} {R : RES.Scan P} {s : Smoothness} {G : RES.Family R
    (fun p => (law p : Measure Z))} {C C₁ c b₀ B : ℝ}
  (M : Model D H G s C C₁ c b₀ B)

theorem oracle_finite (ext : Inputs D G s) (hsw : ratio s ≤ s.w) :
    ∀ᶠ m in atTop, (experiment D H law).high (M.alternative m) M.oracleEvent := by
  obtain ⟨A,hA,hmean⟩ := M.mean_uniform ext
  have hG := mul_nonneg M.hC (sqrt_nonneg R.D)
  filter_upwards [eventually_ge_atTop (12*A+C₁*b₀^(-s.w)),
    eventually_ge_atTop (4*(C*√R.D)+C₁*b₀^(-s.w))] with m h₁ h₂
  apply (experiment D H law).high_mono (hmean (M.alternative m))
  filter_upwards [M.selected m,Selection.grid R s M.hw,effective_rate s,
    eventually_gt_atTop (0:ℕ)] with n hsel hgrid he hn
  intro p hp z hz i hi
  have hd := s.positive hn
  have hj : 0 < (R.dimension s n:ℝ) := by exact_mod_cast (R.Jpos n (R.chosen s n))
  have hn' : 0 < (n:ℝ) := by positivity
  have hs := hsel p hp i hi
  have h₁' := (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr h₁) hd.le).trans hs
  have h₂' := (mul_le_mul_of_nonneg_right (le_sub_iff_add_le.mpr h₂) hd.le).trans hs
  have hb := grid_bound hn' s.wpos hsw hgrid.2
  rw [← he] at hb
  have hdev := (deviation_projection (M.Y n p).A (M.Y n p).T i z).trans (hz i hi)
  change ‖mean D (M.Y n p).instrument i z -
    population D (law p : Measure Z) (M.Y n p).instrument i‖ ≤ _ at hdev
  rw [(M.Y n p).pop_eq (M.F p) M.hC R.hD.le] at hdev
  have he' : M.size n p i ≤ ‖mean D (M.Y n p).instrument i z‖ +
      A*(s.δ n + √(R.dimension s n / n : ℝ)) := by
    let v := mean D (M.Y n p).instrument i z
    let y := projected (M.F p) (M.Y n p).instrument (D.eval i)
    have hh := norm_sub_le v (v-y)
    rw [sub_sub_cancel] at hh
    exact hh.trans (add_le_add le_rfl hdev)
  exact (finite_signal hn' hj hd hA.le hG (norm_nonneg _) h₁' h₂' he' hb D.level).trans
    (oracle_diagonal D ((M.Y n p).bound M.hC R.hD.le) z i hn)

variable [Nonempty X]

theorem oracle_chain (ext : Inputs D G s) (hsw : s.w < ratio s) :
    ∀ᶠ m in atTop, (experiment D H law).high (M.alternative m) M.oracleEvent := by
  obtain ⟨C',hc',he⟩ := M.entropy
  obtain ⟨D₀,hd,hh⟩ := effective_class s hc' he
  have hg : ∀ᶠ n : ℕ in atTop, rate n (ratio s) s.w ^ (-(1/s.w)) ≤ R.dimension s n ∧
      (R.dimension s n : ℝ) ≤ 2 * rate n (ratio s) s.w ^ (-(1/s.w)) :=
    (Selection.grid R s M.hw).mono fun _ h => ⟨h.1,h.2.le⟩
  have hlin := adaptive_linear D H (fun p : P => Lp ℝ 2 (law p : Measure Z)) law
    (fun p => D.moment (law p : Measure Z)) M.F s.hw hsw M.hB hd R.hD.le M.hC M.h₁
    M.hc M.hb hh M.S M.hs (fun n _ => R.dimension s n)
    (hg.mono fun _ h _ => h) (fun n p => (M.Y n p).coordinates) ext.bousquet
    (ext.hanOne _ (le_max_left _ _)) ext.vdw
  have hQ : ∀ᶠ n in atTop, ∀ p, StronglyMeasurable (M.Y n p).instrument ∧
      (∀ y, ‖(M.Y n p).instrument y‖ ≤ max 1 (C*√R.D) * √(R.dimension s n)) ∧
      (∀ v, (∫ z, ⟪v,(M.Y n p).instrument (D.w z)⟫^2 ∂(law p : Measure Z)) = ‖v‖^2) :=
    .of_forall fun n p => ⟨(M.Y n p).instrument_meas,fun y =>
      ((M.Y n p).bound M.hC R.hD.le y).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sqrt_nonneg _)),(M.Y n p).white⟩
  obtain ⟨_,gn⟩ := ext.gine
  have hsrc (n : ℕ) (p : P) : Source D (law p : Measure Z) (M.Y n p).instrument
      (max 1 (C*√R.D)) (R.K (R.dimension s n)) :=
    Source.of_frame (M.Y n p).A (M.Y n p).T.meas (M.Y n p).T.bound (M.Y n p).T.white
      (by simpa using (show (1:ℝ) ≤ R.K 1 by exact_mod_cast (R.extra 1 one_pos).le).trans (R.size 1 one_pos))
  have hcan := adaptive_canonical D (experiment D H law) M.F s.hw hsw M.hB hd
    (le_max_left 1 (C*√R.D)) hh M.S M.hs (R.dimension s) hg
    ⟨R.K,R.D,R.hD,R.extra,R.size⟩
    (fun n p => (M.Y n p).instrument) hQ hsrc ext.bousquet ext.hanOne ext.vdw gn
  filter_upwards [hlin,eventually_ge_atTop (1+C₁*b₀^(-s.w))] with m hm hm'
  have h₁ : (experiment D H law).high (M.alternative m)
      (fun n p => (linearFailure (M.F p) (M.S n p) (M.Y n p).instrument n)ᶜ) := by
    intro ε hε
    filter_upwards [hm ε hε,effective_rate s] with n hn heq
    intro p hp
    change m*s.δ n/c ≤ _ at hp
    rw [heq] at hp
    exact hn p hp
  apply (experiment D H law).high_mono ((experiment D H law).high_inter h₁
    (hcan (fun n => m*s.δ n/c) _ (by norm_num : (0:ℝ)<1/8)))
  filter_upwards [M.selected m,effective_rate s,eventually_ge_atTop (2:ℕ)] with n hsel he hn
  intro p hp z hz
  have hd := s.positive (show 0 < n by omega)
  have hsep : ∀ i ∈ M.S n p, s.δ n ≤ M.size n p i :=
    fun i hi => (le_mul_of_one_le_left hd.le (le_sub_iff_add_le.mpr hm')).trans (hsel p hp i hi)
  have hw := selected_instruments D (M.Y n p).instrument_meas
    ((M.Y n p).bound M.hC R.hD.le) (M.Y n p).white
  refine oracle_lower (M.F p) hw hn (R.Jpos ..) hd hsep hz.1 ?_
  rw [he]
  exact hz.2

theorem oracle_uniform (ext : Inputs D G s) :
    ∀ᶠ m in atTop, (experiment D H law).high (M.alternative m) M.oracleEvent := by
  rcases le_or_gt (ratio s) s.w with h | h
  · exact M.oracle_finite ext h
  · exact M.oracle_chain ext h

end
end AHT.Power.Model
