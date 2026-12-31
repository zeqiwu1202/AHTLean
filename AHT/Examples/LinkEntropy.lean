import AHT.Examples.RescaledLink
import AHT.Examples.Cube

/-! The single-index entropy exponent for the genuine Fourier ball.
The fixed one-dimensional entropy input is independent of the endpoint,
the scale, and the direction. -/

open MeasureTheory Real AHT.LowerBound AHT.Power
noncomputable section
namespace AHT.Examples.SingleIndex
open Bump Spectrum FourierSpace Dyadic

variable {n d : ℕ} {p γ R C L : ℝ} {hp : (d:ℝ) < 2*p}
    {P : Type*} {β : P → Point d} {y : P → Coeff d} {f : P → ℝ → ℝ}

def halfPoint (s : Half) : Cube 1 := ⟨line s,fun _ =>
  abs_le.mpr ⟨by change -(1:ℝ) ≤ s.val; linarith [s.property.1],s.property.2⟩⟩

theorem half_meas : Measurable halfPoint :=
  (measurable_pi_lambda _ (fun _ => measurable_subtype_coe)).subtype_mk

theorem fixed_half (hNP : NicklPoetscher) (hm : ((1:ℕ):ℝ) < 2*p) (hR : 0 ≤ R) :
    ∃ A : ℝ, 0 ≤ A ∧ entropy
      {g : Half → ℝ | ∃ z : Coeff 1, ‖z‖ ≤ R ∧ ∀ s : Half, value hm z (line s) = g s}
      A (1 / p) := by
  obtain ⟨A,hA,he⟩ := hNP 1 one_pos p hm R hR
  rw [Nat.cast_one] at he
  refine ⟨A,hA,?_⟩
  intro ε hε h1
  obtain ⟨c,hc⟩ := he ε hε h1
  let b : Cover {g : Half → ℝ | ∃ z : Coeff 1, ‖z‖ ≤ R ∧
      ∀ s : Half, value hm z (line s) = g s} ε := {
    Index := c.Index
    bracket := fun i => ⟨(c.bracket i).lo ∘ halfPoint,(c.bracket i).hi ∘ halfPoint,
      (c.bracket i).lo_meas.comp half_meas,(c.bracket i).hi_meas.comp half_meas⟩
    ordered := fun i s => c.ordered i (halfPoint s)
    width := fun i s => c.width i (halfPoint s)
    covers := by
      rintro g ⟨z,hz,heq⟩
      obtain ⟨i,hi,hj⟩ := c.covers _ ⟨z,hz,rfl⟩
      exact ⟨i,fun s => (hi (halfPoint s)).trans (heq s).le,
        fun s => (heq s).ge.trans (hj (halfPoint s))⟩ }
  exact ⟨b,hc⟩

theorem all_scales (hNP : NicklPoetscher) (e : Axes 1 n d)
    (hm : ((1:ℕ):ℝ) < 2*p) (hC : 0 < C) (hL : 0 ≤ L)
    (hi : IncrementBound hp R γ L) (hy : ∀ i, ‖y i‖ ≤ R)
    (hb : ∀ i, UnitOne (β i)) (hf : ∀ i, Represents hp (y i) (β i) (f i)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ σ : ℝ, |σ| = 1 → Local (along f σ) C γ A (1/p) := by
  obtain ⟨w⟩ := Kernel.exists_of_pos (by norm_num : 0 < (1:ℝ)/4)
  let K := projectionConstant n d p w
  have hK : 0 ≤ K := sqrt_nonneg _
  obtain ⟨A,hA,he⟩ := fixed_half hNP hm (show 0 ≤ K * L / (2*C) by positivity)
  refine ⟨A,hA,?_⟩
  intro σ hσ j
  apply entropy_mono he
  rintro _ ⟨i,rfl⟩
  obtain ⟨z,hz,h⟩ := local_link e w hm hi (hy i) (hb i) (hf i) hσ (eta_pos j) (eta_le_one j)
  have hη := eta_pos j
  have hr : 0 < radius C γ j := by unfold radius; positivity
  refine ⟨(radius C γ j)⁻¹ • z,?_,?_⟩
  · rw [norm_smul,norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div,div_le_iff₀ hr]
    apply hz.trans
    unfold radius K
    exact le_of_eq (by field_simp)
  intro s
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,h,piece,along,sub_zero,mul_one,inv_mul_eq_div]

theorem fourier_entropy [Nonempty P] (hNP : NicklPoetscher) (hd : 0 < d) (hR : 0 ≤ R)
    (hy : ∀ i, ‖y i‖ ≤ R) (hb : ∀ i, UnitOne (β i))
    (hf : ∀ i, Represents hp (y i) (β i) (f i)) :
    ∃ A : ℝ, 0 ≤ A ∧ entropy (Set.range fun i => value hp (y i) ∘ clip) A (1/p) := by
  let n := d-1
  let e : Axes 1 n d := Fintype.equivOfCardEq (by simp [n]; omega)
  let γ := min 1 ((p - (d:ℝ)/2)/2)
  have hg : 0 < γ := lt_min one_pos (by linarith)
  have hg' : γ < p - (d:ℝ)/2 := (min_le_right _ _).trans_lt (by linarith)
  have hm : ((1:ℕ):ℝ) < 2*p := (Nat.cast_le.mpr hd).trans_lt hp
  have hp' : 0 < p := by linarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨L,hL,hi⟩ := increments hd hp hg' hg (min_le_left _ _) hR
  let C := 1 + (constant hp * L + 2 * (constant hp * R))
  have hc := constant_nonneg hp
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨A,hA,he⟩ := all_scales hNP e hm hC hL hi hy hb hf
  have hhold : Holder f C γ := by
    intro i x z hx hz
    exact (link_regular hL hg hi (hy i) (hb i) (hf i) hx hz).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))
  have hsup (i : P) (x : ℝ) (hx : |x| ≤ 1) : |f i x| ≤ C := by
    apply (link_bound (hy i) (hb i) (hf i) hx).trans
    unfold C
    linarith [mul_nonneg hc hL,mul_nonneg hc hR]
  have hrepr (i : P) : (fun x => f i (index (β i) (clip x))) = value hp (y i) ∘ clip :=
    funext fun x => (hf i _ (clip_le x)).symm
  have hm' (i : P) : Measurable (fun x => f i (index (β i) (clip x))) := by
    rw [hrepr]
    exact ((continuous_value hp _).comp clip_continuous).measurable
  have h := entropy_index hd hC hg (by positivity : 0 < 1/p) hA hb clip_le hhold hsup he hm'
  have heq : (fun i x => f i (index (β i) (clip x))) =
      fun i => value hp (y i) ∘ clip := funext hrepr
  rw [heq] at h
  refine ⟨max 0 (directionCost d C γ (1/p) + 2 * oneSide A C γ (1/p)),le_max_left _ _,?_⟩
  intro ε hε h1
  obtain ⟨c,hc'⟩ := h ε hε h1
  exact ⟨c,hc'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end AHT.Examples.SingleIndex
