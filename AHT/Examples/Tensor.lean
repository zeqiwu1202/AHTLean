import AHT.Examples.Domain
import AHT.LowerBound.Restriction

/-! Tensor lifts with the structural Fourier norm, including the coordinate
isometry, the product Fourier transform, and the restriction to X. -/

open MeasureTheory AHT.LowerBound FourierTransform
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Domain
open Bump

variable {m n : ℕ}

def join (m n : ℕ) : Euclidean m × Euclidean n ≃ᵐ Euclidean (m+n) :=
  ((MeasurableEquiv.prodCongr (coordinates m).toHomeomorph.toMeasurableEquiv
    (coordinates n).toHomeomorph.toMeasurableEquiv).trans (flatten m n)).trans
    (coordinates (m+n)).symm.toHomeomorph.toMeasurableEquiv

theorem join_coord (x : Euclidean m × Euclidean n) :
    (join m n x).ofLp = flatten m n (x.1.ofLp,x.2.ofLp) := rfl

theorem join_volume (m n : ℕ) : MeasurePreserving (join m n) volume volume :=
  (PiLp.volume_preserving_toLp (Fin (m+n))).comp ((flatten_volume m n).comp
    ((PiLp.volume_preserving_ofLp (Fin m)).prod (PiLp.volume_preserving_ofLp (Fin n))))

theorem join_inner (x y : Euclidean m × Euclidean n) :
    inner ℝ (join m n x) (join m n y) = inner ℝ x.1 y.1 + inner ℝ x.2 y.2 := by
  simp only [PiLp.inner_apply,join_coord]
  rw [Fin.sum_univ_add]
  simp only [left,right]

theorem join_norm (x : Euclidean m × Euclidean n) :
    ‖join m n x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using join_inner x x

def tensor (f : Point m → ℝ) (g : Point n → ℝ) (x : ProductPoint m n) := f x.1 * g x.2

def transform (f : Point m → ℝ) := 𝓕 (fun t : Euclidean m => (f t.ofLp : ℂ))

theorem tensor_transform (f : Point m → ℝ) (g : Point n → ℝ)
    (w : Euclidean m × Euclidean n) :
    transform (tensor f g ∘ (linear m n).symm) (join m n w) =
      transform f w.1 * transform g w.2 := by
  unfold transform
  rw [Real.fourier_eq',Real.fourier_eq',Real.fourier_eq',← integral_prod_mul,
    ← (join_volume m n).integral_comp (join m n).measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  have hc : (linear m n).symm (join m n x).ofLp = (x.1.ofLp,x.2.ofLp) :=
    (linear m n).symm_apply_apply _
  simp only [join_inner,Function.comp_apply,hc,tensor,mul_add,Complex.ofReal_add,
    add_mul,Complex.exp_add,Complex.ofReal_mul,smul_eq_mul]
  ring

variable {f : Point m → ℝ} {g : Point n → ℝ} {p q : ℝ}

theorem tensor_norm (hm : 0 < m) (hn : 0 < n) (hp : 0 ≤ p) (hq : p ≤ q)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (hd : HasCompactSupport g) :
    fourierNorm p (tensor f g ∘ (linear m n).symm) ≤ fourierNorm q f * fourierNorm p g := by
  have hi : Integrable (Fourier.energy q (transform f)) volume :=
    (weighted_energy hf hc hm (hp.trans hq) (Nat.le_ceil q) (le_refl 1)).1
  have hj : Integrable (Fourier.energy p (transform g)) volume :=
    (weighted_energy hg hd hn hp (Nat.le_ceil p) (le_refl 1)).1
  have he := Fourier.lift hp hq hi hj
  unfold fourierNorm
  rw [← Real.sqrt_mul (integral_nonneg fun x => by unfold Bump.weight spectral; positivity)]
  apply Real.sqrt_le_sqrt
  rw [← (join_volume m n).integral_comp (join m n).measurableEmbedding]
  change (∫ x, (1 + ‖join m n x‖ ^ 2) ^ p *
    ‖transform (tensor f g ∘ (linear m n).symm) (join m n x)‖ ^ 2) ≤ _
  simp_rw [join_norm,← add_assoc,tensor_transform]
  exact he

theorem tensor_compact (hc : HasCompactSupport f) (hd : HasCompactSupport g) :
    HasCompactSupport (tensor f g) := by
  apply (IsCompact.prod (show IsCompact (tsupport f) from hc)
    (show IsCompact (tsupport g) from hd)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
  intro x hx
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul hx),subset_tsupport _ (right_ne_zero_of_mul hx)⟩

variable {X : Set (ProductPoint m n)} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Y : E →ₗ[ℝ] ProductPoint m n → ℝ}

theorem coordinate_lift (hm : 0 < m) (hn : 0 < n) (hp : 0 ≤ p) (hq : p ≤ q)
    (hX : Bornology.IsBounded X) (hr : StructuralDomain.restricts X Y p) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Point m → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∃ e : E, ‖e‖ ≤ C * fourierNorm q f ∧ Y e = X.indicator (f ∘ Prod.fst) := by
  obtain ⟨L,hL⟩ := hX.exists_norm_le
  let g := cutoff n L
  have hg := cutoff_smooth n L
  have hc := cutoff_compact n L
  refine ⟨1 + fourierNorm p g,add_pos_of_pos_of_nonneg one_pos (fourierNorm_nonneg _ _),?_⟩
  intro f hf hd
  have hfg : ContDiff ℝ ∞ (tensor f g) := (hf.comp contDiff_fst).mul (hg.comp contDiff_snd)
  obtain ⟨e,he,hy⟩ := represent hr hfg (tensor_compact hd hc)
  refine ⟨e,he.trans ((tensor_norm hm hn hp hq hf hd hg hc).trans ?_),?_⟩
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (fourierNorm_nonneg _ _)
  rw [hy]
  apply Set.indicator_congr
  intro x hx
  simp only [tensor,g,cutoff_one ((norm_snd_le x).trans (hL _ hx)),mul_one,Function.comp_apply]

end AHT.Examples.Domain
