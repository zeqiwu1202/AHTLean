import AHT.Examples.Axes
import AHT.Examples.AdditiveAverage
import Mathlib.MeasureTheory.Integral.Pi

/-! A smooth product probability density on the interior of a cube.
This choice of the integration law is valid for every anchored difference. -/

open MeasureTheory AHT.LowerBound FourierTransform Finset
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Spectrum
open Bump

structure Kernel (r : ℝ) where
  f : ℝ → ℝ
  smooth : ContDiff ℝ ∞ f
  compact : HasCompactSupport f
  support : tsupport f ⊆ Set.Ioo (-r) r
  nonnegative : ∀ x, 0 ≤ f x
  mass : (∫ x, f x) = 1

namespace Kernel
variable {r : ℝ} {m n d : ℕ}

theorem exists_of_pos (hr : 0 < r) : Nonempty (Kernel r) := by
  obtain ⟨f,hd,hc,hs,hn,hi⟩ := bump volume (isOpen_Ioo (a := -r) (b := r))
    (Set.nonempty_Ioo.mpr (by linarith)) ⊤
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => image_eq_zero_of_notMem_tsupport (mt (@hs x) hx))] at hi
  exact ⟨⟨f,hd,hc,hs,hn,hi⟩⟩

variable (w : Kernel r)

def density (d : ℕ) (x : Point d) := ∏ i, w.f (x i)

theorem density_smooth (d : ℕ) : ContDiff ℝ ∞ (w.density d) :=
  contDiff_prod (f := fun i (x : Point d) => w.f (x i))
    fun i _ => w.smooth.comp (contDiff_apply ℝ ℝ i)

theorem density_nonneg (x : Point d) : 0 ≤ w.density d x :=
  prod_nonneg fun _ _ => w.nonnegative _

theorem density_support (x : Point d) (hx : w.density d x ≠ 0) (i : Fin d) :
    x i ∈ tsupport w.f := by
  by_contra h
  exact hx (prod_eq_zero (mem_univ i) (image_eq_zero_of_notMem_tsupport h))

theorem density_compact (d : ℕ) : HasCompactSupport (w.density d) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi (fun _ : Fin d => (show IsCompact (tsupport w.f) from w.compact)))
  exact fun x hx => Set.mem_univ_pi.mpr (w.density_support x hx)

theorem density_mass (d : ℕ) : (∫ x, w.density d x) = 1 := by
  rw [volume_pi,show w.density d = (fun x => ∏ i, w.f (x i)) from rfl,
    integral_fintype_prod_eq_prod (fun _ : Fin d => w.f)]
  simp only [w.mass,prod_const_one]

theorem density_split (e : Axes m n d) (z : ProductPoint m n) :
    w.density d (rearrange e z) = w.density m z.1 * w.density n z.2 := by
  unfold density
  rw [← Equiv.prod_comp e,Fintype.prod_sum_type]
  simp only [first,last]

def law (d : ℕ) : Measure (Point d) := volume.withDensity fun x => ENNReal.ofReal (w.density d x)

theorem expectation (f : Point d → ℝ) :
    (∫ x, f x ∂w.law d) = ∫ x, w.density d x * f x := by
  rw [law,integral_withDensity_eq_integral_toReal_smul
    ((w.density_smooth d).continuous.measurable.ennreal_ofReal)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (w.density_nonneg _),smul_eq_mul]

instance probability (d : ℕ) : IsProbabilityMeasure (w.law d) := by
  constructor
  apply (ENNReal.toReal_eq_one_iff _).mp
  have h := w.expectation (fun _ : Point d => 1)
  simpa [integral_const,Measure.real_def,w.density_mass] using h

theorem averaging (s : Finset (Fin d)) (φ : Point d → ℝ) (x : Point d) :
    Additive.average (w.law d) s φ x =
      ∫ z, w.density (Fintype.card {i // i ∉ s}) z *
        φ (rearrange (axes s) (fun i => x (axes s (.inl i)),z)) := by
  rw [Additive.average,w.expectation,
    ← (rearrange_volume (axes s)).integral_comp (rearrange (axes s)).measurableEmbedding]
  simp_rw [w.density_split,hybrid_at,mul_assoc]
  exact (integral_prod_mul (w.density s.card) (fun z => w.density (Fintype.card {i // i ∉ s}) z *
    φ (rearrange (axes s) (fun i => x (axes s (.inl i)),z)))).trans
    (by rw [w.density_mass,one_mul])

def euclidean (d : ℕ) (x : Euclidean d) := w.density d x.ofLp

theorem euclidean_int (d : ℕ) : Integrable (w.euclidean d) volume :=
  ((PiLp.volume_preserving_ofLp (Fin d)).integrable_comp_emb
    (coordinates d).toHomeomorph.measurableEmbedding).mpr
    ((w.density_smooth d).continuous.integrable_of_hasCompactSupport (w.density_compact d))

def symbol (d : ℕ) (x : Euclidean d) :=
  ∫ t : Euclidean d, phase x t * (w.euclidean d t : ℂ)

theorem symbol_sq (d : ℕ) : MemLp (w.symbol d) 2 volume := by
  let h := toSchwartz (w.density_smooth d) (w.density_compact d)
  have he : w.symbol d = ⇑(𝓕⁻ h : SchwartzMap (Euclidean d) ℂ) := by
    rw [SchwartzMap.fourierInv_coe]
    funext x
    rw [Real.fourierInv_eq_fourier_neg,Real.fourier_eq']
    unfold symbol
    simp only [inner_neg_right,neg_mul,mul_neg,neg_neg,smul_eq_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [real_inner_comm]
    rfl
  rw [he]
  exact (𝓕⁻ h : SchwartzMap (Euclidean d) ℂ).memLp 2

end Kernel
end AHT.Examples.Spectrum
