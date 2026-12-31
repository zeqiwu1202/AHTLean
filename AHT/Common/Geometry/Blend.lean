import AHT.Common.Geometry.Compression
import AHT.Geometry.Root

/-! Simultaneous finite-block repair. The exceptional mixing weights inject
into the finite spectrum of an ordinary endomorphism. -/
noncomputable section
open ContinuousLinearMap Module AHT.Spectral
open scoped RealInnerProductSpace
namespace AHT.Common.Geometry
variable {H L E F R : Type*} [NormedAddCommGroup H] [NormedAddCommGroup L]
    [InnerProductSpace ℝ H] [InnerProductSpace ℝ L]
    [CompleteSpace H] [CompleteSpace L]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup R]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ R]

def blend (t : ℝ) (A B : H →L[ℝ] L) := (1-t) • A + t • B

variable {t : ℝ} {A B : H →L[ℝ] L}

omit [CompleteSpace H] [CompleteSpace L] in
theorem blend_contraction (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖blend t A B‖ ≤ 1 := by
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ht.1,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  nlinarith [ht.1,ht.2,mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2)]

omit [CompleteSpace H] [CompleteSpace L] in
theorem blend_dist (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) (ht : 0 ≤ t) :
    ‖blend t A B - A‖ ≤ 2*t := by
  have he : blend t A B - A = t • (B-A) := by
    unfold blend
    rw [sub_smul,one_smul,smul_sub]
    abel
  rw [he,norm_smul,Real.norm_of_nonneg ht,mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by linarith)) ht

omit [CompleteSpace H] [FiniteDimensional ℝ E] in
theorem compress_blend (x : E →ₗᵢ[ℝ] H) (b : F →ₗᵢ[ℝ] L) (t : ℝ) (A B : H →L[ℝ] L) :
    compress x b (blend t A B) = blend t (compress x b A) (compress x b B) := by
  ext y
  simp only [compress,blend,comp_apply,add_apply,smul_apply,map_add,map_smul]

theorem finite_bad (D S : E →L[ℝ] E) (hi : Function.Injective S) :
    Set.Finite {t ∈ Set.Ioo (0 : ℝ) 1 | ¬ Function.Injective (blend t D S)} := by
  obtain ⟨R,_,hr⟩ := inverse_pair S hi
  let M : Module.End ℝ E := (R.comp D).toLinearMap
  apply (M.finite_hasEigenvalue.image (fun u => u / (u-1))).subset
  rintro t ⟨ht,hf⟩
  have ht' := sub_pos.mpr ht.2
  rw [injective_iff_map_eq_zero] at hf
  push Not at hf
  obtain ⟨y,hy,hny⟩ := hf
  have eq := congrArg R hy
  simp only [blend,add_apply,smul_apply,map_add,map_smul,hr,map_zero] at eq
  refine ⟨(1-t)⁻¹ * (-t), Module.End.hasEigenvalue_of_hasEigenvector
    (x := y) ⟨Module.End.mem_eigenspace_iff.mpr ?_,hny⟩, ?_⟩
  · change R (D y) = _
    rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_left eq,inv_smul_smul₀ ht'.ne']
  · have hn : (1-t)⁻¹ * (-t) - 1 ≠ 0 := by
      have hn' := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht'.le) (neg_nonpos.mpr ht.1.le)
      linarith
    apply (div_eq_iff hn).mpr
    field_simp
    ring

theorem repair {ι : Type*} (s : Set ι) (hs : s.Finite)
    {G : ι → Type*} [∀ i, NormedAddCommGroup (G i)] [∀ i, InnerProductSpace ℝ (G i)]
    [∀ i, FiniteDimensional ℝ (G i)]
    (D S : ∀ i, G i →L[ℝ] G i) (hi : ∀ i ∈ s, Function.Injective (S i))
    {ε : ℝ} (he : 0 < ε) :
    ∃ t ∈ Set.Ioo (0 : ℝ) (min 1 ε), ∀ i ∈ s, Function.Injective (blend t (D i) (S i)) := by
  obtain ⟨t,ht,hn⟩ := (Set.Ioo_infinite (lt_min zero_lt_one he)).exists_notMem_finite
    (hs.biUnion fun i h => finite_bad (D i) (S i) (hi i h))
  refine ⟨t,ht,fun i h => ?_⟩
  by_contra hinj
  exact hn (Set.mem_biUnion h ⟨⟨ht.1,(lt_min_iff.mp ht.2).1⟩,hinj⟩)
end AHT.Common.Geometry
