import AHT.Common.Kernel.Correction

/-! The actual conditional expectation of the small-block correction law. -/
noncomputable section
open MeasureTheory Filter Set AHT.LowerBound.Bump AHT.Common.Support AHT.Common.Spline
open scoped RealInnerProductSpace
namespace AHT.Common.Kernel
variable {κ d k w n : ℕ} [NeZero κ] [NeZero k] (X : BRS.Order κ d)
    (W : BRS.Order k w) (N : ℕ) (δ : ℝ)
open ContinuousLinearMap

def joint {d w : ℕ} (ρ : Measure (Point w × Point d))
    (hw : ρ.map Prod.fst = uniformCube w) (hx : ρ.map Prod.snd = uniformCube d) :=
  operator (show MeasurePreserving Prod.snd ρ (uniformCube d) from ⟨measurable_snd,hx⟩)
    (show MeasurePreserving Prod.fst ρ (uniformCube w) from ⟨measurable_fst,hw⟩)

abbrev col (o : BRS.Order κ d) (i : ℕ) := cubeRep d (column o i)

omit [NeZero κ] in
theorem col_inner (f : CubeL2 d) (i : ℕ) :
    ⟪col X i,f⟫ = ∫ x, column X i x * f x ∂uniformCube d := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [show ⇑(col X i) =ᵐ[uniformCube d] _ from embed_ae _ (column X i)] with x hx
  rw [Real.inner_apply,hx]

omit [NeZero κ] in
theorem first_inner (f : CubeL2 d) : ⟪col X 0,f⟫ = ∫ x, f x ∂uniformCube d := by
  rw [col,first_column,L2.inner_def]
  apply integral_congr_ae
  have h : ⇑(cubeRep d 1) =ᵐ[uniformCube d] (1 : C(Point d,ℝ)) := embed_ae _ _
  filter_upwards [h] with x hx
  rw [Real.inner_apply,hx,ContinuousMap.one_apply,one_mul]

def coeff (δ : ℝ) (i : ℕ) := if i = 0 then 1 else δ

variable {X W N δ} (h : Balanced (uniformCube w) (uniformCube d) (density X W N δ))

def patch := joint _ h.first h.second

omit [NeZero κ] [NeZero k] in
theorem patch_inner (f : CubeL2 d) (g : CubeL2 w) :
    ⟪patch h f,g⟫ = ∑ i ∈ Finset.range (N+1),
      coeff δ i * (⟪col W i,g⟫ * ⟪col X i,f⟫) := by
  let μ := (uniformCube w).prod (uniformCube d)
  let F := fun z : Point w × Point d => g z.1 * f z.2
  let G := fun i (z : Point w × Point d) =>
    (column W (i+1) z.1 * g z.1) * (column X (i+1) z.2 * f z.2)
  have hi : Integrable F μ := ((Lp.memLp g).integrable (by norm_num)).mul_prod
    ((Lp.memLp f).integrable (by norm_num))
  have hj (i) : Integrable (G i) μ := ((col_square W (i+1)).integrable_mul (Lp.memLp g)).mul_prod
    ((col_square X (i+1)).integrable_mul (Lp.memLp f))
  have he (z : Point w × Point d) : density X W N δ z * (f z.2 * g z.1) =
      F z + δ * ∑ i ∈ Finset.range N, G i z := by
    unfold density correction F G
    rw [add_mul,one_mul,mul_comm (f z.2),mul_assoc,Finset.sum_mul]
    congr 2
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [patch,joint,operator.joint,h.integral]
  simp_rw [he]
  rw [integral_add hi ((integrable_finsetSum _ (fun i _ => hj i)).const_mul δ),
    integral_const_mul,integral_finsetSum _ (fun i _ => hj i),Finset.sum_range_succ',
    first_inner,first_inner,add_comm]
  have hh (i) : ∫ z, G i z ∂μ = ⟪col W (i+1),g⟫ * ⟪col X (i+1),f⟫ := by
    rw [col_inner,col_inner]
    exact integral_prod_mul (μ := uniformCube w) (ν := uniformCube d)
      (fun y => column W (i+1) y * g y) (fun x => column X (i+1) x * f x)
  change δ * ∑ i ∈ Finset.range N, ∫ z, G i z ∂μ + (∫ z, F z ∂μ) = _
  have hF : ∫ z, F z ∂μ = (∫ y, g y ∂uniformCube w) * ∫ x, f x ∂uniformCube d :=
    integral_prod_mul _ _
  simp [hh,hF,coeff,Finset.mul_sum]

end AHT.Common.Kernel
