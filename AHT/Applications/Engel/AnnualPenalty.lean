import AHT.Applications.Engel.Selection
import AHT.Applications.Engel.Penalized
import AHT.Raw.MixedPenalty

/-! Annual Engel objectives in the coordinates of the regularized sieve. -/
noncomputable section
open MeasureTheory AHT.Regularization
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel.Quantile

theorem penalty_coordinates {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : E →L[ℝ] E) (h : T.IsPositive) :
    ∃ (b : OrthonormalBasis (Fin (Module.finrank ℝ E)) ℝ E)
      (w : Fin (Module.finrank ℝ E) → ℝ), (∀ i, 0 ≤ w i) ∧
      ∀ x, ⟪x, T x⟫ = ∑ i, w i * ⟪b i, x⟫^2 := by
  let b := h.isSymmetric.eigenvectorBasis rfl
  let w := h.isSymmetric.eigenvalues rfl
  refine ⟨b,w,h.toLinearMap.nonneg_eigenvalues rfl,fun x => ?_⟩
  rw [← b.sum_inner_mul_inner x (T x)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he : T (b i) = w i • b i := h.isSymmetric.apply_eigenvectorBasis rfl i
  have hh : ⟪b i,T x⟫ = ⟪T (b i),x⟫ := (h.isSymmetric (b i) x).symm
  rw [hh,he,real_inner_smul_left,real_inner_comm x (b i)]
  ring

theorem annual_scaling (n : ℕ) (hn : 0 < n) (V P : ℝ) :
    (n:ℝ) * (V / (n:ℝ)^2 + (9 * Real.sqrt 1 / n) * P) =
      V / (n:ℝ) + 9 * P := by
  have h : (n:ℝ) ≠ 0 := by positivity
  rw [Real.sqrt_one]
  field_simp

variable {J : ℕ} {n k : Fin 8 → ℕ} (Y : ∀ t, Year (n t) (k t) J)
    {W Z : Type} [MeasurableSpace W] [MeasurableSpace Z]
    (X : Fin 8 → Set (Fin 1 → ℝ))
    (D : ∀ t, Design (Fin (k t) → ℝ) (Fin 1 → ℝ) W Z)
    (z : ∀ t, Fin (n t) → Z)

def annualPenalty (t : Fin 8) (x : Fin (k t) → ℝ) :=
  mixedPenalty ∅ (X t) (D t) (z t) x

theorem sample_indicators (x : Coefficients k)
    (hy : ∀ t i, (Y t).y i = (D t).Y (z t i))
    (hx : ∀ t i, linear ((Y t).design i) (x t) = (D t).eval (x t) ((D t).x (z t i))) :
    flags Y x = fun t i => decide ((D t).Y (z t i) ≤ (D t).eval (x t) ((D t).x (z t i))) := by
  funext t i
  simp only [flags,Year.indicator,hy,hx]

def annualCriterion (τ : ℝ) (x : Coefficients k) :=
  ∑ t, (n t : ℝ) * (‖(Y t).aggregate τ ((Y t).indicator (x t))‖^2 / (n t:ℝ)^2 +
    (9 * Real.sqrt 1 / n t) * annualPenalty X D z t (x t))

theorem annual_eq (τ : ℝ) (x : Coefficients k) (hn : ∀ t, 0 < n t)
    (h : ∀ t, (Y t).penalty (x t) = 9 * annualPenalty X D z t (x t)) :
    annualCriterion Y X D z τ x = penalized Y τ x := by
  unfold annualCriterion penalized unpenalized regularizer criterion
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [annual_scaling _ (hn t),h t]
  rfl

theorem annual_certificate (C : ∀ t, Cover (n t) (k t) J) (τ a : ℝ)
    {S : Set (Coefficients k)} {fit trial : Coefficients k} (hn : ∀ t, 0 < n t)
    (h : ∀ x ∈ S, ∀ t, (Y t).penalty (x t) = 9 * annualPenalty X D z t (x t))
    {ε : ℝ} (hfit : Selection.Selected (annualCriterion Y X D z τ) S
      (annualCriterion Y X D z τ trial) ε fit) (htrial : trial ∈ S)
    (hcover : ∀ x ∈ S, ∀ t, (C t).Covers (x t)) (ha : a ∈ Set.Ico (0:ℝ) 1)
    (ht : τ ∈ Set.Ioo (0:ℝ) 1) (hj : 0 < J) :
    certifiedTail τ a J (annualCriterion Y X D z τ trial) (annualSum Y C τ a) ≤
      pvalue (8*(J:ℝ)) (observed (fun t => (Y t).z) (flags Y fit) τ J) := by
  have he (x) (hx : x ∈ S) := annual_eq Y X D z τ x hn (h x hx)
  rw [he trial htrial]
  apply penalized_pvalue_lower Y C τ a hfit.1 _ hcover ha ht hj
  rw [← he fit hfit.1,← he trial htrial]
  exact hfit.cap

end AHT.Applications.Engel.Quantile
