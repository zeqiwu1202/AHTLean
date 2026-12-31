import AHT.Raw.System
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Fixed hidden weights in the two random feature sieves
Features use zero-based indices. Even and odd columns of the Fourier
dictionary use the same weight, including when the last pair is incomplete.
The conclusions hold for every fixed sequence, hence also for unit weights. -/
noncomputable section
open MeasureTheory Real
open scoped RealInnerProductSpace
namespace AHT.Consequences.Features

abbrev Input (d : ℕ) := Fin d → ℝ
abbrev Weight (d : ℕ) := RES.Space (d+1)
abbrev Weights (d : ℕ) := ℕ → Weight d

variable {d e j k : ℕ}

def affine (θ : Weight d) (x : Input d) : ℝ :=
  (∑ i : Fin d, θ i.castSucc * x i) + θ (Fin.last d)

def augment (x : Input d) : Weight d :=
  WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) x 1)

theorem affine_eq (θ : Weight d) (x : Input d) : affine θ x = ⟪θ,augment x⟫ := by
  rw [PiLp.inner_apply,Fin.sum_univ_castSucc]
  simp only [affine,Real.inner_apply,augment,WithLp.ofLp_toLp,
    Fin.snoc_castSucc,Fin.snoc_last,mul_one]

inductive Activation
  | relu (degree : ℕ) (positive : 0 < degree)
  | fourier

def column (a : Activation) (θ : Weights d) (j : ℕ) (x : Input d) : ℝ :=
  match a with
  | .relu κ _ => (max (affine (θ j) x) 0)^κ
  | .fourier =>
      if j % 2 = 0 then cos (affine (θ (j/2)) x) else sin (affine (θ (j/2)) x)

theorem relu_column {κ : ℕ} (hκ : 0 < κ) (θ : Weights d) (j : ℕ) (x : Input d) :
    column (.relu κ hκ) θ j x = (max ⟪θ j,augment x⟫ 0)^κ := by
  rw [column,affine_eq]

theorem fourier_columns (θ : Weights d) (j : ℕ) (x : Input d) :
    column .fourier θ (2*j) x = cos ⟪θ j,augment x⟫ ∧
    column .fourier θ (2*j+1) x = sin ⟪θ j,augment x⟫ := by
  rw [column,column,if_pos (by omega),if_neg (by omega),
    show 2*j/2 = j by omega,show (2*j+1)/2 = j by omega,affine_eq]
  exact ⟨rfl,rfl⟩

def dictionary (a : Activation) (θ : Weights d) (j : ℕ) (x : Input d) : RES.Space j :=
  WithLp.toLp 2 (fun i : Fin j => column a θ i.val x)

theorem column_cont (a : Activation) (j : ℕ) :
    Continuous (fun z : Weights d × Input d => column a z.1 j z.2) := by
  have h (i : ℕ) : Continuous (fun z : Weights d × Input d => affine (z.1 i) z.2) := by
    unfold affine
    fun_prop
  cases a with
  | relu κ _ => exact ((h j).max continuous_const).pow κ
  | fourier =>
    by_cases hj : j % 2 = 0
    · simp only [column,if_pos hj]
      exact continuous_cos.comp (h _)
    simp only [column,if_neg hj]
    exact continuous_sin.comp (h _)

theorem joint_cont (a : Activation) (j : ℕ) :
    Continuous (fun z : Weights d × Input d => dictionary a z.1 j z.2) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i : Fin j => column_cont a i.val)

theorem joint_measurable (a : Activation) (j : ℕ) :
    Measurable (fun z : Weights d × Input d => dictionary a z.1 j z.2) :=
  (joint_cont a j).measurable

variable (a : Activation) (θ : Weights d)

theorem dictionary_cont (j : ℕ) : Continuous (dictionary a θ j) :=
  (joint_cont a j).comp (continuous_const.prodMk continuous_id)

theorem dictionary_measurable (j : ℕ) : Measurable (dictionary a θ j) :=
  (dictionary_cont a θ j).measurable

theorem prefix_eq (h : j ≤ k) (x : Input d) (i : Fin j) :
    dictionary a θ k x (Fin.castLE h i) = dictionary a θ j x i := rfl

/-- Varying only the output coefficients is a linear map into functions. -/
def output (j : ℕ) : RES.Space j →ₗ[ℝ] (Input d → ℝ) where
  toFun u x := ⟪u,dictionary a θ j x⟫
  map_add' u v := funext fun x => inner_add_left u v (dictionary a θ j x)
  map_smul' c u := funext fun x => real_inner_smul_left u (dictionary a θ j x) c

theorem output_eq (u : RES.Space j) (x : Input d) :
    output a θ j u x = ∑ i : Fin j, u i * column a θ i.val x := by
  change ⟪u,dictionary a θ j x⟫ = _
  simp only [PiLp.inner_apply,Real.inner_apply,dictionary]

theorem output_cont (u : RES.Space j) : Continuous (output a θ j u) :=
  continuous_const.inner (dictionary_cont a θ j)

theorem output_measurable (j : ℕ) :
    Measurable (fun z : Weights d × RES.Space j × Input d => output a z.1 j z.2.1 z.2.2) :=
  (continuous_snd.fst.inner ((joint_cont a j).comp
    (continuous_fst.prodMk continuous_snd.snd))).measurable

theorem output_extend (h : j ≤ k) (u : RES.Space j) :
    output a θ k (Raw.includeFirst h u) = output a θ j u := by
  have he (x : Input d) :
      Spectral.analysisMap (Raw.includeFirst h) (dictionary a θ k x) = dictionary a θ j x :=
    PiLp.ext fun i => (Raw.prefix_apply h _ i).trans (prefix_eq a θ h x i)
  funext x
  exact (ContinuousLinearMap.adjoint_inner_right (Spectral.synth (Raw.includeFirst h)) u
    (dictionary a θ k x)).symm.trans (congrArg (fun y => ⟪u,y⟫) (he x))

theorem output_span (j : ℕ) :
    LinearMap.range (output a θ j) =
      Submodule.span ℝ (Set.range (fun i : Fin j => column a θ i.val)) := by
  apply le_antisymm
  · rintro _ ⟨u,rfl⟩
    have he : output a θ j u = ∑ i : Fin j, u i • column a θ i.val := by
      funext x
      simp only [output_eq,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i,rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  refine ⟨EuclideanSpace.single i 1,?_⟩
  funext x
  change ⟪EuclideanSpace.single i 1,dictionary a θ j x⟫ = _
  rw [EuclideanSpace.inner_single_left,map_one,one_mul]
  rfl

theorem nested : Monotone (fun j => LinearMap.range (output a θ j)) := by
  rintro j k hj _ ⟨u,rfl⟩
  exact ⟨Raw.includeFirst hj u,output_extend a θ hj u⟩

/-- Structural and instrument dictionaries may use different activations.
The retained prefix is max(1, floor(J/10)), as in the sample rule. -/
def system {P : Type} (S : RES.Scan P) (b : Activation) (η : Weights e) :
    Raw.System S (Input d) (Input e) where
  ψ := dictionary a θ
  b := dictionary b η
  mψ := dictionary_measurable a θ
  mb := dictionary_measurable b η
  nested := fun _ _ h => prefix_eq b η h
  r j := max 1 (j/10)
  pos _ _ := zero_lt_one.trans_le (le_max_left _ _)
  le n i := by
    have hh : 2*S.d+1 ≤ S.J n i := (le_max_left _ _).trans (S.Jmin n i)
    have := S.hd
    omega

end AHT.Consequences.Features
