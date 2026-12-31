import AHT.Examples.Rectangles
import AHT.Examples.Geometry

/-! # Simultaneous construction of the two lower-bound primitives for shapes -/

open MeasureTheory AHT.LowerBound Real
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Shape
open Bump Box Slutsky

variable {m : ℕ} {U D : Set (Point m)} {μ : Measure (Point m)}
  {Q : Rectangle μ U} {B τ L c η R : ℝ}
  {K : Classes (Candidates (Point m) B)} {k : Rule m}

theorem shape_baseline (hη : Sign η k) :
    Satisfies (baseline (total m) c η) k := by
  cases k with
  | nonnegativity => exact fun _ => mul_nonneg (le_of_lt hη) (nonneg _).1
  | monotonicity i =>
    intro x
    rw [first (total_axis i)]
    exact mul_nonneg (le_of_lt hη) (nonneg _).2.1
  | convexity i =>
    intro x
    rw [second_formula (total_axis i) (total_axis i)]
    exact mul_nonneg (le_of_lt hη) (nonneg _).2.2
  | supermodularity =>
    intro i j _ x
    rw [second_formula (total_axis i) (total_axis j)]
    exact mul_nonneg (le_of_lt hη) (nonneg _).2.2
  | slutsky i j =>
    intro x
    rw [first (total_axis i),first (total_axis j)]
    have hn : η * χ₁ (total m x - c) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt hη) (nonneg _).2.1
    exact add_nonpos hn (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le hn)

def diffCoord (i j : Fin m) : Point m →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : Point m →L[ℝ] ℝ) - (ContinuousLinearMap.proj i : Point m →L[ℝ] ℝ)

def NullOn (S : Set (Point m)) (K : Classes (Candidates (Point m) B)) : Rule m → Prop
  | .nonnegativity => ∀ φ ∈ K.restricted, ∀ᵐ x ∂volume.restrict S, 0 ≤ φ.val x
  | .monotonicity i => ∀ φ ∈ K.restricted,
      Valid volume S (axis i) (axis i) φ.val .slope
  | .convexity i => ∀ φ ∈ K.restricted,
      Valid volume S (axis i) (axis i) φ.val .second
  | .supermodularity => ∃ i j : Fin m, i < j ∧ ∀ φ ∈ K.restricted,
      Valid volume S (axis i) (axis j) φ.val .second
  | .slutsky i j => i ≠ j ∧ ∀ φ ∈ K.restricted, ∃ a b : Point m → ℝ,
      Weak volume S (axis i) φ.val a ∧
      Weak volume S (axis j) (fun x => exp (φ.val x)) (fun x => exp (φ.val x) * b x) ∧
      ∀ᵐ x ∂volume.restrict S, a x + exp (φ.val x - diffCoord i j x) * b x ≤ 0

theorem geometry [Nonempty (Fin m)] (h : Geometry.UniformDomain Q volume D)
    (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (hB : 0 < B) (h₀ : Candidates (Point m) B)
    (ho : IsOpen Q.geo) (hne : Q.geo.Nonempty)
    (hz : ∀ x ∈ Q.geo, h₀.val x = 0) (hv : NullOn Q.geo K k) :
    ∃ (b : ℝ) (H : Baseline Q B τ), H.h = h₀ ∧ ContDiff ℝ ∞ H.v ∧ HasCompactSupport H.v ∧
      tsupport H.v ⊆ Q.geo ∧ LowerBound.Geometry H K b 1 := by
  cases k with
  | nonnegativity =>
    obtain ⟨i⟩ := ‹Nonempty (Fin m)›
    exact Geometry.linear h hτ hB h₀ K ho hne (total_axis i) (total_axis i) .value hz hv
  | monotonicity i =>
    exact Geometry.linear h hτ hB h₀ K ho hne (total_axis i) (total_axis i) .slope hz hv
  | convexity i =>
    exact Geometry.linear h hτ hB h₀ K ho hne (total_axis i) (total_axis i) .second hz hv
  | supermodularity =>
    obtain ⟨i,j,_,hv⟩ := hv
    exact Geometry.linear h hτ hB h₀ K ho hne (total_axis i) (total_axis j) .second hz hv
  | slutsky i j =>
    obtain ⟨hij,hv⟩ := hv
    have he : diffCoord i j (axis i) = -1 := by simp [diffCoord,axis,hij.symm]
    exact Geometry.slutsky h hτ hB h₀ K ho hne he (axis j) hz hv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : E →ₗ[ℝ] Point m → ℝ} {size : (Point m → ℝ) → ℝ}

theorem choose_scale (k : Rule m) (hR : 0 < R) (e : E) :
    ∃ η : ℝ, Sign η k ∧ ‖η • e‖ ≤ R/2 := by
  let r := R / 2 / (‖e‖ + 1)
  have hr : 0 < r := by unfold r; positivity
  have hb : r * ‖e‖ ≤ R/2 := by
    have he : r * (‖e‖ + 1) = R/2 := div_mul_cancel₀ _ (by positivity)
    linarith
  have hp : ‖r • e‖ ≤ R/2 := by rw [norm_smul,norm_eq_abs,abs_of_pos hr]; exact hb
  have hn : ‖(-r) • e‖ ≤ R/2 := by simpa using hp
  cases k with
  | slutsky _ _ => exact ⟨-r,neg_neg_of_pos hr,hn⟩
  | _ => exact ⟨r,hr,hp⟩

theorem primitives [Nonempty (Fin m)] (h : Geometry.UniformDomain Q volume D)
    (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (hB : 0 < B)
    (ho : IsOpen Q.geo) (hne : Q.geo.Nonempty) (hv : NullOn Q.geo K k)
    (hc : IsCompact (closure U)) (hu : U.Nonempty) (hU : ∀ x ∈ closure U, c < total m x)
    (hD : ∀ x ∈ Q.geo, total m (Q.π x) < c)
    (hR : 0 < R) (hE : ∀ e : E, ‖e‖ ≤ R → ∃ φ ∈ K.full, A e = φ.val)
    (e : E) (he : A e = (fun x => χ (total m (Q.π x) - c)))
    (hV : ∀ v : Point m → ℝ, ContDiff ℝ ∞ v → HasCompactSupport v →
      tsupport v ⊆ Q.geo → ∃ b : E, A b = v)
    (hL : 0 < L) (hr : Lift.Restriction Q A size L)
    (hsize : ∀ g : Point m → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ∀ r : ℝ, size g ≤ r → Controls g r k)
    (hk : ∀ φ ∈ K.full, ∀ f : Point m → ℝ, ContDiff ℝ ∞ f →
      φ.val = f ∘ Q.π → Satisfies f k → φ ∈ K.restricted) :
    ∃ (b : ℝ) (H : Baseline Q B τ) (I : Interior H K A),
      LowerBound.Geometry H K b 1 ∧ Nonempty (LocalExtension I size) := by
  obtain ⟨η,hη,hb⟩ := choose_scale k hR e
  have hi := hb.trans_lt (half_lt_self hR)
  obtain ⟨φ,hφ,heq⟩ := hE _ hi.le
  have hh : φ.val = baseline (total m) c η ∘ Q.π := by
    rw [← heq,map_smul,he]
    rfl
  have hz (x : Point m) (hx : x ∈ Q.geo) : φ.val x = 0 := by
    rw [hh, Function.comp_apply, baseline_zero (hD x hx).le]
  obtain ⟨b,H,hH,hd,hcomp,hs,hg⟩ := geometry h hτ hB φ ho hne hz hv
  obtain ⟨v,hv'⟩ := hV H.v hd hcomp hs
  subst φ
  let I : Interior H K A := ⟨R,η • e,v,heq,hv',hi,
    hk _ hφ _ baseline_smooth hh (shape_baseline hη),hE⟩
  exact ⟨b,H,I,hg,⟨extension I total_axis hη hc hu hU hD hh hL hr hsize hk⟩⟩

end AHT.Examples.Shape
