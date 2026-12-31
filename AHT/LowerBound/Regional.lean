import AHT.LowerBound.LocalBudget

/-! Local extensions yield exactly the regional values used by the
likelihood and separation calculations. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound
open Bump

variable {d m J : ℕ} {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set (Point m)} {Q : Rectangle μ U} {B τ cD δ₀ : ℝ}
    {H : Baseline Q B τ} {K : Classes (Candidates X B)}
    {T : Tiling U J} {G : Grid d J} {r : Scales}

structure Geometry (H : Baseline Q B τ) (K : Classes (Candidates X B))
    (cD δ₀ : ℝ) : Prop where
  positive : 0 < cD
  radius : 0 < δ₀
  lower : ∀ t, 0 < t → t ≤ δ₀ → ∀ φ ∈ K.restricted, cD * t ≤ Q.V *
    ∫ x in Q.geo, |φ.val x - H.h.val x - t * H.v x| ∂μ

namespace Geometry
theorem of_uniform {ξ : Measure X} {D : Set X} (hd : 0 < cD) (hδ : 0 < δ₀)
    (he : μ = Uniform.law ξ D) (hv : Q.V = ξ.real D) (hu : Q.geo ⊆ D)
    (hg : ∀ t, 0 < t → t ≤ δ₀ → ∀ φ ∈ K.restricted, cD * t ≤
      ∫ x in Q.geo, |φ.val x - H.h.val x - t * H.v x| ∂ξ) :
    Geometry H K cD δ₀ where
  positive := hd
  radius := hδ
  lower t ht ht' φ hφ := by
    have hp := Q.vol
    rw [hv] at hp
    subst μ
    rw [Uniform.integral hu,hv,mul_div_cancel₀ _ hp.ne']
    exact hg t ht ht' φ hφ

theorem shrink (D : Geometry H K cD δ₀) : Geometry H K (min cD 1) δ₀ where
  positive := lt_min D.positive one_pos
  radius := D.radius
  lower t ht h φ hφ := (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.le).trans
    (D.lower t ht h φ hφ)

end Geometry

namespace BoundaryFamily
variable {P : Model d J μ} (F : BoundaryFamily P) {θ : Fin J → ℝ} {s : ℝ}

theorem mean_bounds (hJ : 0 < J) (hθ : ∀ j, θ j ∈ Set.Icc (-1) 1) : |mean θ| ≤ 1 := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  rw [mean,abs_div,abs_of_pos hj,div_le_iff₀ hj,one_mul]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (fun j _ => abs_le.mpr (hθ j))).trans ?_)
  simp

theorem displacement_shift : |P.V * ∫ x in P.A.geo, P.t x ∂μ| ≤ F.δ*F.Δ := by
  have h : |∫ x in P.A.geo, P.t x ∂μ| ≤ F.δ*F.Δ/P.V :=
    abs_integral_le_integral_abs.trans_eq F.displacement
  rw [abs_mul,abs_of_pos P.V₀]
  refine (mul_le_mul_of_nonneg_left h P.V₀.le).trans ?_
  rw [mul_div_cancel₀ _ P.V₀.ne']


theorem displacement_bound : |P.V * ∫ x in P.A.geo, P.t x ∂μ| ≤ F.δ :=
  F.displacement_shift.trans (mul_le_of_le_one_right F.δ_pos.le F.Δ_le)

theorem adjustment_boundary (hbase : F.baseline = 3) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hθ : ∀ j, -s*F.Δ ≤ θ j ∧ θ j ≤ 1) :
    F.adjust θ s ∈ Set.Icc ((2 - 2*s*F.Δ)*F.δ) ((3 + s*F.Δ)*F.δ) := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast P.G.count
  have hlo : -s*F.Δ ≤ mean θ := by
    rw [mean,le_div_iff₀ hj,mul_comm]
    simpa using sum_le_sum (s := univ) (fun j _ => (hθ j).1)
  have hhi : mean θ ≤ 1 := by
    rw [mean,div_le_iff₀ hj]
    simpa using sum_le_sum (s := univ) (fun j _ => (hθ j).2)
  have hu : |P.V * s * ∫ x in P.A.geo, P.t x ∂μ| ≤ s*(F.δ*F.Δ) := by
    rw [mul_comm P.V,mul_assoc,abs_mul,abs_of_nonneg hs.1]
    exact mul_le_mul_of_nonneg_left F.displacement_shift hs.1
  rw [adjust,hbase]
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,
    mul_le_mul_of_nonneg_left hlo F.δ_pos.le,mul_le_mul_of_nonneg_left hhi F.δ_pos.le]

theorem correction (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |P.V * s * ∫ x in P.A.geo, P.t x ∂μ| ≤ F.δ := by
  rw [mul_comm P.V,mul_assoc,abs_mul,abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans F.displacement_bound

theorem adjustment (hbase : F.baseline = 3) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hθ : ∀ j, θ j ∈ Set.Icc (-1) 1) :
    F.adjust θ s ∈ Set.Icc (0:ℝ) (5*F.δ) := by
  obtain ⟨ha,hb⟩ := abs_le.mp (mean_bounds P.G.count hθ)
  obtain ⟨hl,hu⟩ := abs_le.mp (F.correction hs)
  have hn := mul_nonneg hs.1 F.Δ_pos.le
  have hp := (mul_le_of_le_one_left F.Δ_pos.le hs.2).trans F.Δ_le
  have h₁ : 1 ≤ 3 - mean θ - s*F.Δ := by linarith
  have h₂ : 3 - mean θ - s*F.Δ ≤ 4 := by linarith
  rw [adjust,hbase]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h₁ F.δ_pos.le,
    mul_le_mul_of_nonneg_left h₂ F.δ_pos.le]

end BoundaryFamily

namespace Baseline
variable {θ : Fin J → ℝ} {s b : ℝ} {φ : Candidates X B}

def weights (r : Scales) (θ : Fin J → ℝ) (s : ℝ) (j : Fin J) :=
  r.δ * (θ j + s * r.Δ)

theorem boundary_coefficients (H : Baseline Q B τ) (T : Tiling U J) (G : Grid d J)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hθ : ∀ j, -s*r.Δ ≤ θ j ∧ θ j ≤ 1)
    (hΔ : r.Δ ≤ 1/4) :
    (∀ j, weights r θ s j ∈ Set.Icc (0:ℝ) (5*r.δ/4)) ∧
    (H.family T G r 3).adjust θ s ∈ Set.Icc (3*r.δ/2) (13*r.δ/4) := by
  have ht := (mul_le_of_le_one_left r.shift.1.le hs.2).trans hΔ
  have hp := r.amplitude.1.le
  constructor
  · intro j
    unfold weights
    refine ⟨mul_nonneg hp (by linarith [(hθ j).1]), ?_⟩
    linarith [mul_le_mul_of_nonneg_left (show θ j + s*r.Δ ≤ 5/4 by linarith [(hθ j).2]) hp]
  have h : (H.family T G r 3).adjust θ s ∈ Set.Icc ((2-2*s*r.Δ)*r.δ) ((3+s*r.Δ)*r.δ) :=
    (H.family T G r 3).adjustment_boundary rfl hs hθ
  constructor <;> linarith only [h.1,h.2,mul_le_mul_of_nonneg_right ht hp]

theorem weights_bounds (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hθ : ∀ j, -s*r.Δ ≤ θ j ∧ θ j ≤ 1) (j : Fin J) :
    weights r θ s j ∈ Set.Icc (0:ℝ) (2*r.δ) := by
  have h := (mul_le_of_le_one_left r.shift.1.le hs.2).trans r.shift.2
  unfold weights
  have h₀ : 0 ≤ θ j + s*r.Δ := by linarith [(hθ j).1]
  have h₁ : θ j + s*r.Δ ≤ 2 := by linarith [(hθ j).2]
  exact ⟨mul_nonneg r.amplitude.1.le h₀,
    by linarith [mul_le_mul_of_nonneg_left h₁ r.amplitude.1.le]⟩

theorem trace (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hθ : ∀ j, -s*r.Δ ≤ θ j ∧ θ j ≤ 1)
    (he : Regional H (Q.combination T (weights r θ s)
      ((H.family T G r b).adjust θ s)) (s*(r.δ*r.Δ)) φ) :
    (H.family T G r b).Trace θ s φ.val where
  candidate := φ.property
  shift := hs
  box := hθ
  on_first _ x hx := (he.local_eq x hx.1).trans (Q.combination_first T _ _ hx)
  on_aux x hx := (he.local_eq x hx.1).trans (Q.combination_aux T _ _ hx)
  on_geo x hx := (he.geo_eq x hx).trans (mul_assoc _ _ _)

end Baseline
end AHT.LowerBound
