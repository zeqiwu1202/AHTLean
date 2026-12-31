import AHT.LowerBound.StructuralClass

/-! The same size estimate is used for the boundary and threshold
constructions. It includes the contribution of the fixed auxiliary bump. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound
open Bump

variable {m J : ℕ} {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set (Point m)} {Q : Rectangle μ U} {B τ s η t C : ℝ} {H : Baseline Q B τ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →ₗ[ℝ] X → ℝ}
    {K : Classes (Candidates X B)} {I : Interior H K A}
    {size : (Point m → ℝ) → ℝ} {L : LocalExtension I size}
    {T : Tiling U J} {r : Scales}

structure SizeControl (Q : Rectangle μ U) (T : Tiling U J)
    (size : (Point m → ℝ) → ℝ) (s C : ℝ) : Prop where
  positive : 0 ≤ C
  bound : ∀ a : Fin J → ℝ, ∀ b z, (∀ j, |a j| ≤ z) →
    size (Q.combination T a b) ≤ C * (J:ℝ)^s * z + C * |b|

theorem SizeControl.estimate (S : SizeControl Q T size s C)
    (hδ : r.δ = Resolution.amplitude s η J) (hs : 0 ≤ s) (hη : 0 ≤ η)
    {a : Fin J → ℝ} {b : ℝ} (ha : ∀ j, |a j| ≤ 2*r.δ) (hb : |b| ≤ 5*r.δ) :
    size (Q.combination T a b) ≤ 7*C*η := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast T.count
  have he : (J:ℝ)^s * r.δ = η := by
    rw [hδ,Resolution.amplitude, mul_left_comm,← Real.rpow_add hj]
    simp
  have hu : r.δ ≤ η := by
    rw [hδ,Resolution.amplitude]
    exact mul_le_of_le_one_right hη (Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast T.count) (neg_nonpos.mpr hs))
  refine (S.bound a b _ ha).trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (hb.trans
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 5))) S.positive
  linarith only [h₁,congrArg (C * ·) he]

def boundaryConstant (Cp Cr Bp Br : ℝ) := 2 * (Cp + Cr + Bp + Br)

theorem boundary_local_norm {Cp Cr Bp Br u : ℝ}
    (hp : 0 ≤ Cp) (hr : 0 ≤ Cr) (h₁ : 0 ≤ Bp) (h₂ : 0 ≤ Br)
    (hj : 0 < J) (hs : 0 ≤ s) (ht : t ≤ s) (hη : 0 ≤ η)
    (hδ : u = Resolution.amplitude s η J) :
    5*u/4 * (Cp * (J:ℝ)^s + Cr * (J:ℝ)^t) + 13*u/4 * (Bp + Br) ≤
      2 * boundaryConstant Cp Cr Bp Br * η := by
  have hJ : 1 ≤ (J:ℝ) := by exact_mod_cast hj
  have he : u * (J:ℝ)^s = η := by
    rw [hδ,Resolution.amplitude,mul_assoc,← Real.rpow_add (by positivity)]
    simp
  have hu : 0 ≤ u := by rw [hδ,Resolution.amplitude]; positivity
  have hu' : u ≤ η := by
    rw [hδ,Resolution.amplitude]
    exact mul_le_of_le_one_right hη (Real.rpow_le_one_of_one_le_of_nonpos hJ (neg_nonpos.mpr hs))
  have ht' := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hJ ht) hu).trans_eq he
  unfold boundaryConstant
  linarith only [congrArg (Cp * ·) he, mul_le_mul_of_nonneg_left ht' hr,
    mul_le_mul_of_nonneg_left hu' (add_nonneg h₁ h₂),mul_nonneg hp hη,
    mul_nonneg hr hη,mul_nonneg (add_nonneg h₁ h₂) hη]

def boundaryHeight (δ₀ ε C Cg gap v : ℝ) :=
  min (min 1 δ₀) (min (ε / (4*Cg)) (gap / (2*(2*C*Cg+v))))

theorem boundary_height {δ₀ ε C Cg gap v : ℝ} (hr : 0 < δ₀) (he : 0 < ε)
    (hc : 0 < C) (hg : 0 < Cg) (hh : 0 < gap) (hv : 0 ≤ v) :
    let a := boundaryHeight δ₀ ε C Cg gap v
    a ∈ Set.Ioc (0:ℝ) 1 ∧ a ≤ δ₀ ∧ 2*Cg*a ≤ ε/2 ∧ (2*C*Cg + v)*a ≤ gap/2 := by
  let a := boundaryHeight δ₀ ε C Cg gap v
  have h : 0 < a := by unfold a boundaryHeight; positivity
  have hl : a ≤ min 1 δ₀ := min_le_left _ _
  have hu : a ≤ min (ε/(4*Cg)) (gap/(2*(2*C*Cg+v))) := min_le_right _ _
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hu
  rw [le_div_iff₀ (by positivity)] at h₁ h₂
  exact ⟨⟨h,(le_min_iff.mp hl).1⟩,(le_min_iff.mp hl).2,by linarith,by linarith⟩

structure BoundaryBudget (L : LocalExtension I size) (T : Tiling U J) (r : Scales) : Prop where
  small : ∀ a : Fin J → ℝ, ∀ b, (∀ j, a j ∈ Set.Icc (0:ℝ) (5*r.δ/4)) →
    b ∈ Set.Icc (0:ℝ) (13*r.δ/4) →
    size (Q.combination T a b) ≤ L.ε ∧
    L.C * size (Q.combination T a b) + (r.δ*r.Δ)*‖I.v‖ ≤ I.radius - ‖I.h‖

theorem BoundaryBudget.of_scale (S : SizeControl Q T size s C)
    (hδ : r.δ = Resolution.amplitude s η J) (hs : 0 ≤ s) (hη : 0 ≤ η)
    {Cg : ℝ} (hg : boundaryConstant C 0 C 0 ≤ Cg)
    (he : 2*Cg*η ≤ L.ε/2)
    (hv : (2*L.C*Cg+‖I.v‖)*η ≤ (I.radius - ‖I.h‖)/2) :
    BoundaryBudget L T r := by
  constructor
  intro a b ha hb
  have hu : r.δ ≤ η := by
    rw [hδ,Resolution.amplitude]
    exact mul_le_of_le_one_right hη (Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast T.count) (neg_nonpos.mpr hs))
  have h := S.bound a b (5*r.δ/4) (fun j => by rw [abs_of_nonneg (ha j).1]; exact (ha j).2)
  rw [abs_of_nonneg hb.1] at h
  have h₁ := boundary_local_norm S.positive le_rfl S.positive le_rfl T.count hs le_rfl hη hδ
  have h₂ : size (Q.combination T a b) ≤ 2*Cg*η := by
    linarith only [h,h₁,mul_le_mul_of_nonneg_left hb.2 S.positive,
      mul_le_mul_of_nonneg_right hg hη]
  refine ⟨h₂.trans (by linarith [L.small]), (add_le_add (mul_le_mul_of_nonneg_left h₂ L.pos.le)
    (mul_le_mul_of_nonneg_right (r.le.trans hu) (norm_nonneg _))).trans ?_⟩
  linarith only [hv,I.interior]

structure LocalBudget (L : LocalExtension I size) (T : Tiling U J) (r : Scales) : Prop where
  small : ∀ a : Fin J → ℝ, ∀ b, (∀ j, a j ∈ Set.Icc (0:ℝ) (2*r.δ)) →
    b ∈ Set.Icc (0:ℝ) (5*r.δ) →
    size (Q.combination T a b) ≤ L.ε ∧
    L.C * size (Q.combination T a b) + (r.δ*r.Δ)*‖I.v‖ ≤ I.radius - ‖I.h‖

namespace LocalBudget

theorem of_scale (S : SizeControl Q T size s C)
    (hδ : r.δ = Resolution.amplitude s η J) (hs : 0 ≤ s) (hη : 0 ≤ η)
    (he : 7*C*η ≤ L.ε) (hv : (L.C * (7*C) + ‖I.v‖)*η ≤ I.radius - ‖I.h‖) :
    LocalBudget L T r := by
  constructor
  intro a b ha hb
  have h := S.estimate hδ hs hη (a := a) (b := b)
    (fun j => by rw [abs_of_nonneg (ha j).1]; exact (ha j).2)
    (by rw [abs_of_nonneg hb.1]; exact hb.2)
  have hu : r.δ ≤ η := by
    rw [hδ,Resolution.amplitude]
    exact mul_le_of_le_one_right hη (Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast T.count) (neg_nonpos.mpr hs))
  refine ⟨h.trans he,(add_le_add (mul_le_mul_of_nonneg_left h L.pos.le)
    (mul_le_mul_of_nonneg_right (r.le.trans hu) (norm_nonneg _))).trans ?_⟩
  linarith only [hv]

variable (D : LocalBudget L T r) {a : Fin J → ℝ} {b : ℝ}
    (ha : ∀ j, a j ∈ Set.Icc (0:ℝ) (2*r.δ)) (hb : b ∈ Set.Icc (0:ℝ) (5*r.δ))

include D ha hb

theorem null : ∃ φ ∈ K.restricted, Regional H (Q.combination T a b) 0 φ :=
  L.null T (fun j => (ha j).1) hb.1 (D.small a b ha hb).1

theorem alt : ∃ φ ∈ K.full, Regional H (Q.combination T a b) (r.δ*r.Δ) φ :=
  L.alternative T (fun j => (ha j).1) hb.1 r.pos.le
    (D.small a b ha hb).1 (D.small a b ha hb).2

end LocalBudget
end AHT.LowerBound
