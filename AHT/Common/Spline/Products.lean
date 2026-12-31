import AHT.Common.Spline.Tensor

/-! Finite expansions may first be established as L² equalities in each
factor. Continuity recovers the representatives on the closed cube. -/
noncomputable section
open MeasureTheory Set Module
open scoped RealInnerProductSpace
namespace AHT.Common.Spline
variable {κ j q n m : ℕ}
open Submodule AHT.LowerBound.Bump AHT.Common.Support
variable {d : ℕ}

theorem tensor_span {g : Fin d → ℕ → C(ℝ,ℝ)} {f : Fin d → C(ℝ,ℝ)}
    {S : Fin d → Set ℕ} {U : Submodule ℝ (CubeL2 d)}
    (h : ∀ i, rep (f i) ∈ span ℝ ((fun j => rep (g i j)) '' S i))
    (hg : ∀ k : BRS.Index d, (∀ i, k i ∈ S i) → tensor (fun i => g i (k i)) ∈ U) :
    tensor f ∈ U := by
  choose t ht c hc using fun i => (Submodule.mem_span_image_iff_exists_fun ℝ).mp (h i)
  have he (i) : rep (∑ j : t i, c i j • g i j) = rep (f i) := by
    simp only [map_sum,map_smul]
    exact hc i
  let v (k : ∀ i, t i) := product fun i => g i (k i)
  let w (k : ∀ i, t i) := ∏ i, c i (k i)
  have he' : tensor f = cubeRep d (∑ k, w k • v k) := by
    apply embed_eq
    intro x hx
    have hy (i : Fin d) : f i (x i) = ∑ j : t i, c i j * g i j (x i) := by
      have hh := rep_agree (he i) (show x i ∈ Icc (0:ℝ) 1 from ⟨hx.1 i,hx.2 i⟩)
      rw [ContinuousMap.sum_apply] at hh
      exact hh.symm
    change (∏ i, f i (x i)) = _
    rw [ContinuousMap.sum_apply]
    simp_rw [hy]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.prod_mul_distrib]
    rfl
  rw [he',map_sum]
  refine U.sum_mem fun k _ => ?_
  rw [map_smul]
  exact U.smul_mem _ (hg (fun i => (k i).val) (fun i => ht i (k i).property))

namespace Detail
variable (u : Detail κ j)

def multi (u : Detail κ j) (d q : ℕ) := product (fun _ : Fin d => u.dilate q)

theorem multi_unit (d q : ℕ) : ‖cubeRep d (u.multi d q)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) one_pos.le).mp
  change ‖tensor (fun _ : Fin d => u.dilate q)‖^2 = _
  rw [← real_inner_self_eq_norm_sq,tensor_inner]
  simp [u.dilate_unit]

variable [NeZero κ]

theorem multi_pure (o : BRS.Order κ d) (q : ℕ) :
    cubeRep d (u.multi d q) ∈ (brs o).space
      (BRS.exactLevel κ d (BRS.band κ d j q)) := by
  apply tensor_span (g := fun _ => ψ κ) (S := fun _ => band κ (q+j)) (fun _ => u.pure q)
  intro k hk
  refine subset_span ⟨k,?_,rfl⟩
  rw [Finset.mem_coe,BRS.mem_exact,BRS.total,BRS.band]
  simp [fun i => band_weight (hk i)]

def contrasts (s : BRS.Levels) (u : Detail κ s.h) (o : BRS.Order κ d) :
    BRS.Contrasts (brs o) s where
  φ i := cubeRep d (u.multi d (s.depth i))
  unit i := u.multi_unit d (s.depth i)
  pure i := u.multi_pure o (s.depth i)

theorem unit_mean (q : ℕ) : ∫ x, u.dilate q x ∂unitLaw = 0 := by
  have hh := (mem_orthogonal _ _).mp (u.dilate_coarse q)
    _ (spline_of_raw (raw_power (Nat.zero_le _) _))
  rw [inner_eq] at hh
  simpa [power] using hh

theorem multi_mean (d q : ℕ) [NeZero d] :
    ∫ x, u.multi d q x ∂uniformCube d = 0 := by
  rw [cube_pi]
  change ∫ x, (∏ i : Fin d, u.dilate q (x i)) ∂Measure.pi (fun _ : Fin d => unitLaw) = 0
  rw [integral_fintype_prod_eq_prod (fun _ : Fin d => u.dilate q)]
  simp [u.unit_mean,NeZero.ne d]

end Detail
end AHT.Common.Spline
