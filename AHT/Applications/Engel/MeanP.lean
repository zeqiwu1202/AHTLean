import AHT.Applications.Engel.Selection
import AHT.Applications.Engel.Normal
import AHT.Applications.Engel.Ratio
import AHT.Applications.Engel.Bonferroni

/-! Joint lower bounds from the unconstrained annual projections,
followed by the mean-system tail conversion. -/
noncomputable section
open MeasureTheory Set AHT.Size
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel.Mean
open Real
variable {T A G : Type} [Fintype T] [Fintype A] [Fintype G] {n : T → ℕ}

variable (z : ∀ t, Fin (n t) → Vector A) (r : ∀ t, Fin (n t) → Vector G)
variable (L : ∀ t : T, G → Submodule ℝ (Fin (n t) → ℝ))

def observedDiag (y : ∀ t, Fin (n t) → Vector G)
    (p : ∀ t, G → Fin (n t) → ℝ) :=
  ∑ t, ∑ g, loss (weight z t) (fun i => y t i g) (p t g)

def equations (y : ∀ t, Fin (n t) → Vector G)
    (p : ∀ t, G → Fin (n t) → ℝ) :=
  ∀ t g, p t g ∈ L t g ∧
    normal (weight z t) (fun i => y t i g) (L t g) (p t g)

omit [Fintype T] in
theorem solve_all (y : ∀ t, Fin (n t) → Vector G) : ∃ p, equations z L y p := by
  choose p hp hn using fun t g =>
    solve (weight z t) (fun i => y t i g) (L t g) (fun _ => by unfold weight; positivity)
  exact ⟨p,fun t g => ⟨hp t g,hn t g⟩⟩

theorem lower_diagonal (y f : ∀ t, Fin (n t) → Vector G)
    (p : ∀ t, G → Fin (n t) → ℝ) (hp : equations z L y p)
    (hf : ∀ t g, (fun i => f t i g) ∈ L t g) :
    observedDiag z y p ≤ diagonal z (y-f) := by
  refine Finset.sum_le_sum fun t _ => ?_
  simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun g _ => ?_
  exact minimizes _ _ _ (fun _ => by unfold weight; positivity)
    (hp t g).1 (hp t g).2 (hf t g)

section Annual
variable {J : ℕ} {N : Fin 20 → ℕ} (Z : ∀ t, Fin (N t) → Vector (Fin J))
  (Y : ∀ t, Fin (N t) → Vector (Fin 8))
  (U : ∀ t : Fin 20, Fin 8 → Submodule ℝ (Fin (N t) → ℝ))

theorem capped_pvalue_lower (hJ : 0 < J)
    {S : Set (∀ t, Fin (N t) → Vector (Fin 8))} {fit trial : ∀ t, Fin (N t) → Vector (Fin 8)}
    (hfit : objective Z (Y-fit) ≤ objective Z (Y-trial))
    (hf : fit ∈ S)
    (hl : ∀ f ∈ S, ∀ t g, (fun i => f t i g) ∈ U t g)
    (p : ∀ t, Fin 8 → Fin (N t) → ℝ) (hp : equations Z U Y p)
    (hd : 0 < observedDiag Z Y p) :
    pvalue (140*J) (cap (objective Z (Y-trial)) (observedDiag Z Y p) √(160*J)) ≤
    pvalue (140*J) ((objective Z (Y-fit)-diagonal Z (Y-fit)) / normalization Z (Y-fit)) := by
  obtain ⟨h₁,h₂⟩ := annual_bounds Z (Y-fit)
  exact pvalue_anti (by positivity) (ratio_upper (objective_nonneg _ _) hfit hd
    (lower_diagonal Z U Y fit p hp (hl _ hf)) (by positivity) h₁ h₂)

theorem pvalue_lower (hJ : 0 < J)
    {S : Set (∀ t, Fin (N t) → Vector (Fin 8))} {fit trial : ∀ t, Fin (N t) → Vector (Fin 8)}
    {ε : ℝ} (hfit : Selection.Selected (fun f => objective Z (Y-f)) S
      (objective Z (Y-trial)) ε fit)
    (hl : ∀ f ∈ S, ∀ t g, (fun i => f t i g) ∈ U t g)
    (p : ∀ t, Fin 8 → Fin (N t) → ℝ) (hp : equations Z U Y p)
    (hd : 0 < observedDiag Z Y p) :
    pvalue (140*J) (cap (objective Z (Y-trial)) (observedDiag Z Y p) √(160*J)) ≤
    pvalue (140*J) ((objective Z (Y-fit)-diagonal Z (Y-fit)) / normalization Z (Y-fit)) :=
  capped_pvalue_lower Z Y U hJ hfit.cap hfit.1 hl p hp hd

end Annual
end AHT.Applications.Engel.Mean
