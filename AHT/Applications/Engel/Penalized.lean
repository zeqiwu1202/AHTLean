import AHT.Applications.Engel.Tangent

/-! The eight annual bounds share one weight. The penalty determines the fit,
while the reported statistic uses only the unpenalized criterion and diagonal. -/
noncomputable section
open Finset MeasureTheory
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel.Quantile

/-- Each leaf of a cover may use a separate tangent point and slope. -/
inductive Method (n k J : ℕ)
  | npqiv
  | qr (u : EuclideanSpace ℝ (Fin J)) (c : Fin k → ℝ) (p : Fin n → ℝ)

structure Cover (n k J : ℕ) where
  count : ℕ
  pos : 0 < count
  box : Fin count → Box k
  method : Fin count → Method n k J

namespace Cover
variable {n k J : ℕ} (C : Cover n k J) (Y : Year n k J) (τ a : ℝ)

def Covers (x : Fin k → ℝ) := ∃ i, (C.box i).Contains x

def leaf (i : Fin C.count) :=
  match C.method i with
  | .npqiv => Y.npqiv (C.box i) τ a
  | .qr u c p => Y.qr (C.box i) τ a u c p

def bound := univ.inf' (show (univ : Finset (Fin C.count)).Nonempty from
  ⟨⟨0,C.pos⟩,mem_univ _⟩) (C.leaf Y τ a)

theorem bound_le {x} (hx : C.Covers x) (ha : a ∈ Set.Ico (0:ℝ) 1) :
    C.bound Y τ a ≤ Y.objective τ a x := by
  obtain ⟨i,hi⟩ := hx
  refine (inf'_le (C.leaf Y τ a) (mem_univ i)).trans ?_
  unfold leaf
  cases C.method i with
  | npqiv => exact Y.npqiv_le _ τ a hi ha
  | qr u c p => exact Y.qr_le _ τ a u c p hi ha.1

end Cover

variable {J : ℕ} {n k : Fin 8 → ℕ}
    (Y : ∀ t, Year (n t) (k t) J) (C : ∀ t, Cover (n t) (k t) J)
    (τ a : ℝ)

abbrev Coefficients (k : Fin 8 → ℕ) := ∀ t, Fin (k t) → ℝ

def flags (x : Coefficients k) := fun t => (Y t).indicator (x t)

def unpenalized (x : Coefficients k) :=
  criterion n (moment (fun t => (Y t).z) (flags Y x) τ)

def diagonal (x : Coefficients k) :=
  diag (fun t => (Y t).z) (flags Y x) τ

def regularizer (x : Coefficients k) := ∑ t, (Y t).penalty (x t)

def penalized (x : Coefficients k) := unpenalized Y τ x + regularizer Y x

def annualSum := ∑ t, (C t).bound (Y t) τ a

theorem annual_lower {x : Coefficients k} (hx : ∀ t, (C t).Covers (x t))
    (ha : a ∈ Set.Ico (0:ℝ) 1) :
    annualSum Y C τ a ≤ regularizer Y x + a * unpenalized Y τ x + (1-a) * diagonal Y τ x := by
  have h := sum_le_sum (s := univ) fun t _ => (C t).bound_le (Y t) τ a (hx t) ha
  simp only [Year.objective,Year.combined,sum_add_distrib,← mul_sum] at h
  rw [add_assoc]
  exact h

theorem criterion_comparison {S : Set (Coefficients k)} {fit trial : Coefficients k}
    (hfit : fit ∈ S) (hcap : penalized Y τ fit ≤ penalized Y τ trial)
    (hcover : ∀ x ∈ S, ∀ t, (C t).Covers (x t)) (ha : a ∈ Set.Ico (0:ℝ) 1) :
    annualSum Y C τ a ≤ penalized Y τ fit -
      (1-a)*(unpenalized Y τ fit - diagonal Y τ fit) ∧
    penalized Y τ fit - (1-a)*(unpenalized Y τ fit - diagonal Y τ fit) ≤
      penalized Y τ trial - (1-a)*(unpenalized Y τ fit - diagonal Y τ fit) := by
  refine ⟨?_,sub_le_sub hcap le_rfl⟩
  unfold penalized
  linarith only [annual_lower Y C τ a (hcover fit hfit) ha]

def certifiedUpper (J : ℕ) (U L : ℝ) := (U-L) / ((1-a) * normalizer τ J)

theorem penalized_upper {S : Set (Coefficients k)} {fit trial : Coefficients k}
    (hfit : fit ∈ S) (hcap : penalized Y τ fit ≤ penalized Y τ trial)
    (hcover : ∀ x ∈ S, ∀ t, (C t).Covers (x t)) (ha : a ∈ Set.Ico (0:ℝ) 1)
    (ht : τ ∈ Set.Ioo (0:ℝ) 1) (hj : 0 < J) :
    observed (fun t => (Y t).z) (flags Y fit) τ J ≤
      certifiedUpper τ a J (penalized Y τ trial) (annualSum Y C τ a) := by
  obtain ⟨h₁,h₂⟩ := criterion_comparison Y C τ a hfit hcap hcover ha
  have h : (1-a)*(unpenalized Y τ fit - diagonal Y τ fit) ≤
      penalized Y τ trial - annualSum Y C τ a := by linarith only [h₁.trans h₂]
  have hp : 0 < normalizer τ J :=
    mul_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) (by positivity)
  rw [certifiedUpper,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ((le_div_iff₀' (sub_pos.mpr ha.2)).mpr h) hp.le

open AHT.Size.GammaLaw

def certifiedTail (J : ℕ) (U L : ℝ) :=
  (law (Real.sqrt (8*(J:ℝ)))).real
    (Set.Ici (8*(J:ℝ) + (U-L) / ((1-a)*τ*(1-τ))))

theorem certifiedTail_eq (hj : 0 < J) (U L : ℝ) :
    certifiedTail τ a J U L = pvalue (8*(J:ℝ)) (certifiedUpper τ a J U L) := by
  have h : 0 < Real.sqrt (8*(J:ℝ)) := by positivity
  unfold certifiedTail pvalue certifiedUpper normalizer
  rw [← mul_assoc (1-a) _ (Real.sqrt _),← mul_assoc (1-a) τ,
    div_mul_eq_div_div (U-L) _ (Real.sqrt _),mul_div_cancel₀ _ h.ne']

theorem penalized_pvalue_lower {S : Set (Coefficients k)} {fit trial : Coefficients k}
    (hfit : fit ∈ S) (hcap : penalized Y τ fit ≤ penalized Y τ trial)
    (hcover : ∀ x ∈ S, ∀ t, (C t).Covers (x t)) (ha : a ∈ Set.Ico (0:ℝ) 1)
    (ht : τ ∈ Set.Ioo (0:ℝ) 1) (hj : 0 < J) :
    certifiedTail τ a J (penalized Y τ trial) (annualSum Y C τ a) ≤
      pvalue (8*(J:ℝ)) (observed (fun t => (Y t).z) (flags Y fit) τ J) := by
  rw [certifiedTail_eq τ a hj]
  exact pvalue_anti (by positivity)
    (penalized_upper Y C τ a hfit hcap hcover ha ht hj)

theorem adjusted_lower {I : Finset ℕ} (hI : I.Nonempty) (W U L aJ : ℕ → ℝ)
    (h : ∀ j ∈ I, certifiedTail τ (aJ j) j (U j) (L j) ≤ pvalue (8*(j:ℝ)) (W j)) :
    min 1 ((I.card:ℝ) * I.inf' hI (fun j => certifiedTail τ (aJ j) j (U j) (L j))) ≤
      adjusted hI (fun j => 8*(j:ℝ)) W := by
  apply min_le_min le_rfl
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Finset.le_inf'
  intro i hi
  exact (Finset.inf'_le (fun j => certifiedTail τ (aJ j) j (U j) (L j)) hi).trans (h i hi)

end AHT.Applications.Engel.Quantile
