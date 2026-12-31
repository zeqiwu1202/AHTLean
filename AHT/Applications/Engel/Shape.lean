import AHT.Applications.Engel.Quadratic

/-! A linear enlargement of every shape-invariant fit. Coordinates i index
the observed households, j the reference series and k the shift series. -/
noncomputable section
open MeasureTheory Set AHT.Size
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel
variable {I J K : Type} [Fintype J] [Fintype K]
    (L : Submodule ℝ (I → ℝ)) (a b c : J → I → ℝ)
    (x : I → ℝ) (d : K → I → ℝ)

def series (d : K → I → ℝ) (β : K → ℝ) (i : I) := ∑ k, β k * d k i

theorem series_mem (β : K → ℝ) (hd : ∀ k, d k ∈ L) : series d β ∈ L := by
  rw [show series d β = ∑ k, β k • d k by ext i; simp [series]]
  exact L.sum_mem (fun k _ => L.smul_mem _ (hd k))

def reference (j : J) (h : I → ℝ) (i : I) := quadratic (a j i) (b j i) (c j i) (h i)

def linearTerm (j : J) (k : K) (i : I) := d k i * (b j i + 2*c j i*x i)

def second (j : J) (k l : K) (i : I) := d k i * d l i * c j i

omit [Fintype J] in
theorem translate_mem (j : J) (γ : K → ℝ) (hm : reference a b c j x ∈ L)
    (h₁ : ∀ k, linearTerm b c x d j k ∈ L) (h₂ : ∀ k l, second c d j k l ∈ L) :
    reference a b c j (x-series d γ) ∈ L := by
  have h (i : I) : reference a b c j (x-series d γ) i =
      (reference a b c j x - series (linearTerm b c x d j) γ +
        series (fun k => series (second c d j k) γ) γ) i := by
    simp only [reference,Pi.sub_apply,Pi.add_apply,shift,series,linearTerm,second]
    congr 1
    · rw [Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    · rw [show (∑ k, γ k * d k i)^2 / 2 * (2 * c j i) =
        (∑ k, γ k * d k i) * (∑ k, γ k * d k i) * c j i by ring]
      rw [Finset.sum_mul,Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  rw [funext h]
  exact L.add_mem (L.sub_mem hm (series_mem _ _ _ h₁))
    (series_mem _ _ _ fun k => series_mem _ _ _ (h₂ k))

theorem shape_mem (α : J → ℝ) (β γ : K → ℝ)
    (hd : ∀ k, d k ∈ L) (hm : ∀ j, reference a b c j x ∈ L)
    (h₁ : ∀ j k, linearTerm b c x d j k ∈ L) (h₂ : ∀ j k l, second c d j k l ∈ L) :
    series (fun j => reference a b c j (x-series d γ)) α + series d β ∈ L :=
  L.add_mem (series_mem _ _ _ fun j =>
    translate_mem L a b c x d j γ (hm j) (h₁ j) (h₂ j)) (series_mem _ _ _ hd)

end AHT.Applications.Engel
