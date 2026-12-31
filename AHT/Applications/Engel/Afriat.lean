import AHT.Applications.Engel.Revealed

/-! Normalization of Afriat inequalities, with the first utility equal to
zero and the sum of rescaled multipliers equal to the number of budgets. -/
noncomputable section
open MeasureTheory Set AHT.Size
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel.Demand
variable {A G : Type} [Fintype A] [Fintype G] (o : A) (p h : A → G → ℝ) (x : A → ℝ)

def bundle (i : A) (g : G) := x i * h i g / p i g

def cost (i j : A) := ∑ g, p i g * (bundle p h x j g - bundle p h x i g)

def contrast (i j : A) := (∑ g, (p i g / p j g) * (x j/x i) * h j g) - 1

omit [Fintype A] in
theorem budget (hp : ∀ i g, 0 < p i g) (hh : ∀ i, ∑ g, h i g = 1) (i : A) :
    ∑ g, p i g * bundle p h x i g = x i := by
  simp only [bundle,mul_div_cancel₀ _ (hp i _).ne',← Finset.mul_sum,hh,mul_one]

omit [Fintype A] in
theorem scaled (hp : ∀ i g, 0 < p i g) (hh : ∀ i, ∑ g, h i g = 1)
    (hx : ∀ i, 0 < x i) (i j : A) : cost p h x i j = x i * contrast p h x i j := by
  simp only [cost,contrast,mul_sub,Finset.sum_sub_distrib,budget p h x hp hh,
    Finset.mul_sum,mul_one]
  congr 1
  refine Finset.sum_congr rfl fun g _ => ?_
  unfold bundle
  have := hx i
  field_simp

def Normalized :=
  ∃ u μ : A → ℝ, u o = 0 ∧ ∑ i, μ i = Fintype.card A ∧ (∀ i, 0 < μ i) ∧
    ∀ i j, i ≠ j → 0 ≤ u i - u j + μ i * contrast p h x i j

theorem normalized_iff (hp : ∀ i g, 0 < p i g) (hh : ∀ i, ∑ g, h i g = 1)
    (hx : ∀ i, 0 < x i) : GARP (cost p h x) ↔ Normalized o p h x := by
  constructor
  · intro hG
    obtain ⟨u,r,hr,hu⟩ := construct _ hG
    letI : Nonempty A := ⟨o⟩
    let M := ∑ i, r i * x i
    have hm : 0 < M := Finset.sum_pos (fun i _ => mul_pos (hr i) (hx i)) Finset.univ_nonempty
    let a := (Fintype.card A:ℝ)/M
    have ha : 0 < a := div_pos (Nat.cast_pos.mpr Fintype.card_pos) hm
    refine ⟨fun i => a*(u i-u o),fun i => a*(r i*x i),by simp,?_,
      fun i => mul_pos ha (mul_pos (hr _) (hx _)),fun i j hij => ?_⟩
    · rw [← Finset.mul_sum]
      exact div_mul_cancel₀ _ hm.ne'
    · have he := hu i j hij
      rw [scaled p h x hp hh hx] at he
      linarith only [mul_le_mul_of_nonneg_left he ha.le]
  · rintro ⟨u,r,_,_,hr,hu⟩
    apply revealed _ (by intro i; simp [cost])
    refine ⟨u,fun i => r i / x i,fun i => div_pos (hr i) (hx i),fun i j hij => ?_⟩
    rw [scaled p h x hp hh hx,← mul_assoc,div_mul_cancel₀ _ (hx i).ne']
    linarith only [hu i j hij]

theorem comparison_count : 17*6*4*((5*20)*(5*20-1)) = (4039200:ℕ) := by norm_num

end AHT.Applications.Engel.Demand
