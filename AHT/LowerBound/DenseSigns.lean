import AHT.LowerBound.ProductPrior
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Products of two independent vectors of paired signs. -/
noncomputable section
open Finset Real
namespace AHT.LowerBound.Dense

def coin : Prior Bool where
  p _ := 1/2
  nonneg _ := by norm_num
  total := by norm_num [Fintype.sum_bool]

def sign (b : Bool) : ℝ := if b then 1 else -1

variable {K J : ℕ}

def mass (θ : Fin K → Bool) := Prior.weight (fun _ => coin) θ

theorem mass_nonneg (θ : Fin K → Bool) : 0 ≤ mass θ := Prior.weight_nonneg _ _

theorem mass_sum (K : ℕ) : ∑ θ : Fin K → Bool, mass θ = 1 :=
  Prior.weights_sum (fun _ => coin)

theorem factor (a : Bool) (x : ℝ) :
    (∑ b, coin.p b * exp (sign a * sign b * x)) = cosh x := by
  cases a <;> simp [coin, sign, Real.cosh_eq] <;> ring

theorem mgf (θ : Fin K → Bool) (u : Fin K → ℝ) :
    (∑ φ, mass φ * exp (∑ k, sign (θ k) * sign (φ k) * u k)) = ∏ k, cosh (u k) := by
  simp only [mass, Prior.weight, Real.exp_sum, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun k b =>
    coin.p b * exp (sign (θ k) * sign b * u k))]
  simp only [factor]

def cross (v : Fin K → ℝ) (θ φ : Fin K → Bool) :=
  1 + ∑ k, sign (θ k) * sign (φ k) * v k

theorem chi (v : Fin K → ℝ) (h : ∀ θ φ, 0 ≤ cross v θ φ) (n : ℕ) :
    (∑ θ, ∑ φ, mass θ * mass φ * cross v θ φ ^ n) ≤ exp ((n:ℝ)^2/2 * ∑ k, v k^2) := by
  have ht (θ : Fin K → Bool) :
      (∑ φ, mass φ * cross v θ φ ^ n) ≤ ∏ k, cosh (n * v k) := by
    rw [← mgf θ (fun k => n * v k)]
    apply sum_le_sum
    intro φ _
    apply mul_le_mul_of_nonneg_left _ (mass_nonneg φ)
    have he := pow_le_pow_left₀ (h θ φ)
      ((add_comm _ _).le.trans (Real.add_one_le_exp _)) n
    rw [← exp_nat_mul, mul_sum] at he
    convert he using 1
    congr 1
    exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
  calc
    _ = ∑ θ, mass θ * ∑ φ, mass φ * cross v θ φ ^ n := by simp only [mul_sum, mul_assoc]
    _ ≤ ∑ θ : Fin K → Bool, mass θ * ∏ k, cosh (n * v k) :=
      sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (ht θ) (mass_nonneg θ)
    _ = ∏ k, cosh (n * v k) := by rw [← sum_mul, mass_sum, one_mul]
    _ ≤ ∏ k, exp ((n * v k)^2/2) :=
      prod_le_prod (fun _ _ => (cosh_pos _).le) (fun _ _ => cosh_le_exp_half_sq _)
    _ = _ := by
      rw [← exp_sum, mul_sum]
      congr 1
      exact sum_congr rfl (fun _ _ => by ring)

def paired (e : Fin K × Bool ≃ Fin J) (θ : Fin K → Bool) (j : Fin J) :=
  sign (θ (e.symm j).1) * sign (e.symm j).2

theorem paired_eval (e : Fin K × Bool ≃ Fin J) (θ : Fin K → Bool) (k : Fin K) (b : Bool) :
    paired e θ (e (k,b)) = sign (θ k) * sign b := by simp [paired]

theorem paired_sum (e : Fin K × Bool ≃ Fin J) (θ : Fin K → Bool) (f : Fin J → ℝ) :
    (∑ j, paired e θ j * f j) =
      ∑ k, sign (θ k) * (f (e (k,true)) - f (e (k,false))) := by
  rw [← e.sum_comp (fun j => paired e θ j * f j), Fintype.sum_prod_type]
  apply sum_congr rfl
  intro k _
  simp only [Fintype.sum_bool, paired_eval]
  cases θ k <;> simp [sign] <;> ring

theorem paired_zero (e : Fin K × Bool ≃ Fin J) (θ : Fin K → Bool) :
    ∑ j, paired e θ j = 0 := by simpa using paired_sum e θ (fun _ => 1)

theorem paired_count (e : Fin K × Bool ≃ Fin J) : K * 2 = J := by
  simpa using Fintype.card_congr e

theorem inactive (e : Fin K × Bool ≃ Fin J) (θ : Fin K → Bool) :
    ∃ S : Finset (Fin J), S.card = K ∧ ∀ j ∈ S, paired e θ j = -1 := by
  let f := fun k : Fin K => e (k,!(θ k))
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst (e.injective h)
  refine ⟨univ.image f, by rw [card_image_of_injective _ hf, card_univ, Fintype.card_fin], ?_⟩
  intro j hj
  obtain ⟨k,_,rfl⟩ := mem_image.mp hj
  rw [show f k = e (k,!(θ k)) from rfl, paired_eval]
  cases θ k <;> simp [sign]

end AHT.LowerBound.Dense
