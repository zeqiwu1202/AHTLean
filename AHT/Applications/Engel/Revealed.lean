import AHT.Applications.Engel.Tail

/-! Finite revealed preference. A rank obtained by counting non-reachable
alternatives strictly increases along every strictly cheaper comparison.
Exponentiating that rank constructs feasible utility levels and multipliers. -/
noncomputable section
open MeasureTheory Set AHT.Size
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel.Demand
open Relation
variable {A : Type} (c : A → A → ℝ)

def reachable (a b : A) := ReflTransGen (fun i j => c i j ≤ 0) a b
def GARP := ∀ i j, reachable c i j → 0 ≤ c j i
def Afriat := ∃ u r : A → ℝ, (∀ i, 0 < r i) ∧
  ∀ i j, i ≠ j → u j ≤ u i + r i * c i j

theorem revealed (hz : ∀ i, c i i = 0) (h : Afriat c) : GARP c := by
  obtain ⟨u,r,hr,hu⟩ := h
  intro i j hij
  have he : u j ≤ u i := by
    induction hij with
    | refl => exact le_rfl
    | @tail a b _ hab ih =>
      by_cases h : a = b
      · exact h ▸ ih
      exact (hu a b h).trans (by linarith [mul_nonpos_of_nonneg_of_nonpos (hr a).le hab])
  by_cases h : j = i
  · subst j
    exact (hz i).ge
  by_contra! hn
  linarith [hu j i h,mul_neg_of_pos_of_neg (hr j) hn]

variable [Fintype A]

open scoped Classical
def excluded (i : A) := Finset.univ.filter fun j => ¬ reachable c i j

theorem excluded_sub {i j : A} (h : c i j ≤ 0) : excluded c i ⊆ excluded c j := by
  intro a ha
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun he =>
    (Finset.mem_filter.mp ha).2 (ReflTransGen.head h he)⟩

theorem excluded_lt (hg : GARP c) {i j : A} (h : c i j < 0) :
    (excluded c i).card < (excluded c j).card := by
  refine Finset.card_lt_card ⟨excluded_sub c h.le,fun he => ?_⟩
  have hi : i ∈ excluded c j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun hh => h.not_ge (hg j i hh)⟩
  exact (Finset.mem_filter.mp (he hi)).2 ReflTransGen.refl

theorem construct (hg : GARP c) : Afriat c := by
  obtain ⟨C,hC⟩ := (Set.finite_range (fun p : A × A =>
    max 1 (max |c p.1 p.2| (c p.1 p.2)⁻¹))).bddAbove
  let D := max 1 C
  have hD : 1 ≤ D := le_max_left _ _
  have hd : 0 < D := one_pos.trans_le hD
  let B := 1+D^2
  have hB : 1 ≤ B := le_add_of_nonneg_right (sq_nonneg _)
  let v (i : A) := B ^ (excluded c i).card
  have hv (i : A) : 0 < v i := pow_pos (one_pos.trans_le hB) _
  refine ⟨fun i => -v i,fun i => v i * D,fun i => mul_pos (hv i) hd,fun i j _ => ?_⟩
  have hc : max |c i j| (c i j)⁻¹ ≤ D :=
    (le_max_right _ _).trans ((hC (Set.mem_range_self (i,j))).trans (le_max_right _ _))
  rcases lt_trichotomy (c i j) 0 with h|h|h
  · have he : v i * B ≤ v j := by
      rw [show v i * B = B ^ ((excluded c i).card + 1) by rw [pow_succ]]
      exact pow_le_pow_right₀ hB (excluded_lt c hg h)
    have hh := (neg_le_abs (c i j)).trans ((le_max_left _ _).trans hc)
    unfold B at he
    nlinarith only [he,mul_le_mul_of_nonneg_left hh (mul_pos (hv i) hd).le]
  · have he : v i ≤ v j :=
      pow_le_pow_right₀ hB (Finset.card_le_card (excluded_sub c h.le))
    rw [h,mul_zero,add_zero]
    exact neg_le_neg he
  · have hh := (inv_le_iff_one_le_mul₀ h).mp ((le_max_right _ _).trans hc)
    nlinarith only [hv j,mul_le_mul_of_nonneg_left hh (hv i).le]

end AHT.Applications.Engel.Demand
