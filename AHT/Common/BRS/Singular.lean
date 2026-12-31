import AHT.Common.BRS.Contrasts

/-! Both singular value bounds, simultaneously over every dimension. -/
noncomputable section
open Finset
namespace AHT.Common.BRS
variable {κ d q t : ℕ}
open Module Submodule
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open AHT.Common.Geometry ContinuousLinearMap
variable [CompleteSpace H] {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℝ L]
  [CompleteSpace L] {k w : ℕ} {X : Dictionary κ d H} {W : Dictionary k w L}
  {s : Levels} {A T : H →L[ℝ] L} {β v : ℝ} {J₀ : ℕ}

def retained (n : ℕ) := max (n/10) 1

structure Paired (X : Dictionary κ d H) (W : Dictionary k w L) (A : H →L[ℝ] L)
    (β : ℝ) (J₀ : ℕ) : Prop where
  positive : 0 < β
  norm : ‖A‖ ≤ 1
  forward : ∀ n ≥ J₀, Pairs A (X.upper n) (W.lower (10*n)) β
  backward : ∀ n ≥ J₀, Pairs (adjoint A) (W.upper (retained n)) (X.lower n) β

def Good (X : Dictionary κ d H) (W : Dictionary k w L) (P : H →L[ℝ] L)
    (v c M : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ B : Coords (retained n) →ₗᵢ[ℝ] Coords (10*n),
    Set.range (fun y => W.frame (10*n) (B y)) ⊆ Set.range (W.frame (retained n)) →
    Bounds (X.frame n) (W.frame (10*n)) B P c (decay v n) (M * decay v n)

theorem small_upper (s : Levels) (κ d : ℕ) {n : ℕ} (hv : 0 ≤ v) (hn : 0 < n)
    (hs : n ≤ s.volume d 0) : 1 ≤ (s.cover κ d : ℝ)^v * decay v n := by
  have hf : 0 < factor κ d s.h := by unfold factor; positivity
  have hh : n ≤ s.cover κ d * 1 := by
    rw [mul_one]
    exact hs.trans ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ hf))
  simpa [decay] using decay_compare hv hn hh

variable [NeZero d] (z : Contrasts X s)

theorem uniform_bounds (h : Paired X W A β J₀) (hv : 0 ≤ v) (hj : J₀ ≤ s.volume d 0)
    {P : H →L[ℝ] L} {c : ℝ} (r : Robust A c β P)
    (hi : ∀ n : ℕ, 0 < n → n < J₀ → c ≤ AHT.Spectral.minStretch (compress (X.frame n) (W.frame n) P)) :
    Good X W (P.comp (z.damp hv).op) v c ((s.cover κ d : ℝ)^v) := by
  intro n hn B hb
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : NeZero (retained n) := ⟨by unfold retained; omega⟩
  by_cases ht : J₀ ≤ n
  · exact large_blocks r (h.forward n ht) (h.backward n ht) (X.in_upper n) (X.sub_range n)
      (W.sub_range _) (fun y => by
        obtain ⟨u,hu⟩ := hb (Set.mem_range_self y)
        rw [← hu]
        exact W.in_upper _ _)
      (fun _ hx _ he => z.at_upper hx he) (fun _ hx _ he => z.at_lower hx he)
      (Set.Ioc_subset_Icc_self (decay_unit hv hn)) (z.slow hv hn) (z.fast hv hn)
  · have hs := (le_of_not_ge ht).trans hj
    exact small_blocks r (hi n hn (lt_of_not_ge ht)) (W.nested (by omega))
      (fun y => W.nested (by unfold retained; omega : retained n ≤ n) (hb (Set.mem_range_self y)))
      (z.fixed hv hn hs) (decay_unit hv hn).2 (small_upper s κ d hv hn hs)

theorem uniform_mixing (h : Paired X W A β J₀) (ht : ‖T‖ ≤ 1)
    (hi : ∀ n : ℕ, 0 < n → n ≤ J₀ → Function.Injective (compress (X.frame n) (W.frame n) T)) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, ∃ ω ∈ Set.Ioo (0:ℝ) 1, ∃ c : ℝ, 0 < c ∧
      ∀ s : Levels, J₀ ≤ s.volume d 0 → ∀ z : Contrasts X s, ∀ v : ℝ, ∀ hv : 0 ≤ v,
      (∀ i, T (z.φ i) = 0) → ∀ S : H →L[ℝ] L, ‖S‖ ≤ 1 → (∀ i, S (z.φ i) = 0) →
      Good X W (blend ω (blend t (A.comp (z.damp hv).op) T) S) v c ((s.cover κ d : ℝ)^v) := by
  obtain ⟨t,ht,ω,ho,c,hc,hr⟩ := robust_repair (range J₀)
    (fun i => X.frame (i+1)) (fun i => W.frame (i+1)) h.norm ht
    (fun i h => hi (i+1) (Nat.succ_pos _) (mem_range.mp h)) h.positive
  refine ⟨t,ht,ω,ho,c,hc,fun s hs z v hv hz S hn hz' => ?_⟩
  rw [Geometry.factor A t ω ((z.damp hv).vanish T hz) ((z.damp hv).vanish S hz')]
  apply uniform_bounds z h hv hs (hr S hn).1
  rintro (_|n) hp hl
  · omega
  · exact (hr S hn).2 n (mem_range.mpr (by omega))

end AHT.Common.BRS
