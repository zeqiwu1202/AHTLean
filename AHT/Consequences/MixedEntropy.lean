import AHT.Examples.Coding
import AHT.Examples.Cube

/-! # Entropy of fixed sums of components on different domains -/

namespace AHT.Consequences
noncomputable section

open Power Examples Examples.Spectrum LowerBound.FourierSpace Real

variable {X P : Type*} [MeasurableSpace X]

theorem pullback_entropy {S : Type*} [MeasurableSpace S] {proj : X → S} (hm : Measurable proj)
    {H : Set (S → ℝ)} {q : ℝ} (he : ∃ C, 0 ≤ C ∧ entropy H C q)
    (g : P → S → ℝ) (hg : ∀ p, g p ∈ H) :
    Entropy.Bound (fun p x => g p (proj x)) q := by
  obtain ⟨C,hC,h⟩ := he
  refine ⟨C,hC,fun ε hε h1 => ?_⟩
  obtain ⟨c,hc⟩ := h ε hε h1
  let b : Cover (Set.range (fun p x => g p (proj x))) ε := {
    Index := c.Index
    bracket := fun i => ⟨(c.bracket i).lo ∘ proj,(c.bracket i).hi ∘ proj,
      (c.bracket i).lo_meas.comp hm,(c.bracket i).hi_meas.comp hm⟩
    ordered := fun i x => c.ordered i (proj x)
    width := fun i x => c.width i (proj x)
    covers := by
      rintro _ ⟨p,rfl⟩
      obtain ⟨i,h₁,h₂⟩ := c.covers _ (hg p)
      exact ⟨i,fun x => h₁ (proj x),fun x => h₂ (proj x)⟩ }
  exact ⟨b,hc⟩

variable [Nonempty P]

theorem mixed_entropy {L : Type*} [Fintype L] {S : L → Type*} [∀ i, MeasurableSpace (S i)]
    (proj : ∀ i, X → S i) (hm : ∀ i, Measurable (proj i))
    (g : ∀ i, P → S i → ℝ) (H : ∀ i, Set (S i → ℝ)) (hg : ∀ i p, g i p ∈ H i)
    (q : L → ℝ) (he : ∀ i, ∃ C, 0 ≤ C ∧ entropy (H i) C (q i))
    {Q R : ℝ} (hQ : 0 < Q) (hq : ∀ i, q i ≤ Q)
    (c : P → ℝ) (hr : 0 ≤ R) (hc : ∀ p, |c p| ≤ R) :
    Entropy.Bound (fun p x => c p + ∑ i, g i p (proj i x)) Q := by
  refine Entropy.add (Coding.constant hr hQ c hc)
    (Entropy.sum Finset.univ (fun i p x => g i p (proj i x)) ?_)
  intro i _
  exact Entropy.weaken (pullback_entropy (hm i) (he i) (g i) (hg i)) (hq i)

/-- Cube specialization of the bounded-domain entropy input already
used by the appendix. Domains, exponents and radii can vary with i. -/
theorem mixed_cube (hNP : NicklPoetscher) {L : Type*} [Fintype L] [Nonempty L]
    (d : L → ℕ) (p R : L → ℝ) (hd : ∀ i, 0 < d i)
    (hp : ∀ i, (d i:ℝ) < 2*p i) (hR : ∀ i, 0 ≤ R i)
    (proj : ∀ i, X → Cube (d i)) (hm : ∀ i, Measurable (proj i))
    (z : ∀ i, P → Coeff (d i)) (hz : ∀ i t, ‖z i t‖ ≤ R i)
    (c : P → ℝ) {M : ℝ} (hr : 0 ≤ M) (hc : ∀ t, |c t| ≤ M) :
    Entropy.Bound (fun t x => c t + ∑ i, cubeValue (hp i) (z i t) (proj i x))
      (Finset.univ.sup' Finset.univ_nonempty (fun i => (d i:ℝ) / p i)) := by
  refine mixed_entropy proj hm (fun i t => cubeValue (hp i) (z i t))
    (fun i => {f | ∃ y, ‖y‖ ≤ R i ∧ cubeValue (hp i) y = f})
    (fun i t => ⟨z i t,hz i t,rfl⟩) (fun i => (d i:ℝ) / p i)
    (fun i => hNP _ (hd i) _ (hp i) _ (hR i)) ?_ ?_ c hr hc
  · obtain ⟨i⟩ := ‹Nonempty L›
    have h : 0 < (d i:ℝ) := by exact_mod_cast hd i
    exact (div_pos h (by linarith [hp i] : 0 < p i)).trans_le
      (Finset.le_sup' (fun j => (d j:ℝ)/p j) (Finset.mem_univ i))
  · exact fun i => Finset.le_sup' (fun j => (d j:ℝ)/p j) (Finset.mem_univ i)

theorem parametric {J : Type} [Fintype J] (f : P → X → ℝ) (hf : ∀ p, Measurable (f p))
    (θ : P → J → ℝ) {R D : ℝ} (hr : 0 ≤ R) (hd : 0 < D)
    (hθ : ∀ p j, |θ p j| ≤ R)
    (hl : ∀ p p' x ε, 0 < ε → (∀ j, |θ p j - θ p' j| ≤ ε) →
      |f p x - f p' x| ≤ D * ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ c : Cover (Set.range f) ε,
      log (Fintype.card c.Index) ≤ C * log (exp 1 / ε) := by
  classical
  let b : ℝ := 1/(2*D)
  have hb : 0 < b := by unfold b; positivity
  have hk : 0 ≤ log (2*R/b+1) := log_nonneg (le_add_of_nonneg_left (by positivity))
  refine ⟨Fintype.card J * (log (2*R/b+1)+1),by positivity,fun ε he h1 => ?_⟩
  choose a ha hcost using fun j : J =>
    Coding.grid hr (mul_pos hb he) (fun p => θ p j) (fun p => hθ p j)
  obtain ⟨c,hc⟩ := Coding.cover (a := Coding.all a) hf he
    (fun p p' h x => (hl p p' x _ (mul_pos hb he)
      (fun j => ha j _ _ (Coding.all_eq h j))).trans_eq (by unfold b; field_simp))
  refine ⟨c,?_⟩
  rw [hc,Coding.all_cost,mul_assoc]
  have hg := Coding.grid_bound hr hb (zero_le_one : (0:ℝ) ≤ 1) he h1
  rw [Real.rpow_one] at hg
  exact (Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => (hcost j).trans hg).trans_eq
    (by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul])

end
end AHT.Consequences
