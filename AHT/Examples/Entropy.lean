import AHT.Power.BracketEntropy

/-! # Finite signed sums of pointwise bracketing covers -/

open AHT.Power Real
noncomputable section
namespace AHT.Examples.Entropy

variable {X P : Type*} [MeasurableSpace X]

def Bound (f : P → X → ℝ) (q : ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ entropy (Set.range f) C q

variable {f g : P → X → ℝ} {q : ℝ}

theorem weaken {r : ℝ} (h : Bound f q) (hr : q ≤ r) : Bound f r := by
  obtain ⟨C,hC,hf⟩ := h
  refine ⟨C,hC, fun ε hε h1 => ?_⟩
  obtain ⟨c,hc⟩ := hf ε hε h1
  exact ⟨c, hc.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_ge hε h1 (neg_le_neg hr)) hC)⟩

def plus (b c : Bracket X) : Bracket X :=
  ⟨fun x => b.lo x + c.lo x,fun x => b.hi x + c.hi x,
    b.lo_meas.add c.lo_meas,b.hi_meas.add c.hi_meas⟩

theorem add [Nonempty P] (hf : Bound f q) (hg : Bound g q) :
    Bound (fun p x => f p x + g p x) q := by
  obtain ⟨A,hA,h⟩ := hf
  obtain ⟨B,hB,k⟩ := hg
  refine ⟨(A+B)*2^q, by positivity, fun ε hε h1 => ?_⟩
  obtain ⟨a,ha⟩ := h (ε/2) (half_pos hε) (by linarith)
  obtain ⟨b,hb⟩ := k (ε/2) (half_pos hε) (by linarith)
  let c : Cover (Set.range (fun p x => f p x + g p x)) ε := {
    Index := a.Index × b.Index
    bracket := fun i => plus (a.bracket i.1) (b.bracket i.2)
    ordered := fun i x => add_le_add (a.ordered i.1 x) (b.ordered i.2 x)
    width := by
      intro i x
      simp only [plus]
      linarith [a.width i.1 x,b.width i.2 x]
    covers := by
      rintro _ ⟨p,rfl⟩
      obtain ⟨i,hi⟩ := a.covers _ ⟨p,rfl⟩
      obtain ⟨j,hj⟩ := b.covers _ ⟨p,rfl⟩
      exact ⟨(i,j),fun x => add_le_add (hi.1 x) (hj.1 x),
        fun x => add_le_add (hi.2 x) (hj.2 x)⟩ }
  obtain ⟨p⟩ := ‹Nonempty P›
  have hi : (Fintype.card a.Index : ℝ) ≠ 0 := by
    obtain ⟨i,_⟩ := a.covers _ ⟨p,rfl⟩
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty a.Index from ⟨i⟩)).ne'
  have hj : (Fintype.card b.Index : ℝ) ≠ 0 := by
    obtain ⟨i,_⟩ := b.covers _ ⟨p,rfl⟩
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty b.Index from ⟨i⟩)).ne'
  refine ⟨c, ?_⟩
  change log (Fintype.card (a.Index × b.Index)) ≤ _
  rw [Fintype.card_prod,Nat.cast_mul,log_mul hi hj]
  apply (add_le_add ha hb).trans
  rw [div_rpow hε.le (by norm_num : (0:ℝ) ≤ 2),rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    div_inv_eq_mul]
  exact le_of_eq (by ring)

theorem neg (hf : Bound f q) : Bound (fun p x => -f p x) q := by
  obtain ⟨A,hA,h⟩ := hf
  refine ⟨A,hA, fun ε hε h1 => ?_⟩
  obtain ⟨a,ha⟩ := h ε hε h1
  let c : Cover (Set.range (fun p x => -f p x)) ε := {
    Index := a.Index
    bracket := fun i => ⟨fun x => -(a.bracket i).hi x,fun x => -(a.bracket i).lo x,
      (a.bracket i).hi_meas.neg,(a.bracket i).lo_meas.neg⟩
    ordered := fun i x => neg_le_neg (a.ordered i x)
    width := fun i x => by simpa only [neg_sub_neg] using a.width i x
    covers := by
      rintro _ ⟨p,rfl⟩
      obtain ⟨i,hi⟩ := a.covers _ ⟨p,rfl⟩
      exact ⟨i,fun x => neg_le_neg (hi.2 x),fun x => neg_le_neg (hi.1 x)⟩ }
  exact ⟨c,ha⟩

theorem sign (hf : Bound f q) (n : ℕ) : Bound (fun p x => (-1:ℝ)^n * f p x) q := by
  induction n with
  | zero => simpa using hf
  | succ n ih => simpa only [pow_succ, mul_neg_one, neg_mul] using neg ih

theorem zero : Bound (fun (_ : P) (_ : X) => (0:ℝ)) q := by
  refine ⟨0,le_rfl, fun ε hε _ => ?_⟩
  let c : Cover (Set.range (fun (_ : P) (_ : X) => (0:ℝ))) ε := {
    Index := Unit
    bracket := fun _ => ⟨0,0,measurable_const,measurable_const⟩
    ordered := fun _ => le_rfl
    width := fun _ _ => by simpa using hε.le
    covers := by
      rintro _ ⟨_,rfl⟩
      exact ⟨(),le_rfl,le_rfl⟩ }
  exact ⟨c,by simp [c]⟩

theorem sum [Nonempty P] {I : Type*} (s : Finset I) (v : I → P → X → ℝ)
    (h : ∀ i ∈ s, Bound (v i) q) : Bound (fun p x => ∑ i ∈ s, v i p x) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (P := P) (X := X) (q := q))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end AHT.Examples.Entropy
