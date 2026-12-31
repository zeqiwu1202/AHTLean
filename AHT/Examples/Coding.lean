import AHT.Examples.Entropy

/-! # Converting finite approximations to measurable brackets -/

open Real Finset AHT.Power
noncomputable section
namespace AHT.Examples

structure Coding (P : Type*) where
  I : Type
  [fin : Fintype I]
  label : P → I

attribute [instance] Coding.fin

namespace Coding

variable {P X : Type*} {ε C q : ℝ}

def cost (a : Coding P) := log (Fintype.card a.I)

def Small (a : Coding P) (f : P → X → ℝ) (ε : ℝ) :=
  ∀ p p', a.label p = a.label p' → ∀ x, |f p x - f p' x| ≤ ε

def pair (a b : Coding P) : Coding P :=
  { I := a.I × b.I, label := fun p => (a.label p,b.label p) }

def all {J : Type} [Fintype J] [DecidableEq J] (a : J → Coding P) : Coding P :=
  { I := ∀ j, (a j).I, label := fun p j => (a j).label p }

theorem card_ne [Nonempty P] (a : Coding P) : (Fintype.card a.I : ℝ) ≠ 0 := by
  obtain ⟨p⟩ := ‹Nonempty P›
  exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty a.I from ⟨a.label p⟩)).ne'

theorem pair_cost [Nonempty P] (a b : Coding P) :
    (a.pair b).cost = a.cost + b.cost := by
  change log (Fintype.card (a.I × b.I)) = _
  rw [Fintype.card_prod,Nat.cast_mul,log_mul (card_ne a) (card_ne b)]
  rfl

theorem all_cost [Nonempty P] {J : Type} [Fintype J] [DecidableEq J] (a : J → Coding P) :
    (all a).cost = ∑ j, (a j).cost := by
  change log (Fintype.card (∀ j, (a j).I)) = _
  rw [Fintype.card_pi, Nat.cast_prod, log_prod (fun i _ => card_ne (a i))]
  rfl

theorem pair_eq {a b : Coding P} {p p' : P} (h : (a.pair b).label p = (a.pair b).label p') :
    a.label p = a.label p' ∧ b.label p = b.label p' :=
  ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem all_eq {J : Type} [Fintype J] [DecidableEq J] {a : J → Coding P}
    {p p' : P} (h : (all a).label p = (all a).label p') (j : J) :
    (a j).label p = (a j).label p' := congrFun h j

theorem cover [MeasurableSpace X] [Nonempty P] {a : Coding P}
    {f : P → X → ℝ} (hm : ∀ p, Measurable (f p)) (he : 0 < ε) (h : a.Small f (ε/2)) :
    ∃ c : Cover (Set.range f) ε, log (Fintype.card c.Index) = a.cost := by
  classical
  let rep := Function.invFun a.label
  let b : Cover (Set.range f) ε := {
    Index := a.I
    bracket := fun i => ⟨fun x => f (rep i) x - ε / 2,fun x => f (rep i) x + ε / 2,
      (hm _).sub measurable_const,(hm _).add measurable_const⟩
    ordered := fun i x => by dsimp; linarith
    width := fun i x => by dsimp; linarith
    covers := by
      rintro _ ⟨p,rfl⟩
      have hh := h p (rep (a.label p)) (Function.invFun_eq ⟨p,rfl⟩).symm
      exact ⟨a.label p, fun x => by dsimp; linarith [(abs_le.mp (hh x)).1],
        fun x => by dsimp; linarith [(abs_le.mp (hh x)).2]⟩ }
  exact ⟨b,rfl⟩

theorem of_cover [MeasurableSpace X] {f : P → X → ℝ}
    (c : Cover (Set.range f) ε) :
    ∃ a : Coding P, a.Small f ε ∧ a.cost = log (Fintype.card c.Index) := by
  choose lab hl using fun p : P => c.covers (f p) ⟨p,rfl⟩
  let a : Coding P := {I := c.Index,label := lab}
  refine ⟨a,?_,rfl⟩
  intro p p' h x
  change lab p = lab p' at h
  obtain ⟨h1,h2⟩ := hl p
  rw [h] at h1 h2
  rw [abs_le]
  constructor <;> linarith [h1 x,h2 x,(hl p').1 x,(hl p').2 x,c.width (lab p') x]

theorem grid {R w : ℝ} (hr : 0 ≤ R) (hw : 0 < w) (v : P → ℝ) (hv : ∀ p, |v p| ≤ R) :
    ∃ a : Coding P, (∀ p p', a.label p = a.label p' → |v p - v p'| ≤ w) ∧
      a.cost ≤ log (2 * R / w + 1) := by
  let n := ⌊2 * R / w⌋₊ + 1
  let k := fun p => ⌊(v p + R)/w⌋₊
  have hk (p : P) : k p < n := Nat.lt_succ_of_le (Nat.floor_mono
    (div_le_div_of_nonneg_right (by linarith [(abs_le.mp (hv p)).2]) hw.le))
  let a : Coding P := {I := Fin n,label := fun p => ⟨k p,hk p⟩}
  refine ⟨a,?_,?_⟩
  · have hh (p : P) : (k p:ℝ) * w ≤ v p + R ∧ v p + R < ((k p:ℝ) + 1) * w :=
      ⟨(le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg
        (by linarith [(abs_le.mp (hv p)).1]) hw.le)),(div_lt_iff₀ hw).mp (Nat.lt_floor_add_one _)⟩
    intro p p' h
    have he : k p = k p' := congrArg Fin.val h
    have h1 := hh p
    rw [he] at h1
    rw [abs_le]
    constructor <;> linarith [hh p']
  · change log (Fintype.card (Fin n)) ≤ _
    rw [Fintype.card_fin]
    apply log_le_log (by unfold n; positivity)
    unfold n
    push_cast
    exact add_le_add_left (Nat.floor_le (by positivity)) _

theorem grid_bound {R D r : ℝ} (hr : 0 ≤ R) (hd : 0 < D) (hs : 0 ≤ r)
    (he : 0 < ε) (h1 : ε ≤ 1) :
    log (2 * R / (D * ε ^ r) + 1) ≤ (log (2 * R / D + 1) + r) * log (exp 1 / ε) := by
  have h0 := log_nonpos he.le h1
  have hC : 0 ≤ log (2 * R / D + 1) := log_nonneg (by
    exact le_add_of_nonneg_left (by positivity))
  have h2 : 1 ≤ 1 / ε ^ r := one_le_div (by positivity) |>.mpr (rpow_le_one he.le h1 hs)
  have h3 : 2 * R / (D * ε ^ r) + 1 ≤ (2 * R / D + 1) / ε ^ r := by
    rw [add_div, div_mul_eq_div_div]
    linarith
  apply (log_le_log (by positivity) h3).trans
  rw [log_div (by positivity) (by positivity),log_rpow he, log_div (exp_pos _).ne' he.ne',
    log_exp]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hC h0]

theorem grid_power {R D r : ℝ} (hr : 0 ≤ R) (hd : 0 < D) (hs : 0 ≤ r)
    (hq : 0 < q) (v : P → ℝ) (hv : ∀ p, |v p| ≤ R)
    (he : 0 < ε) (h1 : ε ≤ 1) :
    ∃ a : Coding P, (∀ p p', a.label p = a.label p' → |v p - v p'| ≤ D * ε^r) ∧
      a.cost ≤ (log (2 * R / D + 1) + r) * (1 + 1/q) * ε^(-q) := by
  obtain ⟨a, ha, hb⟩ := grid hr (by positivity : 0 < D * ε^r) v hv
  refine ⟨a,ha,(hb.trans (grid_bound hr hd hs he h1)).trans ?_⟩
  rw [mul_assoc]
  have hC : 0 ≤ log (2 * R / D + 1) := log_nonneg
    (le_add_of_nonneg_left (by positivity))
  apply mul_le_mul_of_nonneg_left _ (add_nonneg hC hs)
  rw [log_div (exp_pos _).ne' he.ne', log_exp, add_mul, one_mul, div_mul_eq_mul_div, one_mul]
  have hi := log_le_sub_one_of_pos (rpow_pos_of_pos he (-q))
  rw [log_rpow he] at hi
  have hlog : -log ε ≤ ε ^ (-q) / q := (le_div_iff₀ hq).mpr (by linarith)
  linarith [one_le_weight he h1 hq.le]

theorem constant_log [MeasurableSpace X] [Nonempty P] {R : ℝ} (hr : 0 ≤ R)
    (v : P → ℝ) (hv : ∀ p, |v p| ≤ R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ c : Cover (Set.range (fun p (_ : X) => v p)) ε,
        log (Fintype.card c.Index) ≤ B * log (exp 1 / ε) := by
  have hC : 0 ≤ log (2 * R / (1/2) + 1) := log_nonneg
    (le_add_of_nonneg_left (by positivity))
  refine ⟨log (2 * R / (1/2) + 1) + 1,by positivity,fun ε he h1 => ?_⟩
  obtain ⟨a,ha,hb⟩ := grid hr (by positivity : 0 < (1/2:ℝ) * ε^(1:ℝ)) v hv
  obtain ⟨c,hc⟩ := cover (a := a) (f := fun p (_ : X) => v p)
    (fun _ => measurable_const) he (fun p p' h _ => by
      simpa only [rpow_one, one_div, inv_mul_eq_div] using ha p p' h)
  exact ⟨c,hc.le.trans (hb.trans (grid_bound hr (by norm_num) zero_le_one he h1))⟩

theorem constant [MeasurableSpace X] [Nonempty P] {R : ℝ} (hr : 0 ≤ R)
    (hq : 0 < q) (v : P → ℝ) (hv : ∀ p, |v p| ≤ R) :
    Entropy.Bound (fun p (_ : X) => v p) q := by
  obtain ⟨B,hB,h⟩ := constant_log (X := X) hr v hv
  exact ⟨_,by positivity,log_entropy_as_power hB hq h⟩

end Coding
end AHT.Examples
