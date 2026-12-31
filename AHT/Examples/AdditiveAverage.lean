import AHT.Examples.Additive
import AHT.Examples.Entropy
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Averages over the anchor and the additive entropy exponent -/

open Finset MeasureTheory Real AHT.Power
noncomputable section
namespace AHT.Examples.Additive

variable {I X : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace X]
  {P : Measure (I → X)} [IsProbabilityMeasure P] {H : Set ((I → X) → ℝ)}
  {K : Type*} [Fintype K] {d : ℕ} {t : K → Finset I}

def average (P : Measure (I → X)) (s : Finset I) (φ : (I → X) → ℝ) (x : I → X) :=
  ∫ z, φ (hybrid x z s) ∂P

theorem decomposition {φ : (I → X) → ℝ} {a : ℝ} {f : K → (I → X) → ℝ}
    (hf : ∀ k, Depends (f k) (t k)) (hd : ∀ k, (t k).card ≤ d) (he : φ = sumBlocks a f)
    (x : I → X) (hi : ∀ s, Integrable (fun z => φ (hybrid x z s)) P) :
    φ x = ∑ s ∈ univ.powerset with s.card ≤ d,
      ∑ u ∈ s.powerset, (-1:ℝ)^(s.card-u.card) * average P u φ x := by
  let v := fun s u : Finset I => fun z => (-1:ℝ)^(s.card-u.card) * φ (hybrid x z u)
  let J := univ.powerset.filter (fun s : Finset I => s.card ≤ d)
  have hv (s u : Finset I) : Integrable (v s u) P := (hi u).const_mul _
  have hsum (s : Finset I) : Integrable (fun z => ∑ u ∈ s.powerset, v s u z) P :=
    integrable_finsetSum _ fun u _ => hv s u
  have heq (z : I → X) : φ x = ∑ s ∈ J, ∑ u ∈ s.powerset, v s u z := by
    simpa only [J,v,he,diff,Function.comp_apply] using truncate a hf hd x z
  calc
    _ = ∫ _ : I → X, φ x ∂P := by simp
    _ = ∫ z, ∑ s ∈ J, ∑ u ∈ s.powerset, v s u z ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall heq)
    _ = _ := by
      rw [integral_finsetSum J (fun s _ => hsum s)]
      apply sum_congr rfl
      intro s _
      rw [integral_finsetSum s.powerset (fun u _ => hv s u)]
      simp only [v,integral_const_mul,average]

private def signed (n : ℕ) (b : Bracket X) : Bracket X :=
  if (-1:ℝ)^n = 1 then b else ⟨fun x => -b.hi x,fun x => -b.lo x,b.hi_meas.neg,b.lo_meas.neg⟩

private def bracketSum (s : Finset I) (b : I → Bracket X) : Bracket X :=
  ⟨fun x => ∑ i ∈ s, (b i).lo x,fun x => ∑ i ∈ s, (b i).hi x,
    Finset.measurable_fun_sum s (fun i _ => (b i).lo_meas),
    Finset.measurable_fun_sum s (fun i _ => (b i).hi_meas)⟩

omit [Fintype I] [DecidableEq I] in
private theorem sum_contains {s : Finset I} {b : I → Bracket X} {f : I → X → ℝ}
    (h : ∀ i ∈ s, (b i).Contains (f i)) :
    (bracketSum s b).Contains (fun x => ∑ i ∈ s, f i x) :=
  ⟨fun x => sum_le_sum (fun i hi => (h i hi).1 x),fun x => sum_le_sum (fun i hi => (h i hi).2 x)⟩

omit [Fintype I] [DecidableEq I] in
private theorem sum_width {s : Finset I} {b : I → Bracket X} {r : I → ℝ}
    (h : ∀ i ∈ s, (b i).lo ≤ (b i).hi ∧ (b i).Narrow (r i)) :
    (bracketSum s b).lo ≤ (bracketSum s b).hi ∧ (bracketSum s b).Narrow (∑ i ∈ s, r i) := by
  refine ⟨fun x => sum_le_sum (fun i hi => (h i hi).1 x),fun x => ?_⟩
  simp only [bracketSum,← sum_sub_distrib]
  exact sum_le_sum (fun i hi => (h i hi).2 x)

omit [DecidableEq I] in
theorem width_count (d : ℕ) :
    (∑ s ∈ univ.powerset with (s : Finset I).card ≤ d, (2:ℝ)^s.card) ≤ 3^Fintype.card I := by
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans_eq ?_
  simpa only [prod_const,card_univ,show (1:ℝ)+2 = 3 by norm_num] using
    (prod_one_add (f := fun _ : I => (2:ℝ)) univ).symm

/-- The input for each nonconstant component is the low-dimensional
Sobolev ball entropy after projection to its coordinate subspace. -/
theorem entropy_of_average [Nonempty H] {p : ℝ} (hp : 0 < p) (hd : ∀ k, (t k).card ≤ d)
    (hH : ∀ φ ∈ H, ∃ (a : ℝ) (f : K → (I → X) → ℝ),
      (∀ k, Depends (f k) (t k)) ∧ φ = sumBlocks a f)
    (hi : ∀ φ ∈ H, ∀ (x : I → X) s, Integrable (fun z => φ (hybrid x z s)) P)
    (hd' : 0 < d)
    (h0 : ∃ B : ℝ, 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ c : Cover (Set.range (fun φ : H => average P ∅ φ)) ε,
        log (Fintype.card c.Index) ≤ B * log (exp 1 / ε))
    (he : ∀ s : Finset I, s.Nonempty → s.card ≤ d →
      Entropy.Bound (fun φ : H => average P s φ) (s.card / p)) :
    ∃ C : ℝ, 0 ≤ C ∧ entropy H C (d / p) := by
  let J := univ.powerset.filter (fun s : Finset I => s.card ≤ d)
  let A (u : J) := fun φ : H => average P u.val φ
  let cost (u : J) (δ : ℝ) :=
    if u.val = ∅ then log (exp 1 / δ) else δ ^ (-(u.val.card / p))
  have ha (u : J) : ∃ B : ℝ, 0 ≤ B ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ c : Cover (Set.range (A u)) δ, log (Fintype.card c.Index) ≤ B * cost u δ := by
    have hu := (mem_filter.mp u.property).2
    rcases eq_empty_or_nonempty u.val with h|h
    · have ea : A u = fun φ : H => average P ∅ φ := by
        funext φ
        exact congrArg (fun s => average P s φ) h
      rw [ea]
      simpa only [cost,h,if_true] using h0
    simpa only [cost,A,if_neg h.ne_empty,Entropy.Bound,entropy] using he _ h hu
  have hq : 0 < (d:ℝ)/p := by positivity
  choose B hB hb using ha
  let D : ℝ := 3^Fintype.card I
  have hD : 1 ≤ D := one_le_pow₀ (by norm_num)
  have hD' : 0 < D := zero_lt_one.trans_le hD
  refine ⟨(∑ u, B u)*(1+1/(d/p))*D^(d/p),
    mul_nonneg (mul_nonneg (sum_nonneg fun i _ => hB i) (by positivity)) (by positivity),?_⟩
  intro ε hε h1
  let δ := ε/D
  have hδ : 0 < δ := div_pos hε hD'
  choose c hc using fun u => hb u δ hδ (div_le_one_of_le₀ (h1.trans hD) hD'.le)
  let L := ∀ u : J, (c u).Index
  let e := Fintype.equivFin L
  let key (u : Finset I) : J :=
    if h : u ∈ J then ⟨u,h⟩ else ⟨∅,by simp [J]⟩
  have key_eq {s u : Finset I} (hs : s ∈ J) (hu : u ∈ s.powerset) : (key u).val = u := by
    have hj : u ∈ J := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
      (card_le_card (mem_powerset.mp hu)).trans (mem_filter.mp hs).2⟩
    simp [key,hj]
  let item (i : L) (s u : Finset I) :=
    signed (s.card-u.card) ((c (key u)).bracket (i (key u)))
  let block (i : L) (s : Finset I) := bracketSum s.powerset (item i s)
  have hw (i : L) : (bracketSum J (block i)).lo ≤ (bracketSum J (block i)).hi ∧
      (bracketSum J (block i)).Narrow ε := by
    have hw' (s : Finset I) (_ : s ∈ J) :
        (block i s).lo ≤ (block i s).hi ∧ (block i s).Narrow ((2:ℝ)^s.card*δ) := by
      have heq : (2:ℝ)^s.card * δ = ∑ _ ∈ s.powerset, δ := by simp [card_powerset]
      rw [heq]
      apply sum_width
      intro u _
      have h := (c (key u)).ordered (i (key u))
      have h' := (c (key u)).width (i (key u))
      unfold item signed
      split
      · exact ⟨h,h'⟩
      exact ⟨fun x => neg_le_neg (h x),fun x => by simpa only [neg_sub_neg] using h' x⟩
    obtain ⟨ho,hn⟩ := sum_width hw'
    refine ⟨ho,fun x => (hn x).trans ?_⟩
    rw [← sum_mul]
    exact (mul_le_mul_of_nonneg_right (width_count (I := I) d) hδ.le).trans_eq
      (mul_div_cancel₀ ε hD'.ne')
  let cover : Cover H ε := {
    Index := Fin (Fintype.card L)
    bracket := fun j => bracketSum J (block (e.symm j))
    ordered := fun j => (hw (e.symm j)).1
    width := fun j => (hw (e.symm j)).2
    covers := by
      intro φ hφ
      choose i hit using fun u => (c u).covers _ ⟨⟨φ,hφ⟩,rfl⟩
      refine ⟨e i,?_⟩
      rw [e.symm_apply_apply]
      obtain ⟨a,g,hg,hg'⟩ := hH φ hφ
      have eq : φ = fun x => ∑ s ∈ J, ∑ u ∈ s.powerset,
          (-1:ℝ)^(s.card-u.card)*average P u φ x :=
        funext (fun x => decomposition hg hd hg' x (hi := hi φ hφ x))
      rw [eq]
      apply sum_contains
      intro s hs
      apply sum_contains
      intro u hu
      have hz := hit (key u)
      change ((c _).bracket _).Contains (average P (key u).val φ) at hz
      rw [key_eq hs hu] at hz
      unfold item signed
      split
      · rename_i h
        simpa only [h,one_mul] using hz
      rename_i h
      have hn := (neg_one_pow_eq_or ℝ (s.card-u.card)).resolve_left h
      simp only [hn,neg_one_mul]
      exact ⟨fun x => neg_le_neg (hz.2 x),fun x => neg_le_neg (hz.1 x)⟩ }
  refine ⟨cover,?_⟩
  have hn (u : J) : (Fintype.card (c u).Index : ℝ) ≠ 0 := by
    obtain ⟨φ⟩ := ‹Nonempty H›
    obtain ⟨i,_⟩ := (c u).covers _ ⟨φ,rfl⟩
    exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty (c u).Index from ⟨i⟩)).ne'
  change log (Fintype.card (Fin (Fintype.card L))) ≤ _
  rw [Fintype.card_fin]
  unfold L
  rw [Fintype.card_pi,Nat.cast_prod,log_prod (fun u _ => hn u)]
  have hcount := sum_le_sum (s := univ) (fun u _ => hc u)
  have hδ₁ : δ ≤ 1 := div_le_one_of_le₀ (h1.trans hD) hD'.le
  have hcost (u : J) : cost u δ ≤ (1+1/(d/p))*δ^(-(d/p)) := by
    unfold cost
    split
    · rw [log_div (exp_pos _).ne' hδ.ne', log_exp,add_mul,one_mul,div_mul_eq_mul_div,one_mul]
      have hi := log_le_sub_one_of_pos (rpow_pos_of_pos hδ (-(d/p)))
      rw [log_rpow hδ] at hi
      have hlog : -log δ ≤ δ ^ (-(d/p)) / (d/p) := (le_div_iff₀ hq).mpr (by linarith)
      linarith [one_le_weight hδ hδ₁ hq.le]
    · have hu := (mem_filter.mp u.property).2
      exact (rpow_le_rpow_of_exponent_ge hδ hδ₁ (neg_le_neg
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hu) hp.le))).trans
          (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))
  refine hcount.trans ((sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
    (hcost u) (hB u)).trans_eq ?_)
  rw [← sum_mul]
  unfold δ
  rw [div_rpow hε.le hD'.le,rpow_neg hD'.le,div_inv_eq_mul]
  ring

omit [MeasurableSpace X] [DecidableEq I] [Fintype I] in
theorem partial_linearity (f : (I → X) → ℝ) (g : K → X → ℝ) (j : K → I) (S : Finset I)
    (h : Depends f S) (hd : 1 ≤ S.card) :
    ∃ (F : Option K → (I → X) → ℝ) (s : Option K → Finset I),
      (∀ i, Depends (F i) (s i)) ∧ (∀ i, (s i).card ≤ S.card) ∧
      (fun x => f x + ∑ k, g k (x (j k))) = sumBlocks 0 F := by
  classical
  refine ⟨fun i => i.elim f fun k x => g k (x (j k)),
    fun i => i.elim S fun k => {j k}, ?_, ?_, ?_⟩
  · rintro (_|k)
    · exact h
    intro x y he
    exact congrArg (g k) (he (j k) (mem_singleton_self _))
  · rintro (_|k)
    · exact le_rfl
    simpa using hd
  · funext x
    simp [sumBlocks,Fintype.sum_option]

end AHT.Examples.Additive
