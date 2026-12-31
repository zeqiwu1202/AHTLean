import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! Measurable selection in the mean and quantile Engel applications.
A box with a fixed indicator vector has continuous constraints and cost.
The quantile criterion need not be continuous across different vectors. -/
noncomputable section
open Set TopologicalSpace
namespace AHT.Applications.Engel.Selection

variable {X : Type}

/-- The feasible trial supplies the cap even when no minimum exists. -/
def Selected (f : X → ℝ) (S : Set X) (U ε : ℝ) (x : X) : Prop :=
  x ∈ S ∧ f x ≤ min U (sInf (f '' S) + ε) ∧
    ((∃ y ∈ S, IsMinOn f S y) → IsMinOn f S x)

theorem Selected.cap {f : X → ℝ} {S : Set X} {U ε : ℝ} {x : X}
    (h : Selected f S U ε x) : f x ≤ U :=
  h.2.1.trans (min_le_left ..)

theorem attainable {f : X → ℝ} {S : Set X} {U ε : ℝ} (hε : 0 < ε)
    (hu : U ∈ f '' S) (hb : BddBelow (f '' S)) :
    ∃ x, Selected f S U ε x := by
  by_cases hm : ∃ y ∈ S, IsMinOn f S y
  · obtain ⟨y, hy, hmin⟩ := hm
    obtain ⟨u, hu, rfl⟩ := hu
    have h : f y ≤ sInf (f '' S) := by
      refine le_csInf ⟨_, y, hy, rfl⟩ ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hmin hz
    exact ⟨y, hy, le_min (hmin hu) (h.trans (le_add_of_nonneg_right hε.le)), fun _ => hmin⟩
  have hlt : sInf (f '' S) < U := by
    apply lt_of_le_of_ne (csInf_le hb hu)
    obtain ⟨u, hu, rfl⟩ := hu
    exact fun he => hm ⟨u, hu, fun z hz => he.ge.trans (csInf_le hb ⟨z, hz, rfl⟩)⟩
  obtain ⟨_, ⟨x,hx,rfl⟩, h⟩ := exists_lt_of_csInf_lt (s := f '' S) ⟨U,hu⟩
    (lt_min hlt (lt_add_of_pos_right _ hε))
  exact ⟨x, hx, h.le, fun hh => (hm hh).elim⟩

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι]

/-- A constraint is represented by its left side minus its right side.
Finite conjunctions take the maximum, and equality uses the absolute error. -/
structure Regular (g : Ω → (ι → ℝ) → ℝ) : Prop where
  continuous : ∀ z, Continuous (g z)
  measurable : ∀ x, Measurable fun z => g z x

def region (K : Set (ι → ℝ)) (g : Ω → (ι → ℝ) → ℝ) (z : Ω) :=
  K ∩ {x | g z x ≤ 0}

variable {K : Set (ι → ℝ)} {g f : Ω → (ι → ℝ) → ℝ}

def RationalBox (K : Set (ι → ℝ)) : Prop :=
  ∃ a b : ι → ℚ, K = Icc (fun i => (a i : ℝ)) (fun i => (b i : ℝ))

omit [Fintype ι] in
theorem RationalBox.parameters (m : ℕ) (multiplier : ι → Bool) :
    RationalBox (Icc (fun i => if multiplier i then 1 / ((m : ℝ) + 1) else -((m : ℝ) + 1))
      (fun _ => (m : ℝ) + 1)) := by
  refine ⟨fun i => if multiplier i then 1 / ((m : ℚ) + 1) else -((m : ℚ) + 1),
    fun _ => (m : ℚ) + 1,?_⟩
  simp [apply_ite Rat.cast]

omit [Fintype ι] in
theorem RationalBox.compact (hk : RationalBox K) : IsCompact K := by
  obtain ⟨a,b,rfl⟩ := hk
  exact isCompact_Icc

omit [Fintype ι] in
theorem RationalBox.points (hk : RationalBox K) (h : K.Nonempty) :
    ∃ u : (ι → ℚ) → K, DenseRange u ∧
      ∀ q, ∃ r : ι → ℚ, (u q).val = fun i => (r i : ℝ) := by
  obtain ⟨a,b,rfl⟩ := hk
  let A := fun i => (a i : ℝ)
  let B := fun i => (b i : ℝ)
  have hab : A ≤ B := nonempty_Icc.mp h
  let clip := fun x : ι → ℝ => fun i => max (A i) (min (B i) (x i))
  have hc : Continuous clip := continuous_pi fun i =>
    continuous_const.max (continuous_const.min (continuous_apply i))
  have hm (x) : clip x ∈ Icc A B :=
    ⟨fun _ => le_max_left ..,fun i => max_le (hab i) (min_le_left ..)⟩
  let p := fun x => (⟨clip x,hm x⟩ : Icc A B)
  have cp : Continuous p := hc.subtype_mk hm
  have sp : Function.Surjective p := by
    rintro ⟨x,hx⟩
    refine ⟨x,Subtype.ext (funext fun i => ?_)⟩
    change max (A i) (min (B i) (x i)) = x i
    rw [min_eq_right (hx.2 i),max_eq_right (hx.1 i)]
  let cast := fun q : ι → ℚ => fun i => (q i : ℝ)
  have dc : DenseRange cast := DenseRange.piMap (f := fun _ : ι => fun r : ℚ => (r : ℝ))
    fun _ => Rat.denseRange_cast
  refine ⟨p ∘ cast,sp.denseRange.comp dc cp,fun q => ?_⟩
  refine ⟨fun i => max (a i) (min (b i) (q i)),funext fun i => ?_⟩
  simp [p,clip,A,B,cast]

theorem measurable_nonempty (hk : RationalBox K) (hg : Regular g) :
    MeasurableSet {z | (region K g z).Nonempty} := by
  by_cases h : K.Nonempty
  · obtain ⟨u,hu,_⟩ := hk.points h
    have he : {z | (region K g z).Nonempty} =
        ⋂ m : ℕ, ⋃ j : ι → ℚ, {z | g z (u j) < 1 / ((m:ℝ) + 1)} := by
      ext z
      simp only [mem_setOf_eq,mem_iInter,mem_iUnion]
      constructor
      · rintro ⟨x,hx,hv⟩ m
        exact hu.exists_mem_open
          (s := {u : K | g z u < 1 / ((m:ℝ) + 1)})
          (isOpen_lt ((hg.continuous z).comp continuous_subtype_val) continuous_const)
          ⟨⟨x,hx⟩, lt_of_le_of_lt (show g z x ≤ 0 from hv) (show (0:ℝ) < 1 / ((m:ℝ)+1) by positivity)⟩
      · intro hz
        obtain ⟨x,hx,hm⟩ := hk.compact.exists_isMinOn h (hg.continuous z).continuousOn
        refine ⟨x,hx,?_⟩
        change g z x ≤ 0
        by_contra! hp
        obtain ⟨m,hm'⟩ := exists_nat_one_div_lt hp
        obtain ⟨j,hj⟩ := hz m
        exact (lt_irrefl _) ((hm (u j).property).trans_lt (hj.trans hm'))
    rw [he]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iUnion fun j =>
      measurableSet_lt (hg.measurable (u j)) measurable_const
  · have he : {z | (region K g z).Nonempty} = ∅ :=
      eq_empty_of_forall_notMem fun _ ⟨x,hx,_⟩ => h ⟨x,hx⟩
    rw [he]
    exact MeasurableSet.empty

omit [Fintype ι] in
theorem Regular.restrict (hg : Regular g) (hf : Regular f) {v : Ω → ℝ} (hv : Measurable v) :
    Regular (fun z x => max (g z x) (f z x - v z)) :=
  ⟨fun z => (hg.continuous z).max ((hf.continuous z).sub continuous_const),
    fun x => (hg.measurable x).max ((hf.measurable x).sub hv)⟩

theorem minimum (hk : RationalBox K) (hg : Regular g) (hf : Regular f) :
    ∃ v : Ω → ℝ, Measurable v ∧ ∀ z, (region K g z).Nonempty →
      ∃ x ∈ region K g z, f z x = v z ∧ IsMinOn (f z) (region K g z) x := by
  classical
  let v z := if (region K g z).Nonempty then sInf (f z '' region K g z) else 0
  have hv (z) (hne : (region K g z).Nonempty) :
      ∃ x ∈ region K g z, f z x = v z ∧ IsMinOn (f z) (region K g z) x := by
    have hc : IsCompact (region K g z) :=
      hk.compact.inter_right (isClosed_le (hg.continuous z) continuous_const)
    obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn hne (hf.continuous z).continuousOn
    refine ⟨x,hx,?_,hm⟩
    rw [show v z = _ from if_pos hne]
    symm
    apply IsLeast.csInf_eq
    exact ⟨⟨x,hx,rfl⟩,by rintro _ ⟨u,hu,rfl⟩; exact hm hu⟩
  refine ⟨v,measurable_of_Iic fun r => ?_,hv⟩
  let a := fun z x => max (g z x) (f z x - r)
  have he : v ⁻¹' Iic r = {z | (region K a z).Nonempty} ∪
      ({z | (region K g z).Nonempty}ᶜ ∩ {_z : Ω | (0:ℝ) ≤ r}) := by
    ext z
    simp only [mem_preimage,mem_Iic,mem_union,mem_setOf_eq,mem_inter_iff,mem_compl_iff]
    constructor
    · intro hz
      by_cases h : (region K g z).Nonempty
      · obtain ⟨x,hx,hv',_⟩ := hv z h
        exact Or.inl ⟨x,hx.1,max_le hx.2 (sub_nonpos.mpr (hv'.le.trans hz))⟩
      · exact Or.inr ⟨h,by simpa [v,h] using hz⟩
    · rintro (⟨x,hx,hle⟩ | ⟨h,hz⟩)
      · change max (g z x) (f z x - r) ≤ 0 at hle
        obtain ⟨hx',hxr⟩ := max_le_iff.mp hle
        have hxg : x ∈ region K g z := ⟨hx,hx'⟩
        obtain ⟨u,_,hu,hm⟩ := hv z ⟨x,hxg⟩
        exact hu.ge.trans ((hm hxg).trans (sub_nonpos.mp hxr))
      · simpa [v,h] using hz
  rw [he]
  exact (measurable_nonempty hk (hg.restrict hf measurable_const)).union
    ((measurable_nonempty hk hg).compl.inter (measurableSet_le measurable_const measurable_const))

/-- After fixing the objective, minimize the coordinates in the listed order. -/
def Tie : List ι → Set (ι → ℝ) → (ι → ℝ) → Prop
  | [], _, _ => True
  | i :: l, S, x => IsMinOn (fun y => y i) S x ∧ Tie l (S ∩ {y | y i = x i}) x

omit [Fintype ι] in
private theorem trim {v : ℝ} {G F : (ι → ℝ) → ℝ}
    {x : ι → ℝ} (_hx : x ∈ K ∩ {y | G y ≤ 0}) (hv : F x = v)
    (hm : IsMinOn F (K ∩ {y | G y ≤ 0}) x) :
    K ∩ {y | max (G y) (F y - v) ≤ 0} =
    (K ∩ {y | G y ≤ 0}) ∩ {y | F y = v} := by
  ext y
  simp only [mem_inter_iff,mem_setOf_eq,max_le_iff,sub_nonpos]
  exact ⟨fun ⟨hy, hg, hf⟩ => ⟨⟨hy,hg⟩,le_antisymm hf (hv.ge.trans (hm ⟨hy,hg⟩))⟩,
    fun ⟨⟨hy,hg⟩,hf⟩ => ⟨hy,hg,hf.le⟩⟩

private theorem coordinates (hk : RationalBox K) (hg : Regular g) (l : List ι) :
    ∃ x : Ω → ι → ℝ, (∀ i ∈ l, Measurable fun z => x z i) ∧
      (∀ z, ¬ (region K g z).Nonempty → x z = 0) ∧
      ∀ z, (region K g z).Nonempty → x z ∈ region K g z ∧ Tie l (region K g z) (x z) := by
  classical
  induction l generalizing g with
  | nil =>
    refine ⟨fun z => if h : (region K g z).Nonempty then h.choose else 0,
      by simp,fun z hz => dif_neg hz,fun z hz => ?_⟩
    simp only [dif_pos hz]
    exact ⟨hz.choose_spec, trivial⟩
  | cons i l ih =>
    let c := fun (_ : Ω) (x : ι → ℝ) => x i
    have hc : Regular c := ⟨fun _ => continuous_apply i,fun _ => measurable_const⟩
    obtain ⟨v,hv,hm⟩ := minimum hk hg hc
    let a := fun z x => max (g z x) (x i - v z)
    obtain ⟨x,hx,h0,ht⟩ := ih (hg.restrict hc hv)
    have he (z) (hz : (region K g z).Nonempty) :
        (x z ∈ region K g z ∧ Tie (i :: l) (region K g z) (x z)) ∧ x z i = v z := by
      obtain ⟨y,hy,hyv,hmin⟩ := hm z hz
      have ha : region K a z = region K g z ∩ {w | w i = v z} := trim hy hyv hmin
      have hne : (region K a z).Nonempty := ha.symm ▸ ⟨y,hy,hyv⟩
      have hp : x z ∈ region K a z ∧ Tie l (region K a z) (x z) := ht z hne
      rw [ha] at hp
      have eq : x z i = v z := hp.1.2
      refine ⟨⟨hp.1.1,fun y' hy' => eq.le.trans (hyv.ge.trans (hmin hy')),?_⟩,eq⟩
      rw [eq]
      exact hp.2
    have hz (z) (hn : ¬ (region K g z).Nonempty) : x z = 0 :=
      h0 z fun ⟨w,hw,hle⟩ => hn ⟨w,hw,(max_le_iff.mp (show max (g z w) (w i - v z) ≤ 0 from hle)).1⟩
    refine ⟨x,?_,hz,fun z hn => (he z hn).1⟩
    intro j hj
    rcases List.mem_cons.mp hj with rfl | h
    · have eq : (fun z => x z j) =
          fun z => if (region K g z).Nonempty then v z else 0 := by
        funext z
        split
        · exact (he z ‹_›).2
        · rw [hz z ‹_›]; rfl
      rw [eq]
      exact Measurable.ite (measurable_nonempty hk hg) hv measurable_const
    · exact hx j h

theorem compact_choice (hk : RationalBox K) (hg : Regular g) (hf : Regular f)
    {l : List ι} (hl : ∀ i, i ∈ l) :
    ∃ (x : Ω → ι → ℝ) (v : Ω → ℝ), Measurable x ∧ Measurable v ∧
      ∀ z, (region K g z).Nonempty → x z ∈ region K g z ∧
        f z (x z) = v z ∧ IsMinOn (f z) (region K g z) (x z) ∧
        Tie l (region K g z ∩ {y | f z y = v z}) (x z) := by
  obtain ⟨v,hv,hm⟩ := minimum hk hg hf
  obtain ⟨x,hx,_,ht⟩ := coordinates hk (hg.restrict hf hv) l
  refine ⟨x,v,measurable_pi_iff.mpr fun i => hx i (hl i), hv,fun z hz => ?_⟩
  obtain ⟨y,hy,hyv,hmin⟩ := hm z hz
  specialize ht z ⟨y,hy.1,max_le hy.2 (sub_nonpos.mpr hyv.le)⟩
  unfold region at ht
  rw [trim hy hyv hmin] at ht
  have eq : f z (x z) = v z := ht.1.2
  exact ⟨ht.1.1,eq,fun _ hu => eq.le.trans (hyv.ge.trans (hmin hu)),ht.2⟩

/-- Order the compact problems by increasing box size, and within each
box by the chosen ordering of the finitely many indicator vectors. -/
theorem measurable_choice (S : Ω → Set (ι → ℝ)) (F : Ω → (ι → ℝ) → ℝ)
    (B : ℕ → Set (ι → ℝ)) (G C : ℕ → Ω → (ι → ℝ) → ℝ)
    (hk : ∀ n, RationalBox (B n)) (hg : ∀ n, Regular (G n)) (hc : ∀ n, Regular (C n))
    (cover : ∀ z x, x ∈ S z ↔ ∃ n, x ∈ region (B n) (G n) z)
    (agree : ∀ n z x, x ∈ region (B n) (G n) z → F z x = C n z x)
    (hb : ∀ z, BddBelow (F z '' S z)) {U : Ω → ℝ} (hu : Measurable U)
    (htrial : ∀ z, U z ∈ F z '' S z) {ε : ℝ} (he : 0 < ε)
    {l : List ι} (hl : ∀ i, i ∈ l) :
    ∃ (x : Ω → ι → ℝ) (k : Ω → ℕ), Measurable x ∧ Measurable k ∧
      ∀ z, Selected (F z) (S z) (U z) ε (x z) ∧
        x z ∈ region (B (k z)) (G (k z)) z ∧
        IsMinOn (C (k z) z) (region (B (k z)) (G (k z)) z) (x z) ∧
        Tie l (region (B (k z)) (G (k z)) z ∩ {y | C (k z) z y = C (k z) z (x z)}) (x z) ∧
        ∀ j y, y ∈ region (B j) (G j) z → Selected (F z) (S z) (U z) ε y → k z ≤ j := by
  classical
  let D n := region (B n) (G n)
  choose x v mx mv localMin using fun n => compact_choice (hk n) (hg n) (hc n) hl
  let V z := sInf (F z '' S z)
  have lower (z) (y) (hy : y ∈ S z) : V z ≤ F z y := csInf_le (hb z) ⟨y,hy,rfl⟩
  have val (n z) (h : (D n z).Nonempty) : F z (x n z) = v n z :=
    (agree n z _ (localMin n z h).1).trans (localMin n z h).2.1
  have cmp (n z y) (h : y ∈ D n z) : v n z ≤ F z y := by
    obtain ⟨_,hv,hm,_⟩ := localMin n z ⟨y,h⟩
    rw [agree n z _ h,← hv]
    exact hm h
  have mem (n z) (h : (D n z).Nonempty) : x n z ∈ S z :=
    (cover z _).mpr ⟨n,(localMin n z h).1⟩
  have md (n) : MeasurableSet {z | (D n z).Nonempty} := measurable_nonempty (hk n) (hg n)
  have mV : Measurable V := by
    refine measurable_of_Iio fun r => ?_
    have eq : V ⁻¹' Iio r = ⋃ n, {z | (D n z).Nonempty} ∩ {z | v n z < r} := by
      ext z
      simp only [mem_preimage,mem_Iio,mem_iUnion,mem_inter_iff,mem_setOf_eq]
      constructor
      · intro h
        obtain ⟨_,⟨y,hy,rfl⟩,hr⟩ := exists_lt_of_csInf_lt (s := F z '' S z)
          ⟨_,htrial z⟩ h
        obtain ⟨n,hn⟩ := (cover z y).mp hy
        exact ⟨n,⟨y,hn⟩,(cmp n z y hn).trans_lt hr⟩
      · rintro ⟨n,hn,hr⟩
        exact (lower z _ (mem n z hn)).trans_lt ((val n z hn).trans_lt hr)
    rw [eq]
    exact MeasurableSet.iUnion fun n => (md n).inter (measurableSet_lt (mv n) measurable_const)
  let attained z := ∃ y ∈ S z, IsMinOn (F z) (S z) y
  have least (z y) (h : IsMinOn (F z) (S z) y) : F z y ≤ V z := by
    refine le_csInf ⟨_,htrial z⟩ ?_
    rintro _ ⟨w,hw,rfl⟩
    exact h hw
  have ma : MeasurableSet {z | attained z} := by
    have eq : {z | attained z} = ⋃ n, {z | (D n z).Nonempty} ∩ {z | v n z ≤ V z} := by
      ext z
      simp only [mem_setOf_eq,mem_iUnion,mem_inter_iff]
      constructor
      · rintro ⟨y,hy,hm⟩
        obtain ⟨n,hn⟩ := (cover z y).mp hy
        exact ⟨n,⟨y,hn⟩,(cmp n z y hn).trans (least z y hm)⟩
      · rintro ⟨n,hn,hle⟩
        exact ⟨x n z,mem n z hn,fun w hw =>
          (val n z hn).le.trans (hle.trans (lower z w hw))⟩
    rw [eq]
    exact MeasurableSet.iUnion fun n => (md n).inter (measurableSet_le (mv n) mV)
  let ok n z := (D n z).Nonempty ∧ v n z ≤ min (U z) (V z + ε) ∧
    (¬ attained z ∨ v n z ≤ V z)
  have mok (n) : MeasurableSet {z | ok n z} :=
    (md n).inter ((measurableSet_le (mv n) (hu.min (mV.add measurable_const))).inter
      (ma.compl.union (measurableSet_le (mv n) mV)))
  have good (z j y) (hj : y ∈ D j z) (hy : Selected (F z) (S z) (U z) ε y) : ok j z := by
    refine ⟨⟨y,hj⟩,(cmp j z y hj).trans hy.2.1,?_⟩
    by_cases h : attained z
    · exact Or.inr ((cmp j z y hj).trans (least z y (hy.2.2 h)))
    · exact Or.inl h
  have hex (z) : ∃ n, ok n z := by
    obtain ⟨y,hy⟩ := attainable he (htrial z) (hb z)
    obtain ⟨n,hn⟩ := (cover z _).mp hy.1
    exact ⟨n,good z n y hn hy⟩
  refine ⟨_,_,Measurable.find mx mok hex,measurable_find (p := fun z n => ok n z) hex mok,?_⟩
  intro z
  let n := Nat.find (hex z)
  obtain ⟨hn,hcap,hbest⟩ : ok n z := Nat.find_spec (hex z)
  obtain ⟨hx,hv,hm,ht⟩ := localMin n z hn
  refine ⟨⟨mem n z hn,(val n z hn).le.trans hcap,fun h w hw =>
    (val n z hn).le.trans ((hbest.resolve_left (not_not.mpr h)).trans (lower z w hw))⟩,
    hx,hm,?_,fun j y hj hy => Nat.find_min' (hex z) (good z j y hj hy)⟩
  rw [← hv] at ht
  exact ht

open Filter

private theorem small {a : ℝ} (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, 1 / ((m : ℝ) + 1) ≤ a := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt ha
  exact (eventually_ge_atTop n).mono fun m hm =>
    (one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hm) 1)).trans hn.le

/-- Ordinary coordinates include the coefficients and utilities. The
positive coordinates are the Afriat multipliers. The margins for the
zero indicators can be imposed at the same box size. -/
theorem box_cover {A H : Type} [Finite A] [Finite H]
    (x : ι → ℝ) (μ : A → ℝ) (hp : ∀ i, 0 < μ i) (s y : H → ℝ) :
    ∃ m : ℕ, (∀ i, x i ∈ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1)) ∧
      (∀ i, μ i ∈ Icc (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1)) ∧
      ∀ i, s i < y i → s i ≤ y i - 1 / ((m : ℝ) + 1) := by
  have large (a : ℝ) : ∀ᶠ m : ℕ in atTop, a ≤ (m:ℝ) + 1 := by
    obtain ⟨n,hn⟩ := exists_nat_gt a
    exact (eventually_ge_atTop n).mono fun _ hm =>
      (hn.le.trans (Nat.cast_le.mpr hm)).trans (le_add_of_nonneg_right zero_le_one)
  have hx : ∀ᶠ m : ℕ in atTop, ∀ i, |x i| ≤ (m:ℝ) + 1 := eventually_all.mpr fun i => large _
  have hu : ∀ᶠ m : ℕ in atTop, ∀ i, μ i ∈ Icc (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1) :=
    eventually_all.mpr fun i => (small (hp i)).and (large _)
  have hs : ∀ᶠ m : ℕ in atTop, ∀ i, s i < y i → s i ≤ y i - 1 / ((m:ℝ) + 1) := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : s i < y i
    · exact (small (sub_pos.mpr h)).mono fun _ h' _ => by linarith only [h']
    · exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨m,hx',hu',hs'⟩ := (hx.and (hu.and hs)).exists
  exact ⟨m,fun i => abs_le.mp (hx' i),hu',hs'⟩

theorem indicator_cell {H : Type} (s y : H → ℝ) (b : H → Bool) (m : ℕ)
    (h : ∀ i, if b i then y i ≤ s i else s i ≤ y i - 1 / ((m:ℝ) + 1)) :
    (fun i => decide (y i ≤ s i)) = b := by
  funext i
  specialize h i
  cases e : b i
  · simp only [e,Bool.false_eq_true,if_false] at h
    exact decide_eq_false (not_le_of_gt (h.trans_lt (sub_lt_self _ (by positivity))))
  · simp only [e,if_true] at h
    exact decide_eq_true h

end AHT.Applications.Engel.Selection
