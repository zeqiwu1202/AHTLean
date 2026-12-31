import AHT.Common.Pairing.Grafting

/-! Simultaneous affine substitution, with the coefficient norm in any fixed
basis of the joint polynomial space. -/
open Filter Set
open scoped Topology
noncomputable section
namespace AHT.Common.Pairing.Tree.Joint

variable {K ι A E : Type} [Fintype K] [Fintype ι] [DecidableEq ι]
  [Fintype A] [TopologicalSpace A] [AddCommGroup E] [Module ℝ E]

abbrev Forest (K ι A : Type) := K → Tree ι A

def patchAll (f : C(Forest K ι A,ℝ)) (p : List ι) (x : Forest K ι A) : C(Forest K ι A,ℝ) :=
  ⟨fun y => f (fun i => replace p (x i) (y i)), f.continuous.comp
    (continuous_pi fun i => (continuous_replace p).comp (continuous_const.prodMk (continuous_apply i)))⟩

structure JointStable (P : Submodule ℝ C(Forest K ι A,ℝ)) : Prop where
  closed : ∀ f ∈ P, ∀ p t, patchAll f p t ∈ P
  faithful : ∀ f ∈ P, f ≠ 0 → ∀ p t, patchAll f p t ≠ 0

omit [Fintype A] in
theorem joint_stable [Nontrivial ι] [Nonempty A] {Z : Tree ι A → E}
    (R : Recurrence Z) (hs : spanDiff Z = ⊤) (n : ℕ) :
    JointStable (polySpace (fun t : Forest K ι A => fun i => Z (t i)) n) := by
  classical
  have aux (p : List ι) (t : Forest K ι A) :
      ∃ (L : (K → E) →ₗ[ℝ] (K → E)) (b : K → E), Function.Surjective L ∧
      ∀ y : Forest K ι A, (fun i => Z (replace p (t i) (y i))) = L (fun i => Z (y i)) + b := by
    choose l b hl hb using fun i => R.affine p (t i)
    let L : (K → E) →ₗ[ℝ] (K → E) := LinearMap.pi fun i =>
      (l i).comp (LinearMap.proj i)
    refine ⟨L,b,?_,fun y => funext fun i => hb i _⟩
    intro z
    choose x hx using fun i => hl i (z i)
    exact ⟨x,funext hx⟩
  constructor
  · rintro f ⟨g,hg,he⟩ p t
    obtain ⟨L,b,_,h⟩ := aux p t
    exact ⟨_,hg.affine L b,fun y => (he _).trans (congrArg g (h y))⟩
  · rintro f ⟨g,hg,he⟩ hf p t hz
    obtain ⟨L,b,hL,h⟩ := aux p t
    have hzero := Separates.product (R.separates hs) (hg.affine L b) (by
      intro y
      rw [← h,← he]
      exact congrArg (fun F : C(Forest K ι A,ℝ) => F y) hz)
    apply hf
    ext x
    obtain ⟨u,hu⟩ := hL ((fun i => Z (x i)) - b)
    have ht := hzero u
    rw [hu,sub_add_cancel] at ht
    exact (he x).trans ht

omit [Fintype K] [Fintype ι] [DecidableEq ι] [Fintype A] in
theorem neighborhood {x : Forest K ι A} {S : Set (Forest K ι A)} (h : S ∈ 𝓝 x) :
    ∃ n, ∀ y, (∀ i, Agree n (x i) (y i)) → y ∈ S := by
  rw [nhds_pi,Filter.mem_pi'] at h
  obtain ⟨I,V,hV,h⟩ := h
  choose m hm using fun i : I => cylinder (hV i.val)
  refine ⟨Finset.univ.sup m,fun y hy => h fun i hi => ?_⟩
  exact hm ⟨i,hi⟩ _ (fun w hw => hy i w (hw.trans_le (Finset.le_sup (f := m)
    (Finset.mem_univ _))))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {P : Submodule ℝ C(Forest K ι A,ℝ)} (e : P ≃L[ℝ] V)

omit [Fintype K] [Fintype ι] [DecidableEq ι] in
theorem cylinder_all :
    ∃ h : ℕ, 0 < h ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ f : P, ‖e f‖ = 1 →
      ∃ r : Forest K ι A, ∀ t : Forest K ι A, (∀ i, Agree h (r i) (t i)) → δ < |f.val t| := by
  let B := Metric.sphere (0 : V) 1
  obtain ⟨a,ha,_,hm⟩ := pos_compact (isCompact_sphere (0 : V) 1)
    (fun v => ‖e.symm v‖) e.symm.continuous.norm (by
      intro v hv
      rw [Metric.mem_sphere,dist_zero_right] at hv
      exact norm_pos_iff.mpr (fun he => by
        have := e.symm.injective (he.trans (map_zero e.symm).symm)
        simp [this] at hv))
  let S (h : ℕ) := {v : V | ∃ r : Forest K ι A, ∀ t : Forest K ι A,
    (∀ i, Agree h (r i) (t i)) → a/2 < |(e.symm v).val t|}
  have mon : Monotone S := fun _ _ h _ ⟨r,hr⟩ =>
    ⟨r,fun t ht => hr t (fun i p hp => ht i p (hp.trans_le h))⟩
  have hc : B ⊆ ⋃ h, interior (S h) := by
    intro v hv
    let f := (e.symm v).val
    have h : ∃ r, 3*a/4 < |f r| := by
      by_contra! h
      have hh := (f.norm_le (C := 3*a/4) (by positivity)).mpr
        (fun x => by rw [Real.norm_eq_abs]; exact h x)
      have hl : a ≤ ‖f‖ := hm v hv
      linarith
    obtain ⟨r,hr⟩ := h
    obtain ⟨n,hn⟩ := neighborhood (x := r) (S := {t | 3*a/4 < |f t|})
      ((isOpen_lt continuous_const f.continuous.abs).mem_nhds hr)
    refine Set.mem_iUnion.mpr ⟨n,mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [e.symm.continuous.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (e.symm v) (show 0 < a/4 by positivity))] with u hu
    refine ⟨r,fun t ht => ?_⟩
    have hd : dist ((e.symm u).val t) (f t) < a/4 :=
      (ContinuousMap.dist_apply_le_dist t).trans_lt hu
    have hh : 3*a/4 < |f t| := hn t ht
    rw [Real.dist_eq] at hd
    have hx := abs_add_le (f t - (e.symm u).val t) ((e.symm u).val t)
    rw [sub_add_cancel,abs_sub_comm] at hx
    linarith
  obtain ⟨h,hh⟩ := (isCompact_sphere (0 : V) 1).elim_directed_cover
    (fun n => interior (S n)) (fun _ => isOpen_interior) hc
    (fun i j => ⟨max i j,interior_mono (mon (le_max_left i j)),
      interior_mono (mon (le_max_right i j))⟩)
  refine ⟨h+1,Nat.succ_pos _,a/2,by positivity,fun f hn => ?_⟩
  have he : e f ∈ B := by simpa [B,Metric.mem_sphere] using hn
  have hh' := mon (Nat.le_succ _) (interior_subset (hh he))
  simpa only [S,Set.mem_setOf_eq,ContinuousLinearEquiv.symm_apply_apply] using hh'

def substAll (hs : JointStable P) (p : List ι) (f : P) (t : Forest K ι A) : P :=
  ⟨patchAll f.val p t,hs.closed _ f.property p t⟩

omit [Fintype ι] in
theorem lower_all (hs : JointStable P) (p : List ι) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ f : P, ‖e f‖ = 1 →
      ∀ t, ρ ≤ ‖e (substAll hs p f t)‖ := by
  let g : C((V × Forest K ι A) × Forest K ι A,ℝ) :=
    ⟨fun z => (e.symm z.1.1).val (fun i => replace p (z.1.2 i) (z.2 i)),
      (continuous_subtype_val.comp (e.symm.continuous.comp (continuous_fst.comp continuous_fst))).eval
        (continuous_pi fun i => (continuous_replace p).comp (f := fun z : (V × Forest K ι A) × Forest K ι A => (z.1.2 i,z.2 i))
          (((continuous_apply i).comp (continuous_snd.comp continuous_fst)).prodMk
            ((continuous_apply i).comp continuous_snd)))⟩
  let F (z : V × Forest K ι A) := substAll hs p (e.symm z.1) z.2
  have hf : Continuous F := g.curry.continuous.subtype_mk _
  obtain ⟨r,hr,hr',hm⟩ := pos_compact ((isCompact_sphere (0 : V) 1).prod
    (isCompact_univ (X := Forest K ι A))) (fun z => ‖e (F z)‖)
    (e.continuous.comp hf).norm (by
      rintro ⟨v,t⟩ ⟨hv,_⟩
      rw [Metric.mem_sphere,dist_zero_right] at hv
      apply norm_pos_iff.mpr
      intro h
      have hh := e.injective (h.trans (map_zero e).symm)
      have hn : (e.symm v).val ≠ 0 := fun h0 => by
        have he := e.symm.injective ((show e.symm v = 0 from Subtype.ext h0).trans
          (map_zero e.symm).symm)
        simp [he] at hv
      exact hs.faithful _ (e.symm v).property hn p t (congrArg Subtype.val hh))
  refine ⟨r/2,by positivity,by linarith,fun f hf' t => ?_⟩
  have ht := hm (e f,t) ⟨by simpa [Metric.mem_sphere] using hf',mem_univ _⟩
  simp only [F,ContinuousLinearEquiv.symm_apply_apply] at ht
  exact (half_le_self hr.le).trans ht
