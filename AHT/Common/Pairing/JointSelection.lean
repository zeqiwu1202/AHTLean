import AHT.Common.Pairing.Monomials
import AHT.Common.Pairing.JointFrontier

/-! From the joint small-ball bound to one tree satisfying every local
matrix constraint, at every depth. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace AHT.Common.Pairing.Tree.Joint
variable {K ι A E J : Type} [DecidableEq ι] [TopologicalSpace A] [Fintype A]
  [Fintype K] [Fintype J] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
  (path : K → List ι) (Z : Tree ι A → E) (l : List K)
  {n s : ℕ} (F : J → C(Tree ι A,ℝ))

abbrev jointSpace (K : Type) (Z : Tree ι A → E) (n : ℕ) :=
  polySpace (fun t : Forest K ι A => fun i => Z (t i)) n

def localForm (H : ∀ i, LocalPolynomial path Z l n (F i))
    (i : J) (t : Tree ι A) : jointSpace K Z n :=
  ⟨⟨fun x => F i (graft path l x t),(F i).continuous.comp ((graft_continuous path l).comp
    (continuous_const.prodMk continuous_id))⟩,by
    obtain ⟨g,hg,_,he⟩ := H i t
    exact ⟨g,hg,he⟩⟩

omit [FiniteDimensional ℝ E] [Fintype J] [Fintype A] in
theorem form_ne [DecidableEq K] (hs : Separates Z)
    (H : ∀ i, LocalPolynomial path Z l n (F i)) (i : J) (t : Tree ι A) :
    localForm path Z l F H i t ≠ 0 := by
  obtain ⟨g,hg,⟨z,hz⟩,he⟩ := H i t
  intro h
  apply hz
  apply hs.product hg _ z
  intro x
  exact (he x).symm.trans (congrArg (fun f : jointSpace K Z n => f.val x) h)

variable [DecidableEq K] [Fintype ι] [Nontrivial ι] [Nonempty A] [DiscreteTopology A]

/-- The cutoff for determinant tests is uniform over fixed, unselected
subtrees. G can impose the actual minimum-stretch inequalities. -/
theorem select {σ : Type} [Fintype σ] (v : (K → E) ≃ₗ[ℝ] (σ → ℝ))
    (R : Recurrence Z) (hz : spanDiff Z = ⊤)
    (hl : l.Nodup) (hp : ∀ i, (path i).length = s+1)
    (H : ∀ i, LocalPolynomial path Z l n (F i)) :
    ∃ e : ℝ, 0 < e ∧ ∀ G : Set (Tree ι A), IsClosed G →
      (∀ t, (∀ i, e ≤ |F i t|) → t ∈ G) → ∃ t, ∀ a, atPath t a ∈ G := by
  letI : MeasurableSpace A := borel A
  letI : BorelSpace A := ⟨rfl⟩
  let P := jointSpace K Z n
  have hse : Separates (fun x : Forest K ι A => fun i => Z (x i)) :=
    by intro k g hg hh; exact Separates.product (R.separates hz) hg hh
  obtain ⟨L,hL,_⟩ := Monomials.coefficients v _ n hse
  let coord := (LinearEquiv.ofInjective L hL).toContinuousLinearEquiv
  let f := localForm path Z l F H
  have hc (i : J) : Continuous (f i) := by
    let g : C(Tree ι A × Forest K ι A,ℝ) :=
      ⟨_,(F i).continuous.comp (graft_continuous path l)⟩
    exact g.curry.continuous.subtype_mk _
  have hr₀ (i : J) := pos_compact (isCompact_univ (X := Tree ι A))
    (fun t => ‖coord (f i t)‖) (coord.continuous.comp (hc i)).norm
    (fun t _ => norm_pos_iff.mpr fun h => form_ne path Z l F (R.separates hz) H i t
      (coord.injective (h.trans (map_zero coord).symm)))
  choose R₀ hp₀ _ h₀ using hr₀
  obtain ⟨r,hr,hle⟩ := finite_positive Finset.univ R₀ (fun i _ => hp₀ i)
  have hmin (i : J) (x : Tree ι A) := (hle i (Finset.mem_univ i)).trans (h₀ i x (mem_univ x))
  obtain ⟨h,_,δ,ρ,p,hd,hrho,hrho',hpp,hp',hg,hg',Hq⟩ := small_ball R hz n coord
  let D := ((1-p)⁻¹)^(Fintype.card ι * nodes (Fintype.card ι) s)
  let c := (Fintype.card J : ℝ) * D
  have hD : 0 < D := pow_pos (inv_pos.mpr (sub_pos.mpr hp')) _
  have hcp : 0 ≤ c := by unfold c; positivity
  obtain ⟨m,hm⟩ := (tendsto_pow_atTop_nhds_zero_of_lt_one hg hg').eventually
    (gt_mem_nhds (div_pos hpp (by positivity : 0 < c+1))) |>.exists
  let u := δ/2 * ρ^m
  have hu : 0 < u := by unfold u; positivity
  refine ⟨u*r,mul_pos hu hr,?_⟩
  intro G hG hsub
  refine viable hG hp' fun j hj => ?_
  have hu' : u < δ :=
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hrho.le hrho'.le)).trans_lt
      (half_lt_self hd)
  have bound : q coord G j u ≤ gamma ι K A p h ^ m :=
    (Hq G hG.measurableSet j hj u hu hu').2 m
      (mul_lt_mul_of_pos_right (half_lt_self hd) (by positivity))
  let Evt (i : J) := {x | |F i x| ≤ u*r}
  have hEvt (i : J) : (step (Q G j)).real (Evt i) ≤ D * gamma ι K A p h ^ m := by
    have hi : MeasurableSet (Evt i) :=
      measurableSet_le (F i).continuous.abs.measurable measurable_const
    refine (root_cost (s := s) hG.measurableSet hpp.le hp' hj _).trans
      (mul_le_mul_of_nonneg_left ?_ hD.le)
    have ht := frontier path l hl hp (Q G (j-s))
    have hx := avoid ht hi MeasurableSet.empty (nonneg coord G j u)
      (by simp) (by
        intro x
        have hh := normalize coord G (j := j) (j-s)
          (Nat.sub_le _ _) (f i x) hr (mul_pos hu hr).le (hmin i x)
        rw [mul_div_cancel_right₀ _ hr.ne'] at hh
        exact hh)
    rw [measureReal_empty,sub_zero,one_mul] at hx
    exact hx.trans bound
  have hsub' : Gᶜ ⊆ ⋃ i, Evt i := by
    intro t ht
    by_contra hn
    exact ht (hsub t (fun i => le_of_not_gt fun hl' =>
      hn (Set.mem_iUnion.mpr ⟨i,hl'.le⟩)))
  refine (measureReal_mono hsub').trans ((measureReal_iUnion_fintype_le Evt).trans
    ((Finset.sum_le_sum (fun i _ => hEvt i)).trans ?_))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc]
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (pow_nonneg hg m)).trans (by
      rw [mul_comm]; exact (lt_div_iff₀ (by positivity : 0 < c+1)).mp hm |>.le)
