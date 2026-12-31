import AHT.Examples.ShapeBall
import AHT.Examples.AdditiveBall

/-! Separated boxes inside any support with nonempty interior. -/

open MeasureTheory Metric AHT.LowerBound
noncomputable section
namespace AHT.Examples.Domain
open Bump Box Shape Additive

variable {m n : ℕ} {X : Set (ProductPoint m n)} {r : ℝ}

theorem positive {E : Type*} [MetricSpace E] [MeasureSpace E]
    [BorelSpace E] [ProperSpace E] [IsLocallyFiniteMeasure (volume : Measure E)]
    [Measure.IsOpenPosMeasure (volume : Measure E)] {S : Set E}
    (hb : Bornology.IsBounded S) (hi : (interior S).Nonempty) :
    0 < volume.real S :=
  ENNReal.toReal_pos ((isOpen_interior.measure_pos volume hi).trans_le
    (measure_mono interior_subset)).ne' hb.measure_lt_top.ne

theorem ball_positive (x : Point n) (hr : 0 < r) : 0 < volume.real (ball x r) :=
  positive isBounded_ball (by rw [isOpen_ball.interior_eq]; exact nonempty_ball.mpr hr)

theorem inner_boxes (hm : 0 < m) (hi : (interior X).Nonempty) :
    ∃ (u v : Point m) (z : Point n) (r c : ℝ), 0 < r ∧
      ball u r ×ˢ ball z r ⊆ X ∧ ball v r ×ˢ ball z r ⊆ X ∧
      (∀ x ∈ closure (ball u r), c < total m x) ∧
      (∀ x ∈ closure (ball v r), total m x < c) := by
  obtain ⟨⟨x,z⟩,hx⟩ := hi
  obtain ⟨a,ha,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let r := a/4
  let u : Point m := fun i => x i + a/2
  let v : Point m := fun i => x i - a/2
  have hr : 0 < r := by unfold r; positivity
  have hu : ball u r ⊆ ball x a := by
    intro y hy
    apply (dist_pi_lt_iff ha).mpr
    intro i
    have he := (dist_pi_lt_iff hr).mp (mem_ball.mp hy) i
    rw [Real.dist_eq,abs_lt] at he ⊢
    unfold u r at he
    constructor <;> linarith
  have hv : ball v r ⊆ ball x a := by
    intro y hy
    apply (dist_pi_lt_iff ha).mpr
    intro i
    have he := (dist_pi_lt_iff hr).mp (mem_ball.mp hy) i
    rw [Real.dist_eq,abs_lt] at he ⊢
    unfold v r at he
    constructor <;> linarith
  have hz := ball_subset_ball (x := z) (show r ≤ a by unfold r; linarith)
  rw [← ball_prod_same] at h
  haveI : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  refine ⟨u,v,z,r,total m x,hr,(Set.prod_mono hu hz).trans h,
    (Set.prod_mono hv hz).trans h,?_,?_⟩
  · intro y hy
    rw [total_apply,total_apply]
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro i _
    have he := (dist_pi_le_iff hr.le).mp (mem_closedBall.mp (closure_ball_subset_closedBall hy)) i
    rw [Real.dist_eq,abs_le] at he
    unfold u r at he
    linarith
  intro y hy
  rw [total_apply,total_apply]
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  have he := (dist_pi_le_iff hr.le).mp (mem_closedBall.mp (closure_ball_subset_closedBall hy)) i
  rw [Real.dist_eq,abs_le] at he
  unfold v r at he
  linarith

theorem choose (hm : 0 < m) (hi : (interior X).Nonempty) (hb : Bornology.IsBounded X) :
    ∃ (D : StructuralDomain X) (c : ℝ) (z : ProductPoint m n) (r : ℝ),
      IsCompact (closure D.U) ∧ (∀ x ∈ closure D.U, c < total m x) ∧
      (∀ x ∈ D.G, total m x.1 < c) ∧ (∀ x ∈ D.G, x.1 ∉ D.U) ∧
      0 < r ∧ D.G = ball z r := by
  obtain ⟨u,v,z,r,c,hr,hu,hv,h1,h2⟩ := inner_boxes hm hi
  have hg (x : ProductPoint m n) (hx : x ∈ ball v r ×ˢ ball z r) : total m x.1 < c :=
    h2 _ (subset_closure hx.1)
  have ha (x : ProductPoint m n) (hx : x ∈ ball v r ×ˢ ball z r) : x.1 ∉ ball u r :=
    fun h => (hg x hx).not_ge (h1 _ (subset_closure h)).le
  exact ⟨⟨hm,positive hb hi,ball u r,ball z r,ball v r ×ˢ ball z r,
    isOpen_ball,isOpen_ball,isOpen_ball.prod isOpen_ball,
    nonempty_ball.mpr hr,nonempty_ball.mpr hr,ball_positive z hr,hu,hv,
    Set.disjoint_left.mpr (fun _ hx hy => ha _ hy hx.1)⟩,c,(v,z),r,
    isBounded_ball.isCompact_closure,h1,hg,ha,hr,ball_prod_same _ _ _⟩

theorem flat_ball (z : ProductPoint m n) (hr : 0 < r) :
    flatten m n '' ball z r = rectangle (fun i => ball (flatten m n z i) r) := by
  obtain ⟨u,v⟩ := z
  ext y
  obtain ⟨x,rfl⟩ := (flatten m n).surjective y
  rw [(flatten m n).injective.mem_set_image,rectangle,Set.mem_univ_pi,
    ← ball_prod_same,Set.mem_prod]
  simp only [mem_ball,dist_pi_lt_iff hr]
  constructor
  · intro h i
    obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    cases j with
    | inl j => simpa [left] using h.1 j
    | inr j => simpa [right] using h.2 j
  intro h
  exact ⟨fun i => by simpa only [left] using h (i.castAdd n),
    fun i => by simpa only [right] using h (i.natAdd m)⟩

end AHT.Examples.Domain
