import AHT.Examples.ShapeGeometry
import AHT.LowerBound.Restriction

/-! Both lower-bound primitives for actual closed Fourier restriction balls
intersected with each weak shape restriction. -/

open MeasureTheory Real AHT.LowerBound
open scoped ContDiff
noncomputable section
namespace AHT.Examples
open Bump FourierSpace Domain

namespace Domain
variable {m n : ℕ} {X : Set (ProductPoint m n)} {p R : ℝ}
    {hp : ((m+n:ℕ):ℝ) < 2*p}

theorem global (H : Ball X (flatten m n) hp R)
    (ψ : Candidates (ProductPoint m n) (FourierSpace.bound hp R))
    (hψ : ψ ∈ H.classes.restricted) :
    ∃ (f : ProductPoint m n → ℝ) (M : ℝ),
      Set.EqOn ψ.val f X ∧ Continuous f ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨y,hy,he⟩ := H.classes.subset hψ
  refine ⟨value hp y.val ∘ linear m n,constant hp * ‖y‖,?_,
    (continuous_value hp y.val).comp (linear m n).continuous,fun x => embedding hp y.val _⟩
  intro x hx
  rw [← he,eval_eq,Set.indicator_of_mem hx]
  rfl

end Domain

namespace Shape
open Box
variable {m : ℕ} {X : Set (ProductPoint m 0)} {k : Rule m}
    {D : StructuralDomain X} {c b η R p : ℝ} {hp : ((m+0:ℕ):ℝ) < 2*p}

theorem base_exists (D : StructuralDomain X) (hc : IsCompact (closure X))
    (hp : ((m+0:ℕ):ℝ) < 2*p) (hR : 0 < R) (k : Rule m) (c : ℝ) :
    ∃ (η : ℝ) (e : Sobolev X hp), Sign η k ∧ ‖e‖ < R ∧
      Set.EqOn (observation X hp e) (baseline (total m) c η ∘ Prod.fst) X := by
  obtain ⟨L,hL⟩ := hc.isBounded.exists_norm_le
  let g (x : Point m) := χ (total m x - c) * cutoff m L x
  have hd : ContDiff ℝ ∞ g := (smooth.comp ((total m).contDiff.sub contDiff_const)).mul
    (cutoff_smooth _ _)
  have hg : HasCompactSupport g := (cutoff_compact m L).mul_left
  obtain ⟨f,_,hf⟩ := reduced (restricts (X := X) hp D.dimension) hd hg
  obtain ⟨η,hη,he⟩ := choose_scale k hR f
  refine ⟨η,η • f,hη,he.trans_lt (half_lt_self hR),?_⟩
  intro x hx
  rw [map_smul,Pi.smul_apply,hf,Set.indicator_of_mem hx]
  simp only [Function.comp_apply,g,cutoff_one ((norm_fst_le x).trans
    (hL _ (subset_closure hx))),mul_one,smul_eq_mul,baseline]

set_option maxHeartbeats 600000 in
theorem local_null (hX : MeasurableSet X) (hc : IsCompact (closure X))
    (H : Ball X (flatten m 0) hp R)
    (hm : ∀ ψ ∈ H.classes.full, restriction X ψ.val k → ψ ∈ H.classes.restricted)
    (Z : StructuralData D H.classes (observation X hp) b 1)
    (hh : Set.EqOn Z.h.val (baseline (total m) c η ∘ Prod.fst) X)
    (hu : IsCompact (closure D.U)) (hU : ∀ x ∈ closure D.U, c < total m x)
    (hG : ∀ x ∈ D.G, total m x.1 < c) (hη : Sign η k) :
    Nonempty (LocalNull Z p (order k)) := by
  obtain ⟨ε,hε,he⟩ := stability total_axis hη hu D.nonemptyU hU
  apply Domain.extension Z one_pos hε
  intro g hd hg hs hn hb
  obtain ⟨e,he',hy⟩ := reduced (restricts (X := X) hp D.dimension) hd hg
  have hval (x : ProductPoint m 0) (hx : x ∈ X) : observation X hp e x = g x.1 := by
    rw [hy,Set.indicator_of_mem hx]
    rfl
  refine ⟨e,by rw [one_mul]; exact he',fun x hx => hval x (D.sub hx),?_,?_⟩
  · intro x hx
    rw [hval x (D.geo hx)]
    apply image_eq_zero_of_notMem_tsupport
    exact fun h => (hG x hx).not_ge (hU _ (subset_closure (hs h))).le
  intro ψ hψ hy'
  apply hm ψ hψ
  refine restrict_smooth hX hc (baseline_smooth.add hd) ?_
    (he g hd hs hn (controls k hd hg hb))
  intro x hx
  rw [← hy',map_add,Pi.add_apply,Z.base_eq,hh hx,hval x hx]
  rfl

theorem fourier_ball (hX : MeasurableSet X) (hc : IsCompact (closure X))
    (hp : ((m+0:ℕ):ℝ) < 2*p) (hR : 0 < R) (hk : admissible k)
    (hu : IsCompact (closure D.U)) (hU : ∀ x ∈ closure D.U, c < total m x)
    (hne : D.G.Nonempty) (hG : ∀ x ∈ D.G, total m x.1 < c) :
    ∃ (H : Ball X (flatten m 0) hp R) (b : ℝ)
      (Z : StructuralData D H.classes (observation X hp) b 1),
      (∀ ψ, ψ ∈ H.classes.restricted ↔ ψ ∈ H.classes.full ∧ restriction X ψ.val k) ∧
      Z.radius = R ∧ Nonempty (LocalNull Z p (order k)) := by
  obtain ⟨η,e,hη,hi,hh⟩ := base_exists D hc hp hR k c
  let H := subclass hX hp (fun f => restriction X f k) e hi.le
    (restrict_smooth hX hc baseline_smooth hh (shape_baseline hη))
  let φ := H.candidate e hi.le
  have hm (ψ) : ψ ∈ H.classes.restricted ↔ ψ ∈ H.classes.full ∧ restriction X ψ.val k := mem
  have hz (x : ProductPoint m 0) (hx : x ∈ D.G) : φ.val x = 0 :=
    (hh (D.geo hx)).trans (baseline_zero (hG x hx).le)
  obtain ⟨b,F,he,hd,hc',hs,hg⟩ := separates (D := D) (K := H.classes)
    (show (1/2:ℝ) ∈ Set.Ioo 0 1 from ⟨by norm_num,by norm_num⟩)
    (bound_pos hp hR.le) φ hne hz hk (fun ψ hψ => ((hm ψ).mp hψ).2) (Domain.global H)
  have hφ : φ ∈ H.classes.restricted := ⟨e,⟨hi.le,
    restrict_smooth hX hc baseline_smooth hh (shape_baseline hη)⟩,rfl⟩
  obtain ⟨Z,_,hZ,hR'⟩ := Domain.data (D := D) (e := e) (φ := φ) (restricts hp D.dimension)
    rfl hi hφ H.full he hd hc' hs hg
  refine ⟨H,b,Z,hm,hR',local_null hX hc H
    (fun ψ hψ hr => (hm ψ).mpr ⟨hψ,hr⟩) Z ?_ hu hU hG hη⟩
  rw [hZ]
  exact hh

end Shape
end AHT.Examples
