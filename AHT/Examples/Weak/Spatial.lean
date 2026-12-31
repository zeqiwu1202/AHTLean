import AHT.Examples.Weak.H1

/-! The structural class on a bounded set inherits coordinate weak
derivatives in L² and L¹. The exponential satisfies the required
chain rule on the interior. -/
open MeasureTheory Real AHT.LowerBound AHT.LowerBound.Bump
open scoped ENNReal
noncomputable section
namespace AHT.Examples.Shape
open FourierSpace

variable {m : ℕ} {X : Set (ProductPoint m 0)} {p : ℝ} {hp : (m:ℝ) < 2*p}

theorem spatial (hp' : 1 ≤ p) (e : Domain.Sobolev X hp) (i : Fin m) :
    ∃ G : Lp ℝ 2 (volume : Measure (ProductPoint m 0)),
      Weak volume (interior X) (dir i) (Domain.observation X hp e) G := by
  let L := (Domain.linear m 0).toContinuousLinearMap
  have hL : MeasurePreserving L volume volume := flatten_volume _ _
  have hu : L (dir i) = coordinates m (basis i) :=
    (Domain.flat_zero (dir i)).trans (Weak.axis_coordinates i)
  obtain ⟨_,G,hG⟩ := Weak.extension hp hp' e.val i hL hu
  refine ⟨G,(hG.mono (Set.subset_univ _)).congr ?_ .rfl⟩
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
  exact (Set.indicator_of_mem (interior_subset hx) (value hp e.val ∘ flatten m 0)).symm

def gradient (hp' : 1 ≤ p) (e : Domain.Sobolev X hp) (i : Fin m) :=
  (spatial hp' e i).choose

theorem gradient_weak (hp' : 1 ≤ p) (e : Domain.Sobolev X hp) (i : Fin m) :
    Weak volume (interior X) (dir i) (Domain.observation X hp e) (gradient hp' e i) :=
  (spatial hp' e i).choose_spec

theorem gradient_integrable (hc : IsCompact (closure X)) (hp' : 1 ≤ p)
    (e : Domain.Sobolev X hp) (i : Fin m) :
    IntegrableOn (gradient hp' e i) X volume :=
  (((Lp.memLp _).locallyIntegrable (by norm_num)).integrableOn_isCompact hc).mono_set
    subset_closure

theorem gradient_exp (hc : IsCompact (closure X)) (hp' : 1 ≤ p)
    (e : Domain.Sobolev X hp) (i : Fin m) :
    let f := Domain.observation X hp e
    Weak volume (interior X) (dir i) (fun x => exp (f x))
      (fun x => exp (f x) * gradient hp' e i x) := by
  have he : Set.EqOn (Domain.observation X hp e)
      (value hp e.val ∘ Domain.linear m 0) (interior X) := fun _ hx =>
    Set.indicator_of_mem (interior_subset hx) _
  exact Weak.chain_eqOn isOpen_interior he
    ((continuous_value hp e.val).comp (Domain.linear m 0).continuous)
    (fun _ => embedding hp e.val _) ((gradient_integrable hc hp' e i).mono_set interior_subset)
    (gradient_weak hp' e i)

end AHT.Examples.Shape
