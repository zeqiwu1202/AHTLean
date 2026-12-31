import AHT.Common.Pairing.FormGraft

/-! # The local cross matrix is affine in all selected child moments -/

namespace AHT.Common.Pairing.Grid
noncomputable section

open MeasureTheory AHT.Common.Support AHT.LowerBound.Bump Address Tree Matrix

abbrev Axis (d κ : ℕ) := Index (Fin d) κ

variable {d d' q r κ κ' m n : ℕ}

def Represents (f : Point d → ℝ) (u : Axis d κ → ℝ) :=
  ∃ a : ℝ, ∀ᵐ x ∂uniformCube d, f x = expand a u (basis x)

variable {ι K : Type} (e : ι ≃ (Fin d → Fin q)) (hq : 1 < q)
    (g : ι ≃ (Fin d' → Fin r)) (hr : 1 < r)
    [MeasurableSpace ι] [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace (Equiv.Perm ι)] [DiscreteTopology (Equiv.Perm ι)]

theorem form_expansion {f : Point d → ℝ} {h : Point d' → ℝ}
    {u : Axis d κ → ℝ} {v : Axis d' κ' → ℝ}
    (hf : Represents f u) (hh : Represents h v) :
    ∃ c, ∀ t : PermTree ι, form e hq g hr f h t =
      c + ∑ i, (∑ j, v j * moment e g t j i) * u i := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hh
  refine ⟨b*a,fun t => ?_⟩
  let F := fun x => expand a u (basis x)
  let H := fun x => expand b v (basis x)
  have hm : form e hq g hr f h t = form e hq g hr F H t := by
    apply integral_congr_ae
    filter_upwards [ha,(pairing e hq g hr t).forward.quasiMeasurePreserving.ae hb] with x hx hy
    exact congrArg₂ (·*·) hy hx
  rw [hm,form,pairing_integral e hq g hr _
    (continuous_expand continuous_basis a u).measurable
    (continuous_expand continuous_basis b v).measurable]
  exact integral_centered (X := fun x => signal e x) (Y := fun x => signal g (route t x))
    (continuous_signal e hq) (fun j => (continuous_signal g hr j).comp (continuous_route_fixed t))
    (signal_zero e hq) (routed_zero g hr t) a b u v

variable [DecidableEq ι] [Fintype K]

set_option maxHeartbeats 500000 in
theorem matrix_graft {f : Fin n → Point d → ℝ} {h : Fin m → Point d' → ℝ}
    (hf : ∀ b, Admissible (f b)) (hh : ∀ a, Admissible (h a))
    (t : PermTree ι) (path : K → List ι) (hi : Function.Injective path)
    {s : ℕ} (hp : ∀ i, (path i).length = s)
    (A : K → Matrix (Fin m) (Axis d' κ') ℝ) (B : K → Matrix (Axis d κ) (Fin n) ℝ)
    (ha : ∀ i a, Represents (h a ∘ inCell g (partner t (path i))) (A i a))
    (hb : ∀ i b, Represents (f b ∘ inCell e (path i)) (fun k => B i k b)) :
    ∃ M : Mat m n, ∀ y : K → PermTree ι,
      localMatrix e hq g hr f h (graft path Finset.univ.toList y t) =
      M + ∑ i, ((((Fintype.card ι : ℝ)⁻¹)^s • A i) * moment e g (y i) * B i) := by
  let N := localMatrix e hq g hr f h
  let w := ((Fintype.card ι : ℝ)⁻¹)^s
  let R (i : K) (z : PermTree ι) := (w • A i) * moment e g z * B i
  refine ⟨N t - ∑ i, R i (atPath t (path i)),fun y => ?_⟩
  change N _ = N t - _ + ∑ i, R i (y i)
  rw [sub_add_eq_add_sub,add_sub_assoc,← sub_eq_iff_eq_add']
  rw [← Finset.sum_sub_distrib]
  refine Matrix.ext fun a b => ?_
  rw [Matrix.sub_apply,Matrix.sum_apply]
  refine (form_graft e hq g hr (hf b) (hh a) t path hi hp y).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨c,hc⟩ := form_expansion e hq g hr (hb i b) (ha i a)
  rw [hc,hc,add_sub_add_left_eq_sub]
  unfold R
  rw [Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_mul,
    Matrix.sub_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
    ← mul_sub]
  simp only [Matrix.mul_apply,w]

end
end AHT.Common.Pairing.Grid
