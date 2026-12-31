import AHT.Examples.Spectrum
import AHT.Examples.Additive

/-! Measure-preserving coordinate changes for arbitrary subsets of axes. -/

open MeasureTheory AHT.LowerBound
noncomputable section
namespace AHT.Examples.Spectrum
open Bump FourierSpace
variable {m n d : ℕ} {p : ℝ}

abbrev Axes (m n d : ℕ) := Fin m ⊕ Fin n ≃ Fin d

def axes (s : Finset (Fin d)) : Axes s.card (Fintype.card {i // i ∉ s}) d :=
  (Equiv.sumCongr s.equivFin.symm (Fintype.equivFin {i // i ∉ s}).symm).trans
    (Equiv.sumCompl (· ∈ s))

def rearrange (e : Axes m n d) : ProductPoint m n ≃ᵐ Point d :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e)

def assemble (e : Axes m n d) : Euclidean m × Euclidean n ≃ᵐ Euclidean d :=
  ((MeasurableEquiv.prodCongr (coordinates m).toHomeomorph.toMeasurableEquiv
    (coordinates n).toHomeomorph.toMeasurableEquiv).trans (rearrange e)).trans
    (coordinates d).symm.toHomeomorph.toMeasurableEquiv

theorem rearrange_volume (e : Axes m n d) : MeasurePreserving (rearrange e) volume volume :=
  (volume_measurePreserving_piCongrLeft (fun _ => ℝ) e).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin m ⊕ Fin n => ℝ))

theorem assemble_volume (e : Axes m n d) : MeasurePreserving (assemble e) volume volume :=
  (PiLp.volume_preserving_toLp (Fin d)).comp ((rearrange_volume e).comp
    ((PiLp.volume_preserving_ofLp (Fin m)).prod (PiLp.volume_preserving_ofLp (Fin n))))

theorem assemble_at (e : Axes m n d) (x : Euclidean m × Euclidean n) :
    (assemble e x).ofLp = rearrange e (x.1.ofLp,x.2.ofLp) := rfl

theorem first (e : Axes m n d) (x : ProductPoint m n) (i : Fin m) :
    rearrange e x (e (.inl i)) = x.1 i := by
  unfold rearrange
  rw [MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem last (e : Axes m n d) (x : ProductPoint m n) (i : Fin n) :
    rearrange e x (e (.inr i)) = x.2 i := by
  unfold rearrange
  rw [MeasurableEquiv.trans_apply,MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

theorem assemble_inner (e : Axes m n d) (x y : Euclidean m × Euclidean n) :
    inner ℝ (assemble e x) (assemble e y) = inner ℝ x.1 y.1 + inner ℝ x.2 y.2 := by
  simp only [PiLp.inner_apply,assemble_at]
  rw [← Equiv.sum_comp e,Fintype.sum_sum_type]
  simp only [first,last]

theorem assemble_norm (e : Axes m n d) (x : Euclidean m × Euclidean n) :
    ‖assemble e x‖ ^ 2 = ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using assemble_inner e x x

theorem assemble_phase (e : Axes m n d) (x y : Euclidean m × Euclidean n) :
    phase (assemble e x) (assemble e y) = phase x.1 y.1 * phase x.2 y.2 := by
  simp only [phase,assemble_inner,wave_add]

theorem hybrid_at (s : Finset (Fin d)) (x : Point d)
    (z : ProductPoint s.card (Fintype.card {i // i ∉ s})) :
    Additive.hybrid x (rearrange (axes s) z) s =
      rearrange (axes s) (fun i => x (axes s (.inl i)),z.2) := by
  funext i
  obtain ⟨j,rfl⟩ := (axes s).surjective i
  cases j with
  | inl j =>
    have h : axes s (.inl j) ∈ s := (s.equivFin.symm j).property
    rw [Additive.hybrid,if_pos h,first]
  | inr j =>
    have h : axes s (.inr j) ∉ s := ((Fintype.equivFin {i // i ∉ s}).symm j).property
    rw [Additive.hybrid,if_neg h,last,last]

theorem rearranged_energy (e : Axes m n d) (hp : (d:ℝ) < 2*p) (y : Coeff d) :
    Integrable (raw hp y ∘ assemble e) (volume.prod volume) ∧
      MemLp (raw hp y ∘ assemble e) 2 (volume.prod volume) ∧
      Integrable (Fourier.joint p (raw hp y ∘ assemble e)) (volume.prod volume) ∧
      (∫ z, Fourier.joint p (raw hp y ∘ assemble e) z ∂volume.prod volume) = ‖y‖^2 := by
  have h : Fourier.joint p (raw hp y ∘ assemble e) = Fourier.energy p (raw hp y) ∘ assemble e := by
    funext z
    simp only [Fourier.joint,Fourier.energy,Function.comp_apply,assemble_norm,add_assoc]
  have hs := assemble_volume e
  have he := (assemble e).measurableEmbedding
  rw [h]
  refine ⟨(hs.integrable_comp_emb he).mpr (raw_integrable hp y),
    (raw_sq hp y).comp_measurePreserving hs,
    (hs.integrable_comp_emb he).mpr (energy_integrable hp y),?_⟩
  exact (hs.integral_comp he _).trans (energy_norm hp y)

end AHT.Examples.Spectrum
