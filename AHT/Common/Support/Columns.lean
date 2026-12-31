import AHT.Common.Support.Envelope
import AHT.Common.Support.Rectangle
import AHT.Common.Spline.Constant

/-! Pointwise BRS representatives, including the exact values at the
endpoints of a rectangular support. -/
noncomputable section
open MeasureTheory Set AHT.LowerBound AHT.LowerBound.Bump AHT.Common.BRS AHT.Common.Spline
namespace AHT.Common.Support

variable {κ d : ℕ} [NeZero κ] {o : Order κ d} {M : ℝ}
    {X : Type} [MeasureSpace X] {Ω : Set X} {P : X ≃ᵐ Point d} {R : Box d}

def Columns (Y : Representatives (brs o) M) :=
  ∀ i : ℕ, Y.value (o.e i) = column o i

theorem columns [NeZero d] (o : Order κ d) :
    ∃ M : ℝ, ∃ Y : Representatives (brs o) M, Columns Y := by
  obtain ⟨M,hm,h⟩ := tensor_envelope o
  let Y : Representatives (brs o) M :=
    ⟨fun i => product (fun a => ψ κ (i a)),fun _ => (product _).continuous.measurable,
      fun _ => (embed_ae isCompact_Icc _).symm,hm,h⟩
  exact ⟨M,Y,fun _ => rfl⟩

theorem Box.closed_change (R S : Box d) {x : Point d} (hx : x ∈ Icc R.a R.b) :
    R.change S x ∈ Icc S.a S.b := by
  have hh (i : Fin d) : R.change S x i ∈ Icc (S.a i) (S.b i) := by
    have h := sub_pos.mpr (R.lt i)
    have hz := div_pos (sub_pos.mpr (S.lt i)) h
    rw [mem_Icc,Box.change_apply]
    refine ⟨le_add_of_nonneg_right (mul_nonneg hz.le (sub_nonneg.mpr (hx.1 i))),?_⟩
    have he := mul_le_mul_of_nonneg_left (sub_le_sub_right (hx.2 i) (R.a i)) hz.le
    rw [div_mul_cancel₀ _ h.ne'] at he
    linarith
  exact ⟨fun i => (hh i).1,fun i => (hh i).2⟩

theorem Columns.affine {Y : Representatives (brs o) M} (hY : Columns Y)
    (hΩ : Rectangular Ω P R) (S : Iso (Uniform.law volume Ω) (uniformCube d))
    (hs : S.toFun = R.change (Box.unit d) ∘ P) (hg : ∀ x, x ∈ S.good)
    (n : ℕ) (i : Fin n) {x : X} (hx : x ∈ Ω) :
    Y.basis S n x i = column o i (R.change (Box.unit d) (P x)) := by
  have h : S.toFun x ∈ cube d := by
    rw [hs]
    exact R.closed_change (Box.unit d) (hΩ.outside hx)
  change S.pull ((cube d).indicator (Y.value (o.e i))) x = _
  rw [Iso.pull,Set.indicator_of_mem (hg x),Function.comp_apply,Set.indicator_of_mem h,hY,hs]
  rfl

end AHT.Common.Support
