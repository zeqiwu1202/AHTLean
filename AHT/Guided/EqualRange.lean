import AHT.Guided.Direct.Rule
import AHT.Geometry.Selection

/-! Equality of the two empirical projectors when the structural
dictionary is a prefix of the instrument dictionary on this sample. -/
noncomputable section
open MeasureTheory ContinuousLinearMap AHT.Raw AHT.Spectral AHT.Covariance AHT.RES AHT.NPQIV
open scoped RealInnerProductSpace
namespace AHT.Guided
variable {Z : Type} [MeasurableSpace Z] {n j k r : ℕ}

theorem prefix_nested (hr : r ≤ j) (hj : j ≤ k) (x : Space r) :
    includeFirst (hr.trans hj) x = includeFirst hj (includeFirst hr x) := by
  apply ext_inner_right ℝ
  intro y
  change ⟪synth (includeFirst _) x,y⟫ =
    ⟪synth (includeFirst _) (synth (includeFirst _) x),y⟫
  rw [← adjoint_inner_right,← adjoint_inner_right,← adjoint_inner_right]
  congr 1
  apply PiLp.ext
  intro i
  change analysisMap (includeFirst _) y i =
    analysisMap (includeFirst _) (analysisMap (includeFirst _) y) i
  rw [prefix_apply,prefix_apply,prefix_apply]
  rfl

omit [MeasurableSpace Z] in
theorem empirical_eq (z : Fin n → Z) {X Y : Z → Space j} {U V : Z → Space k}
    (h : ∀ i, X (z i) = Y (z i)) (h' : ∀ i, U (z i) = V (z i)) :
    empirical X U z = empirical Y V z := by
  simp only [empirical, observation,h,h']

variable {d : Bases Z (Space j) (Space k) (Space r)} (z : Fin n → Z)
    (η : Space j →ₗᵢ[ℝ] Space k)
    (hx : ∀ i, d.X (z i) = first η d.Y (z i))

include hx
theorem ablock :
    empirical d.X d.X z = block η (empirical d.Y d.Y z) :=
  (empirical_eq z hx hx).trans (empirical_first _ _ _)

theorem cross_prefix (hk : Function.Injective (empirical d.Y d.Y z)) :
    d.T z = Root.columns η (d.k z) (d.x z) := by
  have he : empirical d.X d.Y z = (empirical d.Y d.Y z).comp (synth η) := by
    rw [empirical_eq z hx (U := d.Y) (V := d.Y) (fun _ => rfl)]
    have ht := empirical_transform d.Y d.Y (analysisMap η) (ContinuousLinearMap.id ℝ _) z
    rw [analysisMap,adjoint_adjoint,id_comp] at ht
    exact ht
  ext1 x
  have hj : Function.Injective (empirical d.X d.X z) := by
    rw [ablock z η hx]
    exact block_regular η (d.k z) hk
  simp only [Bases.T,d.kN_eq z hk,d.xN_eq z hj,he,Root.columns,comp_apply]
  rw [← (d.k z).square_apply, (d.k z).cancel' hk]

theorem retained_prefix (hk : Function.Injective (empirical d.Y d.Y z))
    (hr : Set.range d.ι ⊆ Set.range η) :
    Set.range (d.B z) ⊆ Set.range ((d.k z).frame η (d.x z) (ablock z η hx)
      (by rw [ablock z η hx]; exact block_regular η (d.k z) hk)) := by
  have hj : Function.Injective (empirical d.X d.X z) := by
    rw [ablock z η hx]
    exact block_regular η (d.k z) hk
  rintro _ ⟨u,rfl⟩
  obtain ⟨a,ha⟩ := hr (Set.mem_range_self ((d.r z).N u))
  refine ⟨(d.x z).P a,?_⟩
  change (d.k z).P (η ((d.x z).N ((d.x z).P a))) = synth (d.B z) u
  rw [(d.x z).cancel' hj,ha,d.B_eq z hk]
  rfl

theorem selection_eq (q : d.Choice n) (hk : Function.Injective (empirical d.Y d.Y z))
    (hr : Set.range d.ι ⊆ Set.range η) :
    Set.range (q.A z) = Set.range ((d.k z).frame η (d.x z) (ablock z η hx)
      (by rw [ablock z η hx]; exact block_regular η (d.k z) hk)) := by
  have hj : Function.Injective (empirical d.X d.X z) := by
    rw [ablock z η hx]
    exact block_regular η (d.k z) hk
  let B := (d.k z).frame η (d.x z) (ablock z η hx) hj
  have hb : Set.range B = Set.range (q.V z) := by
    have h := q.spans z
    rw [cross_prefix z η hx hk] at h
    exact full_range (S := synth B) B.injective h
  apply full_range (S := synth (q.A z)) (q.A z).injective
  rintro _ ⟨x,rfl⟩
  obtain ⟨u,v,_,he⟩ := q.selected z x
  obtain ⟨a,ha⟩ := retained_prefix z η hx hk hr (Set.mem_range_self u)
  obtain ⟨w,hw⟩ := hb.symm ▸ Set.mem_range_self (f := q.V z) v
  refine ⟨a + w,?_⟩
  change B _ = q.A z x
  change B a = _ at ha
  rw [map_add,ha,hw,he]

end AHT.Guided
