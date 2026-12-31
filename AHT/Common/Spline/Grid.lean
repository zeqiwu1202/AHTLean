import AHT.Common.Spline.Nested

/-! A grid description of the original spline spaces and polynomial pieces. -/
noncomputable section
open MeasureTheory Set Module
open scoped RealInnerProductSpace
namespace AHT.Common.Spline
variable {κ j q n m : ℕ}
open Submodule

abbrev gridSpace (κ j : ℕ) := rawSpace κ (κ+2^j)

theorem grid_knot (hi : n ∈ Ioo (0:ℕ) (2^j)) :
    ∃ i ∈ Ioo (0:ℕ) (2^j), knot i = grid j n := by
  have he : grid j n ∈ grid j '' Ioo (0:ℕ) (2^j) := mem_image_of_mem _ hi
  rwa [← grid_full] at he

theorem raw_power {i : ℕ} (hi : i ≤ κ) (j : ℕ) : power i ∈ gridSpace κ j := by
  exact subset_span ⟨i,show i < κ+2^j from hi.trans_lt (Nat.lt_add_of_pos_right
    (Nat.pow_pos (by decide))),by rw [raw,if_pos hi]⟩

theorem raw_grid (κ : ℕ) (hi : n ∈ Ioo (0:ℕ) (2^j)) :
    trunc κ (grid j n) ∈ gridSpace κ j := by
  obtain ⟨i,hi,he⟩ := grid_knot hi
  refine subset_span ⟨κ+i,Nat.add_lt_add_left hi.2 _,?_⟩
  rw [raw,if_neg (Nat.lt_add_of_pos_right hi.1).not_ge,Nat.add_sub_cancel_left,he]

theorem grid_span {U : Submodule ℝ C(ℝ,ℝ)}
    (hp : ∀ i ≤ κ, power i ∈ U)
    (ht : ∀ i ∈ Ioo (0:ℕ) (2^j), trunc κ (grid j i) ∈ U) :
    gridSpace κ j ≤ U := by
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  rw [mem_Iio] at hi
  unfold raw
  split
  · exact hp _ (by assumption)
  · obtain ⟨n,hn,he⟩ := on_grid (n := i-κ) (q := j) (by omega) (by omega)
    rw [he]
    exact ht n hn

theorem spline_span {U : Submodule ℝ UnitSpace}
    (hp : ∀ i ≤ κ, rep (power i) ∈ U)
    (ht : ∀ i ∈ Ioo (0:ℕ) (2^j), rep (trunc κ (grid j i)) ∈ U) :
    spline κ j ≤ U := by
  rw [spline,← image_raw]
  exact map_le_iff_le_comap.mpr (grid_span hp ht)

theorem spline_of_raw {f : C(ℝ,ℝ)} (h : f ∈ gridSpace κ q) : rep f ∈ spline κ q := by
  rw [spline,← image_raw]
  exact ⟨_,h,rfl⟩

def shifted (κ : ℕ) (a : ℝ) : C(ℝ,ℝ) := ⟨fun x => (x-a)^κ, by fun_prop⟩

theorem shift_eq (κ : ℕ) (a : ℝ) :
    shifted κ a = ∑ i ∈ Finset.range (κ+1), ((-a)^(κ-i)*(κ.choose i:ℝ)) • power i := by
  ext x
  rw [ContinuousMap.sum_apply]
  change (x-a)^κ = _
  rw [sub_eq_add_neg,add_pow]
  apply Finset.sum_congr rfl
  intro i _
  change _ = _ * x^i
  ring

theorem shifted_mem {U : Submodule ℝ UnitSpace}
    (h : ∀ i ≤ κ, rep (power i) ∈ U) (a : ℝ) : rep (shifted κ a) ∈ U := by
  rw [shift_eq,map_sum]
  exact U.sum_mem fun i hi => by
    rw [map_smul]; exact U.smul_mem _ (h _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))

theorem grid_independent (κ j : ℕ) [NeZero κ] {ι : Type*} {g : ι → ℕ}
    (hg : ∀ i, g i ∈ Ioo (0:ℕ) (2^j)) (hi : Function.Injective g) :
    LinearIndependent ℝ (fun i => rep (trunc κ (grid j (g i)))) := by
  choose a ha he using fun i => grid_knot (hg i)
  have hinj : Function.Injective (fun i => κ + a i) := by
    intro i l h
    have hx : a i = a l := Nat.add_left_cancel h
    exact hi (grid_inj j (by rw [← he,← he,hx]))
  have hh : (fun i => rep (trunc κ (grid j (g i)))) =
      basis κ ∘ (fun i => κ + a i) := by
    funext i
    rw [Function.comp_apply,basis,raw,if_neg (Nat.lt_add_of_pos_right (ha i).1).not_ge,
      Nat.add_sub_cancel_left,he]
  rw [hh]
  exact (independent _).comp _ hinj

end AHT.Common.Spline
