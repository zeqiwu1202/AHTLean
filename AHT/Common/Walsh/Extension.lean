import AHT.Common.Walsh.PushAxis
import AHT.Common.Spline.Products

/-! The zero extension of every tensor test lies in the original global
spline space, including columns of maximal weight. -/
noncomputable section
open Set MeasureTheory Submodule AHT.Common.Spline AHT.Common.BRS
namespace AHT.Common.Pairing.Walsh
variable {κ m j k q L d t : ℕ}
open AHT.LowerBound.Bump AHT.Common.Support
abbrev Cell (d q : ℕ) := Fin d → Fin (2^q)

def extend (κ L : ℕ) (a : Cell d q) (v : BRS.Index d) : C(Point d,ℝ) :=
  Spline.product fun i => pushAxis (a i) (factor κ L (v i))

theorem extend_self (κ L : ℕ) (a : Cell d q) (v : BRS.Index d) (x : Point d) :
    extend κ L a v (Grid.rescale a x) = column κ L v x := by
  change (∏ i, factor κ L (v i) ((2:ℝ)^q*Grid.rescale a x i-(a i).val)) =
    ∏ i, factor κ L (v i) (x i)
  simp [Grid.rescale,mul_div_cancel₀ _ (by positivity : (2:ℝ)^q ≠ 0)]

variable [NeZero κ] {v : BRS.Index d}

theorem extend_other {a b : Cell d q} (hab : a ≠ b) (hv : v ∈ test κ d q t)
    (hf : Fits κ L (test κ d q t)) {x : Point d} (hx : x ∈ cube d) :
    extend κ L a v (Grid.rescale b x) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hab
  change (∏ i, pushAxis (a i) (factor κ L (v i)) (Grid.rescale b x i)) = 0
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  have hh := push_disjoint hi ((Finset.mem_filter.mp hv).2 i) (hf _ hv i)
    (show x i ∈ Icc (0:ℝ) 1 from ⟨hx.1 i,hx.2 i⟩)
  simpa only [Grid.rescale,Nat.cast_pow,Nat.cast_ofNat] using hh

theorem extend_mem (a : Cell d q) (o : BRS.Order κ d) (hv : v ∈ test κ d q t)
    (hf : Fits κ L (test κ d q t)) :
    cubeRep d (extend κ L a v) ∈ (brs o).space (complete κ d t) := by
  have ht := (Finset.mem_filter.mp hv).2
  change tensor (fun i => pushAxis (a i) (factor κ L (v i))) ∈ _
  apply tensor_span (g := fun _ => ψ κ)
    (S := fun i => Iio (κ+2^(q + depthOf κ (v i))))
  · intro i
    simp_rw [ψ_rep,nested_span]
    exact push_factor _ (ht i) (hf _ hv i)
  · intro k hk
    refine subset_span ⟨k,?_,rfl⟩
    rw [Finset.mem_coe,mem_complete]
    apply le_trans _ (mem_free.mp (Finset.mem_filter.mp hv).1)
    unfold total budget
    refine Finset.sum_le_sum fun i _ => expanded_cost (strict_index (ht i)) ?_
    have hh : k i < κ+2^(q+depthOf κ (v i)) := hk i
    have := Nat.pow_pos (n := q+depthOf κ (v i)) (by decide : 0 < 2)
    omega

theorem extend_test (a : Cell d q) (o : BRS.Order κ d)
    (hf : Fits κ L (test κ d q t)) (i : Fin (test κ d q t).card) :
    ∃ f : C(Point d,ℝ), cubeRep d f ∈ (brs o).space (complete κ d t) ∧
      (∀ x, f (Grid.rescale a x) = columns κ L (test κ d q t) i x) ∧
      ∀ b : Cell d q, a ≠ b → ∀ x ∈ cube d, f (Grid.rescale b x) = 0 :=
  ⟨extend κ L a (word _ i),extend_mem a o (word_mem _ i) hf,
    extend_self _ _ _ _,fun _ hab _ hx => extend_other hab (word_mem _ i) hf hx⟩

end AHT.Common.Pairing.Walsh
