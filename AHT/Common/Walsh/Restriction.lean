import AHT.Common.Walsh.Extension
import AHT.Common.Walsh.Pull

/-! Restriction of the complete spline level to each dyadic cell. -/
noncomputable section
open Set MeasureTheory Submodule AHT.Common.Spline AHT.Common.BRS
namespace AHT.Common.Pairing.Walsh
variable {κ m j k q L d t : ℕ}
open AHT.LowerBound.Bump AHT.Common.Support

theorem fits_one (hf : Fits κ L (free κ d q t)) (i : Fin d)
    (hk : cost κ q k ≤ t) : k-κ < 2^L := by
  let v : BRS.Index d := fun l => if l = i then k else 0
  have he : budget κ q v = cost κ q k := by
    rw [budget,Finset.sum_eq_single i]
    · simp [v]
    · intro a _ ha
      simp [v,ha,cost]
    · simp
  simpa [v] using hf v (mem_free.mpr (he.trans_le hk)) i

variable [NeZero κ] {v : BRS.Index d}

theorem restrict_column (a : Cell d q) (hf : Fits κ L (free κ d q t))
    (hv : v ∈ complete κ d t) :
    tensor (fun i => pullAxis (a i) (ψ κ (v i))) ∈
      span ℝ (Set.range (fun j : Fin (free κ d q t).card =>
        cubeRep d (column κ L (word (free κ d q t) j)))) := by
  apply tensor_span (g := fun _ => factor κ L)
    (S := fun i => {k | cost κ q k ≤ weight κ (v i)})
  · intro i
    apply pull_brs
    intro k hk
    apply fits_one hf i
    exact hk.trans ((Finset.single_le_sum (f := fun j => weight κ (v j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (mem_complete.mp hv))
  · intro k hk
    have h : k ∈ free κ d q t := mem_free.mpr
      ((Finset.sum_le_sum (s := Finset.univ) (f := fun i => cost κ q (k i))
        (g := fun i => weight κ (v i)) (fun i _ => hk i)).trans (mem_complete.mp hv))
    obtain ⟨i,hi⟩ := word_surj h
    exact subset_span ⟨i,by dsimp only; rw [hi]; rfl⟩

theorem restrict_free (o : BRS.Order κ d) (hf : Fits κ L (free κ d q t))
    {f : CubeL2 d} (h : f ∈ (brs o).space (complete κ d t)) :
    ∃ g : C(Point d,ℝ), cubeRep d g = f ∧ ∀ a : Cell d q,
      ∃ c : Fin (free κ d q t).card → ℝ, ∀ x ∈ cube d,
        g (Grid.rescale a x) = ∑ i, c i * columns κ L (free κ d q t) i x := by
  induction h using Submodule.span_induction with
  | mem f hf' =>
    obtain ⟨v,hv,rfl⟩ := hf'
    refine ⟨Spline.product (fun i => ψ κ (v i)),rfl,fun a => ?_⟩
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℝ).mp (restrict_column a hf hv)
    refine ⟨c,fun x hx => ?_⟩
    have he : cubeRep d (∑ i, c i • column κ L (word (free κ d q t) i)) =
        tensor (fun i => pullAxis (a i) (ψ κ (v i))) := by
      simpa only [map_sum,map_smul] using hc
    have hh := embed_agree isCompact_Icc
      (show cube d ⊆ closure (interior (cube d)) by
        rw [cube,← pi_univ_Icc,interior_pi_set finite_univ,closure_pi_set]
        simp [interior_Icc,closure_Ioo]) he hx
    rw [ContinuousMap.sum_apply] at hh
    change (∏ i, ψ κ (v i) (Grid.rescale a x i)) = _
    simp only [Grid.rescale,Nat.cast_pow,Nat.cast_ofNat]
    exact hh.symm
  | zero =>
    refine ⟨0,map_zero _,fun _ => ⟨0,fun _ _ => ?_⟩⟩
    simp
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨g,hg,hg'⟩ := h₁
    obtain ⟨f,hf,hf'⟩ := h₂
    refine ⟨g+f,by rw [map_add,hg,hf],fun a => ?_⟩
    obtain ⟨c,hc⟩ := hg' a
    obtain ⟨b,hb⟩ := hf' a
    exact ⟨c+b,fun x hx => by
      simp only [ContinuousMap.add_apply,hc x hx,hb x hx,Pi.add_apply,add_mul,Finset.sum_add_distrib]⟩
  | smul r _ _ hg =>
    obtain ⟨g,hg,hg'⟩ := hg
    refine ⟨r • g,by rw [map_smul,hg],fun a => ?_⟩
    obtain ⟨c,hc⟩ := hg' a
    exact ⟨r • c,fun x hx => by
      simp only [ContinuousMap.smul_apply,hc x hx,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]⟩

end AHT.Common.Pairing.Walsh
