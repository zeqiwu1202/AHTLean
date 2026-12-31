import AHT.Common.Pairing.BRSForms

/-! # The actual BRS test and free spaces as subspaces of cube L² -/

namespace AHT.Common.Pairing.Walsh
noncomputable section

open MeasureTheory AHT.Common.Support AHT.Common.BRS

variable {d κ q t : ℕ}

def space (κ L : ℕ) (U : Finset (BRS.Index d)) :=
  Submodule.span ℝ (Set.range (basis κ L U))

theorem space_eq (κ L : ℕ) (U : Finset (BRS.Index d)) :
    space κ L U = Submodule.span ℝ ((fun v => Spline.cubeRep d (column κ L v)) '' (U : Set _)) := by
  unfold space
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨_,word_mem _ _,rfl⟩
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨i,hi⟩ := word_surj (show v ∈ U from hv)
    exact ⟨i,by rw [basis,hi]⟩

theorem constant_mem [NeZero κ] (L : ℕ) (x : CubeL2 d) (a : ℝ)
    (hx : ∀ᵐ z ∂uniformCube d, x z = a) :
    x ∈ space κ L (free κ d q t) := by
  let U := free κ d q t
  obtain ⟨j,hj⟩ := word_surj (free_zero κ d q t)
  have he : x = a • basis κ L U j := by
    apply Lp.ext
    filter_upwards [hx,Lp.coeFn_smul a (basis κ L U j),basis_ae κ L U j] with z hz ha hb
    rw [hz,ha,Pi.smul_apply,hb,columns,hj,column_zero,smul_eq_mul,mul_one]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,rfl⟩)

end
end AHT.Common.Pairing.Walsh
