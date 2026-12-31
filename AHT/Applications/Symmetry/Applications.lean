import AHT.Applications.Symmetry.Transition
import AHT.Applications.Symmetry.Dependence

/-! The two applications of Appendix E. Own-good coordinates and
cereal controls are fixed by all permitted relabelings. -/
open Finset
noncomputable section
namespace AHT.Applications.Symmetry

namespace Simulation

def labels (c : ℕ) (_ : Fin c) := ()

def model (c J : ℕ) := restricted 2 3 (labels c) J

theorem dimension_formula (d : ℕ) :
    dimension 2 3 (Fin (d-1)) = 2 + 3*(d-1) := by simp [mul_comm]

theorem one_group (c : ℕ) : group (labels c) () = univ := by
  ext i
  simp [group,labels]

theorem nested (c : ℕ) : Monotone (model c) := restricted_mono _ _ _

theorem symmetric {c J : ℕ} {f : Data 2 3 (Fin c) → ℝ} (hf : f ∈ model c J)
    (σ : Equiv.Perm (Fin c)) (x : Data 2 3 (Fin c)) : f (move σ x) = f x :=
  invariant hf σ (fun _ => rfl) x

end Simulation

namespace Cereal

abbrev Competitor := Fin 2 ⊕ Fin 7 ⊕ Fin 16

def labels : Competitor → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

theorem dimension_formula : dimension 1 2 Competitor = 51 := by
  simp [Competitor]

theorem groups : #(group labels 0) = 2 ∧ #(group labels 1) = 7 ∧ #(group labels 2) = 16 := by
  simp only [group,card_filter,Fintype.sum_sum_type]
  norm_num [labels,show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide,show (1 : Fin 3) ≠ 2 by decide]

abbrev Row := Data 1 2 Competitor × (Fin 40 → ℝ)

def augmented (J : ℕ) : Submodule ℝ (Row → ℝ) where
  carrier := {f | ∃ h ∈ restricted 1 2 labels J, ∃ a : Fin 40 → ℝ,
    ∀ x : Row, f x = h x.1 + ∑ i, a i * x.2 i}
  zero_mem' := ⟨0,Submodule.zero_mem _,0,by simp⟩
  add_mem' := by
    rintro f g ⟨h,hh,a,ha⟩ ⟨k,hk,b,hb⟩
    refine ⟨_,Submodule.add_mem _ hh hk,a+b,?_⟩
    intro x
    simp only [Pi.add_apply,ha,hb,add_mul,sum_add_distrib]
    ring
  smul_mem' := by
    rintro c f ⟨h,hh,a,ha⟩
    refine ⟨_,Submodule.smul_mem _ c hh,c • a,?_⟩
    intro x
    simp only [Pi.smul_apply,smul_eq_mul,ha,mul_add,mul_sum,mul_assoc]

theorem nested : Monotone augmented := by
  intro j k hj f hf
  obtain ⟨h,hh,a,ha⟩ := hf
  exact ⟨h,restricted_mono 1 2 labels hj hh,a,ha⟩

theorem symmetric {J : ℕ} {f : Row → ℝ} (hf : f ∈ augmented J)
    (σ : Equiv.Perm Competitor) (hσ : labelPreserving labels σ) (x : Row) :
    f (move σ x.1,x.2) = f x := by
  obtain ⟨h,hh,a,ha⟩ := hf
  rw [ha,ha x]
  simp only [invariant hh σ hσ]

/-- On the product input domain the 40 controls contribute 40
additional independent directions. -/
def join (J : ℕ) :
    (restricted 1 2 labels J × (Fin 40 → ℝ)) →ₗ[ℝ] (Row → ℝ) where
  toFun z x := z.1.val x.1 + ∑ i, z.2 i * x.2 i
  map_add' f g := by
    ext x
    simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,Pi.add_apply,
      add_mul,sum_add_distrib]
    ring
  map_smul' c f := by
    ext x
    simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul_of_tower,
      Pi.smul_apply,smul_eq_mul,mul_add,mul_sum,mul_assoc,RingHom.id_apply]

theorem join_range (J : ℕ) : LinearMap.range (join J) = augmented J := by
  ext f
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨_,z.1.property,z.2,fun _ => rfl⟩
  rintro ⟨h,hh,a,ha⟩
  exact ⟨(⟨h,hh⟩,a),funext fun x => (ha x).symm⟩

theorem join_injective (J : ℕ) : Function.Injective (join J) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨h,a⟩ he
  have hz : h.val = 0 := by
    ext x
    simpa [join] using congrFun he (x,0)
  have ha : a = 0 := by
    ext i
    simpa [join,hz,Pi.single_apply] using congrFun he (0,Pi.single i 1)
  exact Prod.ext (Subtype.ext hz) ha

theorem augmented_dimension (J : ℕ) :
    Module.finrank ℝ (augmented J) = size 1 2 labels (chosen 1 2 labels J) + 40 := by
  rw [← join_range,LinearMap.finrank_range_of_inj (join_injective J),restricted,
    Module.finrank_prod,size_eq]
  simp

private theorem level_at {J L : ℕ} (hl : 2 ≤ L)
    (ha : size 1 2 labels L ≤ budget 1 2 labels J)
    (hb : budget 1 2 labels J < size 1 2 labels (L+1)) :
    chosen 1 2 labels J = L := by
  refine le_antisymm ?_ (highest 1 2 labels ⟨hl,ha⟩)
  by_contra! h
  exact hb.not_ge ((size_mono 1 2 labels h).trans (chosen_spec 1 2 labels J).2)

/-- Apply the level rule and add the controls using the four orbit counts
for the cereal design. Level five excludes all higher choices. -/
theorem reported_sizes (h₂ : size 1 2 labels 2 = 22) (h₃ : size 1 2 labels 3 = 61)
    (h₄ : size 1 2 labels 4 = 226) (h₅ : size 1 2 labels 5 = 798) :
    chosen 1 2 labels 103 = 2 ∧ chosen 1 2 labels 206 = 3 ∧ chosen 1 2 labels 412 = 4 ∧
    Module.finrank ℝ (augmented 103) = 62 ∧ Module.finrank ℝ (augmented 206) = 101 ∧
      Module.finrank ℝ (augmented 412) = 266 := by
  have c₂ : chosen 1 2 labels 103 = 2 := by
    apply level_at le_rfl <;> norm_num [budget,dimension_formula,h₂,h₃]
  have c₃ : chosen 1 2 labels 206 = 3 := by
    apply level_at (by decide) <;> norm_num [budget,dimension_formula,h₂,h₃,h₄]
  have c₄ : chosen 1 2 labels 412 = 4 := by
    apply level_at (by decide) <;> norm_num [budget,dimension_formula,h₂,h₄,h₅]
  simp [augmented_dimension,c₂,c₃,c₄,h₂,h₃,h₄]

end Cereal
end AHT.Applications.Symmetry
