import AHT.Common.Pairing.Density
import AHT.Common.Pairing.Selection

/-! # A finite-dimensional stable subspace of moment polynomials -/

namespace AHT.Common.Pairing
noncomputable section

variable {E T : Type} [AddCommGroup E] [Module ℝ E] (Z : T → E)

def dualEval : (E →ₗ[ℝ] ℝ) →ₗ[ℝ] (T → ℝ) where
  toFun l := fun t => l (Z t)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def affines : Submodule ℝ (T → ℝ) := 1 ⊔ LinearMap.range (dualEval Z)

theorem Poly.mem_power {n : ℕ} {f : E → ℝ} (hf : Poly n f) :
    (fun t => f (Z t)) ∈ affines Z ^ n := by
  induction hf with
  | const c =>
    rw [pow_zero]
    exact Submodule.mem_one.mpr ⟨c,rfl⟩
  | linear l =>
    rw [pow_one]
    exact (show LinearMap.range (dualEval Z) ≤ affines Z from le_sup_right)
      (LinearMap.mem_range_self _ l)
  | plus _ _ ih ig => exact Submodule.add_mem _ ih ig
  | times _ _ ih ig =>
    rw [pow_add]
    exact Submodule.mul_mem_mul ih ig
  | @mono n m f _ h ih =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have he : (1 : T → ℝ) ∈ affines Z ^ k := by
      clear h
      induction k with
      | zero => rw [pow_zero]; exact Submodule.one_le.mp le_rfl
      | succ k hk =>
        rw [pow_succ]
        simpa only [one_mul] using Submodule.mul_mem_mul hk
          (Submodule.one_le.mp (show 1 ≤ affines Z from le_sup_left))
    rw [pow_add]
    simpa only [mul_one] using Submodule.mul_mem_mul ih he

variable [TopologicalSpace T]

def polySpace (n : ℕ) : Submodule ℝ C(T,ℝ) where
  carrier := {g | ∃ f, Poly n f ∧ ∀ t, g t = f (Z t)}
  zero_mem' := ⟨_,Poly.constant _ 0,fun _ => rfl⟩
  add_mem' := by
    rintro g k ⟨f,hf,h⟩ ⟨l,hl,h'⟩
    exact ⟨_,hf.plus hl,fun t => congrArg₂ (·+·) (h t) (h' t)⟩
  smul_mem' := by
    rintro c g ⟨f,hf,h⟩
    exact ⟨_,hf.scale c,fun t => congrArg (c * ·) (h t)⟩

instance finite_polySpace [FiniteDimensional ℝ E] (n : ℕ) :
    FiniteDimensional ℝ (polySpace Z n) := by
  have ha : (affines Z).FG := by
    apply Submodule.FG.sup
    · rw [Submodule.one_eq_span]
      exact Submodule.fg_span_singleton _
    · rw [← Submodule.map_top]
      exact Submodule.FG.map _ Module.Finite.fg_top
  haveI := Module.Finite.of_fg (ha.pow n)
  let L : (polySpace Z n) →ₗ[ℝ] (T → ℝ) :=
    { toFun := fun g t => g.val t, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have he (g : polySpace Z n) : L g ∈ affines Z ^ n := by
    obtain ⟨f,hf,h⟩ := g.property
    rw [show L g = fun t => f (Z t) from funext h]
    exact hf.mem_power Z
  apply FiniteDimensional.of_injective (L.codRestrict _ he)
  intro f g e
  exact Subtype.ext (ContinuousMap.ext fun t => congrFun (congrArg Subtype.val e) t)

end
end AHT.Common.Pairing
