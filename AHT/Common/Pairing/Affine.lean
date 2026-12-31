import AHT.Common.Pairing.UniformForms

/-! # Nonzero rescaling and arbitrary childwise shifts preserve the rank witnesses -/

namespace AHT.Common.Pairing
noncomputable section

open Matrix MeasureTheory AHT.Common.Support AHT.LowerBound.Bump

variable {K X : Type} [Fintype K] {n : ℕ} {c : ℝ}

theorem Eliminates.mono {B D : K → (Fin n → ℝ) →ₗ[ℝ] (X → ℝ)}
    {gs : List (Group K (Fin n → ℝ))} {U : Submodule ℝ (Fin n → ℝ)}
    (h : Eliminates B gs U) (hD : ∀ i x, D i x = 0 → B i x = 0) : Eliminates D gs U := by
  induction gs generalizing U with
  | nil => exact h
  | cons g gs ih =>
    rw [Eliminates] at h ⊢
    exact ⟨fun x hx i hi => h.1 x hx i (hD i x hi),ih h.2⟩

theorem FreeCoefficients.smul {B : K → Matrix X (Fin n) ℝ} {v : Fin n → ℝ}
    (h : FreeCoefficients B v) (hc : c ≠ 0) :
    FreeCoefficients (fun i => c • B i) v := by
  obtain ⟨hv,C,gs,hC,hg,h⟩ := h
  refine ⟨fun i => by rw [Matrix.smul_mulVec,hv,smul_zero],C,gs,hC,hg,h.mono ?_⟩
  intro i x hx
  rw [Matrix.toLin'_apply,Matrix.smul_mulVec] at hx
  exact (smul_eq_zero.mp hx).resolve_left hc

theorem TestCoefficients.smul {B : K → Matrix X (Fin n) ℝ}
    (h : TestCoefficients B) (hc : c ≠ 0) : TestCoefficients (fun i => c • B i) := by
  obtain ⟨a,hd,hi,h⟩ := h
  refine ⟨a,hd,hi,fun x i hx => ?_⟩
  rw [Matrix.smul_mulVec] at hx
  exact h x i ((smul_eq_zero.mp hx).resolve_left hc)

namespace Grid

variable {d κ : ℕ}

theorem Represents.affine {u : Axis d κ → ℝ} {f g : Point d → ℝ}
    (h : Represents f u) (a : ℝ)
    (hh : ∀ᵐ x ∂uniformCube d, g x = c * f x + a) :
    Represents g (fun j => c * u j) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨c*b+a,?_⟩
  filter_upwards [hh,hb] with x hx hy
  simp only [hx,hy,expand,mul_add,Finset.mul_sum,mul_assoc]
  ring

variable {ι : Type} {q : ℕ} {e : ι ≃ (Fin d → Fin q)}
    {path : K → List ι} {f g : Fin n → Point d → ℝ}

def ChildAffine (e : ι ≃ (Fin d → Fin q)) (path : K → List ι)
    (c : ℝ) (f g : Fin n → Point d → ℝ) :=
  ∀ i b, ∃ a : ℝ, ∀ᵐ x ∂uniformCube d,
    g b (inCell e (path i) x) = c * f b (inCell e (path i) x) + a

theorem FreeOn.affine (h : FreeOn e κ path f) (hc : c ≠ 0)
    (hg : ChildAffine e path c f g)
    (h1 : ∀ j, (∀ᵐ x ∂uniformCube d, f j x = 1) → ∀ᵐ x ∂uniformCube d, g j x = 1) :
    FreeOn e κ path g := by
  obtain ⟨j,B,hj,hB,hb⟩ := h
  refine ⟨j,fun i => c • B i,h1 _ hj,fun i b => ?_,hb.smul hc⟩
  obtain ⟨a,ha⟩ := hg i b
  exact (hB i b).affine (c := c) a ha

theorem TestOn.affine (h : TestOn e κ path f) (hc : c ≠ 0)
    (hg : ChildAffine e path c f g)
    (h1 : ∀ j, (∫ x, g j x ∂uniformCube d) = ∫ x, f j x ∂uniformCube d) :
    TestOn e κ path g := by
  obtain ⟨j,B,hj,hB,hb⟩ := h
  refine ⟨j,fun i => c • B i,by rwa [h1],fun i b => ?_,hb.smul hc⟩
  obtain ⟨a,ha⟩ := hg i b
  exact (hB i b).affine (c := c) a ha

end Grid
end
end AHT.Common.Pairing
