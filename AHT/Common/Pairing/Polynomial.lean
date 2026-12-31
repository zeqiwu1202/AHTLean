import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # Polynomial functions on a real vector space -/

namespace AHT.Common.Pairing
noncomputable section

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Polynomial functions of total degree at most n. This presentation is
independent of a basis and includes no arbitrary smooth functions. -/
inductive Poly : ℕ → (E → ℝ) → Prop where
  | const (c : ℝ) : Poly 0 (fun _ : E => c)
  | linear (l : E →ₗ[ℝ] ℝ) : Poly 1 (fun x => l x)
  | plus {n f g} (hf : Poly n f) (hg : Poly n g) : Poly n (fun x => f x + g x)
  | times {n m f g} (hf : Poly n f) (hg : Poly m g) : Poly (n+m) (fun x => f x * g x)
  | mono {n m f} (hf : Poly n f) (h : n ≤ m) : Poly m f

namespace Poly

variable {n m : ℕ} {f g : E → ℝ}

theorem constant (n : ℕ) (c : ℝ) : Poly n (fun _ : E => c) :=
  (Poly.const c).mono (Nat.zero_le _)

theorem scale (hf : Poly n f) (c : ℝ) : Poly n (fun x => c * f x) :=
  ((Poly.const c).times hf).mono (by omega)

theorem affine (hf : Poly n f) (L : F →ₗ[ℝ] E) (a : E) :
    Poly n (fun y => f (L y + a)) := by
  induction hf with
  | const c => exact const _
  | linear l =>
    simp only [map_add]
    exact (linear (l.comp L)).plus (constant _ _)
  | plus _ _ ih ig => exact ih.plus ig
  | times _ _ ih ig => exact ih.times ig
  | mono _ h ih => exact ih.mono h

theorem translate (hf : Poly n f) (v : E) : Poly n (fun x => f (x+v)) :=
  hf.affine LinearMap.id v

theorem eq_of_zero (hf : Poly n f) (hn : n = 0) (x y : E) : f x = f y := by
  induction hf with
  | const _ => rfl
  | linear _ => contradiction
  | plus _ _ ih ig => dsimp only; rw [ih hn,ig hn]
  | times _ _ ih ig => dsimp only; rw [ih (by omega),ig (by omega)]
  | mono _ _ ih => exact ih (by omega)

theorem diff (hf : Poly n f) (hn : n ≤ m+1) (v : E) :
    Poly m (fun x => f (x+v) - f x) := by
  induction hf generalizing m with
  | const c => exact constant _ _
  | linear l =>
    simp only [map_add,add_sub_cancel_left]
    exact constant _ _
  | plus _ _ ih ig =>
    convert (ih hn).plus (ig hn) using 1
    funext x
    ring
  | mono _ _ ih => exact ih (by omega)
  | @times i j f g hf hg ih ig =>
    by_cases hi : i = 0
    · convert (hf.times (ig (m := m) (by omega))).mono (show i+m ≤ m by omega) using 1
      funext x
      dsimp only; rw [hf.eq_of_zero hi (x+v) x]
      ring
    by_cases hj : j = 0
    · convert ((ih (m := m) (by omega)).times hg).mono (show m+j ≤ m by omega) using 1
      funext x
      dsimp only; rw [hg.eq_of_zero hj (x+v) x]
      ring
    have h1 := ((ih (m := i-1) (by omega)).times (hg.translate v)).mono
      (show i-1+j ≤ m by omega)
    have h2 := (hf.times (ig (m := j-1) (by omega))).mono (show i+(j-1) ≤ m by omega)
    convert h1.plus h2 using 1
    funext x
    ring

theorem line (hf : Poly n f) (x v : E) :
    ∃ p : Polynomial ℝ, ∀ c : ℝ, p.eval c = f (x + c • v) := by
  induction hf with
  | const a => exact ⟨Polynomial.C a,fun c => Polynomial.eval_C⟩
  | linear l =>
    exact ⟨Polynomial.C (l x) + Polynomial.X * Polynomial.C (l v),fun c => by simp; ring⟩
  | plus _ _ ih ig =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ig
    exact ⟨p+q,fun c => by simp [hp,hq]⟩
  | times _ _ ih ig =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨q,hq⟩ := ig
    exact ⟨p*q,fun c => by simp [hp,hq]⟩
  | mono _ _ ih => exact ih

theorem period_smul (hf : Poly n f) {v : E} (hv : ∀ x, f (x+v) = f x) (c : ℝ) (x : E) :
    f (x + c • v) = f x := by
  obtain ⟨p,hp⟩ := hf.line x v
  have hi (k : ℕ) : f (x + (k:ℝ) • v) = f x := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ,add_smul,one_smul,← add_assoc,hv,ih]
  have he : p = Polynomial.C (f x) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℝ))).mono ?_
    rintro _ ⟨k,rfl⟩
    exact (hp _).trans ((hi _).trans Polynomial.eval_C.symm)
  rw [← hp,he,Polynomial.eval_C]

theorem sum {α : Type} (S : Finset α) (a : α → E → ℝ) (h : ∀ i ∈ S, Poly n (a i)) :
    Poly n (fun x => ∑ i ∈ S, a i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact constant _ _
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self _ _)).plus
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem prod {α : Type} (S : Finset α) (a : α → E → ℝ) (h : ∀ i ∈ S, Poly n (a i)) :
    Poly (n*S.card) (fun x => ∏ i ∈ S, a i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact constant _ _
  | @insert i S hi ih =>
    simp only [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.mul_succ]
    rw [Nat.add_comm]
    exact (h _ (Finset.mem_insert_self _ _)).times
      (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Poly
end
end AHT.Common.Pairing
