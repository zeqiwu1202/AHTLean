import AHT.Common.Pairing.Moments
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Basic

/-! # Monomial coefficients of the joint moment polynomial

Polynomial separation identifies a polynomial on the full coordinate
space from its values on the moment set. The coefficient vector contains
all monomials of total degree at most n, with the Euclidean norm.
-/

namespace AHT.Common.Pairing
noncomputable section

variable {E σ : Type} [AddCommGroup E] [Module ℝ E] [Fintype σ]
    (v : E ≃ₗ[ℝ] (σ → ℝ))

open MvPolynomial in
theorem Poly.expression {n : ℕ} {g : E → ℝ} (h : Poly n g) :
    ∃ p : MvPolynomial σ ℝ, p.totalDegree ≤ n ∧ ∀ x, eval (v x) p = g x := by
  classical
  induction h with
  | const c => exact ⟨C c,by simp,fun _ => eval_C c⟩
  | linear l =>
    let b := Pi.basisFun ℝ σ
    let u := l.comp v.symm.toLinearMap
    refine ⟨∑ i, C (u (b i)) * X i,totalDegree_finsetSum_le (fun i _ => ?_),fun x => ?_⟩
    · exact (totalDegree_mul _ _).trans (by simp)
    · have hx := congrArg u (b.sum_repr (v x))
      simp only [map_sum,map_smul,b,Pi.basisFun_repr,smul_eq_mul] at hx
      simp only [map_sum,map_mul,eval_C,eval_X,mul_comm (u _),b]
      exact hx.trans (congrArg l (v.symm_apply_apply x))
  | plus _ _ ih ik =>
    obtain ⟨p,hp,ep⟩ := ih
    obtain ⟨q,hq,eq⟩ := ik
    exact ⟨_,(totalDegree_add p q).trans (max_le hp hq),fun x => by rw [map_add,ep,eq]⟩
  | times _ _ ih ik =>
    obtain ⟨p,hp,ep⟩ := ih
    obtain ⟨q,hq,eq⟩ := ik
    exact ⟨_,(totalDegree_mul p q).trans (Nat.add_le_add hp hq),fun x => by rw [map_mul,ep,eq]⟩
  | mono _ h ih =>
    obtain ⟨p,hp,ep⟩ := ih
    exact ⟨p,hp.trans h,ep⟩

namespace Monomials

def Exponent (σ : Type) (n : ℕ) := {d : σ →₀ ℕ // ∑ i ∈ d.support, d i ≤ n}

instance (n : ℕ) : Fintype (Exponent σ n) := by
  classical
  have h : Set.Finite {d : σ →₀ ℕ | ∀ i, d i ≤ n} :=
    (Set.Finite.pi' fun _ => Set.finite_le_nat n).preimage DFunLike.coe_injective.injOn
  have hf : Set.Finite {d : σ →₀ ℕ | ∑ i ∈ d.support, d i ≤ n} := h.subset (by
    intro d hd i
    by_cases hi : d i = 0
    · exact hi.trans_le (Nat.zero_le _)
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hi)).trans hd)
  exact hf.fintype

variable {T : Type} [TopologicalSpace T] (Z : T → E) (n : ℕ)

theorem lift (f : polySpace Z n) :
    ∃ p : MvPolynomial σ ℝ, p.totalDegree ≤ n ∧
      Poly n (fun x => MvPolynomial.eval (v x) p) ∧
      ∀ t, MvPolynomial.eval (v (Z t)) p = f.val t := by
  obtain ⟨g,hg,he⟩ := f.property
  obtain ⟨p,hp,hx⟩ := hg.expression v
  exact ⟨p,hp,by simpa only [hx] using hg,fun t => (hx _).trans (he t).symm⟩

/-- The actual coefficients of f, uniquely determined by evaluation
on the moment set. -/
theorem coefficients (hs : Separates Z) :
    ∃ (L : polySpace Z n →ₗ[ℝ] EuclideanSpace ℝ (Exponent σ n)), Function.Injective L ∧
      ∀ f : polySpace Z n, ∃ p : MvPolynomial σ ℝ, p.totalDegree ≤ n ∧
        (∀ t, MvPolynomial.eval (v (Z t)) p = f.val t) ∧
        (∀ d : Exponent σ n, L f d = MvPolynomial.coeff d.val p) ∧
        ‖L f‖ ^ 2 = ∑ d : Exponent σ n, (MvPolynomial.coeff d.val p)^2 := by
  classical
  choose p hp hpoly hev using lift v Z n
  let eval := fun (x : E) => MvPolynomial.eval (v x)
  have ext (a b : MvPolynomial σ ℝ)
      (ha : Poly n (fun x => eval x a)) (hb : Poly n (fun x => eval x b))
      (heq : ∀ t, eval (Z t) a = eval (Z t) b) : a = b := by
    apply MvPolynomial.funext
    intro y
    obtain ⟨x,rfl⟩ := v.surjective y
    have hh := hs (ha.plus (hb.scale (-1))) (fun t => by simp [heq]) x
    exact sub_eq_zero.mp (by simpa only [neg_one_mul,← sub_eq_add_neg] using hh)
  have hadd (f g : polySpace Z n) : p (f + g) = p f + p g := by
    apply ext _ _ (hpoly _) (by simpa only [map_add] using (hpoly f).plus (hpoly g))
    intro t
    simp [eval,hev]
  have hmul (c : ℝ) (f : polySpace Z n) : p (c • f) = c • p f := by
    apply ext _ _ (hpoly _) (by
      simpa only [eval,MvPolynomial.smul_eq_C_mul,map_mul,MvPolynomial.eval_C] using (hpoly f).scale c)
    intro t
    simp [eval,hev,MvPolynomial.smul_eq_C_mul]
  let L : polySpace Z n →ₗ[ℝ] EuclideanSpace ℝ (Exponent σ n) :=
    { toFun := fun f => WithLp.toLp 2 (fun d : Exponent σ n => MvPolynomial.coeff d.val (p f))
      map_add' := by intro f g; simp [hadd,← Pi.add_def]
      map_smul' := by intro c f; simp only [hmul,MvPolynomial.coeff_smul,RingHom.id_apply]; rfl }
  refine ⟨L,?_,fun f => ⟨p f,hp f,hev f,fun _ => rfl,?_⟩⟩
  · intro f g h
    have he : p f = p g := by
      apply MvPolynomial.ext
      intro d
      by_cases hd : ∑ i ∈ d.support, d i ≤ n
      · exact congrArg (fun y : EuclideanSpace ℝ (Exponent σ n) => y ⟨d,hd⟩) h
      rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt ((hp f).trans_lt (lt_of_not_ge hd)),
          MvPolynomial.coeff_eq_zero_of_totalDegree_lt ((hp g).trans_lt (lt_of_not_ge hd))]
    exact Subtype.ext (ContinuousMap.ext fun t => by rw [← hev,← hev,he])
  · rw [EuclideanSpace.norm_sq_eq]
    simp only [L,LinearMap.coe_mk,AddHom.coe_mk,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs]

end Monomials
end
end AHT.Common.Pairing
