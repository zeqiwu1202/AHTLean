import AHT.Common.Pairing.MixedPartials
import AHT.Common.Pairing.Descending
import AHT.Common.Pairing.Cells
import AHT.Common.Pairing.Directions

/-! # Tensor products of the local univariate expansions -/

namespace AHT.Common.Pairing.Grid
noncomputable section

open MeasureTheory AHT.Common.Support AHT.LowerBound.Bump Matrix

variable {K ι : Type} {d n q κ : ℕ}

theorem local_product (C : Fin d → Fin (κ+1) → ℝ) {f : Point d → ℝ}
    (h : ∀ x ∈ (Box.unit d).region, f x = ∏ j, ∑ k, C j k * x j ^ k.val) :
    Represents f (κ := κ) (fun a => ∏ j, C j (a.val j)) := by
  let D := fun a : Multi d κ => ∏ j, C j (a j)
  let M := fun a : Multi d κ => ∏ j, ((a j).val + 1 : ℝ)⁻¹
  refine ⟨∑ a, D a * M a,?_⟩
  filter_upwards [ae_open d] with x hx
  let P := fun a : Multi d κ => ∏ j, x j ^ (a j).val
  let F := fun a => D a * (P a - M a)
  have h0 : F 0 = 0 := by simp [F,P,M]
  rw [h x hx,expand]
  change _ = _ + ∑ a : Axis d κ, F a.val
  rw [sum_nonconstant F h0,Fintype.prod_sum]
  simp only [F,mul_sub,Finset.sum_sub_distrib,Finset.prod_mul_distrib,D,P]
  ring

variable [Fintype K]

structure TensorTable (K : Type) [Fintype K] (d n κ : ℕ) where
  ord : Fin n → Multi d κ
  sign : K → Fin n → Fin d → ℝ
  square : ∀ i j a, (sign i j a)^2 = 1
  orth : ∀ j k, j ≠ k → ord j = ord k →
    ∑ i, (∏ a, sign i j a) * ∏ a, sign i k a = 0
  scale : Fin (κ+1) → ℝ
  nz : ∀ a, scale a ≠ 0
  C : K → Fin n → Fin d → Fin (κ+1) → ℝ
  top : ∀ i j a, C i j a (ord j a) = scale (ord j a) * sign i j a
  higher : ∀ i j a b, ord j a < b → C i j a b = 0

namespace TensorTable

variable (T : TensorTable K d n κ)

def coeff (i : K) : Matrix (Axis d κ) (Fin n) ℝ :=
  Matrix.of fun b j => ∏ a, T.C i j a (b.val a)

def table : LeadingTable T.coeff where
  ord := T.ord
  degree := degree
  zero := by simp [degree]
  sign i j := ∏ a, T.sign i j a
  sq i j := by rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun a _ => T.square i j a
  orth := T.orth
  scale a := ∏ i, T.scale (a i)
  nz a := Finset.prod_ne_zero_iff.mpr fun _ _ => T.nz _
  top i j a ha := by simp only [coeff,Matrix.of_apply,← ha,T.top,Finset.prod_mul_distrib]
  lower i j a ha hl := by
    have h : ∃ k, T.ord j k < a.val k := by
      by_contra! hs
      obtain ⟨k,hk⟩ := Function.ne_iff.mp ha
      exact (not_lt.mpr hl) (Finset.sum_lt_sum (fun i _ => Fin.le_def.mp (hs i))
        ⟨k,Finset.mem_univ _,Fin.lt_def.mp (lt_of_le_of_ne (hs k) hk.symm)⟩)
    obtain ⟨k,hk⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ k) (T.higher i j k _ hk)

variable (e : ι ≃ (Fin d → Fin q)) (path : K → List ι) (f : Fin n → Point d → ℝ)
    (U : K → Set (Point d)) (ho : ∀ i, IsOpen (U i))
    (hs : ∀ i, (Box.unit d).region ⊆ U i)
    (h : ∀ i j x, x ∈ U i → f j (inCell e (path i) x) =
      ∏ a, ∑ k, T.C i j a k * x a ^ k.val)

def localSum (i : K) (x : Fin n → ℝ) (y : Point d) := ∑ j, x j * f j (inCell e (path i) y)

include h in
theorem constant_on_parent (i : K) (x : Fin n → ℝ) (hz : T.coeff i *ᵥ x = 0) :
    ∃ c, ∀ y ∈ U i, localSum e path f i x y = c := by
  let D (b : Multi d κ) := ∑ j, (∏ a, T.C i j a (b a)) * x j
  refine ⟨D 0,fun y hy => ?_⟩
  have he : localSum e path f i x y = ∑ b, D b * ∏ a, y a ^ (b a).val := by
    unfold localSum D
    simp_rw [fun j => h i j y hy,Fintype.prod_sum,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  rw [he,Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · simp
  intro b _ hb
  have hh : D b = 0 := congrFun hz ⟨b,hb⟩
  rw [hh,zero_mul]

def fac (γ : Multi d κ) : ℝ := ∏ a, ((γ a).val.factorial:ℝ)

include h ho in
theorem mixed_eval (i : K) (γ : Axis d κ) (x : Fin n → ℝ)
    (hx : ∀ j, x j ≠ 0 → degree (T.ord j) ≤ degree γ.val)
    (y : Point d) (hy : y ∈ U i) :
    mixedPartial γ.val (localSum e path f i x) Finset.univ.toList y =
      fac γ.val * ∑ j, T.coeff i γ j * x j := by
  let P := fun j a => polynomial (T.C i j a)
  have hp (j a t) : ContDiffAt ℝ (γ.val a).val (P j a) t := by unfold P polynomial; fun_prop
  have he (z : Point d) (hz : z ∈ U i) :
      localSum e path f i x z = ∑ j, x j * ∏ a, P j a (z a) := by
    simp only [localSum,fun j => h i j z hz,P,polynomial]
  rw [mixed_tensor (ho i) γ.val x P hp he _ (Finset.nodup_toList _) y hy,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mem_toList,Finset.mem_univ,if_true]
  by_cases hz : x j = 0
  · simp [hz]
  by_cases hj : T.ord j = γ.val
  · have ht (a : Fin d) := top_partial (T.C i j a) (γ.val a)
      (by rw [← hj]; exact T.higher i j a) (y a)
    simp only [P,ht,Finset.prod_mul_distrib,fac,coeff,Matrix.of_apply]
    ring
  have hl := hx j hz
  have hh : ∃ a, T.ord j a < γ.val a := by
    by_contra! hs'
    obtain ⟨a,ha⟩ := Function.ne_iff.mp hj
    exact (not_lt.mpr hl) (Finset.sum_lt_sum (fun b _ => Fin.le_def.mp (hs' b))
      ⟨a,Finset.mem_univ _,Fin.lt_def.mp (lt_of_le_of_ne (hs' a) ha.symm)⟩)
  obtain ⟨a,ha⟩ := hh
  have hzero : iteratedDeriv (γ.val a).val (P j a) (y a) = 0 := by
    unfold P
    rw [top_partial _ _ (fun _ hk => T.higher i j a _ (ha.trans hk)),T.higher i j a _ ha,mul_zero]
  rw [Finset.prod_eq_zero (Finset.mem_univ a) hzero,T.table.lower i j γ hj hl]
  ring

def differential (y : Point d) (hy : ∀ i, y ∈ U i) (ho : ∀ i, IsOpen (U i))
    (h : ∀ i j x, x ∈ U i → f j (inCell e (path i) x) =
      ∏ a, ∑ k, T.C i j a k * x a ^ k.val) : T.table.Differential where
  value i γ x := mixedPartial γ.val (localSum e path f i x) Finset.univ.toList y
  factor := fac
  nz _ := Finset.prod_ne_zero_iff.mpr fun a _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  constant i γ x hz := by
    obtain ⟨c,hc⟩ := T.constant_on_parent e path f U h i x hz
    rw [mixed_constant (ho i) γ.val hc _ _ (hy i),if_neg]
    exact fun hh => γ.property (funext fun a => hh a (by simp))
  compute i γ x hx := T.mixed_eval e path f U ho h i γ x hx y (hy i)

include h ho hs in
theorem free [Nonempty K] (j : Fin n) (hj : ∀ᵐ x ∂uniformCube d, f j x = 1)
    (hc : ∀ k, T.ord k = 0 ↔ k = j) : FreeOn e κ path f := by
  obtain ⟨y,hy⟩ := (Box.unit d).nonempty
  let D := T.differential e path f U y (fun i => hs i hy) ho h
  let C := ∑ k, (∫ z, f k z ∂uniformCube d) • (LinearMap.proj k : (Fin n → ℝ) →ₗ[ℝ] ℝ)
  have hC : C (Pi.single j 1) = 1 := by
    unfold C
    rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [integral_congr_ae hj]
    intro k _ hk
    simp [hk]
  exact ⟨j,T.coeff,hj,fun i b => local_product (T.C i b) (fun z hz => h i b z (hs i hz)),
    T.table.free D j hc C hC⟩

include h ho hs in
theorem test (j : Fin n) (hj : (∫ x, f j x ∂uniformCube d) ≠ 0)
    {a : Multi d κ} (ha : a ≠ 0) (ht : ∀ j, T.ord j = a) : TestOn e κ path f := by
  obtain ⟨y,hy⟩ := (Box.unit d).nonempty
  let D := T.differential e path f U y (fun i => hs i hy) ho h
  exact ⟨j,T.coeff,hj,fun i b => local_product (T.C i b) (fun z hz => h i b z (hs i hz)),
    T.table.test D ha ht⟩

end TensorTable
end
end AHT.Common.Pairing.Grid
