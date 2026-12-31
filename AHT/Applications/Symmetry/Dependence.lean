import AHT.Applications.Symmetry.Functions

/-! Relate the level rule on nonzero entries to dependence of
the corresponding tensor on goods, on its unit-cube domain. -/
open scoped RealInnerProductSpace
open Finset AHT.Common AHT.Common.Spline
noncomputable section
namespace AHT.Applications.Symmetry
variable {p v : ℕ} {C : Type} [Fintype C]

theorem factor_orth : Orthonormal ℝ (fun i => rep (factor i)) := by
  simp only [factor_rep]
  exact ψ_orth _

theorem factor_nonzero (j : ℕ) : ∃ x ∈ Set.Icc (0:ℝ) 1, factor j x ≠ 0 := by
  by_contra! h
  have he : rep (factor j) = rep 0 := embed_eq _ _ _ (fun x hx => h x hx)
  exact factor_orth.ne_zero j (he.trans (map_zero _))

theorem factor_varies {j : ℕ} (hj : j ≠ 0) (c : ℝ) :
    ∃ x ∈ Set.Icc (0:ℝ) 1, factor j x ≠ c := by
  by_contra! h
  have he : rep (factor j) = rep (c • factor 0) := by
    apply embed_eq
    intro x hx
    rw [ContinuousMap.smul_apply,leading,smul_eq_mul,mul_one]
    exact h x hx
  rw [map_smul] at he
  have hz : ⟪rep (factor j),rep (factor 0)⟫ = 0 := factor_orth.inner_eq_zero hj
  have hn : ‖rep (factor 0)‖ = 1 := factor_orth.norm_eq_one _
  rw [he,real_inner_smul_left,real_inner_self_eq_norm_sq,hn,one_pow,mul_one] at hz
  rw [hz,zero_smul] at he
  exact factor_orth.ne_zero j he

def inCube (x : Data p v C) := ∀ i, x i ∈ Set.Icc (0:ℝ) 1

def depends (k : Multi p v C) (r : Option C) :=
  ∃ x y : Data p v C, inCube x ∧ inCube y ∧
    (∀ i, good i ≠ r → x i = y i) ∧ term k x ≠ term k y

theorem depends_iff {k : Multi p v C} {r : Option C} :
    depends k r ↔ ∃ i, good i = r ∧ k i ≠ 0 := by
  classical
  constructor
  · rintro ⟨x,y,_,_,he,hne⟩
    by_contra! hn
    apply hne
    apply prod_congr rfl
    intro i _
    by_cases hi : good i = r
    · rw [hn i hi,leading,leading]
    rw [he i hi]
  rintro ⟨i,rfl,hi⟩
  choose x hx h₀ using fun j => factor_nonzero (k j)
  obtain ⟨z,hz,hz'⟩ := factor_varies hi (factor (k i) (x i))
  let y := Function.update x i z
  have he (j) (hj : j ≠ i) : y j = x j := Function.update_of_ne hj _ _
  refine ⟨x,y,hx,?_,fun j h => (he j (mt (congrArg good) h)).symm,?_⟩
  · intro j
    by_cases hj : j = i
    · subst j; simpa [y] using hz
    rw [he j hj]
    exact hx j
  have hp : ∏ j ∈ univ.erase i, factor (k j) (y j) =
      ∏ j ∈ univ.erase i, factor (k j) (x j) := by
    apply prod_congr rfl
    exact fun j hj => congrArg (factor (k j)) (he _ (mem_erase.mp hj).1)
  have hn : (∏ j ∈ univ.erase i, factor (k j) (x j)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => h₀ j
  rw [term,term,← mul_prod_erase _ _ (mem_univ i),
    ← mul_prod_erase _ (fun j => factor (k j) (y j)) (mem_univ i),hp,
    show y i = z from Function.update_self _ _ _]
  exact fun h => hz' (mul_right_cancel₀ hn h.symm)

theorem oneGood_iff {k : Multi p v C} :
    oneGood k ↔ ∀ r s, depends k r → depends k s → r = s := by
  simp only [depends_iff]
  constructor
  · rintro h _ _ ⟨i,rfl,hi⟩ ⟨j,rfl,hj⟩
    exact h i j hi hj
  exact fun h i j hi hj => h _ _ ⟨i,rfl,hi⟩ ⟨j,rfl,hj⟩

end AHT.Applications.Symmetry
