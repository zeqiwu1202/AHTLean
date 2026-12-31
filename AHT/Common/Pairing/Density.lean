import AHT.Common.Pairing.Polynomial

/-! # Polynomial separation of tree moments via finite differences -/

namespace AHT.Common.Pairing
noncomputable section

variable {E T : Type} [AddCommGroup E] [Module ℝ E]

def spanDiff (Z : T → E) := Submodule.span ℝ (Set.range (fun a : T × T => Z a.1 - Z a.2))

def Separates (Z : T → E) := ∀ {n f}, Poly n f → (∀ t, f (Z t) = 0) → ∀ x, f x = 0

/-- Holding all but two child subtrees fixed gives an affine copy of
the sum of two independent moment ranges. -/
theorem separates_of_mix [Nonempty T] (Z : T → E)
    (hspan : spanDiff Z = ⊤) (L R : E →ₗ[ℝ] E) (a : E)
    (hl : Function.Surjective L) (hr : Function.Surjective R)
    (mix : T → T → T)
    (he : ∀ t u, Z (mix t u) = L (Z t) + R (Z u) + a) : Separates Z := by
  intro n f hf h
  induction n generalizing f with
  | zero =>
    intro x
    exact (hf.eq_of_zero rfl x _).trans (h (Classical.choice ‹Nonempty T›))
  | succ n ih =>
    have ht (t u : T) (x : E) : f (x + R (Z t - Z u)) = f x := by
      let b := R (Z u) + a
      have hg := (hf.diff (m := n) le_rfl (R (Z t - Z u))).affine L b
      have hh := ih hg (by
        intro v
        dsimp only [b]
        have h₁ : L (Z v) + (R (Z u) + a) + R (Z t - Z u) = Z (mix v t) := by
          rw [he,map_sub]
          abel
        have h₂ : L (Z v) + (R (Z u) + a) = Z (mix v u) := by rw [he,add_assoc]
        rw [h₁,h₂,h,h,sub_self])
      obtain ⟨y,hy⟩ := hl (x - b)
      have hy' := hh y
      rw [hy,sub_add_cancel,sub_eq_zero] at hy'
      exact hy'
    have hw (v : E) (hv : v ∈ spanDiff Z) : ∀ x, f (x + R v) = f x := by
      induction hv using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨⟨t,u⟩,rfl⟩ := hv
        exact ht t u
      | zero => simp
      | add v w _ _ hv hw => intro x; rw [map_add,← add_assoc,hw,hv]
      | smul c v _ hv => intro x; rw [map_smul]; exact hf.period_smul hv c x
    intro x
    let t := Classical.choice ‹Nonempty T›
    obtain ⟨v,hv⟩ := hr (x - Z t)
    have hu := hw v (by rw [hspan]; trivial) (Z t)
    rw [hv,add_sub_cancel,h] at hu
    exact hu

variable {K : Type} [Fintype K] [DecidableEq K]

omit [Fintype K] in
theorem Poly.sectionAt {n : ℕ} {f : (K → E) → ℝ} (hf : Poly n f) (i : K) (z : K → E) :
    Poly n (fun y => f (Function.update z i y)) := by
  have he (y : E) : Function.update z i y =
      LinearMap.single ℝ (fun _ : K => E) i y + Function.update z i 0 := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h]
  convert hf.affine (LinearMap.single ℝ (fun _ : K => E) i) (Function.update z i 0) using 1
  exact funext fun y => congrArg f (he y)

/-- Independence of finitely many moment arguments. -/
theorem Separates.product {Z : T → E} (hZ : Separates Z) :
    Separates (fun x : K → T => fun i => Z (x i)) := by
  intro n f hf h
  have hu (S : Finset K) : ∀ x : K → E, (∀ i ∉ S, x i ∈ Set.range Z) → f x = 0 := by
    induction S using Finset.induction_on with
    | empty =>
      intro x hx
      choose t ht using fun i => hx i (Finset.notMem_empty i)
      exact (congrArg f (funext ht)).symm.trans (h t)
    | @insert i S _ ih =>
      intro x hx
      have he := hZ (hf.sectionAt i x) (by
        intro t
        apply ih
        intro j hj
        by_cases hji : j = i
        · subst j; rw [Function.update_self]; exact Set.mem_range_self _
        · rw [Function.update_of_ne hji]; exact hx j (by simp [hji,hj])) (x i)
      simpa using he
  exact fun x => hu Finset.univ x (by simp)

end
end AHT.Common.Pairing
