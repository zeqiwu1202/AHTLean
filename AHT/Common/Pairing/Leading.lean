import AHT.Common.Pairing.Variation

/-! # The descending derivative argument for tensor-product splines

Coefficients use factorial-normalized powers in the coordinate system
of the cell. Translating to a selected child changes lower terms only.
A nonzero scale per group allows for the rescaling of the child and a
nonzero volume or mixing coefficient.
-/

namespace AHT.Common.Pairing
noncomputable section

open scoped RealInnerProductSpace

variable {ι E F δ : Type} [Fintype ι] [Fintype δ] [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F]

/-- One group of products with a common multi-index of derivative orders.
The univariate piecewise-polynomial coefficients may differ by cell. -/
structure Block (ι E δ : Type) [Fintype ι] [Fintype δ] [AddCommGroup E] [Module ℝ E] where
  group : Group ι E
  order : δ → ℕ
  positive : order ≠ 0
  factor : ι → Fin group.p → δ → ℕ → ℝ
  higher : ∀ i a d j, order d < j → factor i a d j = 0
  scale : ι → ℝ
  nonzero : ∀ i, scale i ≠ 0
  leading : ∀ i a, ∏ d, factor i a d (order d) = scale i * group.W.row i a

namespace Block

def coeff (b : Block ι E δ) (x : E) (i : ι) (γ : δ → ℕ) :=
  ∑ a, b.group.D x a * ∏ d, b.factor i a d (γ d)

def total (l : List (Block ι E δ)) (x : E) (i : ι) (γ : δ → ℕ) :=
  (l.map (fun b => b.coeff x i γ)).sum

theorem top_coeff (b : Block ι E δ) (x : E) (i : ι) :
    b.coeff x i b.order = b.scale i * ⟪b.group.W.row i,b.group.D x⟫ := by
  simp only [coeff,b.leading,EuclideanSpace.inner_eq_star_dotProduct,dotProduct,
    Pi.star_apply,star_trivial,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem coeff_kernel (b : Block ι E δ) (x : E) (i : ι) (γ : δ → ℕ)
    (h : b.group.D x = 0) : b.coeff x i γ = 0 := by
  simp [coeff,h]

theorem coeff_higher (b : Block ι E δ) (x : E) (i : ι) (γ : δ → ℕ)
    (h : ∃ d, b.order d < γ d) : b.coeff x i γ = 0 := by
  obtain ⟨d,hd⟩ := h
  apply Finset.sum_eq_zero
  intro a _
  rw [Finset.prod_eq_zero (Finset.mem_univ d) (b.higher i a d _ hd),mul_zero]

theorem axis_of_degree {a b : δ → ℕ} (hne : a ≠ b)
    (h : ∑ d, b d ≤ ∑ d, a d) : ∃ d, b d < a d := by
  by_contra! ha
  obtain ⟨d,hd⟩ := Function.ne_iff.mp hne
  exact (not_lt.mpr h) (Finset.sum_lt_sum (fun i _ => ha i)
    ⟨d,Finset.mem_univ _,lt_of_le_of_ne (ha d) hd⟩)

theorem total_cons (b : Block ι E δ) (l : List (Block ι E δ)) (x : E) (i : ι) (γ : δ → ℕ) :
    total (b::l) x i γ = b.coeff x i γ + total l x i γ := by
  simp only [total,List.map_cons,List.sum_cons]

theorem recover (b : Block ι E δ) (l : List (Block ι E δ))
    (h : ∀ c ∈ l, b.order ≠ c.order ∧ ∑ d, c.order d ≤ ∑ d, b.order d)
    (x : E) (i : ι) (hz : total (b::l) x i b.order = 0) :
    ⟪b.group.W.row i,b.group.D x⟫ = 0 := by
  have ht : total l x i b.order = 0 := by
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp ha
    exact c.coeff_higher x i b.order (axis_of_degree (h c hc).1 (h c hc).2)
  rw [total_cons,ht,add_zero,top_coeff] at hz
  exact (mul_eq_zero.mp hz).resolve_left (b.nonzero i)

/-- The hypothesis hB is exactly the coefficient expansion on a child
whose nonconstant coefficient vector vanishes. No differentiation or
dimension bound is assumed. -/
theorem eliminates (B : ι → E →ₗ[ℝ] F) (l : List (Block ι E δ)) (K : Submodule ℝ E)
    (hs : l.Pairwise fun b c =>
      b.order ≠ c.order ∧ ∑ d, c.order d ≤ ∑ d, b.order d)
    (hD : ∀ x ∈ K, (∀ b ∈ l, b.group.D x = 0) → x = 0)
    (hB : ∀ x ∈ K, ∀ i, B i x = 0 → ∀ γ ≠ 0, total l x i γ = 0) :
    Eliminates B (l.map Block.group) K := by
  induction l generalizing K with
  | nil =>
    change K = ⊥
    exact eq_bot_iff.mpr fun x hx => hD x hx (by simp)
  | cons b l ih =>
    obtain ⟨hs,hl⟩ := List.pairwise_cons.mp hs
    rw [List.map_cons,Eliminates]
    refine ⟨fun x hx i hi => b.recover l hs x i (hB _ hx i hi _ b.positive),
      ih _ hl ?_ ?_⟩
    · rintro x ⟨hx,hb⟩ hh
      apply hD x hx
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hb
      · exact hh c hc
    · rintro x ⟨hx,hb⟩ i hi γ hγ
      have he := hB x hx i hi γ hγ
      rw [total_cons,b.coeff_kernel _ _ _ hb,zero_add] at he
      exact he

theorem test (b : Block ι E δ) (B : ι → E →ₗ[ℝ] F)
    (hB : ∀ x i, B i x = 0 → ∀ γ ≠ 0, b.coeff x i γ = 0)
    (x : E) (i : ι) (hi : B i x = 0) : ⟪b.group.W.row i,b.group.D x⟫ = 0 := by
  have h := hB x i hi _ b.positive
  rw [top_coeff] at h
  exact (mul_eq_zero.mp h).resolve_left (b.nonzero i)

end Block
end
end AHT.Common.Pairing
