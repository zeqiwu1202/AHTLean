import AHT.Applications.Symmetry.Levels

/-! Nestedness concerns spans. When an interaction sum leaves the
list its decomposition is already in the new list. -/
open Finset AHT.Common AHT.Common.Spline
noncomputable section
namespace AHT.Applications.Symmetry
variable {p v L t : ℕ} {C G : Type} [Fintype C] [DecidableEq C]
    [Fintype G] [DecidableEq G]
open Submodule
variable {g : C → G} {r : G} {S T : Finset (Multi p v C)} {K : ℕ}

def sieve (p v : ℕ) (g : C → G) (L : ℕ) : Submodule ℝ (Data p v C → ℝ) :=
  span ℝ (averaged '' (level p v g L : Set (Finset (Multi p v C))))

theorem generator (hS : S ∈ level p v g L) : averaged S ∈ sieve p v g L :=
  subset_span ⟨_,hS,rfl⟩

theorem redundant (h : Eligible g r v t) (ht : t < (L+1)/2) (p : ℕ) :
    averaged (combined p v g r t) ∈ sieve p v g L := by
  rw [decomposition h p]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro m hm
  exact generator (mem_union_left _ ((replacement h hm).mpr (by omega)))

theorem nested (g : C → G) (p v : ℕ) (hLK : L ≤ K) :
    sieve p v g L ≤ sieve p v g K := by
  apply span_le.mpr
  rintro _ ⟨S,hS,rfl⟩
  rcases mem_level.mp hS with ⟨k,h,rfl⟩|⟨r,t,h,rfl⟩
  · exact generator (mem_level.mpr (.inl ⟨k,accepted_mono h hLK,rfl⟩))
  by_cases ht : K ≤ 2*t
  · exact generator (mem_level.mpr (.inr ⟨r,t,persist h hLK ht,rfl⟩))
  exact redundant h.1 (by omega) _

theorem invariant {f : Data p v C → ℝ} (hf : f ∈ sieve p v g L) : Invariant g f := by
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨S,hS,rfl⟩ := hy
    exact averaged_invariant (stable_level hS)
  | zero => exact fun _ _ _ => rfl
  | add x y _ _ hx hy =>
    intro σ hσ z
    rw [Pi.add_apply,Pi.add_apply,hx σ hσ,hy σ hσ]
  | smul a x _ hx =>
    intro σ hσ z
    rw [Pi.smul_apply,Pi.smul_apply,hx σ hσ]

omit [Fintype G] [DecidableEq G] in
theorem ordinary_eq {k : Multi p v C} (h : S ∈ ordinary p v g L) (hk : k ∈ S) :
    S = orbit g k ∧ accepted L k := by
  obtain ⟨l,hl,rfl⟩ := mem_ordinary.mp h
  refine ⟨(orbit_eq hk).symm,?_⟩
  obtain ⟨σ,_,rfl⟩ := mem_orbit.mp hk
  exact accepted_move _ hl

theorem separate {k : Multi p v C} (h : S ∈ ordinary p v g L) (hk : k ∈ S)
    (h' : T ∈ extras p v g L) (hk' : k ∈ T) : False := by
  obtain ⟨r,t,he,rfl⟩ := mem_extras.mp h'
  obtain ⟨m,hm,s,hs,rfl⟩ := mem_combined.mp hk'
  have hh := (interaction_time hs he.1.1 (BRS.mem_exact.mpr hm)).mp (ordinary_eq h hk).2
  have := he.2.1
  omega

theorem level_disjoint (hS : S ∈ level p v g L) (hT : T ∈ level p v g L)
    (hne : S ≠ T) : Disjoint S T := by
  apply disjoint_left.mpr
  intro k hk hk'
  rcases mem_union.mp hS with hs|hs <;> rcases mem_union.mp hT with ht|ht
  · exact hne ((ordinary_eq hs hk).1.trans (ordinary_eq ht hk').1.symm)
  · exact separate hs hk ht hk'
  · exact separate ht hk' hs hk
  obtain ⟨r,t,he,rfl⟩ := mem_extras.mp hs
  obtain ⟨r',t',he',rfl⟩ := mem_extras.mp ht
  obtain ⟨rfl,rfl⟩ := combined_unique he.1.1 he'.1.1 hk hk'
  exact hne rfl

end AHT.Applications.Symmetry
