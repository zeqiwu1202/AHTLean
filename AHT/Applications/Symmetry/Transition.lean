import AHT.Applications.Symmetry.Choice

/-! There are exactly N_t distinct orbit functions at the transition.
No independence assumption on the observed sample is used. -/
open Finset AHT.Common AHT.Common.Spline
noncomputable section
namespace AHT.Applications.Symmetry
variable {p v L t : ℕ} {C G : Type} [Fintype C] [DecidableEq C]
    [Fintype G] [DecidableEq G]
variable {g : C → G} {r : G} {k : Multi p v C}

omit [Fintype G] [DecidableEq G] in
theorem at_weight (hl : 1 ≤ L) (hw : weight k = L) (hk : ¬ oneGood k) :
    orbit g k ∉ ordinary p v g L ∧ orbit g k ∈ ordinary p v g (L+1) := by
  rw [ordinary_orbit,ordinary_orbit]
  exact ⟨fun h => by have := h.2 hk; omega,⟨by omega,fun _ => by omega⟩⟩

theorem transition (p : ℕ) (h : included g r v t L) :
    (∀ K, L ≤ K → K ≤ 2*t → combined p v g r t ∈ extras p v g K) ∧
    (∀ K, 2*t < K → combined p v g r t ∉ extras p v g K) ∧
    (∀ K, 2*t < K → ∀ m ∈ shell v t, pairSet p g r m ∈ ordinary p v g K) := by
  refine ⟨fun _ hl hk => mem_extras.mpr ⟨_,_,persist h hl hk,rfl⟩,?_,
    fun _ hk _ hm => (replacement h.1 hm).mpr hk⟩
  intro K hk hc
  obtain ⟨r',t',he,heq⟩ := mem_extras.mp hc
  obtain ⟨k,hk'⟩ := combined_ne p h.1
  have hm : k ∈ combined p v g r' t' := heq.symm ▸ hk'
  obtain ⟨_,rfl⟩ := combined_unique h.1.1 he.1.1 hk' hm
  have := he.2.1
  omega

open scoped Classical in
theorem exact_count (p : ℕ) (h : Eligible g r v t) :
    #((shell v t).image (fun m => averaged (pairSet p g r m))) = count v t := by
  classical
  rw [count,card_image_of_injOn]
  intro m hm n hn he
  have h₁ : pairSet p g r m ∈ level p v g (2*t+1) :=
    mem_union_left _ ((replacement h hm).mpr le_rfl)
  have h₂ : pairSet p g r n ∈ level p v g (2*t+1) :=
    mem_union_left _ ((replacement h hn).mpr le_rfl)
  have h₃ : (⟨_,h₁⟩ : level p v g (2*t+1)) = ⟨_,h₂⟩ :=
    (independent p v g (2*t+1)).injective he
  have heq : pairSet p g r m = pairSet p g r n := congrArg Subtype.val h₃
  obtain ⟨s,hs⟩ := h.pair
  have ht : fill p s m ∈ pairSet p g r n := by
    rw [← heq]
    exact mem_image_of_mem _ hs
  obtain ⟨u,hu,hu'⟩ := mem_image.mp ht
  exact (recover hs hu (by rw [BRS.mem_exact.mp hm]; exact h.1)
    (by rw [BRS.mem_exact.mp hn]; exact h.1) hu'.symm).2.1

end AHT.Applications.Symmetry
