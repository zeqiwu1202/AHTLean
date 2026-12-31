import AHT.Size.Moments

/-! # Grouping four-edge products by their vertex sets -/

open Finset MeasureTheory
noncomputable section
namespace AHT.Size.Graph

abbrev Edge (α : Type*) := α × α
abbrev Quad (α : Type*) := Edge α × Edge α × Edge α × Edge α

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

def edges (s : Finset α) := (s ×ˢ s).filter fun e => e.1 < e.2

def quads (s : Finset α) := edges s ×ˢ edges s ×ˢ edges s ×ˢ edges s

def vertices (q : Quad α) : List α :=
  [q.1.1, q.1.2, q.2.1.1, q.2.1.2, q.2.2.1.1, q.2.2.1.2, q.2.2.2.1, q.2.2.2.2]

def support (q : Quad α) := (vertices q).toFinset

def survive (s : Finset α) := (quads s).filter fun q => ∀ v ∈ s, 2 ≤ (vertices q).count v

abbrev repeated (q : Quad α) := q.1 = q.2.1 ∨ q.1 = q.2.2.1 ∨ q.1 = q.2.2.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem four_count :
    ((survive (univ : Finset (Fin 4))).filter repeated).card = 18 ∧
    ((survive (univ : Finset (Fin 4))).filter fun q => ¬repeated q).card = 72 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem three_count : (survive (univ : Finset (Fin 3))).card = 54 := by decide +kernel

theorem two_count : (survive (univ : Finset (Fin 2))).card = 1 := by decide +kernel


def edgeMap (f : α ↪o β) : Edge α ↪ Edge β := f.toEmbedding.prodMap f.toEmbedding

def quadMap (f : α ↪o β) : Quad α ↪ Quad β :=
  (edgeMap f).prodMap ((edgeMap f).prodMap ((edgeMap f).prodMap (edgeMap f)))

theorem edges_map (s : Finset α) (f : α ↪o β) :
    edges (s.map f.toEmbedding) = (edges s).map (edgeMap f) := by
  rw [edges, ← prodMap_map_product, filter_map]
  congr 1
  apply filter_congr
  intro e _
  exact f.lt_iff_lt

theorem survive_map (s : Finset α) (f : α ↪o β) :
    survive (s.map f.toEmbedding) = (survive s).map (quadMap f) := by
  have he : quads (s.map f.toEmbedding) = (quads s).map (quadMap f) := by
    simp only [quads, edges_map, ← prodMap_map_product, quadMap]
  rw [survive, he, filter_map]
  congr 1
  apply filter_congr
  intro q _
  change (∀ v ∈ s.map f.toEmbedding, 2 ≤ (vertices (quadMap f q)).count v) ↔ _
  rw [forall_mem_map, show vertices (quadMap f q) = (vertices q).map f.toEmbedding by rfl]
  simp only [List.count_map_of_injective _ _ f.toEmbedding.injective]

theorem repeated_map (f : α ↪o β) (q : Quad α) :
    repeated (quadMap f q) ↔ repeated q := by
  change (edgeMap f q.1 = edgeMap f q.2.1 ∨ edgeMap f q.1 = edgeMap f q.2.2.1 ∨
    edgeMap f q.1 = edgeMap f q.2.2.2) ↔ _
  simp only [(edgeMap f).injective.eq_iff, repeated]

theorem four_vertices {s : Finset α} (hs : s.card = 4) :
    ((survive s).filter repeated).card = 18 ∧
      ((survive s).filter fun q => ¬repeated q).card = 72 := by
  let f := s.orderEmbOfFin hs
  have h : survive s = (survive (univ : Finset (Fin 4))).map (quadMap f) := by
    rw [← survive_map, map_orderEmbOfFin_univ]
  rw [h, filter_map, filter_map, card_map, card_map]
  simpa only [Function.comp_def, repeated_map] using four_count

theorem three_vertices {s : Finset α} (hs : s.card = 3) : (survive s).card = 54 := by
  have h := survive_map univ (s.orderEmbOfFin hs)
  rw [map_orderEmbOfFin_univ] at h
  rw [h, card_map]
  exact three_count

theorem two_vertices {s : Finset α} (hs : s.card = 2) : (survive s).card = 1 := by
  have h := survive_map univ (s.orderEmbOfFin hs)
  rw [map_orderEmbOfFin_univ] at h
  rw [h, card_map]
  exact two_count

abbrev ordered (q : Quad α) := q.1.1 < q.1.2 ∧ q.2.1.1 < q.2.1.2 ∧
  q.2.2.1.1 < q.2.2.1.2 ∧ q.2.2.2.1 < q.2.2.2.2

theorem mem_quads {q : Quad α} {s : Finset α} :
    q ∈ quads s ↔ ordered q ∧ support q ⊆ s := by
  simp only [quads, edges, mem_product, mem_filter, support, vertices, List.toFinset_cons,
    List.toFinset_nil, insert_subset_iff, empty_subset, and_true, ordered]
  tauto

theorem support_eq {q : Quad α} {s : Finset α} (h : q ∈ survive s) : support q = s := by
  obtain ⟨hq, hd⟩ := mem_filter.mp h
  apply Subset.antisymm (mem_quads.mp hq).2
  intro v hv
  exact List.mem_toFinset.mpr (List.count_pos_iff.mp (by have := hd v hv; omega))

theorem bounds {q : Quad α} {s : Finset α} (h : q ∈ survive s) :
    2 ≤ s.card ∧ s.card ≤ 4 := by
  obtain ⟨hq, hd⟩ := mem_filter.mp h
  have hs := support_eq h
  have h1 : ({q.1.1, q.1.2} : Finset α) ⊆ s := by
    rw [← hs]
    simp [support, vertices, insert_subset_iff]
  have h2 := card_le_card h1
  rw [card_pair (mem_quads.mp hq).1.1.ne] at h2
  have he : (∑ v ∈ s, (vertices q).count v) = 8 := by
    rw [← hs, support, List.sum_toFinset_count_eq_length]
    rfl
  have hl := sum_le_sum (s := s) (fun v hv => hd v hv)
  rw [sum_const, smul_eq_mul, he] at hl
  omega

/-- A product with a leaf has expectation zero for a centered independent
sample. All surviving terms can then be indexed by the exact vertex set. -/
theorem group_by_support (s : Finset α) (F : Quad α → ℝ)
    (hz : ∀ q ∈ quads s, ∀ v, (vertices q).count v = 1 → F q = 0) :
    (∑ q ∈ quads s, F q) = ∑ j ∈ ({2,3,4} : Finset ℕ),
      ∑ t ∈ powersetCard j s, ∑ q ∈ survive t, F q := by
  have hm : ∀ q ∈ quads s, support q ∈ s.powerset :=
    fun _ h => mem_powerset.mpr (mem_quads.mp h).2
  have he (t : Finset α) (ht : t ∈ s.powerset) :
      (∑ q ∈ quads s with support q = t, F q) = ∑ q ∈ survive t, F q := by
    symm
    refine sum_subset ?_ ?_
    · intro q hq
      have ho := (mem_quads.mp (mem_filter.mp hq).1).1
      exact mem_filter.mpr ⟨mem_quads.mpr ⟨ho, (support_eq hq).subset.trans
        (mem_powerset.mp ht)⟩, support_eq hq⟩
    · intro q hq hn
      obtain ⟨hv, hs⟩ := mem_filter.mp hq
      have hu : q ∈ quads t := mem_quads.mpr ⟨(mem_quads.mp hv).1, hs.subset⟩
      by_contra hf
      apply hn
      refine mem_filter.mpr ⟨hu, ?_⟩
      intro v hvt
      have hpos := List.count_pos_iff.mpr (List.mem_toFinset.mp
        (show v ∈ support q by rw [hs]; exact hvt))
      have hn' : (vertices q).count v ≠ 1 := fun h => hf (hz q hv v h)
      omega
  rw [← sum_fiberwise_of_maps_to hm F, sum_congr rfl he, sum_powerset]
  let f (j : ℕ) := ∑ t ∈ powersetCard j s, ∑ q ∈ survive t, F q
  have h0 (j : ℕ) (hj : j ∉ ({2,3,4} : Finset ℕ) ∨ s.card < j) : f j = 0 := by
    apply sum_eq_zero
    intro t ht
    obtain ⟨hts, hcard⟩ := mem_powersetCard.mp ht
    apply sum_eq_zero
    intro q hq
    have ⟨h2, h4⟩ := bounds hq
    have hle := card_le_card hts
    simp at hj
    omega
  let U := range (s.card + 1) ∪ ({2,3,4} : Finset ℕ)
  calc
    _ = ∑ j ∈ U, f j := sum_subset subset_union_left (fun j _ hj => h0 j
      (Or.inr (by simp at hj; omega)))
    _ = _ := (sum_subset subset_union_right (fun j _ hj => h0 j (Or.inl hj))).symm

end AHT.Size.Graph
