import AHT.Size.Leaf

/-! # Classifying the surviving graph products by relabeling their vertices -/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size.Graph

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

def link (a b : α) : Edge α := (min a b, max a b)

def links (q : Quad α) := [q.1, q.2.1, q.2.2.1, q.2.2.2]

def shape4 (r : Prop) [Decidable r] (a b c d : α) :=
  if r then [link a b, link a b, link c d, link c d]
  else [link a b, link b c, link c d, link d a]

def shape3 (r : Bool) (a b c : α) :=
  [link a b, link a b, link a c, if r then link a c else link b c]

def shape2 (a b : α) := [link a b, link a b, link a b, link a b]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem classify4 : ∀ q ∈ survive (univ : Finset (Fin 4)),
    ∃ a b c d : Fin 4, [a,b,c,d].Nodup ∧
      (links q).Perm (shape4 (repeated q) a b c d) := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem classify3 : ∀ q ∈ survive (univ : Finset (Fin 3)),
    ∃ (a b c : Fin 3) (r : Bool), [a,b,c].Nodup ∧ (links q).Perm (shape3 r a b c) := by
  decide +kernel

theorem classify2 : ∀ q ∈ survive (univ : Finset (Fin 2)),
    ∃ a b : Fin 2, a ≠ b ∧ (links q).Perm (shape2 a b) := by
  decide +kernel

theorem map_link (f : α ↪o β) (a b : α) : edgeMap f (link a b) = link (f a) (f b) := by
  change (f (min a b), f (max a b)) = (min (f a) (f b), max (f a) (f b))
  rw [f.monotone.map_min, f.monotone.map_max]

theorem relabel {s : Finset α} {q : Quad α} {m : ℕ} (hs : s.card = m)
    (hq : q ∈ survive s) : ∃ p ∈ survive (univ : Finset (Fin m)),
      quadMap (s.orderEmbOfFin hs) p = q := by
  apply mem_map.mp
  rw [← survive_map, map_orderEmbOfFin_univ]
  exact hq

theorem shape_four {s : Finset α} {q : Quad α} (hs : s.card = 4) (hq : q ∈ survive s) :
    ∃ a b c d : α, [a,b,c,d].Nodup ∧ (links q).Perm (shape4 (repeated q) a b c d) := by
  obtain ⟨p, hp, rfl⟩ := relabel hs hq
  obtain ⟨a,b,c,d,hN,hL⟩ := classify4 p hp
  let f := s.orderEmbOfFin hs
  refine ⟨f a, f b, f c, f d, hN.map f.injective, ?_⟩
  change ((links p).map (edgeMap f)).Perm (shape4 (repeated (quadMap f p)) _ _ _ _)
  have hu := hL.map (edgeMap f)
  simpa only [shape4, repeated_map, apply_ite (List.map _), List.map_cons, List.map_nil,
    map_link] using hu

theorem shape_three {s : Finset α} {q : Quad α} (hs : s.card = 3) (hq : q ∈ survive s) :
    ∃ (a b c : α) (r : Bool), [a,b,c].Nodup ∧ (links q).Perm (shape3 r a b c) := by
  obtain ⟨p, hp, rfl⟩ := relabel hs hq
  obtain ⟨a,b,c,r,hN,hL⟩ := classify3 p hp
  let f := s.orderEmbOfFin hs
  refine ⟨f a, f b, f c, r, hN.map f.injective, ?_⟩
  change ((links p).map (edgeMap f)).Perm (shape3 r _ _ _)
  have hu := hL.map (edgeMap f)
  cases r <;> simpa [shape3, map_link] using hu

theorem shape_two {s : Finset α} {q : Quad α} (hs : s.card = 2) (hq : q ∈ survive s) :
    ∃ a b : α, a ≠ b ∧ (links q).Perm (shape2 a b) := by
  obtain ⟨p, hp, rfl⟩ := relabel hs hq
  obtain ⟨a,b,hN,hL⟩ := classify2 p hp
  let f := s.orderEmbOfFin hs
  refine ⟨f a, f b, f.injective.ne hN, ?_⟩
  change ((links p).map (edgeMap f)).Perm (shape2 _ _)
  simpa only [shape2, List.map_cons, List.map_nil, map_link] using hL.map (edgeMap f)

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem dot_link (x : Fin n → V) (a b : Fin n) : dot x (link a b) = ⟪x a,x b⟫ := by
  rcases le_total a b with h|h
  · rw [link, min_eq_left h, max_eq_right h]
    rfl
  · rw [link, min_eq_right h, max_eq_left h, real_inner_comm]
    rfl

theorem perm_monomial (x : Fin n → V) {q : Quad (Fin n)} {l : List (Edge (Fin n))}
    (h : (links q).Perm l) : monomial q x = (l.map (dot x)).prod := by
  rw [← (h.map (dot x)).prod_eq]
  simp [links, monomial]

end AHT.Size.Graph
