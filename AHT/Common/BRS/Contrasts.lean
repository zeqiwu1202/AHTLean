import AHT.Common.BRS.Frame

/-! A contrast of one weight is perpendicular to every lower complete level.
No assumption on the individual coefficients within its own weight is used. -/
noncomputable section
open Finset
namespace AHT.Common.BRS
variable {κ d q t : ℕ}
open Module Submodule
open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
open AHT.Common.Geometry

def exactLevel (κ d t : ℕ) := {x ∈ complete κ d t | total κ x = t}

@[simp] theorem mem_exact {x : Index d} : x ∈ exactLevel κ d t ↔ total κ x = t := by
  rw [exactLevel,mem_filter,mem_complete]
  exact ⟨And.right,fun h => ⟨h.le,h⟩⟩

structure Contrasts (D : Dictionary κ d H) (s : Levels) where
  φ : ℕ → H
  unit : ∀ i, ‖φ i‖ = 1
  pure : ∀ i, φ i ∈ D.space (exactLevel κ d (s.level κ d i))

namespace Contrasts
variable {D : Dictionary κ d H} {s : Levels} (z : Contrasts D s)

theorem increasing [NeZero d] : StrictMono (s.level κ d) := by
  intro i j hij
  unfold Levels.level band
  apply Nat.mul_lt_mul_of_pos_left _ (NeZero.pos _)
  exact Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide)
    (Nat.add_lt_add_right (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij s.pos) _) _)) _

theorem orth [NeZero d] : Orthonormal ℝ z.φ := by
  apply orthonormal_iff_ite.mpr
  intro i j
  split
  · subst j
    rw [real_inner_self_eq_norm_sq,z.unit,one_pow]
  · apply D.pair_zero _ (z.pure i) (z.pure j)
    exact Finset.disjoint_left.mpr fun _ hx hy => by
      have := (increasing (κ := κ) (d := d) (s := s)).injective
        ((mem_exact.mp hx).symm.trans (mem_exact.mp hy))
      contradiction

theorem complete_mem {x : H} {i : ℕ} (hx : x ∈ D.space (complete κ d t))
    (h : ⟪z.φ i,x⟫ ≠ 0) : s.level κ d i ≤ t := by
  by_contra! hh
  apply h
  exact D.pair_zero (Finset.disjoint_left.mpr fun _ ha hb =>
    hh.not_ge ((mem_exact.mp ha).symm.trans_le (mem_complete.mp hb))) (z.pure _) hx

theorem at_upper {n i : ℕ} {x : H} (hx : x ∈ D.upper n) (h : ⟪z.φ i,x⟫ ≠ 0) :
    z.φ i ∈ D.upper n :=
  D.mono (fun _ ha => mem_complete.mpr ((mem_exact.mp ha).trans_le (z.complete_mem hx h))) (z.pure i)

theorem at_lower {n i : ℕ} {x : H} (hx : x ∈ D.lower n) (h : ⟪z.φ i,x⟫ ≠ 0) :
    z.φ i ∈ D.lower n := by
  have hh : s.level κ d i < D.order.cutoff n := by
    by_contra! h'
    exact h (D.pair_zero (Finset.disjoint_left.mpr fun _ ha hb =>
      (mem_below.mp hb).not_ge (h'.trans_eq (mem_exact.mp ha).symm)) (z.pure _) hx)
  exact D.mono (fun _ ha => mem_below.mpr ((mem_exact.mp ha).trans_lt hh)) (z.pure i)

variable [NeZero d] {v : ℝ} (hv : 0 ≤ v)

def damp (z : Contrasts D s) (hv : 0 ≤ v) : Damping H where
  φ := z.φ
  orth := z.orth
  r i := decay v (s.volume d i)
  pos i := (decay_unit hv (Nat.pow_pos (by decide : 0 < 2))).1
  le i := (decay_unit hv (Nat.pow_pos (by decide : 0 < 2))).2

theorem slow {n : ℕ} (hn : 0 < n) (y : Coords n) (i : ℕ)
    (h : ⟪z.φ i,D.frame n y⟫ ≠ 0) : decay v n ≤ (z.damp hv).r i := by
  have hle : s.volume d i < n := D.order.scale_le hn (z.complete_mem (D.in_upper _ _) h)
  exact Real.rpow_le_rpow_of_nonpos (show (0:ℝ) < s.volume d i by unfold Levels.volume; positivity) (by exact_mod_cast hle.le) (neg_nonpos.mpr hv)

variable [CompleteSpace H]

theorem fixed {n : ℕ} (hn : 0 < n) (hs : n ≤ s.volume d 0) (y : Coords n) :
    (z.damp hv).op (D.frame n y) = D.frame n y := by
  apply Damping.fixed
  intro i
  by_contra h
  have hh : s.volume d i < n := D.order.scale_le hn (z.complete_mem (D.in_upper _ _) h)
  have he : s.volume d 0 ≤ s.volume d i := by
    apply Nat.pow_le_pow_right (by decide)
    apply Nat.mul_le_mul_right
    simp [Levels.depth]
  exact hh.not_ge (hs.trans he)

theorem fast {n : ℕ} (hn : 0 < n) :
    ∃ y : Coords n, ‖y‖ = 1 ∧
      ‖(z.damp hv).op (D.frame n y)‖ ≤ (s.cover κ d : ℝ)^v * decay v n := by
  rcases s.bracket κ d n with h|⟨i,hi,hl⟩
  · haveI : NeZero n := ⟨hn.ne'⟩
    obtain ⟨y,hy',_⟩ := AHT.Spectral.minStretch_attained (ContinuousLinearMap.id ℝ (Coords n))
    refine ⟨y,hy',((z.damp hv).norm_le _).trans ?_⟩
    rw [D.frame n |>.norm_map,hy']
    simpa [decay] using decay_compare hv hn (C := s.cover κ d) (m := 1) (by simpa using h)
  · apply witness
    refine ⟨i,?_,decay_compare hv hn hl⟩
    rw [D.range_frame]
    exact D.mono (fun _ hx => D.order.included hi (mem_complete.mpr (mem_exact.mp hx).le)) (z.pure i)

end Contrasts
end AHT.Common.BRS
