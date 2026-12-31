import AHT.Common.Walsh.Restriction
import AHT.Common.BRS.Sizes

/-! The finitely many possible quadruples, without identifying the two
dimensions, polynomial degrees or the tie orders. -/
noncomputable section
open Set MeasureTheory Submodule AHT.Common.Spline AHT.Common.BRS
namespace AHT.Common.Pairing.Walsh
variable {κ m j k q L d t : ℕ}
variable {θ w u v B M n l s : ℕ}
    (O : BRS.Order κ d) (P : BRS.Order θ w)

theorem cutoff_positive (h : 1 < n) : 0 < O.cutoff n := by
  by_contra! hz
  have he := (O.count (by omega : 0 < n)).2.trans (complete_bounds _ _ _).2
  rw [Nat.eq_zero_of_le_zero hz] at he
  exact h.not_ge (by simpa using he)

abbrev Profile (d w : ℕ) := Finset (BRS.Index d) × Finset (BRS.Index w) ×
  Finset (BRS.Index d) × Finset (BRS.Index w)

def profile (u v n l : ℕ) : Profile d w :=
  (O.localFree (u*l) n,P.localTest (v*l) (10*n),
    O.localTest (u*l) n,P.localFree (v*l) (retained n))

def profiles (u v M B : ℕ) : Set (Profile d w) :=
  {y | ∃ n l, suitable O P n l u v M B ∧ profile O P u v n l = y}

def width (κ d M B : ℕ) := κ+2*(d*(10*(B*M)))+1

theorem profiles_finite (u v M B : ℕ) : (profiles O P u v M B).Finite := by
  let X := (BRS.box d (width κ d M B)).powerset
  let W := (BRS.box w (width θ w M B)).powerset
  apply ((X ×ˢ (W ×ˢ (X ×ˢ W))).finite_toSet).subset
  rintro y ⟨n,l,⟨_,_,hx,ht,hw,hg⟩,rfl⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr hx,Finset.mem_product.mpr
    ⟨Finset.mem_powerset.mpr hg,Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr ht,Finset.mem_powerset.mpr hw⟩⟩⟩

theorem box_fits {N : ℕ} {U : Finset (BRS.Index d)} (h : U ⊆ BRS.box d N)
    (hs : N ≤ s) (hu : 0 < u) : Fits κ (u*s) U := by
  intro x hx a
  have hm : s ≤ u*s := Nat.le_mul_of_pos_left s hu
  exact (Nat.sub_le _ _).trans_lt (((mem_box.mp (h hx) a).trans_le
    (hs.trans hm)).trans Nat.lt_two_pow_self)

def covered (u v s : ℕ) (p : Profile d w) (κ θ : ℕ) :=
  Fits κ (u*s) p.1 ∧ Fits θ (v*s) p.2.1 ∧ Fits κ (u*s) p.2.2.1 ∧ Fits θ (v*s) p.2.2.2

theorem covers {p : Profile d w} (hp : p ∈ profiles O P u v M B)
    (hs : width κ d M B ≤ s) (ht : width θ w M B ≤ s) (hu : 0 < u) (hv : 0 < v) :
    covered u v s p κ θ := by
  obtain ⟨n,l,⟨_,_,hx,ha,hw,hb⟩,rfl⟩ := hp
  exact ⟨box_fits hx hs hu,box_fits hb ht hv,box_fits ha hs hu,box_fits hw ht hv⟩

end AHT.Common.Pairing.Walsh
