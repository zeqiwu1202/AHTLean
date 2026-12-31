import AHT.Common.Walsh.Profiles

/-! A finite index for the two local pairs at all dimensions. -/
noncomputable section
open Set MeasureTheory Submodule AHT.Common.Spline AHT.Common.BRS
namespace AHT.Common.Pairing.Walsh
variable {κ m j k q L d t : ℕ}
variable {θ w u v B n : ℕ}

structure Collection (O : BRS.Order κ d) (P : BRS.Order θ w) (u v : ℕ) where
  J : Type
  finite : Fintype J
  M : ℕ
  ten : 10 ≤ M
  s : ℕ
  X : J → Finset (BRS.Index d)
  W : J → Finset (BRS.Index w)
  Y : J → Finset (BRS.Index d)
  V : J → Finset (BRS.Index w)
  forward : ∀ j, 2*(X j).card ≤ (W j).card
  backward : ∀ j, 2*(V j).card ≤ (Y j).card
  source : ∀ j, ∃ q t, X j = free κ d q t
  target : ∀ j, ∃ q t, W j = test θ w q t
  dual : ∀ j, ∃ q t, Y j = test κ d q t
  instrument : ∀ j, ∃ q t, V j = free θ w q t
  fitsX : ∀ j, Fits κ (u*s) (X j)
  fitsW : ∀ j, Fits θ (v*s) (W j)
  fitsY : ∀ j, Fits κ (u*s) (Y j)
  fitsV : ∀ j, Fits θ (v*s) (V j)
  all : ∀ n ≥ M, ∃ l j, X j = O.localFree (u*l) n ∧ W j = P.localTest (v*l) (10*n) ∧
    Y j = O.localTest (u*l) n ∧ V j = P.localFree (v*l) (retained n)

variable [NeZero κ] [NeZero θ] [NeZero d] [NeZero w]
    (O : BRS.Order κ d) (P : BRS.Order θ w)

def collection (hB : 1 < B) (hx : 2^(u*d) = B) (hw : 2^(v*w) = B) :
    Collection O P u v := by
  classical
  have hu : 0 < u := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hx; omega
  have hv : 0 < v := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hw; omega
  let M := (local_sizes κ θ hB hx hw).choose
  have hM := (local_sizes κ θ hB hx hw).choose_spec
  let S := profiles O P u v M B
  let r := max (width κ d M B) (width θ w M B)
  have hf (j : S) : covered u v r j.val κ θ :=
    covers O P j.property (le_max_left _ _) (le_max_right _ _) hu hv
  refine {
    J := S
    finite := (profiles_finite O P u v M B).fintype
    M := M
    ten := hM.1
    s := r
    X := fun j => j.val.1
    W := fun j => j.val.2.1
    Y := fun j => j.val.2.2.1
    V := fun j => j.val.2.2.2
    forward := ?_
    backward := ?_
    source := ?_
    target := ?_
    dual := ?_
    instrument := ?_
    fitsX := fun j => (hf j).1
    fitsW := fun j => (hf j).2.1
    fitsY := fun j => (hf j).2.2.1
    fitsV := fun j => (hf j).2.2.2
    all := ?_ }
  · rintro ⟨_,n,l,h,rfl⟩
    exact h.1
  · rintro ⟨_,n,l,h,rfl⟩
    exact h.2.1
  · rintro ⟨_,n,l,_,rfl⟩
    exact ⟨u*l,O.cutoff n,rfl⟩
  · rintro ⟨_,n,l,_,rfl⟩
    exact ⟨v*l,P.cutoff (10*n)-1,rfl⟩
  · rintro ⟨_,n,l,_,rfl⟩
    exact ⟨u*l,O.cutoff n-1,rfl⟩
  · rintro ⟨_,n,l,_,rfl⟩
    exact ⟨v*l,P.cutoff (retained n),rfl⟩
  · intro n hn
    obtain ⟨l,_,_,hl⟩ := hM.2 O P n hn
    exact ⟨l,⟨_,n,l,hl,rfl⟩,rfl,rfl,rfl,rfl⟩

end AHT.Common.Pairing.Walsh
