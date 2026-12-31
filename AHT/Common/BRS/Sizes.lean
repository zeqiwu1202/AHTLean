import AHT.Common.BRS.Ratio
import AHT.Common.BRS.Singular

/-! A common subdivision depth gives both matrix aspect ratios and bounds
all four local index sets inside fixed finite boxes. -/
noncomputable section
open Finset
namespace AHT.Common.BRS
variable {κ d q t : ℕ}

namespace Order
variable (o : Order κ d)

theorem finite_window [NeZero d] {n C : ℕ} (hn : 0 < n) (hb : n ≤ C * (2^q)^d) :
    o.localFree q n ⊆ box d (κ+2*(d*C)+1) ∧
    o.localTest q n ⊆ box d (κ+2*(d*C)+1) := by
  have ht : o.cutoff n ≤ d*(C*2^q) := by
    by_contra! h
    have hu := (card_le_card (tensor (κ := κ) h)).trans_lt (o.count hn).1
    rw [card_box] at hu
    have hl : C ≤ C^d := Nat.le_self_pow (NeZero.ne d) _
    apply hu.not_ge
    apply hb.trans
    apply (Nat.mul_le_mul_right _ hl).trans
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (Nat.le_succ _) _
  have sub {t : ℕ} (h : t ≤ o.cutoff n) : free κ d q t ⊆ box d (κ+2*(d*C)+1) := by
    have hl : t/2^q ≤ d*C := by
      apply (Nat.div_le_div_right (h.trans ht)).trans
      rw [← mul_assoc,Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]
    intro x hx
    rw [mem_box]
    intro i
    have he := mem_box.mp (mem_filter.mp hx).1 i
    omega
  exact ⟨sub le_rfl,(filter_subset _ _).trans (sub (Nat.sub_le _ _))⟩

end Order

theorem subdivision {B M J : ℕ} (hB : 1 < B) (hM : 0 < M) (hJ : M ≤ J) :
    ∃ l : ℕ, M*B^l ≤ J ∧ J < (B*M)*B^l := by
  let l := Nat.log B (J/M)
  have hp : 0 < J/M := Nat.div_pos hJ hM
  have hl : B^l ≤ J/M := Nat.pow_log_le_self _ hp.ne'
  have hu : J/M < B^(l+1) := Nat.lt_pow_succ_log_self hB _
  refine ⟨l,?_,?_⟩
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hM).mp hl
  · rw [Nat.div_lt_iff_lt_mul hM,pow_succ] at hu
    exact hu.trans_eq (by ac_rfl)

theorem compare {a b j g : ℕ} (hg : 0 < g)
    (h : 10*a*g ≤ 21*j) (h' : 47*(10*j) ≤ 100*b*g) : 2*a ≤ b := by
  apply Nat.le_of_mul_le_mul_right _ hg
  rw [mul_assoc] at h h' ⊢
  omega

variable {k w : ℕ} [NeZero κ] [NeZero k] [NeZero d] [NeZero w]
    {B u v : ℕ}

def suitable (X : Order κ d) (W : Order k w) (J l u v M B : ℕ) :=
    2*#(X.localFree (u*l) J) ≤ #(W.localTest (v*l) (10*J)) ∧
    2*#(W.localFree (v*l) (retained J)) ≤ #(X.localTest (u*l) J) ∧
    X.localFree (u*l) J ⊆ box d (κ+2*(d*(10*(B*M)))+1) ∧
    X.localTest (u*l) J ⊆ box d (κ+2*(d*(10*(B*M)))+1) ∧
    W.localFree (v*l) (retained J) ⊆ box w (k+2*(w*(10*(B*M)))+1) ∧
    W.localTest (v*l) (10*J) ⊆ box w (k+2*(w*(10*(B*M)))+1)

theorem local_sizes (κ k : ℕ) [NeZero κ] [NeZero k] (hB : 1 < B)
    (hx : 2^(u*d) = B) (hw : 2^(v*w) = B) :
    ∃ M : ℕ, 10 ≤ M ∧ ∀ (X : Order κ d) (W : Order k w), ∀ J ≥ M,
      ∃ l : ℕ, M*B^l ≤ J ∧ J < (B*M)*B^l ∧ suitable X W J l u v M B := by
  obtain ⟨a,ha⟩ := Order.local_ratio κ d
  obtain ⟨b,hb⟩ := Order.local_ratio k w
  let M := 10*(a+b+1)
  have hM : 10 ≤ M := by unfold M; omega
  refine ⟨M,hM,fun X W J hJ => ?_⟩
  obtain ⟨l,hl,hu⟩ := subdivision hB (by omega : 0 < M) hJ
  have hg : 0 < B^l := Nat.pow_pos (by omega)
  have hx' : (2^(u*l))^d = B^l := by
    rw [← hx,← pow_mul,← pow_mul,Nat.mul_right_comm]
  have hw' : (2^(v*l))^w = B^l := by
    rw [← hw,← pow_mul,← pow_mul,Nat.mul_right_comm]
  have hret : 10*retained J ≤ J := by unfold retained; omega
  have hm : 10*(a*B^l+b*B^l+B^l) ≤ J := by
    simpa only [M,mul_assoc,add_mul,one_mul] using hl
  have he : a*(2^(u*l))^d < J := by rw [hx']; omega
  have hr : b*(2^(v*l))^w < retained J := by rw [hw']; unfold retained; omega
  obtain ⟨hf,ht⟩ := ha X (u*l) J he
  have h₁ := (hb W (v*l) (retained J) hr).1
  have h₂ := (hb W (v*l) (10*J) (by omega)).2
  rw [hx'] at hf ht
  rw [hw'] at h₁ h₂
  have hX := X.finite_window (q := u*l) (n := J) (C := 10*(B*M)) (by omega)
    (by rw [hx',mul_assoc]; omega)
  have hW (n) (hp : 0 < n) (hn : n ≤ 10*J) := W.finite_window (q := v*l)
    (C := 10*(B*M)) hp (by rw [hw',mul_assoc]; omega)
  refine ⟨l,hl,hu,compare hg hf h₂,compare hg h₁ ((Nat.mul_le_mul_left 47 hret).trans ht),
    hX.1,hX.2,(hW _ ?_ (by omega)).1,(hW _ (by omega) le_rfl).2⟩
  unfold retained
  omega

end AHT.Common.BRS
