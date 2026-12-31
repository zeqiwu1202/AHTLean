import AHT.Common.Pairing.CubeForms

/-! # Paired child paths and grafting disjoint subtrees -/

namespace AHT.Common.Pairing
noncomputable section
namespace Tree

variable {ι K A : Type}

def partner (t : PermTree ι) : List ι → List ι
  | [] => []
  | i::p => t [] i :: partner (child t i) p

theorem partner_length (t : PermTree ι) (p : List ι) : (partner t p).length = p.length := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih => rw [partner,List.length_cons,List.length_cons,ih]

theorem partner_injective (t : PermTree ι) : Function.Injective (partner t) := by
  intro p q hp
  induction p generalizing q t with
  | nil => cases q with
    | nil => rfl
    | cons => contradiction
  | cons i p ih =>
    cases q with
    | nil => contradiction
    | cons j q =>
      rw [partner,partner,List.cons.injEq] at hp
      obtain rfl := (t []).injective hp.1
      exact congrArg (List.cons i) (ih (child t i) hp.2)

theorem partner_agree {s : ℕ} {t u : PermTree ι} (h : Agree s t u)
    {p : List ι} (hp : p.length = s) : partner t p = partner u p := by
  subst s
  induction p generalizing t u with
  | nil => rfl
  | cons i p ih =>
    rw [List.length_cons,Agree.step] at h
    rw [partner,partner,h.1,ih (h.2 i)]

variable [DecidableEq ι]

theorem atPath_replace (t y : Tree ι A) (p : List ι) :
    atPath (replace p t y) p = y := by
  induction p generalizing t with
  | nil => rfl
  | cons i p ih =>
    change atPath (child (replace (i::p) t y) i) p = _
    rw [replace,child_node,Function.update_self,ih]

theorem atPath_other (t y : Tree ι A) {p q : List ι}
    (hl : p.length = q.length) (h : p ≠ q) :
    atPath (replace p t y) q = atPath t q := by
  induction p generalizing q t with
  | nil => cases q <;> simp_all
  | cons i p ih =>
    cases q with
    | nil => simp at hl
    | cons j q =>
      change atPath (child (replace (i::p) t y) j) q = atPath (child t j) q
      rw [replace,child_node]
      by_cases hij : j = i
      · subst j
        rw [Function.update_self]
        exact ih _ (Nat.succ.inj hl) (fun he => h (congrArg _ he))
      · rw [Function.update_of_ne hij]

variable {s : ℕ} (path : K → List ι) (hp : ∀ i, (path i).length = s)
    (x : K → Tree ι A) (t : Tree ι A)

include hp in
theorem graft_agree (l : List K) : Agree s t (graft path l x t) := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro p h
    exact (ih p h).trans (agree_replace (path i) _ _ p (by rw [hp]; exact h))

include hp in
theorem graft_untouched (hpath : Function.Injective path) (l : List K)
    {i : K} (hi : i ∉ l) : atPath (graft path l x t) (path i) = atPath t (path i) := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.mem_cons,not_or] at hi
    rw [graft,atPath_other _ _ ((hp j).trans (hp i).symm) (hpath.ne (Ne.symm hi.1)),ih hi.2]

end Tree
end
end AHT.Common.Pairing
