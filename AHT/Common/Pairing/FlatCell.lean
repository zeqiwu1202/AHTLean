import AHT.Common.Pairing.Cells

/-! # Collapse a depth-s path to its ordinary Cartesian grid index -/

namespace AHT.Common.Pairing.Grid
noncomputable section

open Set AHT.Common.Support AHT.LowerBound.Bump Tree

variable {d q u s : ℕ} {ι : Type} (e : ι ≃ (Fin d → Fin q))

def position : List ι → Fin d → ℕ
  | [],_ => 0
  | i::p,a => (e i a).val * q^p.length + position p a

theorem position_lt (p : List ι) (a : Fin d) : position e p a < q^p.length := by
  induction p with
  | nil => simp [position]
  | cons i p ih =>
    rw [position,List.length_cons,pow_succ']
    calc
      _ < (e i a).val * q^p.length + q^p.length := Nat.add_lt_add_left ih _
      _ = ((e i a).val+1) * q^p.length := by rw [Nat.succ_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (e i a).isLt

variable (hq : 1 < q)

include hq in
theorem cell_coord (p : List ι) (a : Fin d) (x : Point d) :
    inCell e p x a = ((position e p a:ℝ)+x a)/(q:ℝ)^p.length := by
  induction p with
  | nil => simp [inCell,position]
  | cons i p ih =>
    rw [inCell,Function.comp_apply,rescale,ih,position,List.length_cons,pow_succ]
    push_cast
    field_simp
    rw [add_assoc]

include hq in
theorem cell_injective {x : Point d} (hx : x ∈ (Box.unit d).region)
    {p v : List ι} (hl : p.length = v.length) (he : inCell e p x = inCell e v x) : p = v := by
  induction p generalizing v with
  | nil => exact (List.eq_nil_of_length_eq_zero hl.symm).symm
  | cons i p ih =>
    cases v with
    | nil => simp at hl
    | cons j v =>
      have h := congrArg (split e hq) he
      change split e hq (join e (i,inCell e p x)) = split e hq (join e (j,inCell e v x)) at h
      rw [split_join e hq i (inCell_open e hq p hx),split_join e hq j (inCell_open e hq v hx),
        Prod.mk.injEq] at h
      exact congrArg₂ List.cons h.1 (ih (Nat.succ.inj hl) h.2)

variable (g : ι ≃ (Fin d → Fin (2^u)))

def number (p : Fin s → ι) (a : Fin d) : Fin (2^(u*s)) :=
  ⟨position g (List.ofFn p) a,by
    simpa only [List.length_ofFn,← pow_mul] using position_lt g (List.ofFn p) a⟩

theorem number_coord (hu : 1 < 2^u) (p : Fin s → ι) (a : Fin d) (x : Point d) :
    inCell g (List.ofFn p) x a = (((number g p a).val:ℝ)+x a)/(2:ℝ)^(u*s) := by
  rw [cell_coord g hu,List.length_ofFn,Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  rfl

def numbering [Fintype ι] (hu : 1 < 2^u) (s : ℕ) :
    (Fin s → ι) ≃ (Fin d → Fin (2^(u*s))) := by
  refine Equiv.ofBijective (number g) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)
  · intro p v he
    apply List.ofFn_injective
    have hx : (fun _ : Fin d => (1:ℝ)/2) ∈ (Box.unit d).region :=
      fun _ _ => (show (1:ℝ)/2 ∈ Ioo (0:ℝ) 1 by constructor <;> norm_num)
    apply cell_injective g hu hx (by simp)
    funext a
    rw [number_coord g hu,number_coord g hu,he]
  · simp only [Fintype.card_fun,Fintype.card_congr g,Fintype.card_fin,← pow_mul]
    rw [mul_assoc,mul_comm d s,← mul_assoc]

theorem picked_coord (hu : 1 < 2^u) (i : ι) (p : Fin s → ι) (a : Fin d) (x : Point d) :
    inCell g (picked i p) x a =
      (((number g p a).val:ℝ)+(((g i a).val:ℝ)+x a)/(2:ℝ)^u)/(2:ℝ)^(u*s) := by
  rw [picked,inCell_append,Function.comp_apply,number_coord g hu,inCell,inCell,
    Function.comp_apply,rescale,Nat.cast_pow,Nat.cast_ofNat]
  rfl

end
end AHT.Common.Pairing.Grid
