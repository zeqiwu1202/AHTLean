import AHT.Common.Pairing.Cells
import AHT.Common.Kernel.Rings

/-! # A chosen child always lies in a single ring -/

namespace AHT.Common.Pairing.Grid
noncomputable section

open MeasureTheory Set AHT.Common.Support AHT.Common.Kernel AHT.LowerBound.Bump Tree

variable {d u s : ℕ} {ι : Type} (e : ι ≃ (Fin d → Fin (2^u))) (hq : 1 < 2^u)

def origin : ι := e.symm (fun _ => 0)

theorem rescale_origin (x : Point d) (k : Fin d) :
    rescale (e (origin e)) x k = x k / (2:ℝ)^u := by
  simp [rescale,origin]

theorem scale_core (x : Point d) (j : ℕ) :
    rescale (e (origin e)) x ∈ core d u (j+1) ↔ x ∈ core d u j := by
  have hq : 0 < (2:ℝ)^u := by positivity
  unfold core
  rw [mem_Icc,mem_Icc]
  simp only [Pi.le_def,rescale_origin,Pi.zero_apply,le_div_iff₀ hq,div_le_iff₀ hq,
    zero_mul,Nat.mul_succ,pow_add,mul_inv_rev]
  simp [mul_comm, hq.ne']

theorem scale_ring (x : Point d) (j : ℕ) (hx : x ∈ ringSet d u j) :
    rescale (e (origin e)) x ∈ ringSet d u (j+1) :=
  ⟨(scale_core e x j).mpr hx.1,mt (scale_core e x (j+1)).mp hx.2⟩

include hq in
theorem off_origin (i : ι) (hi : i ≠ origin e) :
    MapsTo (rescale (e i)) (Box.unit d).region (ringSet d u 0) := by
  have hd : ∃ k, (e i k).val ≠ 0 := by
    by_contra! h
    apply hi
    apply e.injective
    rw [origin,Equiv.apply_symm_apply]
    exact funext fun k => Fin.ext (h k)
  obtain ⟨k,hk⟩ := hd
  intro x hx
  have hx' : x ∈ cube d := by
    exact ⟨fun j => (hx j trivial).1.le,fun j => (hx j trivial).2.le⟩
  refine ⟨?_,?_⟩
  · simpa [core,cube] using rescale_maps hq (e i) hx'
  · intro h
    have h1 := h.2 k
    simp only [rescale,zero_add,mul_one,Nat.cast_pow,Nat.cast_ofNat] at h1
    have h2 : (1:ℝ) ≤ (e i k).val := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk)
    have h3 : 0 < x k := (hx k trivial).1
    rw [← one_div] at h1
    exact (not_lt.mpr h1) ((div_lt_div_iff_of_pos_right (by positivity : 0 < (2:ℝ)^u)).mpr
      (h2.trans_lt (lt_add_of_pos_right _ h3)))

include hq in
theorem path_ring (i : ι) (hi : i ≠ origin e) (p : List ι) :
    ∃ j ≤ p.length, MapsTo (inCell e (p ++ [i])) (Box.unit d).region (ringSet d u j) := by
  induction p with
  | nil => exact ⟨0,le_rfl,off_origin e hq i hi⟩
  | cons a p ih =>
    by_cases ha : a = origin e
    · subst a
      obtain ⟨j,hj,h⟩ := ih
      exact ⟨j+1,Nat.succ_le_succ hj,fun x hx => scale_ring e _ _ (h hx)⟩
    · exact ⟨0,Nat.zero_le _,(off_origin e hq a ha).comp (inCell_open e hq _)⟩

include hq in
theorem constant_average (i : ι) (hi : i ≠ origin e) (p : List ι) (f : CubeL2 d) :
    ∃ a : ℝ, ∀ᵐ x ∂uniformCube d,
      (averages d u).starProjection f (inCell e (p ++ [i]) x) = a := by
  obtain ⟨j,_,hj⟩ := path_ring e hq i hi p
  have h := (ae_restrict_iff' (ring_meas _ _ _)).mp (average_on u j f)
  refine ⟨((uniformCube d).real (ringSet d u j))⁻¹ * ∫ z in ringSet d u j, f z ∂uniformCube d,?_⟩
  filter_upwards [(inCell_preserves_null e hq (p ++ [i])).ae h,ae_open d] with x hx hy
  exact hx (hj hy)

end
end AHT.Common.Pairing.Grid
