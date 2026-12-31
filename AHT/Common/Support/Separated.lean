import AHT.Common.Support.Original
import AHT.Common.Spline.Products

/-! The support of a dilated tensor detail lies below the structural
rectangle after a fixed starting depth independent of the original law. -/
noncomputable section
open MeasureTheory Set AHT.LowerBound.Bump AHT.Common.BRS AHT.Common.Spline
namespace AHT.Common.Support

variable {κ d : ℕ} {V : Set (Point d)} {ε : ℝ}

def stages (h : ℕ) {u : ℕ} (hu : 0 < u) (l : ℕ) : Levels := ⟨u*l,u,hu,h⟩

theorem stage_exists [NeZero d] (h : ℕ) {u : ℕ} (hu : 0 < u) (J : ℕ) :
    ∃ l : ℕ, J ≤ (stages h hu l).volume d 0 ∧ ε⁻¹ ≤ (2:ℝ)^(u*l) := by
  obtain ⟨r,hr⟩ := pow_unbounded_of_one_lt ε⁻¹ (by norm_num : (1:ℝ)<2)
  let l := r+J
  have hl : l ≤ u*l := Nat.le_mul_of_pos_left _ hu
  have hd : J ≤ l := Nat.le_add_left _ _
  refine ⟨l,?_,hr.le.trans (pow_le_pow_right₀ (by norm_num)
    ((Nat.le_add_right r J).trans hl))⟩
  have hn : J ≤ u*l*d := (hd.trans hl).trans (Nat.le_mul_of_pos_right _ (NeZero.pos d))
  simp only [Levels.volume,Levels.depth,stages,zero_mul,add_zero]
  exact hn.trans (Nat.lt_two_pow_self).le

theorem support_detail (s : Levels) (g : Detail κ s.h) {i : ℕ} {x : Point d}
    (hx : g.multi d (s.depth i) x ≠ 0) (he : 0 < ε) (hb : ε⁻¹ ≤ (2:ℝ)^s.base) :
    ‖x‖ < ε := by
  apply (pi_norm_lt_iff he).mpr
  intro a
  have hn : g.dilate (s.depth i) (x a) ≠ 0 := by
    intro hz
    apply hx
    exact Finset.prod_eq_zero (Finset.mem_univ a) hz
  have h := g.support hn
  have hp : 0 < (2:ℝ)^(s.depth i) := by positivity
  have ha : 0 ≤ x a := nonneg_of_mul_nonneg_right ((by norm_num : (0:ℝ) ≤ 1/2).trans h.1.le) hp
  have hl : ε⁻¹ ≤ (2:ℝ)^s.depth i :=
    hb.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  rw [Real.norm_eq_abs,abs_of_nonneg ha]
  have hu : ε⁻¹ * x a < 1 := (mul_le_mul_of_nonneg_right hl ha).trans_lt h.2
  simpa using (inv_mul_lt_iff₀ he).mp hu

theorem off_detail [NeZero κ] [NeZero d] (o : Order κ d)
    (s : Levels) (g : Detail κ s.h) (he : 0 < ε) (hV : ∀ x ∈ V, ε ≤ ‖x‖)
    (hb : ε⁻¹ ≤ (2:ℝ)^s.base) (i : ℕ) : Off V ((Detail.contrasts s g o).φ i) := by
  have hf : ⇑((Detail.contrasts s g o).φ i) =ᵐ[uniformCube d] g.multi d (s.depth i) :=
    embed_ae isCompact_Icc _
  refine ⟨(integral_congr_ae hf).trans (g.multi_mean _ _),?_⟩
  filter_upwards [hf] with x hx
  intro hv
  rw [hx]
  exact by_contra fun hn => (support_detail s g hn he hb).not_ge (hV x hv)

end AHT.Common.Support
