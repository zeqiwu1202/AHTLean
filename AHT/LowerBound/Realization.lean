import AHT.LowerBound.OriginalRegular

/-! Elementary norm inequalities for versions of instrument functions.
The input inequalities for the local profiles are given separately at each scale. -/
noncomputable section
open MeasureTheory Finset
namespace AHT.LowerBound
open Bump

variable {d J : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →ₗ[ℝ] Point d → ℝ} {G : Grid d J}
    {ν : Measure (Point d)} {g h : Point d → ℝ} {b c S w : ℝ}

namespace Represented
theorem mono (hg : Represented A ν g b) (hb : b ≤ c) : Represented A ν g c := by
  obtain ⟨f,hf,hm,he⟩ := hg
  exact ⟨f,hf.trans hb,hm,he⟩

theorem congr (hg : Represented A ν g b) (he : ∀ w, g w = h w) : Represented A ν h b :=
  (funext he : g = h) ▸ hg

theorem add (hg : Represented A ν g b) (hh : Represented A ν h c) :
    Represented A ν (fun w => g w + h w) (b+c) := by
  obtain ⟨f,hf,hm,he⟩ := hg
  obtain ⟨u,hu,hn,hi⟩ := hh
  refine ⟨f+u,(norm_add_le _ _).trans (add_le_add hf hu),?_⟩
  rw [map_add]
  exact ⟨hm.add hn,he.add hi⟩

theorem sub (hg : Represented A ν g b) (hh : Represented A ν h c) :
    Represented A ν (fun w => g w - h w) (b+c) := by
  obtain ⟨f,hf,hm,he⟩ := hg
  obtain ⟨u,hu,hn,hi⟩ := hh
  refine ⟨f-u,(norm_sub_le _ _).trans (add_le_add hf hu),?_⟩
  rw [map_sub]
  exact ⟨hm.sub hn,he.sub hi⟩

theorem scale (hg : Represented A ν g b) (r : ℝ) :
    Represented A ν (fun w => r * g w) (|r| * b) := by
  obtain ⟨f,hf,hm,he⟩ := hg
  refine ⟨r • f,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hf (abs_nonneg _)
  rw [map_smul]
  refine ⟨(measurable_const (a := r)).mul hm,?_⟩
  filter_upwards [he] with x hx
  exact congrArg (r * ·) hx

end Represented

structure FixedProfiles (G : Grid d J) (A : E →ₗ[ℝ] Point d → ℝ) (S : ℝ) : Prop where
  pos : 0 ≤ S
  one : Represented A G.law (fun _ => 1) S
  auxiliary : Represented A G.law (G.u none) S

structure LocalProfiles (G : Grid d J) (A : E →ₗ[ℝ] Point d → ℝ) (w S : ℝ)
    : Prop extends FixedProfiles G A S where
  even : ∀ a : Fin J → ℝ, ∀ b, (∀ j, |a j| ≤ b) →
    Represented A G.law (fun x => ∑ j, a j * G.b j x) (S * (J:ℝ)^w * b)
  odd : ∀ a : Fin J → ℝ,
    Represented A G.law (fun x => ∑ j, a j * G.u (some j) x)
      (S * (J:ℝ)^w * √(∑ j, a j ^ 2))

theorem LocalProfiles.odd_le (H : LocalProfiles G A w S)
    (a : Fin J → ℝ) {t : ℝ} (ht : 0 ≤ t) (ha : ∀ j, |a j| ≤ t / √J) :
    Represented A G.law (fun x => ∑ j, a j * G.u (some j) x) (S * (J:ℝ)^w * t) := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast G.count
  have hs := H.pos
  refine (H.odd a).mono (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [Real.sqrt_le_iff]
  refine ⟨ht, ?_⟩
  have h (j : Fin J) : a j ^ 2 ≤ (t / √J)^2 := by
    rw [← sq_abs (a j)]
    exact pow_le_pow_left₀ (abs_nonneg _) (ha j) _
  refine (sum_le_sum (s := univ) (fun j _ => h j)).trans_eq ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,div_pow,Real.sq_sqrt hj.le]
  field_simp

end AHT.LowerBound
