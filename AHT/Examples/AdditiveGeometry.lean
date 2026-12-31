import AHT.Examples.AdditiveTests

/-! # The lower-bound geometry for the additive and partially linear classes -/

open MeasureTheory ProbabilityTheory Finset AHT.LowerBound
open scoped ContDiff
noncomputable section
namespace AHT.Examples.Geometry
open Bump Additive

variable {m n : ℕ} [Nonempty (Fin n)] {U : Set (Point m)} {μ : Measure (Point n)}
  {Q : Rectangle μ U} {D : Set (Point n)} {B τ : ℝ}
  {R : Type*} [Fintype R] {J : Fin n → Set ℝ}

theorem blocks (h : UniformDomain Q volume D) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hB : 0 < B) (h₀ : Candidates (Point n) B) (K : Classes (Candidates (Point n) B))
    (hz : ∀ x ∈ Q.geo, h₀.val x = 0) (hJ : Q.geo = rectangle J)
    (ho : ∀ i, IsOpen (J i)) (hne : ∀ i, (J i).Nonempty) (hf : ∀ i, 0 < volume.real (J i))
    (hK : ∀ φ ∈ K.restricted, ∃ (a : ℝ) (f : R → Point n → ℝ) (s : R → Finset (Fin n)),
      (∀ k, Depends (f k) (s k)) ∧ Blocks s ∧
      ∀ x ∈ Q.geo, φ.val x = sumBlocks a f x) :
    ∃ (c : ℝ) (H : Baseline Q B τ), H.h = h₀ ∧ ContDiff ℝ ∞ H.v ∧ HasCompactSupport H.v ∧
      tsupport H.v ⊆ Q.geo ∧ LowerBound.Geometry H K c 1 := by
  let ν := fun i => Uniform.law volume (J i)
  letI : ∀ i, IsProbabilityMeasure (ν i) := fun i => Uniform.probability (hf i)
  let P := Measure.pi ν
  let V := ∏ i, volume.real (J i)
  have hV : 0 < V := prod_pos fun i _ => hf i
  have hind : iIndepFun (fun i => Function.eval i) P :=
    iIndepFun_pi (μ := ν) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hh : volume.restrict Q.geo = ENNReal.ofReal V • P := by
    rw [hJ]
    exact scale_volume hf
  obtain ⟨ψ,hψ,hc,hn,hd,hcomp,hs⟩ := tests ho hne hf
  obtain ⟨M,hM⟩ := hcomp.exists_bound_of_continuous hd.continuous
  have hM' : 0 < M+1 := by linarith [(norm_nonneg _).trans (hM 0)]
  have hb (x : Point n) : |tensor ψ x| ≤ M+1 := by
    rw [← Real.norm_eq_abs]
    linarith [hM x]
  let N := ∫ y, |tensor ψ y| ∂(ENNReal.ofReal V • P)
  let v := fun y => tensor ψ y / N
  obtain ⟨hm,c,hpos,hl⟩ := Additive.separation (K := R) hind hψ hc hn hM' hb hV
  have he : (∫ y in Q.geo, |v y|) = 1 := by rw [hh]; exact hm
  have hts : tsupport v ⊆ Q.geo := by
    rw [hJ,show v = fun y => tensor ψ y * N⁻¹ from funext fun _ => div_eq_mul_inv _ _]
    exact tsupport_mul_subset_left.trans hs
  refine ⟨c,smooth_direction h hτ hB h₀ K (hd.div_const N)
    (hcomp.comp_left (g := fun x => x / N) (by simp)) hts he hpos ?_⟩
  intro t _ _ φ hφ
  obtain ⟨a,f,s,hd',hs',he'⟩ := hK φ hφ
  choose z hz' using hne
  rw [hJ] at he'
  obtain ⟨φ',f',hdep,heq,hcl⟩ := clamp ho (Set.mem_univ_pi.mpr hz') hd' he'
  have hi : Integrable φ'.val (ENNReal.ofReal V • P) := hh ▸ candidate_integrable h φ'
  have hint (S : Finset (Fin n)) : Integrable (term φ'.val ψ z S) P := by
    apply Integrable.of_bound (term_meas φ'.property.1 hψ z S).aestronglyMeasurable (B * (M+1))
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs,term,abs_mul]
    exact mul_le_mul (φ'.property.2 _) (hb x) (abs_nonneg _) hB.le
  have hl' := hl z φ'.property.1 hi hint hdep hs' heq t
  apply hl'.trans_eq
  change distance (ENNReal.ofReal V • P) φ'.val 0 v t = _
  rw [← hh]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem Q.geo_meas] with x hx
  have hx' : x ∈ rectangle J := hJ ▸ hx
  change |φ'.val x - (0 : Point n → ℝ) x - t * v x| = _
  rw [hcl x hx',hz x hx,Pi.zero_apply]

theorem additive (h : UniformDomain Q volume D) (hτ : τ ∈ Set.Ioo (0:ℝ) 1)
    (hB : 0 < B) (h₀ : Candidates (Point n) B) (K : Classes (Candidates (Point n) B))
    (hz : ∀ x ∈ Q.geo, h₀.val x = 0) (hJ : Q.geo = rectangle J)
    (ho : ∀ i, IsOpen (J i)) (hne : ∀ i, (J i).Nonempty) (hf : ∀ i, 0 < volume.real (J i))
    (hK : ∀ φ ∈ K.restricted, ∃ (a : ℝ) (f : R → Point n → ℝ) (s : R → Finset (Fin n)),
      (∀ k, Depends (f k) (s k)) ∧ (∀ k, s k ≠ univ) ∧
      ∀ x ∈ Q.geo, φ.val x = sumBlocks a f x) :
    ∃ (c : ℝ) (H : Baseline Q B τ), H.h = h₀ ∧ ContDiff ℝ ∞ H.v ∧ HasCompactSupport H.v ∧
      tsupport H.v ⊆ Q.geo ∧ LowerBound.Geometry H K c 1 := by
  apply blocks (R := R) h hτ hB h₀ K hz hJ ho hne hf
  intro φ hφ
  obtain ⟨a,f,s,hd,hs,he⟩ := hK φ hφ
  exact ⟨a,f,s,hd,.additive hs,he⟩

end AHT.Examples.Geometry
