import AHT.Examples.Cube

/-! Each anchor average is the restriction of the explicit projected
spectrum. Its entropy is controlled by a single fixed Sobolev ball. -/

open MeasureTheory AHT.LowerBound AHT.Power Finset
noncomputable section
namespace AHT.Examples.Spectrum
open Bump FourierSpace Additive

variable {d k : ℕ} {p R : ℝ} {hp : (d:ℝ) < 2*p} {H : Set (Point d → ℝ)}

theorem cube_marginal (hNP : NicklPoetscher) (w : Kernel 1)
    (hR : 0 ≤ R) (hy : ∀ φ ∈ H, ∃ y : Coeff d, ‖y‖ ≤ R ∧ φ = value hp y ∘ clip)
    (s : Finset (Fin d)) (hs : s.Nonempty) :
    Nonempty (Marginal (w.law d) H s p) := by
  have hd : s.card ≤ d := by simpa using card_le_univ s
  have hm : (s.card:ℝ) < 2*p := (Nat.cast_le.mpr hd).trans_lt hp
  let n := Fintype.card {i // i ∉ s}
  let g := w.symbol n
  choose y hnorm hrepr using fun φ : H => hy φ φ.property
  choose z hz he using fun φ : H => w.projection (axes s) hp hm (y φ)
  obtain ⟨A,hA,hfix⟩ := hNP s.card (card_pos.mpr hs) p hm
    (R * √(∫ t, ‖g t‖^2)) (by positivity)
  refine ⟨{
    U := Euclidean s.card
    V := Euclidean n
    Y := Cube s.card
    D := Coeff s.card
    μ := volume
    ν := volume
    project := project s
    proj := (project_cont s).measurable
    value := cubeValue hm
    rep := z
    repr := ?_
    F := fun φ => raw hp (y φ) ∘ assemble (axes s)
    g := g
    sq := fun φ => (rearranged_energy (axes s) hp (y φ)).2.1
    weight := w.symbol_sq _
    R := R
    A := A
    radius := hR
    constant := hA
    integrable := fun φ => (rearranged_energy (axes s) hp (y φ)).2.2.1
    bound := fun φ => (rearranged_energy (axes s) hp (y φ)).2.2.2.le.trans
      (pow_le_pow_left₀ (norm_nonneg _) (hnorm φ) 2)
    restriction := fun φ => (he φ).le
    fixed := hfix }⟩
  intro φ x
  rw [hrepr φ]
  exact averaged_cube w s hp hm (y φ) (z φ) (hz φ) x

variable {I : Type*} [Fintype I] {s : I → Finset (Fin d)}

theorem additive_entropy [Nonempty H] (hNP : NicklPoetscher) (hR : 0 ≤ R)
    (hy : ∀ φ ∈ H, ∃ y : Coeff d, ‖y‖ ≤ R ∧ φ = value hp y ∘ clip)
    (hk : 0 < k) (hs : ∀ i, (s i).card ≤ k)
    (hH : ∀ φ ∈ H, ∃ (a : ℝ) (f : I → Point d → ℝ),
      (∀ i, Depends (f i) (s i)) ∧ φ = sumBlocks a f) :
    ∃ A : ℝ, 0 ≤ A ∧ entropy H A (k / p) := by
  obtain ⟨w⟩ := Kernel.exists_of_pos zero_lt_one
  have hp' : 0 < p := by linarith [Nat.cast_nonneg (α := ℝ) d]
  apply entropy_of_marginals (P := w.law d) hp' hs hk hH _
    (mul_nonneg (constant_nonneg hp) hR) _
    (fun t ht _ => Classical.choice (cube_marginal hNP w hR hy t ht))
  · intro φ hφ
    obtain ⟨y,_,rfl⟩ := hy φ hφ
    exact ((continuous_value hp y).comp clip_continuous).measurable
  intro φ hφ x
  obtain ⟨y,hy,rfl⟩ := hy φ hφ
  exact (embedding hp y (clip x)).trans (mul_le_mul_of_nonneg_left hy (constant_nonneg hp))

end AHT.Examples.Spectrum
