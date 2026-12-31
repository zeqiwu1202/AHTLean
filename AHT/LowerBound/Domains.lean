import AHT.LowerBound.BoundaryChoices
import AHT.LowerBound.DenseChoices
import AHT.LowerBound.ThresholdChoices
import AHT.LowerBound.MomentRegular
import AHT.LowerBound.ThresholdRegular

/-! The fixed domains determine the two tilings at every resolution.
All constants are independent of n and of the prior parameters. -/
noncomputable section
open MeasureTheory
namespace AHT.LowerBound
open Bump Resolution

variable {d m : ℕ} {X E : Type*} [MeasurableSpace X] {μ ξ : Measure X}
    {ν : Measure (Point d)} {U : Set (Point m)} {Q : Rectangle μ U}
    {B τ cD δ₀ s w η Δ C : ℝ} {H : Baseline Q B τ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →ₗ[ℝ] Point d → ℝ}
    {K : Classes (Candidates X B)}

def scales {j : ℕ} (hj : 0 < j) (hs : 0 ≤ s) (w : ℝ)
    (ha : η ∈ Set.Ioc (0:ℝ) 1) (hb : Δ ∈ Set.Ioc (0:ℝ) 1) : Scales where
  δ := amplitude s η j
  Δ := Δ
  ν := attenuation s w j
  amplitude := by
    have hp := ha.1
    unfold amplitude
    exact ⟨by positivity,(mul_le_of_le_one_right hp.le
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hj)
        (neg_nonpos.mpr hs))).trans ha.2⟩
  shift := hb
  attenuation := by
    unfold attenuation
    exact ⟨by positivity,mul_le_of_le_one_right (by norm_num)
      (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hj)
        (neg_nonpos.mpr (le_max_right _ _)))⟩

theorem scales_le {j : ℕ} (hj : 0 < j) (hs : 0 ≤ s) (w : ℝ)
    (ha : η ∈ Set.Ioc (0:ℝ) 1) (hb : Δ ∈ Set.Ioc (0:ℝ) 1) :
    (scales hj hs w ha hb).δ ≤ η :=
  mul_le_of_le_one_right ha.1.le
    (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hj) (neg_nonpos.mpr hs))

structure Domains (U : Set (Point m)) (ν : Measure (Point d)) where
  x : Window U
  W : Set (Point d)
  y : Window W
  pos : 0 < volume.real W
  ac : volume.restrict W ≪ ν

namespace Domains
variable (D : Domains U ν)

theorem positive (D : Domains U ν) : 0 < m*d :=
  Nat.mul_pos (Nat.zero_lt_of_lt D.x.i.isLt) (Nat.zero_lt_of_lt D.y.i.isLt)

def tiling (b x : ℝ) : Tiling U (cells (m*d) b x) :=
  D.x.dyadic d rfl x b

def grid (b x : ℝ) : Grid d (cells (m*d) b x) :=
  (D.y.dyadic m (Nat.mul_comm _ _) x b).grid D.pos (Set.Subset.refl _)

def height (D : Domains U ν) (Q : Rectangle μ U) :=
  8^m / (D.x.s^m * mass m * Q.R)

theorem height_pos (Q : Rectangle μ U) : 0 < D.height Q :=
  Q.height_pos (D.tiling 1 1)

def instrumentBound := oddBound D.y.i D.y.s (volume.real D.W)

def responseBound (H : Baseline Q B τ) := 4 * D.height Q + 3*B + H.T + 1

def scale (H : Baseline Q B τ) := Response.scale τ Q.V (D.responseBound H)

theorem response_pos (H : Baseline Q B τ) : 0 < D.responseBound H := by
  unfold responseBound
  linarith [D.height_pos Q,H.bound,H.nonneg]

theorem scale_pos (H : Baseline Q B τ) : 0 < D.scale H :=
  Response.scale_pos H.level.1 H.level.2 Q.vol (D.response_pos H)

def strength (H : Baseline Q B τ) (cD : ℝ) :=
  D.scale H * Design.c₀ D.instrumentBound * cD / (Q.V * √8)

def thresholdStrength (H : Baseline Q B τ) (cD : ℝ) :=
  D.scale H * Design.c₀ D.instrumentBound * 5 * cD / (32 * Q.V)

theorem strength_pos (H : Baseline Q B τ) (hc : 0 < cD) : 0 < D.strength H cD := by
  have hv := Q.vol
  have hp := D.scale_pos H
  have h := Design.c₀_pos D.instrumentBound
  unfold strength
  positivity

theorem thresholdStrength_pos (H : Baseline Q B τ) (hc : 0 < cD) :
    0 < D.thresholdStrength H cD := by
  have hv := Q.vol
  have hp := D.scale_pos H
  have h := Design.c₀_pos D.instrumentBound
  unfold thresholdStrength
  positivity

def k (H : Baseline Q B τ) := 4 * D.height Q + H.T

theorem k_nonneg (H : Baseline Q B τ) : 0 ≤ D.k H := by
  unfold k
  linarith [H.nonneg,D.height_pos Q]

def radius (H : Baseline Q B τ) (S : ℝ) :=
  (4*D.height Q + 2*B) * S + S*D.k H + ((2*B + H.T) * S + S*D.k H)

def envelope (H : Baseline Q B τ) (S : ℝ) :=
  max (max 1 (3*D.scale H/2)) (max (2*S) (D.scale H * (2 * D.radius H S)))

theorem envelope_one (H : Baseline Q B τ) (S : ℝ) : 1 ≤ D.envelope H S :=
  (le_max_left _ _).trans (le_max_left _ _)

end Domains

structure Smoothness (D : Domains U ν) (Q : Rectangle μ U) (A : E →ₗ[ℝ] Point d → ℝ)
    (size : (Point m → ℝ) → ℝ) (s w : ℝ) where
  S : ℝ
  M : ℝ
  profiles : ∀ b x, LocalProfiles (D.grid b x) A w S
  structural : ∀ b x, SizeControl Q (D.tiling b x) size s M

end AHT.LowerBound
