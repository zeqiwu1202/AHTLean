import AHT.Common.Minimax
import AHT.Common.Support.FixedMarginals
import AHT.Consequences.MixedEntropy
import AHT.Examples.AdditiveGeometry
import AHT.Examples.AdditiveSeparation
import AHT.Examples.Box.Classes
import AHT.Examples.Models
import AHT.Examples.OtherGeometry
import AHT.Examples.Partial
import AHT.Examples.Permutation
import AHT.Examples.PermutationModel
import AHT.Examples.ShapePrimitives
import AHT.Examples.SingleIndex
import AHT.Examples.Weak.Curvature
import AHT.Examples.Weak.H1
import AHT.Examples.Weak.Restriction
import AHT.Examples.Weak.Second
import AHT.Examples.ZeroPrimitives
import AHT.LowerBound.AeRestriction
import AHT.LowerBound.FourierMinimax
import AHT.LowerBound.Priors
import AHT.LowerBound.SymmetricPriors
import AHT.LowerBound.Three
import AHT.Raw.MixedPenalty
import AHT.Raw.Theorems

/-! Risk bounds, fixed marginals and the regularized fit
in Appendices A and C. -/
noncomputable section
open MeasureTheory Filter Topology
namespace AHT.ACReview

/-- Theorem 3.1. The randomized risk bound holds even if the largest
of the three rates changes with n. -/
theorem three_rates {P Z : Type*} [MeasurableSpace Z] (M : Problem P Z)
    {α w s : ℝ} (ha : α < 1)
    (dense : ∀ γ : ℝ, γ < 1 → M.randomBound (denseRate w) γ)
    (boundary : M.riskToOne (boundaryRate s w))
    (threshold : M.riskToOne (thresholdRate s)) :
    (∃ c : ℝ, 0 < c ∧ (3+α)/4 ≤
      liminf (fun n => M.randomized n (c * lowerRate s w n)) atTop) ∧
    M.lowerBound (lowerRate s w) α := by
  have ht : (3+α)/4 < 1 := by linarith
  have hd : ∀ n, 0 ≤ denseRate w n := fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h := M.randomBound_max hd (dense _ ht) (M.randomBound_of_riskToOne ht boundary)
  have hall : M.randomBound (lowerRate s w) ((3+α)/4) :=
    M.randomBound_max (fun n => (hd n).trans (le_max_left _ _)) h
      (M.randomBound_of_riskToOne ht threshold)
  obtain ⟨c,hc,hl⟩ := hall
  exact ⟨⟨c,hc,hl.le⟩,M.lowerBound_of_randomBound ⟨c,hc,lt_trans (by linarith : α < (3+α)/4) hl⟩⟩

/-- Two successive law changes scale exactly the same infimum.
No attainment or compactness assumption on the null set. -/
theorem two_scales {I : Type*} (S : Set I) (hs : S.Nonempty) (d e f : I → ℝ)
    {l o : ℝ} (hl : 0 < l) (ho : 0 < o) (hd : ∀ x ∈ S, 0 ≤ d x)
    (he : ∀ x ∈ S, e x = l * d x) (hf : ∀ x ∈ S, f x = o * e x) :
    sInf (f '' S) = o * (l * sInf (d '' S)) := by
  have bd : BddBelow (d '' S) := ⟨0, by rintro _ ⟨x,hx,rfl⟩; exact hd x hx⟩
  have bf : BddBelow (f '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    rw [hf x hx,he x hx]
    exact mul_nonneg ho.le (mul_nonneg hl.le (hd x hx))
  apply le_antisymm
  · rw [mul_comm o,← div_le_iff₀ ho,mul_comm l,← div_le_iff₀ hl]
    refine le_csInf (hs.image d) ?_
    rintro _ ⟨x,hx,rfl⟩
    rw [div_le_iff₀ hl,div_le_iff₀ ho,mul_comm _ l,mul_comm _ o,← he x hx,← hf x hx]
    exact csInf_le bf ⟨x,hx,rfl⟩
  · refine le_csInf (hs.image f) ?_
    rintro _ ⟨x,hx,rfl⟩
    rw [hf x hx,he x hx]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (csInf_le bd ⟨x,hx,rfl⟩) hl.le) ho.le

/-- Proposition A.1, Step 2, including a=0. -/
theorem ring_density {c b v t x y : ℝ} (hc : 0 ≤ c) (hv : 0 < v)
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hxy : v * |x*y| ≤ b) (hb : c*b ≤ 1-c) :
    0 ≤ (1-c)/v - c*(1-t)*x*y := by
  rw [sub_nonneg,le_div_iff₀ hv]
  have h := mul_le_mul_of_nonneg_left hxy hc
  calc
    _ = c * (1-t) * (v * (x*y)) := by ring
    _ ≤ c * (1-t) * (v * |x*y|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) hv.le)
        (mul_nonneg hc (sub_nonneg.mpr ht'))
    _ ≤ c * (v * |x*y|) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ ≤ _ := h.trans hb

open NPQIV Regularization in
/-- Extension of an exact fit preserves the rejection event at every
nominal level. Unpenalized minimizers suffice off the selected grid. -/
theorem selected_extension {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Z] {S : RES.Scan P} {D : Design I X W Z}
    {A : Rule S D} {T : ℕ → Set I} {ν : Measure X} {L : Set (X → ℝ)} {r : ℕ → ℝ}
    (h : SelectedPenalized A T ν L r)
    (g : ∀ n : ℕ, ℕ → (Fin n → Z) → I)
    (hg : ∀ n i z, g n i z ∈ restricted S T n i)
    (ho : ∀ n i z, ∀ f ∈ restricted S T n i, A.objective i z (g n i z) ≤ A.objective i z f) :
    FitComparison (A.extendFit g) T ν L r ∧
    ∀ α n, (A.extendFit g).rejection α n = A.rejection α n :=
  ⟨h.extend g hg ho,fun α n => Rule.extended_rejection g A α n⟩

theorem root_slack {Q R t : ℝ} (hr : 0 ≤ R) (ht : 0 ≤ t) (hq : Q ≤ R + t) :
    Real.sqrt Q ≤ Real.sqrt R + Real.sqrt t := by
  refine (Real.sqrt_le_sqrt hq).trans ?_
  nlinarith [Real.sq_sqrt hr, Real.sq_sqrt ht, Real.sq_sqrt (add_nonneg hr ht),
    Real.sqrt_nonneg (R+t), Real.sqrt_nonneg R, Real.sqrt_nonneg t,
    mul_nonneg (Real.sqrt_nonneg R) (Real.sqrt_nonneg t)]

end AHT.ACReview

open MeasureTheory AHT.LowerBound AHT.LowerBound.Bump AHT.LowerBound.FourierSpace
open AHT.Common.BRS
namespace AHT.Common.Support

variable {κ θ d k : ℕ} {X : Type} [MeasurableSpace X]
    {W : Set (Point d)} {B τ : ℝ} {s : AHT.Smoothness}

variable [MeasurableEq X] {μ ξ : Measure X} {S : Iso μ (uniformCube k)} {F : Frame W}
    {D : Dictionary κ k (CubeL2 k)} {E : Dictionary θ d (CubeL2 d)}
    {v C N U f L : ℝ} {R : Representatives D N} {Y : Representatives E U}
    {K : Classes (Candidates X B)} {ht : τ ∈ Set.Ioo (0:ℝ) 1}
    {H : ℕ → Set (Candidates X B)} {hw : 1/2 < s.w} {rate : ℕ → ℝ}

/-- Proposition A.1. Both prescribed marginals are retained in the
enlarged family before taking the infimum over tests. -/
theorem Verified.full_marginals (G : Verified S F R Y K ht H ξ hw f L C v rate) :
    ∃ c M Cw : ℝ, 0 < c ∧ c < M ∧ 0 ≤ Cw ∧ ∀ α : ℝ, α < 1 →
    ((design d X B ht).problem K (fun p => Marginals p μ (Uniform.law volume W) ∧
      fullClass F (R.basis S) (Y.basis F.chart.toIso) K ht H ξ hw
      f L N U C v c M Cw p)).lowerBound rate α := by
  obtain ⟨Cw,hC,ha⟩ := G.approximation
  refine ⟨G.c,G.M+G.c,Cw,G.spectrum.lower,lt_add_of_pos_left _ G.spectrum.upper,hC,?_⟩
  intro α hα
  refine enlarge ?_ (G.lower.2 α hα)
  intro p hp
  let Q : Subtype G.family := ⟨p,hp⟩
  obtain ⟨hx,hb,hh⟩ := all_geometry S F.chart.toIso R Y (G.spectrum.marg Q) (G.spectrum.good Q)
  refine ⟨G.spectrum.marg Q, G.lower.1 _ hp,⟨hx,hb,?_,fun j hj => ha Q j hj (hb.square j)⟩,G.restricted Q⟩
  intro j hj
  obtain ⟨hl,hu,hg⟩ := hh j hj
  exact ⟨hl,hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right G.spectrum.lower.le)
    (decay_unit G.spectrum.nonneg hj).1.le),hg⟩

end AHT.Common.Support

namespace AHT.ACReview

/-- A.3, u = c_tau / |X|. The factor 1/32 is uniform in tau. -/
theorem coordinate_constant {τ u c : ℝ} (hτ : 0 < τ) (hτ' : τ < 1)
    (hu : 0 ≤ u) (hu1 : u ≤ τ / 8) (hu2 : u ≤ (1-τ)/8)
    (hc : 0 ≤ c) (hc' : c ≤ 1/8) :
    2*u^2*(1/τ + 1/(1-τ))*(1/2+c)^2 ≤ 1/32 := by
  have h : 0 < 1-τ := by linarith
  have h0 : u^2 ≤ τ*(1-τ)/64 := by
    nlinarith [mul_le_mul hu1 hu2 hu (by positivity)]
  have h1 : 2*u^2*(1/τ + 1/(1-τ)) ≤ 1/32 := by
    rw [show 1/τ + 1/(1-τ) = 1/(τ*(1-τ)) by field_simp; ring,
      ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    linarith
  have hh : (1/2+c)^2 ≤ (1:ℝ)^2 := by gcongr; linarith
  exact (mul_le_of_le_one_right (by positivity) (by simpa using hh)).trans h1

/-- A.4. After centering the two signs, constants and offsets cancel. -/
theorem paired_coefficients (d a b k : ℝ) :
    d + -d*(1+b) + d*b = 0 ∧
    (1+a)+(1-a) = 2 ∧
    k * (1+a) - k = k*a ∧ k * (1-a) - k = -(k*a) := by
  constructor
  · ring
  exact ⟨by ring,by ring,by ring⟩

/-- A.5. Good sets for the two priors, including the full 5/32 slack. -/
theorem threshold_gaps {a b T₀ T₁ c Δ : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hd : 0 < Δ) (hd' : Δ ≤ 1/2) (hab : a - b = Δ) (hb : 1/2 ≤ b)
    (h₀ : |T₀-a| ≤ c*Δ/32) (h₁ : |T₁-b| ≤ c*Δ/32) :
    let L := b-c*Δ/16
    15/32 ≤ L ∧ L+Δ/4 < T₀ ∧ L < T₁ ∧ T₁ < T₀ ∧ 5*c*Δ/32 ≤ L+c*Δ/4-T₁ := by
  obtain ⟨u,v⟩ := abs_le.mp h₀
  obtain ⟨y,z⟩ := abs_le.mp h₁
  have haa := mul_le_of_le_one_left hd.le hc'
  have hbb := mul_pos hc hd
  dsimp
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

/-- Step 8. After dropping the conditioning indicators, sum over all
equally likely prefixes. One prefix has zero bad continuations. -/
theorem prefix_bound {I : Type} [Fintype I] (x : I) (u : I → ℝ)
    {a q p : ℝ} (hp : p < 1) (N : ℕ)
    (hx : u x = 0) (hu : ∀ i, u i ≤ q)
    (ha : a ≤ (1-p) ^ (-(N : ℤ)) * ((∑ i, u i) / Fintype.card I)) :
    a ≤ ((1-p) ^ (-(N : ℤ)) * (1 - 1 / Fintype.card I)) * q := by
  classical
  have hc : 0 < (Fintype.card I : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩
  have hc' : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨x⟩
  have hsum : (∑ i, u i) ≤ (Fintype.card I - 1 : ℝ) * q := by
    rw [← Finset.sum_erase_add _ u (Finset.mem_univ x), hx, add_zero]
    refine (Finset.sum_le_sum (s := Finset.univ.erase x)
      (fun i _ => hu i)).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ x),
      Finset.card_univ, Nat.cast_sub hc',Nat.cast_one]
  rw [mul_assoc]
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ (zpow_nonneg (sub_nonneg.mpr hp.le) _))
  rw [div_le_iff₀ hc]
  apply hsum.trans_eq
  field_simp

/-- The same depth is used throughout the recursion. -/
theorem joint_bound (q : ℕ → ℝ → ℝ) {δ γ ρ t : ℝ} (hd : 0 < δ)
    (hg : 0 ≤ γ) (hr : 0 < ρ) (hr' : ρ < 1)
    (cap : ∀ j t, q j t ≤ 1)
    (step : ∀ j t, 0 < t → t < δ → q j t ≤ γ * q j (t/ρ))
    (j m : ℕ) (ht : 0 < t) (ht' : t < δ * ρ^m) :
    q j t ≤ γ^m := by
  have h := AHT.Common.Pairing.Tree.Joint.joint_iterate (q j) hd hg hr hr' (cap j) (step j) m t ht ht'
  exact h.1.trans h.2

end AHT.ACReview

/-! Both endpoints of Proposition A.1, retaining the marginal laws from
the construction in the actual minimax conclusion. -/
open AHT.Common.BRS AHT.Common.Spline
namespace AHT.Common.Support

variable {κ θ m n d : ℕ} [NeZero κ] [NeZero θ] {X : Set (ProductPoint m n)} {W : Set (Point d)}
    {R cD δ₀ u τ f L C C₁ η : ℝ} {hp : ((m+n:ℕ):ℝ) < 2*((m+n:ℕ)*u)}
    {D : StructuralDomain X} {H : Ball X (flatten m n) hp R}
    {ht : τ ∈ Set.Ioo (0:ℝ) 1} {s : AHT.Smoothness}
    {T : ℕ → Set (Candidates (ProductPoint m n) (bound hp R))}
    {O : Order κ (m+n)} {P : Order θ d}

def FixedAt (η : ℝ) (F : Frame W) (H : Ball X (flatten m n) hp R)
    (ht : τ ∈ Set.Ioo (0:ℝ) 1) (T : ℕ → Set (Candidates (ProductPoint m n) (bound hp R)))
    (hw : 1/2 < s.w) (f L C : ℝ)
    (x : ∀ j, ProductPoint m n → Coords j) (b : ∀ j, Point d → Coords j) :=
  ∃ N U : ℝ, 0 ≤ N ∧ 0 ≤ U ∧
    ∀ a : ℝ, 0 ≤ a → 3/4 + a/((m+n:ℕ):ℝ) < s.w →
    ∃ c M Cw : ℝ, 0 < c ∧ c < M ∧ 0 ≤ Cw ∧ ∀ α : ℝ, α < 1 →
      ((design d (ProductPoint m n) (bound hp R) ht).problem H.classes
        (fun p => Marginals p (Uniform.law volume X) (Uniform.law volume W) ∧
          fullClass F x b H.classes ht T (volume.restrict X) hw f L N U C
          (a/((m+n:ℕ):ℝ)) c M Cw p)).lowerBound (lowerRateAt η s.w) α

section
variable (I : Instruments W) (Z : Primitives D H cD δ₀)
    (hu : 1/2 < u) (huw : u ≤ s.w) (hf : 0 < f) (hL : 0 < L)
    (hc : 0 ≤ C₁) (he : Empirical.sieveEntropy
      (design d (ProductPoint m n) (bound hp R) ht) H.classes.restricted C₁ s.q)
    (hs : ∀ j, 1 ≤ j → T j ⊆ H.classes.restricted)
    (hm : ∀ j, 1 ≤ j → Power.PointwiseMeasurable
      ((design d (ProductPoint m n) (bound hp R) ht).score '' T j))
    (fit : SieveFit (Uniform.law volume X) H.classes T C) (hη : 0 ≤ η)
    (locality : 0 < η →
      ∃ r : ℕ, (r:ℝ) ≤ m*(1/η) ∧ Nonempty (Local Z (m*(1/η)) r))
    (moments : 0 < η → CaiLow)
    (hspline : @Approximation.Sande θ d _ ⟨I.dimension.ne'⟩)
    (hext : Approximation.Rychkov (order I.dimension (hu.trans_le huw)))


include hf hL hc he hs hm fit hη locality moments hspline hext

theorem fixed_marginals_general :
    ∃ (F : Frame W) (J : Coordinates D), ∃ N U : ℝ,
    ∃ Y : Representatives (brs O) N, ∃ G : Representatives (brs P) U,
      Columns Y ∧ Columns G ∧
        FixedAt η F H ht T (hu.trans_le huw) f L C (Y.basis J.chart.toIso) (G.basis F.chart.toIso) := by
  letI : NeZero (m+n) := ⟨(Nat.add_pos_left D.dimension n).ne'⟩
  letI : NeZero d := ⟨I.dimension.ne'⟩
  have hloc : LocalAt Z η := fun h => ⟨moments h, locality h⟩
  obtain ⟨F⟩ := Frame.exists_frame I
  obtain ⟨J⟩ := Coordinates.exists_coordinates D
  obtain ⟨N,U,Y,G,hY,hG,hv⟩ := combine_indices J F Z hu huw hf hL
    (SieveData.of_entropy hc he hs hm) fit hη hloc (Approximation.cubeApprox P _ hspline hext L)
    (Pairing.Walsh.transport_pairing O P)
  refine ⟨F,J,N,U,Y,G,hY,hG,N,U,Y.nonneg,G.nonneg,?_⟩
  intro a ha hq
  obtain ⟨V⟩ := hv _ (div_nonneg ha (Nat.cast_nonneg _)) hq
  exact V.full_marginals

theorem fixed_marginals_rectangles {A : Box (m+n)} {B : Box d}
    (hx : Rectangular X (flatten m n) A) (hy : Rectangular W (idPoint d) B) :
    ∃ (F : Frame W) (x : ∀ j, ProductPoint m n → Coords j) (b : ∀ j, Point d → Coords j),
      (∀ j (i : Fin j), ∀ z ∈ X, x j z i = column O i (A.change (Box.unit _) (flatten m n z))) ∧
      (∀ j (i : Fin j), ∀ z ∈ W, b j z i = column P i (B.change (Box.unit _) z)) ∧
      FixedAt η F H ht T (hu.trans_le huw) f L C x b := by
  letI : NeZero (m+n) := ⟨(Nat.add_pos_left D.dimension n).ne'⟩
  letI : NeZero d := ⟨I.dimension.ne'⟩
  have hloc : LocalAt Z η := fun h => ⟨moments h, locality h⟩
  obtain ⟨F,hf',hg⟩ := rectangular_frame I hy
  obtain ⟨J,hj,hi⟩ := rectangular_coordinates D hx
  obtain ⟨N,U,Y,G,hY,hG,hv⟩ := combine_indices J F Z hu huw hf hL
    (SieveData.of_entropy hc he hs hm) fit hη hloc (Approximation.cubeApprox P _ hspline hext L)
    (Pairing.Walsh.transport_pairing O P)
  refine ⟨F,Y.basis J.chart.toIso,G.basis F.chart.toIso,
    fun j i _ hz => hY.affine hx _ hj hi j i hz,
    fun j i _ hz => hG.affine hy _ hf' hg j i hz,N,U,Y.nonneg,G.nonneg,?_⟩
  intro a ha hq
  obtain ⟨V⟩ := hv _ (div_nonneg ha (Nat.cast_nonneg _)) hq
  exact V.full_marginals

end
end AHT.Common.Support

namespace AHT.ACReview

/-- Comparison with every competitor is equivalent to a bound on the
gap to the infimum, whether or not the minimum is attained. -/
theorem infimum_gap {I : Type} {T : Set I} (F : I → ℝ) (h : T.Nonempty)
    (hn : ∀ f ∈ T, 0 ≤ F f) (u : I) (e : ℝ) :
    (∀ f ∈ T, F u ≤ F f + e) ↔ F u ≤ sInf (F '' T) + e := by
  have hb : BddBelow (F '' T) := by
    refine ⟨0,?_⟩
    rintro _ ⟨f,hf,rfl⟩
    exact hn f hf
  constructor
  · intro H
    rw [← sub_le_iff_le_add]
    apply le_csInf (h.image F)
    rintro _ ⟨f,hf,rfl⟩
    exact sub_le_iff_le_add.mpr (H f hf)
  · exact fun H f hf => H.trans (add_le_add_left (csInf_le hb ⟨f,hf,rfl⟩) _)

open NPQIV in
theorem comparator_extension {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace Z] {S : RES.Scan P} {D : Design I X W Z}
    {A : Rule S D} {T : ℕ → Set I} {ν : Measure X} {L : Set (X → ℝ)} {r : ℕ → ℝ}
    {a : ℝ} (h : SelectedApproximate A T ν L r a)
    (g : ℕ → I) (hg : ∀ n i, g n ∈ restricted S T n i) :
    let B := A.extendFit fun n _ _ => g n
    (∀ α n, B.rejection α n = A.rejection α n) ∧
      ∀ᶠ n in atTop, ∀ i z, B.fit n i z ∈ restricted S T n i ∧
        A.objective i z (B.fit n i z) ≤ A.objective i z (g n) +
          r n * Regularization.penalty ν L D z (g n) + a/n := by
  refine ⟨Rule.extended_rejection _ A, ?_⟩
  filter_upwards [h.near_comparison] with n hn
  exact fun i z => hn i z _ (hg n i)

/-- The same C₁ controls the squared criterion, its n multiple and the square root. -/
theorem combined_slack {q u p v r K M C : ℝ} {n : ℕ}
    (hn : 0 < n) (hr : 0 ≤ r) (hk : r ≤ K/n) (hp : 0 ≤ p)
    (hv : 0 ≤ v) (hm : v ≤ M) (hu : 0 ≤ u) (hc : 0 < C)
    (h : q + r*p ≤ u + r*v + C/n) :
    q ≤ u + (K*M + C)/n ∧ n * q ≤ n * u + (K*M + C) ∧
      Real.sqrt q ≤ Real.sqrt u + Real.sqrt (K*M + C) / Real.sqrt n := by
  have hk' := hr.trans hk
  have hK : 0 ≤ K := by simpa using (le_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hk'
  have hM := hv.trans hm
  have ht : q ≤ u + (K*M + C)/n := by
    have hh := (le_add_of_nonneg_right (mul_nonneg hr hp)).trans h
    rw [add_div,← add_assoc,← div_mul_eq_mul_div]
    exact hh.trans (add_le_add_left (add_le_add_right (mul_le_mul hk hm hv hk') _) _)
  refine ⟨ht,?_,?_⟩
  · have hl := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg n)
    rwa [mul_add,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)] at hl
  · have hh := root_slack hu (by positivity) ht
    rwa [Real.sqrt_div (by positivity)] at hh

end AHT.ACReview

namespace AHT.ACReview
open NPQIV

variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    {S : RES.Scan P} {D : Design I X W Z} {A : Rule S D}

/-- Interpret a measurable random function via joint evaluation in the
sample and argument. Only the selected values must agree. -/
theorem selected_values_of_joint
    (h : ∀ n i, ∃ g : ((Fin n → Z) × X) → ℝ, Measurable g ∧
      ∀ z, i ∈ S.slots n (A.singular n z) → ∀ x, g (z,x) = D.eval (A.fit n i z) x) :
    A.MeasurableSelectedValues := by
  intro n i k
  obtain ⟨g,hg,he⟩ := h n i
  exact ⟨_,hg.comp (measurable_id.prodMk (D.x_meas.comp (measurable_pi_apply k))),
    fun z hz => he z hz _⟩

/-- In particular this is automatic for measurable coefficients on a
deterministic measurable finite series, with a dimension varying by slot. -/
theorem selected_values_of_series (d : ℕ → ℕ → ℕ)
    (b : ∀ n i, Fin (d n i) → X → ℝ)
    (c : ∀ n i, Fin (d n i) → (Fin n → Z) → ℝ)
    (hb : ∀ n i j, Measurable (b n i j)) (hc : ∀ n i j, Measurable (c n i j))
    (hf : ∀ n i z, i ∈ S.slots n (A.singular n z) →
      ∀ x, D.eval (A.fit n i z) x = ∑ j, c n i j z * b n i j x) :
    A.MeasurableSelectedValues := by
  apply selected_values_of_joint
  intro n i
  refine ⟨fun p => ∑ j, c n i j p.1 * b n i j p.2, ?_,fun z hz x => (hf n i z hz x).symm⟩
  exact Finset.measurable_sum _ fun j _ =>
    ((hc n i j).comp measurable_fst).mul ((hb n i j).comp measurable_snd)

end AHT.ACReview

namespace AHT.ACReview
open Common.Pairing Common.Pairing.Tree Common.Pairing.Tree.Joint

theorem prefix_nodes (B h : ℕ) : nodes B h = ∑ i ∈ Finset.range h, B^i := by
  induction h with
  | zero => simp [nodes]
  | succ h ih =>
    rw [nodes,ih,Finset.sum_range_succ',Finset.mul_sum]
    simp only [pow_succ',pow_zero,add_comm]

/-- The exact coefficient in the paper, with permutation labels and a
separate law index for each of the k arguments in the supremum. -/
theorem paper_recursion {ι K V : Type} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [Fintype K] [MeasurableSpace (Equiv.Perm ι)] [TopologicalSpace (Equiv.Perm ι)]
    [DiscreteTopology (Equiv.Perm ι)] [BorelSpace (Equiv.Perm ι)]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {P : Submodule ℝ C(Forest K ι (Equiv.Perm ι),ℝ)}
    (e : P ≃L[ℝ] V) (hs : JointStable P) :
    ∃ h : ℕ, 0 < h ∧ ∃ δ ρ : ℝ, 0 < δ ∧ 0 < ρ ∧ ρ < 1 ∧
    ∀ G : Set (Tree ι (Equiv.Perm ι)), MeasurableSet G → ∀ p : ℝ, 0 ≤ p → p < 1 →
    ∀ j : ℕ, Success G p j → ∀ t : ℝ, 0 < t → t < δ →
      let B := Fintype.card ι
      let N := Fintype.card K * ∑ i ∈ Finset.range h, B^i
      q e G j t ≤ ((1-p)⁻¹)^N * (1-((Nat.factorial B : ℝ)⁻¹)^N) * q e G j (t/ρ) := by
  simpa only [gamma,Joint.cost,prefix_nodes,Fintype.card_perm] using recursion e hs

/-- The extra constructor records a proof by anchoring. It imposes exactly
the original proper-subset condition on an additive representation. -/
theorem blocks_iff {n : ℕ} {K : Type*} (t : K → Finset (Fin n)) :
    AHT.Examples.Additive.Blocks t ↔ ∀ k, t k ≠ Finset.univ := by
  refine ⟨?_, .additive⟩
  intro h
  cases h with
  | additive ht => exact ht
  | partialLinear S hs hn ht =>
    intro k hk
    rcases ht k with h | h
    · rw [hk] at h
      exact hn (Finset.Subset.antisymm (Finset.subset_univ _) h)
    · obtain ⟨i,hi⟩ := hs
      exact Finset.mem_compl.mp (h (by rw [hk]; exact Finset.mem_univ i)) hi

end AHT.ACReview
