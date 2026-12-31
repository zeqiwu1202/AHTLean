import AHT.Size.FamilySize

/-! # Constructing the common deterministic comparator without attainment -/

open Filter MeasureTheory Real
noncomputable section
namespace AHT.Size.Comparator

variable {ι H X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {μ : ι → Measure Z} [∀ p, IsProbabilityMeasure (μ p)] {D : Design H X W Z}

def constant (S : RES.Scan ι) :=
  (log (1 + (S.d:ℝ)) / log 2) / (20 * (1 + 2 * ((S.d - S.e : ℕ):ℝ) / S.d))

theorem positive (S : RES.Scan ι) : 0 < constant S := by
  have hd : (0:ℝ) < S.d := by exact_mod_cast S.hd
  exact div_pos (div_pos (log_pos (by linarith)) (log_pos (by norm_num))) (by positivity)

def base (S : RES.Scan ι) (n : ℕ) := max 1 ⌊constant S * (n:ℝ)^(2/3:ℝ)⌋₊

def dimension (S : RES.Scan ι) (n i : ℕ) :=
  max (S.J n i) ⌊constant S * (n:ℝ)^(2/3:ℝ)⌋₊

theorem included (S : RES.Scan ι) (n i : ℕ) : base S n ≤ dimension S n i :=
  max_le_max (S.Jpos n i) le_rfl

theorem lower (S : RES.Scan ι) (n : ℕ) :
    constant S / 2 * (n:ℝ)^(2/3:ℝ) ≤ (base S n : ℝ) := by
  have h : (1:ℝ) ≤ base S n := by exact_mod_cast (le_max_left _ _ : 1 ≤ base S n)
  have h' : (⌊constant S * (n:ℝ)^(2/3:ℝ)⌋₊ : ℝ) ≤ base S n :=
    Nat.cast_le.mpr (le_max_right _ _)
  linarith [Nat.lt_floor_add_one (constant S * (n:ℝ)^(2/3:ℝ))]

theorem scaled (S : RES.Scan ι) {n : ℕ} (hn : 0 < n) :
    (base S n : ℝ)^(-(3/4:ℝ)) ≤ (constant S / 2)^(-(3/4:ℝ)) / √(n:ℝ) := by
  have hp := positive S
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  refine (rpow_le_rpow_of_nonpos (by positivity) (lower S n) (by norm_num :
    -(3/4:ℝ) ≤ 0)).trans_eq ?_
  rw [mul_rpow (by positivity) (by positivity), ← rpow_mul hx.le,
    show (2/3:ℝ)*(-(3/4:ℝ)) = -(1/2:ℝ) by norm_num, rpow_neg hx.le, ← sqrt_eq_rpow, ← div_eq_mul_inv]

/-- The second inequality of the sieve approximation assumption is
stated with an infimum over each nonempty restricted sieve. -/
structure Sieves (D : Design H X W Z) (μ : ι → Measure Z)
    [∀ p, IsProbabilityMeasure (μ p)] (T : ℕ → Set H) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  nonempty : ∀ k, 1 ≤ k → (T k).Nonempty
  nested : ∀ k l, 1 ≤ k → k ≤ l → T k ⊆ T l
  infimum : ∀ p k, 1 ≤ k → sInf ((fun h => ‖D.moment (μ p) h‖) '' T k) ≤ C * (k:ℝ)^(-(3/4:ℝ))

variable {T : ℕ → Set H} {C : ℝ}

theorem Sieves.comparator (s : Sieves D μ T C) (p : ι) (k : ℕ) (hk : 1 ≤ k) :
    ∃ h ∈ T k, ‖D.moment (μ p) h‖ ≤ (C+1) * (k:ℝ)^(-(3/4:ℝ)) := by
  have hp : 0 < (k:ℝ)^(-(3/4:ℝ)) := by positivity
  obtain ⟨_, ⟨h, hh, rfl⟩, hu⟩ := exists_lt_of_csInf_lt ((s.nonempty _ hk).image _)
    ((s.infimum p k hk).trans_lt (show C * (k:ℝ)^(-(3/4:ℝ)) < (C+1) * (k:ℝ)^(-(3/4:ℝ))
      by linarith))
  exact ⟨h, hh, hu.le⟩

def select (S : RES.Scan ι) (s : Sieves D μ T C) (n : ℕ) (p : ι) :=
  Classical.choose (s.comparator p (base S n) (le_max_left _ _))

theorem member (S : RES.Scan ι) (s : Sieves D μ T C) (n : ℕ) (p : ι) (i : ℕ) :
    select S s n p ∈ T (dimension S n i) :=
  s.nested _ _ (le_max_left _ _) (included S n i)
    (Classical.choose_spec (s.comparator p (base S n) (le_max_left _ _))).1

def scale (S : RES.Scan ι) (C : ℝ) := (C+1) * (constant S / 2)^(-(3/4:ℝ))

theorem bound (S : RES.Scan ι) (s : Sieves D μ T C) {n : ℕ} (hn : 0 < n) (p : ι) :
    ‖D.moment (μ p) (select S s n p)‖ ≤ scale S C / √(n:ℝ) := by
  rw [scale, mul_div_assoc]
  exact (Classical.choose_spec (s.comparator p (base S n) (le_max_left _ _))).2.trans
    (mul_le_mul_of_nonneg_left (scaled S hn) (add_nonneg s.nonneg zero_le_one))

end AHT.Size.Comparator
