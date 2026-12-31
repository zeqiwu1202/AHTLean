import AHT.RES.MatrixEvent

/-! Restrict the scan and the complete dictionary family to a class of laws.
The empirical rule itself does not use the law-specific crossing indices. -/
noncomputable section
open MeasureTheory
namespace AHT.RES
variable {P Q Z : Type*} [MeasurableSpace Z] {μ : P → Measure Z}

def Scan.reindex (S : Scan P) (f : Q → P) : Scan Q where
  d := S.d
  e := S.e
  K := S.K
  σ p := S.σ (f p)
  a := S.a
  C := S.C
  ρ := S.ρ
  D := S.D
  c := S.c
  B := S.B
  hd := S.hd
  ha := S.ha
  hC := S.hC
  hρ := S.hρ
  ρ_lt := S.ρ_lt
  hD := S.hD
  hc := S.hc
  hB := S.hB
  extra := S.extra
  size := S.size
  lower p := S.lower (f p)
  upper p := S.upper (f p)

variable {S : Scan P}

def Family.reindex (G : Family S μ) (f : Q → P) : Family (S.reindex f) (μ ∘ f) where
  D := G.D
  pos := G.pos
  retained := G.retained
  nonempty := G.nonempty
  dict n p := G.dict n (f p)
  pop n p := G.pop n (f p)
  sample n p := G.sample n (f p)
  singular n p := G.singular n (f p)

theorem Scan.all_slots (S : Scan P)
    (mon : ∀ i j, 0 < i → i ≤ j → S.K i ≤ S.K j) {n : ℕ} (h : S.k n 0 < n)
    (f : ℕ → ℝ) : S.slots n f = Finset.range (S.cutoff n f) := by
  classical
  have he : ∀ i j, i ≤ j → S.k n i ≤ S.k n j :=
    fun i j hi => mon _ _ (S.Jpos n i) ((S.Jmono n).monotone hi)
  apply Finset.filter_true_of_mem
  intro i hi
  have hu := Finset.mem_range.mp hi
  unfold cutoff at hu
  split at hu
  · rename_i ha
    exact (he _ _ hu.le).trans_lt (Nat.find_spec ha).2.1
  · have hk : S.k n (S.bar n) < n :=
      Nat.findGreatest_spec (P := fun j => S.k n j < n) (Nat.zero_le n) h
    exact (he _ _ (Nat.le_of_lt_succ hu)).trans_lt hk

theorem Scan.eventually_all_slots (S : Scan P)
    (mon : ∀ i j, 0 < i → i ≤ j → S.K i ≤ S.K j) :
    ∀ᶠ n in Filter.atTop, ∀ f, S.slots n f = Finset.range (S.cutoff n f) := by
  have hroot : Filter.Tendsto (fun n : ℕ => Real.sqrt (n:ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [start_order S.hd S.e,log_power_small (prefactor S.d S.e) (1/2)
    (by norm_num : (0:ℝ) < 1/2),hroot.eventually (Filter.eventually_gt_atTop S.D),
    Filter.eventually_gt_atTop 0] with n ho hl hr hn
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hl
  have h0 : (S.J n 0 : ℝ) ≤ Real.sqrt (n:ℝ) := by
    rw [Jreal,pow_zero,mul_one]; exact ho.2.trans hl
  have hk : (S.k n 0 : ℝ) < n := calc
    _ ≤ S.D * S.J n 0 := S.few ..
    _ ≤ S.D * Real.sqrt (n:ℝ) := mul_le_mul_of_nonneg_left h0 S.hD.le
    _ < Real.sqrt (n:ℝ) * Real.sqrt (n:ℝ) := mul_lt_mul_of_pos_right hr (by positivity)
    _ = _ := Real.mul_self_sqrt (by positivity)
  exact S.all_slots mon (by exact_mod_cast hk)

end AHT.RES
