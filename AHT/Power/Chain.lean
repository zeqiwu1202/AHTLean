import AHT.Power.BracketEntropy
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Representatives, moment directions and the finite chain

The argument works in any normed additive group. Representatives are picked
inside the shell whenever the node intersects the shell. The default choice
in other nodes only permits indexing the directions by the entire partition.
-/

namespace AHT.Power

noncomputable section

variable {X E : Type*} [MeasurableSpace X] {H : Set (X → ℝ)}
  [NormedAddCommGroup E] {R F ε q D : ℝ}

def shell (μ : H → E) (R : ℝ) : Set H := {f | R / 2 < ‖μ f‖ ∧ ‖μ f‖ ≤ R}

def MomentLipschitz (μ : H → E) (F : ℝ) : Prop :=
  ∀ (f g : H) (δ : ℝ), (∀ x, |f.val x - g.val x| ≤ δ) → ‖μ f - μ g‖ ≤ F * δ

def scale (R : ℝ) (i : ℕ) := R / 8 * eta i

theorem eta_add (k i : ℕ) : eta (k+i) = eta k * eta i := pow_add _ k i

theorem scale_pos (hR : 0 < R) (i : ℕ) : 0 < scale R i :=
  mul_pos (by positivity) (eta_pos i)

theorem scale_succ (R : ℝ) (i : ℕ) : scale R (i+1) = scale R i / 2 := by
  rw [scale, scale, eta_succ]; ring

theorem end_level (hε : 0 < ε) (h1 : ε ≤ R / 8) :
    ∃ L, ε / 2 ≤ scale R L ∧ scale R L < ε := by
  have hp : 0 < R / 8 := hε.trans_le h1
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hp) (by norm_num : (2⁻¹ : ℝ) < 1)
  have hex : ∃ L, scale R L < ε := ⟨n, (lt_div_iff₀' hp).mp hn⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  generalize hk : Nat.find hex = k
  cases k with
  | zero => simp only [scale,eta,pow_zero,mul_one]; linarith
  | succ k =>
    have ht := le_of_not_gt (Nat.find_min hex (show k < Nat.find hex by omega))
    rw [scale_succ]
    linarith

/-- The starting width is within a factor of two of the desired width. -/
structure Start (F R : ℝ) (k : ℕ) : Prop where
  hi : eta k ≤ R / (8 * (1+F))
  lo : R / (8 * (1+F)) < 2 * eta k

theorem start_level (hF : 0 ≤ F) (hR : 0 < R) (hb : R ≤ 2) : ∃ k, Start F R k := by
  have hd : 0 < 8 * (1+F) := by positivity
  obtain ⟨k,hk,hk'⟩ := dyadic_scale (div_pos hR hd) ((div_le_iff₀ hd).mpr (by linarith))
  exact ⟨k,hk,hk'⟩

theorem Start.width {k : ℕ} (hs : Start F R k) (hF : 0 ≤ F) (i : ℕ) :
    F * eta (k+i) ≤ scale R i := by
  have hi := (le_div_iff₀ (by positivity : 0 < 8 * (1+F))).mp hs.hi
  rw [eta_add, ← mul_assoc, scale]
  exact mul_le_mul_of_nonneg_right (by linarith [eta_pos k]) (eta_pos i).le

theorem Start.log_card {k : ℕ} (hs : Start F R k) (hR : 0 < R) (hF : 0 ≤ F)
    (hD : 0 ≤ D) (hq : 0 < q) (T : Tree H)
    (ht : ∀ j, Real.log (Fintype.card (T.Node j)) ≤ D * eta j ^ (-q)) (i : ℕ) :
    Real.log (Fintype.card (T.Node (k+i))) ≤ D * (2 * (1+F)) ^ q * scale R i ^ (-q) := by
  have hp : 0 < 2 * (1+F) := by positivity
  have hl := (div_lt_iff₀ (by positivity : 0 < 8 * (1+F))).mp hs.lo
  have he : scale R i / (2 * (1+F)) ≤ eta (k+i) := by
    rw [div_le_iff₀ hp, scale, eta_add, mul_right_comm (eta k)]
    exact mul_le_mul_of_nonneg_right (by linarith) (eta_pos i).le
  have hu := Real.rpow_le_rpow_of_nonpos (div_pos (scale_pos hR i) hp) he (neg_nonpos.mpr hq.le)
  rw [div_eq_mul_inv, Real.mul_rpow (scale_pos hR i).le (inv_nonneg.mpr hp.le),
    Real.inv_rpow hp.le, Real.rpow_neg hp.le, inv_inv, mul_comm] at hu
  rw [mul_assoc]
  exact (ht _).trans (mul_le_mul_of_nonneg_left hu hD)

namespace Tree

variable (T : Tree H) (S : Set H) (μ : H → E)

theorem exists_select (k : ℕ) (t : T.Node k) :
    ∃ g : H, T.node k g = t ∧ ((∃ f ∈ S, T.node k f = t) → g ∈ S) := by
  by_cases h : ∃ f ∈ S, T.node k f = t
  · obtain ⟨f,hf,hf'⟩ := h
    exact ⟨f,hf',fun _ => hf⟩
  · exact ⟨T.rep k t,T.node_rep k t,fun hh => (h hh).elim⟩

def pick (k : ℕ) (f : H) := Classical.choose (T.exists_select S k (T.node k f))

theorem node_pick (k : ℕ) (f : H) : T.node k (T.pick S k f) = T.node k f :=
  (Classical.choose_spec (T.exists_select S k _)).1

theorem pick_mem (k : ℕ) {f : H} (hf : f ∈ S) : T.pick S k f ∈ S :=
  (Classical.choose_spec (T.exists_select S k _)).2 ⟨f,hf,rfl⟩

theorem pick_eq {k : ℕ} {f g : H} (h : T.node k f = T.node k g) :
    T.pick S k f = T.pick S k g := by simp only [pick, h]

theorem approx (hl : MomentLipschitz μ F) (k : ℕ) (f : H) :
    ‖μ f - μ (T.pick S k f)‖ ≤ F * eta k :=
  hl _ _ _ (T.cell_diameter (T.node_pick S k f).symm)

theorem increment (hl : MomentLipschitz μ F) (k : ℕ) (f : H) :
    ‖μ (T.pick S (k+1) f) - μ (T.pick S k f)‖ ≤ F * eta k :=
  hl _ _ _ (T.cell_diameter ((T.ancestor_eq (Nat.le_succ k)
    (T.node_pick S (k+1) f)).trans (T.node_pick S k f).symm))

/-- One initial direction, then one difference per occupied child. -/
def step (k : ℕ) : ℕ → H → E
  | 0, f => μ (T.pick S k f)
  | i+1, f => μ (T.pick S (k+i+1) f) - μ (T.pick S (k+i) f)

theorem step_eq {k i : ℕ} {f g : H} (h : T.node (k+i) f = T.node (k+i) g) :
    T.step S μ k i f = T.step S μ k i g := by
  cases i with
  | zero => exact congrArg μ (T.pick_eq S h)
  | succ i =>
    rw [← Nat.add_assoc] at h
    have ha := T.ancestor_eq (Nat.le_succ (k+i)) h
    simp only [step, T.pick_eq S h, T.pick_eq S ha]

theorem step_norm {k : ℕ} (hs : Start F R k) (hF : 0 ≤ F) (hl : MomentLipschitz μ F)
    (i : ℕ) {f : H} (hf : f ∈ shell μ R) :
    ‖T.step (shell μ R) μ k i f‖ ≤ 8 * scale R i := by
  cases i with
  | zero =>
    have hi := (T.pick_mem (shell μ R) k hf).2
    simp only [step, scale, eta, pow_zero, mul_one]
    linarith
  | succ i =>
    have hp : 0 < R := by linarith [hf.1,hf.2]
    rw [step, scale_succ]
    exact (T.increment _ μ hl _ f).trans ((hs.width hF i).trans (by linarith [scale_pos hp i]))

theorem sum_step (k L : ℕ) (f : H) :
    ∑ i ∈ Finset.range (L+1), T.step S μ k i f = μ (T.pick S (k+L) f) := by
  rw [Finset.sum_range_succ']
  have h := Finset.sum_range_sub (fun i => μ (T.pick S (k+i) f)) L
  exact (congrArg (· + μ (T.pick S k f)) h).trans (sub_add_cancel _ _)

theorem decomposition (k L : ℕ) (f : H) :
    μ f = ∑ i ∈ Finset.range (L+1), T.step S μ k i f +
      (μ f - μ (T.pick S (k+L) f)) := by
  rw [T.sum_step, add_sub_cancel]

end Tree
end
end AHT.Power
