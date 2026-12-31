import AHT.Main.Adaptive
import AHT.Size.Rejection

/-! Assembly of the uniform size, power and risk conclusions. -/
open Filter Topology MeasureTheory Real
noncomputable section
namespace AHT.Adaptive
variable {P Z : Type*} [MeasurableSpace Z] (A : Adaptive Z) (M : Problem P Z)

/-- Link a null coupling to the observable test by equality of rejection
probabilities. The coupling itself may live on an extension. -/
theorem size_reduction [Nonempty M.null] (E : ℕ → M.null → Size.Experiment)
    (G : M.null → Size.Grid) {α : ℝ} (ha : 0 < α)
    (inputs : ∀ p : ℕ → M.null, Size.Inputs (fun n => E n (p n)) (Size.along G p))
    (link : ∀ n p, (E n p).rejectionProb (G p) n α = (M.sample p.val n).real (A.rejection n)) :
    limsup (fun n => M.size (A.test n)) atTop ≤ α := by
  have he (n : ℕ) :
      M.size (A.test n) = ⨆ p : M.null, (E n p).rejectionProb (G p) n α := by
    unfold Problem.size iSup
    congr 1
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p,hp⟩, (link n ⟨p,hp⟩).trans (Test.mean_event _ _ _).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨p, p.property, (Test.mean_event _ _ _).trans (link n p).symm⟩
  simp_rw [he]
  exact Size.size_uniform E G inputs ha

/-- A fixed comparison at one deterministic dimension. The two good
events can be dependent and need not be measurable individually. -/
theorem power_reduction (δ : ℕ → ℝ) (i : ℕ → ℕ) (J : ℕ → ℝ)
    (signal : ∀ n, P → A.H n (i n) → ℝ)
    {a b C c r m₀ : ℝ} (ha : 0 < a) (hc : 0 < c) (hr : 0 < r)
    (hd : ∀ᶠ n in atTop, 0 ≤ δ n)
    (growth : ∀ᶠ n in atTop, a * band n ≤ (n / √(J n)) * δ n ^ 2)
    (sep : ∀ m > 0, ∀ᶠ n in atTop, ∀ p ∈ M.alternative (m * δ n / r),
      ∀ h, (m-C) * δ n ≤ signal n p h)
    (selected : ∀ m > 0, M.high (fun n => M.alternative (m * δ n / r))
      (fun n _ => {x | x ∈ A.selected n (i n) ∧ A.critical n (i n) x ≤ b * band n}))
    (stat : ∀ m > 0, m₀ ≤ m → M.high (fun n => M.alternative (m * δ n / r))
      (fun n p => {x | ∀ h, c * (n / √(J n)) * (signal n p h)^2 ≤ A.stat n (i n) x h})) :
    ∃ L > 0, Tendsto (fun n => M.miss (A.test n) (L * δ n)) atTop (𝓝 0) := by
  obtain ⟨m, hm, hm₀, hC, hsep⟩ := choose_constant ha hc b C m₀
  refine ⟨m / r, div_pos hm hr, ?_⟩
  simp_rw [div_mul_eq_mul_div]
  apply M.miss_tendsto A.test _ A.binary
  apply M.high_mono (M.high_inter (selected m hm) (stat m hm hm₀))
  filter_upwards [hd, growth, sep m hm, band_pos] with n hδ hg hs ht
  intro p hp
  rw [A.test_eq]
  rintro x ⟨⟨hx, hq⟩, hw⟩
  exact ⟨i n, hx, beats_critical hc ht (by positivity) hδ hC hsep hg
    (hs p hp (A.fit n (i n) x)) (hw (A.fit n (i n) x)) hq⟩

theorem risk_reduction (δ : ℕ → ℝ) {α : ℝ}
    (hs : limsup (fun n => M.size (A.test n)) atTop ≤ α)
    (hp : ∃ L > 0, Tendsto (fun n => M.miss (A.test n) (L * δ n)) atTop (𝓝 0)) :
    ∃ L > 0, Tendsto (M.power A.test (fun n => L * δ n)) atTop (𝓝 1) ∧
      limsup (fun n => M.risk (A.test n) (L * δ n)) atTop ≤ α := by
  obtain ⟨L, hl, hm⟩ := hp
  exact ⟨L, hl, M.power_tendsto A.test _ hm, M.risk_limsup A.test _ hs hm⟩

end AHT.Adaptive
