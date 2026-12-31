import AHT.Common.Pairing.Coefficients

/-! # Forward and reverse local matrices on the actual unit cubes -/

namespace AHT.Common.Pairing.Grid
noncomputable section

open MeasureTheory AHT.Common.Support AHT.LowerBound.Bump Tree Matrix

variable {d d' q r κ κ' m n : ℕ} {ι K : Type}
    (e : ι ≃ (Fin d → Fin q)) (hq : 1 < q)
    (g : ι ≃ (Fin d' → Fin r)) (hr : 1 < r)
    [Fintype K]

/-- The distinguished coordinate is the constant function. -/
def FreeOn (κ : ℕ) (path : K → List ι) (f : Fin n → Point d → ℝ) :=
  ∃ (j : Fin n) (B : K → Matrix (Axis d κ) (Fin n) ℝ),
    (∀ᵐ x ∂uniformCube d, f j x = 1) ∧
    (∀ i b, Represents (f b ∘ inCell e (path i)) (fun k => B i k b)) ∧
    FreeCoefficients B (Pi.single j 1)

def TestOn (κ : ℕ) (path : K → List ι) (f : Fin n → Point d → ℝ) :=
  ∃ (j : Fin n) (B : K → Matrix (Axis d κ) (Fin n) ℝ),
    (∫ x, f j x ∂uniformCube d) ≠ 0 ∧
    (∀ i b, Represents (f b ∘ inCell e (path i)) (fun k => B i k b)) ∧
    TestCoefficients B

variable [MeasurableSpace ι] [Fintype ι] [Nonempty ι] [MeasurableSingletonClass ι]
    [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace (Equiv.Perm ι)] [DiscreteTopology (Equiv.Perm ι)]

theorem form_left_one (t : PermTree ι) {f : Point d → ℝ} {h : Point d' → ℝ}
    (hf : ∀ᵐ x ∂uniformCube d, f x = 1) (hh : Measurable h) :
    form e hq g hr f h t = ∫ x, h x ∂uniformCube d' := by
  let F := pairing e hq g hr t
  rw [← F.forward.map_eq,integral_map F.forward.measurable.aemeasurable hh.aestronglyMeasurable]
  exact integral_congr_ae (hf.mono fun x hx => by simp only [hx,mul_one,F])

theorem form_right_one (t : PermTree ι) {f : Point d → ℝ} {h : Point d' → ℝ}
    (hh : ∀ᵐ x ∂uniformCube d', h x = 1) :
    form e hq g hr f h t = ∫ x, f x ∂uniformCube d := by
  apply integral_congr_ae
  filter_upwards [(pairing e hq g hr t).forward.quasiMeasurePreserving.ae hh] with x hx
  simp only [hx,one_mul]

variable [Nonempty K] [DecidableEq ι] (path : K → List ι)
    (hi : Function.Injective path) {s : ℕ} (hp : ∀ i, (path i).length = s)

include hi hp in
theorem forward_variation {f : Fin n → Point d → ℝ} {h : Fin m → Point d' → ℝ}
    (hf : ∀ b, Admissible (f b)) (hh : ∀ a, Admissible (h a))
    (hm : 2 * n ≤ m)
    (hb : FreeOn e κ path f)
    (ha : ∀ t : PermTree ι, TestOn g κ' (partner t ∘ path) h) :
    FullVariation path (moment (κ := κ) (κ' := κ') e g) Finset.univ.toList
      (localMatrix e hq g hr f h) := by
  let w := ((Fintype.card ι : ℝ)⁻¹)^s
  apply variation_of_coefficients _ _ _ _ Matrix.toLin' (w := w) (by unfold w; positivity) hm
  intro t
  obtain ⟨j,B,hj,hB,hb⟩ := hb
  obtain ⟨k,A,hk,hA,ha⟩ := ha t
  obtain ⟨M,hM⟩ := matrix_graft e hq g hr hf hh t path hi hp (fun i => (A i)ᵀ) B hA hB
  refine ⟨M,fun i => (A i)ᵀ,B,Pi.single j 1,by simpa only [transpose_transpose] using ha,
    hb,?_,fun y v => ?_⟩
  · rw [Matrix.mulVec_single_one]
    intro he
    have h0 := congrFun he k
    change form e hq g hr (f j) (h k) t = 0 at h0
    exact hk ((form_left_one e hq g hr t hj (hh k).1).symm.trans h0)
  · simp only [hM,Matrix.add_mulVec,Matrix.sum_mulVec,← Matrix.mulVec_mulVec]
    rfl

include hi hp in
theorem reverse_variation {f : Fin m → Point d → ℝ} {h : Fin n → Point d' → ℝ}
    (hf : ∀ b, Admissible (f b)) (hh : ∀ a, Admissible (h a))
    (hm : 2 * n ≤ m)
    (ha : TestOn e κ path f)
    (hb : ∀ t : PermTree ι, FreeOn g κ' (partner t ∘ path) h) :
    FullVariation path (moment (κ := κ) (κ' := κ') e g) Finset.univ.toList
      (fun t => (localMatrix e hq g hr f h t)ᵀ) := by
  let w := ((Fintype.card ι : ℝ)⁻¹)^s
  apply variation_of_coefficients _ _ _ _ reverse (w := w) (by unfold w; positivity) hm
  intro t
  obtain ⟨j,B,hj,hB,hb⟩ := hb t
  obtain ⟨k,A,hk,hA,ha⟩ := ha
  obtain ⟨M,hM⟩ := matrix_graft e hq g hr hf hh t path hi hp (fun i => (B i)ᵀ) A hB hA
  refine ⟨Mᵀ,fun i => (A i)ᵀ,B,Pi.single j 1,by simpa only [transpose_transpose] using ha,
    hb,?_,fun y v => ?_⟩
  · rw [Matrix.mulVec_single_one]
    intro he
    have h0 := congrFun he k
    change form e hq g hr (f k) (h j) t = 0 at h0
    exact hk ((form_right_one e hq g hr t hj).symm.trans h0)
  · simp only [hM,transpose_add,transpose_sum,transpose_mul,transpose_smul,transpose_transpose,
      Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.add_mulVec,Matrix.sum_mulVec,← Matrix.mulVec_mulVec]
    rfl

end
end AHT.Common.Pairing.Grid
