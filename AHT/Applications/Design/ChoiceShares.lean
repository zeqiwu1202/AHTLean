import AHT.Applications.Design.Nested
import AHT.Applications.Design.Outside

/-! The paper's normalization, with a singleton outside segment. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal ENNReal Topology
namespace AHT.Applications.Design.Gumbel

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {I G : Type} [Fintype I] [DecidableEq I] {r : ℝ}
  {e : Option I → Ω → ℝ} {g : I → G}

theorem ordinary (h : Draws μ e) (v : I → ℝ) (i : I) :
    μ.real (choose (utilities (OwnPrice.outside v) e) (some i)) = Logit.share v i := by
  rw [logit h,Fintype.sum_option]
  simp only [OwnPrice.outside,exp_zero,Logit.share,Logit.scale]

def signal (g : I → G) (v : I → ℝ) (z : G → ℝ) (b : ℝ) : Option I → ℝ
  | none => b
  | some i => v i + z (g i)

theorem normal (h : Draws μ e) (hr : r < 1) (g : I → G) (v : I → ℝ)
    (z : G → ℝ) (b : ℝ) (i : I) :
    μ.real (choose (fun j ω => signal g v z b j + (1-r)*e j ω) (some i)) =
      Logit.normal g v r z b i := by
  let u := signal g v z b
  have hs := sub_pos.mpr hr
  have he : choose (fun j ω => u j + (1-r)*e j ω) (some i) =
      choose (utilities (fun j => u j/(1-r)) e) (some i) := by
    ext ω
    simp only [choose,mem_setOf_eq,utilities]
    apply forall_congr'
    intro j
    field_simp
  rw [he,logit h,Fintype.sum_option]
  rfl

variable [Fintype G] [DecidableEq G]

omit [Fintype G] [DecidableEq I] in
theorem group_some (g : I → G) (v : I → ℝ) (r : ℝ) (a : G) :
    within (Option.map g) (1-r) (OwnPrice.outside v) (some a) =
    Logit.denominator g v r a := by
  simp [within,Logit.denominator,Finset.sum_filter,Fintype.sum_option,OwnPrice.outside]

omit [Fintype G] [DecidableEq I] in
theorem group_none (g : I → G) (v : I → ℝ) (r : ℝ) :
    within (Option.map g) (1-r) (OwnPrice.outside v) none = 1 := by
  simp [within,Finset.sum_filter,Fintype.sum_option,OwnPrice.outside]

theorem segmented {ν : Option G → Measure ℝ} [∀ a, IsProbabilityMeasure (ν a)]
    (h : Draws μ e) (hr : r < 1) (hg : Function.Surjective g)
    (hν : ∀ a, Component (ν a) (1-r)) (v : I → ℝ) (i : I) :
    ((Measure.pi ν).prod μ).real
      (choose (scores (Option.map g) (1-r) (OwnPrice.outside v) e) (some i)) =
        Logit.nested g v r i := by
  have hsur : Function.Surjective (Option.map g) := by
    rintro (_|a)
    · exact ⟨none,rfl⟩
    obtain ⟨j,hj⟩ := hg a
    exact ⟨some j,by simp [hj]⟩
  rw [nested h (sub_pos.mpr hr) hsur hν,inclusive,Fintype.sum_option,group_none]
  simp only [Option.map_some,group_some,Real.one_rpow,show (1:ℝ)-r-1 = -r by ring,
    Logit.nested,OwnPrice.outside]

end AHT.Applications.Design.Gumbel
