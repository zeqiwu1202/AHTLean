import AHT.Applications.Engel.Diagonal
import AHT.Applications.Engel.Bonferroni

/-! Quantile Engel p-value bounds for each dimension. The same proof works
for exogenous and instrumental-variable fits. -/
noncomputable section
open MeasureTheory Set AHT.Size
open scoped RealInnerProductSpace
namespace AHT.Applications.Engel.Quantile
open Real
variable {T E : Type} [Fintype T] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n : T → ℕ} (z : ∀ t, Fin (n t) → E) (y : ∀ t, Fin (n t) → Bool)
  (τ : ℝ)

def normalizer (J : ℕ) := τ*(1-τ)*√(8*(J:ℝ))

def observed (J : ℕ) := (criterion n (moment z y τ) - diag z y τ) / normalizer τ J

def upper (J : ℕ) (c : T → E) (Q : ℝ) := (Q - bound z τ c Q) / normalizer τ J

theorem upper_bound (hn : ∀ t, 0 < n t) (hτ : τ ∈ Ioo (0:ℝ) 1)
    {J : ℕ} (hJ : 0 < J) (c : T → E) {Q : ℝ} (hQ : criterion n (moment z y τ) ≤ Q) :
    observed z y τ J ≤ upper z τ J c Q := by
  have hp : 0 < normalizer τ J :=
    mul_pos (mul_pos hτ.1 (sub_pos.mpr hτ.2)) (by positivity)
  exact div_le_div_of_nonneg_right (sub_le_sub hQ (diagonal_bound z y τ hn c hQ)) hp.le

/-- Each restriction only removes patterns from a finite set of Boolean vectors. -/
theorem unpenalized_minimum {H : Type} {S : Set H} (hs : S.Nonempty)
    (below : H → ∀ t, Fin (n t) → Bool) :
    ∃ fit ∈ S, IsMinOn (fun h => criterion n (moment z (below h) τ)) S fit := by
  let Q := fun b => criterion n (moment z b τ)
  have h : (Q '' (below '' S)).Finite := (finite_range Q).subset (image_subset_range ..)
  obtain ⟨_, ⟨_,⟨x,hx,rfl⟩,rfl⟩,hm⟩ := h.isCompact.exists_isMinOn
    ((hs.image below).image Q) continuous_id.continuousOn
  exact ⟨x,hx,fun y hy => hm ⟨_,⟨y,hy,rfl⟩,rfl⟩⟩

theorem pvalue_lower (hn : ∀ t, 0 < n t) (hτ : τ ∈ Ioo (0:ℝ) 1)
    {J : ℕ} (hJ : 0 < J) (c : T → E) {H : Type} {S : Set H}
    (below : H → ∀ t, Fin (n t) → Bool) {fit trial : H}
    (hfit : IsMinOn (fun h => criterion n (moment z (below h) τ)) S fit) (htrial : trial ∈ S) :
    pvalue (8*J) (upper z τ J c (criterion n (moment z (below trial) τ))) ≤
      pvalue (8*J) (observed z (below fit) τ J) :=
  pvalue_anti (by positivity) (upper_bound z _ _ hn hτ hJ c (hfit htrial))

end AHT.Applications.Engel.Quantile
