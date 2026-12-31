import AHT.Power.SeparableTail
import AHT.Power.IncrementVariance

/-!
# Localized direction tails for terminal differences

The variance constraint is strict. This permits approximation by a
countable class without a separate separability assumption on the
constrained pairs. The countable class is selected before observing the
sample and can depend on the law and on the deterministic direction.
-/

namespace AHT.Power

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology AHT.Empirical

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Y : I → Ω → ℝ} {B V t M : ℝ} {n : ℕ}

/-- The local class is indexed by pairs of approximants. -/
def localPairs (μ : Measure Ω) (Y : I → Ω → ℝ) (s : ℕ → I) (V : ℝ) :=
  {p : ℕ × ℕ | ∫ z, (Y (s p.1) z - Y (s p.2) z)^2 ∂μ < V}

theorem local_nonempty (μ : Measure Ω) (Y : I → Ω → ℝ) (s : ℕ → I) (hV : 0 < V) :
    (localPairs μ Y s V).Nonempty := ⟨(0,0),by simp [localPairs,hV]⟩

def localClass (Y : I → Ω → ℝ) (s : ℕ → I) {D : Set (ℕ × ℕ)} (p : ℕ → D)
    (m : ℕ) (z : Ω) := Y (s (p m).val.1) z - Y (s (p m).val.2) z

omit [MeasurableSpace Ω] in
theorem local_bound (hb : ∀ i z, |Y i z| ≤ B) (s : ℕ → I)
    {D : Set (ℕ × ℕ)} (p : ℕ → D) (m : ℕ) (z : Ω) : |localClass Y s p m z| ≤ 2*B :=
  (abs_sub _ _).trans ((add_le_add (hb _ _) (hb _ _)).trans (two_mul _).symm.le)

theorem local_dense (hm : ∀ i, Measurable (Y i)) (hb : ∀ i z, |Y i z| ≤ B)
    {s : ℕ → I} (hd : ∀ i, ∃ k : ℕ → ℕ, ∀ z, Tendsto (fun m => Y (s (k m)) z)
      atTop (𝓝 (Y i z)))
    {p : ℕ → localPairs μ Y s V} (hp : Function.Surjective p)
    (i j : I) (hij : ∫ z, (Y i z - Y j z)^2 ∂μ < V) (x : Fin n → Ω) :
    |∑ k, (Y i (x k)-Y j (x k))| ≤ supSum (localClass Y s p) n x := by
  obtain ⟨a,ha⟩ := hd i
  obtain ⟨b,hb'⟩ := hd j
  let f (m : ℕ) (z : Ω) := Y (s (a m)) z - Y (s (b m)) z
  have ht (z : Ω) : Tendsto (fun m => f m z) atTop (𝓝 (Y i z-Y j z)) :=
    (ha z).sub (hb' z)
  have hv : Tendsto (fun m => ∫ z, (f m z)^2 ∂μ) atTop
      (𝓝 (∫ z, (Y i z-Y j z)^2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (2*B)^2)
      (fun m => (((hm _).sub (hm _)).pow_const 2).aestronglyMeasurable)
      (integrable_const _) ?_ (.of_forall fun z => (ht z).pow 2)
    intro m
    refine .of_forall fun z => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((abs_sub _ _).trans ((add_le_add (hb _ _) (hb _ _)).trans (two_mul _).symm.le)) _
  have hsum : Tendsto (fun m => ∑ k, f m (x k)) atTop
      (𝓝 (∑ k, (Y i (x k)-Y j (x k)))) := tendsto_finsetSum _ (fun k _ => ht (x k))
  have hbd : BddAbove (Set.range fun l => |∑ k, localClass Y s p l (x k)|) := by
    refine ⟨n*(2*B),?_⟩
    rintro _ ⟨l,rfl⟩
    exact bound_sum (local_bound hb s p) n x l
  apply le_of_tendsto hsum.abs
  filter_upwards [hv.eventually (gt_mem_nhds hij)] with m hmem
  obtain ⟨l,hl⟩ := hp ⟨(a m,b m),hmem⟩
  have hu := le_ciSup hbd l
  change |∑ k, localClass Y s p l (x k)| ≤ supSum (localClass Y s p) n x at hu
  simpa only [localClass,hl] using hu

omit [MeasurableSpace Ω] in
theorem local_sup (hb : ∀ i z, |Y i z| ≤ B)
    (s : ℕ → I) {D : Set (ℕ × ℕ)} (p : ℕ → D) (x : Fin n → Ω) :
    supSum (localClass Y s p) n x ≤ 2 * supSum (Y ∘ s) n x := by
  apply ciSup_le
  intro m
  unfold localClass
  rw [Finset.sum_sub_distrib,two_mul]
  have hbd : BddAbove (Set.range fun l => |∑ k, Y (s l) (x k)|) := by
    refine ⟨n*B,?_⟩
    rintro _ ⟨l,rfl⟩
    exact bound_sum hb n x (s l)
  exact (abs_sub _ _).trans (add_le_add (le_ciSup hbd _) (le_ciSup hbd _))

/-- Rescale before using the generic concentration lemma. -/
theorem scaled_tail (external : Bousquet Ω ℕ) {g : ℕ → Ω → ℝ}
    (hm : ∀ i, Measurable (g i)) (hb : 0 < B) (h : ∀ i z, |g i z| ≤ B)
    (hz : ∀ i, ∫ z, g i z ∂μ = 0)
    (hv : 0 < V) (h₂ : ∀ i, ∫ z, g i z^2 ∂μ ≤ V) (hn : 0 < n) (ht : 0 ≤ t) :
    let m := ∫ x, supSum g n x ∂iid μ n
    (iid μ n).real {x | 2*m + Real.sqrt (2*t*n*V) + 4*B*t ≤ supSum g n x} ≤
      Real.exp (-t) := by
  let r := Real.sqrt V
  have hr : 0 < r := Real.sqrt_pos.mpr hv
  let f i z := g i z / r
  have h₁ (i : ℕ) (z : Ω) : |f i z| ≤ B/r := by
    rw [show f i z = _ from rfl,abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right (h i z) hr.le
  have hs (i : ℕ) : ∫ z, f i z^2 ∂μ ≤ 1 := by
    simp only [f,div_pow]
    rw [integral_div,show r^2 = V from Real.sq_sqrt hv.le,div_le_one hv]
    exact h₂ i
  have he : center μ f = f := by
    funext i z
    rw [center,show (∫ y, f i y ∂μ) = 0 from by unfold f; rw [integral_div,hz,zero_div],sub_zero]
  have hp := concentration external (fun i => (hm i).div_const _) (div_pos hb hr) h₁ hs hn ht
  have hsup : supSum (center μ f) n = fun x => supSum g n x / r := by
    rw [he]
    exact funext (supSum_div g _ hr)
  dsimp only at hp ⊢
  rw [hsup,integral_div] at hp
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans hp
  intro x hx
  simp only [Set.mem_setOf_eq,Real.sqrt_mul (by positivity : 0 ≤ 2*t*(n:ℝ))] at hx
  apply (le_div_iff₀ hr).mpr
  exact le_trans (le_of_eq (by dsimp only [r]; field_simp)) hx

theorem localized_tail (external : Bousquet Ω ℕ) (hm : ∀ i, Measurable (Y i))
    (hB : 0 < B) (hb : ∀ i z, |Y i z| ≤ B) (hz : ∀ i, ∫ z, Y i z ∂μ = 0)
    {s : ℕ → I} (hd : ∀ i, ∃ k : ℕ → ℕ, ∀ z, Tendsto (fun m => Y (s (k m)) z)
      atTop (𝓝 (Y i z)))
    (hM : ∫ x, supSum (Y ∘ s) n x ∂iid μ n ≤ M)
    (hV : 0 < V) (hn : 0 < n) (ht : 0 ≤ t) :
    (iid μ n).real {x | ∃ i j, (∫ z, (Y i z - Y j z)^2 ∂μ < V) ∧
      4*M + Real.sqrt (2*t*n*V) + 8*B*t < |∑ k, (Y i (x k)-Y j (x k))|} ≤
      Real.exp (-t) := by
  let D := localPairs μ Y s V
  obtain ⟨p,hp⟩ := Set.Countable.exists_surjective
    (local_nonempty μ Y s hV) (Set.to_countable D)
  let g := localClass Y s p
  have hg : ∀ i, Measurable (g i) := fun i => (hm _).sub (hm _)
  have hi (i : I) : Integrable (Y i) μ :=
    (integrable_const B).mono' (hm i).aestronglyMeasurable
      (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb i z)
  have hgz (i : ℕ) : ∫ z, g i z ∂μ = 0 := by
    unfold g localClass
    rw [integral_sub (hi _) (hi _),hz,hz,sub_zero]
  have h₁ := local_bound hb s p
  have h₂ (i : ℕ) : ∫ z, g i z^2 ∂μ ≤ V := le_of_lt (p i).property
  have hmg : ∫ x, supSum g n x ∂iid μ n ≤ 2*M := by
    refine (integral_mono (supSum_integrable hg h₁ n _)
      ((supSum_integrable (f := Y ∘ s) (fun _ => hm _) (fun _ => hb _) n _).const_mul 2)
      (local_sup hb s p)).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hM (by norm_num)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (scaled_tail external hg (by positivity : 0 < 2*B) h₁ hgz hV h₂ hn ht)
  rintro x ⟨i,j,hij,hx⟩
  refine le_trans ?_ (hx.le.trans (local_dense hm hb hd hp i j hij x))
  change 2 * (∫ x, supSum g n x ∂iid μ n) + _ + _ ≤ _
  linarith

end
end AHT.Power
