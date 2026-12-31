import AHT.Raw.Primitives

/-! The singular-sample conventions do not affect any selected slot on
the simultaneous high-probability event. -/
noncomputable section
open MeasureTheory ContinuousLinearMap
open AHT.Spectral AHT.Covariance AHT.RES AHT.NPQIV
namespace AHT.Raw
variable {P I X W Z : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
  {S : Scan P} {D : Design I X W Z} {law : P → ProbabilityMeasure Z}
open Filter
variable {U : System S X W}

def Regular {j k r : ℕ} (d : Bases Z (Space j) (Space k) (Space r)) {n : ℕ} (z : Fin n → Z) :=
  Function.Injective (empirical d.X d.X z) ∧ Function.Injective (empirical d.Y d.Y z) ∧
  Function.Injective (empirical d.W d.W z) ∧ Function.Injective (d.T z)

namespace PopulationData
variable (H : PopulationData U D law) (Q : U.Selection D)

theorem regular {n i : ℕ} {p : P} {z : Fin n → Z}
    (hs : S.Small H.L n i) (hz : z ∈ (H.family Q).primitive n p i) :
    Regular (U.slot D n i) z := by
  let a := H.pair n p i
  let d := U.slot D n i
  have hδ : radius n (S.J n i) H.L < 1 :=
    (S.dominates H.pos ..).trans_lt (by linarith [hs.singular])
  have hp := S.σpos n p i
  have hrel := S.relative_budget H.pos n i p
  have herr := ((H.family Q).fixed_pair hs hz).1
  have he : 0 < minStretch (d.T z) := by
    have ht : (H.family Q).observed n p z i = minStretch (d.T z) :=
      congrArg minStretch (a.sample_eq (Q n i) z)
    rw [ht, mul_assoc 10] at herr
    have hk : factor H.L * S.noise n i = radius n (S.J n i) H.L := rfl
    change |_ - _| ≤ 10 * (factor H.L * S.noise n i) at herr
    rw [hk] at herr
    linarith [(abs_le.mp herr).1, mul_le_mul_of_nonneg_right hs.singular hp.le]
  obtain ⟨_,hx,hk,hr⟩ := hz
  exact ⟨a.x.sample_regular (d.x z) ((a.x.sample (d.x z)).regular (hx.trans_lt hδ)),
    a.k.sample_regular (d.k z) ((a.k.sample (d.k z)).regular (hk.trans_lt hδ)),
    (a.k.sub d.ι).sample_regular (d.r z)
      (((a.k.sub d.ι).sample (d.r z)).regular (hr.trans_lt hδ)),
    injective_of_pos _ he⟩

theorem selected_regular (ht : (H.family Q).TroppInput) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ p, (Empirical.iid (law p) n).real
      {z | ∀ i ∈ S.slots n (fun j => (U.slot D n j).singular z),
        Regular (U.slot D n i) z}ᶜ ≤ ε := by
  obtain ⟨b,hb⟩ := S.exists_buffer
  filter_upwards [S.small H.pos,(H.family Q).augmented_matrix_res_projector ht hb ε he]
    with n hs hm
  intro p
  refine le_trans (measureReal_mono (Set.compl_subset_compl.mpr ?_)) (hm p)
  intro z hz i hi
  have heq : (fun j => (U.slot D n j).singular z) = (H.family Q).observed n p z := by
    funext j
    exact congrArg minStretch ((H.pair n p j).sample_eq (Q n j) z).symm
  rw [heq,hz.scan.grid] at hi
  have hl := (Finset.mem_range.mp hi).le.trans hz.scan.hi
  exact H.regular Q (hs p i hl) (hz.primitive i hl)

end PopulationData
end AHT.Raw
