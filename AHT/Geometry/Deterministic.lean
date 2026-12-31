import AHT.Geometry.Coefficient

/-! Lemma B.4 on the simultaneous matrix event. The transposes of the
population, empirical and population-normalized sample matrices are S, T and H. -/
noncomputable section
open ContinuousLinearMap
namespace AHT.Spectral

def stabilityConstant (c : ℝ) := (1+2/c)*20 + (2+2/c)*10

theorem stabilityConstant_pos {c : ℝ} (hc : 0 < c) : 0 < stabilityConstant c := by
  unfold stabilityConstant; positivity

variable {E F R : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup R]
    [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ R]
    [Nontrivial E] [Nontrivial R]

theorem relative_projector {S T : E →L[ℝ] F} {V V' : E →ₗᵢ[ℝ] F}
    {t : ℝ} (hs : Set.range S ⊆ Set.range V) (ht : Set.range T ⊆ Set.range V')
    (hp : 0 < minStretch S) (he : ‖T-S‖ ≤ 10*t * minStretch S)
    (hsmall : 10*t ≤ 1/2) :
    ‖projector V' - projector V‖ ≤ 20*t := by
  have ht' := minStretch_perturb S T
  rw [norm_sub_rev] at ht'
  have hu : minStretch S/2 ≤ minStretch T := by
    linarith [mul_le_mul_of_nonneg_right hsmall hp.le]
  have hi := injective_of_pos _ ((half_pos hp).trans_le hu)
  have hp' : 0 ≤ 20*t := by
    have := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans he) hp
    linarith
  refine ((row_space_perturbation (full_range (injective_of_pos _ hp) hs)
    (full_range hi ht) hi).2.2).trans ?_
  rw [div_le_iff₀ ((half_pos hp).trans_le hu)]
  exact he.trans ((by ring : 10*t * minStretch S = 20*t * (minStretch S/2)).trans_le
    (mul_le_mul_of_nonneg_left hu hp'))

omit [Nontrivial E] in
theorem selection_stability {V V' A A' : E →ₗᵢ[ℝ] F} {B B' : R →ₗᵢ[ℝ] F}
    {c t : ℝ} (hc : 0 < c) (hs : 30*t ≤ c/2)
    (ha : Selected V B A) (ha' : Selected V' B' A')
    (hl : c ≤ minStretch ((analysisMap V).comp (synth B)))
    (hv : ‖projector V' - projector V‖ ≤ 20*t)
    (hb : ‖synth B' - synth B‖ ≤ 10*t) :
    ‖projector A' - projector A‖ ≤ stabilityConstant c * t := by
  have hm : ‖projector V' - projector V‖ + ‖synth B' - synth B‖ ≤ c/2 := by linarith
  have hg := (guided_error V V' B B').trans hm
  have hd := minStretch_perturb (guided V B) (guided V' B')
  rw [norm_sub_rev, guided_min] at hd
  have hi := injective_of_pos (guided V B) (by rw [guided_min]; exact hc.trans_le hl)
  have hi' := injective_of_pos (guided V' B') (by linarith)
  apply (augmented_stability (ha.exhaust hi) (ha'.exhaust hi') hc hl hm).trans
  unfold stabilityConstant
  exact (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity))
    (mul_le_mul_of_nonneg_left hb (by positivity))).trans_eq (by ring)

theorem deterministic_matrix {S T H : E →L[ℝ] F} {V Vh A Ah : E →ₗᵢ[ℝ] F}
    {B Bh : R →ₗᵢ[ℝ] F} {Lx Nx : E →L[ℝ] E} {Lk Nk : F →L[ℝ] F}
    {Lr Nr : R →L[ℝ] R} {δ t c : ℝ}
    (hc : 0 < c) (hδ : δ ≤ t) (hrel : δ ≤ t * minStretch S)
    (hs1 : 10*t ≤ 1/2) (hs2 : 30*t ≤ c/2) (hs3 : stabilityConstant c * t < 1)
    (hp : 0 < minStretch S) (hn : ‖S‖ ≤ 1)
    (hl : c ≤ minStretch ((analysisMap V).comp (synth B)))
    (hv : Set.range S ⊆ Set.range V) (hvh : Set.range T ⊆ Set.range Vh)
    (ha : Selected V B A) (hah : Selected Vh Bh Ah)
    (ht : T = (adjoint Nk).comp (H.comp Nx))
    (hb : synth Bh = Lk.comp ((synth B).comp Nr))
    (hx : ∀ x, Nx (Lx x) = x) (hk : ∀ x, Nk (Lk x) = x) (hr : ∀ x, Nr (Lr x) = x)
    (hgx : ‖(adjoint Lx).comp Lx - 1‖ ≤ δ)
    (hgk : ‖(adjoint Lk).comp Lk - 1‖ ≤ δ)
    (hgr : ‖(adjoint Lr).comp Lr - 1‖ ≤ δ) (hH : ‖H-S‖ ≤ δ) :
    |minStretch T - minStretch S| ≤ 10*δ ∧
    ∃ Q : E ≃ₗᵢ[ℝ] E, ‖(Nk.comp (synth Ah)).comp (rot Q) - synth A‖ +
      ‖(Nk.comp (synth Ah)).comp (adjoint (Nk.comp (synth Ah))) - projector A‖ ≤
      (8 + 8 * stabilityConstant c) * t := by
  have hd : δ ≤ 1/2 := by linarith
  obtain ⟨e⟩ := relative hgx hd hx
  obtain ⟨f⟩ := relative hgk hd hk
  obtain ⟨g⟩ := relative hgr hd hr
  have hT : ‖rotate f.U T e.U - S‖ ≤ 10*δ := by rw [ht]; exact e.cross f hd hH hn
  constructor
  · have hu := (minStretch_weyl (rotate f.U T e.U) S).trans hT
    rw [rotated_min] at hu
    exact hu
  have hV : Set.range (rotate f.U T e.U) ⊆ Set.range (pull f.U Vh) := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := hvh (Set.mem_range_self (e.U x))
    exact ⟨y,congrArg f.U.symm hy⟩
  have hproj := relative_projector hv hV hp (show ‖rotate f.U T e.U - S‖ ≤
    10*t*minStretch S by linarith) hs1
  have hret := g.retained f hd hb
  have hu := selection_stability hc hs2 ha (hah.rotate f.U g.U) hl hproj (by linarith)
  obtain ⟨Q,hQ⟩ := feasible_coefficient f (hu.trans_lt hs3)
  exact ⟨Q, hQ.trans (by linarith)⟩

end AHT.Spectral
