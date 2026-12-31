import AHT.Size.Expansion

/-! # Conditioning on all but one observation in the graph expansion -/

open Finset Filter MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace
noncomputable section
namespace AHT.Size.Graph

variable {n : ℕ} {Ω V : Type*} [MeasurableSpace Ω] [MeasurableSpace V]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin n → Ω → V}

def sample (X : Fin n → Ω → V) (ω : Ω) (i : Fin n) := X i ω

theorem resample (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P) (v : Fin n)
    (F : (Fin n → V) → ℝ) (hf : Measurable F) (hint : Integrable (F ∘ sample X) P) :
    (∫ ω, F (sample X ω) ∂P) =
    ∫ ω, ∫ u, F (Function.update (sample X ω) v (X v u)) ∂P ∂P := by
  let T := (univ : Finset (Fin n)).erase v
  let Y := fun ω (i : T) => X i ω
  let pack := fun z : (T → V) × V => fun i : Fin n =>
    if h : i = v then z.2 else z.1 ⟨i, mem_erase.mpr ⟨h, mem_univ _⟩⟩
  let G := F ∘ pack
  have hY : Measurable Y := measurable_pi_lambda _ (fun i => hm i)
  have hu : Measurable G := by
    apply hf.comp
    refine measurable_pi_lambda _ ?_
    intro i
    by_cases h : i = v
    · simpa only [pack, dif_pos h] using
        (measurable_snd : Measurable (fun p : (T → V) × V => p.2))
    · simpa only [pack, dif_neg h] using
        (measurable_pi_apply (⟨i, mem_erase.mpr ⟨h, mem_univ _⟩⟩ : T)).comp
          (measurable_fst : Measurable (fun p : (T → V) × V => p.1))
  have hind : IndepFun Y (X v) P := by
    let vv : ({v} : Finset (Fin n)) := ⟨v, mem_singleton_self _⟩
    have hd : Disjoint T ({v} : Finset (Fin n)) := by simp [T]
    exact (hi.indepFun_finset T {v} hd hm).comp measurable_id (measurable_pi_apply vv)
  have hp := hY.prodMk (hm v)
  have he := hind.map_prod_eq_prod_map_map hY.aemeasurable (hm v).aemeasurable
  have hx (ω u : Ω) :
      G (Y ω, X v u) = F (Function.update (sample X ω) v (X v u)) := by
    unfold G Function.comp
    congr 1
    ext i
    by_cases h : i = v
    · subst i
      simp [pack]
    · simp [pack, h, Function.update_of_ne, sample, Y]
  have h0 (ω : Ω) : G (Y ω, X v ω) = F (sample X ω) := by
    rw [hx]
    have hh : X v ω = sample X ω v := rfl
    rw [hh, Function.update_eq_self]
  have hg : Integrable G ((P.map Y).prod (P.map (X v))) := by
    rw [← he, integrable_map_measure hu.aestronglyMeasurable hp.aemeasurable]
    simpa only [Function.comp_def, h0] using hint
  simp_rw [← h0, ← hx]
  rw [← integral_map hp.aemeasurable hu.aestronglyMeasurable, he, integral_prod _ hg]
  have hsm : StronglyMeasurable (fun y => ∫ z, G (y,z) ∂P.map (X v)) :=
    StronglyMeasurable.integral_prod_right (f := fun y z => G (y,z)) hu.stronglyMeasurable
  rw [integral_map hY.aemeasurable hsm.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall (fun ω => ?_))
  exact integral_map (hm v).aemeasurable
    (hu.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

end AHT.Size.Graph
