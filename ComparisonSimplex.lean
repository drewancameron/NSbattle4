module

public import BackwardSeries

/-! # Adding an earlier time in the ordered comparison simplex -/

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace NestedSampling

/-- At depth zero the comparison is evaluated at the terminal time.
At positive depth it is evaluated at the earliest integration time. -/
def comparisonTime (t : ℝ) : {k : ℕ} → (Fin k → ℝ) → ℝ
  | 0, _ => t
  | _+1, u => u 0

theorem comparisonTime_mem {k : ℕ} {t H : ℝ} (ht : t ∈ Icc 0 H)
    {u : Fin k → ℝ} (hu : u ∈ timeSimplex k 0 t) : comparisonTime t u ∈ Icc 0 H := by
  cases k with
  | zero => exact ht
  | succ k => exact ⟨(hu.2 0).1.le, (hu.2 0).2.le.trans ht.2⟩

theorem measurable_comparisonTime (k : ℕ) (t : ℝ) :
    Measurable (comparisonTime (k := k) t) := by
  cases k with
  | zero => exact measurable_const
  | succ k => exact measurable_pi_apply 0

theorem mem_timeSimplex_cons_iff {k : ℕ} (v : ℝ) (u : Fin k → ℝ) (t : ℝ) :
    Fin.cons v u ∈ timeSimplex (k+1) 0 t ↔
      u ∈ timeSimplex k 0 t ∧ v ∈ Ioo 0 (comparisonTime t u) := by
  constructor
  · rintro ⟨hm, hb⟩
    have hu : u ∈ timeSimplex k 0 t :=
      ⟨fun i j h => hm (Fin.succ_lt_succ_iff.mpr h), fun i => hb i.succ⟩
    refine ⟨hu, (hb 0).1, ?_⟩
    cases k with
    | zero => exact (hb 0).2
    | succ k => exact hm (Fin.succ_pos 0)
  · rintro ⟨hu,hv⟩
    have hfirst (i : Fin k) : v < u i := by
      cases k with
      | zero => exact i.elim0
      | succ k => exact hv.2.trans_le (hu.1.monotone (Fin.zero_le i))
    constructor
    · intro i j h
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact False.elim (lt_irrefl _ h)
        | succ j => exact hfirst j
      | succ i =>
        cases j using Fin.cases with
        | zero => exact False.elim ((Fin.not_lt_zero _) h)
        | succ j => exact hu.1 (Fin.succ_lt_succ_iff.mp h)
    · intro i
      cases i using Fin.cases with
      | zero =>
        refine ⟨hv.1, ?_⟩
        cases k with
        | zero => exact hv.2
        | succ k => exact (hfirst 0).trans (hu.2 0).2
      | succ i => exact hu.2 i

/-- Fubini on the ordered simplex, keeping the terminal time fixed while inserting
a new time before the current earliest one. This includes the first substitution. -/
theorem integral_timeSimplex_cons {k : ℕ} (t : ℝ) (F : (Fin (k+1) → ℝ) → ℝ)
    (hF : IntegrableOn F (timeSimplex (k+1) 0 t)) :
    (∫ w in timeSimplex (k+1) 0 t, F w) =
      ∫ u in timeSimplex k 0 t, ∫ v in Ioo 0 (comparisonTime t u), F (Fin.cons v u) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  let G := (timeSimplex (k+1) 0 t).indicator F
  have hi : Integrable G := (integrable_indicator_iff (measurableSet_timeSimplex _ _ _)).mpr hF
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) 0
  have hprod : Integrable (fun p => G (e.symm p)) (volume.prod volume) :=
    (hp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hi
  rw [← integral_indicator (measurableSet_timeSimplex _ _ _)]
  change (∫ w, G w) = _
  rw [← hp.symm.integral_comp' G]
  change (∫ p, G (e.symm p) ∂volume.prod volume) = _
  rw [integral_prod_symm _ hprod, ← integral_indicator (measurableSet_timeSimplex _ _ _)]
  apply integral_congr_ae (ae_of_all _ _)
  intro u
  have he (v : ℝ) : e.symm (v,u) = Fin.cons v u := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  by_cases hu : u ∈ timeSimplex k 0 t
  · rw [indicator_of_mem hu, ← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae (ae_of_all _ _)
    intro v
    simp [G, he, Set.indicator, mem_timeSimplex_cons_iff, hu]
  · simp [G, he, Set.indicator, mem_timeSimplex_cons_iff, hu]

theorem orderedResponse_cons {d k : ℕ} (M : Model d) (v : ℝ) (u : Fin k → ℝ)
    (f : Point d → ℝ) :
    orderedResponse M (Fin.cons v u) f = backwardGenerator M v (orderedResponse M u f) := by
  simp [orderedResponse, List.finRange_succ, List.foldr_map]

end NestedSampling
