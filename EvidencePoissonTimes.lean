module

public import BackwardSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! # Ordered rate-one Poisson times for the response simulation (C1, 44–45) -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling

private theorem mem_timeSimplex_last_iff {k : ℕ} (u : Fin (k+1) → ℝ) (s t : ℝ) :
    u ∈ timeSimplex (k+1) s t ↔
      u (Fin.last k) ∈ Ioo s t ∧ (fun i => u i.castSucc) ∈ timeSimplex k s (u (Fin.last k)) := by
  constructor
  · rintro ⟨hm,hb⟩
    exact ⟨hb _, hm.comp Fin.strictMono_castSucc, fun i => ⟨(hb _).1, hm (Fin.castSucc_lt_last i)⟩⟩
  · rintro ⟨h, hm, hb⟩
    constructor
    · intro i j hij
      obtain ⟨i,rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
      · obtain ⟨j,rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last j
        · exact hm (Fin.castSucc_lt_castSucc_iff.mp hij)
        · exact (hb i).2
      · exact False.elim ((not_lt_of_ge (Fin.le_last _)) hij)
    · intro i
      obtain ⟨i,rfl⟩ | rfl := Fin.eq_castSucc_or_eq_last i
      · exact ⟨(hb i).1, (hb i).2.trans h.2⟩
      · exact h

private theorem simplex_slice (k : ℕ) (s t : ℝ) :
    volume.real (timeSimplex (k+1) s t) =
      ∫ v in Ioo s t, volume.real (timeSimplex k s v) := by
  classical
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)
  let F := (timeSimplex (k+1) s t).indicator (fun _ => (1 : ℝ))
  have hi : Integrable F := (integrable_indicator_iff (measurableSet_timeSimplex _ _ _)).mpr
    (integrableOn_const (timeSimplex_volume_lt_top (k+1) s t).ne)
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin (k+1) => ℝ) (Fin.last k)
  have hprod : Integrable (fun p => F (e.symm p)) (volume.prod volume) :=
    (hp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hi
  rw [← integral_indicator_one (measurableSet_timeSimplex (k+1) s t)]
  change (∫ u, F u) = _
  rw [← hp.symm.integral_comp' F]
  change (∫ p, F (e.symm p) ∂volume.prod volume) = _
  rw [integral_prod _ hprod, ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae (ae_of_all _ _)
  intro v
  have helast (w) : e.symm (v,w) (Fin.last k) = v :=
    congrArg Prod.fst (e.apply_symm_apply (v,w))
  have heprev (w) (i : Fin k) : e.symm (v,w) i.castSucc = w i := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hmem (w) : e.symm (v,w) ∈ timeSimplex (k+1) s t ↔
      v ∈ Ioo s t ∧ w ∈ timeSimplex k s v := by
    simp only [mem_timeSimplex_last_iff, helast, heprev]
  by_cases hv : v ∈ Ioo s t
  · rw [indicator_of_mem hv, ← integral_indicator_one (measurableSet_timeSimplex k s v)]
    apply integral_congr_ae (ae_of_all _ _)
    intro w
    by_cases hw : w ∈ timeSimplex k s v <;> simp [F, Set.indicator, hmem, hv, hw]
  · simp [F, Set.indicator, hmem, hv]

theorem timeSimplex_real_volume (k : ℕ) {s t : ℝ} (hst : s ≤ t) :
    volume.real (timeSimplex k s t) = (t-s)^k / k.factorial := by
  induction k generalizing t with
  | zero =>
    have he : timeSimplex 0 s t = univ := by ext; simp [timeSimplex, StrictMono]
    simp [he, measureReal_def, volume_pi]
  | succ k ih =>
    rw [simplex_slice]
    calc
      _ = ∫ v in Ioo s t, (v-s)^k / k.factorial :=
        setIntegral_congr_fun measurableSet_Ioo (fun v hv => ih hv.1.le)
      _ = _ := by
        rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst,
          intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right
            (f := fun x : ℝ => x^k), integral_pow, sub_self, zero_pow (Nat.succ_ne_zero k),
          sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_div]

/-- The empty list of jumps belongs to the component indexed by zero. -/
abbrev PoissonTimes := Σ k : ℕ, Fin k → ℝ

theorem measurable_poissonTimes_mk (k : ℕ) :
    Measurable (fun u : Fin k → ℝ => (⟨k,u⟩ : PoissonTimes)) :=
  measurable_iff_le_map.mpr (iInf_le _ k)

theorem measurable_poissonTimes_iff {α : Type*} [MeasurableSpace α] {g : PoissonTimes → α} :
    Measurable g ↔ ∀ k : ℕ, Measurable (fun u : Fin k → ℝ => g ⟨k,u⟩) := by
  refine ⟨fun h k => h.comp (measurable_poissonTimes_mk k), fun h => ?_⟩
  apply measurable_iff_comap_le.mpr
  apply le_iInf
  intro k
  rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
  exact measurable_iff_comap_le.mp (h k)

def orderedTimesMeasure (s t : ℝ) : Measure PoissonTimes :=
  Measure.sum fun k : ℕ =>
    (volume.restrict (timeSimplex k s t)).map (fun u => (⟨k,u⟩ : PoissonTimes))

private theorem orderedTimesMeasure_univ {s t : ℝ} (hst : s ≤ t) :
    orderedTimesMeasure s t univ = ENNReal.ofReal (Real.exp (t-s)) := by
  have h : Real.exp (t-s) = ∑' k : ℕ, (t-s)^k / k.factorial := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have hz : 0 ≤ t-s := sub_nonneg.mpr hst
  rw [orderedTimesMeasure, Measure.sum_apply _ MeasurableSet.univ, h,
    ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) (Real.summable_pow_div_factorial _)]
  apply tsum_congr
  intro k
  rw [Measure.map_apply (measurable_poissonTimes_mk k) MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, ← timeSimplex_real_volume k hst,
    measureReal_def, ENNReal.ofReal_toReal (timeSimplex_volume_lt_top _ _ _).ne]

/-- The rate-one Janossy law on strictly ordered times, with one common
density on all dimensions relative to the corresponding Lebesgue measures. -/
def poissonTimesLaw (s t : ℝ) : Measure PoissonTimes :=
  ENNReal.ofReal (Real.exp (-(t-s))) • orderedTimesMeasure s t

theorem isProbabilityMeasure_poissonTimesLaw {s t : ℝ} (hst : s ≤ t) :
    IsProbabilityMeasure (poissonTimesLaw s t) := by
  constructor
  rw [poissonTimesLaw, Measure.smul_apply, smul_eq_mul, orderedTimesMeasure_univ hst,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, ENNReal.ofReal_one]

/-- The unweighted expectation in C1 (44–45), before multiplying by exp(t-s). -/
theorem integral_poissonTimesLaw {s t : ℝ} (hst : s ≤ t)
    {g : PoissonTimes → ℝ} (hg : Measurable g) {B : ℝ} (hB : ∀ u, |g u| ≤ B) :
    (∫ u, g u ∂poissonTimesLaw s t) = Real.exp (-(t-s)) *
      ∑' k : ℕ, ∫ v in timeSimplex k s t, g ⟨k,v⟩ := by
  have : IsFiniteMeasure (orderedTimesMeasure s t) :=
    ⟨by rw [orderedTimesMeasure_univ hst]; exact ENNReal.ofReal_lt_top⟩
  have hi : Integrable g (orderedTimesMeasure s t) :=
    .of_bound hg.aestronglyMeasurable B (ae_of_all _ hB)
  rw [poissonTimesLaw, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    smul_eq_mul]
  congr 1
  unfold orderedTimesMeasure at hi ⊢
  rw [integral_sum_measure hi]
  exact tsum_congr fun k => integral_map (measurable_poissonTimes_mk k).aemeasurable
    hg.aestronglyMeasurable

end NestedSampling
