module

public import ParticleFamilyLive
import ParticleFamilyCell

/-! # M1. Occupancy of a fixed Borel region

At each completed event count the live slots in the region, including
ties. Uniform positivity of the fluid mass is assumed on a fixed horizon.
No claim about extinction of a founder is involved.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H c b : ℝ} {A : Set (Point d)}

theorem measurableSet_occupancy_event (hA : MeasurableSet A) (H b : ℝ) (n : ℕ) :
    MeasurableSet {ω | ∃ k ≤ completed n H,
      S.liveMean n ω k (A.indicator (fun _ => 1)) ≤ b} := by
  simp only [ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ completed n H
  · simp only [hk,true_and]
    exact measurableSet_le (measurable_scheduled_liveMean S (measurable_const.indicator hA) n k)
      measurable_const
  · simp [hk]

theorem measurableSet_occupancy_empty (hA : MeasurableSet A) (H : ℝ) (n : ℕ) :
    MeasurableSet {ω | ∃ k ≤ completed n H,
      S.liveMean n ω k (A.indicator (fun _ => 1)) = 0} := by
  simp only [ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  by_cases hk : k ≤ completed n H
  · simp only [hk,true_and]
    exact measurableSet_eq_fun (measurable_scheduled_liveMean S (measurable_const.indicator hA) n k)
      measurable_const
  · simp [hk]

/-- A downward crossing of a fixed occupancy fraction below the fluid
lower bound costs at least (c-b)√N in the uniform live error. -/
theorem occupancy_depletion_bound (hrev : S.Reversible) (hH : 0 ≤ H)
    (hA : MeasurableSet A) (hb : b < c)
    (hc : ∀ s ∈ Icc 0 H, c ≤ fluidLiveMean M s (A.indicator (fun _ => 1)))
    (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (runLaw M.toSamplerData n).real {ω | ∃ k ≤ completed n H,
        S.liveMean n ω k (A.indicator (fun _ => 1)) ≤ b} ≤
        C / Real.sqrt (population n)^p := by
  let f : Point d → ℝ := A.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hA
  have bf : ∀ x, |f x| ≤ 1 := by
    intro x
    by_cases h : x ∈ A <;> simp [f,h]
  obtain ⟨K,hK⟩ := live_sup_moment_order_borel S hrev hH p hp 1
  have hm := hK hf bf
  have hK0 := lpNorm_nonneg.trans (hm 0).2
  have hr := sub_pos.mpr hb
  refine ⟨K^p / (c-b)^p, by positivity, ?_⟩
  intro n
  let μ := runLaw M.toSamplerData n
  let s := Real.sqrt (population n)
  let X := supError H (fun ω t => s *
    (S.liveMean n ω (completed n t) f - fluidLiveMean M t f))
  have hs : 0 < s := by dsimp [s,population]; positivity
  have hx : MemLp X p μ := (hm n).1
  have hlim : (∫ ω, ‖X ω‖ ^ p ∂μ) ≤ K^p := by
    have hh := pow_le_pow_left₀ lpNorm_nonneg (hm n).2 p
    rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hx.aestronglyMeasurable,
      ENNReal.toReal_natCast] at hh
    simp only [Real.rpow_natCast] at hh
    rwa [Real.rpow_inv_natCast_pow (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _) hp.ne'] at hh
  rw [le_div_iff₀ (pow_pos hs _),le_div_iff₀ (pow_pos hr _),mul_assoc,← mul_pow,mul_comm]
  apply le_trans _ ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => pow_nonneg (norm_nonneg (X ω)) p)
      (hx.integrable_norm_pow hp.ne') ((s*(c-b))^p)).trans hlim)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨k,hk,he⟩
  have ht := familyGrid_mem hH hk
  have hn : 0 < population n := by unfold population; positivity
  have hgrid : completed n (familyGrid n k) = k := by
    simp [completed,familyGrid,mul_div_cancel₀ _ hn.ne']
  have hsup : BddAbove (range fun t : ClockInterval H =>
      |s * (S.liveMean n ω (completed n t) f - fluidLiveMean M t f)|) := by
    refine ⟨s*(1+1),forall_mem_range.mpr fun t => ?_⟩
    rw [abs_mul,abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add
      (abs_liveMean S bf n ω _) (abs_fluidLiveMean M t.2.1 bf))) hs.le
  apply pow_le_pow_left₀ (show 0 ≤ s*(c-b) by positivity)
  apply le_trans _ (le_abs_self (X ω))
  apply le_trans _ (le_ciSup hsup ⟨familyGrid n k,ht⟩)
  dsimp only
  rw [hgrid,abs_mul,abs_of_pos hs,abs_sub_comm]
  exact mul_le_mul_of_nonneg_left ((sub_le_sub (hc _ ht) he).trans (le_abs_self _)) hs.le

/-- M1. The region is occupied throughout the horizon except on an event
of probability at most C N^(-p/2) for each positive integer p. -/
theorem occupancy_empty_bound (hrev : S.Reversible) (hH : 0 ≤ H)
    (hA : MeasurableSet A) (hpos : 0 < c)
    (hc : ∀ s ∈ Icc 0 H, c ≤ fluidLiveMean M s (A.indicator (fun _ => 1)))
    (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (runLaw M.toSamplerData n).real {ω | ∃ k ≤ completed n H,
        S.liveMean n ω k (A.indicator (fun _ => 1)) = 0} ≤
        C / Real.sqrt (population n)^p := by
  obtain ⟨C,hC,h⟩ := occupancy_depletion_bound S hrev hH hA hpos hc p hp
  refine ⟨C,hC,fun n => le_trans ?_ (h n)⟩
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨k,hk,he⟩
  exact ⟨k,hk,he.le⟩

end ParticleReview
