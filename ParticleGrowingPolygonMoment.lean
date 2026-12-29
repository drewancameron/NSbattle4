module

public import ParticleGrowingPolygon
public import ParticleGrowingMoment
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import all CenteredClassDrift

/-! # Uniform moments for record polygons at varying batch widths

The G3.42 bound applies to every deterministic bounded Borel mark. The
supremum is inside the row norm, including every fraction of the last cell. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Filter Topology
namespace ParticleReview.Growing

theorem step_le_one {n : ℕ} (k : Width n) (hk : fraction k ≤ 1/2) : step k ≤ 1 := by
  apply (step_le k).trans
  rw [div_le_iff₀ (sub_pos.mpr (fraction_lt_one k))]
  linarith only [hk]

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

theorem exists_unit_mark {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    ∃ g : Point d → ℝ, Measurable g ∧ (∀ x, |g x| ≤ 1) ∧ f = fun x => B * g x := by
  have hB := (abs_nonneg _).trans (hb 0)
  refine ⟨fun x => f x / B, hf.div_const _, fun x => ?_, funext fun x => ?_⟩
  · rcases hB.eq_or_lt with rfl | h
    · simp
    · rw [abs_div, abs_of_pos h]
      exact (div_le_one h).mpr (hb x)
  · rcases hB.eq_or_lt with rfl | h
    · simpa using abs_nonpos_iff.mp (hb x)
    · exact (mul_div_cancel₀ _ h.ne').symm

theorem norm_fixedRecordPath_le {n : ℕ} (k : Width n) (ω : Noise M k) (f : Point d → ℝ)
    {C : ℝ} (hc : 0 ≤ C) (hb : ∀ j, time k j ≤ H + step k →
      |centeredRecord S k ω j f| ≤ C) :
    ‖fixedRecordPath S k (H := H) f ω‖ ≤ C := by
  apply (ContinuousMap.norm_le _ hc).mpr
  intro t
  let j := completed k t
  have hj : time k j ≤ H := (time_completed_le k t.2.1).trans t.2.2
  have hl := hb j (hj.trans (le_add_of_nonneg_right (step_pos k).le))
  have hr := hb (j+1) (by rw [time_succ]; exact add_le_add_left hj _)
  let a := cellFraction k t
  have ha : 0 ≤ a := (cellFraction_mem k t.2.1).1
  have ha' : 0 ≤ 1-a := sub_nonneg.mpr (cellFraction_mem k t.2.1).2.le
  change |polygon S k ω t f| ≤ C
  rw [show polygon S k ω t f = (1-a)*centeredRecord S k ω j f +
      a*centeredRecord S k ω (j+1) f by unfold polygon a j; ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha',abs_of_nonneg ha]
  exact (add_le_add (mul_le_mul_of_nonneg_left hl ha') (mul_le_mul_of_nonneg_left hr ha)).trans_eq
    (by ring)

/-- One constant works for widths through half the population and all marks, with each mark fixed before
the row expectation. The norm on paths is the uniform norm on [0,H]. -/
theorem fixedRecordPath_moment (hrev : S.Reversible) (p : ℕ) (hp : 0 < p) (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} (k : Width n), fraction k ≤ 1/2 →
      ∀ {f : Point d → ℝ}, Measurable f → ∀ {B : ℝ},
      (∀ x, |f x| ≤ B) → MemLp (fixedRecordPath S k (H := H) f) p (runLaw M k) ∧
        lpNorm (fixedRecordPath S k (H := H) f) p (runLaw M k) ≤ K * B := by
  obtain ⟨K,hK,h⟩ := fluctuations_bound S hrev p hp (show 0 ≤ H + 1 by positivity)
  refine ⟨K,hK,?_⟩
  intro n k hk f hf B hb
  have hB := (abs_nonneg _).trans (hb 0)
  obtain ⟨g,hg,bg,he⟩ := exists_unit_mark hf hb
  obtain ⟨Z,hn,hm,hl,hz⟩ := h k hk hg bg
  have hbound (ω) : ‖fixedRecordPath S k (H := H) g ω‖ ≤ Z ω :=
    norm_fixedRecordPath_le S k ω g (hn ω) (fun j hj =>
      (hz ω j (hj.trans (add_le_add_right (step_le_one k hk) _))).1)
  rw [he, fixedRecordPath_const_mul]
  refine ⟨(hm.mono' (measurable_fixedRecordPath S k (H := H) hg).aestronglyMeasurable
    (ae_of_all _ hbound)).const_smul _, ?_⟩
  rw [lpNorm_const_smul, Real.nnnorm_of_nonneg hB, mul_comm K]
  exact mul_le_mul_of_nonneg_left ((lpNorm_mono_real hm hbound).trans hl) hB


/-- Include the finitely many rows that may remove more than half the population.
On those rows deterministic bounds on the two records and live means suffice. -/
theorem fluctuations_bound_all (hrev : S.Reversible) (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0))
    (p : ℕ) (hpos : 0 < p) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      ∃ Z : Noise M (K n) → ℝ, 0 ≤ Z ∧ MemLp Z p (runLaw M (K n)) ∧
        lpNorm Z p (runLaw M (K n)) ≤ C ∧
        ∀ ω j, time (K n) j ≤ H →
          |centeredRecord S (K n) ω j f| ≤ Z ω ∧
          Real.sqrt (population n) * |threshold S (K n) ω j - r (time (K n) (j+1))| ≤ Z ω ∧
          |predictiveDrift S (K n) ω j f| ≤ Z ω := by
  obtain ⟨C,hC,h⟩ := fluctuations_bound S hrev p hpos hH
  let A n := Real.sqrt (population n) * (2*(1+H))
  let b n := if fraction (K n) ≤ 1/2 then C else A n
  have hb : Tendsto b atTop (𝓝 C) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hp.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with n hn
    exact (ite_eq_left hn).symm
  obtain ⟨D,hD⟩ := hb.bddAbove_range
  refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
  intro n f hf bf
  by_cases hk : fraction (K n) ≤ 1/2
  · obtain ⟨Z,hn,hm,hl,hz⟩ := h (K n) hk hf bf
    exact ⟨Z,hn,hm,hl.trans (le_max_left _ _),hz⟩
  have hA : 0 ≤ A n := by unfold A population; positivity
  refine ⟨fun _ => A n,fun _ => hA,memLp_const _,?_,?_⟩
  · have hp' : (p : ENNReal) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [lpNorm_const hp' (NeZero.ne _),probReal_univ,Real.one_rpow,mul_one,Real.norm_of_nonneg hA]
    exact (show A n ≤ D by simpa only [b,ite_eq_right hk] using hD (mem_range_self n)).trans
      (le_max_right _ _)
  intro ω j hj
  have hs := Real.sqrt_nonneg (population n)
  constructor
  · rw [centeredRecord, abs_mul, abs_of_nonneg hs]
    apply mul_le_mul_of_nonneg_left _ hs
    refine (abs_sub ..).trans ((add_le_add (abs_recordMean_le S _ ω j bf)
      (abs_center_le M _ j hf bf)).trans ?_)
    linarith only [(sequential_le_time (K n) j).trans hj]
  constructor
  · obtain ⟨hq,hq'⟩ := threshold_mem S (K n) ω j
    obtain ⟨hr,hr'⟩ := r_time_mem (K n) (j+1)
    apply mul_le_mul_of_nonneg_left _ hs
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · rw [predictiveDrift, abs_mul, abs_of_nonneg hs]
    apply mul_le_mul_of_nonneg_left _ hs
    refine (abs_sub ..).trans ((add_le_add (abs_prediction_le S _ _ _ bf)
      (abs_fluidLiveMean_le_bound M (time_nonneg _ _) bf)).trans ?_)
    linarith only [hH]

/-- Every row of a sequence with vanishing batch fraction, including
the fractional final batch. -/
theorem fixedRecordPath_moment_all (hrev : S.Reversible) (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0))
    (p : ℕ) (hpos : 0 < p) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) {f : Point d → ℝ}, Measurable f → ∀ {B : ℝ},
      (∀ x, |f x| ≤ B) → MemLp (fixedRecordPath S (K n) (H := H) f) p (runLaw M (K n)) ∧
        lpNorm (fixedRecordPath S (K n) (H := H) f) p (runLaw M (K n)) ≤ C * B := by
  obtain ⟨D,hD⟩ := (step_tendsto K hp).bddAbove_range
  have hstep n : step (K n) ≤ D := hD (mem_range_self n)
  obtain ⟨C,hC,h⟩ := fluctuations_bound_all S hrev K hp p hpos
    (add_nonneg hH ((step_pos _).le.trans (hstep 0)))
  refine ⟨C,hC,?_⟩
  intro n f hf B hb
  have hB := (abs_nonneg _).trans (hb 0)
  obtain ⟨g,hg,bg,he⟩ := exists_unit_mark hf hb
  obtain ⟨Z,hn,hm,hl,hz⟩ := h n hg bg
  have hbound (ω) : ‖fixedRecordPath S (K n) (H := H) g ω‖ ≤ Z ω :=
    norm_fixedRecordPath_le S (K n) ω g (hn ω) (fun j hj =>
      (hz ω j (hj.trans (add_le_add_right (hstep n) _))).1)
  rw [he, fixedRecordPath_const_mul]
  refine ⟨(hm.mono' (measurable_fixedRecordPath S (K n) (H := H) hg).aestronglyMeasurable
    (ae_of_all _ hbound)).const_smul _, ?_⟩
  rw [lpNorm_const_smul, Real.nnnorm_of_nonneg hB, mul_comm C]
  exact mul_le_mul_of_nonneg_left ((lpNorm_mono_real hm hbound).trans hl) hB

end ParticleReview.Growing
