module

public import ParticleTimeSeparationChain

/-! # Averaging over a common ball of directions

Integrating the direction-wise cap replaces picking one vector from
the intersection of many good sets. A ball of radius ρ in the unit ball
pays a fraction ρ^d of the block gain. The averages still telescope.
-/

@[expose] public section
noncomputable section
open NestedSampling Metric MeasureTheory
namespace ParticleReview.Shrinking.SeparationChain
variable {d : ℕ} (C : SeparationChain d) {a b : ℕ}

private abbrev unitBall (d : ℕ) := closedBall (0 : Point d) 1

private theorem unit_volume (d : ℕ) :
    volume.real (unitBall d) = volume.real (ball (0 : Point d) 1) := by
  rw [unitBall,Measure.addHaar_real_closedBall volume _ zero_le_one,one_pow,one_mul]

private theorem unit_pos (d : ℕ) : 0 < volume.real (unitBall d) := by
  rw [unit_volume,measureReal_def]
  exact ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne

/-- Average of the discounted suffix maximum over the unit ball. -/
def average (a : ℕ) : ℝ :=
  (∫ v in closedBall (0 : Point d) 1, C.cap a v) / volume.real (closedBall (0 : Point d) 1)

private theorem int_cap (i : ℕ) : IntegrableOn (C.cap i) (unitBall d) volume :=
  (C.continuous_cap i).continuousOn.integrableOn_compact (isCompact_closedBall ..)

theorem average_anti (hab : a ≤ b) : C.average b ≤ C.average a :=
  div_le_div_of_nonneg_right
    (setIntegral_mono_on (C.int_cap b) (C.int_cap a) measurableSet_closedBall
      (fun v _ => C.cap_anti hab v)) (unit_pos d).le

theorem average_total :
    C.average C.l - C.average C.r ≤ C.H + C.η * (C.t C.r - C.t C.l) := by
  have h := setIntegral_mono_on ((C.int_cap C.l).sub (C.int_cap C.r))
    (integrableOn_const (measure_closedBall_lt_top (μ := volume)).ne)
    measurableSet_closedBall (fun v _ => C.cap_total v)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (C.int_cap C.l) (C.int_cap C.r),setIntegral_const,smul_eq_mul] at h
  unfold average
  rw [← sub_div,div_le_iff₀' (unit_pos d)]
  exact h

/-- Gain on a ball of directions yields a decrease of the averaged cap
with only the block's own travel discount lost. -/
theorem gain_average (ha : C.l ≤ a) (hb : b ≤ C.r)
    {p : ℕ} (hp : p ∈ Finset.Ico a b) {ρ g : ℝ} (hρ : 0 ≤ ρ) {z : Point d}
    (hz : closedBall z ρ ⊆ closedBall 0 1)
    (hg : ∀ v ∈ closedBall z ρ, C.gain a b p g v) :
    ρ^d * g ≤ C.average a - C.average b + C.η * (C.t b - C.t a) := by
  let B := closedBall z ρ
  let c := C.η * (C.t b - C.t a)
  have hab := (Finset.mem_Ico.mp hp).1.trans (Finset.mem_Ico.mp hp).2.le
  have hc : 0 ≤ c := mul_nonneg C.hη (sub_nonneg.mpr (C.mono hab))
  have hf : IntegrableOn (fun v => C.cap a v - C.cap b v + c) (unitBall d) volume :=
    ((C.int_cap a).sub (C.int_cap b)).add
      (integrableOn_const (measure_closedBall_lt_top (μ := volume)).ne)
  have h : (∫ _ in B, g ∂volume) ≤ ∫ v in unitBall d, C.cap a v - C.cap b v + c := by
    refine (setIntegral_mono_on
      (integrableOn_const (measure_closedBall_lt_top (μ := volume)).ne)
      (hf.mono_set hz) measurableSet_closedBall
      (fun v hv => C.gain_le_cap ha hb hp (hg v hv))).trans ?_
    exact setIntegral_mono_set hf (ae_of_all _ fun v =>
      add_nonneg (sub_nonneg.mpr (C.cap_anti hab v)) hc) (Filter.Eventually.of_forall (fun _ hv => hz hv))
  have hv : volume.real B = ρ^d * volume.real (unitBall d) := by
    unfold B
    rw [unit_volume,Measure.addHaar_real_closedBall volume _ hρ,finrank_euclideanSpace_fin]
  rw [setIntegral_const,smul_eq_mul,hv,
    integral_add (f := fun v => C.cap a v - C.cap b v) (g := fun _ => c) ((C.int_cap a).sub (C.int_cap b))
      (integrableOn_const (measure_closedBall_lt_top (μ := volume)).ne),
    integral_sub (C.int_cap a) (C.int_cap b),setIntegral_const,smul_eq_mul] at h
  change ρ^d * g ≤ _ / volume.real (unitBall d) - _ / volume.real (unitBall d) + c
  rw [← sub_div,← sub_le_iff_le_add,le_div_iff₀ (unit_pos d)]
  linarith only [h]

end ParticleReview.Shrinking.SeparationChain
