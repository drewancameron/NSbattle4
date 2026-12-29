module

public import ParticleTimeClosureDefs

/-! # Fitted bias and variance above the mesh on the finer scale

Assume the large-mass endpoint of the deterministic rank table. The
sequential statement transfers to the filter of diverging masses. The
fitted mass of the same run then enters the table, and its ratio to the
deterministic mass tends to one in probability on the original rows.
The centring uses the fitted mass itself.
-/

@[expose] public section
noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ} (M : Model d)

/-- Mean and actual variance of an affine image read from the table. -/
private theorem above_table_scale (hdim : 4*M.b ≤ (d:ℝ)) (u : Ioi (0:ℝ)) (a c : ℝ) :
    (∫ y, a * (y - c) ∂rankLaw M u) =
      a * ((timeRankTable M (peakExponent_pos M) u).1 - c) ∧
    variance (fun y => a * (y - c)) (rankLaw M u) =
      a^2 * (timeRankTable M (peakExponent_pos M) u).2.2 := by
  have hp : MemLp id 2 (rankLaw M u) :=
    (time_rank_rows M (peakExponent_pos M) (timeFit_power_le M hdim) (fun _ => u) u
      tendsto_const_nhds).2.1
  constructor
  · change (∫ y, a * (id y - c) ∂rankLaw M u) = a * ((∫ y, id y ∂rankLaw M u) - c)
    rw [integral_const_mul,integral_sub (hp.integrable one_le_two) (integrable_const c),
      integral_const,probReal_univ,one_smul]
  · change variance (fun y => a * (id y - c)) (rankLaw M u) = a^2 * variance id (rankLaw M u)
    rw [variance_const_mul,variance_sub_const hp.aestronglyMeasurable]

/-- The large-mass endpoint along the filter of diverging positive masses. -/
private theorem above_table_large {x : Point d} (hx : M.V x = 0) (hl : LargeRank M x)
    (hdim : 4*M.b ≤ (d:ℝ)) :
    Tendsto (fun u : Ioi (0:ℝ) => u.val^((1:ℝ)/2-peakExponent M) *
        ((timeRankTable M (peakExponent_pos M) u).1 -
          u.val^peakExponent M / (peakExponent M + 1)))
      (comap Subtype.val atTop) (𝓝 0) ∧
    Tendsto (fun u : Ioi (0:ℝ) => (u.val^((1:ℝ)/2-peakExponent M))^2 *
        (timeRankTable M (peakExponent_pos M) u).2.2)
      (comap Subtype.val atTop)
      (𝓝 (rareCoefficient M x * timeBandStepConstant (peakExponent M))) := by
  have hq : 0 ≤ rareCoefficient M x * timeBandStepConstant (peakExponent M) := by
    have hp := peakExponent_pos M
    refine mul_nonneg (rareCoefficient_mem_Ioo M x).1.le ?_
    unfold timeBandStepConstant
    exact div_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
      (mul_nonneg (by linarith only [hp]) (by linarith only [hp]))
  have key (u : ℕ → Ioi (0:ℝ)) (hu : Tendsto u atTop (comap Subtype.val atTop)) :=
    (hl hx hdim u (tendsto_comap_iff.mp hu)).2
  constructor
  · refine tendsto_iff_seq_tendsto.mpr fun u hu => ?_
    have h := (key u hu).2.2.1
    simp only [id_eq,integral_id_gaussianReal] at h
    refine h.congr fun n => ?_
    exact (above_table_scale M hdim (u n) _ _).1
  · refine tendsto_iff_seq_tendsto.mpr fun u hu => ?_
    have h := (key u hu).2.2.2.2
    rw [variance_id_gaussianReal,Real.coe_toNNReal _ hq] at h
    refine h.congr fun n => ?_
    exact (above_table_scale M hdim (u n) _ _).2

/-- Fitted bias and variance on the finer scale for diverging mesh ratios.
The table argument and the centring both use the fitted mass of the run. -/
theorem above_table {d : ℕ} (M : Model d) {x : Point d} {δ : ℕ → ℝ}
    (hx : M.V x = 0) (hl : LargeRank M x) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0))
    (hb : Tendsto (fun n => population n * δ n) atTop atTop) (hdim : 4*M.b ≤ (d:ℝ)) :
    let p := peakExponent M
    let S := fun n => (population n * δ n * M.evidence)^((1:ℝ)/2-p)
    let V := rareCoefficient M x * ((meshPeakCoefficient M x)^2 * timeBandStepConstant p) +
      (if p = 1/2 then 1/M.evidence else 0)^2 * lateVariance M
    Tendsto (fun z => S z.1 * meshFitBias M δ z.1 z.2) (probabilityRows M) (𝓝 0) ∧
    Tendsto (fun z => (S z.1)^2 * meshFitVariance M δ z.1 z.2) (probabilityRows M) (𝓝 V) := by
  change Tendsto (fun z => (population z.1 * δ z.1 * M.evidence)^((1:ℝ)/2-peakExponent M) *
      meshFitBias M δ z.1 z.2) (probabilityRows M) (𝓝 0) ∧
    Tendsto (fun z => ((population z.1 * δ z.1 * M.evidence)^((1:ℝ)/2-peakExponent M))^2 *
      meshFitVariance M δ z.1 z.2) (probabilityRows M)
      (𝓝 (rareCoefficient M x * ((meshPeakCoefficient M x)^2 *
          timeBandStepConstant (peakExponent M)) +
        (if peakExponent M = 1/2 then 1/M.evidence else 0)^2 * lateVariance M))
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hN (n : ℕ) : 0 < population n := by unfold population; positivity
  have hdp : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hiff : peakExponent M = 1/2 ↔ (d:ℝ) = 4*M.b := by
    unfold peakExponent
    rw [div_eq_iff hdp.ne']
    constructor <;> intro h <;> linarith only [h]
  let w := fun z : Σ n, Noise M.toSamplerData n =>
    remainingWeight z.1 (stopIndex M.toSamplerData z.1 z.2 (δ z.1)) / δ z.1
  let u := fun z : Σ n, Noise M.toSamplerData n => timeFitMass M δ z.1 z.2
  let r := fun z : Σ n, Noise M.toSamplerData n =>
    (M.evidence / w z)^((1:ℝ)/2-peakExponent M)
  have hw : Tendsto w (probabilityRows M) (𝓝 M.evidence) := probabilityRows_weight M hδ hd
  have hwpos (z : Σ n, Noise M.toSamplerData n) : 0 < w z :=
    div_pos (Real.exp_pos _) (hδ z.1)
  have huw (z : Σ n, Noise M.toSamplerData n) :
      (u z).val = population z.1 * δ z.1 * w z := by
    change population z.1 * remainingWeight z.1 (stopIndex M.toSamplerData z.1 z.2 (δ z.1)) =
      population z.1 * δ z.1 *
        (remainingWeight z.1 (stopIndex M.toSamplerData z.1 z.2 (δ z.1)) / δ z.1)
    rw [mul_assoc,mul_div_cancel₀ _ (hδ z.1).ne']
  have hu : Tendsto u (probabilityRows M) (comap Subtype.val atTop) := by
    refine tendsto_comap_iff.mpr ?_
    refine ((hb.comp (probabilityRows_atTop M)).atTop_mul_pos hz hw).congr fun z => ?_
    exact (huw z).symm
  have hr : Tendsto r (probabilityRows M) (𝓝 1) := by
    have h0 : Tendsto (fun z => M.evidence / w z) (probabilityRows M) (𝓝 1) := by
      have h := (tendsto_const_nhds (x := M.evidence)).div hw hz.ne'
      rwa [div_self hz.ne'] at h
    have h := h0.rpow_const (p := (1:ℝ)/2-peakExponent M) (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at h
  have hS (z : Σ n, Noise M.toSamplerData n) :
      (population z.1 * δ z.1 * M.evidence)^((1:ℝ)/2-peakExponent M) =
        r z * (u z).val^((1:ℝ)/2-peakExponent M) := by
    change _ = (M.evidence / w z)^((1:ℝ)/2-peakExponent M) *
      (u z).val^((1:ℝ)/2-peakExponent M)
    rw [huw z,← Real.mul_rpow (div_pos hz (hwpos z)).le
      (mul_pos (mul_pos (hN z.1) (hδ z.1)) (hwpos z)).le]
    congr 1
    rw [div_mul_eq_mul_div,eq_div_iff (hwpos z).ne']
    ring
  obtain ⟨h1,h2⟩ := above_table_large M hx hl hdim
  have hc := timePilot_limit M hx hδ hd
  constructor
  · have h := (hc.mul hr).mul (h1.comp hu)
    rw [mul_zero] at h
    refine h.congr fun z => ?_
    change timePilot M δ z.1 z.2 * r z * ((u z).val^((1:ℝ)/2-peakExponent M) *
        ((timeRankTable M (peakExponent_pos M) (u z)).1 -
          (u z).val^peakExponent M / (peakExponent M + 1))) =
      (population z.1 * δ z.1 * M.evidence)^((1:ℝ)/2-peakExponent M) *
        (timePilot M δ z.1 z.2 * ((timeRankTable M (peakExponent_pos M) (u z)).1 -
          (u z).val^peakExponent M / (peakExponent M + 1)))
    rw [hS z]
    ring
  · have hE : Tendsto (fun z : Σ n, Noise M.toSamplerData n =>
        ((population z.1 * δ z.1 * M.evidence)^((1:ℝ)/2-peakExponent M))^2 *
          (if (d:ℝ) = 4*M.b then timeFitEvidence M δ z.1 z.2 else 0)) (probabilityRows M)
        (𝓝 ((if peakExponent M = 1/2 then 1/M.evidence else 0)^2 * lateVariance M)) := by
      by_cases h : (d:ℝ) = 4*M.b
      · have hp : peakExponent M = 1/2 := hiff.mpr h
        have e : (1/M.evidence)^2 * lateVariance M = lateVariance M / M.evidence^2 := by
          ring
        rw [ite_eq_left hp,e]
        refine (timeFitEvidence_shrinking M hδ hd).congr fun z => ?_
        rw [ite_eq_left h,hp,sub_self,Real.rpow_zero,one_pow,one_mul]
      · have hp : ¬ peakExponent M = 1/2 := mt hiff.mp h
        rw [ite_eq_right hp]
        refine (tendsto_const_nhds (x := (0:ℝ)^2 * lateVariance M)).congr fun z => ?_
        rw [ite_eq_right h]
        ring
    have h := (((hc.pow 2).mul (hr.pow 2)).mul (h2.comp hu)).add hE
    have hV : rareCoefficient M x * ((meshPeakCoefficient M x)^2 *
          timeBandStepConstant (peakExponent M)) +
        (if peakExponent M = 1/2 then 1/M.evidence else 0)^2 * lateVariance M =
        (meshPeakCoefficient M x)^2 * 1^2 *
          (rareCoefficient M x * timeBandStepConstant (peakExponent M)) +
        (if peakExponent M = 1/2 then 1/M.evidence else 0)^2 * lateVariance M := by
      ring
    rw [hV]
    refine h.congr fun z => ?_
    change (timePilot M δ z.1 z.2)^2 * (r z)^2 *
        (((u z).val^((1:ℝ)/2-peakExponent M))^2 *
          (timeRankTable M (peakExponent_pos M) (u z)).2.2) +
        ((population z.1 * δ z.1 * M.evidence)^((1:ℝ)/2-peakExponent M))^2 *
          (if (d:ℝ) = 4*M.b then timeFitEvidence M δ z.1 z.2 else 0) =
      ((population z.1 * δ z.1 * M.evidence)^((1:ℝ)/2-peakExponent M))^2 *
        ((timePilot M δ z.1 z.2)^2 * (timeRankTable M (peakExponent_pos M) (u z)).2.2 +
          if (d:ℝ) = 4*M.b then timeFitEvidence M δ z.1 z.2 else 0)
    rw [hS z]
    ring

end ParticleReview.Shrinking.TimeClosure
