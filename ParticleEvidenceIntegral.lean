module

public import ParticleEvidenceIntegrand
import all SimplexL2

/-! # Integrating a mixed evidence moment on the scheduled rows

The all-time second moments of the record and live mean supply an
integrable bound for the physical cross product. This justifies Fubini on
each row and dominated convergence of the section expectations in G5.55.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter NestedSampling Set
open scoped Topology
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

theorem measurable_evidenceCross (q : Report d H) (n : ℕ) :
    Measurable (Function.uncurry (evidenceCross S q n)) := by
  let Ω := Noise M.toSamplerData n
  have hf : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  have hx : Measurable (fun p : ℝ × Ω => S.centeredRecord n p.2 p.1 M.likelihood) :=
    S.measurable_centeredRecord_param n measurable_snd measurable_fst
      (f := fun _ => M.likelihood) (hf.comp measurable_snd)
  have hv : Measurable (fun p : Ω × ℕ => S.liveMean n p.1 p.2 M.likelihood) :=
    measurable_from_prod_countable_left (measurable_scheduled_liveMean S hf n)
  have hk : Measurable (fun p : ℝ × Ω => completed n p.1) := (measurable_const.mul measurable_fst).nat_floor
  have hc := (continuous_fluidLiveMean_borel M hf (PositivePayoff.likelihood M).bounded).measurable
  have hr : Measurable r := Real.measurable_exp.comp measurable_id.neg
  exact ((measurable_reportValue S q n).comp measurable_snd).mul ((hr.comp measurable_fst).mul
    (hx.sub (((hv.comp (measurable_snd.prodMk hk)).sub (hc.comp measurable_fst)).const_mul _)))

theorem evidenceCross_bound (hrev : S.Reversible) (q : Report d H) (hH : 0 ≤ H) :
    ∃ K : ℝ, ∀ n, ∃ D : Noise M.toSamplerData n → ℝ,
      Integrable D (runLaw M.toSamplerData n) ∧
      (∫ ω, D ω ∂runLaw M.toSamplerData n) ≤ K ∧
      ∀ s ∈ Ioo 0 H, ∀ ω, ‖evidenceCross S q n s ω‖ ≤ D ω := by
  have hf : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  have bf : ∀ x, |M.likelihood x| ≤ 1 := (PositivePayoff.likelihood M).bounded
  obtain ⟨A,_,hA⟩ := S.centeredRecord_sup_moment hrev 2 (by decide) hH
  obtain ⟨B,hB⟩ := live_sup_moment_order_borel S hrev hH 2 (by decide) 1
  obtain ⟨C,hC⟩ := reportValue_moments S hrev q 2 (by decide)
  norm_num only [Nat.cast_ofNat] at hA hB hC
  refine ⟨C*(A*1+B),fun n => ?_⟩
  let μ := runLaw M.toSamplerData n
  let X := supError H (fun ω s => S.centeredRecord n ω s M.likelihood)
  let V := supError H (fun ω s => markedLiveFluctuation S n ω s M.likelihood)
  let Y := reportValue S q n
  have hx : MemLp X 2 μ := (hA n hf bf).1
  have hv : MemLp V 2 μ := (hB hf bf n).1
  have hy : MemLp Y 2 μ := (hC n).1
  refine ⟨fun ω => ‖Y ω‖ * (X+V) ω,hy.norm.integrable_mul (hx.add hv),?_,?_⟩
  · apply (integral_mul_le_lpNorm_two hy.norm (hx.add hv)).trans
    rw [lpNorm_norm hy.aestronglyMeasurable]
    exact mul_le_mul (hC n).2 ((lpNorm_add_le hx (by norm_num)).trans
      (add_le_add (hA n hf bf).2 (hB hf bf n).2)) lpNorm_nonneg (lpNorm_nonneg.trans (hC n).2)
  intro s hs ω
  have hs' : s ∈ Icc 0 H := Ioo_subset_Icc_self hs
  rw [evidenceCross,norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (show 0 < r s from Real.exp_pos _)]
  apply (mul_le_of_le_one_left (abs_nonneg _)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le))).trans
  apply (abs_sub ..).trans
  refine add_le_add ?_ ?_
  · apply le_ciSup (f := fun u : ClockInterval H => |S.centeredRecord n ω u M.likelihood|) _
      (⟨s,hs'⟩ : ClockInterval H)
    exact ⟨2*Real.sqrt (population n)*(1+H)*1,forall_mem_range.mpr fun u =>
      (S.abs_centeredRecord_le n ω u.2.1 hf bf).trans (by gcongr; exact u.2.2)⟩
  · apply le_ciSup (f := fun u : ClockInterval H => |markedLiveFluctuation S n ω u M.likelihood|)
      _ (⟨s,hs'⟩ : ClockInterval H)
    refine ⟨Real.sqrt (population n)*(1+1),forall_mem_range.mpr fun u => ?_⟩
    rw [markedLiveFluctuation,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add
      (abs_liveMean S bf n ω _) (abs_fluidLiveMean M u.2.1 bf))) (Real.sqrt_nonneg _)

theorem integrable_evidenceCross (hrev : S.Reversible) (q : Report d H) (hH : 0 ≤ H) (n : ℕ) :
    Integrable (Function.uncurry (evidenceCross S q n))
      ((volume.restrict (Ioo 0 H)).prod (runLaw M.toSamplerData n)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo 0 H)) := isFiniteMeasure_restrict.mpr (by simp)
  obtain ⟨D,hD,_,hd⟩ := (evidenceCross_bound S hrev q hH).choose_spec n
  apply (hD.comp_snd (volume.restrict (Ioo 0 H))).mono'
    (measurable_evidenceCross S q n).aestronglyMeasurable
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem (μ := volume) (s := Ioo 0 H) measurableSet_Ioo)] with p hp
  exact hd p.1 hp p.2

theorem integral_evidenceCross_limit (hrev : S.Reversible) (q : Report d H) (hH : 0 ≤ H) :
    Tendsto (fun n => ∫ s in Ioo 0 H, ∫ ω, evidenceCross S q n s ω ∂runLaw M.toSamplerData n)
      atTop (𝓝 (∫ s in Ioo 0 H, evidenceIntegrand M (reportField S q) s)) := by
  obtain ⟨K,hK⟩ := evidenceCross_bound S hrev q hH
  apply tendsto_integral_of_dominated_convergence (fun _ => K)
    (fun n => (integrable_evidenceCross S hrev q hH n).integral_prod_left.aestronglyMeasurable)
    (integrableOn_const (by simp))
  · intro n
    obtain ⟨D,hD,hDK,hd⟩ := hK n
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact (norm_integral_le_of_norm_le hD (ae_of_all _ (hd s hs))).trans hDK
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_hasDerivAt_prior_cut M H
      M.toSamplerData.likelihood_measurable (PositivePayoff.likelihood M).bounded] with s hs hd
    exact evidenceCross_limit S hrev q hs hd

end ParticleReview
