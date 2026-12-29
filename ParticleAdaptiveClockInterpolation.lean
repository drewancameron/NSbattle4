module

public import ParticleAdaptiveClockPolygon

/-! # Uniform logarithmic interpolation errors on the physical rows (G5.52)

A single constant works for the two cutoff conventions and for both orders
of logging and interpolation. Measurability of the time supremum uses right
continuity on a full-measure set, since the physical polygon could vanish
on an exceptional run. No positive floor is imposed on the sampler.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Real Filter
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} {H : ℝ} (S : AdaptiveRule M)

private theorem ae_supError_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ → ℝ} {Y : Ω → ℝ} (hH : 0 ≤ H)
    (hm : ∀ t ∈ Icc 0 H, Measurable (fun ω => X ω t))
    (hg : ∀ᵐ ω ∂μ, (∀ t ∈ Ico 0 H, ContinuousWithinAt (X ω) (Ici t) t) ∧
      ∀ t ∈ Icc 0 H, |X ω t| ≤ Y ω) :
    AEStronglyMeasurable (supError H X) μ ∧ ∀ᵐ ω ∂μ, ‖supError H X ω‖ ≤ Y ω := by
  classical
  constructor
  · obtain ⟨A,hA,hmA,hμA⟩ := exists_measurable_superset_of_null (ae_iff.mp hg)
    let Z := fun ω t => if ω ∈ A then (0:ℝ) else X ω t
    have hg' (ω) (hω : ω ∉ A) :
        (∀ t ∈ Ico 0 H, ContinuousWithinAt (X ω) (Ici t) t) ∧
          ∀ t ∈ Icc 0 H, |X ω t| ≤ Y ω := by
      by_contra hn
      exact hω (hA hn)
    have hz : Measurable (supError H Z) := by
      apply measurable_supError_of_right hH
      · exact fun t ht => Measurable.ite hmA measurable_const (hm t ht)
      · intro ω t ht
        by_cases hω : ω ∈ A
        · simp only [Z,ite_eq_left hω]
          exact continuousWithinAt_const
        · simpa only [Z,ite_eq_right hω] using (hg' ω hω).1 t ht
      · intro ω
        by_cases hω : ω ∈ A
        · exact ⟨0,fun t _ => by simp [Z,hω]⟩
        · exact ⟨Y ω,fun t ht => by simpa only [Z,ite_eq_right hω] using (hg' ω hω).2 t ht⟩
    apply hz.aestronglyMeasurable.congr
    filter_upwards [show ∀ᵐ ω ∂μ, ω ∉ A by simpa [ae_iff] using hμA] with ω hω
    simp only [supError,Z,ite_eq_right hω]
  · let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
    filter_upwards [hg] with ω hω
    rw [supError, Real.norm_of_nonneg (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _)]
    exact ciSup_le fun t => hω.2 _ t.2

theorem measurable_interpolatedClock (order : ClockInterpolation) (h : CutoffKind)
    (H : ℝ) (n : ℕ) (t : ℝ) :
    Measurable (fun ω => S.interpolatedClock order h H n ω t) := by
  cases order with
  | massFirst => exact (((S.measurable_cutoffPolygon H n t h).log.neg.sub_const _).const_mul _)
  | logFirst =>
    apply Measurable.const_mul
    apply Measurable.sub_const
    by_cases ht : H = 0 ∨ t = H
    · simp only [polygon,ite_eq_left ht]
      exact (S.measurable_cutoffAt h n t).log.neg
    · simp only [polygon,ite_eq_right ht]
      exact ((S.measurable_cutoffAt h n _).log.neg.const_mul _).add
        ((S.measurable_cutoffAt h n _).log.neg.const_mul _)

private theorem interpolatedClock_ae_sup (order : ClockInterpolation) (h : CutoffKind)
    (E : S.Envelope H) (hH : 0 ≤ H) (n : ℕ) :
    let X := supError H (fun ω t =>
      S.interpolatedClock order h H n ω t - S.scaledLogClock h n ω t)
    AEStronglyMeasurable X (runLaw M.toSamplerData n) ∧
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ‖X ω‖ ≤
      S.clockTaylorBound n H ω + exp H * S.scaledCutoffOffsetSup n H ω := by
  intro X
  apply ae_supError_bound hH (fun t _ =>
    (S.measurable_interpolatedClock order h H n t).sub (S.measurable_scaledLogClock h n t))
  filter_upwards [S.ae_interpolatedClock_le E hH n] with ω hω
  refine ⟨fun t ht => ?_,fun t ht => (hω h ⟨t,ht⟩).2 order⟩
  have hpoly (w : ℝ → CutoffKind → ℝ) :
      ContinuousWithinAt (fun u => polygon H (n+2) w u h) (Ici t) t := by
    have hp := continuousOn_polygon (by omega : 0 < n+2) H w t (Ico_subset_Icc_self ht)
    exact continuousWithinAt_pi.mp (hp.mono_of_mem_nhdsWithin
      (show Icc 0 H ∈ 𝓝[≥] t from
        mem_of_superset (Icc_mem_nhdsGE ht.2) (Icc_subset_Icc_left ht.1))) h
  have hlog : ContinuousWithinAt (fun u => -log (S.cutoffAt h n ω u)) (Ici t) t :=
    tendsto_const_nhds.congr' ((S.eventually_cutoffAt_eq_right h n ω t).mono fun _ hu =>
      congrArg (fun x => -log x) hu.symm)
  apply ContinuousWithinAt.sub _ ((hlog.sub continuousWithinAt_id).const_mul _)
  cases order with
  | massFirst =>
    have hp : ContinuousWithinAt (fun u => S.cutoffPolygon H n ω u h) (Ici t) t :=
      hpoly (fun u j => S.cutoffAt j n ω u)
    have hpos := (hω h ⟨t,Ico_subset_Icc_self ht⟩).1
    exact (((hp.log hpos.ne').neg.sub continuousWithinAt_id).const_mul _)
  | logFirst =>
    exact ((hpoly (fun u j => -log (S.cutoffAt j n ω u))).sub continuousWithinAt_id).const_mul _

/-- G5.52 for either order of logarithm and interpolation. The supremum
over the closed horizon precedes integration on the algorithm's own row.
All positive integer orders are covered, from the first population onward. -/
theorem interpolatedClock_comparison {c C : ℝ} (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
    (hH : 0 ≤ H) (p : ℕ) (hp : 0 < p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ order h,
      let X := fun n => supError H (fun ω t =>
        S.interpolatedClock order h H n ω t - S.scaledLogClock h n ω t)
      (∀ n, MemLp (X n) p (runLaw M.toSamplerData n) ∧
        lpNorm (X n) p (runLaw M.toSamplerData n) ≤
          (A + exp H * (log (population n + 1) + p)) / sqrt (population n)) ∧
      Tendsto (fun n => lpNorm (X n) p (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  obtain ⟨E,hsel⟩ := S.movingCut_inputs κ hc hcC hS hH
  obtain ⟨A,hA,hT⟩ := S.clockTaylorBound_moment _ E hsel hH p hp
  refine ⟨A,hA,?_⟩
  intro order h X
  let D := fun n => lpNorm (S.scaledCutoffOffsetSup n H) p (runLaw M.toSamplerData n)
  have hd (n) := S.scaledCutoffOffsetSup_moment_order n p hp hH
  have hm (n) : MemLp (X n) p (runLaw M.toSamplerData n) ∧
      lpNorm (X n) p (runLaw M.toSamplerData n) ≤ A / sqrt (population n) + exp H * D n := by
    obtain ⟨hx,hdom⟩ := S.interpolatedClock_ae_sup order h E hH n
    let V := S.clockTaylorBound n H + exp H • S.scaledCutoffOffsetSup n H
    have hv : MemLp V p (runLaw M.toSamplerData n) :=
      (hT n).1.add ((hd n).1.const_smul _)
    refine ⟨hv.mono' hx hdom, ?_⟩
    calc
      _ ≤ lpNorm V p (runLaw M.toSamplerData n) :=
        ENNReal.toReal_mono hv.eLpNorm_ne_top (eLpNorm_mono_ae_real hx hdom)
      _ ≤ lpNorm (S.clockTaylorBound n H) p (runLaw M.toSamplerData n) +
          lpNorm (exp H • S.scaledCutoffOffsetSup n H) p (runLaw M.toSamplerData n) :=
        lpNorm_add_le (hT n).1 (by exact_mod_cast hp : 1 ≤ (p : ENNReal))
      _ ≤ _ := by
        rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (exp_pos H).le]
        exact add_le_add (hT n).2 le_rfl
  constructor
  · intro n
    refine ⟨(hm n).1,(hm n).2.trans ?_⟩
    rw [add_div,mul_div_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hd n).2 (exp_pos _).le)
  · apply squeeze_zero (fun _ => lpNorm_nonneg) (fun n => (hm n).2)
    have hN : Tendsto population atTop atTop :=
      tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
    have h₁ := (tendsto_sqrt_atTop.comp hN).const_div_atTop A
    have h₂ := (S.tendsto_lpNorm_scaledCutoffOffsetSup p hp hH).const_mul (exp H)
    simpa only [D,Function.comp_apply,mul_zero,add_zero] using h₁.add h₂

end ParticleReview.AdaptiveRule
