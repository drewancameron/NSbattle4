module

public import TimeBirthBracket

/-! # Predictable cross brackets for continuous curves of bounded continuous tests -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace NestedSampling
variable {d : ℕ}

/-- Evaluate a compact-horizon test curve at real time, extending it constantly
at each endpoint. -/
def clockTestAt {H : ℝ} (hH : 0 ≤ H) (f : C(ClockInterval H, Point d →ᵇ ℝ))
    (s : ℝ) : Point d →ᵇ ℝ := f (projIcc 0 H hH s)

private theorem continuous_fluidMean_curve (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f : C(ClockInterval H, Point d →ᵇ ℝ)) :
    Continuous (fun t : ClockInterval H => fluidLiveMean M t (f t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  apply (continuous_fluidLiveMean_on_clock M hH (f t)).continuousAt.tendsto.congr_dist
  have hzero : Tendsto (fun s => dist (f t) (f s)) (𝓝 t) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := f t)).dist (f.continuous.tendsto t)
  apply squeeze_zero (fun _ => dist_nonneg) _ hzero
  intro s
  let μ := strictTrimProbability M (fluidRecordPath M hH s) (fluidCutoffPath H s)
    (fluidRecordPath_cut_mass M hH s)
  have he (u : Point d →ᵇ ℝ) : fluidLiveMean M s u = ∫ x, u x ∂(μ : Measure _) :=
    (fluidRecordPath_integral_cut M hH s u).symm
  rw [he, he, dist_eq_norm_sub, dist_eq_norm_sub, ← integral_sub ((f t).integrable _) ((f s).integrable _)]
  exact (f t - f s).norm_integral_le_norm _

private theorem uniform_survivorMean_curve (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (row : ℕ → ℕ) (hr : Tendsto row atTop atTop)
    (ω : ∀ i, Noise M.toSamplerData (row i))
    (hp : Tendsto (fun i => recordMeasurePath M (row i) (ω i) H) atTop (𝓝 (fluidRecordPath M hH)))
    (hinj : ∀ i k, InjOn M.mass (recordedSites M.toSamplerData (row i) (ω i) k))
    (f : C(ClockInterval H, Point d →ᵇ ℝ)) :
    TendstoUniformly (fun i (s : ClockInterval H) =>
      let k := completed (row i) s
      survivorBirthMean M.toSamplerData (live M.toSamplerData (row i) (ω i) k) ((ω i).2 k).1
        (clockTestAt hH f (k / population (row i))))
      (fun s => fluidLiveMean M s (f s)) atTop := by
  rw [← tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace,
    tendstoLocallyUniformly_iff_forall_tendsto]
  intro t
  let L := (atTop : Filter ℕ) ×ˢ 𝓝 t
  let K (z : ℕ × ClockInterval H) := completed (row z.1) z.2
  let A (z : ℕ × ClockInterval H) := projIcc 0 H hH (K z / population (row z.1))
  let P (z : ℕ × ClockInterval H) := survivorBirthMean M.toSamplerData
    (live M.toSamplerData (row z.1) (ω z.1) (K z)) ((ω z.1).2 (K z)).1
  have ht : Tendsto (fun z : ℕ × ClockInterval H => z.2) L (𝓝 t) := tendsto_snd
  have hi : Tendsto (fun z : ℕ × ClockInterval H => z.1) L atTop := tendsto_fst
  have hsmall : Tendsto (fun z : ℕ × ClockInterval H => 1 / population (row z.1)) L (𝓝 0) :=
    (Filter.Tendsto.const_div_atTop (tendsto_atTop_add_const_right atTop (2 : ℝ)
      tendsto_natCast_atTop_atTop) _).comp (hr.comp hi)
  have hA : Tendsto A L (𝓝 t) := by
    apply ht.congr_dist
    apply squeeze_zero (fun _ => dist_nonneg) _ hsmall
    intro z
    let N := population (row z.1)
    have hN : 0 < N := by dsimp [N,population]; positivity
    have hg : (K z : ℝ)/N ≤ z.2 := (div_le_iff₀ hN).mpr (by
      rw [mul_comm]; exact Nat.floor_le (mul_nonneg hN.le z.2.2.1))
    have hmem : (K z : ℝ)/N ∈ Icc 0 H := ⟨div_nonneg (Nat.cast_nonneg _) hN.le, hg.trans z.2.2.2⟩
    change dist z.2 (projIcc 0 H hH ((K z : ℝ)/N)) ≤ 1/N
    rw [projIcc_of_mem _ hmem]
    change |(z.2:ℝ) - (K z : ℝ)/N| ≤ 1/N
    rw [abs_of_nonneg (sub_nonneg.mpr hg), le_div_iff₀ hN, sub_mul, div_mul_cancel₀ _ hN.ne', mul_comm]
    exact (sub_le_iff_le_add').mpr (Nat.lt_floor_add_one (N*(z.2:ℝ))).le
  have hfixed := tendstoUniformly_survivorBirthMean_of_fluidRecordPath M hH row hr ω hp hinj (f t)
  have hP : Tendsto (fun z => P z (f t)) L (𝓝 (fluidLiveMean M t (f t))) :=
    (show TendstoUniformly (fun z : ℕ × ClockInterval H => fun s : ClockInterval H =>
      let k := completed (row z.1) s
      survivorBirthMean M.toSamplerData (live M.toSamplerData (row z.1) (ω z.1) k)
        ((ω z.1).2 k).1 (f t)) (fun s => fluidLiveMean M s (f t)) L from
      fun U hU => hi.eventually (hfixed U hU)).tendsto_comp
        (continuous_fluidLiveMean_on_clock M hH (f t)).continuousAt ht
  have hcurve : Tendsto (fun z => P z (f (A z))) L (𝓝 (fluidLiveMean M t (f t))) := by
    apply hP.congr_dist
    have hd : Tendsto (fun z => dist (f t) (f (A z))) L (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := f t)).dist ((f.continuous.tendsto t).comp hA)
    apply squeeze_zero (fun _ => dist_nonneg) _ hd
    intro z
    exact abs_survivorBirthMean_sub_le M.toSamplerData _ _ (f t).continuous.measurable
      (f (A z)).continuous.measurable (f t).norm_coe_le_norm (f (A z)).norm_coe_le_norm
      (fun x => by rw [dist_eq_norm_sub]; exact (f t - f (A z)).norm_coe_le_norm x)
  exact (((continuous_fluidMean_curve M hH f).tendsto t).comp ht |>.prodMk_nhds hcurve).mono_right
    (nhds_le_uniformity _)

/-- The deletion-history cross bracket, using at event k+1 the values of both
test curves at k/N, converges uniformly in actual row probability. -/
theorem continuousTimeBirthBracketLLN (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f g : C(ClockInterval H, Point d →ᵇ ℝ)) {ε : ℝ} (hε : 0 < ε) :
    let D := M.toSamplerData
    Tendsto (fun n => runLaw D n {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (clockTestAt hH f s) (clockTestAt hH g s)) -
        (∑ k ∈ Finset.range (completed n t), birthPredictableCov D n k
          (clockTestAt hH f (k / population n)) (clockTestAt hH g (k / population n)) ω) /
          population n|}) atTop (𝓝 0) := by
  apply record_concentration_transfer M (fluidRecordPath M hH) (fluidRecordPath_concentration M hH)
  intro row hr ω hp hinj
  let p (i k : ℕ) := birthPredictableCov M.toSamplerData (row i) k
    (clockTestAt hH f (k/population (row i))) (clockTestAt hH g (k/population (row i))) (ω i)
  let v (s : ℝ) := testCov (fluidLiveMean M s) (clockTestAt hH f s) (clockTestAt hH g s)
  have hcov : Continuous (fun s : ClockInterval H => testCov (fluidLiveMean M s) (f s) (g s)) :=
    (continuous_fluidMean_curve M hH (f*g)).sub
      ((continuous_fluidMean_curve M hH f).mul (continuous_fluidMean_curve M hH g))
  have hv : ContinuousOn v (Icc 0 H) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact hcov.congr (fun t => by simp [v, clockTestAt, projIcc_of_mem _ t.2])
  have h := uniform_survivorMean_curve M hH row hr ω hp hinj
  have hm := (tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mpr (h f)).mul₀
    (tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mpr (h g))
    (continuous_fluidMean_curve M hH f) (continuous_fluidMean_curve M hH g)
  have hc : TendstoUniformly (fun i (t : ClockInterval H) => p i (completed (row i) t))
      (fun t => v t) atTop := by
    have hh := (h (f*g)).sub (tendstoLocallyUniformly_iff_tendstoUniformly_of_compactSpace.mp hm)
    simpa only [v, p, testCov, birthPredictableCov, clockTestAt, projIcc_of_mem _ (Subtype.prop _),
      ContinuousMap.mul_apply, BoundedContinuousFunction.coe_mul, Pi.mul_def, Pi.sub_def, Subtype.coe_eta] using hh
  have hb (i k) : |p i k| ≤ ‖f‖*‖g‖ + ‖f‖*‖g‖ := by
    refine (abs_birthPredictableCov_le M (row i) k (ω i) _ _).trans ?_
    have hfg := mul_le_mul (f.norm_coe_le_norm (projIcc 0 H hH (k/population (row i))))
      (g.norm_coe_le_norm (projIcc 0 H hH (k/population (row i)))) (norm_nonneg _) (norm_nonneg _)
    exact add_le_add ((norm_mul_le _ _).trans hfg) hfg
  have hh := tendstoUniformly_completed_sum hH row hr p hb hv hc
  filter_upwards [Metric.tendstoUniformly_iff.mp hh ε hε] with i hi
  rintro ⟨t, ht⟩
  exact (not_lt_of_ge ht) (hi t)

/-- The completed-event conditional cross moments of the two time-dependent
birth innovations have the same integrated covariance limit. -/
theorem completedContinuousTimeBirthBracketLLN (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (f g : C(ClockInterval H, Point d →ᵇ ℝ)) {ε : ℝ} (hε : 0 < ε) :
    let D := M.toSamplerData
    Tendsto (fun n => runLaw D n {ω | ∃ t : ClockInterval H, ε ≤
      |(∫ s in 0..(t:ℝ), testCov (fluidLiveMean M s) (clockTestAt hH f s) (clockTestAt hH g s)) -
        (∑ k ∈ Finset.range (completed n t), (runLaw D n)[birthInnovation D n k
          (clockTestAt hH f (k / population n)) * birthInnovation D n k (clockTestAt hH g (k / population n))
          | completedFiltration D n k] ω) / population n|}) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (continuousTimeBirthBracketLLN M hH f g hε) (fun _ => bot_le)
  intro n
  apply measure_mono_ae
  let F (k : ℕ) := clockTestAt hH f (k/population n)
  let G (k : ℕ) := clockTestAt hH g (k/population n)
  filter_upwards [ae_sum_birthPredictableCov_completed M n (fun k => F k) (fun k => G k)
    (fun k => (F k).continuous.measurable) (fun k => (G k).continuous.measurable)
    (fun k => ⟨_, (F k).norm_coe_le_norm⟩) (fun k => ⟨_, (G k).norm_coe_le_norm⟩)]
    with ω heq
  rintro ⟨t, ht⟩
  exact ⟨t, (heq (completed n t)) ▸ ht⟩

end NestedSampling
