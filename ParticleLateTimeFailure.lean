module

public import ParticleLateEntryStop

/-! # Failure of a universal root-population law for the uncorrected hitting time

For d > 4b a polynomially small tolerance forces a fluid live mean
closer to one than the best point seen on the actual run. The resulting
time advance dominates every fixed multiple of the inverse root
population. The crossing is centered exactly, without replacing it by
its logarithmic equivalent. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking

private theorem escape_bound {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : Measure ℝ} [IsProbabilityMeasure ν] {X : ∀ n, Ω n → ℝ}
    (hx : TendstoInDistribution X atTop id μ ν) {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => (μ n).real {ω | a n ≤ |X n ω|}) atTop (𝓝 0) := by
  have hb : ∀ η : ℝ, 0 < η → Tendsto (fun n => μ n
      {ω | η ≤ |(fun _ : Ω n => (a n)⁻¹) ω - 0|}) atTop (𝓝 0) := by
    intro η hη
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_inv_atTop_zero.comp ha).abs.eventually_lt_const
      (show |(0:ℝ)| < η by rwa [abs_zero])] with n hn
    simp only [Function.comp_apply,abs_inv] at hn
    simp [hn.not_ge]
  have h := continuous_comp_slutsky_rows (g := fun z : ℝ × ℝ => z.2 * |z.1|)
    (by fun_prop) hx (fun n => measurable_const (a := (a n)⁻¹)) hb
  have hi := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto
    (isClosed_Ici (a := (1:ℝ)))
  simp only [ProbabilityMeasure.coe_mk,zero_mul,Measure.map_const,measure_univ,one_smul,
    Measure.dirac_apply' _ measurableSet_Ici,Set.indicator_of_notMem
      (show (0:ℝ) ∉ Set.Ici 1 from zero_lt_one.not_ge)] at hi
  have ht := tendsto_of_le_liminf_of_limsup_le bot_le hi
  have hu := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at hu
  refine hu.congr' ?_
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with n hn
  simp only [Function.comp_apply,Measure.map_apply_of_aemeasurable
    (h.forall_aemeasurable n) measurableSet_Ici,Measure.real]
  congr 2
  ext ω
  simp [le_inv_mul_iff₀ hn]

private theorem log_deficit {u m η q : ℝ} (hu : 0 < u) (hm : 0 < m)
    (hq : 0 < q) (hbig : 2 ≤ q*η) (hs : q*(1-m) ≤ 1) (he : u ≤ 1-η) :
    q * log (u/m) ≤ -(q*η)/2 := by
  have h₁ : 1 - η/2 ≤ m := by
    apply le_of_mul_le_mul_left _ hq
    linarith only [hs,hbig]
  have h₂ : u/m ≤ 1 - η/2 := by
    rw [div_le_iff₀ hm]
    have h : 0 ≤ 1 - η/2 := by linarith
    nlinarith only [he,mul_le_mul_of_nonneg_left h₁ h,sq_nonneg η]
  linarith only [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hu hm)) hq.le,
    mul_le_mul_of_nonneg_left h₂ hq.le]

variable {d : ℕ} (M : Model d)

/-- A polynomial tolerance for which √N times (crossing minus actual time)
tends to positive infinity in probability. Every deterministic choice of
the positive fluid crossing gives the same conclusion. -/
theorem shrinking_time_failure (hdim : 4 * M.b < (d : ℝ)) :
    ∃ C : ℝ, 1 < C ∧
      let δ := fun n => r (C * log (population n))
      (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ t : ℕ → ℝ, (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) →
        ∀ B : ℝ, Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
          sqrt (population n) * (t n - firstHitTime M (δ n) n ω) ≤ B}) atTop (𝓝 0) := by
  obtain ⟨c,C,η,hc,hC,_,he,hrare,hfluid⟩ := highDim_peak M hdim
  refine ⟨C,hc.trans hC,?_⟩
  intro δ
  have hC' := zero_lt_one.trans (hc.trans hC)
  have hp (n) : 0 < δ n := exp_pos _
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hd : Tendsto δ atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_log_atTop.comp hN).const_mul_atTop hC')
  refine ⟨hp,hd,?_⟩
  intro t ht B
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hi := (shrinking_time_corrected_all M hp hd ht).1
  have ha : Tendsto (fun n => M.evidence * (sqrt (population n)*η n / 2 - B)) atTop atTop :=
    by
      simp only [sub_eq_add_neg]
      exact (tendsto_atTop_add_const_right atTop (-B) (he.atTop_div_const two_pos)).const_mul_atTop hz
  have hlim := (gaussian_peak_missed M hc hC').add (escape_bound hi ha)
  rw [add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [hrare,he.eventually (eventually_ge_atTop 2),
    (hfluid t ht).eventually_lt_const zero_lt_one] with n hn hbig hs
  refine (measureReal_mono ?_).trans (measureReal_union_le ..)
  intro ω hω
  apply or_iff_not_imp_left.mpr
  intro hmiss
  let K := stopIndex M.toSamplerData n ω (δ n)
  let u := stopMean M δ n ω
  let m := fluidLiveMean M (t n) M.likelihood
  let q := sqrt (population n)
  have hu : u ≤ 1-η n := by
    have hL (i) : M.likelihood (live M.toSamplerData n ω K i) ≤ 1-η n :=
      hn _ (le_of_not_gt fun h => hmiss ⟨K,le_rfl,i,h⟩)
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+2)).mpr
    exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hL i).trans_eq
      (by simp [Label,mul_comm]; ring)
  have hm : 0 < m := div_pos (remainderCentre_pos M (ht n).1.le) (exp_pos _)
  have hlog := log_deficit (stopMean_pos M δ n ω) hm
    (show 0 < q by unfold q population; positivity) hbig hs.le hu
  change q * (t n - firstHitTime M (δ n) n ω) ≤ B at hω
  change M.evidence * (q * η n / 2 - B) ≤
    |q * M.evidence * (t n - firstHitTime M (δ n) n ω + log (u/m))|
  apply le_trans _ (neg_le_abs _)
  change q * log (u/m) ≤ -(q*η n)/2 at hlog
  linarith only [mul_le_mul_of_nonneg_left hlog hz.le,mul_le_mul_of_nonneg_left hω hz.le]

end ParticleReview.Shrinking
