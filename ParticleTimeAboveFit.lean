module

public import ParticleTimeAboveActual
public import ParticleTimeAboveTable
public import ParticleTimeLargeRank
public import ParticleTimeRegimeCombine

/-! # Actual moment comparisons at and above the mesh

The common deterministic scaling cancels in the ratio of variances.
For the signed bias the scaling is essential when the mesh ratio diverges.
We use the original moment fit with its critical-dimension indicator.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Set Topology
namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {x : Point d}

/-- The error is measured in units of the finer time scale when needed. -/
def aboveError (δ t : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  let K := firstHitTime M (δ n) n
  let P := runLaw M.toSamplerData n
  let p := peakExponent M
  let s := (population n)^p
  let b := meshFitBias M δ n ω - s * (t n - ∫ w, K w ∂P)
  max ((max 1 (population n * δ n))^((1:ℝ)/2-p) * |b|)
    |(meshFitVariance M δ n ω / s^2) / variance K P - 1|

private theorem compare_fits {s : ℕ → ℝ} {V μ c : ℝ}
    (hs : ∀ n, 0 < s n) (hV : 0 < V)
    (hc : Tendsto (fun n => (max 1 (population n * δ n))^((1:ℝ)/2-peakExponent M) / s n)
      atTop (𝓝 c))
    (hb : Tendsto (fun z => s z.1 * meshFitBias M δ z.1 z.2) (probabilityRows M) (𝓝 μ))
    (hv : Tendsto (fun z => (s z.1)^2 * meshFitVariance M δ z.1 z.2) (probabilityRows M) (𝓝 V))
    (hm : Tendsto (fun n => s n * ((population n)^peakExponent M *
      (t n - ∫ w, firstHitTime M (δ n) n w ∂runLaw M.toSamplerData n))) atTop (𝓝 μ))
    (hvar : Tendsto (fun n => (s n)^2 * (((population n)^peakExponent M)^2 *
      variance (firstHitTime M (δ n) n) (runLaw M.toSamplerData n))) atTop (𝓝 V))
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ aboveError M δ t n ω}) atTop (𝓝 0) := by
  have hn := probabilityRows_atTop M
  have h₁ := (hc.comp hn).mul (hb.sub (hm.comp hn)).abs
  have h₂ := ((hv.div (hvar.comp hn) hV.ne').sub_const 1).abs
  have h := h₁.max h₂
  simp only [sub_self,abs_zero,mul_zero,div_self hV.ne',max_self,Function.comp_def] at h
  refine ((probabilityRows_iff M).mp h ε he).congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq,sub_zero,aboveError,← mul_sub,abs_mul,abs_of_pos (hs n),
    Pi.div_apply,mul_div_mul_left _ _ (pow_ne_zero 2 (hs n).ne'),div_div]
  rw [abs_of_nonneg (le_max_of_le_right (abs_nonneg _)), ← mul_assoc, div_mul_cancel₀ _ (hs n).ne']

theorem above_error_large (hx : M.V x = 0) (h : Regime M δ t)
    (hb : Tendsto (fun n => population n * δ n) atTop atTop) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ aboveError M δ t n ω}) atTop (𝓝 0) := by
  obtain ⟨hV,hm,hvar⟩ := above_actual M hx h hb
  obtain ⟨hf,hv⟩ := above_table M hx (large_rank M x) h.1 h.2.1 hb h.2.2.2
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hp (n) := mul_pos (regime_population_pos n) (h.1 n)
  refine compare_fits M (fun n => Real.rpow_pos_of_pos (mul_pos (hp n) hz) _) hV
    (c := (M.evidence^((1:ℝ)/2-peakExponent M))⁻¹) ?_ hf hv hm hvar ε he
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hb.eventually_ge_atTop 1] with n hn
  rw [max_eq_right hn, Real.mul_rpow (hp n).le hz.le, ← div_div,
    div_self (Real.rpow_pos_of_pos (hp n) _).ne',one_div (M.evidence ^ _)]

theorem above_error_finite (hx : M.V x = 0) (h : Regime M δ t)
    {ρ : ℝ} (hr : 0 < ρ) (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ))
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ aboveError M δ t n ω}) atTop (𝓝 0) := by
  obtain ⟨hδ,_,ht,hdim⟩ := h
  obtain ⟨_,hm,hvar⟩ := mesh_time_bias_variance_model M hx hδ hr hρ ht hdim
  obtain ⟨_,h₁,h₂⟩ := meshEndpointLaw_moments M x hr hdim
  rw [← h₁] at hm
  rw [← h₂] at hvar
  have hc := (tendsto_const_nhds (x := (1:ℝ)) |>.max hρ).rpow_const
    (p := (1:ℝ)/2-peakExponent M) (Or.inl (zero_lt_one.trans_le (le_max_left ..)).ne')
  refine compare_fits M (s := fun _ => 1) (fun _ => one_pos)
    (meshEndpointLaw_variance_pos M x hr hdim) (hc.div_const 1)
    (μ := ∫ y, y ∂(meshEndpointLaw M x hr : Measure ℝ)) ?_ ?_ ?_ ?_ ε he
  · simpa only [one_mul] using meshFitBias_limit M hx hδ hr hρ hdim
  · simpa only [one_pow,one_mul] using meshFitVariance_limit M hx hδ hr hρ hdim
  · simpa only [one_mul] using hm
  · simpa only [one_pow,one_mul] using hvar

/-- A positive lower bound permits both bounded and diverging subsequences.
Mask rows below the bound before applying the unrestricted schedule theorem. -/
theorem above_moments (δ t : ℕ → ℝ) : AboveMoments M δ t := by
  intro h a ha hlow ε he
  obtain ⟨x,hx⟩ := M.minimum_zero
  let F (n : ℕ) (e v : ℝ) := if a ≤ population n * e then
    runLaw M.toSamplerData n {ω | ε ≤ aboveError M (fun _ => e) (fun _ => v) n ω} else 0
  have hf : Tendsto (fun n => F n (δ n) (t n)) atTop (𝓝 0) := by
    refine all_schedules M F 0 ?_ h
    intro D T hr hcase
    rcases hcase with hb | ⟨ρ,hρ,hm⟩ | ⟨h0,-⟩
    · refine (above_error_large M hx hr hb ε he).congr' ?_
      filter_upwards [hb.eventually_ge_atTop a] with n hn
      exact (ite_eq_left hn).symm
    · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (above_error_finite M hx hr hρ hm ε he) (fun _ => zero_le) ?_
      intro n
      dsimp only [F]
      split
      · exact le_rfl
      · exact zero_le
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [h0.eventually_lt_const ha] with n hn
      exact (ite_eq_right hn.not_ge).symm
  exact hf.congr' (hlow.mono fun _ hn => ite_eq_left hn)

end ParticleReview.Shrinking.TimeClosure
