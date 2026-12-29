module

public import ParticleOccupancyStopTimeLaw
import all ParticleOccupancyStopTimeGap
import all ParticleOccupancyStopTimeMedian
import all ParticleLateTimeFailure
import ParticlePlateauMedian

/-! # Divergence of the time advance below one population mesh width

The same deterministic ratio that governs the Gaussian limit also
characterizes escape to positive infinity on the root-population scale.
A bounded ratio along even one subsequence leaves positive probability
below a fixed finite threshold. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

theorem submesh_time_escape (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hratio : Tendsto (occupancyTimeRatio M δ) atTop atTop) (B : ℝ) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      sqrt (population n) * (t n - firstHitTime M (δ n) n ω) ≤ B}) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg,?_⟩
  intro η hη
  obtain ⟨C,D,hC,hD,hdef⟩ := submesh_live_deficit M
  let a := η / 2 / D
  let e := C * a^(peakExponent M)
  have ha : 0 < a := by unfold a; positivity
  have he : 0 < e := by unfold e; positivity
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hd := mesh_tolerance_zero hρ
  have hi := (shrinking_time_corrected_all M hδ hd ht).1
  have hu : Tendsto (fun n => M.evidence * (occupancyTimeRatio M δ n * e / 2 - B))
      atTop atTop := by
    simp only [sub_eq_add_neg]
    exact (tendsto_atTop_add_const_right atTop (-B)
      ((hratio.atTop_mul_const he).atTop_div_const two_pos)).const_mul_atTop hz
  filter_upwards [hdef hδ hd a ha,
    (submesh_fluid_deficit M hδ hρ ht).eventually_le_const (show 0 < e/4 by positivity),
    (escape_bound hi hu).eventually_lt_const (half_pos hη)] with n hn hf hc
  rw [show D * a = η/2 by unfold a; field_simp] at hn
  refine (measureReal_mono ?_).trans_lt ((measureReal_union_le _ _).trans_lt
    ((add_lt_add_of_le_of_lt hn hc).trans_eq (add_halves η)))
  intro ω hω
  apply or_iff_not_imp_left.mpr
  intro hmiss
  have hm : 0 < fluidLiveMean M (t n) M.likelihood :=
    div_pos (remainderCentre_pos M (ht n).1.le) (Real.exp_pos _)
  have hlog := submesh_log_loss (stopMean_pos M δ n ω) hm
    (Real.rpow_pos_of_pos (occupancyNorm_pos n (δ n)) (peakExponent M))
    (show 0 < sqrt (population n) by unfold population; positivity) he
    (le_refl (occupancyTimeRatio M δ n)) (le_of_not_gt hmiss) hf
  change sqrt (population n) * (t n - firstHitTime M (δ n) n ω) ≤ B at hω
  change M.evidence * (occupancyTimeRatio M δ n * e / 2 - B) ≤
    |sqrt (population n) * M.evidence * (t n - firstHitTime M (δ n) n ω +
      log (stopMean M δ n ω / fluidLiveMean M (t n) M.likelihood))|
  apply le_trans _ (neg_le_abs _)
  linarith only [mul_le_mul_of_nonneg_left hlog hz.le,mul_le_mul_of_nonneg_left hω hz.le]

private theorem submesh_time_non_escape (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (B : ℝ) :
    ∃ u : ℝ, ∀ᶠ n in atTop, occupancyTimeRatio M δ n ≤ B →
      1/8 ≤ (runLaw M.toSamplerData n).real {ω |
        sqrt (population n) * (t n - firstHitTime M (δ n) n ω) ≤ u} := by
  let p := peakExponent M
  let U := fun n => population n * occupancyScale n (δ n)
  have hd := mesh_tolerance_zero hρ
  obtain ⟨a,ha,hu⟩ := occupancy_upper M hδ hd 1 (hρ.eventually_le_const zero_lt_one)
    (1/8) (by norm_num)
  obtain ⟨c,hc,hpeak⟩ := peak_oscillation_power M (le_refl p)
  let k := 4 * (c * a^p) + 1
  have hk : 0 < k := by unfold k; positivity
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hi := half_of_gaussian_limit (shrinking_time_corrected_all M hδ hd ht).1
    (toNNReal_pos.mpr (lateVariance_pos M))
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hU : Tendsto U atTop atTop :=
    tendsto_atTop_mono (fun n => population_le_occupancyNorm n (δ n)) hN
  have hA : Tendsto (fun n => a / U n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hU.const_div_atTop a,Eventually.of_forall
      fun n => div_pos ha (occupancyNorm_pos n (δ n))⟩
  refine ⟨B*k,?_⟩
  filter_upwards [hu,(submesh_crossing_mass M hδ hρ ht).eventually_le_const ha,
    hA.eventually hpeak,((tendsto_rpow_atTop (peakExponent_pos M)).comp hU).eventually
      (eventually_ge_atTop k),hi.eventually_const_lt (show (1:ℝ)/4 < 1/2 by norm_num)]
    with n hn hr hosc hs hhalf
  intro hratio
  have hp : 0 < U n := occupancyNorm_pos ..
  have hw : 1 ≤ (U n)^p / k := (one_le_div hk).mpr hs
  have hcost : (U n)^p / k * (c * (a / U n)^p) < min 1 ((1:ℝ)/2) * 1 / 2 := by
    rw [Real.div_rpow ha.le hp.le,show (U n)^p / k * (c * (a^p / (U n)^p)) =
      c * a^p / k by field_simp]
    rw [div_lt_iff₀ hk]
    unfold k
    norm_num
    linarith
  let T := fun ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω)
  have hl : 1/4 < (runLaw M.toSamplerData n).real {ω | a / U n ≤
      currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))} +
      (runLaw M.toSamplerData n).real {ω | T ω ≤ B*k} := by
    refine hhalf.trans_le ((measureReal_mono ?_).trans (measureReal_union_le ..))
    intro ω hω
    apply or_iff_not_imp_left.mpr
    intro hbad
    have hlog := submesh_log_row M n ω _ (ht n).1.le ((le_div_iff₀' hp).mpr hr)
      (lt_of_not_ge hbad) (by positivity) hosc hw zero_lt_one hcost
    let L := log (stopMean M δ n ω / fluidLiveMean M (t n) M.likelihood)
    change (U n)^p / k * |L| < 1 at hlog
    have hsmall : (U n)^p * |L| ≤ k := by
      rw [div_mul_eq_mul_div,div_lt_one hk] at hlog
      exact hlog.le
    have hle : sqrt (population n) * |L| ≤ B * k := by
      have hg := mul_le_mul hratio hsmall (by positivity) ((occupancyTimeRatio_pos M δ n).le.trans hratio)
      refine le_trans ?_ hg
      change _ ≤ sqrt (population n) / (U n)^p * _
      exact le_of_eq (by field_simp)
    change sqrt (population n) * M.evidence * (t n - firstHitTime M (δ n) n ω + L) ≤ 0 at hω
    change T ω ≤ B*k
    rw [mul_comm _ M.evidence,mul_assoc] at hω
    have hneg := nonpos_of_mul_nonpos_right hω hz
    unfold T
    linarith only [hneg,hle,mul_le_mul_of_nonneg_left (neg_le_abs L) (sqrt_nonneg (population n))]
  change 1/8 ≤ (runLaw M.toSamplerData n).real {ω | T ω ≤ B*k}
  unfold U at hl
  linarith only [hl,hn]

theorem submesh_time_escape_iff (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    (∀ B : ℝ, Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      sqrt (population n) * (t n - firstHitTime M (δ n) n ω) ≤ B}) atTop (𝓝 0)) ↔
      Tendsto (occupancyTimeRatio M δ) atTop atTop := by
  refine ⟨fun h => tendsto_atTop.2 fun B => ?_,submesh_time_escape M hδ hρ ht⟩
  obtain ⟨u,hb⟩ := submesh_time_non_escape M hδ hρ ht B
  filter_upwards [hb,(h u).eventually_lt_const (show (0:ℝ) < 1/8 by norm_num)] with n hn hl
  exact le_of_not_gt fun hgt => hl.not_ge (hn hgt.le)

end ParticleReview.Shrinking
