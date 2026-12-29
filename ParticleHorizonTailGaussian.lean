module

public import ParticleHorizonTailPivot
public import MarkedNondegeneracy

/-! # Studentized marked totals on the original Gaussian walk

A prior-nonconstant mark has positive response variance. The total,
the G3 variance fit and the first strict likelihood stop are all from
the same physical row. The rank indicator gives a nondegenerate example.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {f : Point d → ℝ} {b c H : ℝ} {δ : ℕ → ℝ}

theorem gaussian_total_variance_pos (hf : EvidenceBounds.BB f)
    (hn : ¬ ∃ a : ℝ, f =ᵐ[M.prior] fun _ => a) (hH : 0 ≤ H) :
    0 < scheduledTotalVariance (.gaussian M) H f :=
  (markedLimitCov_pos_of_not_ae_const M hf hH hn).trans_eq
    (g3Gaussian_target M hH hH hf hf).symm

theorem gaussian_gridTotal (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    gridTotal (.gaussian M) f n ω k = markedTotal M n ω k f := by
  simp only [gridTotal,markedTotal,markedDeadSum,RefreshSchedule.gaussian_liveMean,
    RefreshSchedule.gaussian_deleted]

/-- No rate condition on the tolerances. Only the reported mark must be
constant near the peak. The stopping comparison still uses the original
unmodified likelihood. -/
theorem gaussian_stopped_mark (hb : 0 ≤ b) (hf : EvidenceBounds.BB f)
    (hcut : ∀ x, M.mass x < r b → f x = c)
    (hn : ¬ ∃ a : ℝ, f =ᵐ[M.prior] fun _ => a)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    let Y := fun n ω => markedTotal M n ω (stopIndex M.toSamplerData n ω (δ n)) f
    let V := fun n => g3StoppedCov M (δ n) f f n
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |(V n ω / population n) / variance (Y n) (runLaw M.toSamplerData n) - 1|})
      atTop (𝓝 0)) ∧
    TendstoInDistribution (fun n ω => (Y n ω - ∫ x, f x ∂M.prior) /
      (Real.sqrt (V n ω) / Real.sqrt (population n)))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  intro Y V
  have hH := hb.trans (lt_add_one b).le
  have hv := gaussian_total_variance_pos M hf hn hH
  have hrev := RefreshSchedule.gaussian_reversible M
  let S := RefreshSchedule.gaussian M
  have hJ : ∀ᶠ n in atTop, ∀ ω, completed n (b+1) ≤ S.stopIndex n ω (δ n) := by
    filter_upwards [eventually_completed_lt_index S hδ hd hH] with n hn
    simpa only [index,PositivePayoff.likelihood_index] using fun ω => (hn ω).le
  constructor
  · intro ε hε
    simpa only [S,Y,V,g3StoppedCov,lateCov,gaussian_gridTotal,RefreshSchedule.gaussian_stopIndex]
      using lateTotal_variance_ratio S hrev hb (lt_add_one b) hf.meas hf.bound.choose_spec
        hcut hv (lateTotal_stopped S hH hf.meas hf.bound.choose_spec hδ hd) hJ ε hε
  · simpa only [S,Y,V,g3StoppedCov,lateCov,gaussian_gridTotal,RefreshSchedule.gaussian_stopIndex]
      using stoppedTotal_standardNormal S hrev hb (lt_add_one b) hf.meas hf.bound.choose_spec
        hcut hv hδ hd

/-- A strict fixed-rank indicator, with no separate variance premise. -/
theorem gaussian_stopped_cut_standardNormal (hb : 0 < b)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    let g := cutTest M (r b) (fun _ => 1)
    TendstoInDistribution (fun n ω =>
      (markedTotal M n ω (stopIndex M.toSamplerData n ω (δ n)) g - r b) /
        (Real.sqrt (g3StoppedCov M (δ n) g g n ω) / Real.sqrt (population n)))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  intro g
  have hr : r b ∈ Ioo (0:ℝ) 1 := ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb)⟩
  have hg : EvidenceBounds.BB g := by
    obtain ⟨hm,hbnd⟩ := movingCut_test_bound M measurable_const (fun _ => abs_one.le) (r b)
    exact ⟨hm,1,hbnd⟩
  have he : (∫ x, g x ∂M.prior) = r b := by
    change (∫ x, {x | M.mass x < r b}.indicator (1 : Point d → ℝ) x ∂M.prior) = r b
    rw [integral_indicator_one (measurableSet_lt M.measurable_mass measurable_const),
      prior_mass_cut M (Ioo_subset_Icc_self hr)]
  have hn : ¬ ∃ a : ℝ, g =ᵐ[M.prior] fun _ => a := by
    rintro ⟨a,ha⟩
    have ha' : a = r b := by simpa using (integral_congr_ae ha).symm.trans he
    obtain ⟨x,hx⟩ := ha.exists
    have hx' : g x = r b := hx.trans ha'
    unfold g cutTest at hx'
    split at hx'
    · exact hr.2.ne hx'.symm
    · exact hr.1.ne hx'
  have hcut : ∀ x, M.mass x < r b → g x = 1 := fun x hx => ite_eq_left hx
  simpa only [he] using (gaussian_stopped_mark M hb.le hg hcut hn hδ hd).2

end ParticleReview.Shrinking
