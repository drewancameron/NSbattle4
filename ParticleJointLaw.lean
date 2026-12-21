module

public import ParticleMixed

/-! # Joint limit at strict levels and deterministic event times

Every coordinate uses the same physical trajectory. The cap H bounds the
search for every external threshold. Records interpolate births and totals
use completed events. All tests may be bounded Borel. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview
variable {d p : ℕ} {H : ℝ} {M : Model d} (S : RefreshSchedule M)

def Report.record (t : ClockInterval H) (f : Point d → ℝ) (hf : Measurable f)
    (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) : Report d H :=
  ⟨.record,t,f,hf,bf,fun _ h => nomatch h⟩

def Report.total (t : ClockInterval H) (g : Point d → ℝ) (hg : Measurable g)
    (bg : ∃ B : ℝ, ∀ x, |g x| ≤ B) : Report d H :=
  ⟨.total,t,g,hg,bg,fun _ h => nomatch h⟩

/-- Indices 0 through 3 give event time, survival probability,
conditional mean and unnormalised marked mass, respectively. -/
def Report.threshold (b : ℝ) (hb : b ∈ Ico 0 H) (f : Point d → ℝ) (hf : Measurable f)
    (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) (i : Fin 4) : Report d H :=
  ⟨.threshold i,⟨b,hb.1,hb.2.le⟩,f,hf,bf,fun _ _ => hb.2⟩

def statistic (q : Report d H) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  match q.kind with
  | .record => S.recordAt n ω q.time q.mark
  | .threshold i => hitValue S H q.time q.mark i n ω
  | .total => totalAt S q.time q.mark n ω

def target (M : Model d) (q : Report d H) : ℝ :=
  match q.kind with
  | .record => fluidRecordMean M q.time q.mark
  | .threshold i => hitCentre M q.time q.mark i
  | .total => ∫ x, q.mark x ∂M.prior

theorem reportValue_eq (q : Report d H) (n : ℕ) (ω : Noise M.toSamplerData n) :
    reportValue S q n ω = Real.sqrt (population n) * (statistic S q n ω - target M q) := by
  unfold reportValue statistic target
  cases q.kind <;> rfl

theorem statistic_memLp_two (hrev : S.Reversible) (q : Report d H) (n : ℕ) :
    MemLp (statistic S q n) 2 (runLaw M.toSamplerData n) := by
  have hN : 0 < population n := by unfold population; positivity
  have h := ((reportValue_memLp_two S hrev q n).const_mul (Real.sqrt (population n))⁻¹).add
    (memLp_const (target M q))
  convert h using 1
  funext ω
  simp [Pi.add_apply,reportValue_eq,(Real.sqrt_pos.mpr hN).ne']

theorem statistic_bias (hrev : S.Reversible) (q : Report d H) :
    Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ω, statistic S q n ω ∂runLaw M.toSamplerData n) - target M q)) atTop (𝓝 0) := by
  apply (reportValue_mean S hrev q).congr
  intro n
  simp only [reportValue_eq,integral_const_mul,
    integral_sub ((statistic_memLp_two S hrev q n).integrable (by norm_num)) (integrable_const _),
    integral_const,probReal_univ,one_smul]

theorem statistic_covariance (hrev : S.Reversible) (q q' : Report d H) :
    Tendsto (fun n => population n * covariance (statistic S q n) (statistic S q' n)
      (runLaw M.toSamplerData n))
      atTop (𝓝 (generalDrivingCov M q.time (reportCurve S q 0) (reportCurve S q)
        q'.time (reportCurve S q' 0) (reportCurve S q'))) := by
  have h := (reportValue_second_moment S hrev q q').sub
    ((reportValue_mean S hrev q).mul (reportValue_mean S hrev q'))
  rw [mul_zero,sub_zero] at h
  apply h.congr
  intro n
  have he := covariance_eq_sub (reportValue_memLp_two S hrev q n) (reportValue_memLp_two S hrev q' n)
  refine he.symm.trans ?_
  have hN : 0 ≤ population n := by unfold population; positivity
  change covariance (fun ω => reportValue S q n ω) (fun ω => reportValue S q' n ω) _ = _
  simp only [reportValue_eq,covariance_const_mul_left,covariance_const_mul_right,
    covariance_sub_const_left ((statistic_memLp_two S hrev q n).integrable (by norm_num)),
    covariance_sub_const_right ((statistic_memLp_two S hrev q' n).integrable (by norm_num)),
    ← mul_assoc,Real.mul_self_sqrt hN]

/-- A1 and T1 together. One Gaussian measure, possibly singular, describes
every coordinate and every mixed moment. The last two limits use the actual
unscaled statistics. No success conditioning or random covariance fit is used. -/
theorem jointCLT (hrev : S.Reversible) (hH : 0 ≤ H) (Q : Fin p → Report d H) :
    let G := multivariateGaussian 0 (reportCov S Q)
    (reportCov S Q).PosSemidef ∧
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => reportValue S (Q i) n ω))
      atTop id (runLaw M.toSamplerData) G ∧
    (∀ k : ℕ, ∀ j : Fin k → Fin p,
      (∀ n, Integrable (fun ω => ∏ a, reportValue S (Q (j a)) n ω) (runLaw M.toSamplerData n)) ∧
      Integrable (fun z => ∏ a, z (j a)) G ∧
      Tendsto (fun n => ∫ ω, ∏ a, reportValue S (Q (j a)) n ω ∂runLaw M.toSamplerData n)
        atTop (𝓝 (∫ z, ∏ a, z (j a) ∂G))) ∧
    (∀ i n, MemLp (statistic S (Q i) n) 2 (runLaw M.toSamplerData n)) ∧
    (∀ i, Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ω, statistic S (Q i) n ω ∂runLaw M.toSamplerData n) - target M (Q i))) atTop (𝓝 0)) ∧
    (∀ i j, Tendsto (fun n => population n * covariance (statistic S (Q i) n) (statistic S (Q j) n)
      (runLaw M.toSamplerData n)) atTop (𝓝 (reportCov S Q i j))) := by
  obtain ⟨hs,hc,_⟩ := report_joint_clt S hrev hH Q
  exact ⟨hs,hc,fun _ j => report_mixed_moments S hrev hH Q j,
    fun i => statistic_memLp_two S hrev (Q i),fun i => statistic_bias S hrev (Q i),
    fun i j => statistic_covariance S hrev (Q i) (Q j)⟩

end ParticleReview
