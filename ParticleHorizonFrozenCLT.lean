module

public import ParticleHorizonFrozen
public import ParticleJointLaw
public import ParticleShrinkingIndex
import ParticleAdaptiveRawTransfer

/-! # A growing-horizon CLT for centred interpolated records

Each bounded Borel mark is constant on a common strict region near
the peak. Each time can depend on the whole stream, provided that the
times eventually lie beyond a fixed comparison horizon. A single
missed clearance controls the entire vector. This is a weak limit
with no upper bound on the times.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M) {b H : ℝ}

/-- Covariance at the fixed comparison horizon, including initialization. -/
def frozenRecordCov (H : ℝ) (F : Fin a → Point d → ℝ) : Matrix (Fin a) (Fin a) ℝ :=
  fun i j => refreshXiCov M S.moves H (F i) H (F j)

/-- One row and a separate observation time for each coordinate. Each
record is centred at its own time, even when that time is random. -/
theorem lateRecordJointCLT (hrev : S.Reversible) (hb : 0 ≤ b) (hH : b < H)
    (F : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (F i))
    (bf : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C)
    (hcut : ∀ i, ∃ c, ∀ x, M.mass x < r b → F i x = c)
    (T : ∀ n, Noise M.toSamplerData n → Fin a → ℝ)
    (hm : ∀ n i, Measurable fun ω => T n ω i)
    (ht : ∀ᶠ n in atTop, ∀ ω i, H ≤ T n ω i) :
    (frozenRecordCov S H F).PosSemidef ∧
    TendstoInDistribution (fun n ω => WithLp.toLp 2
      (fun i => S.centeredRecord n ω (T n ω i) (F i)))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (frozenRecordCov S H F)) := by
  let Q : Fin a → Report d H :=
    fun i => Report.record ⟨H,hb.trans hH.le,le_rfl⟩ (F i) (hf i) (bf i)
  obtain ⟨hp,hd,_⟩ := jointCLT S hrev (hb.trans hH.le) Q
  refine ⟨hp,?_⟩
  let A := fun n => {ω | ¬ (∀ ζ i, H ≤ T n ζ i) ∨ r b ≤ S.currentMass n ω (completed n H)}
  have hA (n) : MeasurableSet (A n) :=
    (MeasurableSet.const _).union (measurableSet_le measurable_const (S.measurable_currentMass n _))
  have hl : Tendsto (fun n => (runLaw M.toSamplerData n).real (A n)) atTop (𝓝 0) := by
    obtain ⟨C,_,hc⟩ := hit_failure_bound S hrev hb hH 1 (by decide)
    have hN : Tendsto population atTop atTop :=
      tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
      ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop C)
    filter_upwards [ht] with n hn
    have h := hc n
    rw [pow_one] at h
    exact (measureReal_mono fun _ hω => Or.resolve_left hω (not_not.mpr hn)).trans h
  refine tendstoInDistribution_of_agreement hd (fun n =>
    (WithLp.measurable_toLp 2 (Fin a → ℝ)).comp (Measurable.of_eval fun i =>
      S.measurable_centeredRecord_param n measurable_id (hm n i)
        (f := fun _ => F i) ((hf i).comp measurable_snd))) hA hl ?_
  intro n
  refine ae_of_all _ fun ω hω => congrArg (WithLp.toLp 2) (funext fun i => ?_)
  have ht' : ∀ ζ i, H ≤ T n ζ i := Classical.byContradiction fun h => hω (Or.inl h)
  exact centeredRecord_eq_of_cut S hb hH.le (ht' ω i) (hf i) (bf i).choose_spec
    (hcut i).choose_spec (lt_of_not_ge fun h => hω (Or.inr h))

/-- Any deterministic horizon tending to infinity. -/
theorem horizonRecordCLT (hrev : S.Reversible) (hb : 0 ≤ b) (hH : b < H)
    (F : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (F i))
    (bf : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C)
    (hcut : ∀ i, ∃ c, ∀ x, M.mass x < r b → F i x = c)
    {T : ℕ → ℝ} (ht : Tendsto T atTop atTop) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2
      (fun i => S.centeredRecord n ω (T n) (F i)))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (frozenRecordCov S H F)) :=
  (lateRecordJointCLT S hrev hb hH F hf bf hcut (fun n _ _ => T n)
    (fun _ _ => measurable_const) ((ht.eventually (eventually_ge_atTop H)).mono
      (fun _ h _ _ => h))).2

/-- The first strict likelihood stop. The deterministic centring
function is evaluated at the realized time K/N. -/
theorem stoppedRecordCLT (hrev : S.Reversible) (hb : 0 ≤ b) (hH : b < H)
    (F : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (F i))
    (bf : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C)
    (hcut : ∀ i, ∃ c, ∀ x, M.mass x < r b → F i x = c)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => WithLp.toLp 2
      (fun i => S.centeredRecord n ω ((S.stopIndex n ω (δ n):ℝ) / population n) (F i)))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (frozenRecordCov S H F)) := by
  let T := fun n (ω : Noise M.toSamplerData n) (_ : Fin a) =>
    (S.stopIndex n ω (δ n):ℝ) / population n
  have hm n i : Measurable fun ω => T n ω i :=
    ((measurable_of_countable (fun k : ℕ => (k:ℝ))).comp
      (S.measurable_stopIndex n (hδ n))).div_const _
  suffices ht : ∀ᶠ n in atTop, ∀ ω i, H ≤ T n ω i from
    (lateRecordJointCLT S hrev hb hH F hf bf hcut T hm ht).2
  filter_upwards [eventually_completed_lt_index S hδ hd (hb.trans hH.le)] with n hn
  intro ω i
  have hk : completed n H + 1 ≤ S.stopIndex n ω (δ n) := by
    simpa only [index,PositivePayoff.likelihood_index] using Nat.succ_le_of_lt (hn ω)
  unfold T
  apply (le_div_iff₀' (by unfold population; positivity : 0 < population n)).mpr
  exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast hk)

end ParticleReview.Shrinking
