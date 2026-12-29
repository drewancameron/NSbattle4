module

public import ParticleHorizonWindow
public import ParticleShrinkingGaussian

/-! # Growing horizons and shrinking tolerances for the original evidence

The deterministic time in the second rule is the crossing. One
nondecreasing unbounded window works for the two rules. Its growth
rate is unspecified. The interval governs the choice of a deterministic
parameter and never caps the first strict hit.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- The tolerance with deterministic crossing at t, for t positive. -/
def toleranceAt (t : ℝ) := remainderCentre M t / deadCentre M t

private theorem dead_pos {t : ℝ} (ht : 0 < t) : 0 < deadCentre M t := by
  have h := strictAntiOn_remainderCentre M (show (0:ℝ) ∈ Ici 0 from le_rfl) ht.le ht
  rw [remainderCentre_zero] at h
  linarith [deadCentre_add_remainderCentre M t]

theorem toleranceAt_pos {t : ℝ} (ht : 0 < t) : 0 < toleranceAt M t :=
  div_pos (remainderCentre_pos M ht.le) (dead_pos M ht)

theorem toleranceAt_eq {t : ℝ} (ht : 0 < t) :
    remainderCentre M t = toleranceAt M t * deadCentre M t :=
  (div_mul_cancel₀ _ (dead_pos M ht).ne').symm

theorem toleranceAt_strictAnti : StrictAntiOn (toleranceAt M) (Ioi 0) := by
  intro s hs t ht hst
  exact (div_lt_iff₀ (dead_pos M ht)).mpr
    ((remainderCentre_lt_mul_deadCentre_iff M (toleranceAt_pos M hs)
      (le_of_lt hs) (le_of_lt ht) (toleranceAt_eq M hs)).mpr hst)

private theorem dead_eq (s : ℝ) : deadCentre M s = M.evidence - remainderCentre M s :=
  eq_sub_of_add_eq (deadCentre_add_remainderCentre M s)

theorem toleranceAt_zero : Tendsto (toleranceAt M) atTop (𝓝 0) := by
  have hz := remainderCentre_pos M le_rfl
  rw [remainderCentre_zero] at hz
  have h := tendsto_remainderCentre M
  have hd : Tendsto (deadCentre M) atTop (𝓝 M.evidence) := by
    simpa only [sub_zero] using (h.const_sub M.evidence).congr (fun s => (dead_eq M s).symm)
  simpa only [zero_div] using! h.div hd hz.ne'

theorem continuousAt_toleranceAt {t : ℝ} (ht : 0 < t) : ContinuousAt (toleranceAt M) t := by
  have hd : Continuous (deadCentre M) :=
    (continuous_const.sub (continuous_remainderCentre M)).congr fun s => (dead_eq M s).symm
  exact (continuous_remainderCentre M).continuousAt.div hd.continuousAt (dead_pos M ht).ne'

/-- For every deterministic sequence in the common interval, the two
evidence reports separately satisfy the normal approximation at their
common reference time, with consistent variance ratios and G3 pivots. -/
theorem growingEvidence :
    ∃ b : ℕ → ℕ, Monotone b ∧ Tendsto b atTop atTop ∧
      ∀ u : ℕ → ℝ, (∀ᶠ n in atTop, u n ∈ Icc 1 (b n : ℝ)) →
        EvidenceLimits M (fun n _ => completed n (u n)) u ∧
        EvidenceLimits M (fun n ω => stopIndex M.toSamplerData n ω (toleranceAt M (u n))) u := by
  let g := PositivePayoff.likelihood M
  let S := RefreshSchedule.gaussian M
  obtain ⟨a,ha,ha',hA⟩ := evidence_window M (fun t n _ => completed n t)
    (fun _ _ => measurable_const) (by
      intro u hu t ht hl
      have h0 (n) := zero_le_one.trans (hu n)
      exact (local_completed g S h0 hl).inference (zero_lt_one.trans_le ht)
        one_pos (fun _ => measurable_const) h0 hl)
  obtain ⟨b,hb,hb',hB⟩ := evidence_window M
    (fun t n ω => stopIndex M.toSamplerData n ω (toleranceAt M t))
    (fun _ _ => measurable_stopIndex ..) (by
      intro u hu t ht hl
      have ht' := zero_lt_one.trans_le ht
      have hu' n := zero_lt_one.trans_le (hu n)
      have hd n := toleranceAt_pos M (hu' n)
      have hh := local_stop g S hd (toleranceAt_pos M ht')
        ((continuousAt_toleranceAt M ht').tendsto.comp hl) ht'
        ((likelihood_gap_eq M _ _).mpr (toleranceAt_eq M ht'))
      have he : (fun n => g.index S (hd n) n) =
          (fun n ω => stopIndex M.toSamplerData n ω (toleranceAt M (u n))) := by
        funext n ω
        exact (PositivePayoff.likelihood_index S (hd n) n ω).trans
          (RefreshSchedule.gaussian_stopIndex M n ω _)
      rw [he] at hh
      exact hh.inference ht' (add_pos (toleranceAt_pos M ht') one_pos)
        (fun _ => measurable_stopIndex ..) (fun n => (hu' n).le) hl)
  refine ⟨fun n => min (a n) (b n),ha.min hb,?_,fun u hu => ⟨hA u ?_,hB u ?_⟩⟩
  · refine tendsto_atTop.2 fun i => ?_
    filter_upwards [ha'.eventually (eventually_ge_atTop i),hb'.eventually
      (eventually_ge_atTop i)] with n hn hn' using le_min hn hn'
  · filter_upwards [hu] with n hn
    exact ⟨hn.1,hn.2.trans (Nat.cast_le.mpr (min_le_left ..))⟩
  · filter_upwards [hu] with n hn
    exact ⟨hn.1,hn.2.trans (Nat.cast_le.mpr (min_le_right ..))⟩

/-- Every positive deterministic tolerance sequence tending to zero
sufficiently slowly is covered. The floor is chosen before the sequence.
Both numerator and denominator are read at the uncapped first hit. -/
theorem shrinkingEvidence :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Antitone a ∧ Tendsto a atTop (𝓝 0) ∧
      ∀ δ : ℕ → ℝ, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
        (∀ᶠ n in atTop, a n ≤ δ n) →
        ∃ t : ℕ → ℝ, (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) ∧
          Tendsto t atTop atTop ∧
          EvidenceLimits M (fun n ω => stopIndex M.toSamplerData n ω (δ n)) t := by
  obtain ⟨b,hb,htop,hw⟩ := growingEvidence M
  let v n : ℝ := max 1 (b n : ℝ)
  have hv n := zero_lt_one.trans_le (le_max_left 1 (b n : ℝ))
  have ht : Tendsto v atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_right ..) (tendsto_natCast_atTop_atTop.comp htop)
  have hm : Monotone v := fun _ _ h => max_le_max le_rfl (Nat.cast_le.mpr (hb h))
  refine ⟨fun n => toleranceAt M (v n),fun n => toleranceAt_pos M (hv n),
    fun i j hij => (toleranceAt_strictAnti M).antitoneOn (hv i) (hv j) (hm hij),
    (toleranceAt_zero M).comp ht,?_⟩
  intro δ hd hl ha
  choose t hpos hc _ using fun n => exists_unique_evidenceCrossing M (hd n)
  have ht' := centre_atTop M hd hl hpos (fun n => (likelihood_gap_eq M _ _).mpr (hc n))
  have he (n) : toleranceAt M (t n) = δ n := (div_eq_iff (dead_pos M (hpos n)).ne').mpr (hc n)
  have hmem : ∀ᶠ n in atTop, t n ∈ Icc 1 (b n : ℝ) := by
    filter_upwards [ht'.eventually (eventually_ge_atTop 1),ha,
      htop.eventually (eventually_ge_atTop 1)] with n hn hfloor hbn
    have hvn : v n = (b n:ℝ) := max_eq_right (by exact_mod_cast hbn)
    refine ⟨hn,le_of_not_gt fun hgt => ?_⟩
    have hh := toleranceAt_strictAnti M (hv n) (hpos n) (hvn.trans_lt hgt)
    rw [he] at hh
    exact hh.not_ge hfloor
  refine ⟨t,fun n => ⟨hpos n,hc n⟩,ht',?_⟩
  simpa only [he] using (hw t hmem).2

end ParticleReview.Shrinking
