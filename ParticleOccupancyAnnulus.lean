module

public import ParticleOccupancyCutoff
public import ParticleModerateMode
import EvidenceCentre
import CutoffDynamics
import FluidUniqueness

/-! # A rank annulus visited before the stop and empty at the stop

Below the population mesh, `N δ_N → 0`, the rank annulus `[1/N, 2/N)` has
prior mass `1/N`. With probability tending to one some live label occupies
it at the earlier stop for tolerance `1/√N`. At the actual stop the
population times the maximum rank tends to zero in probability, so the
probability that any live label remains there tends to zero. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ}

/-- Ranks in the half-open interval from one to two population meshes. -/
def occupancyAnnulus (M : Model d) (n : ℕ) : Set (Point d) :=
  {x | 1 / population n ≤ M.mass x ∧ M.mass x < 2 / population n}

theorem measurable_occupancyAnnulus (M : Model d) (n : ℕ) :
    MeasurableSet (occupancyAnnulus M n) :=
  (measurableSet_le measurable_const M.measurable_mass).inter
    (measurableSet_lt M.measurable_mass measurable_const)

private theorem two_le_population (n : ℕ) : (2:ℝ) ≤ population n := by
  unfold population
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The annulus has prior mass exactly one population mesh on every row. -/
theorem prior_occupancyAnnulus (M : Model d) (n : ℕ) :
    M.prior.real (occupancyAnnulus M n) = 1 / population n := by
  have hN := two_le_population n
  have hp : 0 < population n := by linarith
  have heq : occupancyAnnulus M n =
      {x | M.mass x < 2 / population n} \ {x | M.mass x < 1 / population n} := by
    ext x
    simp only [occupancyAnnulus, mem_ofPred_eq, Set.mem_sdiff, not_lt]
    exact and_comm
  have hsub : {x | M.mass x < 1 / population n} ⊆ {x | M.mass x < 2 / population n} :=
    fun x hx => lt_of_lt_of_le hx
      (div_le_div_of_nonneg_right (by norm_num) hp.le)
  rw [heq, measureReal_sdiff hsub (measurableSet_lt M.measurable_mass measurable_const),
    prior_mass_cut M ⟨by positivity, (div_le_one hp).mpr hN⟩,
    prior_mass_cut M ⟨by positivity, (div_le_one hp).mpr (by linarith)⟩]
  ring

/-- A smaller positive tolerance stops no earlier, on every noise stream. -/
theorem stopIndex_antitone (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    stopIndex M.toSamplerData n ω b ≤ stopIndex M.toSamplerData n ω a := by
  have h := stopIndex_spec M.toSamplerData n ω a (stopExists_of_pos M n ω ha)
  have hdead : 0 ≤ deadSum M.toSamplerData n ω (stopIndex M.toSamplerData n ω a) :=
    Finset.sum_nonneg fun i _ =>
      (mul_pos (eventWeight_succ_pos n i) (Real.exp_pos _)).le
  exact stopIndex_le_of_hit M.toSamplerData n ω b h.1
    (h.2.trans_le (mul_le_mul_of_nonneg_right hab hdead))

private theorem sqrt_population_atTop :
    Tendsto (fun n => sqrt (population n)) atTop atTop := by
  refine tendsto_sqrt_atTop.comp ?_
  unfold population
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

/-- Presence in the annulus is likely at the stop for tolerance `1/√N`. -/
theorem annulus_present_root (M : Model d) :
    ModePresent M (fun n => 1 / sqrt (population n)) (occupancyAnnulus M) := by
  have hroot := sqrt_population_atTop
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hspos : ∀ n, 0 < sqrt (population n) := fun n =>
    sqrt_pos.mpr (by linarith [two_le_population n])
  have hδ : ∀ n, 0 < 1 / sqrt (population n) := fun n => one_div_pos.mpr (hspos n)
  have hd : Tendsto (fun n => 1 / sqrt (population n)) atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hroot).congr fun n => ?_
    simp only [Function.comp_apply, one_div]
  have hbig : Tendsto (fun n => population n * (1 / sqrt (population n))) atTop atTop := by
    refine hroot.congr fun n => ?_
    rw [mul_one_div, div_sqrt]
  have hc : M.evidence / 2 < M.evidence := half_lt_self hZ
  have hs : ∀ᶠ n in atTop, ∀ x ∈ occupancyAnnulus M n,
      M.mass x < M.evidence / 2 * (1 / sqrt (population n)) := by
    filter_upwards [hroot.eventually_ge_atTop (2 / (M.evidence / 2))] with n hn x hx
    have hs := hspos n
    have hp : 0 < population n := by linarith [two_le_population n]
    have hsq : sqrt (population n) * sqrt (population n) = population n :=
      mul_self_sqrt hp.le
    have h2 : 2 ≤ M.evidence / 2 * sqrt (population n) :=
      (div_le_iff₀' (half_pos hZ)).mp hn
    refine hx.2.trans_le ?_
    rw [div_le_iff₀ hp]
    calc (2:ℝ) ≤ M.evidence / 2 * sqrt (population n) := h2
      _ = M.evidence / 2 * (1 / sqrt (population n)) *
          (sqrt (population n) * sqrt (population n)) := by field_simp
      _ = M.evidence / 2 * (1 / sqrt (population n)) * population n := by rw [hsq]
  have hl : ModeLarge M (fun n => 1 / sqrt (population n)) (occupancyAnnulus M) := by
    unfold ModeLarge
    refine (tendsto_log_atTop.comp hroot).congr fun n => ?_
    have hp : population n ≠ 0 := by linarith [two_le_population n]
    simp only [Function.comp_apply]
    rw [prior_occupancyAnnulus, mul_one_div_cancel hp, one_mul, one_div_one_div]
  exact (gaussian_mode_iff M (measurable_occupancyAnnulus M) hδ hd hbig hc hs).mpr hl

/-- Below the population mesh the annulus `[1/N, 2/N)` is visited by a live
label at some event up to the first strict evidence stop with probability
tending to one, while with probability tending to one no live label is in
it at that stop. -/
theorem submesh_annulus (M : Model d) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 0)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∀ l ≤ stopIndex M.toSamplerData n ω (δ n), ∀ i,
        live M.toSamplerData n ω l i ∉ occupancyAnnulus M n}) atTop (𝓝 0) ∧
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∃ i, live M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) i ∈
        occupancyAnnulus M n}) atTop (𝓝 0) := by
  constructor
  · refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ (annulus_present_root M)
    filter_upwards [hρ.eventually_lt_const zero_lt_one] with n hn
    have hN := two_le_population n
    have hp : 0 < population n := by linarith
    have hs : 0 < sqrt (population n) := sqrt_pos.mpr hp
    have hle : sqrt (population n) ≤ population n :=
      sqrt_le_iff.mpr ⟨hp.le, by nlinarith⟩
    have hδle : δ n ≤ 1 / sqrt (population n) := by
      have h1 : δ n < 1 / population n := (lt_div_iff₀' hp).mpr hn
      exact h1.le.trans (one_div_le_one_div_of_le hs hle)
    exact measureReal_mono fun ω hω =>
      hω _ (stopIndex_antitone M n ω (hδ n) hδle)
  · refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_
      (submesh_cutoff M hδ hρ 1 one_pos)
    refine .of_forall fun n => measureReal_mono fun ω hω => ?_
    obtain ⟨i, hi⟩ := hω
    have hp : 0 < population n := by linarith [two_le_population n]
    exact (div_le_iff₀' hp).mp
      (hi.1.trans (mass_live_le_currentMass M n ω _ i))

end ParticleReview.Shrinking
