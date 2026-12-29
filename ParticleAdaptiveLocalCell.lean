module

public import ParticleAdaptiveLocalModulus
public import ParticleAdaptiveCutResidual
public import ParticleAdaptivePrediction
public import LocalPhysicalDriftLimit
import all RefreshLocalDrift

/-! # Changing both the mass and the schedule across one event cell

The G4.45 reference term cancels at the completed index. Compare the
inflow at the physical mass and the grid schedule with that at the
observation mass and schedule. The shell trace remains fixed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

/-- The prediction under R uses the fresh order and all N−1 survivors
on S's cloud, with the schedule R frozen before the seed draw. -/
theorem frozenCell_le (R Q : RefreshSchedule M) (hrev : R.Reversible)
    (n : ℕ) (ω : Noise M.toSamplerData n) {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    let N := population n
    let k := completed n s
    let u := (k:ℝ)/N
    let q := S.currentMass n ω k
    let c := tau M (r s) f
    let K := 2*B+1
    let F := shiftedLeaf f c K 0
    let g := fun (P : RefreshSchedule M) a => cutTest M a (refreshProduct M P.moves a F)
    |sqrt N * (survivorRefreshMean M R.moves (S.live n ω k) (ω.2 k).1 f - fluidLiveMean M s f) -
      S.centeredRecord n ω s (refreshBackwardGenerator M Q.moves s f)| ≤
      K * |S.centeredRecord n ω u (fun x => g R q x - g Q (r s) x)| +
        |gridTraceResidual M n u q c f| + (2*B)*S.gridTrimEnvelope n H ω + 8*B/sqrt N := by
  intro N k u q c K F g
  let G := fun (P : RefreshSchedule M) a =>
    cutTest M a (fun x => refreshProduct M P.moves a f x - c)
  have hN : 0 < N := by unfold N population; positivity
  have hB := (abs_nonneg _).trans (hb 0)
  have hK : 0 < K := by unfold K; positivity
  have hH := (hs.1.trans hs.2).le
  have hu : 0 ≤ u := by unfold u; positivity
  have hus : u ≤ s := (div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le hs.1.le))
  have hk : k ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2.le hN.le)
  have hmesh : s-u ≤ 1/N := by
    unfold u
    rw [sub_div' hN.ne', div_le_div_iff_of_pos_right hN, mul_comm s]
    exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
  have hc : |c| ≤ B := trace_bound M hs.1 hb
  have hg (P : RefreshSchedule M) (a) : Measurable (G P a) :=
    ((measurable_refreshProduct M P.moves P.markov_moves a hf).sub_const c).indicator
      (measurableSet_lt M.measurable_mass measurable_const)
  have bp (P : RefreshSchedule M) (a x) : |refreshProduct M P.moves a f x - c| ≤ 2*B := by
    rw [two_mul]
    exact (abs_sub ..).trans (add_le_add (abs_refreshProduct_le M P.moves P.markov_moves a hb x) hc)
  have bg (P a x) : |G P a x| ≤ 2*B := by
    by_cases h : M.mass x < a
    · simpa [G,cutTest,h] using bp P a x
    · simp [G,cutTest,h,hB]
  have h₁ : |sqrt N * (fluidLiveMean M u f - fluidLiveMean M s f)| ≤ 2*B/sqrt N := by
    rw [abs_mul,abs_of_pos (sqrt_pos.mpr hN)]
    exact (mul_le_mul_of_nonneg_left (abs_fluidLiveMean_time_sub_le M hu hus hf hb)
      (sqrt_nonneg _)).trans (grid_to_time N u s _ hN (by positivity) hmesh)
  have h₂ : |S.centeredRecord n ω u (G Q (r s)) - S.centeredRecord n ω s (G Q (r s))| ≤
      2 * (2*B/sqrt N) :=
    (S.abs_centeredRecord_cell_le n ω hs.1.le (hg _ _) (bg _ _)).trans_eq (by unfold N; ring)
  have he : sqrt N * (S.liveMean n ω k (refreshProduct M R.moves q f) - fluidLiveMean M u f) -
      S.centeredRecord n ω u (G Q (r s)) =
      (S.centeredRecord n ω u (G R q) - S.centeredRecord n ω u (G Q (r s))) +
        gridTraceResidual M n u q c f +
        S.gridTrimRemainder n ω k (fun x => refreshProduct M R.moves q f x - c) := by
    have h := S.grid_birth_exact R hrev n ω k hf hb c
    dsimp only at h
    unfold N u q G
    linear_combination h
  have h₃ := S.scaled_survivor_birth_error_le R n ω k hb
  rw [← abs_of_pos (sqrt_pos.mpr hN), ← abs_mul,abs_of_pos (sqrt_pos.mpr hN)] at h₃
  have h₄ := S.abs_gridTrimRemainder_le n ω hk hH (bp R q)
  rw [mul_comm] at h₄
  have heq (P : RefreshSchedule M) (a : Icc (0:ℝ) 1) : G P a = K • g P a := by
    have he' : (fun x => f x - c) = K • F := by
      funext x
      change f x - c = K * ((f x - c)/K)
      field_simp
    unfold G
    rw [← P.inflow_shifted a c hf hb,he',P.inflow_smul]
    rfl
  have h₅ : |S.centeredRecord n ω u (G R q) - S.centeredRecord n ω u (G Q (r s))| ≤
      K * |S.centeredRecord n ω u (fun x => g R q x - g Q (r s) x)| := by
    rw [← S.centeredRecord_sub_bounded n ω hu (hg _ _) (hg _ _) (bg _ _) (bg _ _)]
    have hh : (fun x => G R q x - G Q (r s) x) = fun x => K*(g R q x - g Q (r s) x) := by
      funext x
      rw [heq R ⟨q,S.currentMass_bounds n ω k⟩, heq Q
        ⟨r s,(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le)⟩,mul_sub]
      rfl
    rw [hh,S.centeredRecord_mul,abs_mul,abs_of_pos hK]
  rw [refreshBackwardGenerator,ite_eq_right hs.1.ne',show 8*B/sqrt N = 4*(2*B/sqrt N) by ring]
  exact cell_comparison he h₃ h₁ h₂ h₄ h₅

theorem gridTrimEnvelope_nonneg (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) :
    0 ≤ S.gridTrimEnvelope n H ω :=
  add_nonneg (by positivity) (mul_nonneg (sqrt_nonneg _) (S.historicalAtomMaximum_nonneg ..))

/-- If the mass displacement is at least δ and the deterministic cell is
shorter than δ/2, the quadratic grid envelope absorbs even a √N bound.
The resulting coefficient depends on δ and is used before shrinking δ. -/
theorem sqrt_le_gridTrimEnvelope (n : ℕ) (ω : Noise M.toSamplerData n)
    {H s : ℝ} (hs : s ∈ Ioo 0 H) {δ : ℝ} (hδ : 0 < δ)
    (hn : 1 / population n < δ/2)
    (hbad : δ ≤ |S.currentMass n ω (completed n s) - r s|) :
    sqrt (population n) ≤ (8/δ^2)*S.gridTrimEnvelope n H ω := by
  let N := population n
  let Q := S.scaledCurrentCutoffGrid n H ω
  have hN : 0 < N := by unfold N population; positivity
  have hr := sqrt_pos.mpr hN
  have hH := (hs.1.trans hs.2).le
  have hq := S.currentMass_sub_remainingWeight_le_grid n ω (Ioo_subset_Icc_self hs)
  have hm := remainingWeight_sub_r_bounds n hs.1.le
  have h : δ/2 * sqrt N ≤ Q := by
    apply (le_div_iff₀ hr).mp
    have hd := abs_sub_le (S.currentMass n ω (completed n s)) (remainingWeight n (completed n s)) (r s)
    rw [abs_of_nonneg hm.1] at hd
    change δ/2 ≤ S.scaledCurrentCutoffGrid n H ω / sqrt (population n)
    linarith only [hd,hbad,hm.2,hq,hn]
  have hα : 0 ≤ sqrt N * S.historicalAtomMaximum n ⌈N*H⌉₊ ω :=
    mul_nonneg hr.le (S.historicalAtomMaximum_nonneg ..)
  have hexp : 1 ≤ exp (2*H) := one_le_exp_iff.mpr (by positivity)
  calc
    _ = (8/δ^2)*(1/(2*sqrt N)*(δ/2*sqrt N)^2) := by change sqrt N = _; field_simp; ring
    _ ≤ (8/δ^2)*(exp (2*H)/(2*sqrt N)*Q^2) := by gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hα) (by positivity)

end ParticleReview.AdaptiveRule
