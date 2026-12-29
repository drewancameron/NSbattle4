module

public import ParticleBandResponse
public import ParticleBandDriftBase
public import RefreshInnovation
import RefreshRecords
import QuadratureComparison
import ParticleLateUniform

/-! # Propagation of the strict count on a fixed prefix

The centered live count grows by the holding term and an innovation until
the cutoff clears the level. The continuous response cancels the holding
term to first order. The deterministic centering uses the exact exponential
mesh at both ends of each step. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling Set
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (x : Point d)

def bandLiveGap (a : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (i : ℕ) :=
  (RefreshSchedule.gaussian M).liveMean n ω i (rankMark M a) - a / remainingWeight n i

def bandDriftGap (a : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (i : ℕ) :=
  bandPrediction M a n ω i - a / remainingWeight n i -
    rareHolding M (i / population n) x * bandLiveGap M a n ω i

def bandCoeff (n i : ℕ) := bandResponse M x (i / population n)

/-- The negative sign corresponds to the deficit of the completed total. -/
def bandSource (a : ℝ) (J n : ℕ) (ω : Noise M.toSamplerData n) :=
  (-bandResponse M x 0 * (∑ j : Label n, (rankMark M a (ω.1 j) - a)) +
    ∑ i ∈ Finset.range (completed n J), -bandCoeff M x n (i+1) *
      (RefreshSchedule.gaussian M).birthInnovation n i (rankMark M a) ω) /
    sqrt (population n * a)

theorem bandCoeff_bound (n i : ℕ) : |bandCoeff M x n i| ≤ 1 := by
  have hn : 0 ≤ (i:ℝ) / population n := by unfold population; positivity
  have he : 0 ≤ ∫ u in Ioi ((i:ℝ)/population n), 1 - rareHolding M u x :=
    integral_nonneg fun u => sub_nonneg.mpr (rareHolding_mem_Icc M u x).2
  unfold bandCoeff bandResponse bandDamping r
  rw [← exp_add,abs_of_pos (exp_pos _),exp_le_one_iff]
  exact add_nonpos (neg_nonpos.mpr hn) (neg_nonpos.mpr he)

private theorem center_step (n i : ℕ) (a : ℝ) :
    population n * (a / remainingWeight n (i+1) - a / remainingWeight n i) =
      widthFactor n * (a / remainingWeight n i) := by
  have he : remainingWeight n (i+1) = remainingWeight n i / exp (1 / population n) := by
    rw [remainingWeight,remainingWeight,← exp_sub,population]
    push_cast
    congr 1
    ring
  rw [he,div_div_eq_mul_div]
  change _ = population n * (exp (1/population n) - 1) * _
  ring

private theorem live_step {a : ℝ} {n i : ℕ} (ω : Noise M.toSamplerData n)
    (hq : a ≤ (RefreshSchedule.gaussian M).currentMass n ω i) :
    let S := RefreshSchedule.gaussian M
    population n * (bandLiveGap M a n ω (i+1) - bandLiveGap M a n ω i) =
      S.birthInnovation n i (rankMark M a) ω + bandDriftGap M x a n ω i +
      rareHolding M (i/population n) x * bandLiveGap M a n ω i -
      (widthFactor n - 1) * (a / remainingWeight n i) := by
  intro S
  have hh : a ≤ M.mass (S.deleted n ω (i+1)) := by rw [S.mass_deleted_succ]; exact hq
  have hz : rankMark M a (S.deleted n ω (i+1)) = 0 := ite_eq_right hh.not_gt
  have h := S.population_mul_liveMean_succ_sub n ω i (rankMark M a)
  rw [hz,sub_zero] at h
  rw [bandDriftGap,bandLiveGap,bandLiveGap,sub_sub_sub_comm,mul_sub,center_step,h]
  change rankMark M a (S.birth n ω (i+1)) - _ =
    (rankMark M a (S.birth n ω (i+1)) - bandPrediction M a n ω i) + _ + _ - _
  ring

private theorem step_bound {a ε : ℝ} {n i : ℕ} (ω : Noise M.toSamplerData n)
    (hq : a ≤ (RefreshSchedule.gaussian M).currentMass n ω i)
    (ha : 0 ≤ a) (hv : a ≤ remainingWeight n i)
    (he : |bandCoeff M x n (i+1) * (1 + rareHolding M (i/population n) x / population n) -
      bandCoeff M x n i| ≤ ε / population n) :
    let S := RefreshSchedule.gaussian M
    let y := fun k => bandCoeff M x n k * (population n * bandLiveGap M a n ω k)
    |y (i+1) - y i + -bandCoeff M x n (i+1) * S.birthInnovation n i (rankMark M a) ω| ≤
      |bandDriftGap M x a n ω i| + ε * |bandLiveGap M a n ω i| + 2 / population n := by
  intro S y
  let c := bandCoeff M x n
  let h := rareHolding M (i/population n) x
  let N := population n
  have hn : 0 < N := by unfold N population; positivity
  have hp : 0 < remainingWeight n i := exp_pos _
  have hd := widthFactor_sub_one_bounds n
  have hh : |(widthFactor n - 1) * (a / remainingWeight n i)| ≤ 2 / N := by
    rw [abs_of_nonneg (mul_nonneg hd.1 (div_nonneg ha hp.le))]
    exact (mul_le_of_le_one_right hd.1 ((div_le_one hp).mpr hv)).trans hd.2
  have hc (z : ℝ) : |c (i+1) * z| ≤ |z| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (bandCoeff_bound ..)
  have hs := live_step M x ω hq
  dsimp only at hs
  have ht : |(c (i+1) * (1+h/N)-c i) * (N * bandLiveGap M a n ω i)| ≤
      ε * |bandLiveGap M a n ω i| := by
    rw [abs_mul,abs_mul,abs_of_pos hn]
    apply (mul_le_mul_of_nonneg_right he (mul_nonneg hn.le (abs_nonneg _))).trans_eq
    rw [← mul_assoc,div_mul_cancel₀ _ hn.ne']
  have ee : y (i+1) - y i + -c (i+1) * S.birthInnovation n i (rankMark M a) ω =
      (c (i+1) * bandDriftGap M x a n ω i +
      (c (i+1) * (1+h/N)-c i) * (N * bandLiveGap M a n ω i)) -
      c (i+1) * ((widthFactor n - 1) * (a / remainingWeight n i)) := by
    rw [mul_sub] at hs
    change c (i+1) * (N * bandLiveGap M a n ω (i+1)) - c i * _ + _ = _
    rw [sub_eq_iff_eq_add.mp hs]
    unfold S h N at *
    field_simp
    ring
  rw [ee]
  exact (abs_sub ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add (hc _) ht))
    ((hc _).trans hh))


/-- Sum the one-step comparison while the terminal maximum still reaches the cut. -/
theorem band_linear {a ε : ℝ} {n J : ℕ} (ω : Noise M.toSamplerData n)
    (hq : a ≤ (RefreshSchedule.gaussian M).currentMass n ω (completed n J))
    (ha : 0 ≤ a) (hv : a ≤ exp (-(J:ℝ)))
    (he : ∀ i < completed n J, |bandCoeff M x n (i+1) *
      (1 + rareHolding M (i/population n) x / population n) - bandCoeff M x n i| ≤
        ε / population n) :
    let j := completed n J
    |bandDamping M x J * (population n *
      (a - gridTotal (.gaussian M) (rankMark M a) n ω j)) / sqrt (population n * a) -
      bandSource M x a J n ω| ≤
    ((∑ i ∈ Finset.range j, |bandDriftGap M x a n ω i|) +
      ε * (∑ i ∈ Finset.range j, |bandLiveGap M a n ω i|) + 2 * J) /
      sqrt (population n * a) := by
  intro j
  let S := RefreshSchedule.gaussian M
  let y := fun i => bandCoeff M x n i * (population n * bandLiveGap M a n ω i)
  let z := fun i => -bandCoeff M x n (i+1) * S.birthInnovation n i (rankMark M a) ω
  have hn : 0 < population n := by unfold population; positivity
  have hj : (j:ℝ) = population n * J := by
    rw [show j = (n+2)*J by
      unfold j completed
      rw [show population n * J = (↑((n+2)*J : ℕ) : ℝ) by simp [population],Nat.floor_natCast]]
    simp [population]
  have h₀ : y 0 = bandResponse M x 0 * (∑ k : Label n, (rankMark M a (ω.1 k) - a)) := by
    simp only [y,bandCoeff,bandLiveGap,remainingWeight,Nat.cast_zero,neg_zero,zero_div,
      Real.exp_zero,div_one,RefreshSchedule.liveMean,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,Label,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
    rw [population,mul_sub,mul_div_cancel₀ _ (by positivity : (n:ℝ) + 2 ≠ 0)]
    rfl
  have hⱼ : y j = -(bandDamping M x J * (population n *
      (a - gridTotal (.gaussian M) (rankMark M a) n ω j))) := by
    have hp : 0 < r J := exp_pos _
    have hw : remainingWeight n j = r J := remainingWeight_integer n J
    unfold y
    rw [bandCoeff,hj,mul_div_cancel_left₀ _ hn.ne',bandResponse,
      bandLiveGap,(Small.before_cut hq (g := rankMark M a) (fun _ hx => ite_eq_right hx.not_gt)).1,hw]
    field_simp
    ring
  have hi (i) (hi : i ∈ Finset.range j) :
      |y (i+1) - y i + z i| ≤
        |bandDriftGap M x a n ω i| + ε * |bandLiveGap M a n ω i| + 2 / population n := by
    have hh := Finset.mem_range.mp hi
    rw [← remainingWeight_integer n J] at hv
    exact step_bound M x ω (hq.trans (S.antitone_currentMass n ω hh.le)) ha
      (hv.trans (Small.weight_anti n hh.le)) (he i hh)
  have hb := (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum hi)
  rw [Finset.sum_add_distrib,Finset.sum_range_sub,Finset.sum_add_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    hj,show population n * J * (2 / population n) = 2 * J by field_simp,
    h₀,hⱼ] at hb
  rw [bandSource,← sub_div,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  refine le_trans (le_of_eq ?_) hb
  rw [← abs_neg (_ - _),neg_sub,neg_mul]
  change |-_ + (∑ i ∈ Finset.range j, z i) - _| = _
  congr 1
  ring

end ParticleReview.Shrinking
