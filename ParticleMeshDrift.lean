module

public import ParticleMeshRank
public import ParticleMeshCutoff
public import ParticleLateCutoffDrift

/-! # Discounted rank increments on an arbitrary interval

The downward drift keeps the actual physical maximum times the
completed total. The other errors use the weight at the left endpoint.
Every estimate holds for each stream and includes the entire tied shell. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {a C D : ℝ} {n j k : ℕ}

private theorem mesh_drift_step (hC : WalkBound M C) (hD : 0 ≤ D) (ha : 0 ≤ a)
    (hc : ∀ q x, replacementTest M q (rankMark M (a / population n)) x ≤
      rankMark M (a / population n) x + D * (a / population n))
    (ω : Noise M.toSamplerData n) (i : ℕ) {U : ℝ} (hu : meshTotal M a n ω i ≤ U)
    (hp : 0 ≤ U) :
    let S := RefreshSchedule.gaussian M
    |population n * (eventWeight n (i+1) * predictiveGap S (rankMark M (a / population n)) n ω i)| ≤
      (2+D*a) * eventWeight n (i+1) + (C*U) * (S.currentMass n ω i / population n) := by
  intro S
  let N := population n
  let w := eventWeight n (i+1)
  let q := S.currentMass n ω i / N
  let g := rankMark M (a/N)
  let P := predictiveGap S g n ω i
  have hn : 0 < N := by unfold N population; positivity
  have hw : 0 ≤ w := (eventWeight_succ_pos ..).le
  have hq : 0 ≤ q := div_nonneg (S.currentMass_bounds n ω i).1 hn.le
  have hcp := hC.pos
  have hi : P ≤ (2 + D*a) / N := by
    rw [add_div,mul_div_assoc]
    exact rank_prediction_le hc n i ω
  have he := rank_drift_lower hC (a/N) n i ω
  change -(C*q*gridTotal S g n ω i) ≤ w * (P+2/N) at he
  have hlo : -(C*q*U) ≤ N*(w*P) + w*2 := by
    calc
      _ ≤ -(C*q*meshTotal M a n ω i) :=
        neg_le_neg (mul_le_mul_of_nonneg_left hu (by positivity))
      _ = N * -(C*q*gridTotal S g n ω i) := by unfold meshTotal N g; ring
      _ ≤ N * (w * (P+2/N)) := mul_le_mul_of_nonneg_left he hn.le
      _ = _ := by field_simp
  change |N*(w*P)| ≤ (2+D*a)*w + (C*U)*q
  rw [abs_le]
  constructor
  · linarith only [hlo,mul_nonneg (mul_nonneg hD ha) hw]
  · have hhi := (le_div_iff₀' hn).mp hi
    linarith only [mul_le_mul_of_nonneg_left hhi hw,mul_nonneg (mul_nonneg hcp.le hp) hq]

theorem meshTotal_increment (hC : WalkBound M C) (hD : 0 ≤ D) (ha : 0 ≤ a)
    (hc : ∀ q x, replacementTest M q (rankMark M (a / population n)) x ≤
      rankMark M (a / population n) x + D * (a / population n))
    (ω : Noise M.toSamplerData n) (hjk : j ≤ k) {U : ℝ}
    (hu : ∀ i, meshTotal M a n ω i ≤ U) (hp : 0 ≤ U) :
    let S := RefreshSchedule.gaussian M
    let g := rankMark M (a / population n)
    |meshTotal M a n ω k - meshTotal M a n ω j| ≤
      sqrt (population n) * lateNoiseSup S g n j ω + (4+D*a) * remainingWeight n j +
        (C*U) * ∑ i ∈ Finset.Ico j k, S.currentMass n ω i / population n := by
  intro S g
  let N := population n
  let R := sqrt N
  have hn : 0 < N := by unfold N population; positivity
  have hr : 0 < R := sqrt_pos.mpr hn
  have hrr : R*R = N := mul_self_sqrt hn.le
  have hl : |R * latePredictive S g n j k ω| ≤ (2+D*a) * remainingWeight n j +
      (C*U) * ∑ i ∈ Finset.Ico j k, S.currentMass n ω i / population n := by
    rw [latePredictive,← mul_assoc,hrr,Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply (Finset.sum_le_sum fun i _ => mesh_drift_step hC hD ha hc ω i (hu i) hp).trans
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (eventWeight_Ico_le n j k) (by positivity)) le_rfl
  have hw : |R * lateWidth S g n j k ω| ≤ 2 * remainingWeight n j := by
    rw [abs_mul,abs_of_pos hr]
    apply (mul_le_mul_of_nonneg_left (abs_lateWidth_le S
      (rankMark_bound M (a/N)) n ω hjk) hr.le).trans_eq
    rw [mul_div_cancel₀ _ hr.ne',mul_one]
  have he : |R * lateNoise S g n j k ω| ≤ R * lateNoiseSup S g n j ω := by
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left (le_lateNoiseSup S (rankMark_bound M (a/N)) n j k ω) hr.le
  have hx : meshTotal M a n ω k - meshTotal M a n ω j =
      R * lateNoise S g n j k ω + R * latePredictive S g n j k ω + R * lateWidth S g n j k ω := by
    rw [← mul_add,← mul_add,← gridTotal_late S g n ω hjk,← mul_assoc,hrr,mul_sub]
    rfl
  rw [hx]
  exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add he hl)) hw).trans_eq
    (by change R * _ + _ + _ = R * _ + _ + _; ring))

end ParticleReview.Shrinking
