module

public import ParticleBandHighNoiseInitial
public import ParticleBandHighNoiseExcess
import all ParticleLateSmallNoiseRank

/-! # Closing the discounted rank estimate

For the strict rank indicator the drift is bounded from above on every
stream. The excess estimate feeds back at most a quarter of the running
maximum, since the mesh term ensures s √N ≥ 1. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking.High
variable {d : ℕ} {M : Model d} {a C : ℝ}

private theorem absorb {N R s U X T G Z : ℝ} (hN : 0 < N) (hR : 0 < R)
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hs : 0 < s) (hsq : s^2 = a+1/N) (hmesh : 1 ≤ s*R)
    (hU : 0 ≤ U) (hT : 0 ≤ T) (hg : G ≤ X + Z/R + (4/N+C*a))
    (hz : Z ≤ 4*s*U + (T + (2/N+C*a))/(4*s)) :
    G ≤ s * (R * |X-a|) + 4*(a+1/N)*U + (10+2*C)*(a+1/N) + T/2 := by
  have hX : X ≤ a + s * (R * |X-a|) := by
    have h := le_mul_of_one_le_left (abs_nonneg (X-a)) hmesh
    linarith only [(le_abs_self (X-a)).trans h]
  have hbase : 0 ≤ T + (2/N+C*a) := by positivity
  have hfirst : 4*s*U / R ≤ 4*(a+1/N)*U := by
    rw [← hsq,div_le_iff₀ hR]
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ 4*s*U) hmesh).trans_eq (by ring)
  have hlast : (T + (2/N+C*a))/(4*s) / R ≤ (T + (2/N+C*a))/4 := by
    rw [div_le_iff₀ hR,div_le_iff₀ (by positivity)]
    exact (le_mul_of_one_le_right hbase hmesh).trans_eq (by ring)
  have hZ := div_le_div_of_nonneg_right hz hR.le
  rw [add_div] at hZ
  have hZ' := hZ.trans (add_le_add hfirst hlast)
  rw [show (4:ℝ)/N = 4*(1/N) by ring] at hg
  rw [show (2:ℝ)/N = 2*(1/N) by ring] at hZ'
  linarith only [hg,hX,hZ',hT,ha,mul_nonneg hC ha,
    show 0 ≤ C*(1/N) by positivity,show 0 ≤ 1/N by positivity]

theorem rankTop_bound (M : Model d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (n : ℕ) {a : ℝ}, a ∈ Icc (0:ℝ) 1 →
      Cap (runLaw M.toSamplerData n) (rankTop M a n) (D * (a + 1 / population n)) := by
  obtain ⟨C,hC,hc⟩ := gaussian_rank_kernel M
  obtain ⟨P,hP,hp⟩ := initial_bound M
  refine ⟨2*(P+4*12+(10+2*C)),by positivity,?_⟩
  intro n a ha
  let S := RefreshSchedule.gaussian M
  let μ := runLaw M.toSamplerData n
  let f := rankMark M a
  let N := population n
  let s := sqrt (a+1/N)
  have ha0 := ha.1
  have hN : 0 < N := by unfold N population; positivity
  have hs : 0 < s := by unfold s; positivity
  have hsq : s^2 = a+1/N := sq_sqrt (by positivity)
  have hf := rankMark_measurable M a
  have bf := rankMark_bound M a
  have hs' (x) (h : a ≤ M.mass x) : f x = 0 := ite_eq_right h.not_gt
  have hinit := hp n ha hf bf hs'
  rw [integral_rankMark M ha] at hinit
  obtain ⟨U,hcap,hU,hnoise⟩ := positive_excess ha hC (hc a ha) hf bf hs' n
  have htotal := (((hinit.mul hs.le).add
    (hcap.mul (show 0 ≤ 4*(a+1/N) by positivity))).add
      (Cap.const μ (show 0 ≤ (10+2*C)*(a+1/N) by positivity))).mul zero_le_two
  refine (htotal.weaken ?_).upper ?_
  · change 2 * (s * (P * s) + 4*(a+1/N)*12 + (10+2*C)*(a+1/N)) ≤ _
    rw [mul_left_comm s P s,← sq,hsq]
    unfold N
    exact le_of_eq (by ring)
  intro ω
  let B := s * (sqrt N * |gridTotal S f n ω 0 - a|) + 4*(a+1/N)*U ω + (10+2*C)*(a+1/N)
  have h : rankTop M a n ω ≤ B + rankTop M a n ω / 2 := by
    apply ciSup_le
    intro k
    exact absorb hN (sqrt_pos.mpr hN) ha0 hC hs hsq (mesh_le_scale n ha0)
      (hU ω) (rankTop_nonneg ..) (rank_grid_le ha hC (hc a ha) n k ω) (hnoise ω k)
  change rankTop M a n ω ≤ 2 * B
  linarith only [h]

end ParticleReview.Shrinking.High
