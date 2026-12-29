module

public import ParticleBandHighInput
public import ParticleBandHighNoiseRank
import RefreshSourceConcentration

/-! # Twelfth moments on strict inner cuts

Both signs of the discounted source admit one bound over every prefix.
Subtracting the prefix at the starting point covers any later increment.
The initialization, the positive rank total and the innovation all refer
to the original Gaussian sampler and its full row law. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking.High
variable {d : ℕ} {M : Model d} {f : Point d → ℝ}

private theorem one_side (M : Model d) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (n : ℕ) {a : ℝ}, a ∈ Icc (0:ℝ) 1 →
      ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
        (∀ x, a ≤ M.mass x → f x = 0) →
        ∃ U : Noise M.toSamplerData n → ℝ,
          Cap (runLaw M.toSamplerData n) U (D * sqrt (a+1/population n)) ∧
          ∀ ω k, lateNoise (.gaussian M) f n 0 k ω ≤ U ω := by
  obtain ⟨C,hC,hc⟩ := gaussian_rank_kernel M
  obtain ⟨P,hP,hp⟩ := rankTop_bound M
  refine ⟨4*12 + (P+2+C)/4,by positivity,?_⟩
  intro n a ha f hf bf hs
  let N := population n
  let s := sqrt (a+1/N)
  have ha0 := ha.1
  have hN : 0 < N := by unfold N population; positivity
  have hS : 0 < s := by unfold s; positivity
  have hsq : s^2 = a+1/N := sq_sqrt (by positivity)
  obtain ⟨U,hU,_,h⟩ := positive_excess ha hC (hc a ha) hf bf hs n
  have ht := (hp n ha).add (Cap.const _ (show 0 ≤ 2/N+C*a by positivity))
  have hb : P * (a + 1 / population n) + (2/N+C*a) ≤ (P+2+C)*s^2 := by
    rw [hsq,show (2:ℝ)/N = 2*(1/N) by ring]
    change P * (a + 1/N) + _ ≤ _
    linarith only [ha0,show 0 ≤ C*(1/N) by positivity]
  have hu := (hU.mul (show 0 ≤ 4*s by positivity)).add
    ((ht.weaken hb).mul (show 0 ≤ (4*s)⁻¹ by positivity))
  refine ⟨_,hu.weaken ?_,?_⟩
  · change 4*s*12 + (4*s)⁻¹ * ((P+2+C)*s^2) ≤ (4*12 + (P+2+C)/4)*s
    exact le_of_eq (by field_simp)
  intro ω k
  rw [← div_eq_inv_mul]
  exact h ω k

private theorem negated (S : RefreshSchedule M) (n k : ℕ) (ω : Noise M.toSamplerData n) :
    lateNoise S (-f) n 0 k ω = -lateNoise S f n 0 k ω := by
  have hg (c : ℝ) : (fun x => c * (-f) x) = -(fun x => c * f x) := by
    ext x
    simp
  simp only [lateNoise,hg]
  simp only [RefreshSchedule.birthInnovation,S.survivorRefreshMean_neg,Pi.neg_apply,
    show ∀ a b : ℝ, -a - -b = -(a-b) by intros; ring,Finset.sum_neg_distrib,neg_div]

private theorem increment (M : Model d) (n j : ℕ) (ω : Noise M.toSamplerData n)
    {U V : ℝ} (hu : ∀ k, lateNoise (.gaussian M) f n 0 k ω ≤ U)
    (hv : ∀ k, lateNoise (.gaussian M) (-f) n 0 k ω ≤ V) :
    lateNoiseSup (.gaussian M) f n j ω ≤ U + V := by
  let S := RefreshSchedule.gaussian M
  have hl (k) : -lateNoise S f n 0 k ω ≤ V := (negated S n k ω).symm.le.trans (hv k)
  apply ciSup_le
  intro k
  rcases le_total j k with hj|hj
  · have he : lateNoise S f n j k ω = lateNoise S f n 0 k ω - lateNoise S f n 0 j ω := by
      rw [lateNoise,lateNoise,lateNoise,Finset.sum_Ico_eq_sub _ hj,
        Nat.Ico_zero_eq_range,Nat.Ico_zero_eq_range,sub_div]
    rw [he,abs_le]
    constructor <;> linarith only [hu j,hu k,hl j,hl k]
  · simp only [lateNoise,Finset.Ico_eq_empty_of_le hj,Finset.sum_empty,zero_div,abs_zero]
    linarith only [hu 0,hl 0]

theorem gaussian_small_noise (M : Model d) : NoiseBound M := by
  obtain ⟨A,hA,ha⟩ := initial_bound M
  obtain ⟨P,hP,hp⟩ := rankTop_bound M
  obtain ⟨D,hD,hd⟩ := one_side M
  refine ⟨A+P+2*D,by positivity,?_⟩
  intro n j a h
  have ha0 := h.1
  have hN : 0 < population n := by unfold population; positivity
  refine ⟨((hp n h).upper fun ω => le_rankTop M a n ω j).weaken
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),?_⟩
  intro f hf bf hs
  refine ⟨?_,(ha n h hf bf hs).weaken
    (mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _))⟩
  obtain ⟨U,hU,hu⟩ := hd n h hf bf hs
  obtain ⟨V,hV,hv⟩ := hd n h (f := -f) hf.neg (fun x => by simpa using bf x)
    (fun x hx => by simp [hs x hx])
  refine ((hU.add hV).upper (fun ω => increment M n j ω (hu ω) (hv ω))).weaken ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (sqrt_nonneg _)

end ParticleReview.Shrinking.High
