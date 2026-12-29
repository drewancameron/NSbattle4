module

public import ParticleOccupancyPrefix
public import ParticleOccupancyReciprocalCount
import MetropolisBirth
import ConditionalBirth
import ProofPlan

/-! # One-step geometric bound before first entry

Fix a strict rank cut `z < t` and a prefix event `E` at step `k` on which
no live label lies inside the cut. The conditioning is the deletion history
at step `k`, which includes the fresh order of event `k+1`. If on `E` the
conditional chance of an inside birth is within `ε*t` of `c*t`, then the
probability that the cut is still empty after event `k+1` lies between
`(1-(c+ε)*t)` and `(1-(c-ε)*t)` times the probability of `E`. The prefix
event may be rare. Ties are covered because an empty strict cut forces the
victim outside it. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

/-- The strict rank mark takes only the values zero and one. -/
theorem rankMark_zero_or_one (M : Model d) (a : ℝ) (x : Point d) :
    rankMark M a x = 0 ∨ rankMark M a x = 1 := by
  unfold rankMark cutTest
  split <;> simp

/-- An empty strict cut lies weakly below the current maximum mass. -/
theorem le_currentMass_of_strictCount_zero (M : Model d) {n k : ℕ} {t : ℝ}
    {ω : Noise M.toSamplerData n} (h : strictCount M t n ω k = 0) :
    t ≤ currentMass M n ω k := by
  by_contra hq
  have hf := strictCount_full (M := M) (n := n) (k := k) (ω := ω) (a := t) (not_le.mp hq)
  rw [h] at hf
  have hpos : (0:ℝ) < population n := by
    unfold population
    positivity
  linarith

/-- From an empty strict cut, the cut is empty after the next event exactly
when the newborn lies outside it. -/
theorem strictCount_succ_zero_iff (M : Model d) {n k : ℕ} {t : ℝ}
    {ω : Noise M.toSamplerData n} (h : strictCount M t n ω k = 0) :
    strictCount M t n ω (k+1) = 0 ↔ rankMark M t (birth M.toSamplerData n ω (k+1)) = 0 := by
  rw [strictCount_succ (le_currentMass_of_strictCount_zero M h),h,zero_add]

/-- Sharp one-step bound for keeping a strict cut empty, on any prefix
event where the conditional chance of an inside birth is `c*t` up to
relative error `ε`. -/
theorem fine_step (M : Model d) {n k : ℕ} {t c ε : ℝ} {E : Set (Noise M.toSamplerData n)}
    (he : MeasurableSet[deletionSigma M.toSamplerData n k] E)
    (hz : ∀ ω ∈ E, strictCount M t n ω k = 0)
    (hp : ∀ ω ∈ E, |survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k)
      (ω.2 k).1 (rankMark M t) - c*t| ≤ ε*t) :
    let μ := runLaw M.toSamplerData n
    (1-(c+ε)*t)*μ.real E ≤ μ.real (E ∩ {ω | strictCount M t n ω (k+1) = 0}) ∧
    μ.real (E ∩ {ω | strictCount M t n ω (k+1) = 0}) ≤ (1-(c-ε)*t)*μ.real E := by
  intro μ
  let f := rankMark M t
  let g : Noise M.toSamplerData n → ℝ := fun ω => f (birth M.toSamplerData n ω (k+1))
  let F : Set (Noise M.toSamplerData n) := {ω | g ω = 0}
  have hG := (deletionSigma_le_completed_succ M.toSamplerData n k).trans
    ((completedFiltration M.toSamplerData n).le _)
  have hf : Measurable f := rankMark_measurable M t
  have bf : ∀ x, |f x| ≤ 1 := rankMark_bound M t
  have hi : Integrable g μ := (borelBirthLaw M.toSamplerData n k _ hf ⟨1,bf⟩).2.1
  have hF : MeasurableSet F :=
    (hf.comp (measurable_birth M.toSamplerData n (k+1))) (measurableSet_singleton 0)
  have hs : E ∩ {ω | strictCount M t n ω (k+1) = 0} = E ∩ F := by
    ext ω
    exact and_congr_right fun hω => strictCount_succ_zero_iff M (hz ω hω)
  have h1 (ω : Noise M.toSamplerData n) : F.indicator (fun _ => (1:ℝ)) ω = 1 - g ω := by
    rcases rankMark_zero_or_one M t (birth M.toSamplerData n ω (k+1)) with h|h
    · have hg : g ω = 0 := h
      have hm : ω ∈ F := hg
      rw [Set.indicator_of_mem hm,hg,sub_zero]
    · have hg : g ω = 1 := h
      have hm : ω ∉ F := fun hm => one_ne_zero (hg.symm.trans hm)
      rw [Set.indicator_of_notMem hm,hg,sub_self]
  have hI : μ.real (E ∩ F) = μ.real E -
      ∫ ω in E, (μ[g | deletionSigma M.toSamplerData n k]) ω ∂μ := by
    rw [← integral_indicator_one ((hG _ he).inter hF),← Set.indicator_indicator,
      integral_indicator (hG _ he)]
    change (∫ ω in E, F.indicator (fun _ => (1:ℝ)) ω ∂μ) = _
    simp_rw [h1]
    rw [integral_sub (integrable_const _) hi.integrableOn,setIntegral_const,smul_eq_mul,
      mul_one,setIntegral_condExp hG hi he]
  have hc : ∀ᵐ ω ∂μ.restrict E, (μ[g | deletionSigma M.toSamplerData n k]) ω =
      survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1 f := by
    filter_upwards [ae_restrict_of_ae (condExp_birth M.toSamplerData n k _ hf ⟨1,bf⟩)]
      with ω hω
    exact hω
  have hlo : (c-ε)*t*μ.real E ≤
      ∫ ω in E, (μ[g | deletionSigma M.toSamplerData n k]) ω ∂μ := by
    rw [mul_comm,← smul_eq_mul,← setIntegral_const]
    apply integral_mono_ae (integrable_const _) integrable_condExp.integrableOn
    filter_upwards [hc,ae_restrict_mem (hG _ he)] with ω hω hw
    rw [hω]
    have := (abs_le.mp (hp ω hw)).1
    change (c-ε)*t ≤ _
    linarith
  have hhi : (∫ ω in E, (μ[g | deletionSigma M.toSamplerData n k]) ω ∂μ) ≤
      (c+ε)*t*μ.real E := by
    rw [mul_comm,← smul_eq_mul,← setIntegral_const]
    apply integral_mono_ae integrable_condExp.integrableOn (integrable_const _)
    filter_upwards [hc,ae_restrict_mem (hG _ he)] with ω hω hw
    rw [hω]
    have := (abs_le.mp (hp ω hw)).2
    change _ ≤ (c+ε)*t
    linarith
  rw [hs,hI]
  constructor <;> linarith

end ParticleReview.Shrinking
