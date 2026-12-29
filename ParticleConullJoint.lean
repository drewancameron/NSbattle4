module

public import ParticleJointLaw

/-! # Transfer a joint Gaussian limit through equality of vector laws

Finite lists can repeat coordinates. The final two limits concern the
actual unscaled statistics, including their values on missed thresholds. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Conull

variable {a : ℕ} {Ω Ω' : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (Ω' n)]

def JointLimit (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : Fin a → ∀ n, Ω n → ℝ) (m : Fin a → ℝ) (C : Matrix (Fin a) (Fin a) ℝ) : Prop :=
  let G := multivariateGaussian 0 C
  let Y := fun n (ω : Ω n) i => Real.sqrt (population n) * (X i n ω - m i)
  C.PosSemidef ∧
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (Y n ω)) atTop id μ G ∧
    (∀ k : ℕ, ∀ j : Fin k → Fin a,
      (∀ n, Integrable (fun ω => ∏ l, Y n ω (j l)) (μ n)) ∧
      Integrable (fun z => ∏ l, z (j l)) G ∧
      Tendsto (fun n => ∫ ω, ∏ l, Y n ω (j l) ∂μ n)
        atTop (𝓝 (∫ z, ∏ l, z (j l) ∂G))) ∧
    (∀ i n, MemLp (X i n) 2 (μ n)) ∧
    (∀ i, Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ω, X i n ω ∂μ n) - m i)) atTop (𝓝 0)) ∧
    (∀ i j, Tendsto (fun n => population n * covariance (X i n) (X j n) (μ n))
      atTop (𝓝 (C i j)))

theorem JointLimit.transfer {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : ∀ n, Measure (Ω' n)} [∀ n, IsProbabilityMeasure (ν n)]
    {X : Fin a → ∀ n, Ω n → ℝ} {X' : Fin a → ∀ n, Ω' n → ℝ}
    {m : Fin a → ℝ} {C : Matrix (Fin a) (Fin a) ℝ}
    (hl : JointLimit μ X m C)
    (hX : ∀ n, IdentDistrib (fun ω i => X i n ω) (fun ζ i => X' i n ζ) (μ n) (ν n)) :
    JointLimit ν X' m C := by
  have hx (i : Fin a) (n : ℕ) : IdentDistrib (X i n) (X' i n) (μ n) (ν n) :=
    (hX n).comp (measurable_pi_apply i)
  have hY (n : ℕ) := (hX n).comp (u := fun (x : Fin a → ℝ) (i : Fin a) =>
      Real.sqrt (population n) * (x i - m i)) (Measurable.of_eval fun i => by fun_prop)
  have hV (n : ℕ) := (hY n).comp (WithLp.measurable_toLp 2 (Fin a → ℝ))
  obtain ⟨hs,hw,hp,hi,hb,hc⟩ := hl
  refine ⟨hs,⟨fun n => (hV n).aemeasurable_snd,hw.aemeasurable_limit,
    hw.tendsto.congr (fun n => Subtype.ext (hV n).map_eq)⟩,?_,
    fun i n => (hx i n).memLp_snd (hi i n),?_,?_⟩
  · intro k j
    have hprod (n : ℕ) := (hY n).comp (show Measurable (fun x : Fin a → ℝ => ∏ l, x (j l)) from
      Finset.measurable_fun_prod _ fun l _ => measurable_pi_apply (j l))
    exact ⟨fun n => (hprod n).integrable_snd ((hp k j).1 n), (hp k j).2.1,
      (hp k j).2.2.congr (fun n => (hprod n).integral_eq)⟩
  · intro i
    apply (hb i).congr
    intro n
    rw [(hx i n).integral_eq]
  · intro i j
    apply (hc i j).congr
    intro n
    apply congrArg (population n * ·)
    have hai := measurable_pi_apply (X := fun _ : Fin a => ℝ) i
    have haj := measurable_pi_apply (X := fun _ : Fin a => ℝ) j
    refine (covariance_map hai.aestronglyMeasurable haj.aestronglyMeasurable
      (hX n).aemeasurable_fst).symm.trans ?_
    rw [(hX n).map_eq]
    exact covariance_map hai.aestronglyMeasurable haj.aestronglyMeasurable (hX n).aemeasurable_snd

theorem smoothJointLimit {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H) (Q : Fin a → Report d H) :
    JointLimit (runLaw M.toSamplerData) (fun i => statistic S (Q i))
      (fun i => target M (Q i)) (reportCov S Q) := by
  simpa only [JointLimit,reportValue_eq] using jointCLT S hrev hH Q

end ParticleReview.Conull
