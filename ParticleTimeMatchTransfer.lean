module

public import ParticleTimeMatch
public import ParticleTimeUniformTail
import ParticleTimeRegimeSplit
import InitialObservationCLT

/-! # Uniform tail comparison with fitted parameters on the sampling row

Use a product neighbourhood of the row index and the limiting inputs.
This avoids conditioning on the fitted parameters or choosing a measurable
maximizer over thresholds. Only the limiting law has to be atomless.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Set Topology
namespace ParticleReview.Shrinking.TimeClosure

/-- If all converging deterministic inputs satisfy a row test eventually,
a random input converging in probability satisfies it with high probability. -/
theorem consistent_inputs {A : Type} [TopologicalSpace A] [FirstCountableTopology A]
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {a : ι → A} {b : A}
    (hn : Tendsto n l atTop) (ha : Tendsto a l (𝓝 b)) (P : ℕ → A → Prop)
    (h : ∀ u : ℕ → A, Tendsto u atTop (𝓝 b) → ∀ᶠ k in atTop, P k (u k)) :
    ∀ᶠ i in l, P (n i) (a i) := by
  suffices ∀ᶠ z in (atTop : Filter ℕ) ×ˢ 𝓝 b, P z.1 z.2 from
    (hn.prodMk ha).eventually this
  by_contra hf
  obtain ⟨z,hz,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hf)
  obtain ⟨hi,hu⟩ := tendsto_prod_iff'.mp hz
  obtain ⟨φ,hφ,hj⟩ := strictMono_subseq_of_tendsto_atTop hi
  let j := fun k => (z (φ k)).1
  let u := fun k => (z (φ k)).2
  let v := Function.extend j u (fun _ => b)
  have he (k : ℕ) : v (j k) = u k := hj.injective.extend_apply _ _ _
  have hv : Tendsto v atTop (𝓝 b) := by
    have hs : Tendsto (v ∘ j) atTop (𝓝 b) :=
      (hu.comp hφ.tendsto_atTop).congr fun k => (he k).symm
    have hp := patch_limit (fun _ (x : A) => x) (a := v) (c := fun _ => b) (i := j) hj hs tendsto_const_nhds
    exact hp.congr fun k => by
      rw [show v ∘ j = u from funext he]
  obtain ⟨k,hk⟩ := (hj.tendsto_atTop.eventually (h v hv)).exists
  change P (j k) (v (j k)) at hk
  rw [he] at hk
  exact hbad (φ k) hk

variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {x : Point d}

private theorem scaled_fit_tails (hx : M.V x = 0) (h : Regime M δ t)
    {s : ℕ → ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q] (hna : NullSingletonClass Q)
    (hf : ∀ (u : ℕ → Ioi (0:ℝ)) (v w : ℕ → ℝ),
      Tendsto (fun n => (u n).val / (population n * δ n)) atTop (𝓝 M.evidence) →
      Tendsto v atTop (𝓝 (Real.log (meshPeakCoefficient M x))) →
      Tendsto w atTop (𝓝 (Real.sqrt (lateVariance M / M.evidence^2))) →
      TendstoInDistribution (fun n (y : ℝ) => s n * y) atTop id
        (fun n => fitted M n (u n) (v n) (w n)) Q)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ z in probabilityRows M, ∀ y : ℝ,
      |(meshFitLaw M (parameter M δ z.1 z.2) : Measure ℝ).real {r | y < s z.1 * r} -
        Q.real (Ioi y)| < ε := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hp (n : ℕ) : 0 < population n * δ n := mul_pos (by unfold population; positivity) (h.1 n)
  let A := Ioi (0:ℝ) × ℝ × ℝ
  let mass (n : ℕ) (a : A) : Ioi (0:ℝ) := ⟨population n * δ n * a.1.val, mul_pos (hp n) a.1.property⟩
  let ratio (z : Σ n, Noise M.toSamplerData n) : Ioi (0:ℝ) :=
    ⟨(timeFitMass M δ z.1 z.2).val / (population z.1 * δ z.1),
      div_pos (timeFitMass M δ z.1 z.2).property (hp _)⟩
  have hr : Tendsto ratio (probabilityRows M) (𝓝 ⟨M.evidence,hz⟩) := by
    refine tendsto_subtype_rng.mpr ((probabilityRows_weight M h.1 h.2.1).congr fun z => ?_)
    exact (mul_div_mul_left _ _ (show population z.1 ≠ 0 by unfold population; positivity)).symm
  have hv := (timePilot_limit M hx h.1 h.2.1).log (meshPeakCoefficient_pos M x).ne'
  have hw := (timeFitEvidence_shrinking M h.1 h.2.1).sqrt
  let P (n : ℕ) (a : A) := ∀ y : ℝ,
    |(fitted M n (mass n a) a.2.1 a.2.2).real {r | y < s n * r} - Q.real (Ioi y)| < ε
  have hP : ∀ u : ℕ → A, Tendsto u atTop (𝓝 (⟨M.evidence,hz⟩,
      Real.log (meshPeakCoefficient M x),Real.sqrt (lateVariance M / M.evidence^2))) →
      ∀ᶠ n in atTop, P n (u n) := by
    intro u hu
    refine uniform_tail (hf (fun n => mass n (u n)) _ _ ?_ hu.snd_nhds.fst_nhds
      hu.snd_nhds.snd_nhds) hna ε he
    exact (tendsto_subtype_rng.mp hu.fst_nhds).congr fun n =>
      (mul_div_cancel_left₀ _ (hp n).ne').symm
  filter_upwards [consistent_inputs (probabilityRows_atTop M)
    (hr.prodMk_nhds (hv.prodMk_nhds hw)) P hP] with z hz'
  have hm : mass z.1 (ratio z, Real.log (timePilot M δ z.1 z.2),
      Real.sqrt (timeFitEvidence M δ z.1 z.2)) = timeFitMass M δ z.1 z.2 :=
    Subtype.ext (mul_div_cancel₀ _ (hp _).ne')
  unfold P at hz'
  rw [hm] at hz'
  exact hz'

/-- The event uses outer probability. No measurability of the supremum is needed. -/
def miss (δ t : ℕ → ℝ) (ε : ℝ) (n : ℕ) : Set (Noise M.toSamplerData n) :=
  {ω | ∃ y : ℝ, ε ≤ |(meshFitLaw M (parameter M δ n ω) : Measure ℝ).real (Ioi y) -
    (runLaw M.toSamplerData n).real {w | y < error M δ t n w}|}

private theorem outer_zero {E : ∀ n, Set (Noise M.toSamplerData n)}
    (h : ∀ᶠ z in probabilityRows M, z.2 ∉ E z.1) :
    Tendsto (fun n => runLaw M.toSamplerData n (E n)) atTop (𝓝 0) := by
  change Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ¬ ω ∉ E n}) atTop (𝓝 0) at h
  simp only [not_not,ofPred_mem_eq] at h
  have h' := ENNReal.tendsto_ofReal h
  rw [ENNReal.ofReal_zero] at h'
  exact h'.congr fun _ => ofReal_measureReal

/-- Undo the same deterministic scaling in both strict tails. -/
theorem match_moving (hx : M.V x = 0) (h : Regime M δ t) (hm : Match M x δ t)
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n (miss M δ t ε n)) atTop (𝓝 0) := by
  obtain ⟨s,Q,hs,hna,hX,hf⟩ := hm
  refine outer_zero M ?_
  filter_upwards [scaled_fit_tails M hx h hna hf _ (half_pos he),
    (probabilityRows_atTop M).eventually (uniform_tail hX hna _ (half_pos he))]
    with z hz hw
  rintro ⟨y,hy⟩
  have h₁ := hz (s z.1 * y)
  have h₂ := hw (s z.1 * y)
  simp only [mul_lt_mul_iff_right₀ (hs z.1),abs_lt] at h₁ h₂
  change ε ≤ |(meshFitLaw M (parameter M δ z.1 z.2) : Measure ℝ).real {r | y < r} -
    (runLaw M.toSamplerData z.1).real {w | y < error M δ t z.1 w}| at hy
  exact hy.not_gt (abs_lt.mpr ⟨by linarith only [h₁.1,h₂.2], by linarith only [h₁.2,h₂.1]⟩)

/-- Evaluate the limiting continuous tail on the rescaled observation.
The fitted tail differs from it by a vanishing row perturbation. -/
theorem match_upper (hx : M.V x = 0) (h : Regime M δ t) (hm : Match M x δ t) :
    TendstoInDistribution (upper M δ t) atTop id (runLaw M.toSamplerData) unitDraw := by
  obtain ⟨s,Q,hs,hna,hX,hf⟩ := hm
  let F := fun y : ℝ => (Q : Measure ℝ).real (Ioi y)
  have hc : Continuous F :=
    (time_fit_upper_continuous (fun _ : ℝ => Q) continuous_const (fun _ => hna)).comp
      (continuous_id'.prodMk (continuous_const (y := (0:ℝ))))
  have hlim := limit_map (hX.continuous_comp hc) (time_fit_upper_law (Q : Measure ℝ)).map_eq
  refine tendstoInDistribution_of_row_perturbation hlim (measurable_upper M δ t h.2.2.2) ?_ ?_
  · intro n
    exact hc.measurable.comp ((((measurable_firstHitTime M (δ n) n).const_sub
      (t n)).const_mul _).const_mul _)
  intro ε he
  refine outer_zero M ?_
  filter_upwards [scaled_fit_tails M hx h hna hf ε he] with z hz
  have htail := hz (s z.1 * error M δ t z.1 z.2)
  simp only [mul_lt_mul_iff_right₀ (hs z.1)] at htail
  exact not_le.mpr (by rw [Real.norm_eq_abs]; exact htail)

end ParticleReview.Shrinking.TimeClosure
