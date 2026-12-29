module

public import ParticleMeshJointApprox

/-! # Characteristic functions under approximation in probability

If a real statistic is approximated in probability, to every accuracy, by
statistics whose characteristic function at `t` and whose transform against a
bounded complex factor both converge with the product form `c * v`, then the
statistic itself has the same two limits.  The limits are found by a Cauchy
argument, using `|e^{itx} - e^{itz}| ≤ min (|t| |x - z|) 2`.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

/-- The unit phase `e^{itx}`. -/
def meshPhase (t x : ℝ) : ℂ := Complex.exp ((t * x : ℝ) * Complex.I)

theorem meshPhase_norm (t x : ℝ) : ‖meshPhase t x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem meshPhase_measurable (t : ℝ) : Measurable (meshPhase t) :=
  Complex.measurable_exp.comp
    ((Complex.measurable_ofReal.comp (measurable_const.mul measurable_id)).mul_const Complex.I)

theorem meshPhase_sub_le (t x z : ℝ) :
    ‖meshPhase t x - meshPhase t z‖ ≤ |t| * |x - z| := by
  have e' : ((t * x : ℝ) : ℂ) * Complex.I =
      ((t * z : ℝ) : ℂ) * Complex.I + Complex.I * ((t * (x - z) : ℝ) : ℂ) := by
    push_cast
    ring
  have e : meshPhase t x - meshPhase t z =
      meshPhase t z * (Complex.exp (Complex.I * ((t * (x - z) : ℝ) : ℂ)) - 1) := by
    unfold meshPhase
    rw [mul_sub, mul_one, ← Complex.exp_add, ← e']
  rw [e, norm_mul, meshPhase_norm, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul]

/-- Replacing the argument of the phase by one close in probability changes
the transform against a bounded factor by at most `|t| ε + 2 ε`. -/
theorem meshPhase_integral_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Z : Ω → ℝ} (hx : Measurable X) (hz : Measurable Z)
    {W : Ω → ℂ} (hw : Measurable W) (bw : ∀ ω, ‖W ω‖ ≤ 1) (t : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hp : μ.real {ω | ε ≤ |X ω - Z ω|} ≤ ε) :
    ‖(∫ ω, meshPhase t (X ω) * W ω ∂μ) - ∫ ω, meshPhase t (Z ω) * W ω ∂μ‖ ≤
      |t| * ε + 2 * ε := by
  set E : Set Ω := {ω | ε ≤ |X ω - Z ω|} with hEdef
  have hE : MeasurableSet E :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hx.sub hz))
  have hA : Measurable fun ω => meshPhase t (X ω) * W ω :=
    ((meshPhase_measurable t).comp hx).mul hw
  have hB : Measurable fun ω => meshPhase t (Z ω) * W ω :=
    ((meshPhase_measurable t).comp hz).mul hw
  have bA : ∀ ω, ‖meshPhase t (X ω) * W ω‖ ≤ 1 := fun ω => by
    rw [norm_mul, meshPhase_norm, one_mul]
    exact bw ω
  have bB : ∀ ω, ‖meshPhase t (Z ω) * W ω‖ ≤ 1 := fun ω => by
    rw [norm_mul, meshPhase_norm, one_mul]
    exact bw ω
  have hi : Integrable (fun ω => meshPhase t (X ω) * W ω) μ :=
    .of_bound hA.aestronglyMeasurable 1 (ae_of_all _ bA)
  have hj : Integrable (fun ω => meshPhase t (Z ω) * W ω) μ :=
    .of_bound hB.aestronglyMeasurable 1 (ae_of_all _ bB)
  have ht := (integrable_const (μ := μ) (2 : ℝ)).indicator hE
  rw [← integral_sub hi hj]
  calc
    _ ≤ ∫ ω, ‖meshPhase t (X ω) * W ω - meshPhase t (Z ω) * W ω‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ ω, |t| * ε + E.indicator (fun _ => (2:ℝ)) ω ∂μ := by
      refine integral_mono (hi.sub hj).norm ((integrable_const _).add ht) ?_
      intro ω
      change ‖meshPhase t (X ω) * W ω - meshPhase t (Z ω) * W ω‖ ≤
        |t| * ε + E.indicator (fun _ => (2:ℝ)) ω
      have hd : ‖meshPhase t (X ω) * W ω - meshPhase t (Z ω) * W ω‖ ≤
          ‖meshPhase t (X ω) - meshPhase t (Z ω)‖ := by
        rw [← sub_mul, norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (bw ω)
      by_cases h : ω ∈ E
      · rw [Set.indicator_of_mem h]
        have h₁ := norm_sub_le (meshPhase t (X ω)) (meshPhase t (Z ω))
        rw [meshPhase_norm, meshPhase_norm] at h₁
        have h₂ := mul_nonneg (abs_nonneg t) hε.le
        linarith
      · rw [Set.indicator_of_notMem h, add_zero]
        refine hd.trans ((meshPhase_sub_le t _ _).trans ?_)
        exact mul_le_mul_of_nonneg_left (lt_of_not_ge h).le (abs_nonneg t)
    _ = |t| * ε + 2 * μ.real E := by
      rw [integral_add (integrable_const _) ht, integral_const, probReal_univ, one_smul,
        integral_indicator hE, setIntegral_const, smul_eq_mul]
      ring
    _ ≤ _ := by linarith

/-- A complex sequence approximated to every accuracy by convergent sequences
converges. -/
theorem mesh_limit_of_approx {u : ℕ → ℂ}
    (h : ∀ δ : ℝ, 0 < δ → ∃ w : ℕ → ℂ, ∃ c : ℂ, Tendsto w atTop (𝓝 c) ∧
      ∀ᶠ n in atTop, ‖u n - w n‖ ≤ δ) :
    ∃ L : ℂ, Tendsto u atTop (𝓝 L) := by
  refine cauchySeq_tendsto_of_complete ?_
  rw [Metric.cauchySeq_iff]
  intro η hη
  have h5 : (0:ℝ) < η / 5 := by positivity
  obtain ⟨w, c, hw, hu⟩ := h (η / 5) h5
  have hc := (tendsto_iff_norm_sub_tendsto_zero.mp hw).eventually_lt_const h5
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hu.and hc)
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [dist_eq_norm]
  obtain ⟨m₁, m₂⟩ := hN m hm
  obtain ⟨n₁, n₂⟩ := hN n hn
  have e : u m - u n = ((u m - w m) + (w m - c)) - ((w n - c) + (u n - w n)) := by ring
  have b₁ := norm_sub_le ((u m - w m) + (w m - c)) ((w n - c) + (u n - w n))
  have b₂ := norm_add_le (u m - w m) (w m - c)
  have b₃ := norm_add_le (w n - c) (u n - w n)
  rw [e]
  linarith

/-- Characteristic functions and their transforms against a bounded factor
pass through approximation in probability, keeping the product form. -/
theorem mesh_char_approx (D : SamplerData d) (X : ∀ n, Noise D n → ℝ)
    (hm : ∀ n, Measurable (X n)) (Y : ∀ n, Noise D n → ℂ) (hy : ∀ n, Measurable (Y n))
    (by' : ∀ n ω, ‖Y n ω‖ ≤ 1) (v : ℂ) (hv : ‖v‖ ≤ 1) (t : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ Z : ∀ n, Noise D n → ℝ, (∀ n, Measurable (Z n)) ∧
      (∀ᶠ n in atTop, (runLaw D n).real {ω | ε ≤ |X n ω - Z n ω|} ≤ ε) ∧
      ∃ c : ℂ, Tendsto (fun n => ∫ ω, meshPhase t (Z n ω) ∂runLaw D n) atTop (𝓝 c) ∧
        Tendsto (fun n => ∫ ω, meshPhase t (Z n ω) * Y n ω ∂runLaw D n) atTop (𝓝 (c * v))) :
    ∃ c : ℂ, Tendsto (fun n => ∫ ω, meshPhase t (X n ω) ∂runLaw D n) atTop (𝓝 c) ∧
      Tendsto (fun n => ∫ ω, meshPhase t (X n ω) * Y n ω ∂runLaw D n) atTop (𝓝 (c * v)) := by
  have hK : 0 < |t| + 2 := by positivity
  have hab : ∀ δ : ℝ, 0 < δ → ∃ c : ℂ,
      (∃ w : ℕ → ℂ, Tendsto w atTop (𝓝 c) ∧ ∀ᶠ n in atTop,
        ‖(∫ ω, meshPhase t (X n ω) ∂runLaw D n) - w n‖ ≤ δ) ∧
      (∃ w : ℕ → ℂ, Tendsto w atTop (𝓝 (c * v)) ∧ ∀ᶠ n in atTop,
        ‖(∫ ω, meshPhase t (X n ω) * Y n ω ∂runLaw D n) - w n‖ ≤ δ) := by
    intro δ hδ
    have hε : 0 < δ / (|t| + 2) := div_pos hδ hK
    have e : |t| * (δ / (|t| + 2)) + 2 * (δ / (|t| + 2)) = δ := by field_simp
    obtain ⟨Z, hz, hp, c, hc, hcv⟩ := h _ hε
    refine ⟨c, ⟨_, hc, hp.mono fun n hn => ?_⟩, ⟨_, hcv, hp.mono fun n hn => ?_⟩⟩
    · have key := meshPhase_integral_sub_le (hm n) (hz n) (W := fun _ => 1)
        measurable_const (by simp) t hε hn
      rw [e] at key
      simpa using key
    · have key := meshPhase_integral_sub_le (hm n) (hz n) (hy n) (by' n) t hε hn
      rwa [e] at key
  obtain ⟨c₀, hc₀⟩ := mesh_limit_of_approx
    (u := fun n => ∫ ω, meshPhase t (X n ω) ∂runLaw D n) fun δ hδ => by
      obtain ⟨c, ⟨w, hw, hu⟩, -⟩ := hab δ hδ
      exact ⟨w, c, hw, hu⟩
  obtain ⟨e₀, he₀⟩ := mesh_limit_of_approx
    (u := fun n => ∫ ω, meshPhase t (X n ω) * Y n ω ∂runLaw D n) fun δ hδ => by
      obtain ⟨c, -, ⟨w, hw, hu⟩⟩ := hab δ hδ
      exact ⟨w, c * v, hw, hu⟩
  refine ⟨c₀, hc₀, ?_⟩
  have hprod : e₀ = c₀ * v := by
    refine eq_of_forall_dist_le fun δ hδ => ?_
    obtain ⟨c, ⟨w, hw, hu⟩, ⟨w', hw', hu'⟩⟩ := hab (δ / 2) (by positivity)
    have h₁ : ‖c₀ - c‖ ≤ δ / 2 := le_of_tendsto (hc₀.sub hw).norm hu
    have h₂ : ‖e₀ - c * v‖ ≤ δ / 2 := le_of_tendsto (he₀.sub hw').norm hu'
    rw [dist_eq_norm]
    have e : e₀ - c₀ * v = (e₀ - c * v) - (c₀ - c) * v := by ring
    have b₁ := norm_sub_le (e₀ - c * v) ((c₀ - c) * v)
    have b₂ : ‖(c₀ - c) * v‖ ≤ δ / 2 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hv).trans h₁
    rw [e]
    linarith
  rwa [hprod] at he₀

end ParticleReview.Shrinking
