module

public import ParticleMenuCutLaw
public import ParticleAdaptiveMarkedLaw

/-! # Completed marked totals under general walk selection

The joint polygon of the full record, moving record and moving unit
cut gives the scalar approximation. The live residual is needed only
under the time integral, so bounded Borel marks suffice. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace ParticleReview.AdaptiveRule

variable {d : ℕ} {M : Model d} {H t B : ℝ} {f : Point d → ℝ} {P : Type}
    (S : AdaptiveRule M) (W : WalkFamily M P) (E : S.Envelope H) (hsel : S.Selects W H)
include E hsel

/-- G5.55 with exact widths, uniformly through the final cell. -/
theorem menu_marked_approx (hH : 0 ≤ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) :
    ∃ R, RowL2 M R ∧ ∀ n ω (s : ClockInterval H),
      |S.markedFluctuation n ω s f - borelTotalMap M hH f hf hb
        (S.recordCutPolygonPath (borelTotalTests hf hb) H n ω) s| ≤ R n ω := by
  have hint := S.integrated_liveResidual_rowL2 W E hsel hH hf hb
  let G := borelTotalTests hf hb
  let P := fun n ω => S.recordCutPolygonPath G H n ω
  let R := fun n ω => pathSup H (S.recordCutValue G n ω - S.recordCutPolygon G H n ω)
  have hR : RowL2 M R := (S.menu_recordCut_polygon_error W E hsel hH G).2
  have hB : RowL2 M (fun n _ => 2 * B / Real.sqrt (population n)) := by
    refine ⟨fun _ => memLp_const _, ?_⟩
    have hN : Tendsto population atTop atTop := by
      unfold population
      exact tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
    have hlim := (Tendsto.const_div_atTop (Real.tendsto_sqrt_atTop.comp hN) (2*B)).abs
    rw [abs_zero] at hlim
    apply hlim.congr
    intro n
    simp [lpNorm_const', Measure.real, abs_div, abs_mul]
  refine ⟨_,(hB.add (hR.const_mul (1+H*(2+B)))).add hint, fun n ω s => ?_⟩
  have he (i : Fin 3) (u : ClockInterval H) :
      |S.recordCutValue G n ω u i - P n ω u i| ≤ R n ω :=
    (norm_le_pi_norm (S.recordCutValue G n ω u - S.recordCutPolygonPath G H n ω u) i).trans
      (S.recordCut_error_le G hH n ω u)
  exact S.borelTotalMap_error hH n ω hf hb (P n ω) (he 0) (he 1) (he 2) s

/-- The variance uses the common source law and the evaluation time,
independently of which consistent observation index is used. -/
theorem menu_marked_clt (hH : 0 ≤ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ B)
    {Γ : ℝ → (Point d → ℝ) → ℝ → (Point d → ℝ) → ℝ}
    {Q : ProbabilityMeasure (LimitPaths H (Fin 3))}
    (hQ : MenuCutEvaluations M (borelTotalTests hf hb) Γ Q) (h₂ : MemLp id 2 Q.toMeasure)
    (hclt : TendstoInDistribution (S.recordCutPolygonPath (borelTotalTests hf hb) H)
      atTop id (runLaw M.toSamplerData) Q.toMeasure)
    (ht : t ∈ Ico 0 H) (K : ∀ n, Noise M.toSamplerData n → ℕ) (hK : ∀ n, Measurable (K n))
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(K n ω : ℝ) / population n - t|}) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (S.markedTotal n ω (K n ω) f - ∫ x, f x ∂M.prior)) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 (variance (borelTotalAt M hH hf hb ⟨t, ht.1, ht.2.le⟩) Q.toMeasure).toNNReal) := by
  obtain ⟨R, hR, he⟩ := S.menu_marked_approx W E hsel hH hf hb
  let G := borelTotalTests hf hb
  let D := borelTotalAt M hH hf hb ⟨t, ht.1, ht.2.le⟩
  have hy := S.marked_random_time hf ht K hK hc Q (borelTotalMap M hH f hf hb)
    (S.recordCutPolygonPath G H) hclt (S.measurable_recordCutPolygonPath G H) R hR he
  refine ⟨hy.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert! hy.tendsto using 2
  have hg : Q.toMeasure.map (fun w => borelTotalMap M hH f hf hb w ⟨t, ht.1, ht.2.le⟩) =
      gaussianReal 0 (variance D Q.toMeasure).toNNReal := hQ.linear h₂ D
  simp [hg, D]

end ParticleReview.AdaptiveRule
