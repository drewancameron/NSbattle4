module

public import ParticleAdaptiveMarked
public import ParticleAdaptiveMarkedMap
public import ParticleReports
import ParticleFamilyTransfer
import InitialObservationCLT
import StoppingPath

/-! # Adaptive marked totals at a consistent random index

The path approximation is evaluated at the projected observation time.
On the event that the index lies in the observation window the projection
does nothing. The completed total has a constant centre, including at zero. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Filter Topology
namespace ParticleReview.AdaptiveRule

variable {d : ℕ} {M : Model d} (A : AdaptiveRule M) {f : Point d → ℝ} {t H : ℝ}

theorem measurable_markedTotal_index (hf : Measurable f)
    (K : ∀ n, Noise M.toSamplerData n → ℕ) (hK : ∀ n, Measurable (K n)) (n : ℕ) :
    Measurable (fun ω => A.markedTotal n ω (K n ω) f) := by
  have h : Measurable (fun p : Noise M.toSamplerData n × ℕ => A.markedTotal n p.1 p.2 f) :=
    measurable_from_prod_countable_left (fun k => A.measurable_markedTotal n k hf)
  exact h.comp (measurable_id.prodMk (hK n))

/-- Transfer a three-coordinate path limit to a marked total at any
measurable index whose rescaled time converges in probability to a point
of [0,H). The index may depend on the entire row and need not be capped. -/
theorem marked_random_time (hf : Measurable f) (ht : t ∈ Ico 0 H)
    (K : ∀ n, Noise M.toSamplerData n → ℕ) (hK : ∀ n, Measurable (K n))
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(K n ω : ℝ) / population n - t|}) atTop (𝓝 0))
    (Q : ProbabilityMeasure (LimitPaths H (Fin 3)))
    (D : LimitPaths H (Fin 3) →L[ℝ] C(ClockInterval H, ℝ))
    (X : ∀ n, Noise M.toSamplerData n → LimitPaths H (Fin 3))
    (hX : TendstoInDistribution X atTop id (runLaw M.toSamplerData) Q.toMeasure)
    (hmX : ∀ n, Measurable (X n)) (E : ∀ n, Noise M.toSamplerData n → ℝ)
    (hE : RowL2 M E)
    (hclose : ∀ n ω (s : ClockInterval H),
      |A.markedFluctuation n ω s f - D (X n ω) s| ≤ E n ω) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (A.markedTotal n ω (K n ω) f - ∫ x, f x ∂M.prior)) atTop
      (fun w => D w ⟨t, ht.1, ht.2.le⟩) (runLaw M.toSamplerData) Q.toMeasure := by
  let T := fun n ω => (K n ω : ℝ) / population n
  let Y := fun n ω => Real.sqrt (population n) *
    (A.markedTotal n ω (K n ω) f - ∫ x, f x ∂M.prior)
  have hmY (n) : Measurable (Y n) :=
    ((A.measurable_markedTotal_index hf K hK n).sub_const _).const_mul _
  have hmT (n) : Measurable (T n) :=
    ((measurable_of_countable (fun k : ℕ => (k : ℝ))).comp (hK n)).div_const _
  have hH := ht.1.trans ht.2.le
  let u : ClockInterval H := ⟨t, ht.1, ht.2.le⟩
  let g (p : LimitPaths H (Fin 3) × ℝ) : ℝ := D p.1 (projIcc 0 H hH p.2)
  have hgc : Continuous g := continuous_eval.comp ((D.continuous.comp continuous_fst).prodMk
    ((continuous_projIcc (h := hH)).comp continuous_snd))
  have hev : TendstoInDistribution (fun n ω => g (X n ω, T n ω)) atTop
      (fun w => D w u) (runLaw M.toSamplerData) Q.toMeasure := by
    apply (continuous_comp_slutsky_rows hgc hX hmT hc).congr (fun _ => EventuallyEq.rfl)
    exact ae_of_all _ fun w => congrArg (D w) (projIcc_of_mem hH u.2)
  apply tendstoInDistribution_of_row_perturbation hev hmY
    (fun n => hgc.measurable.comp ((hmX n).prodMk (hmT n)))
  intro ε hε
  have hb := (hc (H - t) (sub_pos.mpr ht.2)).add (hE.prob ε hε)
  rw [add_zero] at hb
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le)
  intro n
  refine le_trans (measure_mono ?_) (measure_union_le _ _)
  intro ω hω
  by_cases h : H - t ≤ |T n ω - t|
  · exact .inl h
  right
  have hs : T n ω ≤ H := by linarith [(le_abs_self (T n ω - t)).trans_lt (not_le.mp h)]
  let s : ClockInterval H :=
    ⟨T n ω, div_nonneg (Nat.cast_nonneg _) (by unfold population; positivity), hs⟩
  have hY : Y n ω = A.markedFluctuation n ω s f := by
    simp only [Y, markedFluctuation, s, T, completed_grid]
  have hZ : g (X n ω, T n ω) = D (X n ω) s :=
    congrArg (D (X n ω)) (projIcc_of_mem hH s.2)
  change ε ≤ ‖Y n ω - g (X n ω, T n ω)‖ at hω
  rw [hY, hZ, Real.norm_eq_abs] at hω
  exact hω.trans ((hclose n ω s).trans (le_abs_self _))

end ParticleReview.AdaptiveRule
