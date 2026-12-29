module

public import ParticleRawJointDefs
public import ParticleRawStop
import ParticleFamilyTransfer
import InitialObservationCLT
import StoppingPath

/-! # Uncapped stopped evidence from a uniform continuous approximation

Evaluate the approximation at the random hit time projected onto [0,H].
The reported error differs by at most the uniform envelope if the hit is
in the horizon. Consistency makes the remaining event negligible. The
evidence centre is constant so the evaluation needs no time derivative.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace ParticleReview
variable {d m l : ℕ} (M : Model d) (F : Tests M m l) (A : AdaptiveRule M) {κ H δ tδ : ℝ}

/-- Transfer to the first strict, uncapped evidence report at any fixed
crossing inside the observation window, under the original row laws. -/
theorem raw_stopped_evidence_clt (ht : tδ ∈ Ioo 0 H)
    (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(A.hitIndex n ω δ : ℝ) / population n - tδ|}) atTop (𝓝 0))
    (ν : ProbabilityMeasure (LimitPaths H (Coord m l))) (hg : RawGaussianLaw M κ F H ν)
    (X : (n : ℕ) → Noise M.toSamplerData n → LimitPaths H (Coord m l))
    (hX : TendstoInDistribution X atTop id (runLaw M.toSamplerData) ν.toMeasure)
    (hmX : ∀ n, Measurable (X n)) (E : (n : ℕ) → Noise M.toSamplerData n → ℝ)
    (hE : RowL2 M E)
    (hclose : ∀ n ω (t : ClockInterval H),
      ‖A.scaled F n ω t .evidence - X n ω t .evidence‖ ≤ E n ω) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (A.totalAtIndex n ω (A.hitIndex n ω δ) - M.evidence))
      atTop id (runLaw M.toSamplerData)
        (gaussianReal 0 (rawJointCov M κ F tδ .evidence tδ .evidence).toNNReal) := by
  let T := fun n ω => (A.hitIndex n ω δ : ℝ) / population n
  let Y := fun n ω => Real.sqrt (population n) * (A.totalAtIndex n ω (A.hitIndex n ω δ) - M.evidence)
  have hmY (n) : Measurable (Y n) :=
    ((A.measurable_stoppedTotal n δ).sub_const _).const_mul _
  have hmT (n) : Measurable (T n) := A.measurable_hitTime n δ
  have hH := ht.1.le.trans ht.2.le
  let u : ClockInterval H := ⟨tδ,ht.1.le,ht.2.le⟩
  let g (p : LimitPaths H (Coord m l) × ℝ) : ℝ := p.1 (projIcc 0 H hH p.2) .evidence
  have hgc : Continuous g := (continuous_apply _).comp
    (continuous_eval.comp (continuous_fst.prodMk ((continuous_projIcc (h := hH)).comp continuous_snd)))
  have hev : TendstoInDistribution (fun n ω => g (X n ω, T n ω)) atTop
      (fun w => w u .evidence) (runLaw M.toSamplerData) ν.toMeasure := by
    apply (continuous_comp_slutsky_rows hgc hX hmT hc).congr (fun _ => EventuallyEq.rfl)
    exact ae_of_all _ fun w => congrArg (fun z => w z .evidence) (projIcc_of_mem hH u.2)
  have hy : TendstoInDistribution Y atTop (fun w => w u .evidence)
      (runLaw M.toSamplerData) ν.toMeasure := by
    apply tendstoInDistribution_of_row_perturbation hev hmY
      (fun n => hgc.measurable.comp ((hmX n).prodMk (hmT n)))
    intro ε hε
    have he := hE.prob ε hε
    have hb := (hc (H-tδ) (sub_pos.mpr ht.2)).add he
    rw [add_zero] at hb
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ => bot_le)
    intro n
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro ω hω
    by_cases h : H - tδ ≤ |T n ω - tδ|
    · exact .inl h
    right
    have hs : T n ω ≤ H := by linarith [(le_abs_self (T n ω - tδ)).trans_lt (not_le.mp h)]
    let s : ClockInterval H := ⟨T n ω,div_nonneg (Nat.cast_nonneg _) (by unfold population; positivity),hs⟩
    have hY : Y n ω = A.scaled F n ω s .evidence := by
      simp only [Y,AdaptiveRule.scaled,AdaptiveRule.observe,centre,s,T,completed_grid]
    have hZ : g (X n ω,T n ω) = X n ω s .evidence :=
      congrArg (fun z => X n ω z .evidence) (projIcc_of_mem hH s.2)
    change ε ≤ ‖Y n ω - g (X n ω,T n ω)‖ at hω
    rw [hY,hZ] at hω
    exact hω.trans ((hclose n ω s).trans (le_abs_self _))
  have hgauss : ν.toMeasure.map (fun w => w u .evidence) =
      gaussianReal 0 (rawJointCov M κ F tδ .evidence tδ .evidence).toNNReal := by
    simpa using (hg.2 1 (fun _ => u) (fun _ => .evidence) (fun _ => 1)).2
  refine ⟨hy.forall_aemeasurable, aemeasurable_id, ?_⟩
  convert! hy.tendsto using 2
  simp [hgauss]

end ParticleReview
