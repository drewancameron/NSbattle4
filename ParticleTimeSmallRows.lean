module

public import ParticleTimeSmallScale
public import ParticleFineCollapse
import StoppingPath

/-! # The live rank average when the table mass tends to zero

We use the original strict hit at tolerance u/(ZN). The identity relating
the two live averages holds term by term, including every tied label. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ} (M : Model d)

private theorem small_evidence_pos : 0 < M.evidence := by
  simpa only [one_mul] using meshMass_pos M one_pos

/-- Exact homogeneity at the first strict hit on every stream. -/
theorem small_rank_identity (p : ℝ) (δ : ℕ → ℝ) (n : ℕ) (u : Ioi (0:ℝ))
    (h : δ n = u.val / M.evidence / population n) (ω : Noise M.toSamplerData n) :
    fineMomentAtHit M δ p n ω =
      smallScale (u.val / M.evidence)^p * timeRankSample M p n u ω := by
  have hn : 0 < population n := by unfold population; positivity
  have hs : occupancyScale n (δ n) = smallScale (u.val / M.evidence) := by
    rw [occupancyScale,h,mul_div_cancel₀ _ hn.ne']
    rfl
  unfold fineMomentAtHit fineMoment timeRankSample meshMoment liveMean
  rw [hs,h,← mul_div_assoc,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (population n),mul_assoc,Real.mul_rpow (smallScale_pos _).le
    (mul_nonneg hn.le (show 0 ≤ M.mass _ from ENNReal.toReal_nonneg))]

private theorem small_ratio (u : ℕ → Ioi (0:ℝ)) (hz : Tendsto (fun n => (u n).val) atTop (𝓝 0))
    (p : ℝ) :
    Tendsto (fun n => (smallScale (u n).val / smallScale ((u n).val / M.evidence))^p)
      atTop (𝓝 1) := by
  have he := small_evidence_pos M
  have hv := hz.div_const M.evidence
  rw [zero_div] at hv
  have hr : Tendsto (fun n => (u n).val / ((u n).val / M.evidence)) atTop (𝓝 M.evidence) := by
    refine tendsto_const_nhds.congr fun n => ?_
    have hu : 0 < (u n).val := (u n).property
    field_simp
  have h := smallScale_ratio (fun n => (u n).property)
    (fun n => div_pos (u n).property he) hv he hr
  simpa only [Real.one_rpow] using h.rpow_const (p := p) (Or.inl one_ne_zero)

/-- In contrast to the stopping time, the scaled live rank moment always
retains the exponential-power contribution below the mesh. -/
theorem small_rank_rows {x : Point d} (hx : M.V x = 0) (u : ℕ → Ioi (0:ℝ))
    (hz : Tendsto (fun n => (u n).val) atTop (𝓝 0)) {p : ℝ} (hp : 0 < p) :
    TendstoInDistribution (fun n ω => smallScale (u n).val^p * timeRankSample M p n (u n) ω)
      atTop id (runLaw M.toSamplerData) (finePowerLaw (fineRate_pos M x) 1 p) := by
  let δ (n : ℕ) := (u n).val / M.evidence / population n
  have hn (n) : 0 < population n := by unfold population; positivity
  have hδ (n) : 0 < δ n :=
    div_pos (div_pos (u n).property (small_evidence_pos M)) (hn n)
  have hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0) := by
    have h := hz.div_const M.evidence
    rw [zero_div] at h
    exact h.congr fun n => (mul_div_cancel₀ _ (hn n).ne').symm
  have hf : TendstoInDistribution (fineMomentAtHit M δ p) atTop id (runLaw M.toSamplerData)
      (finePowerLaw (fineRate_pos M x) 1 p) := by
    have h := (submesh_moment_joint M hx hδ hr hp).continuous_comp continuous_fst
    refine ⟨h.forall_aemeasurable,aemeasurable_id,?_⟩
    simpa only [fineJointLaw,Function.comp_def,id_eq,Measure.map_fst_prod,measure_univ,
      one_smul,Measure.map_id] using h.tendsto
  let a (n : ℕ) := (smallScale (u n).val / smallScale ((u n).val / M.evidence))^p
  have ha (ε : ℝ) (he : 0 < ε) :
      Tendsto (fun n => runLaw M.toSamplerData n {_ω | ε ≤ |a n - 1|}) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Metric.tendsto_nhds.mp (small_ratio M u hz p) ε he] with n hh
    rw [Real.dist_eq] at hh
    simp [a,hh.not_ge]
  have h := continuous_comp_slutsky_rows (Y := fun n _ => a n)
    (g := fun z : ℝ × ℝ => z.2 * z.1) (by fun_prop) hf (fun _ => measurable_const) ha
  refine h.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun y => one_mul y)
  dsimp only [a]
  rw [small_rank_identity M p δ n (u n) rfl,Real.div_rpow (smallScale_pos _).le
    (smallScale_pos _).le,← mul_assoc,div_mul_cancel₀ _
      (Real.rpow_pos_of_pos (smallScale_pos _) p).ne']

end ParticleReview.Shrinking.TimeClosure
