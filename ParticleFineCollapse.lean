module

public import ParticleFineCutoff
public import ParticleFineMoment
public import ParticleFineOrdered

/-! # Collapse of empirical scaled rank moments onto the maximum

Every positive power gives a pathwise ordering between the empirical
moment and the corresponding power of the maximum. They have the same
weak limit, so their gap tends to zero in probability. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {x : Point d} {p : ℝ}

def fineMomentAtHit (δ : ℕ → ℝ) (p : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  fineMoment M (population n * occupancyScale n (δ n)) p n ω
    (stopIndex M.toSamplerData n ω (δ n))

theorem fineMomentAtHit_measurable (δ : ℕ → ℝ) (p : ℝ) (n : ℕ) :
    Measurable (fineMomentAtHit M δ p n) := by
  have h := (measurable_from_prod_countable_left
    (f := fun z : Noise M.toSamplerData n × ℕ => fineMoment M
      (population n * occupancyScale n (δ n)) p n z.1 z.2)
    (fineMoment_measurable M (population n * occupancyScale n (δ n)) p n)).comp
    (measurable_id.prodMk (measurable_stopIndex M.toSamplerData n (δ n)))
  exact h

theorem fineMomentAtHit_test (hp : 0 < p) (δ : ℕ → ℝ) {a : ℝ} (ha : 0 < a) :
    FineTest M δ a (fun n => {ω | fineMomentAtHit M δ p n ω < a^p}) := by
  constructor
  · intro s _ hs
    refine Eventually.of_forall fun n ω h => ?_
    have hq : fineMaximum M δ n ω < a :=
      ((lt_div_iff₀' (occupancyNorm_pos n _)).mp h).trans hs
    exact (fineMoment_le M (occupancyNorm_pos ..) hp n ω _).trans_lt
      (rpow_lt_rpow (fineMaximum_nonneg ..) hq hp)
  intro t ht
  obtain ⟨ε,he,h⟩ := fineMoment_lower M hp ha ht
  exact ⟨ε,he,Eventually.of_forall fun n ω hω => le_of_not_gt fun hs =>
    not_lt_of_ge (h (occupancyNorm_pos ..) n ω _ hs) hω⟩

theorem submesh_moment_joint (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0)) (hp : 0 < p) :
    TendstoInDistribution (fun n ω => (fineMomentAtHit M δ p n ω, sqrt (population n) *
      (normalizedRemainder M δ n ω - M.evidence))) atTop id (runLaw M.toSamplerData)
        (fineJointLaw M x 1 p) :=
  fine_joint_of_tests M hx hδ hr zero_lt_one hp (fineMomentAtHit_measurable M δ p)
    (fun n ω => fineMoment_nonneg M (occupancyNorm_pos ..).le p n ω _)
    (fun a ha => by simpa only [one_mul] using fineMomentAtHit_test M hp δ ha)

private theorem fine_fst {X Y : ∀ n, Noise M.toSamplerData n → ℝ}
    {ν ρ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (h : TendstoInDistribution (fun n ω => (X n ω,Y n ω)) atTop id
      (runLaw M.toSamplerData) (ν.prod ρ)) :
    TendstoInDistribution X atTop id (runLaw M.toSamplerData) ν := by
  have hx := h.continuous_comp continuous_fst
  refine ⟨hx.forall_aemeasurable,aemeasurable_id,?_⟩
  simpa only [Function.comp_def,id_eq,Measure.map_fst_prod,measure_univ,
    one_smul,Measure.map_id] using hx.tendsto

theorem submesh_cutoff_law (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0)) :
    TendstoInDistribution (fineMaximum M δ) atTop id (runLaw M.toSamplerData)
      (fineExponential (fineRate_pos M x) : Measure ℝ) :=
  fine_fst M (submesh_cutoff_joint M hx hδ hr)

/-- For every positive power, the gap between the maximum power and
the empirical moment vanishes in probability at the original strict hit. -/
theorem submesh_rank_collapse (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0)) (hp : 0 < p)
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |fineMaximum M δ n ω ^ p - fineMomentAtHit M δ p n ω|}) atTop (𝓝 0) := by
  have hj := submesh_moment_joint M hx hδ hr hp
  unfold fineJointLaw at hj
  have hm := fine_fst M hj
  have hq := (submesh_cutoff_law M hx hδ hr).continuous_comp
    (show Continuous (fun z : ℝ => z^p) from continuous_id'.rpow_const fun _ => Or.inr hp.le)
  have hy : TendstoInDistribution (fun n ω => fineMaximum M δ n ω ^ p) atTop id
      (runLaw M.toSamplerData) (finePowerLaw (fineRate_pos M x) 1 p) := by
    refine ⟨hq.forall_aemeasurable,aemeasurable_id,?_⟩
    simpa only [finePowerLaw,one_mul,Measure.map_id,Function.comp_def,id_eq] using hq.tendsto
  exact fine_ordered _ hm hy (fun n ω => fineMoment_le M (occupancyNorm_pos ..) hp n ω _) ε he

end ParticleReview.Shrinking
