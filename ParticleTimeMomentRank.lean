module

public import ParticleMeshLaw
public import ParticleTimeMomentPeak
public import ParticleTimeMomentScale
import CutoffDynamics
import PhysicalCutoffDrift

/-! # Actual moments of the rank contribution at the population mesh

At the first strict hit the average of positive powers of the rescaled
ranks is bounded by the same power of the rescaled maximum. For powers
up to one the cubic tail transfers with no loss. No lower tail condition
on the initial likelihood is needed for these moments.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {ρ p : ℝ}

private theorem meshMoment_le_maximum (hp : 0 < p) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) :
    |meshMoment M p n ω k| ≤ (population n * currentMass M n ω k)^p := by
  have hN : 0 < population n := by unfold population; positivity
  let f := fun x => (population n * M.mass x)^p
  have hb (i) : |f (live M.toSamplerData n ω k i)| ≤ (population n * currentMass M n ω k)^p := by
    have hh : 0 ≤ population n * M.mass (live M.toSamplerData n ω k i) :=
      mul_nonneg hN.le ENNReal.toReal_nonneg
    rw [abs_of_nonneg (Real.rpow_nonneg hh p)]
    exact Real.rpow_le_rpow hh (mul_le_mul_of_nonneg_left
      (mass_live_le_currentMass M n ω k i) hN.le) hp.le
  have hn : 0 < (n:ℝ)+2 := by positivity
  rw [meshMoment,liveMean,abs_div,abs_of_pos hn,div_le_iff₀ hn]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum fun i _ => hb i).trans_eq ?_)
  simp [Label,population,nsmul_eq_mul,mul_comm]

/-- The limiting mean, second moment and variance for the physical
post-replacement rank average, retaining all copies in the cloud. -/
theorem mesh_rank_moments (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) (hp : 0 < p) (hp1 : p ≤ 1) :
    TimeMoments (runLaw M.toSamplerData)
      (fun n ω => meshMoment M p n ω (stopIndex M.toSamplerData n ω (δ n)))
      (meshRankLaw M (meshMass_pos M hr) hp : Measure ℝ) id := by
  let X := fun n ω => meshMoment M p n ω (stopIndex M.toSamplerData n ω (δ n))
  have h : TendstoInDistribution X atTop id (runLaw M.toSamplerData)
      (meshRankLaw M (meshMass_pos M hr) hp : Measure ℝ) := by
    have ha := (mesh_hit_joint M hδ hr hρ hp).continuous_comp continuous_fst
    refine ⟨ha.forall_aemeasurable,aemeasurable_id,?_⟩
    simpa only [X,Function.comp_def,id_eq,Measure.map_fst_prod,measure_univ,
      one_smul,Measure.map_id] using ha.tendsto
  obtain ⟨C,_,ht⟩ := time_cutoff_tail M hδ (ρ+1) (hρ.eventually_le_const (lt_add_one ρ))
  refine time_moments_of_tail h (C := C) ?_
  filter_upwards [ht] with n hn
  intro y hy
  refine (measureReal_mono ?_).trans (hn y hy)
  intro ω hω
  by_contra hbad
  let k := stopIndex M.toSamplerData n ω (δ n)
  have hh : 0 ≤ population n * currentMass M n ω k :=
    mul_nonneg (by unfold population; positivity) (currentMass_bounds M n ω k).1
  exact ((meshMoment_le_maximum M hp n ω k).trans_lt
    ((Real.rpow_lt_rpow hh (lt_of_not_ge hbad) hp).trans_le
      (Real.rpow_le_self_of_one_le hy hp1))).not_ge hω

/-- Square integrability of the limiting rank law at the time projection. -/
theorem meshRankLaw_memLp (hr : 0 < ρ) (hp : 0 < p) (hp1 : p ≤ 1) :
    MemLp id 2 (meshRankLaw M (meshMass_pos M hr) hp : Measure ℝ) := by
  have hn (n) : 0 < population n := by unfold population; positivity
  exact (mesh_rank_moments M (δ := fun n => ρ / population n)
    (fun n => div_pos hr (hn n)) hr
    (tendsto_const_nhds.congr fun n => (mul_div_cancel₀ ρ (hn n).ne').symm) hp hp1).2.1

end ParticleReview.Shrinking
