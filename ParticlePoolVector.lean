module

public import ParticlePoolTracking
public import ParticleGateTracking

/-! # Continuous vector parameters fitted at the current cut

The full vector is fixed at deletion before the parent draw. The
Lipschitz family bound controls the strict walk for every cut. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview
open Menu
variable {d a : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]

namespace Pool

def vectorFit (z : E → ℝ) (hz : Measurable z) (g : ℝ → Fin a → Mix.Weight) (hg : Continuous g) :
    Selector E (Fin a → Mix.Weight) where
  c _ _ X o := g (cut z X o)
  measurable n _ := hg.measurable.comp (measurable_cut hz n)

def vectorValue (g : ℝ → Fin a → Mix.Weight) (s : ℝ) : Fin a → Mix.Weight :=
  g (Real.exp (-s))

end Pool

namespace Menu.Lift
variable {π : Measure E} {z L : E → ℝ}
    {K : (Fin a → Mix.Weight) → Fin M.T → Kernel E E}
    (D : Lift M π z K) [D.Joint] [D.Stable] [A : D.LipschitzFamily] [MeasurableEq E]

theorem cut_tracksVector {g : ℝ → Fin a → Mix.Weight} (hg : Continuous g) :
    D.TracksVector (Pool.vectorFit z D.vector_measurable_rank g hg) (Pool.vectorValue g) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  intro ε hε
  have hs' := le_of_lt hs
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := r s)) ε hε
  let C := Pool.vectorFit z D.vector_measurable_rank g hg
  have h : Tendsto (fun n => runLaw M.toSamplerData n
      {ω | δ ≤ |(D.rule C).currentMass n ω (completed n s) - r s|}) atTop (𝓝 0) := by
    simpa [ofReal_measureReal] using ENNReal.tendsto_ofReal
      ((D.rule C).currentMass_rate A.W (A.envelope C s) (D.vector_selects C s) hs' hδ 0)
  simp_rw [← D.vector_prob_eq]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) ?_
  intro n
  apply measure_mono_ae
  filter_upwards [D.agreement_ae C n] with ω ha
  let k := completed n s
  change ε ≤ dist (C.c n k (D.encode ∘ (D.rule C).live n ω k) (ω.2 k).1) _ →
    δ ≤ |(D.rule C).currentMass n ω k - r s|
  rw [← ha.live k]
  change ε ≤ dist (g (Pool.cut z (D.targetLive C n (D.inputs n ω) k) (ω.2 k).1)) (g (r s)) → _
  rw [Pool.cut,ha.victim k,ha.rank,← (D.rule C).mass_deleted_succ n ω k,← Real.dist_eq]
  exact fun hε' => le_of_not_gt fun hδ' => hε'.not_gt (hd hδ')

variable {D} [IsProbabilityMeasure π]

theorem VectorInference.compare_cut (h : D.VectorInference L)
    {g : ℝ → Fin a → Mix.Weight} (hg : Continuous g) :
    D.VectorComparison L (Pool.vectorFit z D.vector_measurable_rank g hg) (Pool.vectorValue g) := by
  have hi : Continuous (Pool.vectorValue g) := hg.comp (Real.continuous_exp.comp continuous_id.neg)
  exact ⟨hi,D.cut_tracksVector hg,D.clock_tracksVector hi,h.continuous hi⟩

end Menu.Lift
end ParticleReview
