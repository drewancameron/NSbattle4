module

public import ParticleMixPrior
public import ParticleAdaptiveCutoff
import RecordCutSupBounds

/-! # Mixture weights evaluated at the current strict cut

The next victim has the maximum live rank, including when several labels
tie. The cutoff moment bound holds before establishing tracking, so the
rule may use its own current rank to choose a continuous branch probability.
The comparison clock evaluates that same function at exp (−s). -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview
open Menu
variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]

namespace Pool

/-- The rank used for deletion and for testing each fresh proposal. -/
def cut (z : E → ℝ) {n : ℕ} (X : Label n → E) (o : OrderCode n) : ℝ :=
  z (X (victimRank z X o))

theorem measurable_cut {z : E → ℝ} (hz : Measurable z) (n : ℕ) :
    Measurable (fun p : (Label n → E) × OrderCode n => cut z p.1 p.2) :=
  hz.comp ((measurable_from_prod_countable_left
    (f := fun q : (Label n → E) × Label n => q.1 q.2) measurable_pi_apply).comp
      (measurable_fst.prodMk (measurable_victimRank hz n)))

def fit (z : E → ℝ) (hz : Measurable z) (g : ℝ → Mix.Weight) (hg : Continuous g) :
    Selector E Mix.Weight where
  c _ _ X o := g (cut z X o)
  measurable n _ := hg.measurable.comp (measurable_cut hz n)

def value (g : ℝ → Mix.Weight) (s : ℝ) : Mix.Weight := g (Real.exp (-s))

end Pool

namespace AdaptiveRule

/-- A fixed error in the next deletion rank has probability smaller than
every inverse population power, even at the initial deletion. -/
theorem currentMass_rate (A : AdaptiveRule M) {J : Type} (W : WalkFamily M J)
    {s : ℝ} (U : A.Envelope s) (hU : A.Selects W s) (hs : 0 ≤ s)
    {ε : ℝ} (hε : 0 < ε) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (runLaw M.toSamplerData n).real
      {ω | ε ≤ |A.currentMass n ω (completed n s) - r s|}) atTop (𝓝 0) := by
  let q := 2*(p+1)
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨B,_,hB⟩ := A.scaledCurrentCutoff_moments_order W U hU q hq hs
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (hN.const_div_atTop (B^q / ε^q))
    (fun n => mul_nonneg (by unfold population; positivity) measureReal_nonneg) ?_
  intro n
  have hp : 0 < population n := by unfold population; positivity
  let X := A.scaledCurrentCutoffSup n s
  let b := Real.sqrt (population n) * ε
  have hb : 0 ≤ b := by unfold b; positivity
  have hcut := A.le_scaledCurrentCutoffSup n (H := s) (t := s)
  have hX (ω) : 0 ≤ X ω :=
    (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)).trans (hcut ω ⟨hs,le_rfl⟩)
  obtain ⟨hi,hint⟩ := integral_nonneg_pow_bound hq hX (hB n).1 (hB n).2.1
  have htail := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω =>
    pow_nonneg (hX ω) q) hi (b^q)
  have hbound : b^q * (runLaw M.toSamplerData n).real
      {ω | ε ≤ |A.currentMass n ω (completed n s) - r s|} ≤ B^q := by
    refine le_trans ?_ (htail.trans hint)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hb _)
    refine measureReal_mono ?_
    intro ω hω
    exact pow_le_pow_left₀ hb ((mul_le_mul_of_nonneg_left hω
      (Real.sqrt_nonneg _)).trans (hcut ω ⟨hs,le_rfl⟩)) q
  have he : b^q = population n ^ p * population n * ε^q := by
    unfold b
    rw [mul_pow]
    congr 1
    rw [show q = 2*(p+1) from rfl,pow_mul,Real.sq_sqrt hp.le,pow_succ]
  rw [le_div_iff₀ hp,le_div_iff₀ (pow_pos hε q)]
  rw [he] at hbound
  exact le_trans (le_of_eq (by ring)) hbound

end AdaptiveRule

namespace Menu.Lift
variable {π : Measure E} {z L : E → ℝ} {K : Bool → Fin M.T → Kernel E E}
    (D : Lift M π z K) [MeasurableEq E]

theorem mix_cut_lln (C : Selector E Mix.Weight) {s : ℝ} (hs : 0 ≤ s)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => targetLaw M π n {ζ |
      ε ≤ |Pool.cut z (D.mixed.targetLive C n ζ (completed n s))
        (ζ.2 (completed n s)).1 - r s|}) atTop (𝓝 0) := by
  obtain ⟨U,hU⟩ := D.mix_inputs C s
  have h : Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(D.mixed.rule C).currentMass n ω (completed n s) - r s|}) atTop (𝓝 0) := by
    simpa [ofReal_measureReal] using ENNReal.tendsto_ofReal
      ((D.mixed.rule C).currentMass_rate D.mixFamily U hU hs hε 0)
  refine D.mixed.transfer_prob C ?_ ?_ h
  · intro n
    let k := completed n s
    have hm : Measurable (fun ζ : TargetNoise M E n =>
        Pool.cut z (D.mixed.targetLive C n ζ k) (ζ.2 k).1) :=
      (Pool.measurable_cut D.measurable_rank n).comp
        ((D.mixed.measurable_targetLive C n k).prodMk ((measurable_pi_apply k).comp measurable_snd).fst)
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp (hm.sub_const _))
  · intro n ω ha
    let k := completed n s
    change ε ≤ |Pool.cut z (D.mixed.targetLive C n (D.mixed.inputs n ω) k)
      (ω.2 k).1 - r s| ↔ ε ≤ |(D.mixed.rule C).currentMass n ω k - r s|
    rw [Pool.cut,ha.victim k,ha.rank,← (D.mixed.rule C).mass_deleted_succ n ω k]
    rfl

theorem cut_tracksWeight {g : ℝ → Mix.Weight} (hg : Continuous g) :
    D.TracksWeight (Pool.fit z D.measurable_rank g hg) (Pool.value g) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp
    ((continuous_subtype_val.comp hg).continuousAt (x := r s)) ε hε
  let C := Pool.fit z D.measurable_rank g hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (D.mix_cut_lln C (le_of_lt hs) δ hδ) (fun _ => bot_le) ?_
  intro n
  apply measure_mono
  intro ζ hζ
  contrapose! hζ
  simp only [mem_ofPred_eq,not_le,← Real.dist_eq] at *
  exact hd hζ

variable {D} [IsProbabilityMeasure π]

theorem MixInference.compare_cut (h : D.MixInference L) {g : ℝ → Mix.Weight} (hg : Continuous g) :
    D.MixComparison L (Pool.fit z D.measurable_rank g hg) (Pool.value g) := by
  have hi : Continuous (Pool.value g) := hg.comp (Real.continuous_exp.comp continuous_id.neg)
  exact ⟨hi,D.cut_tracksWeight hg,D.clock_tracksWeight hi,h.continuous hi⟩

end Menu.Lift
end ParticleReview
