module

public import ParticleBandLayerRandom
public import ParticleBandJoint
public import ParticleBandMomentMax
import ParticleBandMomentTransfer
import StoppingMeasurability
import ConditionalBirth

/-! # Quadratic mean at the observed maximum

The offset is measured from the maximum after the last replacement.
The zero offset counts the full fraction tied there on each stream.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- A measurable offset can depend on the whole stream. -/
theorem bandLayer_random_measurable (δ t : ℕ → ℝ) (n : ℕ)
    {R : Noise M.toSamplerData n → ℝ} (hR : Measurable R) :
    Measurable (fun ω => bandLayer M δ t n ω (R ω)) := by
  have hm := measurable_from_prod_countable_left
    (f := fun p : Noise M.toSamplerData n × ℕ => live M.toSamplerData n p.1 p.2)
    (measurable_live M.toSamplerData n)
  have hl := hm.comp (measurable_id.prodMk (measurable_stopIndex M.toSamplerData n (δ n)))
  have ha := (hR.mul_const (bandWidth n (t n))).const_add (r (t n))
  unfold bandLayer liveMean rankMark cutTest
  refine Measurable.const_mul (Measurable.const_sub (Measurable.div_const ?_ _) _) _
  exact Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (measurableSet_lt (M.measurable_mass.comp
      ((measurable_pi_apply i).comp hl)) ha) measurable_const measurable_const

variable {x : Point d} (hx : M.V x = 0)
variable (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
  (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
  (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))

include hx hδ hd hbig ht

/-- On the original row, the scaled fraction at the observed maximum
plus D widths converges in quadratic mean to the positive part of −D. -/
theorem gaussian_band_edge_moments (D : ℝ) :
    Tendsto (fun n => ∫ ω, (bandLayer M δ t n ω (bandMax M δ t n ω + D) -
      max 0 (-D)) ^ 2 ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  let P := runLaw M.toSamplerData
  let R := fun n ω => bandMax M δ t n ω + D
  let X := fun n ω => bandLayer M δ t n ω (R n ω) - max 0 (-D)
  have hQ : CubicTail P (fun n ω => |bandMax M δ t n ω|) :=
    band_max_tail M hδ hd hbig ht
  have hc : CubicTail P (fun _ _ => |D|) :=
    CubicTail.of_bound ((abs_nonneg D).trans_lt (lt_add_one _))
      (Eventually.of_forall fun _ _ => (lt_add_one _).le)
  have hR : CubicTail P (fun n ω => |R n ω|) :=
    (hQ.add hc).mono (Eventually.of_forall fun _ _ => abs_add_le ..)
  have hp : |max 0 (-D)| ≤ |D| := by
    rw [abs_of_nonneg (le_max_left ..)]
    exact max_le (abs_nonneg _) (neg_le_abs _)
  have hX : CubicTail P (fun n ω => |X n ω|) :=
    ((band_layer_random_tail M hδ hd hbig ht hR).add hc).mono
      (Eventually.of_forall fun _ _ => (abs_sub ..).trans (add_le_add le_rfl hp))
  obtain ⟨_,_,h⟩ := hX
  refine band_second_zero (P := P) (X := X) (fun n =>
    (bandLayer_random_measurable M δ t n ((bandMax_measurable M δ t n).add_const D)).sub_const _)
    ?_ ?_ h
  · intro ε he
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_)
      (gaussian_band_edge M hx hδ hd hbig ht |D| ε he)
    exact fun ω hω => ⟨D,abs_le.mp le_rfl,hω⟩
  · intro n
    refine ⟨sqrt (population n * r (t n)) + |D|,fun ω => ?_⟩
    have hr := bandLayer_range M δ t n ω (R n ω)
    exact (abs_sub ..).trans (add_le_add ((abs_of_nonneg hr.1).le.trans hr.2) hp)

/-- In particular the scaled fraction tied at the post-replacement
maximum has vanishing second moment. -/
theorem gaussian_band_ties_second :
    Tendsto (fun n => ∫ ω, (sqrt (population n * r (t n)) *
      (1 - liveMean M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n))
        (rankMark M (currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)))))) ^ 2
        ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  simpa only [bandLayer,bandMax,add_zero,neg_zero,max_self,sub_zero,
    div_mul_cancel₀ _ (bandWidth_pos _ _).ne',add_sub_cancel] using
    gaussian_band_edge_moments M hx hδ hd hbig ht 0

end ParticleReview.Shrinking
