module

public import ParticleMixL2

/-! # Borel weight functions and a zero-trace fallback

The fitting map may be discontinuous away from the limiting feature
vector and even at an exceptional null set of times on that path.
The example uses a covariance without a ridge, returning equal probabilities
on a cloud with zero trace. A singular matrix with nonzero trace needs no
fallback. The theorem does not assert convergence of the next weight at a
discontinuity of the fit. ParticleMixSingular treats whole intervals
of zero population trace separately. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview
variable {d r : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} {x y z L : E → ℝ} {K : Bool → Fin M.T → Kernel E E}

namespace Mix
open Menu

def borelFit (z : E → ℝ) (hz : Measurable z) (f : Fin r → E → ℝ)
    (hf : ∀ j, Measurable (f j)) (g : (Fin r → ℝ) → Weight) (hg : Measurable g) :
    Selector E Weight where
  c _ _ X o := g fun j => physicalMean z (f j) X o
  measurable n _ := hg.comp (Measurable.of_eval fun j => measurable_physicalMean hz (hf j) n)

namespace Covariance
/-- Project to the interval to cover arbitrary vectors of raw moments.
Real division gives zero when the trace vanishes. -/
def raw (m : Fin 5 → ℝ) : Weight :=
  projIcc 0 1 zero_le_one (1/2 + cross m / trace m)

theorem measurable_raw : Measurable raw := by
  apply continuous_projIcc.measurable.comp
  unfold cross trace
  fun_prop

theorem continuousAt_raw {m : Fin 5 → ℝ} (ht : trace m ≠ 0) : ContinuousAt raw m := by
  have hc : Continuous cross := by unfold cross; fun_prop
  have hd : Continuous trace := by unfold trace; fun_prop
  exact continuous_projIcc.continuousAt.comp (continuousAt_const.add
    (hc.continuousAt.div hd.continuousAt ht))

theorem raw_zero {m : Fin 5 → ℝ} (ht : trace m = 0) : (raw m : ℝ) = 1/2 := by
  change max 0 (min 1 (1/2 + cross m / trace m)) = _
  rw [ht, div_zero, add_zero]
  norm_num

theorem raw_fit (hz : Measurable z) (hx : Measurable x) (hy : Measurable y)
    (n k : ℕ) (X : Label n → E) (o : OrderCode n) :
    ((borelFit z hz (features x y) (measurable_features hx hy) raw measurable_raw).c
      n k X o : ℝ) = 1/2 + physicalCov z x y X o /
        (physicalSpread z x X o + physicalSpread z y X o) := by
  let t := physicalSpread z x X o + physicalSpread z y X o
  let c := physicalCov z x y X o
  have h : 2 * |c| ≤ t := physicalCov_bound z x y X o
  have hb : |c / t| ≤ 1/2 := by
    rcases (show 0 ≤ t from le_trans (by positivity) h).eq_or_lt with he | hp
    · rw [← he,div_zero,abs_zero]
      norm_num
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    linarith
  change max 0 (min 1 (1/2 + c/t)) = 1/2 + c/t
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  rw [min_eq_right (by linarith : 1/2 + c/t ≤ 1),max_eq_right (by linarith)]

end Covariance
end Mix

namespace Menu.Lift
variable {D : Lift M π z K}

/-- The reference weight is continuous at almost every positive time. -/
structure BorelComparison [IsProbabilityMeasure π] (D : Lift M π z K)
    (L : E → ℝ) (C : Selector E Mix.Weight) (i : ℝ → Mix.Weight) : Prop where
  measurable : Measurable i
  regular : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ContinuousAt i s
  fitted : D.TracksWeight C i
  reference : D.TracksWeight (clock E i) i
  stopped : ∀ {δ : ℝ}, 0 < δ → ∃ t, D.MixStopped L i δ t

theorem clock_tracksWeight_ae (D : Lift M π z K) {i : ℝ → Mix.Weight}
    (hc : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ContinuousAt i s) :
    D.TracksWeight (clock E i) i := by
  filter_upwards [hc,ae_restrict_mem measurableSet_Ioi] with s hs hs'
  intro ε hε
  have ht := hs.tendsto.comp (grid_tendsto (le_of_lt hs'))
  apply tendsto_const_nhds.congr'
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
  change dist (i ((completed n s : ℝ) / population n)) (i s) < ε at hn
  rw [Subtype.dist_eq,Real.dist_eq] at hn
  simp [clock,hn.not_ge]

variable [IsProbabilityMeasure π] [MeasurableEq E]

theorem MixInference.compare_ae (h : D.MixInference L)
    {f : Fin r → E → ℝ} {g : (Fin r → ℝ) → Mix.Weight}
    (hf : ∀ j, Measurable (f j)) (bf : ∀ j, Integrable (f j) π) (hg : Measurable g)
    (hc : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ContinuousAt g (fun j => cutMean π z (f j) s)) :
    D.BorelComparison L (Mix.borelFit z D.measurable_rank f hf g hg) (Mix.value π z f g) := by
  have hu : Continuous (fun s j => cutMean π z (f j) s) :=
    continuous_pi fun j => D.continuous_cutMean_integrable (hf j) (bf j)
  have hm : Measurable (Mix.value π z f g) := hg.comp hu.measurable
  have ha : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ContinuousAt (Mix.value π z f g) s := by
    filter_upwards [hc] with s hs
    exact hs.comp hu.continuousAt
  have hr := D.clock_tracksWeight_ae ha
  refine ⟨hm,ha,?_,hr,h hm hr⟩
  let C := Mix.borelFit z D.measurable_rank f hf g hg
  filter_upwards [hc,ae_restrict_mem measurableSet_Ioi] with s hs hs'
  exact Mix.vector_lln_at (targetLaw M π)
    (fun n ζ j => physicalMean z (f j) (D.mixed.targetLive C n ζ (completed n s))
      (ζ.2 (completed n s)).1) _ g hs
    (fun j => D.mix_physicalMean_integrable C (le_of_lt hs') (hf j) (bf j))

end Menu.Lift
end ParticleReview
