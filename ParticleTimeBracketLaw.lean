module

public import ParticleTimeBracketDefs
public import ParticleMeshIdentification
import InitialObservationCLT

/-! # Fixed-grid convergence at the actual remaining weight

Use the deterministic mesh index throughout. At each fixed refinement
the actual denominator may be replaced by the limiting mass uniformly
in the stream. The cube moments needed are only those of that refinement.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Filter Set Topology

namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ} (M : Model d) {x : Point d} {p u : ℝ}

theorem rowGrid_measurable (p u : ℝ) (j n : ℕ) : Measurable (rowGrid M p u j n) := by
  unfold rowGrid meshGrid
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have h := measurable_meshTotal M (meshLevel p (meshWidth j) i) n (meshIndex u n)
  exact (measurable_const.sub (measurable_const.min (h.div_const _))).const_mul _

/-- For a fixed grid the error from replacing the actual denominator
is eventually small on every stream. -/
theorem rowGrid_close (p : ℝ) (hu : 0 < u) (j : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ω, |rowGrid M p u j n ω -
      meshGridValue M p (meshWidth j) (meshSize j) u n ω| < ε := by
  let v (n : ℕ) := population n * remainingWeight n (meshIndex u n)
  have hv (n : ℕ) : 0 < v n := mul_pos (by unfold population; positivity) (Real.exp_pos _)
  have hl : Tendsto (fun n => (meshSize j : ℝ) * (meshWidth j * (2 * |v n - u| / u)))
      atTop (𝓝 0) := by
    have h := ((((meshIndex_weight hu).sub_const u).abs.const_mul 2).div_const u).const_mul
      (meshWidth j)
    simpa only [sub_self,abs_zero,mul_zero,zero_div] using h.const_mul (meshSize j : ℝ)
  filter_upwards [hl.eventually_lt_const he] with n hn ω
  let Y := fun a => meshTotal M a n ω (meshIndex u n)
  exact (meshGrid_close hu (hv n) (meshWidth_pos j).le (le_refl |v n - u|)
    (p := p) (m := meshSize j) (X := Y) (Y := Y)
    (fun a => meshTotal_nonneg M a n ω (meshIndex u n))
    (fun _ _ => by rw [sub_self,abs_zero]; exact abs_nonneg _)).trans_lt hn

/-- One cube measure with the specified moments at j suffices for
weak convergence of the physical grid at that refinement. -/
theorem rowGrid_weak (M : Model d) {x : Point d} {p u : ℝ}
    (hx : M.V x = 0) (hp : 0 < p) (hu : 0 < u) {j : ℕ}
    {ν : ProbabilityMeasure (Fin (meshSize j) → Icc (0:ℝ) 1)}
    (hν : MeshGridMoments M x p (meshWidth j) ν) :
    TendstoInDistribution (rowGrid M p u j) atTop (meshCubeGrid p (meshWidth j) (meshSize j) u)
      (runLaw M.toSamplerData) (ν : Measure _) := by
  have hm := meshGridValue_measurable M p (meshWidth j) (meshSize j) hu
  have hg := meshCubeGrid_continuous p (meshWidth j) (meshSize j) u
  have hw : TendstoInDistribution (meshGridValue M p (meshWidth j) (meshSize j) u)
      atTop (meshCubeGrid p (meshWidth j) (meshSize j) u) (runLaw M.toSamplerData)
      (ν : Measure _) := by
    refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℂ
      (fun n => (hm n).aemeasurable) hg.measurable.aemeasurable).mpr fun f => ?_
    simp_rw [meshGridValue_eq M p (meshWidth j) (meshSize j) hu]
    exact meshGridMoments_integral M hx hp (meshWidth_pos j) u hν
      (f ∘ meshCubeGrid p (meshWidth j) (meshSize j) u) (f.continuous.comp hg)
  apply tendstoInDistribution_of_row_perturbation hw (rowGrid_measurable M p u j) hm
  intro ε he
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [rowGrid_close M p hu j ε he] with n hn
  simp only [Real.norm_eq_abs,not_le.mpr (hn _),Set.ofPred_false,measure_empty]

end ParticleReview.Shrinking.TimeClosure
