module

public import ParticleTimeUniformTail

/-! # Small threshold shifts of the rank tails

Shifting the threshold by twice the mesh width changes the upper tail of the
rank law by an arbitrarily small amount. The bound holds for every real
threshold and every mass in a compact subset of the positive half line.
Translation is weakly continuous, the rank law has no atoms and it depends
weakly continuously on the mass.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Set Topology
namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ}

/-- The law of a real draw translated by a constant. -/
def translate (Q : ProbabilityMeasure ℝ) (c : ℝ) : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.map Q fun x : ℝ => x + c

/-- Translates by a vanishing sequence converge weakly to the original law. -/
theorem translate_weak (Q : ProbabilityMeasure ℝ) {h : ℕ → ℝ}
    (hh : Tendsto h atTop (𝓝 0)) :
    Tendsto (fun j => translate Q (h j)) atTop (𝓝 Q) := by
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f => ?_
  have hmap (j : ℕ) : ∫ z, f z ∂(translate Q (h j) : Measure ℝ) =
      ∫ x, f (x + h j) ∂(Q : Measure ℝ) := by
    change ∫ z, f z ∂((Q : Measure ℝ).map fun x : ℝ => x + h j) = _
    exact integral_map (measurable_add_const (h j)).aemeasurable
      f.continuous.aestronglyMeasurable
  simp only [hmap]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    (fun j => (f.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable)
    (integrable_const _) (fun j => Eventually.of_forall fun x => f.norm_coe_le_norm _)
    (Eventually.of_forall fun x => ?_)
  have hx : Tendsto (fun j => x + h j) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add hh
  exact (f.continuous.tendsto x).comp hx

/-- At a single atomless law, vanishing threshold shifts change all upper
tails by a uniformly small amount. -/
theorem tail_shift_fixed (Q : ProbabilityMeasure ℝ)
    (hQ : NullSingletonClass (Q : Measure ℝ)) {h : ℕ → ℝ}
    (hh : Tendsto h atTop (𝓝 0)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ y : ℝ,
      |(Q : Measure ℝ).real (Ioi (y - h j)) - (Q : Measure ℝ).real (Ioi y)| < ε := by
  filter_upwards [uniform_tail_weak (translate_weak Q hh) hQ ε he] with j hj y
  have hy := hj y
  change |((Q : Measure ℝ).map fun x : ℝ => x + h j).real (Ioi y) -
    (Q : Measure ℝ).real (Ioi y)| < ε at hy
  have hpre : (fun x : ℝ => x + h j) ⁻¹' Ioi y = Ioi (y - h j) := by
    ext x
    simp only [mem_preimage, mem_Ioi]
    exact sub_lt_iff_lt_add.symm
  rw [Measure.real, Measure.map_apply (measurable_add_const (h j)) measurableSet_Ioi,
    hpre] at hy
  exact hy

/-- Shifting the threshold by twice the mesh width costs at most `ε` in the
rank tail, uniformly over compact sets of positive masses and all thresholds. -/
theorem rank_tail_shift (M : Model d) (hdim : 4*M.b ≤ (d:ℝ)) (K : Set (Ioi (0:ℝ)))
    (hK : IsCompact K) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ u ∈ K, ∀ y : ℝ,
      (rankLaw M u).real (Ioi (y - 2 * meshWidth j)) < (rankLaw M u).real (Ioi y) + ε := by
  let S (u : Ioi (0:ℝ)) (y : ℝ) := (rankLaw M u).real (Ioi y)
  have hna (u : Ioi (0:ℝ)) : NullSingletonClass (rankLaw M u) :=
    meshRankLaw_atomless M u.property (peakExponent_pos M) (timeFit_power_le M hdim)
  have hε : 0 < ε / 3 := by positivity
  have hw : Tendsto (fun j => 2 * meshWidth j) atTop (𝓝 0) := by
    simpa using meshWidth_tendsto.const_mul 2
  change ∀ᶠ j in atTop, ∀ u ∈ K, ∀ y, S u (y - 2 * meshWidth j) < S u y + ε
  refine eventually_on_compact hK fun u _ => ?_
  have hc : ∀ᶠ v in 𝓝 u, ∀ y, |S v y - S u y| < ε / 3 :=
    uniform_tail_weak ((meshRankLaw_continuous M (peakExponent_pos M)).tendsto u) (hna u) _ hε
  refine ⟨_, hc, ?_⟩
  have hs : ∀ᶠ j in atTop, ∀ y, |S u (y - 2 * meshWidth j) - S u y| < ε / 3 :=
    tail_shift_fixed (meshRankLaw M u.property (peakExponent_pos M)) (hna u) hw _ hε
  filter_upwards [hs] with j hj v hv y
  have h₁ := hv (y - 2 * meshWidth j)
  have h₂ := hv y
  have h₃ := hj y
  rw [abs_lt] at h₁ h₂ h₃
  linarith only [h₁.2, h₂.1, h₃.2]

end ParticleReview.Shrinking.TimeClosure
