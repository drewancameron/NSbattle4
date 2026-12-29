module

public import ParticleTimeTravelKernelGrowth
public import ParticleTimeTravelCountPoint
import all ParticleLateRareMinor
import EvidenceCompactQuadrature
import EvidenceCentre

/-! # Accepted improvements across a local likelihood strip

There are two possible losses from an improving proposal at a nearby
descendant. An increment can exceed the local radius or its landing
point can lie in the strip below the target. Both losses are charged
before making any subsequent attempt.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Metric NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x y z : Point d} {α s q R : ℝ}

/-- The density bound used for the local strip. -/
def timeTravelPeak : ℝ := M.toSamplerData.proposalDensityBound

theorem timeTravelPeak_pos : 0 < timeTravelPeak M :=
  (density_pos M.toSamplerData 0).trans_le (M.toSamplerData.proposalDensity_le 0)

theorem measurableSet_timeTravelStrip (x : Point d) (R s q : ℝ) :
    MeasurableSet (ball x (2*R) ∩ {w | s ≤ M.likelihood w ∧ M.likelihood w < q}) := by
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  exact measurableSet_ball.inter
    ((measurableSet_le measurable_const hL).inter (measurableSet_lt hL measurable_const))

private def travelLand (α q : ℝ) (y : Point d) : Set (Point d) :=
  {w | M.likelihood y < M.likelihood w ∧ w ∈ timeTravelH M α (M.T-1) ∧ q ≤ M.likelihood w}

private theorem travelLand_measurable : MeasurableSet (travelLand M α q y) := by
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  exact (measurableSet_lt measurable_const hL).inter
    ((measurableSet_timeTravelH M _ _).inter (measurableSet_le measurable_const hL))

private theorem travelLand_charge (hy : y ∈ timeTravelH M α M.T)
    (hs : s ≤ M.likelihood y) (hxy : ‖y-x‖ ≤ R)
    (ht : M.proposal.real {g | R ≤ ‖g‖} ≤ α/4) (q : ℝ) :
    α ≤ timeTravelAccept M y (travelLand M α q y) +
      timeTravelPeak M * timeTravelStrip M R x s q + α/4 := by
  let L := M.likelihood
  let A := {w | L y < L w ∧ w ∈ timeTravelH M α (M.T-1)}
  let B := ball x (2*R) ∩ {w | s ≤ L w ∧ L w < q}
  let C := {w | R ≤ ‖w-y‖}
  have hL : Measurable L := M.toSamplerData.likelihood_measurable
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const hL).inter (measurableSet_timeTravelH M _ _)
  have hB : MeasurableSet B := measurableSet_timeTravelStrip M x R s q
  have hC : MeasurableSet C := measurableSet_le measurable_const
    (measurable_id.sub measurable_const).norm
  have hC' : timeTravelAccept M y C ≤ α/4 :=
    (timeTravelAccept_le_proposal M y hC).trans (by simpa [C] using ht)
  have hB' : timeTravelAccept M y B ≤ timeTravelPeak M * timeTravelStrip M R x s q :=
    timeTravelAccept_le_volume M y hB (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)
  have hu : A ⊆ (travelLand M α q y ∪ B) ∪ C := by
    rintro w ⟨hl,hh⟩
    rcases le_or_gt R ‖w-y‖ with hw|hw
    · exact Or.inr hw
    rcases le_or_gt q (L w) with hq|hq
    · exact Or.inl (Or.inl ⟨hl,hh,hq⟩)
    refine Or.inl (Or.inr ⟨?_,hs.trans hl.le,hq⟩)
    rw [mem_ball,dist_eq_norm,two_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub w y x).trans_lt (add_lt_add_of_lt_of_le hw hxy)
  have hy' : y ∈ timeTravelH M α (M.T-1+1) := by rwa [Nat.sub_add_cancel M.T_pos]
  have hd := travelLand_measurable M (α := α) (q := q) (y := y)
  refine (timeTravelH_step M hy').trans ((timeTravelAccept_cover M y hA (hd.union hB) hC hu).trans ?_)
  exact add_le_add ((timeTravelAccept_cover M y (hd.union hB) hd hB Subset.rfl).trans
    (add_le_add le_rfl hB')) hC'

/-- The midpoint level exists with three times the needed local volume. -/
theorem time_travel_strip_lower (hx : x ∈ timeTravelH M α M.T)
    (hs : s ≤ M.likelihood x) (hR : 0 ≤ R)
    (ht : M.proposal.real {g | R ≤ ‖g‖} ≤ α/4) :
    3 * (α/(4*timeTravelPeak M)) ≤ timeTravelStrip M R x s 1 := by
  have hQ := timeTravelPeak_pos M
  have h0 : volume (travelLand M α 1 x) = 0 := measure_mono_null
    (fun w hw => le_antisymm (M.likelihood_le_one w) hw.2.2) (time_travel_level_null M 1)
  have hle := timeTravelAccept_le_volume M x (travelLand_measurable M) (h0 ▸ ENNReal.zero_ne_top :
    volume (travelLand M α 1 x) ≠ ⊤)
  rw [Measure.real,h0,ENNReal.toReal_zero,mul_zero] at hle
  have hh := travelLand_charge M hx hs (by simpa using hR : ‖x-x‖ ≤ R) ht 1
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith only [hh,hle]

/-- A nearby descendant in H_T can reach a prescribed level after the
actual T attempts, uniformly over deletion levels at or below its score. -/
theorem time_travel_kernel_strip (hα : 0 < α) (hy : y ∈ timeTravelH M α M.T)
    (hz : M.likelihood z ≤ M.likelihood y) (hs : s ≤ M.likelihood y) (hxy : ‖y-x‖ ≤ R)
    (ht : M.proposal.real {g | R ≤ ‖g‖} ≤ α/4)
    (hq : timeTravelStrip M R x s q ≤ α/(4*timeTravelPeak M)) :
    α^M.T / 2 ≤ replacementTest M (M.mass z)
      ({w | q ≤ M.likelihood w}.indicator (fun _ => 1)) y := by
  have hQ := timeTravelPeak_pos M
  have ha : α/2 ≤ timeTravelAccept M y (travelLand M α q y) := by
    linarith only [travelLand_charge M hy hs hxy ht q,
      (le_div_iff₀ (by positivity : 0 < 4*timeTravelPeak M)).mp hq]
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  refine le_trans ?_ (time_travel_kernel_start M hα.le (measurableSet_le measurable_const hL)
    (travelLand_measurable M (α := α) (q := q) (y := y)) (fun _ hw => hz.trans_lt hw.1)
    (fun _ hw => hw.2.1) (fun _ hw _ hw' => hw.2.2.trans hw') y)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ha (pow_nonneg hα.le (M.T-1)))
  rw [← mul_div_assoc,← pow_succ,Nat.sub_add_cancel M.T_pos]

end ParticleReview.Shrinking
