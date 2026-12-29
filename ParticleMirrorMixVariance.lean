module

public import ParticleMirrorMixResponse

/-! # Stability of strict sub-Poisson variance under prior redraws

Fix the level before choosing the redraw probability. The covariance
bound includes the initial sample and all innovations. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set Real Filter
open scoped Topology
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {ε b : ℝ}
    (hT : M.T = 1) (hr : S.Reversible)

include hT

theorem redrawMix_scaleVar (hε : ε ∈ Ioo (0:ℝ) 1) {s : ℝ} (hs : s ∈ Icc 0 b) :
    |scaleVar (fun _ => redrawMix S hε) b s - scaleVar (fun _ => S) b s| ≤
      4 * ε * b * exp (2*b) := by
  let A := redrawMix S hε
  let W (P : RefreshSchedule M) := scaleResponse (fun _ => P) s b
  let μ := scaleLaw M s
  have : IsProbabilityMeasure μ := scaleLaw_probability M hs.1
  have hi (P) : Integrable (fun x => W P x * W P x) μ := by
    have h := scaleResponse_bb _ (scaleMeasurable_const P) hs.2
    exact scaleIntegrable (h.mul h)
  rw [scaleVar,scaleVar,sub_sub_sub_cancel_right,← integral_scaleLaw,← integral_scaleLaw,
    ← integral_sub (hi A) (hi S)]
  have hdiff (x) : ‖W A x * W A x - W S x * W S x‖ ≤ 4 * ε * b * exp (2*b) := by
    have hu : b-s ≤ b := sub_le_self _ hs.1
    have hw (P) : |W P x| ≤ exp b :=
      (abs_scaleResponse_le _ hs.2 x).trans (exp_le_exp.mpr hu)
    have hp := hε.1
    have hb := hs.1.trans hs.2
    have he : |W A x - W S x| ≤ 2*ε*b*exp b := by
      apply (redrawMix_response S hε hT hs.2 x).trans
      gcongr
    rw [Real.norm_eq_abs,← sq,← sq,sq_sub_sq,abs_mul]
    exact (mul_le_mul ((abs_add_le _ _).trans (add_le_add (hw A) (hw S))) he
      (abs_nonneg _) (by positivity)).trans_eq (by rw [two_mul b,exp_add]; ring)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := μ)
      (f := fun x => W A x * W A x - W S x * W S x) (ae_of_all _ hdiff)

include hr

theorem redrawMix_variance (hε : ε ∈ Ioo (0:ℝ) 1) (hb : 0 ≤ b) :
    let f := cutTest M (r b) (fun _ => 1)
    |refreshXiCov M (redrawMix S hε).moves b f b f - refreshXiCov M S.moves b f b f| ≤
      4 * ε * b * (1+b) * exp (2*b) := by
  intro f
  let A := redrawMix S hε
  have ha := redrawMix_reversible S hε hr
  rw [clockCovariance_eq _ ha hb,clockCovariance_eq _ hr hb,
    scaleClockVariance,scaleClockVariance,scaleVariance,scaleVariance,add_sub_add_comm]
  have hi := (scaleVar_integrals _ (scaleMeasurable_const A) (fun _ => ha) hb).1
  have hj := (scaleVar_integrals _ (scaleMeasurable_const S) (fun _ => hr) hb).1
  rw [← integral_sub hi hj]
  have h := norm_setIntegral_le_of_norm_le_const
    (f := fun s => scaleVar (fun _ => A) b s - scaleVar (fun _ => S) b s)
    (C := 4 * ε * b * exp (2*b)) (measure_Ioo_lt_top : volume (Ioo (0:ℝ) b) < ⊤)
    (fun s hs => redrawMix_scaleVar S hT hε ⟨hs.1.le,hs.2.le⟩)
  rw [Real.norm_eq_abs,Real.volume_real_Ioo,sub_zero,max_eq_left hb] at h
  exact (abs_add_le _ _).trans ((add_le_add (redrawMix_scaleVar S hT hε ⟨le_rfl,hb⟩) h).trans_eq
    (by ring))

/-- For each fixed level with a strict variance gap, every sufficiently
small positive redraw probability preserves that gap and supplies a
minorization uniform in all earlier times. -/
theorem redrawMix_below (hb : 0 < b)
    (h : let f := cutTest M (r b) (fun _ => 1)
         0 < refreshXiCov M S.moves b f b f ∧ refreshXiCov M S.moves b f b f < b) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ hε : ε ∈ Ioo (0:ℝ) 1,
      let A := redrawMix S hε
      let f := cutTest M (r b) (fun _ => 1)
      A.Reversible ∧ (∀ s ∈ Icc 0 b, ∀ R ∈ A.moves, ScaleMinorizes M s R (ε * r b)) ∧
      0 < refreshXiCov M A.moves b f b f ∧ refreshXiCov M A.moves b f b f < b := by
  let f := cutTest M (r b) (fun _ => 1)
  let V (P : RefreshSchedule M) := refreshXiCov M P.moves b f b f
  let D := fun e : ℝ => 4 * e * b * (1+b) * exp (2*b)
  have hd : Tendsto D (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous D := by unfold D; fun_prop
    simpa [D] using hc.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  change 0 < V S ∧ V S < b at h
  filter_upwards [self_mem_nhdsWithin,show Iio (1:ℝ) ∈ 𝓝[>] 0 from
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    hd.eventually_lt_const h.1,hd.eventually_lt_const (sub_pos.mpr h.2)] with ε he he' h₁ h₂
  have hε : ε ∈ Ioo (0:ℝ) 1 := ⟨he,he'⟩
  have ht : |V (redrawMix S hε) - V S| ≤ D ε := redrawMix_variance S hT hr hε hb.le
  refine ⟨hε,redrawMix_reversible S hε hr,fun _ hs => redrawMix_minorizes S hε hs,?_⟩
  change 0 < V (redrawMix S hε) ∧ V (redrawMix S hε) < b
  constructor <;> linarith [(abs_le.mp ht).1,(abs_le.mp ht).2]

end ParticleReview
