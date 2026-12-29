module

public import ParticleHorizonTailGap
public import ParticlePayoffScalar
import all InitialPathCLT

/-! # Growing-horizon CLT for signed marks constant near the peak

The marks and a level beyond which they are constant are fixed. A finite
list may combine diverging horizons, first strict stops at arbitrarily
small positive tolerances, and infinite deletion sums. The covariance is
evaluated at any common fixed time strictly beyond the chosen level.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M) {f : Point d → ℝ}
  {b c B H : ℝ}

private theorem lateTotal_report_gap (hrev : S.Reversible) (hb : 0 ≤ b) (hH : b < H)
    (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hcut : ∀ x, M.mass x < r b → f x = c)
    {Y : ∀ n, Noise M.toSamplerData n → ℝ} (hy : LateTotal S H f Y)
    (p : ℕ) (hp : 0 < p) :
    let q := Report.total ⟨H,hb.trans hH.le,le_rfl⟩ f hf bf (H := H)
    let X := fun n ω => Real.sqrt (population n) * (Y n ω - target M q) - reportValue S q n ω
    (∀ n, MemLp (X n) p (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (X n) p (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  intro q X
  have he : X = fun n ω => Real.sqrt (population n) * (Y n ω - totalAt S H f n ω) := by
    funext n ω
    unfold X
    rw [reportValue_eq,← mul_sub,sub_sub_sub_cancel_right]
    rfl
  rw [he]
  exact lateTotal_gap S hrev hb hH hf bf.choose_spec hcut hy p hp

/-- Joint Gaussian law with all mixed moments, vanishing scaled biases
and the limiting actual scaled covariance. The observation rule may
differ between coordinates, even with the same mark. -/
theorem lateTotalJointCLT (hrev : S.Reversible) (hb : 0 ≤ b) (hH : b < H)
    (F : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (F i))
    (bf : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C)
    (hcut : ∀ i, ∃ c, ∀ x, M.mass x < r b → F i x = c)
    (V : ∀ n, Noise M.toSamplerData n → Fin a → ℝ)
    (hv : ∀ i, LateTotal S H (F i) (fun n ω => V n ω i)) :
    let K := generalDrivingCovMatrix M (fun _ : Fin a => (⟨H,hb.trans hH.le,le_rfl⟩ : ClockInterval H))
      (fun i => totalCurve S H (F i) 0) (fun i => totalCurve S H (F i))
    let m := fun i => ∫ x, F i x ∂M.prior
    let X := fun n ω i => Real.sqrt (population n) * (V n ω i - m i)
    let G := multivariateGaussian 0 K
    K.PosSemidef ∧
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (X n ω)) atTop id (runLaw M.toSamplerData) G ∧
    ReportMoments M X (fun z i => z i) G ∧ ReportScale M V m K := by
  let Q : Fin a → Report d H :=
    fun i => Report.total ⟨H,hb.trans hH.le,le_rfl⟩ (F i) (hf i) (bf i)
  have hgap i := lateTotal_report_gap S hrev hb hH (hf i) (bf i) (hcut i).choose_spec (hv i)
  refine jointCLT_of_rowL2 S hrev (hb.trans hH.le) Q V
    (fun n i => (((hv i).measurable n).sub_const _).const_mul _)
    (fun i => hgap i 2 (by decide)) ?_
  intro i p hp
  obtain ⟨hm,ht⟩ := hgap i p hp
  obtain ⟨D,hD⟩ := ht.bddAbove_range
  obtain ⟨E,hE⟩ := reportValue_moments S hrev (Q i) p hp
  refine ⟨D+E,?_⟩
  intro n X
  have he : X = (fun ω => X ω - reportValue S (Q i) n ω) + reportValue S (Q i) n :=
    funext fun _ => (sub_add_cancel _ _).symm
  rw [he]
  exact ⟨(hm n).add (hE n).1, (lpNorm_add_le (hm n) (by exact_mod_cast hp)).trans
    (add_le_add (hD (mem_range_self n)) (hE n).2)⟩

/-- Scalar specialization, with the covariance expressed by the same
response as the fixed-horizon total. The variance may be zero. -/
theorem lateTotal_clt (hrev : S.Reversible) (hb : 0 ≤ b) (hH : b < H)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hcut : ∀ x, M.mass x < r b → f x = c)
    {Y : ∀ n, Noise M.toSamplerData n → ℝ} (hy : LateTotal S H f Y) :
    0 ≤ scheduledTotalVariance S H f ∧
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (Y n ω - ∫ x, f x ∂M.prior)) atTop id (runLaw M.toSamplerData)
      (gaussianReal 0 (scheduledTotalVariance S H f).toNNReal) ∧
    Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ω, Y n ω ∂runLaw M.toSamplerData n) - ∫ x, f x ∂M.prior)) atTop (𝓝 0) ∧
    Tendsto (fun n => population n * variance (Y n) (runLaw M.toSamplerData n))
      atTop (𝓝 (scheduledTotalVariance S H f)) := by
  obtain ⟨hp,hd,_,hs⟩ := lateTotalJointCLT S hrev hb hH (fun _ : Fin 1 => f)
    (fun _ => hf) (fun _ => ⟨B,bf⟩) (fun _ => ⟨c,hcut⟩) (fun n ω _ => Y n ω) (fun _ => hy)
  let K := generalDrivingCovMatrix M (fun _ : Fin 1 => (⟨H,hb.trans hH.le,le_rfl⟩ : ClockInterval H))
    (fun _ => totalCurve S H f 0) (fun _ => totalCurve S H f)
  have he : 0 ≤ K 0 0 ∧ (multivariateGaussian 0 K).map (fun z => z 0) =
      gaussianReal 0 (K 0 0).toNNReal := by
    simpa only [Fin.sum_univ_one,one_mul] using
      gaussian_initial_linear_form hp (fun _ : Fin 1 => 0) (fun _ => 1)
  have hv := hd.continuous_comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  refine ⟨he.1,⟨hv.forall_aemeasurable,aemeasurable_id,?_⟩,hs.bias 0,?_⟩
  · convert! hv.tendsto using 2
    have hmap : (multivariateGaussian 0 K).map
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ∘ id) =
        gaussianReal 0 (scheduledTotalVariance S H f).toNNReal := he.2
    unfold K at hmap
    simp only [Measure.map_id,hmap]
  · refine (hs.covariance 0 0).congr fun n => ?_
    exact congrArg (population n * ·) (covariance_self (hy.measurable n).aemeasurable)

/-- The fixed-horizon limiting variance is exactly constant past the
boundary. The same infinite total determines both limits. -/
theorem scheduledTotalVariance_eq_of_cut (hrev : S.Reversible) (hb : 0 ≤ b) (hH : b < H)
    {T : ℝ} (hT : b < T) (hf : Measurable f) (bf : ∀ x, |f x| ≤ B)
    (hcut : ∀ x, M.mass x < r b → f x = c) :
    scheduledTotalVariance S H f = scheduledTotalVariance S T f :=
  tendsto_nhds_unique
    (lateTotal_clt S hrev hb hH hf bf hcut (lateTotal_infinite S hf bf)).2.2.2
    (lateTotal_clt S hrev hb hT hf bf hcut (lateTotal_infinite S hf bf)).2.2.2

end ParticleReview.Shrinking
