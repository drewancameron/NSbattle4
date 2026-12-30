module

public import ParticleGatePrior
public import ParticleGateBall
public import ParticleGateSingular
public import ParticleMixRidge

/-! # A physical ellipsoid at the first zero trace

An independent proposal on the square is filtered by its two physical
coordinate displacements. Both fitting features are the same band
indicator. The reference changes the support of the proposal precisely
at the band crossing. The common report law includes that crossing,
without assuming convergence of the next fit there. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview.CurvedRidge
open Menu Mix.Covariance
variable {m : ℕ}

def ballBase (m : ℕ) (_ : Fin m) : Kernel (ℝ × ℝ) (ℝ × ℝ) := Kernel.const _ prior

def ballGate : Gate.FilterFamily (ℝ × ℝ) 3 :=
  Gate.ball (x := Prod.fst) (y := Prod.snd) measurable_fst measurable_snd

def ballFit : Selector (ℝ × ℝ) Gate.Shape :=
  Gate.rawFit _ (RandomRank.measurable_scoreRank prior measurable_score)
    measurable_feature measurable_feature

def ballClock : ℝ → Gate.Shape :=
  Gate.value prior (RandomRank.scoreRank prior score) (features feature feature) Gate.rawShape

/-- The increment over the identity is the projection onto the diagonal. -/
def diagonalShape : Gate.Shape :=
  ![Mix.midpoint,Mix.midpoint,⟨1,zero_le_one,le_rfl⟩]

theorem ballClock_eq {s : ℝ} (hs : 0 ≤ s) :
    ballClock s = if s < bandTime (1/8) then diagonalShape else Gate.identityShape := by
  split_ifs with ht
  · let v := spreadAt prior (RandomRank.scoreRank prior score) feature s
    have hv : 0 < v := rawSpread_pos hs ht
    have hd : (Gate.clip (v / (v + v)) : ℝ) = 1/2 := by
      rw [show v / (v + v) = 1/2 by field_simp; ring]
      norm_num [Gate.clip]
    funext i
    apply Subtype.ext
    fin_cases i
    · exact hd
    · exact hd
    · exact (rawClock_eq hs).trans (ite_eq_left ht)
  · exact Gate.rawShape_zero ((rawTrace_eq_zero_iff hs).mpr (le_of_not_gt ht))

/-- The same fitted and reference rules admit any prescribed band crossing. -/
theorem physical_raw_ball (hm : 0 < m) :
    ∃ D : Lift (Plateau.witness m hm) prior (RandomRank.scoreRank prior score)
        (Gate.base hm (ballBase m)),
      (D.gated ballGate).BorelVectorComparison score ballFit ballClock ∧
      ∀ w : ℝ, 0 < w → w < 1/2 → ∃ δ : ℝ, 0 < δ ∧
        (D.gated ballGate).VectorStopped score ballClock δ (bandTime w) := by
  have hr (j : Fin m) : (ballBase m j).IsReversible prior := by
    intro A B hA hB
    simp only [ballBase,Kernel.const_apply,setLIntegral_const,mul_comm]
  obtain ⟨D,hD⟩ := Gate.atomlessCLT prior measurable_score (fun p => (score_pos p).le)
    score_bound hm (ballBase m) (fun _ => by unfold ballBase; infer_instance) hr
  have h : (D.gated ballGate).BorelVectorComparison score ballFit ballClock :=
    Menu.Lift.VectorInference.compare_raw_shape (hD ballGate)
      measurable_feature measurable_feature feature_L2 feature_L2
  refine ⟨D,h,?_⟩
  intro w hw hu
  obtain ⟨δ,hδ,he⟩ := native_crossing D hw hu
  obtain ⟨_,hs⟩ := h.stopped hδ
  exact ⟨δ,hδ,hs.at_crossing (native_time_pos hw hu).le he⟩

/-- At every fixed positive delay, the fallback is exact for all later fits
except on an event smaller than every inverse population power. -/
theorem ball_identity_rate {hm : 0 < m}
    (D : Lift (Plateau.witness m hm) prior (RandomRank.scoreRank prior score)
      (Gate.base hm (ballBase m))) {s : ℝ} (hs : bandTime (1/8) < s) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (targetLaw (Plateau.witness m hm) prior n).real
      {ζ | ∃ k ≥ completed n s, (D.gated ballGate).nextVector ballFit n ζ k ≠
        Gate.identityShape}) atTop (𝓝 0) := by
  have ht : 0 ≤ bandTime (1/8) := (native_time_pos (by norm_num) (by norm_num)).le
  exact (D.gated ballGate).raw_shape_flat_rate measurable_feature measurable_feature
    feature_L2 feature_L2 ht ((rawTrace_eq_zero_iff ht).mpr le_rfl) hs p

def ballSeed : ℝ × ℝ := (7/8,3/4)

def ballTarget : Set (ℝ × ℝ) := Ioo (1/4) (3/8) ×ˢ Ioo (1/8) (3/16)

theorem ball_inside_band : ballSeed ∈ band (1/8) ∧ ballTarget ⊆ band (1/8) := by
  refine ⟨by norm_num [ballSeed,band],?_⟩
  rintro ⟨x,y⟩ ⟨⟨hx,hx'⟩,hy,hy'⟩
  change |y - x^2| < 1/8
  change 1/4 < x at hx
  change x < 3/8 at hx'
  change 1/8 < y at hy
  change y < 3/16 at hy'
  rw [abs_lt]
  constructor
  · nlinarith only [hy, mul_pos (sub_pos.mpr hx') (show 0 < 3/8+x by linarith only [hx])]
  · nlinarith only [hy',mul_pos (sub_pos.mpr hx) (show 0 < x+1/4 by linarith only [hx])]

theorem ballTarget_mass : prior ballTarget = ENNReal.ofReal (1/128) := by
  rw [prior,ballTarget,Measure.prod_prod,unitDraw,Measure.restrict_apply measurableSet_Ioo,
    Measure.restrict_apply measurableSet_Ioo,Ioo_inter_Ioo,Ioo_inter_Ioo,Real.volume_Ioo,
    Real.volume_Ioo]
  norm_num [← ENNReal.ofReal_mul]

private theorem ball_displacements {b : ℝ × ℝ} (hb : b ∈ ballTarget) :
    ballSeed.1 - b.1 ∈ Icc (1/2:ℝ) (5/8) ∧ ballSeed.2 - b.2 ∈ Icc (1/2:ℝ) (5/8) := by
  have hx : b.1 ∈ Ioo (1/4:ℝ) (3/8) := hb.1
  have hy : b.2 ∈ Ioo (1/8:ℝ) (3/16) := hb.2
  simp only [ballSeed,mem_Icc]
  constructor <;> constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]

private theorem ball_blocked {b : ℝ × ℝ} (hb : b ∈ ballTarget) :
    (ballGate.prob diagonalShape ballSeed b : ℝ) = 0 := by
  obtain ⟨hu,hv⟩ := ball_displacements hb
  let u := ballSeed.1 - b.1
  let v := ballSeed.2 - b.2
  change (Gate.ballChance diagonalShape u v : ℝ) = 0
  refine le_antisymm (le_of_not_gt ?_) (Gate.ballChance diagonalShape u v).2.1
  rw [Gate.ball_pos]
  change ¬ 2 * ((1 + 1/2) * u^2 + (1 + 1/2) * v^2 + 2 * (1 - 1/2) * u * v) -
    (u^2 + v^2) < 1
  have hu' : 1/2 ≤ u := hu.1
  have hv' : 1/2 ≤ v := hv.1
  nlinarith only [hu',hv',sq_nonneg (u-1/2),sq_nonneg (v-1/2),
    mul_nonneg (sub_nonneg.mpr hu') (sub_nonneg.mpr hv')]

private theorem ball_opened {b : ℝ × ℝ} (hb : b ∈ ballTarget) :
    1/80 ≤ (ballGate.prob Gate.identityShape ballSeed b : ℝ) := by
  obtain ⟨hu,hv⟩ := ball_displacements hb
  let u := ballSeed.1 - b.1
  let v := ballSeed.2 - b.2
  change 1/80 ≤ (Gate.ballChance Gate.identityShape u v : ℝ)
  simp only [Gate.ballChance, Gate.chance,Gate.identityShape_form]
  refine le_trans ?_ (le_max_right _ _)
  rw [le_sub_iff_add_le',← le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
  linarith only [pow_le_pow_left₀ (show 0 ≤ u by linarith only [show 1/2 ≤ u from hu.1])
    (show u ≤ 5/8 from hu.2) 2,pow_le_pow_left₀
    (show 0 ≤ v by linarith only [show 1/2 ≤ v from hv.1]) (show v ≤ 5/8 from hv.2) 2]

/-- A single attempted proposal into a fixed rectangle of the band
has zero probability before the crossing and positive probability from
the crossing onward. This concerns the reference clock at time s. -/
theorem ball_support_jump {hm : 0 < m}
    (D : Lift (Plateau.witness m hm) prior (RandomRank.scoreRank prior score)
      (Gate.base hm (ballBase m))) (j : Fin m) {s : ℝ} (hs : 0 ≤ s) :
    let Q := D.gateKernel ballGate (ballClock s) j
    (s < bandTime (1/8) → Q ballSeed ballTarget = 0) ∧
    (bandTime (1/8) ≤ s → ENNReal.ofReal (1/10240) ≤ Q ballSeed ballTarget) := by
  intro Q
  have hT : MeasurableSet ballTarget := measurableSet_Ioo.prod measurableSet_Ioo
  have hn : ballSeed ∉ ballTarget := by norm_num [ballTarget,ballSeed]
  have he : Q ballSeed ballTarget =
      ∫⁻ y in ballTarget, ENNReal.ofReal (ballGate.prob (ballClock s) ballSeed y : ℝ) ∂prior := by
    change Gate.kernel (Kernel.const (ℝ × ℝ) prior) (ballGate.prob (ballClock s))
      (ballGate.section_measurable (ballClock s)) ballSeed ballTarget = _
    rw [Gate.kernel_apply_set _ _ _ _ hT,indicator_of_notMem hn,add_zero,Kernel.const_apply]
  rw [he,ballClock_eq hs]
  constructor
  · intro ht
    rw [ite_eq_left ht]
    refine (lintegral_congr_ae ?_).trans (lintegral_zero)
    filter_upwards [ae_restrict_mem hT] with b hb
    rw [ball_blocked hb,ENNReal.ofReal_zero]
  · intro ht
    rw [ite_eq_right ht.not_gt]
    have hlo : ENNReal.ofReal (1/10240) =
        ∫⁻ _ in ballTarget, ENNReal.ofReal (1/80) ∂prior := by
      rw [setLIntegral_const,ballTarget_mass,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/80)]
      norm_num
    rw [hlo]
    exact lintegral_mono_ae ((ae_restrict_mem hT).mono fun _ hb =>
      ENNReal.ofReal_le_ofReal (ball_opened hb))

end ParticleReview.CurvedRidge
