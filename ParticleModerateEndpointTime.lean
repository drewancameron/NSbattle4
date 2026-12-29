module

public import ParticleModerateEndpointGap
public import ParticleLateStopSharp
import all ParticleLateStopSlow
import ParticleLateCriticalRegion

/-! # Time tightness retaining the tolerance dependence

The normalized physical remainder is tight on the root-population scale
by the total bound and the one-event bracket. The smaller scale for
the live-mean correction also controls the full log time discrepancy. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Real NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- Factor the weighted scale into a population power and a factor
depending on the product of the population and the tolerance. -/
theorem endpoint_factor (n : ℕ) (a p : ℝ) :
    (max a (1 / population n))^(1/2-p) * sqrt (population n) =
      (max (population n * a) 1)^(1/2-p) * (population n)^p := by
  have hn : 0 < population n := by unfold population; positivity
  have hpos : 0 < max a (1 / population n) := lt_max_of_lt_right (by positivity)
  have he : max (population n * a) 1 = population n * max a (1 / population n) := by
    rw [mul_max_of_nonneg _ _ hn.le,mul_div_cancel₀ _ hn.ne']
  rw [he,Real.mul_rpow hn.le hpos.le,mul_comm ((population n)^(1/2-p)),
    mul_assoc,← Real.rpow_add hn,sub_add_cancel,sqrt_eq_rpow]

theorem endpoint_floor (n : ℕ) (a : ℝ) {p : ℝ} (hp : p ≤ 1/2) :
    (population n)^p ≤ (max a (1 / population n))^(1/2-p) * sqrt (population n) := by
  rw [endpoint_factor]
  exact le_mul_of_one_le_left (by unfold population; positivity)
    (one_le_rpow (le_max_right _ _) (sub_nonneg.mpr hp))

private theorem endpoint_remainder (hδ : ∀ n, 0 < δ n) {η : ℝ} (hη : 0 < η) :
    ∃ L : ℝ, 0 < L ∧ ∀ n, (runLaw M.toSamplerData n).real {ω |
      L ≤ sqrt (population n) * |normalizedRemainder M δ n ω - M.evidence|} ≤ η := by
  obtain ⟨C,hC,hcap⟩ := gaussian_allTotal_index M (EvidenceBounds.likelihood M).meas
    (fun x => (abs_of_pos (M.likelihood_pos x)).trans_le (M.likelihood_le_one x))
  let L := C / η
  have hl : 0 < L := by unfold L; positivity
  refine ⟨L+1,by positivity,?_⟩
  intro n
  let K := fun ω => stopIndex M.toSamplerData n ω (δ n)
  let T := fun ω => total M.toSamplerData n ω (K ω)
  have hp : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu : sqrt (population n) * (1 / population n) ≤ 1 := by
    rw [mul_one_div,div_le_one (zero_lt_one.trans_le hp)]
    exact sqrt_le_self_iff.mpr (Or.inr hp)
  have he := Small.cap_exception (hcap n K) hl
  rw [show C / L = η by unfold L; field_simp] at he
  refine (measureReal_mono ?_).trans he
  intro ω hω
  have hg : gridTotal (.gaussian M) M.likelihood n ω (K ω) = T ω :=
    RefreshSchedule.gaussian_total M n ω (K ω)
  simp only [mem_ofPred_eq,hg,abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hω ⊢
  change L ≤ sqrt (population n) * |T ω - M.evidence|
  have ha := (abs_sub_le (normalizedRemainder M δ n ω) (T ω) M.evidence).trans
    (add_le_add (normalizedRemainder_gap M hδ n ω) le_rfl)
  linarith only [mul_le_mul_of_nonneg_left ha (sqrt_nonneg (population n)),hω,hu]

theorem shrinking_time_endpoint_of_bound (hs : EndpointSmallCut M)
    {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2) (hdim : p ≤ peakExponent M)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      B ≤ (max (δ n) (1 / population n))^(1/2-p) * sqrt (population n) *
        |t n - firstHitTime M (δ n) n ω|} ≤ η := by
  obtain ⟨L,hL,hl⟩ := endpoint_remainder M hδ (half_pos hη)
  obtain ⟨D,hD,hg⟩ := shrinking_fluid_endpoint_of_bound M hs hp hp' hdim
    hδ hd ht (half_pos hη)
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  let B := 2 * (D + L) / M.evidence
  have hB : 0 < B := by unfold B; positivity
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine ⟨B,hB,?_⟩
  filter_upwards [hg,hd.eventually_lt_const one_pos,
    ((tendsto_rpow_atTop hp).comp hN).eventually (eventually_ge_atTop B)]
    with n hgap hsmall hlarge
  let s := (max (δ n) (1 / population n))^(1/2-p) * sqrt (population n)
  have hs' : B ≤ s := le_trans hlarge (endpoint_floor n (δ n) hp')
  have hroot : s ≤ sqrt (population n) := by
    have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
    refine mul_le_of_le_one_left (sqrt_nonneg _) (rpow_le_one
      ((hδ n).le.trans (le_max_left _ _)) (max_le hsmall.le ?_) (sub_nonneg.mpr hp'))
    exact (div_le_one (zero_lt_one.trans_le hn)).mpr hn
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hgap (hl n)).trans_eq (add_halves η)))
  intro ω hω
  let X := normalizedRemainder M δ n ω
  let Y := fluidRemainder M δ t n ω
  by_contra hbad
  have hx : s * |X - M.evidence| < L :=
    (mul_le_mul_of_nonneg_right hroot (abs_nonneg _)).trans_lt
      (lt_of_not_ge fun h => hbad (Or.inr h))
  have hxy : s * |X - Y| < D := lt_of_not_ge fun h => hbad (Or.inl h)
  have hy : s * |Y - M.evidence| < D + L := by
    have hh := mul_le_mul_of_nonneg_left (abs_sub_le Y X M.evidence) (hB.le.trans hs')
    rw [abs_sub_comm Y X,mul_add] at hh
    exact hh.trans_lt (add_lt_add hxy hx)
  have hm : 0 < fluidLiveMean M (t n) M.likelihood :=
    div_pos (remainderCentre_pos M (ht n).1.le) (exp_pos _)
  have hlog := scaled_log hz ((one_le_div hB).mpr hs') zero_lt_one
    (x := Y) (by
      rw [min_self,one_mul,div_mul_eq_mul_div,div_lt_iff₀ hB]
      exact hy.trans_eq (by unfold B; field_simp))
  rw [show Y = fluidRemainder M δ t n ω from rfl,fluidRemainder,
    log_weight_time M hδ ht n ω hm,div_self hm.ne',Real.log_one,add_zero,
    div_mul_eq_mul_div,div_lt_iff₀ hB,one_mul] at hlog
  exact hlog.not_ge hω

end ParticleReview.Shrinking
