module

public import ParticleLateStopSlow
public import ParticleLateStopCriterion
public import ParticleLateEdgeMass
import all ParticleLateStopMedian
import ParticlePlateauMedian
import InitialObservationCLT

/-! # Sharp polynomial accuracy of the physical stopping time

At tolerance exp(-4l)/N, a positive fraction of the live cloud stays
outside mass exp(-2l)/N with high probability for large fixed l.
This forces a time advance on the scale N^(-2b/d) with probability
bounded away from zero. Below dimension 4b the nondegenerate normal
limit gives the stronger obstruction on the root-population scale. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- A single sequence at the population scale excludes little-o at the
model exponent. The displayed event is one-sided. -/
theorem shrinking_time_power_margin :
    ∃ l : ℕ, let δ := fun n => r (log (population n) + 4*l)
      (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      ∀ t : ℕ → ℝ, (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) →
        ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
          (population n)^(peakExponent M) * (t n - firstHitTime M (δ n) n ω) ≤ c} ≤ 3/4 := by
  obtain ⟨a,A,ha,_,hh⟩ := edge_power_deficits M
  have hs : Tendsto (fun l : ℕ => exp (-(2 * peakExponent M * l))) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos two_pos (peakExponent_pos M)))
  obtain ⟨l,hl,hA⟩ := ((edge_mass M (1/8) (by norm_num)).and
    ((hs.const_mul A).eventually_lt_const (show A*0 < a/4 by rw [mul_zero]; positivity))).exists
  refine ⟨l,?_⟩
  intro δ
  have hp (n) : 0 < δ n := exp_pos _
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero.comp (edge_log_top (4*l))
  refine ⟨hp,hd,?_⟩
  intro t ht
  let e := a * exp (-(2 * peakExponent M * l))
  have he : 0 < e := mul_pos ha (exp_pos _)
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hcorr := half_of_gaussian_limit (shrinking_time_corrected_all M hp hd ht).1
    (toNNReal_pos.mpr (lateVariance_pos M))
  refine ⟨e/4,by positivity,?_⟩
  filter_upwards [hl,(hh l).1,(hh l).2 t ht,
    hcorr.eventually_lt_const (show (1:ℝ)/2 < 5/8 by norm_num)] with n hn hcloud hfluid hhalf
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hhalf.le).trans (by
      linarith only [exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg (α := ℝ) l))])))
  intro ω hω
  apply or_iff_not_imp_left.mpr
  intro hbad
  let R := (population n)^(peakExponent M)
  have hR : 0 < R := by unfold R population; positivity
  have hm : 0 < fluidLiveMean M (t n) M.likelihood :=
    div_pos (remainderCentre_pos M (ht n).1.le) (Real.exp_pos _)
  have hf : R * (1 - fluidLiveMean M (t n) M.likelihood) ≤ e/4 :=
    hfluid.trans ((mul_le_mul_of_nonneg_right hA.le (exp_pos _).le).trans_eq (by unfold e; ring))
  have hlog := stop_mean_log (stopMean_pos M δ n ω) hm hR he
    (le_of_not_gt fun h => hbad (hcloud ω h)) hf
  change R * (t n - firstHitTime M (δ n) n ω) ≤ e/4 at hω
  change sqrt (population n) * M.evidence * (t n - firstHitTime M (δ n) n ω +
    log (stopMean M δ n ω / fluidLiveMean M (t n) M.likelihood)) ≤ 0
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply nonpos_of_mul_nonpos_right _ hR
  linarith only [hlog,hω,he]

/-- Power accuracy holds for all shrinking sequences exactly below
the smaller of the central limit and likelihood exponents. -/
theorem shrinking_time_power_iff (β : ℝ) :
    (∀ {δ t : ℕ → ℝ}, (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
      (∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) →
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n {ω |
        ε ≤ (population n)^β * |t n - firstHitTime M (δ n) n ω|}) atTop (𝓝 0)) ↔
      β < min (1/2) (peakExponent M) := by
  have hmono {α β : ℝ} (h : α ≤ β) {δ t : ℕ → ℝ}
      (hβ : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n {ω |
        ε ≤ (population n)^β * |t n - firstHitTime M (δ n) n ω|}) atTop (𝓝 0))
      (ε : ℝ) (he : 0 < ε) :
      Tendsto (fun n => runLaw M.toSamplerData n {ω |
        ε ≤ (population n)^α * |t n - firstHitTime M (δ n) n ω|}) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hβ ε he) (fun _ => bot_le)
    intro n
    have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
    exact measure_mono fun _ hω => le_trans hω
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hN h) (abs_nonneg _))
  constructor
  · intro h
    obtain ⟨l,hδ,hd,hbad⟩ := shrinking_time_power_margin M
    let δ := fun n => r (log (population n) + 4*l)
    obtain ⟨_,t,ht,_⟩ := shrinkingEvidence_all M hδ hd
    have hβ := h hδ hd ht
    have hp : β < peakExponent M := by
      by_contra! hge
      obtain ⟨c,hc,hc'⟩ := hbad t ht
      have hu := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hmono hge hβ c hc)
      rw [ENNReal.toReal_zero] at hu
      obtain ⟨n,hn,hsmall⟩ := (hc'.and (hu.eventually_lt_const
        (show (0:ℝ) < 1/4 by norm_num))).exists
      have hsum := (measureReal_union_le _ _).trans_lt (add_lt_add_of_le_of_lt hn hsmall)
      have h1 : (1:ℝ) < _ := (probReal_univ (μ := runLaw M.toSamplerData n)).symm.le.trans_lt
        ((measureReal_mono ?_).trans_lt hsum)
      · linarith only [h1]
      · intro ω _
        apply or_iff_not_imp_left.mpr
        intro hn'
        let D := t n - firstHitTime M (δ n) n ω
        change ¬ (population n)^(peakExponent M) * D ≤ c at hn'
        exact (lt_of_not_ge hn').le.trans (mul_le_mul_of_nonneg_left
          (le_abs_self D) (by unfold population; positivity))
    refine lt_min ?_ hp
    by_contra! hge
    have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
    have hdim : (d:ℝ) < 4 * M.b := by
      have h' := (lt_div_iff₀ hd').mp (hge.trans_lt hp)
      linarith
    have hclt := shrinking_time_raw M hdim hδ hd ht
    have hh := tendstoInDistribution_of_row_perturbation hclt
      (Y := fun _ _ => (0:ℝ)) (fun _ => measurable_const)
      (fun n => ((measurable_firstHitTime M (δ n) n).const_sub _).const_mul _)
      (fun ε he => by
        simpa only [zero_sub,norm_neg,Real.norm_eq_abs,abs_mul,
          abs_of_nonneg (sqrt_nonneg _),← Real.sqrt_eq_rpow] using hmono hge hβ ε he)
    have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
    have hv := div_pos (lateVariance_pos M) (sq_pos_of_pos hz)
    have hhalf := half_of_gaussian_limit hh (toNNReal_pos.mpr hv)
    simp only [le_refl,Set.ofPred_true,probReal_univ] at hhalf
    have := tendsto_nhds_unique tendsto_const_nhds hhalf
    norm_num at this
  · intro hb δ t hδ hd ht
    obtain ⟨u,hu,hu'⟩ := exists_between (max_lt (lt_min (by norm_num : (0:ℝ) < 1/2)
      (peakExponent_pos M)) hb)
    exact hmono (lt_of_le_of_lt (le_max_right ..) hu).le (shrinking_time_power M
      (lt_of_le_of_lt (le_max_left ..) hu) (lt_min_iff.mp hu').1 (lt_min_iff.mp hu').2 hδ hd ht)

end ParticleReview.Shrinking
