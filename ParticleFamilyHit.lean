module

public import ParticleFamilyEstimate
public import ParticleFamilyUniform
public import ParticleFamilyTransfer
import SimplexL2

/-! # G2. Reading the family fit at the two observed clearance times

Both random evaluation times lie on the same row. Uniform comparison on
the deterministic square is followed by the modulus for the raw target.
At a missed hit the capped observations and their actual live means are used.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview

variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    {H b c C D : ℝ} {f g : Point d → ℝ}

private theorem measurable_at_hits (H b c : ℝ) (n : ℕ)
    {V : Noise M.toSamplerData n → ℝ → ℝ → ℝ}
    (hm : ∀ t u, Measurable (fun ω => V ω t u)) :
    Measurable (fun ω => V ω (hitTime S H b n ω) (hitTime S H c n ω)) := by
  let E (p : Noise M.toSamplerData n × ℕ × ℕ) :=
    V p.1 (p.2.1 / population n) (p.2.2 / population n)
  have hE : Measurable E := measurable_from_prod_countable_left
    (fun j => hm (j.1 / population n) (j.2 / population n))
  exact hE.comp (measurable_id.prodMk ((measurable_hit S H b n).prodMk (measurable_hit S H c n)))

theorem measurable_familyCovarianceFit_hit (H b c : ℝ)
    (hf : Measurable f) (hg : Measurable g) (n : ℕ) :
    Measurable (fun ω => familyCovarianceFit S n ω (hitTime S H b n ω) f (hitTime S H c n ω) g) :=
  measurable_at_hits S H b c n (V := fun ω t u => familyCovarianceFit S n ω t f u g)
    (fun t u => measurable_familyCovarianceFit S n t u hf hg)

private theorem of_square_dom {X Y : ∀ n, Noise M.toSamplerData n → ℝ}
    (h : RowL2 M X) (hm : ∀ n, Measurable (Y n)) (hd : ∀ n ω, Y n ω ^ 2 ≤ X n ω) :
    RowL2 M Y := by
  let μ := runLaw M.toSamplerData
  have hi n := (h.1 n).integrable (by norm_num)
  have hj n : Integrable (fun ω => Y n ω ^ 2) (μ n) :=
    (hi n).mono_nonneg ((hm n).pow_const _).aestronglyMeasurable
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ (hd n))
  have hl : Tendsto (fun n => ∫ ω, Y n ω ^ 2 ∂μ n) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) _ h.2
    intro n
    apply (integral_mono (hj n) (hi n) (hd n)).trans
    apply (integral_mono (hi n) (hi n).norm (fun _ => le_abs_self _)).trans
    rw [← lpNorm_one_eq_integral_norm (h.1 n).aestronglyMeasurable]
    exact ENNReal.toReal_mono (h.1 n).eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num))
  refine ⟨fun n => (memLp_two_iff_integrable_sq (hm n).aestronglyMeasurable).mpr (hj n),?_⟩
  have hr := hl.sqrt
  rw [Real.sqrt_zero] at hr
  apply hr.congr
  intro n
  rw [← lpNorm_two_sq_eq_integral_sq _ (hm n), Real.sqrt_sq lpNorm_nonneg]

private theorem target_at_hits (hrev : S.Reversible) (h : MarkedGramLLN S)
    (hb : b ∈ Icc 0 H) (hc : c ∈ Icc 0 H) (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    RowL2 M (fun n ω => markedGramTarget S (hitTime S H b n ω) f (hitTime S H c n ω) g -
      markedGramTarget S b f c g) := by
  have hH := hb.1.trans hb.2
  let K := 12 * (C*D)^2 * Real.exp (2*H*(2^(3:ℕ)-1))
  apply of_square_dom (((hitTime_limit S hrev hb).abs.add (hitTime_limit S hrev hc).abs).const_mul (2*K))
  · exact fun n => measurable_at_hits S H b c n
      (V := fun _ t u => markedGramTarget S t f u g - markedGramTarget S b f c g)
      (fun _ _ => measurable_const)
  intro n ω
  let t := hitTime S H b n ω
  let u := hitTime S H c n ω
  have ht := hitTime_mem S hH b n ω
  have hu := hitTime_mem S hH c n ω
  have h₁ : (markedGramTarget S t f u g - markedGramTarget S b f u g)^2 ≤ K * |t-b| :=
    (markedGramTarget_modulus S h ht hb hu hf hg bf bg).trans_eq (by unfold K t; ring)
  have h₂ : (markedGramTarget S b f u g - markedGramTarget S b f c g)^2 ≤ K * |u-c| := by
    rw [markedGramTarget_comm S b f u, markedGramTarget_comm S b f c]
    exact (markedGramTarget_modulus S h hu hc hb hg hf bg bf).trans_eq (by unfold K u; ring)
  change (markedGramTarget S t f u g - markedGramTarget S b f c g)^2 ≤ 2*K * (|t-b| + |u-c|)
  nlinarith only [h₁,h₂,sq_nonneg ((markedGramTarget S t f u g - markedGramTarget S b f u g) -
    (markedGramTarget S b f u g - markedGramTarget S b f c g))]

theorem markedGram_hit (hrev : S.Reversible) (h : MarkedGramLLN S)
    (hb : b ∈ Icc 0 H) (hc : c ∈ Icc 0 H) (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    RowL2 M (fun n ω => markedGram S n ω (hitTime S H b n ω) f (hitTime S H c n ω) g -
      markedGramTarget S b f c g) := by
  have hH := hb.1.trans hb.2
  have hp := markedGram_uniform S h hH hf hg bf bg
  let E (n : ℕ) (ω : Noise M.toSamplerData n) t u :=
    markedGram S n ω t f u g - markedGramTarget S t f u g
  have hm n := measurable_at_hits S H b c n (V := E n)
    (fun t u => (measurable_markedGram S n t u hf hg).sub_const _)
  have he := hp.rowL2.of_dom (fun n => (hm n).aestronglyMeasurable)
    (fun n ω => le_ciSup (hp.1 n ω)
      (⟨_,hitTime_mem S hH b n ω⟩, ⟨_,hitTime_mem S hH c n ω⟩))
  exact (he.add (target_at_hits S hrev h hb hc hf hg bf bg)).congr
    fun _ _ => sub_add_sub_cancel ..

private theorem commonTime_limit (hrev : S.Reversible) (hb : b ∈ Icc 0 H) (hc : c ∈ Icc 0 H) :
    RowL2 M (fun n ω => (1 + min (hitTime S H b n ω) (hitTime S H c n ω)) - (1 + min b c)) := by
  apply ((hitTime_limit S hrev hb).abs.add (hitTime_limit S hrev hc).abs).of_dom
  · exact fun n => (measurable_at_hits S H b c n
      (V := fun _ t u => (1 + min t u) - (1 + min b c)) (fun _ _ => measurable_const)).aestronglyMeasurable
  intro n ω
  rw [add_sub_add_left_eq_sub]
  exact (abs_min_sub_min_le_max ..).trans
    (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))

/-- Two levels, either order, with the fitted times and live means read
from the same run. No success conditioning or continuity of the marks. -/
theorem familyCovarianceFit_hit (hrev : S.Reversible) (h : MarkedGramLLN S)
    (hb : b ∈ Icc 0 H) (hc : c ∈ Icc 0 H) (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    RowL2 M (fun n ω => familyCovarianceFit S n ω (hitTime S H b n ω) f (hitTime S H c n ω) g -
      cutCovariance S b f c g) := by
  have hH := hb.1.trans hb.2
  have hF : RowL2 M (fun n ω => S.liveMean n ω (hit S H b n ω) f - fluidLiveMean M b f) :=
    hitValue_limit S hrev hb hf ⟨C,bf⟩ 2
  have hG : RowL2 M (fun n ω => S.liveMean n ω (hit S H c n ω) g - fluidLiveMean M c g) :=
    hitValue_limit S hrev hc hg ⟨D,bg⟩ 2
  have hP := hF.mul_approx hG (fun n ω => abs_liveMean S bf n ω (hit S H b n ω))
  have ht n ω : |1 + min (hitTime S H b n ω) (hitTime S H c n ω)| ≤ 1 + H := by
    have hb' := hitTime_mem S hH b n ω
    have hc' := hitTime_mem S hH c n ω
    rw [abs_of_nonneg (add_nonneg zero_le_one (le_min hb'.1 hc'.1))]
    exact add_le_add le_rfl ((min_le_left ..).trans hb'.2)
  have hcorr := (commonTime_limit S hrev hb hc).mul_approx hP ht
  apply ((markedGram_hit S hrev h hb hc hf hg bf bg).sub_approx hcorr).congr
  intro n ω
  simp only [familyCovarianceFit, markedGramTarget, cutCovariance, hitTime, completed_grid,
    add_sub_cancel_right]

end ParticleReview
