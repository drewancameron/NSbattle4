module

public import ParticleMeshCells
public import ParticleMeshEndpoint
public import ParticleMeshRank
import StoppingMeasurability

/-! # Strict live fractions from the stopped cell coordinates

Truncating the product below at exp(-u) gives a continuous function on
the entire cube, even at coordinates equal to zero. The discrepancy from
the observed fractions is controlled simultaneously at all levels by
the scaled stopping weight. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Set Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d m : ℕ} (M : Model d) {u ρ ε : ℝ} {δ : ℕ → ℝ}

/-- The live fraction counts labels with rescaled rank strictly below
the indicated threshold after the first strict stopping event. -/
def meshFractions (A : Fin m → ℝ) (δ : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (i : Fin m) : Icc (0:ℝ) 1 :=
  let k := stopIndex M.toSamplerData n ω (δ n)
  ⟨liveMean M.toSamplerData n ω k (rankMark M (A i / population n)),by
    rw [(meshTotal_bridge M (A i) n ω k).2]
    have hn : 0 < population n := by unfold population; positivity
    exact ⟨le_min zero_le_one (div_nonneg (meshTotal_nonneg ..)
      (mul_nonneg hn.le (exp_nonneg _))),min_le_left ..⟩⟩

private theorem stopped_live_measurable (D : SamplerData d) (n : ℕ) (r : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun ω => liveMean D n ω (stopIndex D n ω r) f) :=
  (measurable_from_prod_countable_left
    (f := fun z : Noise D n × ℕ => liveMean D n z.1 z.2 f)
    (fun k => measurable_liveMean D n k hf)).comp
      (measurable_id.prodMk (measurable_stopIndex D n r))

theorem measurable_meshFractions (A : Fin m → ℝ) (δ : ℕ → ℝ) (n : ℕ) :
    Measurable (meshFractions M A δ n) :=
  Measurable.of_eval fun i =>
    (stopped_live_measurable M.toSamplerData n (δ n)
      (rankMark_measurable M (A i / population n))).subtype_mk

/-- Multiply exponentiated increments through each right endpoint, then
invert the exponential only above the saturation threshold. -/
def meshCDF (u : ℝ) (hu : 0 < u) (y : Fin m → Icc (0:ℝ) 1)
    (i : Fin m) : Icc (0:ℝ) 1 :=
  let v := max (exp (-u)) (∏ j ∈ Finset.Iic i, (y j).val)
  ⟨-log v / u,by
    have hv : exp (-u) ≤ v := le_max_left ..
    have h1 : v ≤ 1 := max_le (exp_le_one_iff.mpr (neg_nonpos.mpr hu.le))
      (Finset.prod_le_one₀ (fun j _ => (y j).2.1) (fun j _ => (y j).2.2))
    have hl := log_le_log (exp_pos _) hv
    rw [log_exp] at hl
    exact ⟨div_nonneg (neg_nonneg.mpr (log_nonpos ((exp_pos _).le.trans hv) h1)) hu.le,
      (div_le_one hu).mpr (by linarith only [hl])⟩⟩

theorem continuous_meshCDF (u : ℝ) (hu : 0 < u) : Continuous (meshCDF (m := m) u hu) := by
  refine continuous_pi fun i => ?_
  have h : Continuous (fun y : Fin m → Icc (0:ℝ) 1 =>
      max (exp (-u)) (∏ j ∈ Finset.Iic i, (y j).val)) :=
    continuous_const.max (continuous_finsetProd _ fun j _ =>
      continuous_subtype_val.comp (continuous_apply j))
  exact ((h.log (fun _ => (lt_max_of_lt_left (exp_pos _)).ne')).neg.div_const u).subtype_mk _

private theorem ratio_error {v x : ℝ} (hu : 0 < u) (hv : 0 < v) (hx : 0 ≤ x) :
    |min 1 (x/v) - min 1 (x/u)| ≤ |v-u|/u := by
  let t := min 1 (x/v)
  have ht : 0 ≤ t := le_min zero_le_one (div_nonneg hx hv.le)
  have ht' : t ≤ 1 := min_le_left ..
  have hv' : v*t = min v x := by
    unfold t
    rw [mul_min_of_nonneg _ _ hv.le,mul_one,mul_div_cancel₀ _ hv.ne']
  have hm : |min v x - min u x| ≤ |v-u| := by
    apply (abs_min_sub_min_le_max ..).trans
    simp
  change |t - _| ≤ _
  rw [le_div_iff₀' hu,← abs_of_pos hu,← abs_mul,abs_of_pos hu,mul_sub,
    mul_min_of_nonneg 1 (x/u) hu.le,mul_one,mul_div_cancel₀ _ hu.ne']
  obtain ⟨h₁,h₂⟩ := abs_le.mp hm
  apply abs_le.mpr
  rcases le_total u v with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at h₁ h₂ ⊢
    constructor <;> linarith only [h₁,h₂,hv',min_le_min h (le_refl x),
      mul_le_mul_of_nonneg_right h ht,mul_le_of_le_one_right (sub_nonneg.mpr h) ht']
  rw [abs_of_nonpos (sub_nonpos.mpr h)] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂,hv',min_le_min h (le_refl x),
    mul_le_mul_of_nonneg_right h ht,mul_le_of_le_one_right (sub_nonneg.mpr h) ht']

theorem meshFractions_bound (L A : Fin m → ℝ) (ha : ∀ i, L i ≤ A i)
    (hsum : ∀ Y : ℝ → ℝ, Y 0 = 0 → ∀ i, ∑ j ∈ Finset.Iic i, (Y (A j) - Y (L j)) = Y (A i))
    (δ : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (hu : 0 < u) :
    let k := stopIndex M.toSamplerData n ω (δ n)
    dist (meshFractions M A δ n ω) (meshCDF u hu (meshCells M L A ha δ n ω)) ≤
      |population n * remainingWeight n k - u| / u := by
  intro k
  let Y := fun a => meshTotal M a n ω k
  have hn : 0 < population n := by unfold population; positivity
  have hv : 0 < population n * remainingWeight n k := mul_pos hn (exp_pos _)
  apply (dist_pi_le_iff (by positivity : 0 ≤ |population n * remainingWeight n k - u| / u)).mpr
  intro i
  have he : (∏ j ∈ Finset.Iic i, (meshCells M L A ha δ n ω j).val) = exp (-Y (A i)) := by
    change (∏ j ∈ Finset.Iic i, exp (-(Y (A j) - Y (L j)))) = _
    rw [← Real.exp_sum,Finset.sum_neg_distrib,hsum Y (meshTotal_zero M n ω k) i]
  rw [Subtype.dist_eq,Real.dist_eq]
  change |liveMean M.toSamplerData n ω k (rankMark M (A i / population n)) -
    -log (max (exp (-u)) (∏ j ∈ Finset.Iic i, (meshCells M L A ha δ n ω j).val)) / u| ≤ _
  rw [he,← exp_monotone.map_max,log_exp,max_neg_neg,neg_neg,← min_div_div_right hu.le,
    div_self hu.ne',(meshTotal_bridge M (A i) n ω k).2]
  exact ratio_error hu hv (meshTotal_nonneg M (A i) n ω k)

/-- The actual scaled stopping weight has a deterministic limit for
any tolerance sequence asymptotic to a positive multiple of 1/N. -/
theorem mesh_stop_weight (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ε ≤ |population n * remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) -
        ρ*M.evidence|}) atTop (𝓝 0) := by
  let e := (ε/2)/(ρ+1)
  have he' : 0 < e := by unfold e; positivity
  have heq : (ρ+1)*e = ε/2 := mul_div_cancel₀ _ (by positivity)
  obtain ⟨_,_,_,_,hs⟩ := gaussian_stopping M hδ (mesh_tolerance_zero hρ)
  obtain ⟨C,_,hc⟩ := hs e he' 1 Nat.one_pos
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_sqrt_atTop.comp hN).const_div_atTop C)
    (Eventually.of_forall fun _ => measureReal_nonneg)
  filter_upwards [hc,hρ.eventually_le_const (lt_add_one ρ),
    Metric.tendsto_nhds.mp (hρ.mul_const M.evidence) _ (half_pos he)] with n hn hb hw
  rw [pow_one] at hn
  rw [Real.dist_eq] at hw
  refine (measureReal_mono ?_).trans hn
  intro ω hω
  right
  left
  let k := stopIndex M.toSamplerData n ω (δ n)
  let v := remainingWeight n k
  have hp : 0 < population n * δ n := mul_pos (by unfold population; positivity) (hδ n)
  change e ≤ |v / δ n - M.evidence|
  refine le_of_not_gt fun hx => ?_
  have hl : |population n*v - population n*δ n*M.evidence| ≤ ε/2 := by
    rw [show population n*v = population n*δ n*(v/δ n) by
      rw [mul_assoc,mul_div_cancel₀ _ (hδ n).ne'],← mul_sub,abs_mul,abs_of_pos hp]
    exact (mul_le_mul hb hx.le (abs_nonneg _) (by positivity)).trans_eq heq
  exact (show ε ≤ |population n*v - ρ*M.evidence| from hω).not_gt
    ((abs_sub_le _ (population n*δ n*M.evidence) _).trans_lt
      ((add_lt_add_of_le_of_lt hl hw).trans_eq (add_halves ε)))

/-- Transfer the complete stopped fraction vector from the exponentiated
increments. The only condition on the levels beyond valid intervals is
that summing the increments through each coordinate gives its total. -/
theorem meshFractions_close (L A : Fin m → ℝ) (ha : ∀ i, L i ≤ A i)
    (hsum : ∀ Y : ℝ → ℝ, Y 0 = 0 → ∀ i, ∑ j ∈ Finset.Iic i, (Y (A j) - Y (L j)) = Y (A i))
    (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤
      dist (meshFractions M A δ n ω) (meshCDF (ρ*M.evidence) (meshMass_pos M hr)
        (meshCells M L A ha δ n ω))}) atTop (𝓝 0) := by
  have hu := meshMass_pos M hr
  have ht := ENNReal.tendsto_ofReal (mesh_stop_weight M hδ hr hρ (mul_pos he hu))
  rw [ENNReal.ofReal_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) ?_
  intro n
  dsimp only
  rw [ofReal_measureReal]
  apply measure_mono
  intro ω hω
  exact (le_div_iff₀ hu).mp (le_trans hω (meshFractions_bound M L A ha hsum δ n ω hu))

end ParticleReview.Shrinking
