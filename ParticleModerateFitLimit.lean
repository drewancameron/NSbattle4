module

public import ParticleLatePosteriorGram
import all ParticleLatePosteriorMean

/-! # From a uniform higher moment to convergence of fitted covariances -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking

variable {d : ℕ} {M : Model d} {U : ∀ n, Noise M.toSamplerData n → ℝ} {V : ℝ}

def FitLp (M : Model d) (U : ∀ n, Noise M.toSamplerData n → ℝ) (V : ℝ) (p : ℕ) : Prop :=
  (∀ᶠ n in atTop, MemLp (U n) p (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (fun ω => U n ω - V) p (runLaw M.toSamplerData n))
      atTop (𝓝 0)

theorem fit_power {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ} {p : ℕ}
    (hp : 0 < p) (hm : MemLp X p μ) :
    lpNorm X p μ ^ p = ∫ ω, |X ω| ^ p ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp)
    hm.aestronglyMeasurable, ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast,Real.norm_eq_abs]
  exact Real.rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) hp.ne'

end ParticleReview.Shrinking

namespace NestedSampling.PosteriorConsistent
open ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {U : ∀ n, Noise M.toSamplerData n → ℝ} {V : ℝ}

theorem lp (hu : PosteriorConsistent M U V)
    {p : ℕ} (hp : 0 < p) (hb : ∃ K : ℝ, ∀ᶠ n in atTop,
      MemLp (U n) (↑(2*p : ℕ)) (runLaw M.toSamplerData n) ∧
      lpNorm (U n) (↑(2*p : ℕ)) (runLaw M.toSamplerData n) ≤ K) :
    FitLp M U V p := by
  obtain ⟨K,hK⟩ := hb
  let q := 2*p
  have hq : 0 < q := by unfold q; omega
  have hpq : (p:ENNReal) ≤ q := by exact_mod_cast (show p ≤ q by unfold q; omega)
  refine ⟨hK.mono fun n hn => hn.1.mono_exponent hpq,tendsto_order.mpr ⟨fun _ he =>
    .of_forall fun _ => he.trans_le lpNorm_nonneg,?_⟩⟩
  intro ε he
  let δ := ε/2
  let C := (K+|V|)^q
  have hc : 0 ≤ C := by
    obtain ⟨n,hn⟩ := hK.exists
    exact pow_nonneg (add_nonneg (lpNorm_nonneg.trans hn.2) (abs_nonneg _)) _
  have hd : 0 < δ := half_pos he
  have hgap : 0 < ε^p-δ^p := sub_pos.mpr (pow_lt_pow_left₀ (half_lt_self he) hd.le hp.ne')
  let r := (ε^p-δ^p)/(2*(C+1))
  have hr : 0 < r := by unfold r; positivity
  have hsmall : r*C < ε^p-δ^p := by
    unfold r
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) hgap
  have ht := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hu.tends δ hd)).mul_const (1^2/r+|0|)
  simp only [ENNReal.toReal_zero,zero_mul,Function.comp_def] at ht
  filter_upwards [hK,ht.eventually_lt_const (sub_pos.mpr hsmall)] with n hn ha
  let μ := runLaw M.toSamplerData n
  let X := fun ω => U n ω - V
  let Y := fun ω => |X ω|^p
  have hX : MemLp X q μ := hn.1.sub (memLp_const V)
  have hY : Measurable Y := (continuous_abs.measurable.comp ((hu.meas n).sub_const V)).pow_const p
  have hYp (ω) : 0 ≤ Y ω := pow_nonneg (abs_nonneg _) _
  have hi : Integrable (fun ω => Y ω ^ 2) μ := by
    simpa only [Y,Real.norm_eq_abs,q,mul_comm 2 p,pow_mul] using hX.integrable_norm_pow hq.ne'
  have hC : (∫ ω, Y ω^2 ∂μ) ≤ C := by
    have hs : lpNorm X q μ ≤ K+|V| := by
      refine (lpNorm_sub_le (g := fun _ => V) hn.1
        (by exact_mod_cast hq : (1:ENNReal) ≤ q)).trans (add_le_add hn.2 ?_)
      rw [lpNorm_const (by positivity) (NeZero.ne _),probReal_univ,one_rpow,mul_one,Real.norm_eq_abs]
    have hv := pow_le_pow_left₀ lpNorm_nonneg hs q
    rw [fit_power hq hX] at hv
    change (∫ ω, Y ω^2 ∂μ) ≤ (K+|V|)^q
    simp only [Y]
    simp only [← pow_mul,mul_comm p 2]
    exact hv
  have h0 : (fun ω => max (|Y ω| - 1 * Y ω) 0) = fun _ => 0 := by
    funext ω
    simp [abs_of_nonneg (hYp ω)]
  have hs := (mean_split (μ := μ) (V := 0) (c := 1) hY hr (pow_pos hd p)
    (by rw [h0]; exact integrable_const _) hi).2
  have heq : {ω | δ^p ≤ |Y ω-0|} = {ω | δ ≤ |U n ω-V|} := by
    ext ω
    simp only [Set.mem_ofPred_eq,sub_zero,abs_of_nonneg (hYp ω)]
    exact pow_le_pow_iff_left₀ hd.le (abs_nonneg _) hp.ne'
  rw [h0,integral_zero,heq] at hs
  simp only [sub_zero,abs_of_nonneg (hYp _)] at hs
  apply lt_of_pow_lt_pow_left₀ p he.le
  rw [fit_power hp (hX.mono_exponent hpq)]
  change (∫ ω, Y ω ∂μ) < ε^p
  change μ.real {ω | δ ≤ |U n ω-V|} * (1^2/r+|0|) < ε^p-δ^p-r*C at ha
  linarith only [hs,ha,mul_le_mul_of_nonneg_left hC hr.le]

end NestedSampling.PosteriorConsistent
