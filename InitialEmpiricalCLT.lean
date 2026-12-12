module

public import ConditionalBirth
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw

/-! # Initial empirical fluctuations under the row product law -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace NestedSampling
variable {d : ℕ}

/-- The centred initial empirical mean has the prior Gaussian fluctuation for
each square-integrable measurable test. The variance may vanish. -/
theorem initial_liveMean_clt (D : SamplerData d) {f : Point d → ℝ}
    (hf : Measurable f) (h₂ : MemLp f 2 D.prior) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) *
      (liveMean D n ω 0 f - ∫ x, f x ∂D.prior)) atTop id (runLaw D)
      (gaussianReal 0 (variance f D.prior).toNNReal) := by
  let P := Measure.infinitePi fun _ : ℕ => D.prior
  let X (i : ℕ) (ω : ℕ → Point d) := f (ω i)
  have he (i : ℕ) : HasLaw (Function.eval i) D.prior P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => D.prior) i).hasLaw
  have hx (i : ℕ) : IdentDistrib (X i) f P D.prior :=
    ((hasLaw_map hf.aemeasurable).comp (he i)).identDistrib (hasLaw_map hf.aemeasurable)
  have hind : iIndepFun X P := iIndepFun_infinitePi (fun _ => hf)
  let G := gaussianReal 0 (variance f D.prior).toNNReal
  have hG : HasLaw id (gaussianReal 0 (variance (X 0) P).toNNReal) G := by
    rw [(hx 0).variance_eq]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum_sub hG ((hx 0).memLp_iff.mpr h₂) hind
    (fun i => (hx i).trans (hx 0).symm)
  have hblock (n : ℕ) : HasLaw (fun (ω : ℕ → Point d) (i : Label n) => ω i)
      (Measure.pi fun _ => D.prior) P :=
    (prefix_preserving D.prior (n+2)).hasLaw
  let estimate (n : ℕ) (v : Label n → Point d) :=
    Real.sqrt (population n) * ((∑ i, f (v i)) / population n - ∫ x, f x ∂D.prior)
  have hm (n : ℕ) : Measurable (estimate n) :=
    (((Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)).div_const _).sub_const _).const_mul _
  have hrow (n : ℕ) : HasLaw (fun ω : Noise D n => ω.1) (Measure.pi fun _ => D.prior) (runLaw D n) :=
    measurePreserving_fst.hasLaw
  refine ⟨fun n => ((hm n).comp measurable_fst).aemeasurable, aemeasurable_id, ?_⟩
  have hlim := hclt.tendsto.comp (tendsto_add_atTop_nat 2)
  apply hlim.congr
  intro n
  apply Subtype.ext
  have hid : (fun (ω : ℕ → Point d) => (Real.sqrt (↑(n+2) : ℝ))⁻¹ *
      (∑ i ∈ Finset.range (n+2), X i ω - (↑(n+2) : ℝ) * ∫ w, X 0 w ∂P)) =
      fun ω => estimate n (fun i => ω i) := by
    funext ω
    dsimp [estimate]
    rw [(hx 0).integral_eq, Fin.sum_univ_eq_sum_range (fun i => f (ω i))]
    change _ = Real.sqrt (population n) * ((∑ i ∈ Finset.range (n+2), X i ω) / population n - _)
    have hN : 0 < population n := by unfold population; positivity
    rw [show (↑(n+2) : ℝ) = population n by simp [population]]
    rw [eq_comm, ← mul_right_inj' (Real.sqrt_pos.mpr hN).ne']
    simp only [← mul_assoc, Real.mul_self_sqrt hN.le, mul_inv_cancel₀ (Real.sqrt_pos.mpr hN).ne', one_mul]
    rw [mul_sub, mul_div_cancel₀ _ hN.ne']
  change P.map _ = (runLaw D n).map _
  rw [hid]
  exact (((hasLaw_map (hm n).aemeasurable).fun_comp (hblock n)).map_eq).trans
    (((hasLaw_map (hm n).aemeasurable).fun_comp (hrow n)).map_eq).symm


/-- The initial empirical law converges on each integrable measurable test, in
probability under the actual row laws. -/
theorem initial_liveMean_lln (D : SamplerData d) {f : Point d → ℝ}
    (hf : Measurable f) (hint : Integrable f D.prior) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw D n
      {ω | ε ≤ |liveMean D n ω 0 f - ∫ x, f x ∂D.prior|}) atTop (𝓝 0) := by
  let P := Measure.infinitePi fun _ : ℕ => D.prior
  let X (i : ℕ) (ω : ℕ → Point d) := f (ω i)
  have hx (i : ℕ) : IdentDistrib (X i) f P D.prior :=
    ((hasLaw_map hf.aemeasurable).comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ => D.prior) i).hasLaw).identDistrib (hasLaw_map hf.aemeasurable)
  have hind : iIndepFun X P := iIndepFun_infinitePi (fun _ => hf)
  have hae := strong_law_ae_real X ((hx 0).integrable_iff.mpr hint) (fun _ _ hi => hind.indepFun hi)
    (fun i => (hx i).trans (hx 0).symm)
  have hprob := tendstoInMeasure_of_tendsto_ae (fun n =>
    ((Finset.measurable_sum (Finset.range n) fun i _ => hf.comp (measurable_pi_apply i)).div_const
      (n : ℝ)).aestronglyMeasurable) hae
  rw [tendstoInMeasure_iff_norm] at hprob
  apply ((hprob ε hε).comp (tendsto_add_atTop_nat 2)).congr
  intro n
  let A := {v : Label n → Point d | ε ≤ |(∑ i, f (v i)) / population n - ∫ x, f x ∂D.prior|}
  have hA : MeasurableSet A := measurableSet_le measurable_const (continuous_abs.measurable.comp
    (((Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)).div_const _).sub_const _))
  have he := (prefix_preserving D.prior (n+2)).measure_preimage hA.nullMeasurableSet
  have hrow : MeasurePreserving (fun ω : Noise D n => ω.1) (runLaw D n) (Measure.pi fun _ => D.prior) :=
    measurePreserving_fst
  refine Eq.trans ?_ (he.trans (hrow.measure_preimage hA.nullMeasurableSet).symm)
  apply congrArg P
  ext ω
  simp only [Function.comp_apply, Real.norm_eq_abs, Set.mem_ofPred_eq, Set.mem_preimage,
    A, Fin.sum_univ_eq_sum_range (fun i => f (ω i)), (hx 0).integral_eq, population, Nat.cast_add, Nat.cast_ofNat]

end NestedSampling
