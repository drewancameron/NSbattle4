module

public import ParticleTimeEnergyDefs
import ParticleAdaptiveOracle
import PolarSublevel
import RecordDomination

/-! # Initial energy under an uphill prior density bound

Inside a ball of radius exp(z), the density comparison at the origin
pays for the volume of the ball. Outside, use the spatial second moment
of the prior. The potential plays no role in this estimate.
-/

@[expose] public section
noncomputable section
open MeasureTheory Metric Set Real Filter NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {E f : Point d → ℝ} {C K k : ℝ}

/-- A one-sided exponential tail follows from the density comparison
and the spatial moment in the original model. -/
theorem time_energy_prior_weight (hE : Measurable E)
    (hp : ∀ x y, E x < E y → M.p y ≤ M.p x * (f (y-x) * exp (E x - E y)))
    (hK : 0 ≤ K) (hk : 0 ≤ k) (hg : ∀ g, f g ≤ K*(1 + ‖g‖)^k) :
    ∃ L : ℝ, ∀ z : ℝ, 0 ≤ z →
      M.prior.real {x | E 0 + ((d:ℝ)+2+k)*z < E x} ≤ L * exp (-2*z) := by
  let C := K * 2^k
  have hC : 0 ≤ C := by unfold C; positivity
  let w := volume.real (ball (0 : Point d) 1)
  let m := ∫ x, ‖x‖^2 ∂M.prior
  refine ⟨w * M.p 0 * C + m,fun z hz => ?_⟩
  let U := {x | E 0 + ((d:ℝ)+2+k)*z < E x}
  let D := U ∩ closedBall 0 (exp z)
  have hm : MeasurableSet D := (measurableSet_lt measurable_const hE).inter measurableSet_closedBall
  have hf : volume D ≠ ⊤ := measure_ne_top_of_subset inter_subset_right measure_closedBall_lt_top.ne
  have hv : volume.real D ≤ exp ((d:ℝ)*z) * w := by
    refine (measureReal_mono inter_subset_right measure_closedBall_lt_top.ne).trans ?_
    rw [Measure.addHaar_real_closedBall volume _ (exp_pos _).le,finrank_euclideanSpace_fin,
      ← exp_nat_mul]
  have h0 := M.p_pos 0
  let c := M.p 0 * (C * exp (-((d:ℝ)+2)*z))
  have hc : 0 ≤ c := by unfold c; positivity
  have hd (x : Point d) (hx : x ∈ D) : M.p x ≤ c := by
    have hl : E 0 + ((d:ℝ)+2+k)*z < E x := hx.1
    refine (hp 0 x ((le_add_of_nonneg_right (by positivity)).trans_lt hl)).trans ?_
    have hnorm : ‖x‖ ≤ exp z := by simpa using hx.2
    have hfg : f (x-0) ≤ C * exp (z*k) := by
      rw [sub_zero]
      refine (hg x).trans ?_
      have hen : 1 + ‖x‖ ≤ 2 * exp z := by linarith only [hnorm,one_le_exp hz]
      refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hen hk) hK).trans_eq ?_
      rw [mul_rpow (by positivity) (exp_pos _).le,← exp_mul,← mul_assoc]
    apply mul_le_mul_of_nonneg_left _ h0.le
    refine (mul_le_mul_of_nonneg_right hfg (exp_pos _).le).trans ?_
    rw [mul_assoc,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [hl])) hC
  have hin : M.prior.real D ≤ w * M.p 0 * C * exp (-2*z) := by
    have he : M.prior.real D = ∫ x in D, M.p x := by
      change (volume.withDensity (fun x => ENNReal.ofReal (M.p x))).real D = _
      rw [withDensity_real_apply _ hm,integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun x => (M.p_pos x).le) M.p_smooth.continuous.aestronglyMeasurable]
    rw [he]
    refine (setIntegral_mono_on M.integrable_priorDensity.integrableOn
      (integrableOn_const hf) hm hd).trans ?_
    rw [setIntegral_const,smul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hv hc).trans_eq ?_
    unfold c
    rw [show -((d:ℝ)+2)*z = -2*z - d*z by ring,exp_sub]
    field_simp
  have hout : M.prior.real {x | (exp z)^2 ≤ ‖x‖^2} ≤ m * exp (-2*z) := by
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => sq_nonneg ‖x‖)
      (oraclePrior_secondMoment M) ((exp z)^2)
    refine ((le_div_iff₀' (by positivity : 0 < (exp z)^2)).mpr h).trans_eq ?_
    rw [← exp_nat_mul,Nat.cast_ofNat,neg_mul,exp_neg,div_eq_mul_inv]
  rw [add_mul (w * M.p 0 * C) m]
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans (add_le_add hin hout))
  intro x hx
  rcases le_total ‖x‖ (exp z) with h|h
  · exact Or.inl ⟨hx,by simpa using h⟩
  exact Or.inr (pow_le_pow_left₀ (exp_pos _).le h 2)

/-- The polynomial factor can be constant. -/
theorem time_energy_prior (hE : Measurable E) (hC : 0 ≤ C)
    (hp : ∀ x y, E x < E y → M.p y ≤ M.p x * (C * exp (E x - E y))) :
    ∃ L : ℝ, ∀ z : ℝ, 0 ≤ z →
      M.prior.real {x | E 0 + ((d:ℝ)+2)*z < E x} ≤ L * exp (-2*z) := by
  simpa only [add_zero] using time_energy_prior_weight M hE (f := fun _ => C) hp hC
    (le_refl (0:ℝ)) (fun _ => by simp)

/-- A union over the original labels bounds their maximum energy
before any replacement. -/
theorem time_energy_initial_of_tail (hE : Measurable E) {H : ℝ}
    (htail : ∃ L : ℝ, ∀ z : ℝ, 0 ≤ z →
      M.prior.real {x | E 0 + H*z < E x} ≤ L * exp (-2*z)) {B : ℝ} (hB : 2 ≤ B) :
    ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      exp (B * population n) < timeEnergyMax M E n ω 0} ≤
        population n * exp (-exp (population n)) := by
  obtain ⟨K,hK⟩ := htail
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have ht := tendsto_exp_atTop.comp hN
  filter_upwards [ht.eventually_ge_atTop (|E 0|+H),
    (tendsto_exp_atTop.comp ht).eventually_ge_atTop K] with n hn hk
  let z := exp (population n)
  have hz : 0 < z := exp_pos _
  change |E 0|+H ≤ z at hn
  have hl : E 0 + H*z ≤ exp (B * population n) := by
    have h1 : 1 ≤ z := one_le_exp (by unfold population; positivity)
    refine le_trans ?_ (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hB (by unfold population; positivity : 0 ≤ population n)))
    rw [two_mul,exp_add]
    change _ ≤ z*z
    linarith only [le_abs_self (E 0),mul_le_mul_of_nonneg_right hn hz.le,
      mul_le_mul_of_nonneg_left h1 (abs_nonneg (E 0))]
  let U := {x | E 0 + H*z < E x}
  have hm : MeasurableSet U := measurableSet_lt measurable_const hE
  have hu : M.prior.real U ≤ exp (-z) := by
    refine (hK z hz.le).trans ((mul_le_mul_of_nonneg_right
      (show K ≤ exp z from hk) (exp_pos _).le).trans_eq ?_)
    rw [← exp_add,show z + -2*z = -z by ring]
  let A (i : Label n) := {ω : Noise M.toSamplerData n | ω.1 i ∈ U}
  have hA (i) : (runLaw M.toSamplerData n).real (A i) ≤ exp (-z) := by
    refine Eq.trans_le ?_ hu
    exact congrArg ENNReal.toReal
      ((measurePreserving_initial_label M.toSamplerData n i).measure_preimage hm.nullMeasurableSet)
  refine (measureReal_mono ?_).trans ((measureReal_iUnion_fintype_le A).trans
    ((Finset.sum_le_sum (fun i _ => hA i)).trans_eq ?_))
  · intro ω hw
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => E (live M.toSamplerData n ω 0 i))
    exact mem_iUnion.mpr ⟨i,hl.trans_lt ((show _ < timeEnergyMax M E n ω 0 from hw).trans_eq hi)⟩
  · simp [population,Label,z]

/-- Polynomial losses in the displacement comparison preserve the
double exponential bound for the initial maximum. -/
theorem time_energy_initial_weight (hE : Measurable E)
    (hp : ∀ x y, E x < E y → M.p y ≤ M.p x * (f (y-x) * exp (E x - E y)))
    (hK : 0 ≤ K) (hk : 0 ≤ k) (hg : ∀ g, f g ≤ K*(1 + ‖g‖)^k) {B : ℝ} (hB : 2 ≤ B) :
    ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      exp (B * population n) < timeEnergyMax M E n ω 0} ≤
        population n * exp (-exp (population n)) :=
  time_energy_initial_of_tail M hE (time_energy_prior_weight M hE hp hK hk hg) hB

/-- Initial maximum under a constant uphill comparison. -/
theorem time_energy_initial (hE : Measurable E) (hC : 0 ≤ C)
    (hp : ∀ x y, E x < E y → M.p y ≤ M.p x * (C * exp (E x - E y)))
    {B : ℝ} (hB : 2 ≤ B) :
    ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      exp (B * population n) < timeEnergyMax M E n ω 0} ≤
        population n * exp (-exp (population n)) :=
  time_energy_initial_of_tail M hE (time_energy_prior M hE hC hp) hB

end ParticleReview.Shrinking
