module

public import ParticleObservableLLN
public import AngularTrace
public import QuadratureComparison
public import EvidenceProjection
public import FluidUniqueness
public import CutoffDynamics
public import StoppingMeasurability

/-! # Consistency of the completed exact-width evidence statistic -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal BigOperators BoundedContinuousFunction

namespace NestedSampling
variable {d : ℕ}

/-- The likelihood extends continuously in the mass coordinate to both endpoints. -/
theorem Model.exists_continuous_likelihood_mass (M : Model d) :
    ∃ G : ℝ → ℝ, Continuous G ∧ G 1 = 0 ∧ ∀ x, G (M.mass x) = M.likelihood x := by
  classical
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr M.dim
  obtain ⟨m, hm⟩ := M.minimum_zero
  obtain ⟨w, hw⟩ := exists_norm_eq (Point d) (zero_le_one : (0:ℝ) ≤ 1)
  let W : sphere (0 : Point d) 1 := ⟨w, mem_sphere_zero_iff_norm.mpr hw⟩
  let I := Icc (0:ℝ) 1
  let G (a : I) : I := if h : ∃ x, M.mass x = a then
    ⟨M.likelihood h.choose, (M.likelihood_pos _).le, M.likelihood_le_one _⟩
    else ⟨0,le_rfl,zero_le_one⟩
  have hmass (x) : M.mass x ∈ I := ⟨ENNReal.toReal_nonneg, (M.mass_lt_one x).le⟩
  have hg (x) : (G ⟨M.mass x, hmass x⟩ : ℝ) = M.likelihood x := by
    let h : ∃ y, M.mass y = M.mass x := ⟨x,rfl⟩
    simp only [G, dite_eq_left h]
    apply le_antisymm <;> apply le_of_not_gt
    · rw [M.likelihood_lt_iff_mass_lt, h.choose_spec]
      exact lt_irrefl _
    · rw [M.likelihood_lt_iff_mass_lt, h.choose_spec]
      exact lt_irrefl _
  have htop : (G ⟨1,zero_le_one,le_rfl⟩ : ℝ) = 0 := by
    have h : ¬∃ x, M.mass x = 1 := by rintro ⟨x,hx⟩; exact (M.mass_lt_one x).ne hx
    simp [G,h]
  have hatt {a : I} (ha : (a:ℝ) < 1) : ∃ x, M.mass x = a := by
    rcases a.2.1.eq_or_lt with h|h
    · exact ⟨m, ((M.mass_eq_zero_iff m).mpr hm).trans h⟩
    · exact ⟨_, M.mass_shellPoint_inverse hm ⟨a,h,ha⟩ W⟩
  have hanti : StrictAnti G := by
    intro a b hab
    obtain ⟨x,hx⟩ := hatt ((show (a:ℝ) < b from hab).trans_le b.2.2)
    have hx' : (⟨M.mass x, hmass x⟩ : I) = a := Subtype.ext hx
    rcases lt_or_eq_of_le b.2.2 with hb|hb
    · obtain ⟨y,hy⟩ := hatt hb
      have hy' : (⟨M.mass y, hmass y⟩ : I) = b := Subtype.ext hy
      change (G b : ℝ) < G a
      rw [← hx', ← hy', hg, hg, M.likelihood_lt_iff_mass_lt, hx,hy]
      exact hab
    · change (G b : ℝ) < G a
      rw [show b = ⟨1,zero_le_one,le_rfl⟩ from Subtype.ext hb, htop, ← hx',hg]
      exact M.likelihood_pos _
  have hsurj : Function.Surjective G := by
    intro y
    rcases y.2.1.eq_or_lt with hy|hy
    · exact ⟨⟨1,zero_le_one,le_rfl⟩,Subtype.ext (htop.trans hy)⟩
    let v := 2 * (-Real.log y) ^ M.b⁻¹
    have hl : 0 ≤ -Real.log y := neg_nonneg.mpr (Real.log_nonpos hy.le y.2.2)
    have hv : 0 ≤ v := mul_nonneg (by norm_num) (Real.rpow_nonneg hl _)
    let x := M.shellPoint m v W
    refine ⟨⟨M.mass x,hmass x⟩, Subtype.ext ((hg x).trans ?_)⟩
    simp [Model.likelihood, x, M.potential_shellPoint hm hv, v,
      Real.rpow_inv_rpow hl M.b_pos.ne', Real.exp_log hy]
  let iso : I ≃o Iᵒᵈ := StrictMono.orderIsoOfSurjective (fun a => OrderDual.toDual (G a))
    hanti hsurj
  have hc : Continuous G := iso.continuous
  refine ⟨IccExtend zero_le_one (fun a : I => (G a : ℝ)), ?_, ?_, ?_⟩
  · exact (continuous_subtype_val.comp hc).comp (continuous_projIcc)
  · rw [IccExtend_right]; exact htop
  · intro x
    rw [IccExtend_of_mem _ _ (hmass x)]
    exact hg x


private theorem grid_weight_bounds (n k : ℕ) : remainingWeight n k ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))⟩

private theorem eventWeight_le_mesh (n j : ℕ) : eventWeight n (j+1) ≤ 1/population n := by
  have hN : 0 < population n := by unfold population; positivity
  have he : remainingWeight n (j+1) = remainingWeight n j * Real.exp (-(1/population n)) := by
    rw [remainingWeight, remainingWeight, ← Real.exp_add]
    push_cast
    congr 1
    unfold population
    ring
  simp only [eventWeight, Nat.add_sub_cancel, he, ← mul_one_sub]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
    (grid_weight_bounds n j).2).trans (by linarith [Real.one_sub_le_exp_neg (1/population n)])

private def gridBelow (M : Model d) (n j : ℕ) : ℝ :=
  ∫ x in M.mass ⁻¹' Iio (remainingWeight n j), M.likelihood x ∂M.prior

private theorem gridBelow_eq (M : Model d) (n j : ℕ) :
    gridBelow M n j = remainingWeight n j * fluidLiveMean M (j/population n) M.likelihood := by
  have he : r (j/population n) = remainingWeight n j := by simp [r, remainingWeight, population, neg_div]
  rw [fluidLiveMean, he]
  change _ = remainingWeight n j *
    ((∫ x, (M.mass ⁻¹' Iio (remainingWeight n j)).indicator M.likelihood x ∂M.prior) / _)
  rw [integral_indicator (M.measurable_mass measurableSet_Iio)]
  unfold gridBelow
  field_simp [(show remainingWeight n j ≠ 0 from (Real.exp_pos _).ne')]

/-- An exact-width dead increment approximates the prior likelihood integral on
its mass interval whenever the likelihood is nearly constant there. -/
private theorem gridBelow_cell_error (M : Model d) (n j : ℕ) (z : Point d) {ε : ℝ}
    (hb : ∀ x, M.mass x ∈ Ico (remainingWeight n (j+1)) (remainingWeight n j) →
      |M.likelihood z - M.likelihood x| ≤ ε) :
    |eventWeight n (j+1)*M.likelihood z - (gridBelow M n j - gridBelow M n (j+1))|
      ≤ eventWeight n (j+1)*ε := by
  let A := M.mass ⁻¹' Iio (remainingWeight n j)
  let C := M.mass ⁻¹' Iio (remainingWeight n (j+1))
  have hw : eventWeight n (j+1) = remainingWeight n j - remainingWeight n (j+1) := rfl
  have hsub : C ⊆ A := preimage_mono (Iio_subset_Iio (sub_nonneg.mp (hw ▸ (eventWeight_succ_pos n j).le)))
  have hC : MeasurableSet C := M.measurable_mass measurableSet_Iio
  have hμ : M.prior.real (A \ C) = eventWeight n (j+1) := by
    rw [measureReal_sdiff hsub hC]
    exact congrArg₂ (·-·) (prior_mass_cut M (grid_weight_bounds n j))
      (prior_mass_cut M (grid_weight_bounds n (j+1)))
  have hid : gridBelow M n j - gridBelow M n (j+1) = ∫ x in A \ C, M.likelihood x ∂M.prior :=
    (setIntegral_sdiff hC M.integrable_likelihood.integrableOn hsub).symm
  rw [hid, ← hμ, ← smul_eq_mul, ← setIntegral_const, ← integral_sub (integrable_const _)
    M.integrable_likelihood.integrableOn, ← Real.norm_eq_abs]
  rw [mul_comm]
  apply norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
  intro x hx
  exact hb x ⟨le_of_not_gt hx.2,hx.1⟩

/-- Uniform continuity of the mass-coordinate likelihood transfers cutoff and
live-mean errors into accuracy of the exact-width completed total at every index. -/
theorem completed_total_control (M : Model d) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ n k (ω : Noise M.toSamplerData n), 1/population n < δ →
      (∀ j < k, |remainingWeight n j - currentMass M n ω j| < δ) →
      |fluidLiveMean M (k/population n) M.likelihood -
        liveMean M.toSamplerData n ω k M.likelihood| < δ →
      |total M.toSamplerData n ω k - M.evidence| < ε := by
  obtain ⟨G,hG,-,hGM⟩ := M.exists_continuous_likelihood_mass
  obtain ⟨η,hη,huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).uniformContinuousOn_of_continuous hG.continuousOn) (ε/2) (half_pos hε)
  let δ := min (η/2) (ε/2)
  refine ⟨δ,lt_min (half_pos hη) (half_pos hε),?_⟩
  intro n k ω hmesh hcut hlive
  let S j := deadSum M.toSamplerData n ω j
  let P j := gridBelow M n j
  have hc (j) (hj : j < k) :
      |eventWeight n (j+1)*M.likelihood (deleted M.toSamplerData n ω (j+1)) - (P j-P (j+1))| ≤
        eventWeight n (j+1)*(ε/2) := by
    apply gridBelow_cell_error
    intro x hx
    let z := deleted M.toSamplerData n ω (j+1)
    have hz : M.mass z = currentMass M n ω j :=
      ProofPlan.revealedMass_succ M M.likelihood_lt_iff_mass_lt n ω j
    have hd : dist (M.mass z) (M.mass x) < η := by
      have hf := (abs_lt.mp (hcut j hj))
      have he := eventWeight_le_mesh n j
      change remainingWeight n j - remainingWeight n (j+1) ≤ _ at he
      rw [Real.dist_eq, hz, abs_lt]
      have hδ := min_le_left (η/2) (ε/2)
      constructor <;> linarith [hx.1,hx.2]
    have hmem (y : Point d) : M.mass y ∈ Icc (0:ℝ) 1 :=
      ⟨ENNReal.toReal_nonneg,(M.mass_lt_one y).le⟩
    simpa [Real.dist_eq,hGM] using (huc _ (hmem z) _ (hmem x) hd).le
  have hP0 : P 0 = M.evidence := by
    have hset : M.mass ⁻¹' Iio (remainingWeight n 0) = univ := eq_univ_of_forall fun x => by
      simpa [remainingWeight] using M.mass_lt_one x
    simp [P, gridBelow, hset, Model.evidence]
  have hdead : ∀ j ≤ k, |S j + P j - M.evidence| ≤ (1-remainingWeight n j)*(ε/2) := by
    intro j
    induction j with
    | zero => simp [S,deadSum,hP0,remainingWeight]
    | succ j ih =>
      intro hj
      specialize ih ((Nat.le_succ j).trans hj)
      have he := hc j hj
      have hid : S (j+1)+P (j+1)-M.evidence = (S j+P j-M.evidence) +
          (eventWeight n (j+1)*M.likelihood (deleted M.toSamplerData n ω (j+1)) - (P j-P (j+1))) := by
        simp only [S,deadSum_succ,show M.toSamplerData.likelihood = M.likelihood from rfl]
        ring
      rw [hid]
      apply (abs_add_le _ _).trans
      apply (add_le_add ih he).trans
      change _ ≤ (1-remainingWeight n (j+1))*(ε/2)
      simp only [eventWeight, Nat.add_sub_cancel]
      linarith
  have hdiff : total M.toSamplerData n ω k - M.evidence = (S k+P k-M.evidence) +
      remainingWeight n k * (liveMean M.toSamplerData n ω k M.likelihood -
        fluidLiveMean M (k/population n) M.likelihood) := by
    simp only [S,P,gridBelow_eq,total,liveRemainder,show M.toSamplerData.likelihood = M.likelihood from rfl]
    ring
  rw [hdiff]
  apply (abs_add_le _ _).trans_lt
  rw [abs_mul, abs_of_nonneg (grid_weight_bounds n k).1, abs_sub_comm (liveMean ..)]
  have hr := mul_le_of_le_one_left (abs_nonneg (fluidLiveMean M (k/population n) M.likelihood -
    liveMean M.toSamplerData n ω k M.likelihood)) (grid_weight_bounds n k).2
  have hd := hdead k le_rfl
  have hδ := min_le_right (η/2) (ε/2)
  nlinarith [mul_nonneg (grid_weight_bounds n k).1 hε.le]


/-- Largest completed-event error in exact total evidence through the observation horizon. -/
def completedEvidenceError (M : Model d) (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  (Finset.range (completed n H+1)).sup' Finset.nonempty_range_add_one
    (fun k => |total M.toSamplerData n ω k - M.evidence|)

private theorem le_completedEvidenceError (M : Model d) {H : ℝ} (n : ℕ) (ω : Noise M.toSamplerData n)
    {k : ℕ} (hk : k ≤ completed n H) :
    |total M.toSamplerData n ω k - M.evidence| ≤ completedEvidenceError M H n ω :=
  Finset.le_sup' (fun j => |total M.toSamplerData n ω j - M.evidence|)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- Uniform consistency of exact-width completed evidence under the physical row laws. -/
theorem completedEvidence_uniform_lln (M : Model d) {H : ℝ} (hH : 0 ≤ H) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ completedEvidenceError M H n ω})
      atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hctrl⟩ := completed_total_control M hε
  have hL : Continuous M.likelihood := by
    unfold Model.likelihood
    exact Real.continuous_exp.comp (((M.V_smooth.continuous.div_const 2).rpow_const
      (fun _ => Or.inr M.b_pos.le)).neg)
  let f : Point d →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup M.likelihood hL 1
    (fun x => by simpa [Real.norm_eq_abs,abs_of_pos (M.likelihood_pos x)] using M.likelihood_le_one x)
  have hmesh : Tendsto (fun n => 1/population n) atTop (𝓝 0) :=
    Filter.Tendsto.const_div_atTop (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop) _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (particleObservableLLN M hH f hδ) (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hmesh.eventually (Iio_mem_nhds hδ)] with n hn
  apply measure_mono
  intro ω hω
  by_contra hbad
  obtain ⟨k,hk,he⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_range_add_one (n := completed n H))
    (fun k => |total M.toSamplerData n ω k - M.evidence|)
  have hkH : k ≤ completed n H := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hN : 0 < population n := by unfold population; positivity
  have htime (j) (hj : j ≤ completed n H) : (j:ℝ)/population n ∈ Icc (0:ℝ) H :=
    ⟨div_nonneg (Nat.cast_nonneg _) hN.le, (div_le_iff₀ hN).mpr (by
      rw [mul_comm]; exact (Nat.cast_le.mpr hj).trans (Nat.floor_le (mul_nonneg hN.le hH)))⟩
  have hgood (j) (hj : j ≤ completed n H) :
      |remainingWeight n j - currentMass M n ω j| < δ ∧
      |fluidLiveMean M (j/population n) M.likelihood - liveMean M.toSamplerData n ω j M.likelihood| < δ := by
    let t : ClockInterval H := ⟨_,htime j hj⟩
    have ht : completed n t = j := completed_grid n j
    have hr : r t = remainingWeight n j := by simp [t,r,remainingWeight,population,neg_div]
    constructor
    · apply lt_of_not_ge
      intro h
      exact hbad ⟨t,Or.inl (by simpa [ht,hr] using h)⟩
    · apply lt_of_not_ge
      intro h
      exact hbad ⟨t,Or.inr (Or.inr (Or.inr (Or.inr (by simpa [ht,t,f] using h))))⟩
  have hc := hctrl n k ω hn (fun j hj => (hgood j (hj.le.trans hkH)).1) (hgood k hkH).2
  exact hc.not_ge (he ▸ hω)

/-- Exact totals at any row-dependent indices bounded by the observation grid are consistent. -/
theorem completedEvidence_randomIndex_lln (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (K : (n : ℕ) → Noise M.toSamplerData n → ℕ) (hK : ∀ n ω, K n ω ≤ completed n H)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ |total M.toSamplerData n ω (K n ω)-M.evidence|})
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (completedEvidence_uniform_lln M hH hε) (fun _ => bot_le)
  exact fun n => measure_mono fun ω hω => hω.trans (le_completedEvidenceError M n ω (hK n ω))


private theorem measurable_completedEvidenceError (M : Model d) (H : ℝ) (n : ℕ) :
    Measurable (completedEvidenceError M H n) :=
  Finset.measurable_range_sup'' fun j _ => (continuous_abs.measurable.comp
    ((measurable_total M.toSamplerData n j).sub_const M.evidence))

private theorem completedEvidenceError_bounds (M : Model d) (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    completedEvidenceError M H n ω ∈ Icc (0:ℝ) 1 := by
  refine ⟨(abs_nonneg _).trans (le_completedEvidenceError M n ω (Nat.zero_le _)), ?_⟩
  apply Finset.sup'_le
  intro k _
  have hμ : liveMean M.toSamplerData n ω k M.likelihood ∈ Icc (0:ℝ) 1 := by
    constructor
    · exact div_nonneg (Finset.sum_nonneg fun _ _ => (M.likelihood_pos _).le) (by positivity)
    · apply (div_le_iff₀ (by positivity : 0 < (n+2 : ℝ))).mpr
      calc
        _ ≤ ∑ _ : Label n, (1 : ℝ) := Finset.sum_le_sum fun i _ => M.likelihood_le_one _
        _ = _ := by simp [Label]
  have hZ₀ : 0 ≤ M.evidence := integral_nonneg fun x => (M.likelihood_pos x).le
  have hZ₁ : M.evidence ≤ 1 := by
    simpa [Model.evidence] using integral_mono M.integrable_likelihood (integrable_const (1:ℝ)) M.likelihood_le_one
  have hD := deadSum_bounds M n ω k
  have hv := (grid_weight_bounds n k).1
  change |deadSum M.toSamplerData n ω k + remainingWeight n k * liveMean M.toSamplerData n ω k M.likelihood -
    M.evidence| ≤ 1
  exact abs_le.mpr ⟨by linarith [mul_nonneg hv hμ.1, hD.1],
    by linarith [mul_le_of_le_one_right hv hμ.2,hD.2]⟩

/-- The maximum exact-width evidence error through the observation horizon tends to zero in mean. -/
theorem completedEvidence_uniform_L1 (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    Tendsto (fun n => ∫ ω, completedEvidenceError M H n ω ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
    ha.trans_le (integral_nonneg fun ω => (completedEvidenceError_bounds M H n ω).1), ?_⟩
  intro b hb
  let A n := {ω | b/2 ≤ completedEvidenceError M H n ω}
  have hprob : Tendsto (fun n => (runLaw M.toSamplerData n).real (A n)) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero,Function.comp_def,A,measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (completedEvidence_uniform_lln M hH (half_pos hb))
  filter_upwards [hprob.eventually (Iio_mem_nhds (half_pos hb))] with n hn
  have hA : MeasurableSet (A n) := measurableSet_le measurable_const (measurable_completedEvidenceError M H n)
  let μ := runLaw M.toSamplerData n
  have hmaj : ∀ ω, completedEvidenceError M H n ω ≤ b/2 + (A n).indicator (fun _ => (1:ℝ)) ω := by
    intro ω
    by_cases h : ω ∈ A n
    · rw [indicator_of_mem h]
      linarith [(completedEvidenceError_bounds M H n ω).2]
    · rw [indicator_of_notMem h, add_zero]
      exact le_of_lt (lt_of_not_ge h)
  have hi := (integrable_const (μ := μ) (1:ℝ)).indicator hA
  have hbd := integral_mono_of_nonneg (ae_of_all μ fun ω => (completedEvidenceError_bounds M H n ω).1)
    ((integrable_const (b/2)).add hi) (ae_of_all μ hmaj)
  simp only [Pi.add_apply] at hbd
  rw [integral_add (integrable_const _) hi, integral_const, integral_indicator hA, setIntegral_const] at hbd
  simp [μ,smul_eq_mul] at hbd
  exact hbd.trans_lt (by linarith)

private theorem measurable_total_randomIndex (D : SamplerData d) (n : ℕ) (K : Noise D n → ℕ)
    (hm : Measurable K) : Measurable (fun ω => total D n ω (K ω)) :=
  (measurable_from_prod_countable_left (f := fun p : Noise D n × ℕ => total D n p.1 p.2)
    (measurable_total D n)).comp (measurable_id.prodMk hm)

/-- L¹ consistency at arbitrary measurable random event indices bounded by the observation grid. -/
theorem completedEvidence_randomIndex_L1 (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    (K : (n : ℕ) → Noise M.toSamplerData n → ℕ) (hm : ∀ n, Measurable (K n))
    (hK : ∀ n ω, K n ω ≤ completed n H) :
    Tendsto (fun n => ∫ ω, |total M.toSamplerData n ω (K n ω)-M.evidence| ∂runLaw M.toSamplerData n)
      atTop (𝓝 0) := by
  apply squeeze_zero (fun n => integral_nonneg fun ω => abs_nonneg _) _ (completedEvidence_uniform_L1 M hH)
  intro n
  have hi : Integrable (completedEvidenceError M H n) (runLaw M.toSamplerData n) :=
    (integrable_const (1:ℝ)).mono' (measurable_completedEvidenceError M H n).aestronglyMeasurable
      (ae_of_all _ fun ω => by simpa [Real.norm_eq_abs,abs_of_nonneg (completedEvidenceError_bounds M H n ω).1]
        using (completedEvidenceError_bounds M H n ω).2)
  have hmeas := measurable_total_randomIndex M.toSamplerData n (K n) (hm n)
  have hb (ω) := le_completedEvidenceError M n ω (hK n ω)
  have hreal : Measurable (fun ω => |total M.toSamplerData n ω (K n ω)-M.evidence|) :=
    continuous_abs.measurable.comp (hmeas.sub_const M.evidence)
  have hj : Integrable (fun ω => |total M.toSamplerData n ω (K n ω)-M.evidence|) (runLaw M.toSamplerData n) := by
    apply hi.mono' hreal.aestronglyMeasurable
    exact ae_of_all _ fun ω => by simpa [Real.norm_eq_abs] using hb ω
  exact integral_mono hj hi hb

end NestedSampling
