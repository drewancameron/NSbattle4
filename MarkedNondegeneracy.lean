module

public import MarkedAnchorTimeMesh
public import EvidenceLikelihoodVariance

/-! # Nondegeneracy of the signed G5.61 response

If the response has zero live variance, invariance of the finite Metropolis walk
makes its generator the strict cut of that response. The signed correction then
solves a homogeneous backward integral equation for almost every prior position. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace NestedSampling
open EvidenceBounds
variable {d : ℕ}

private theorem positiveGenerator_one' (M : Model d) (u : ℝ) :
    positiveGenerator M u (fun _ => 1) = cutTest M (r u) (fun _ => 1) := by
  have h : ∀ k : ℕ, (attemptTest M (r u))^[k] (fun _ => 1) = (fun _ => 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih]; exact funext (attemptTest_one M (r u))
  unfold positiveGenerator replacementTest
  rw [h]

private theorem positiveGenerator_eq_cut_of_const_ae (M : Model d) {u : ℝ} (hu : 0 < u)
    {g : Point d → ℝ} (hg : BB g) {a : ℝ}
    (ha : g =ᵐ[M.prior.restrict {x | M.mass x < r u}] fun _ => a) :
    positiveGenerator M u g =ᵐ[M.prior] cutTest M (r u) g := by
  let D := fun x => |g x-a|
  obtain ⟨B,bg⟩ := hg.bound
  have hD : Measurable D := continuous_abs.measurable.comp (hg.meas.sub_const a)
  have bd (x) : |D x| ≤ B + |a| := (abs_abs _).le.trans ((abs_sub ..).trans (add_le_add (bg x) le_rfl))
  have hm : Measurable (positiveGenerator M u D) :=
    (measurable_iterate_attemptTest M (r u) M.T hD).ite
      (measurableSet_lt M.measurable_mass measurable_const) measurable_const
  have hi : Integrable (positiveGenerator M u D) M.prior :=
    .of_bound hm.aestronglyMeasurable _ (ae_of_all _ (abs_positiveGenerator_le M u bd))
  have hnon (x) : 0 ≤ positiveGenerator M u D x := by
    obtain ⟨μ,_,hμ⟩ := positiveGenerator_measure M hu x
    rw [hμ D hD _ bd]
    exact integral_nonneg fun _ => abs_nonneg _
  have hz : ∫ x, positiveGenerator M u D x ∂M.prior = 0 := by
    change ∫ x, ({x | M.mass x < r u}.indicator (replacementTest M (r u) D)) x ∂M.prior = 0
    rw [integral_indicator (measurableSet_lt M.measurable_mass measurable_const),
      integral_replacementTest_restrict M _ hD bd]
    apply integral_eq_zero_of_ae
    filter_upwards [ha] with x hx
    simp [D,hx]
  have hd := (integral_eq_zero_iff_of_nonneg hnon hi).mp hz
  filter_upwards [hd, (ae_restrict_iff' (measurableSet_lt M.measurable_mass measurable_const)).mp ha] with x hx hax
  by_cases hcut : M.mass x < r u
  · obtain ⟨μ,hμ,hP⟩ := positiveGenerator_measure M hu x
    have hone := (hP _ measurable_const 1 (fun _ => (abs_one).le)).symm.trans
      (congrFun (positiveGenerator_one' M u) x)
    have hmass : μ.real univ = 1 := by simpa [cutTest,hcut] using hone
    have hga : (∫ y, g y ∂μ) = a := by
      have hd' : ∫ y, |g y-a| ∂μ = 0 := by rw [← hP D hD _ bd]; exact hx
      have hi' : Integrable g μ := .of_bound hg.meas.aestronglyMeasurable B (ae_of_all _ bg)
      have hzero := (integral_eq_zero_iff_of_nonneg (fun y => abs_nonneg (g y-a))
        (hi'.sub (integrable_const a)).abs).mp hd'
      calc
        _ = ∫ _ : Point d, a ∂μ := integral_congr_ae (hzero.mono fun y hy => sub_eq_zero.mp (abs_eq_zero.mp hy))
        _ = a := by simp [hmass]
    rw [hP _ hg.meas _ bg, hga, cutTest, ite_eq_left hcut, hax hcut]
  · simp [positiveGenerator,cutTest,hcut]

/-- A bounded solution of the homogeneous backward equation with a gate in
[0,1] vanishes. Iteration gives the factorial bound on the whole horizon. -/
private theorem backward_gate_zero {H C : ℝ} (hH : 0 ≤ H) {D A : ℝ → ℝ}
    (hb : ∀ s ∈ Icc 0 H, |D s| ≤ C)
    (hA : ∀ s ∈ Ioo 0 H, |A s| ≤ |D s|)
    (he : ∀ s ∈ Icc 0 H, D s = ∫ u in Ioo s H, A u) : D 0 = 0 := by
  have estimate (n : ℕ) : ∀ s ∈ Icc 0 H, |D s| ≤ C * ((H-s)^n / n.factorial) := by
    induction n with
    | zero => simpa using hb
    | succ n ih =>
      intro s hs
      rw [he s hs]
      apply abs_integral_le_integral_abs.trans
      let b := fun u : ℝ => C * ((H-u)^n / n.factorial)
      have hbc : Continuous b := by dsimp [b]; fun_prop
      have hi : IntegrableOn b (Ioo s H) := (intervalIntegrable_iff_integrableOn_Ioo_of_le hs.2).mp (hbc.intervalIntegrable s H)
      calc
        _ ≤ ∫ u in Ioo s H, b u := integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          hi ((ae_restrict_mem measurableSet_Ioo).mono fun u hu =>
            (hA u ⟨hs.1.trans_lt hu.1,hu.2⟩).trans (ih u ⟨hs.1.trans hu.1.le,hu.2.le⟩))
        _ = _ := by
          rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.2]
          dsimp only [b]
          rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_div,
            intervalIntegral.integral_comp_sub_left (fun u : ℝ => u^n), integral_pow]
          simp only [sub_self,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.factorial_succ,Nat.cast_mul,
            Nat.cast_add,Nat.cast_one, div_eq_mul_inv, mul_inv_rev]
          ring
  have ht := (Real.summable_pow_div_factorial H).tendsto_atTop_zero.const_mul C
  have hz : |D 0| ≤ 0 := le_of_tendsto_of_tendsto' tendsto_const_nhds
    (by simpa only [mul_zero] using ht) (fun n => by simpa using estimate n 0 ⟨le_rfl,hH⟩)
  exact abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))

private theorem correction_integrand (M : Model d) {φ : Point d → ℝ} (hφ : BB φ)
    {H s : ℝ} (hs : 0 < s) (hsH : s ≤ H) (x : Point d) :
    r s * markedForcing M φ s x + positiveGenerator M s (markedCorrection M φ s H) x =
      positiveGenerator M s (markedResponse M φ s H) x - r s * cutTest M (r s) φ x := by
  let ψ := markedResponse M φ s H
  obtain ⟨B,bφ⟩ := hφ.bound
  have hm : Measurable ψ := (boundedBorel_markedResponse M hφ
    (s := fun _ : Unit => s) measurable_const (fun _ => hs.le) (fun _ => hsH)).meas.comp
      (measurable_const (a := () ) |>.prodMk measurable_id)
  have bψ := abs_markedResponse_le M bφ hs.le hsH
  obtain ⟨μ,hμ,hP⟩ := positiveGenerator_measure M hs x
  have hi : Integrable ψ μ := .of_bound hm.aestronglyMeasurable _ (ae_of_all _ bψ)
  have hiφ : Integrable φ μ := .of_bound hφ.meas.aestronglyMeasurable _ (ae_of_all _ bφ)
  have hD : positiveGenerator M s (markedCorrection M φ s H) x =
      positiveGenerator M s ψ x - r s * positiveGenerator M s φ x := by
    rw [hP (markedCorrection M φ s H) (hm.sub (hφ.meas.const_mul _)) _ (abs_markedCorrection_le M bφ hs.le hsH),
      hP _ hm _ bψ,hP _ hφ.meas _ bφ]
    change ∫ y, ψ y - r s * φ y ∂μ = _
    rw [integral_sub hi (hiφ.const_mul _), integral_const_mul]
  rw [hD]
  unfold positiveGenerator markedForcing cutTest
  split_ifs <;> ring

/-- At every nonnegative terminal horizon, a bounded Borel mark that is
nonconstant under the prior has strictly positive G5.61 variance. -/
theorem markedLimitCov_pos_of_not_ae_const (M : Model d) {φ : Point d → ℝ}
    (hφ : BB φ) {H : ℝ} (hH : 0 ≤ H)
    (hn : ¬ ∃ a : ℝ, φ =ᵐ[M.prior] fun _ => a) : 0 < markedLimitCov M H φ H φ := by
  let U := fun s : ℝ => max 0 (min s H)
  have hU : Measurable U := measurable_const.max (measurable_id.min measurable_const)
  have heU (s : ℝ) (hs : s ∈ Icc 0 H) : U s = s := by simp [U,min_eq_left hs.2,max_eq_right hs.1]
  let ψ := fun s => markedResponse M φ (U s) H
  let D := fun s => markedCorrection M φ (U s) H
  have hψ := boundedBorel_markedResponse M hφ hU (fun s => le_max_left ..)
    (fun s => max_le hH (min_le_right ..))
  have hψs (s : ℝ) : BB (ψ s) := hψ.comp (measurable_const (a := s) |>.prodMk measurable_id)
  have h₂ (s : ℝ) (μ : Measure (Point d)) [IsFiniteMeasure μ] : MemLp (ψ s) 2 μ :=
    .of_bound (hψs s).meas.aestronglyMeasurable (hψs s).bound.choose (ae_of_all _ (hψs s).bound.choose_spec)
  let V := fun s => testCov (fluidLiveMean M s) (markedResponse M φ s H) (markedResponse M φ s H)
  have hV (s : ℝ) (hs : s ∈ Icc 0 H) : V s = variance (ψ s) (trimmedLaw M s) := by
    let := trimmedLaw_probability M hs.1
    have h := liveVariance_eq M hs.1 (h₂ s (trimmedLaw M s))
    simpa only [ψ,heU s hs] using h
  have hvpos : 0 ≤ᵐ[volume.restrict (Ioo 0 H)] V :=
    (ae_restrict_mem measurableSet_Ioo).mono fun s hs => (hV s ⟨hs.1.le,hs.2.le⟩).symm ▸ variance_nonneg _ _
  have he0 : U 0 = 0 := heU 0 ⟨le_rfl,hH⟩
  have hg : markedLimitCov M H φ H φ = variance (ψ 0) M.prior + ∫ s in Ioo 0 H, V s := by
    rw [markedLimitCov_eq_response M hφ hφ hH hH, min_self, variance_eq_sub (h₂ 0 M.prior)]
    simp only [ψ, he0, testCov, sq, Pi.mul_apply, V]
  by_contra! hzero
  have hi0 := integral_nonneg_of_ae hvpos
  have hvar0 : variance (ψ 0) M.prior = 0 := by linarith [variance_nonneg (ψ 0) M.prior]
  have hv0 : ∫ s in Ioo 0 H, V s = 0 := by linarith [variance_nonneg (ψ 0) M.prior]
  have hvi : IntegrableOn V (Ioo 0 H) := by
    simpa only [min_self] using integrableOn_markedResponse_birthCov M hφ hφ hH hH
  have hzeroV := (integral_eq_zero_iff_of_nonneg_ae hvpos hvi).mp hv0
  let P := fun s => positiveGenerator M (U s) (ψ s)
  let C := fun s => cutTest M (r (U s)) (ψ s)
  have hP : Measurable (Function.uncurry P) := measurable_positiveGenerator_family M hU hψ.meas
  have hC : Measurable (Function.uncurry C) := (hψ.cut M hU).meas
  have htime : ∀ᵐ s ∂volume.restrict (Ioo 0 H), P s =ᵐ[M.prior] C s := by
    filter_upwards [hzeroV,ae_restrict_mem measurableSet_Ioo] with s hz hs
    let := trimmedLaw_probability M hs.1.le
    have hvz : variance (ψ s) (trimmedLaw M s) = 0 := (hV s ⟨hs.1.le,hs.2.le⟩).symm.trans hz
    have hconst := ae_eq_integral_of_variance_eq_zero (h₂ s (trimmedLaw M s)) hvz
    have ha : ψ s =ᵐ[M.prior.restrict {x | M.mass x < r s}] fun _ => ∫ y, ψ s y ∂trimmedLaw M s :=
      (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_ne_zero_iff.mpr
        (inv_pos.mpr (Real.exp_pos _)))).mp hconst
    simpa only [P,C, heU s ⟨hs.1.le,hs.2.le⟩] using positiveGenerator_eq_cut_of_const_ae M hs.1 (hψs s) ha
  have hspace : ∀ᵐ x ∂M.prior, ∀ᵐ s ∂volume.restrict (Ioo 0 H), P s x = C s x :=
    (Measure.ae_ae_comm (p := fun s x => P s x = C s x) (measurableSet_eq_fun hP hC)).mp htime
  obtain ⟨B,bφ⟩ := hφ.bound
  apply hn
  refine ⟨∫ x, ψ 0 x ∂M.prior, ?_⟩
  filter_upwards [hspace,ae_eq_integral_of_variance_eq_zero (h₂ 0 M.prior) hvar0] with x hx hinit
  let A := fun s => cutTest M (r s) (D s) x
  have hz : D 0 x = 0 := by
    apply backward_gate_zero hH (D := fun s => D s x) (A := A)
    · intro s hs
      exact abs_markedCorrection_le M bφ (le_max_left ..) (max_le hH (min_le_right ..)) x
    · intro s hs
      dsimp [A,cutTest]
      split_ifs <;> simp
    · intro s hs
      rw [show D s x = markedCorrection M φ s H x by dsimp only [D]; rw [heU s hs],
        markedCorrection_eq_integral hφ.meas bφ M hs.1 hs.2]
      apply integral_congr_ae
      have hx' := hx.filter_mono (ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left hs.1) le_rfl))
      filter_upwards [hx',ae_restrict_mem measurableSet_Ioo] with v hv hvs
      have hvH : v ∈ Icc 0 H := ⟨hs.1.trans hvs.1.le,hvs.2.le⟩
      rw [correction_integrand M hφ (hs.1.trans_lt hvs.1) hvs.2.le]
      dsimp only [P,C,ψ] at hv
      rw [heU v hvH] at hv
      rw [hv]
      simp only [A,D,heU v hvH,markedCorrection,cutTest]
      split_ifs <;> ring
  dsimp only [D,ψ,markedCorrection] at hz hinit
  rw [he0] at hz hinit
  change φ x = ∫ y, markedResponse M φ (U 0) H y ∂M.prior
  rw [he0]
  simpa [r] using (sub_eq_zero.mp hz).symm.trans hinit

end NestedSampling
