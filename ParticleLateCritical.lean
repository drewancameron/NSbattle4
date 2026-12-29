module

public import ParticleLateCriticalPrefix
import ParticleLateTransferChar

/-! # Vanishing total fluctuations for marks near the peak

For a vanishing mass cut, allow any deterministic unit-bounded measurable
mark supported inside it. First choose a fixed prefix making all later
increments small uniformly in the tests. Then use the depth-one modulus
on that prefix. The supremum over every completed event is inside L².
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {H ε η : ℝ} {a : ℕ → ℝ}

private theorem inner_modulus_small (S : RefreshSchedule M) (hrev : S.Reversible)
    (hH : 0 ≤ H) (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, ∀ {f : Point d → ℝ}, Measurable f →
      (∀ x, |f x| ≤ 1) →
      L2Cap (runLaw M.toSamplerData n) (S.wordRecordModulus (fun _ : Fin 1 => f) 1 n H b) ε := by
  obtain ⟨C,_,hC⟩ := S.wordDifferenceRecord_modulus (m := 1) hrev hH
  let A := C*((1:ℕ)+1:ℝ)^2
  have hσ : Tendsto (fun b => wordDifferenceRadius M 1 b) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa [wordDifferenceRadius] using (tendsto_const_nhds (x := (1:ℝ))).min
      ((h.const_mul (2^(M.T+1)-1)).sqrt)
  have hψ : Tendsto (fun b => A*sourcePsi (wordDifferenceRadius M 1 b)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [Function.comp_def,sourcePsi,zero_mul,mul_zero] using
      (continuousAt_sourcePsi_zero.tendsto.comp hσ).const_mul A
  have hp : ∀ᶠ b in 𝓝[>] (0:ℝ), 0 < b := self_mem_nhdsWithin
  obtain ⟨b,hb,hlt⟩ := (hp.and (hψ.eventually_lt_const hε)).exists
  have hlim : Tendsto (fun n => A*(sourcePsi (wordDifferenceRadius M 1 b) + sourceRho n))
      atTop (𝓝 (A*sourcePsi (wordDifferenceRadius M 1 b))) := by
    simpa only [add_zero] using (tendsto_sourceRho.const_add
      (sourcePsi (wordDifferenceRadius M 1 b))).const_mul A
  refine ⟨b,hb,?_⟩
  filter_upwards [hlim.eventually_lt_const hlt] with n hn
  intro f hf bf
  have hx := hC (fun _ : Fin 1 => f) (fun _ => hf) (fun _ => bf) 1 n b (le_of_lt hb)
  exact ⟨_,hx.1,hx.2.trans hn.le,fun _ => le_rfl⟩

/-- All event counts on the same stream, including initialization.
The test can vary with the row and is chosen outside the row norm. -/
theorem gaussian_small_cut_root (M : Model d) (ha : Tendsto a atTop (𝓝 0))
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      (∀ x, a n ≤ M.mass x → f x = 0) →
      ∃ U : Noise M.toSamplerData n → ℝ, MemLp U 2 (runLaw M.toSamplerData n) ∧
        lpNorm U 2 (runLaw M.toSamplerData n) ≤ ε ∧ ∀ ω k,
          Real.sqrt (population n) *
            |gridTotal (.gaussian M) f n ω k - ∫ x, f x ∂M.prior| ≤ U ω := by
  let S := RefreshSchedule.gaussian M
  let e := ε/7
  have he : 0 < e := by unfold e; positivity
  obtain ⟨D,_,hd⟩ := gaussian_late_rate M 1
  have ht : Tendsto (fun l : ℕ => D * Real.exp (-(l:ℝ)/2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_div',mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ) < 2))).const_mul D
  obtain ⟨l,hl,hl'⟩ := (hd.and (ht.eventually_lt_const he)).exists
  have h0 : 0 ≤ (l:ℝ) := Nat.cast_nonneg _
  obtain ⟨b,hb,hm⟩ := inner_modulus_small S (RefreshSchedule.gaussian_reversible M) h0 he
  let u := min (b/2) (r l/2)
  have hu : 0 < u := lt_min (half_pos hb) (half_pos (Real.exp_pos _))
  have hub : u < b := (min_le_left ..).trans_lt (half_lt_self hb)
  have hul : u ≤ r l/2 := min_le_right ..
  have hu' : u ∈ Icc (0:ℝ) 1 :=
    ⟨hu.le,hul.trans ((half_le_self (Real.exp_pos _).le).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr h0)))⟩
  filter_upwards [hm,ha.eventually_lt_const hu] with n hn hna
  intro f hf bf hs
  have hs' (x) (hx : u ≤ M.mass x) := hs x (hna.le.trans hx)
  let q := Real.sqrt (population n)
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have ht' : Tendsto (fun K => q * (2*1*remainingWeight n K)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((remainingWeight_tendsto n).const_mul (2*1)).const_mul q
  obtain ⟨K,hK,hsmall⟩ := ((eventually_ge_atTop (completed n l)).and
    (ht'.eventually_lt_const he)).exists
  have hp := (hn hf bf).add ((hn (rankMark_measurable M u) (rankMark_bound M u)).mul
    (by norm_num : (0:ℝ) ≤ 4))
  have hbnd := (L2Cap.const _ he.le).add (((hl n K hf bf).weaken hl'.le).add hp)
  obtain ⟨U,hU,hU',h⟩ := hbnd
  refine ⟨U,hU,hU'.trans (by unfold e; linarith),fun ω i => ?_⟩
  let T := gridTotal S f n ω
  let m := ∫ x, f x ∂M.prior
  have htr : q * |T i - T (min i K)| ≤ e := by
    rcases le_total i K with hi|hi
    · simpa only [min_eq_left hi,sub_self,abs_zero,mul_zero] using he.le
    rw [min_eq_right hi]
    exact (mul_le_mul_of_nonneg_left (gridTotal_tail S bf n ω hi) hq).trans hsmall.le
  apply le_trans _ (h ω)
  change q * |T i - m| ≤ _
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (T (min i K)) _) hq).trans
  rw [mul_add]
  refine add_le_add htr ?_
  rcases le_total (min i K) (completed n l) with hi|hi
  · exact (inner_total_modulus S hf bf hs' hu' hub h0 hul ω hi).trans
      (le_add_of_nonneg_left ((abs_nonneg _).trans (le_lateGap S bf ω le_rfl hK)))
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (T (completed n l)) _) hq).trans
  rw [mul_add]
  have hg := le_lateGap S bf ω hi (min_le_right i K)
  rw [abs_mul,abs_of_nonneg hq] at hg
  exact add_le_add hg (inner_total_modulus S hf bf hs' hu' hub h0 hul ω le_rfl)

/-- Small-support probability estimate, uniform over every completed
event on the same row and valid for every deterministic signed test. -/
theorem gaussian_small_cut (M : Model d) (ha : Tendsto a atTop (𝓝 0))
    (hε : 0 < ε) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      (∀ x, a n ≤ M.mass x → f x = 0) →
      (runLaw M.toSamplerData n).real {ω | ∃ k : ℕ, ε ≤ Real.sqrt (population n) *
        |gridTotal (.gaussian M) f n ω k - ∫ x, f x ∂M.prior|} ≤ η := by
  filter_upwards [gaussian_small_cut_root M ha (mul_pos hε hη)] with n hn
  intro f hf bf hs
  obtain ⟨U,hu,hb,h⟩ := hn hf bf hs
  refine le_trans (measureReal_mono (μ := runLaw M.toSamplerData n)
    (s₂ := {ω | ε ≤ ‖U ω‖}) ?_ (measure_ne_top _ _)) ?_
  · rintro ω ⟨k,hk⟩
    exact hk.trans ((h ω k).trans (le_abs_self _))
  · apply le_of_mul_le_mul_left _ hε
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (hu.integrable (by norm_num)).norm ε).trans ((late_integral_norm_le hu).trans hb)

end ParticleReview.Shrinking
