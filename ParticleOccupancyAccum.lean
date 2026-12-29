module

public import ParticleMeshCutoff
public import RefreshGaussianRows

/-! # Accumulated physical cutoffs in the occupancy window

One high-probability event controls every window, even when the extra
time is unbounded. The average cutoff through twice the population
logarithm bounds every later cutoff by monotonicity. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Set Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {C D R b : ℝ}

/-- End of the entry window for a strict cut. -/
def occupancyStart (n : ℕ) (R : ℝ) := completed n (2 + R / 4)

/-- End of the deterministic interval used to amplify the count. -/
def occupancyEnd (n : ℕ) (R b : ℝ) := completed n (log (population n) + R / 2 - b)

private theorem log_pop_top :
    Tendsto (fun n => log (population n)) atTop atTop :=
  Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)

theorem occupancy_factor (n : ℕ) (b D : ℝ) (hC : 0 < C) (hR : 1 ≤ R) :
    let j := occupancyStart n R
    let k := occupancyEnd n R b
    population n * exp (-((k:ℝ)-j)/population n + C*(D+R/(8*C))) ≤
      exp (3+b+C*D-R/8) := by
  intro j k
  have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := zero_lt_one.trans_le hn
  have hj : (j:ℝ) ≤ population n * (2+R/4) := Nat.floor_le
    (mul_nonneg hp.le (by linarith only [hR]))
  have hk : population n * (log (population n) + R/2 - b) < (k:ℝ)+1 :=
    Nat.lt_floor_add_one _
  conv_lhs => lhs; rw [← exp_log hp]
  rw [← exp_add,exp_le_exp,mul_add C,show C * (R / (8*C)) = R/8 by field_simp,
    ← le_sub_iff_add_le',← le_sub_iff_add_le,div_le_iff₀ hp]
  linarith only [hj,hk,hn]

theorem occupancy_clearance_window (b D : ℝ) (hC : 0 < C) :
    ∀ᶠ n in atTop, ∀ R : ℝ, 1 ≤ R →
      let j := occupancyStart n R
      let k := occupancyEnd n R b
      j ≤ k ∧ population n * exp (-((k:ℝ)-j)/population n + C*(D+R/(8*C))) ≤
        exp (3+b+C*D) := by
  filter_upwards [log_pop_top.eventually (eventually_ge_atTop (b+2))] with n hn
  intro R hR j k
  have hp : 0 < population n := by unfold population; positivity
  exact ⟨Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith only [hn,hR] :
    2 + R/4 ≤ log (population n) + R/2 - b) hp.le),
    (occupancy_factor n b D hC hR).trans (exp_le_exp.mpr (by linarith only [hR]))⟩

private theorem meshEnd_lower (n : ℕ) :
    2 * log (population n) ≤ (meshEnd n : ℝ) / population n := by
  have hn : 0 < population n := by unfold population; positivity
  rw [le_div_iff₀' hn,meshEnd,Nat.cast_add,Nat.cast_one]
  exact (Nat.lt_floor_add_one _).le

private theorem mass_after_mesh (S : RefreshSchedule M) {n : ℕ} (ω : Noise M.toSamplerData n)
    (hC : 0 < C) (hD : 0 < D) (hn : 2*C*D ≤ log (population n))
    (hs : ∑ i ∈ Finset.range (meshEnd n), S.currentMass n ω i / population n ≤ D) :
    S.currentMass n ω (meshEnd n) ≤ 1/(4*C) := by
  have hp : 0 < population n := by unfold population; positivity
  let q := S.currentMass n ω (meshEnd n)
  have hq : 0 ≤ q := (S.currentMass_bounds ..).1
  have he : (meshEnd n : ℝ) / population n * q ≤ D := by
    have h := (Finset.sum_le_sum (s := Finset.range (meshEnd n)) fun i hi =>
      div_le_div_of_nonneg_right (S.antitone_currentMass n ω (Finset.mem_range.mp hi).le)
        hp.le).trans hs
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_div_assoc,← div_mul_eq_mul_div] at h
    exact h
  have h := (mul_le_mul_of_nonneg_right
    (show 4*C*D ≤ (meshEnd n : ℝ) / population n by
      linarith only [meshEnd_lower n,hn]) hq).trans he
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hD
  change D * (q * (4*C)) ≤ D * 1
  linarith only [h]

private theorem accumulated_bound (S : RefreshSchedule M) {n : ℕ} (ω : Noise M.toSamplerData n)
    (hC : 0 < C) (hD : 0 < D) (hn : 2*C*D ≤ log (population n))
    (hs : ∑ i ∈ Finset.range (meshEnd n), S.currentMass n ω i / population n ≤ D)
    (hR : 1 ≤ R) (hb : 0 ≤ b) (j : ℕ) :
    ∑ i ∈ Finset.Ico j (occupancyEnd n R b), S.currentMass n ω i / population n ≤
      D + R/(8*C) := by
  let k := completed n (log (population n)+R/2)
  let l := meshEnd n
  let u := max k l
  have hlu : l ≤ u := le_max_right ..
  have hp : 0 < population n := by unfold population; positivity
  have hR' : 0 ≤ R := zero_le_one.trans hR
  have ht : occupancyEnd n R b ≤ k := Nat.floor_mono
    (mul_le_mul_of_nonneg_left (sub_le_self _ hb) hp.le)
  have hsub : Finset.Ico j (occupancyEnd n R b) ⊆ Finset.range u := by
    intro i hi
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hi).2.trans_le (ht.trans (le_max_left ..)))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ =>
    div_nonneg (S.currentMass_bounds n ω i).1 hp.le)).trans ?_
  have hlen : ((u:ℝ) - l) / population n ≤ R/2 := by
    rw [sub_div,sub_le_iff_le_add]
    have hlog : 0 ≤ log (population n) := (by positivity : 0 ≤ 2*C*D).trans hn
    rw [show u = max k l from rfl,Nat.cast_max,← max_div_div_right hp.le]
    refine max_le ?_ (le_add_of_nonneg_left (by positivity))
    have hkt : (k:ℝ) / population n ≤ log (population n)+R/2 :=
      (div_le_iff₀' hp).mpr (Nat.floor_le (by positivity))
    linarith only [hkt,show 2 * log (population n) ≤ (l:ℝ) / population n from
      meshEnd_lower n,hlog]
  have hq := mass_after_mesh S ω hC hD hn hs
  have htail : ∑ i ∈ Finset.Ico l u, S.currentMass n ω i / population n ≤ R/(8*C) := by
    refine (Finset.sum_le_sum fun i hi => div_le_div_of_nonneg_right
      ((S.antitone_currentMass n ω (Finset.mem_Ico.mp hi).1).trans hq) hp.le).trans ?_
    rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub hlu,
      ← mul_div_assoc,← div_mul_eq_mul_div]
    exact (mul_le_mul_of_nonneg_right hlen (by positivity : 0 ≤ 1/(4*C))).trans_eq (by ring)
  rw [Finset.sum_Ico_eq_sub _ hlu] at htail
  exact (sub_le_iff_le_add'.mp htail).trans (add_le_add hs le_rfl)

/-- A single exceptional set for all deterministic occupancy windows.
No growth bound on the extra time R is needed. -/
theorem occupancy_accumulated (M : Model d) (hC : 0 < C) :
    ∃ D : ℝ, 0 ≤ D ∧ Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | ∃ R b : ℝ, 1 ≤ R ∧ 0 ≤ b ∧ D + R/(8*C) <
        ∑ i ∈ Finset.Ico (occupancyStart n R) (occupancyEnd n R b),
          currentMass M n ω i / population n}) atTop (𝓝 0) := by
  let S := RefreshSchedule.gaussian M
  obtain ⟨c,hc,hq⟩ := meshCutoff_tail S (RefreshSchedule.gaussian_reversible M)
  let D := 2 * (1+1/c)
  have hD : 0 < D := by unfold D; positivity
  refine ⟨D,hD.le,tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hq (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩
  filter_upwards [log_pop_top.eventually (eventually_ge_atTop (2*C*D))] with n hn
  refine measureReal_mono ?_
  rintro ω ⟨R,b,hR,hb,hbad⟩
  refine ⟨0,meshEnd n,Nat.zero_le _,le_rfl,?_⟩
  simp only [Nat.cast_zero,zero_div,mul_zero,neg_zero,exp_zero,mul_one,Nat.Ico_zero_eq_range]
  by_contra! hs
  apply hbad.not_ge
  simpa only [S,RefreshSchedule.gaussian_currentMass] using
    accumulated_bound S ω hC hD hn hs hR hb (occupancyStart n R)

end ParticleReview.Shrinking
