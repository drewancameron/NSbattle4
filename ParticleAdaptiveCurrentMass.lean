module

public import ParticleAdaptiveCurrentCut
public import ParticleAdaptiveGridExpansion
public import ParticleAdaptiveLocalStrip

/-! # G5.21 and G5.44 for the adaptive current mass

At a partial cell, hold the current mass fixed while advancing the centered
record to the observation time. Then compare the two strict cuts there.
The grid identity retains every tied boundary label. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M) {H c C : ℝ}

/-- One bound on the whole run, including the initial maximum and the final cell. -/
def currentMassEnvelope (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  supError H (S.currentCutGap n (fun _ => 1)) ω + S.gridTrimEnvelope n H ω +
    (3 + 2*(1+H))/sqrt (population n)

theorem measurable_currentMassEnvelope (n : ℕ) (hH : 0 ≤ H) :
    Measurable (S.currentMassEnvelope n H) := by
  have hgrid : Measurable (S.gridTrimEnvelope n H) :=
    (((S.measurable_scaledCurrentCutoffGrid n H).pow_const 2).const_mul _).add
      ((S.measurable_historicalAtomMaximum n ⌈population n*H⌉₊).const_mul _)
  exact ((S.measurable_supError_currentCutGap (f := fun _ => 1)
    measurable_const (fun _ => abs_one.le) n hH).add hgrid).add_const _

/-- G4.47 on a single physical run. The cutoff is the maximum after exactly
⌊Ns⌋ replacements, whereas the historical record includes the fractional birth. -/
theorem currentMass_error_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {s : ℝ} (hs : s ∈ Icc 0 H) :
    |sqrt (population n) * (S.currentMass n ω (completed n s) - r s) +
      r s * S.centeredRecord n ω s (cutTest M (r s) (fun _ => 1))| ≤
      S.currentMassEnvelope n H ω := by
  let N := population n
  let j := completed n s
  let u := (j:ℝ)/N
  let q := S.currentMass n ω j
  let χ := fun a => cutTest M a (fun _ => 1)
  let X := fun t a => S.centeredRecord n ω t (χ a)
  let E := S.gridTrimRemainder n ω j (fun _ => 1)
  let A := supError H (S.currentCutGap n (fun _ => 1)) ω
  have hH := hs.1.trans hs.2
  have hN : 0 < N := by unfold N population; positivity
  have hw := sqrt_pos.mpr hN
  have hu : 0 ≤ u := by unfold u; positivity
  have hj : j ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2 hN.le)
  have hr : r u - r s ∈ Icc 0 (1/N) := by
    simpa only [remainingWeight,r,u,N,j,population,neg_div] using remainingWeight_sub_r_bounds n hs.1
  have hpair : |X s q - X s (r s)| ≤ A :=
    S.le_supError_currentCutGap (f := fun _ => 1) measurable_const (fun _ => abs_one.le) n ω hs
  have ht : |X u q - X s q| ≤ 2/sqrt N := by
    obtain ⟨hm,hb⟩ := movingCut_test_bound M (f := fun _ => 1) measurable_const
      (fun _ => abs_one.le) q
    simpa only [mul_one] using S.abs_centeredRecord_cell_le n ω hs.1 hm hb
  have hd : |(r u-r s)*(sqrt N-X s (r s))| ≤ (1+2*(1+H))/sqrt N := by
    have hX := S.movingCutRecord_bound n (f := fun _ => 1) measurable_const
      (fun _ => abs_one.le) ω (⟨s,hs⟩ : ClockInterval H) (r s)
    rw [abs_mul,abs_of_nonneg hr.1]
    refine (mul_le_mul hr.2 ((abs_sub ..).trans (add_le_add le_rfl hX)) (abs_nonneg _)
      (by positivity)).trans_eq ?_
    rw [abs_of_pos hw,mul_one]
    change 1/N * (sqrt N + 2*sqrt N*(1+H)) = _
    field_simp
    rw [sq_sqrt hN.le]
  have hE : |E| ≤ S.gridTrimEnvelope n H ω := by
    simpa only [mul_one] using S.abs_gridTrimRemainder_le n ω hj hH
      (g := fun _ => 1) (fun _ => abs_one.le)
  have hq : sqrt N * (q-r u) = (-X u q - E)*r u :=
    (div_eq_iff (show r u ≠ 0 from (exp_pos _).ne')).mp (S.grid_quantile_exact n ω j)
  have hru : |r u| ≤ 1 := by rw [r,abs_of_pos (exp_pos _),exp_le_one_iff]; exact neg_nonpos.mpr hu
  change |sqrt N * (q-r s) + r s * X s (r s)| ≤ A + S.gridTrimEnvelope n H ω + (3+2*(1+H))/sqrt N
  rw [show sqrt N * (q-r s) + r s * X s (r s) =
      -((X s q - X s (r s)) + E + (X u q - X s q)) * r u +
      (r u-r s)*(sqrt N-X s (r s)) by linear_combination hq]
  refine (abs_add_le ..).trans ((add_le_add ?_ hd).trans_eq
    (show (A + S.gridTrimEnvelope n H ω + 2/sqrt N) + _ = _ by ring))
  rw [abs_mul,abs_neg]
  exact (mul_le_of_le_one_right (abs_nonneg _) hru).trans ((abs_add_le ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add hpair hE)) ht))

/-- The three errors vanish together on the selected physical row.
G5.20 handles the changing cut, G4.46 the grid trim and the full tied shell. -/
theorem currentMassEnvelope_moments_of_selects {P : Type} {W : WalkFamily M P}
    (E : S.Envelope H) (hsel : S.Selects W H) (hH : 0 ≤ H) :
    (∀ n, MemLp (S.currentMassEnvelope n H) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (S.currentMassEnvelope n H) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  obtain ⟨ha,hal⟩ := S.currentCutGap_moments (f := fun _ => 1)
    measurable_const (fun _ => abs_one.le) _ E hsel hH
  obtain ⟨he,hel⟩ := S.gridTrimEnvelope_moments _ E hsel 2 (by decide) hH
  norm_num only [Nat.cast_ofNat] at he hel
  let D (n) := (3+2*(1+H))/sqrt (population n)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hd : Tendsto D atTop (𝓝 0) := Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) _
  have hlim := (hal.add hel).add hd
  simp only [add_zero] at hlim
  refine ⟨fun n => ((ha n).add (he n)).add (memLp_const (D n)),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => lpNorm_nonneg) ?_⟩
  intro n
  apply (lpNorm_add_le ((ha n).add (he n)) (g := fun _ => D n) (by norm_num)).trans
  refine add_le_add (lpNorm_add_le (ha n) (by norm_num)) ?_
  simp [Real.norm_of_nonneg (show 0 ≤ D n by unfold D; positivity)]

variable (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
include hc hcC hS

/-- The three errors vanish together on either algorithm's own row.
G5.20 handles the changing cut, G4.46 the grid trim and the full tied shell. -/
theorem currentMassEnvelope_moments (hH : 0 ≤ H) :
    (∀ n, MemLp (S.currentMassEnvelope n H) 2 (runLaw M.toSamplerData n)) ∧
    Tendsto (fun n => lpNorm (S.currentMassEnvelope n H) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  obtain ⟨E,hsel⟩ := S.movingCut_inputs κ hc hcC hS hH
  exact S.currentMassEnvelope_moments_of_selects E hsel hH

end ParticleReview.AdaptiveRule
