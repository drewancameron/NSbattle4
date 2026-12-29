module

public import ParticleBandSurvival
public import ParticleBandHazard
public import ParticleBandPrefix
public import ParticleBandPreCut
public import ParticleBandArrival
public import ParticleBandGeometric
public import ParticleBandLength
public import ParticleFinePrefix

/-! # First visits to Borel sets near the crossing above the mesh

Up to one sweep before the inverse tolerance clock, the maximum stays
above twice the crossing rank with probability tending to one. For a
finite entrance budget the remaining sweeps have vanishing chance of
producing the first visit. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {τ c : ℝ} {x : Point d}
  {A : ℕ → Set (Point d)}

theorem band_pre_geometric (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hτ : Tendsto (fun n => population n * M.prior.real (A n) * log (1 / δ n)) atTop (𝓝 τ))
    (hc : 0 < c) (J : ℕ) :
    Tendsto (fun n => (1 - c * M.prior.real (A n))^(bandPre n (δ n) - completed n J))
      atTop (𝓝 (exp (-(c*τ)))) := by
  have h := band_geometric (band_length_large hδ hd)
    (p := fun n => M.prior.real (A n)) (fun _ => measureReal_nonneg)
    (hτ.congr (fun _ => by ring)) hc zero_lt_one (band_start_ratio hδ hd J)
  simp only [mul_one] at h
  exact h.congr fun n => by rw [bandPre_eq,Nat.sub_sub,add_comm (n+2)]

theorem band_pre_prefix (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hA : ∀ n, MeasurableSet (A n)) (hs : ∀ᶠ n in atTop, ∀ y ∈ A n, M.mass y < 2*r (t n))
    (hτ : Tendsto (fun n => population n * M.prior.real (A n) * log (1 / δ n)) atTop (𝓝 τ))
    (J₀ : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ E : Set (Noise M.toSamplerData n),
      MeasurableSet[deletionSigma M.toSamplerData n (completed n J₀)] E →
      let μ := runLaw M.toSamplerData n
      |μ.real (E ∩ occupancyMissed M (A n) n (bandPre n (δ n))) -
        exp (-(fineRate M x * τ)) * μ.real E| < η := by
  let c := fineRate M x
  have hc : 0 < c := fineRate_pos M x
  have hzero : Tendsto (fun n => 2 * r (t n)) atTop (𝓝 0) := by
    simpa using (band_rank_zero M hδ hd ht).const_mul 2
  have hsmall : ∀ᶠ n in atTop, ∀ y ∈ A n, M.mass y < r 1 := by
    filter_upwards [hs,hzero.eventually_lt_const (show 0 < r 1 from exp_pos _)] with n hn ht'
    exact fun y hy => (hn y hy).trans ht'
  have hmass := band_mass_zero hδ hd hτ
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hp : Tendsto (fun n => M.prior.real (A n)) atTop (𝓝 0) :=
    (hmass.div_atTop hN).congr fun n => mul_div_cancel_left₀ _
      (by unfold population; positivity)
  have hu : 0 < η / 5 := by positivity
  let B := |τ| + 1
  have hb : 0 < B := by unfold B; positivity
  let ε := min (c/2) (η/5/B)
  have he : 0 < ε := lt_min (half_pos hc) (by positivity)
  have he' : ε < c := (min_le_left ..).trans_lt (half_lt_self hc)
  have hb' : τ < B := (le_abs_self τ).trans_lt (lt_add_one _)
  obtain ⟨b,hb0,haz⟩ := band_hazard M hx he
  obtain ⟨J,hJ,hq⟩ := fine_prefix_compact M hb0 J₀
  have hg := band_pre_geometric M hδ hd hτ hc J
  have hpc := hp.const_mul (c+ε)
  rw [mul_zero] at hpc
  filter_upwards [hτ.eventually_le_const hb', hpc.eventually_le_const one_pos,
    hq.eventually_lt_const hu,(band_miss_prefix M hA hsmall hmass J).eventually_lt_const hu,
    (band_pre_cut M hδ hd hbig ht).eventually_lt_const hu,Metric.tendsto_nhds.mp hg _ hu,
    band_start_le hδ hd J,hs,(occupancy_log hδ hd).eventually_ge_atTop 0]
      with n hn hpc' hq' hp' hu' hg' hj hs' hl E hE
  intro μ
  have hj' : completed n J ≤ bandPre n (δ n) := by
    rw [bandPre_eq]
    omega
  have hr : 0 < 2*r (t n) := mul_pos two_pos (exp_pos _)
  have hle : completed n J₀ ≤ completed n J :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hJ)
      (by unfold population; positivity))
  have h := band_survival_prefix M (a := 2*r (t n)) (b := b) (hA n) hj'
    (deletionSigma_mono_index M n hle _ hE) he he' hpc'
    (fun _ _ _ _ _ => haz (hA n) hr hs')
  have hk : (bandPre n (δ n) : ℝ) ≤ population n * log (1 / δ n) := by
    rw [bandPre_eq]
    exact (Nat.cast_le.mpr (Nat.sub_le ..)).trans
      (Nat.floor_le (mul_nonneg (by unfold population; positivity) hl))
  have hw : (bandPre n (δ n) : ℝ) * (ε * M.prior.real (A n)) ≤ η / 5 := by
    refine (mul_le_mul_of_nonneg_right hk (mul_nonneg he.le measureReal_nonneg)).trans ?_
    rw [show population n * log (1 / δ n) * (ε * M.prior.real (A n)) =
      ε * (population n * M.prior.real (A n) * log (1 / δ n)) by ring]
    exact (mul_le_mul_of_nonneg_left hn he.le).trans ((le_div_iff₀ hb).mp (min_le_right ..))
  have hw' : ((bandPre n (δ n)-completed n J : ℕ) : ℝ) * (ε * M.prior.real (A n)) *
      μ.real E ≤ η / 5 :=
    (mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg he.le measureReal_nonneg)) measureReal_le_one).trans
      ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le ..))
        (mul_nonneg he.le measureReal_nonneg)).trans hw)
  rw [Real.dist_eq] at hg'
  let g := (1-c*M.prior.real (A n))^(bandPre n (δ n)-completed n J)
  have hgp : |g * μ.real E - exp (-(c * τ)) * μ.real E| < η / 5 := by
    rw [← sub_mul,abs_mul,abs_of_nonneg (measureReal_nonneg (μ := μ) (s := E))]
    exact (mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one).trans_lt hg'
  refine (abs_sub_le _ (g * μ.real E) _).trans_lt (lt_of_le_of_lt (add_le_add h le_rfl) ?_)
  exact (add_lt_add (add_lt_add (add_lt_add (add_lt_add_of_le_of_lt hw' hq') hp') hu')
    hgp).trans_eq (by ring)

theorem band_pre_miss (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hA : ∀ n, MeasurableSet (A n)) (hs : ∀ᶠ n in atTop, ∀ y ∈ A n, M.mass y < 2*r (t n))
    (hτ : Tendsto (fun n => population n * M.prior.real (A n) * log (1 / δ n)) atTop (𝓝 τ)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      (occupancyMissed M (A n) n (bandPre n (δ n)))) atTop (𝓝 (exp (-(fineRate M x * τ)))) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  filter_upwards [band_pre_prefix M hx hδ hd hbig ht hA hs hτ 0 hη] with n hn
  simpa only [univ_inter,probReal_univ,mul_one,Real.dist_eq] using hn univ MeasurableSet.univ

end ParticleReview.Shrinking
