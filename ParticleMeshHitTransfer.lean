module

public import ParticleMeshHit

/-! # Transfer of live rank moments to a deterministic event index

The only pathwise bound needed is one replacement per event, applied to
a clipped mark. Separate cutoff estimates remove clipping at both ends. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {ρ : ℝ}

theorem gaussian_mesh_cutoff_population (u : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      A / population n ≤ (RefreshSchedule.gaussian M).currentMass n ω (meshIndex u n)} ≤ η := by
  obtain ⟨c,C,hc,hC,hq⟩ := gaussian_cutoff_upper M
  let b := max 0 (log u)
  have hb : 0 ≤ b := le_max_left ..
  let A := max (exp (b+1) / c) (C / η)
  have hA : 0 < A := lt_of_lt_of_le (by positivity) (le_max_left ..)
  have hAc : exp (b+1) ≤ c * A := (div_le_iff₀' hc).mp (le_max_left ..)
  have hAC : C / A ≤ η := (div_le_iff₀' hA).mpr ((div_le_iff₀ hη).mp (le_max_right ..))
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine ⟨A,hA,?_⟩
  filter_upwards [hN.eventually (eventually_ge_atTop A),hq,founder_window hb 0]
    with n hn hq' hw
  let k := completed n (log (population n) + -b)
  have hp : 0 < population n := by unfold population; positivity
  have hNa : population n * (A / population n) = A := mul_div_cancel₀ A hp.ne'
  have hvol : remainingWeight n k ≤ c * (A / population n) := by
    apply le_of_mul_le_mul_left _ hp
    rw [mul_left_comm,hNa]
    exact hw.2.2.1.trans hAc
  have he := hq' k (div_pos hA hp) ((div_le_one hp).mpr hn) hw.2.1 hvol
  rw [hNa] at he
  have hk : k ≤ meshIndex u n := Nat.floor_mono (mul_le_mul_of_nonneg_left
    (add_le_add_right (neg_le_neg (le_max_right ..)) _) hp.le)
  exact (measureReal_mono fun ω hω => le_trans hω
    ((RefreshSchedule.gaussian M).antitone_currentMass n ω hk)).trans (he.trans hAC)

private theorem liveMean_gap (n : ℕ) (ω : Noise M.toSamplerData n) {f : Point d → ℝ}
    {B : ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 B) (j k : ℕ) :
    |liveMean M.toSamplerData n ω j f - liveMean M.toSamplerData n ω k f| ≤
      B * |(j : ℝ) / population n - k / population n| := by
  let F := fun k => liveMean M.toSamplerData n ω k f
  have hn : 0 < population n := by unfold population; positivity
  have hstep (i : ℕ) : |F (i+1) - F i| ≤ B / population n := by
    rw [le_div_iff₀' hn,← abs_of_pos hn,← abs_mul]
    unfold F
    rw [NestedSampling.population_mul_liveMean_succ_sub]
    have hb := hf (birth M.toSamplerData n ω (i+1))
    have hd := hf (deleted M.toSamplerData n ω (i+1))
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hd.1).trans hb.2,(sub_le_self _ hb.1).trans hd.2⟩
  have haux (a b : ℕ) (hab : a ≤ b) :
      |F b - F a| ≤ B * |(b : ℝ) / population n - a / population n| := by
    rw [abs_of_nonneg (sub_nonneg.mpr (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr hab) hn.le))]
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b _ ih =>
      apply (abs_sub_le _ (F b) _).trans ((add_le_add (hstep b) ih).trans_eq ?_)
      push_cast
      ring
  rcases le_total j k with h|h
  · rw [abs_sub_comm,abs_sub_comm ((j:ℝ) / population n)]
    exact haux j k h
  · exact haux k j h

theorem meshMoment_gap {p A : ℝ} (hp : 0 ≤ p) (n j k : ℕ) (ω : Noise M.toSamplerData n)
    (hj : (RefreshSchedule.gaussian M).currentMass n ω j < A / population n)
    (hk : (RefreshSchedule.gaussian M).currentMass n ω k < A / population n) :
    |meshMoment M p n ω j - meshMoment M p n ω k| ≤
      A^p * |(j : ℝ) / population n - k / population n| := by
  let f := fun x => min ((population n * M.mass x)^p) (A^p)
  have hn : 0 < population n := by unfold population; positivity
  have he (i : ℕ) (hi : (RefreshSchedule.gaussian M).currentMass n ω i < A / population n) :
      meshMoment M p n ω i = liveMean M.toSamplerData n ω i f := by
    unfold meshMoment liveMean
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have ha := ((RefreshSchedule.gaussian M).mass_live_le_currentMass n ω i a).trans_lt hi
    rw [RefreshSchedule.gaussian_live] at ha
    exact (min_eq_left (Real.rpow_le_rpow (mul_nonneg hn.le ENNReal.toReal_nonneg)
      ((lt_div_iff₀' hn).mp ha).le hp)).symm
  have ha : 0 ≤ A := le_trans (mul_nonneg hn.le
    (show 0 ≤ (RefreshSchedule.gaussian M).currentMass n ω j from
      ((RefreshSchedule.gaussian M).currentMass_bounds n ω j).1)) ((lt_div_iff₀' hn).mp hj).le
  rw [he j hj,he k hk]
  exact liveMean_gap M n ω (fun x => ⟨le_min
    (Real.rpow_nonneg (mul_nonneg hn.le ENNReal.toReal_nonneg) _) (Real.rpow_nonneg ha _),
    min_le_right ..⟩) j k

end ParticleReview.Shrinking
