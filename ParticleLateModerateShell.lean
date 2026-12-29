module

public import RefreshBinBound
public import RefreshPhysicalDrift

/-! # Super-exponential negligibility of ties on fixed horizons

The historical maximum controls every occupied level, including a
level chosen from the full stream. Concentration on N deterministic
mass bins gives the logarithmic cost directly. We include the partial
last cell, and keep every occurrence at each tied mass.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    {H L ε : ℝ} {h : ℕ → ℝ}

/-- An exponential tail for the largest historical atom, in counts.
Only invariance of each move is used. -/
theorem historical_atom_exponential (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (hH : 0 ≤ H) (n : ℕ) (u : ℝ) :
    (runLaw M.toSamplerData n).real {ω |
      historyConcentrationConstant M H * (2 + Real.log (population n) + u) <
        population n * S.historicalAtomMaximum n ⌈population n * H⌉₊ ω} ≤ Real.exp (-u) := by
  let N := population n
  let J := ⌈N*H⌉₊
  let K := historyConcentrationConstant M H
  let x := Real.log N + u
  let μ := runLaw M.toSamplerData n
  let A := fun i : Label n => {ω | K * (2+x) < N * S.recordMean n ω J (historicalMassBin M n i)}
  have hN : 0 < N := by unfold N population; positivity
  have hK : 0 < K := Real.exp_pos _
  have hA (i : Label n) : μ.real (A i) ≤ Real.exp (-x) := by
    let f := historicalMassBin M n i
    have hm : Measurable f := measurable_one.indicator (M.measurable_mass measurableSet_Ico)
    have hn : 0 ≤ f := indicator_nonneg fun _ _ => zero_le_one
    have hb (y) : f y ≤ 1 := indicator_le_self' (fun _ _ => zero_le_one) _
    apply le_trans _ (S.recordMean_exponential_tail hInv n J hH le_rfl hm hn one_pos hb x)
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    change K * (2+x) < N * S.recordMean n ω J f at hω
    change 2*K*(∫ y, f y ∂M.prior) + K*1*x/N < S.recordMean n ω J f
    apply lt_of_le_of_lt _ ((div_lt_iff₀' hN).mpr hω)
    have ht : (∫ y, f y ∂M.prior) ≤ 1 / N := integral_historicalMassBin_le M n i
    exact (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*K))
      le_rfl).trans_eq (by ring)
  apply le_trans (b := μ.real (⋃ i, A i))
  · refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω hω
    have hx := lt_of_lt_of_le hω (mul_le_mul_of_nonneg_left
      (S.historicalAtomMaximum_le_binMax n J ω) hN.le)
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => S.recordMean n ω J (historicalMassBin M n i))
    rw [hi] at hx
    exact mem_iUnion.mpr ⟨i,by simpa only [A,x,mem_ofPred_eq,← add_assoc] using hx⟩
  apply (measureReal_iUnion_fintype_le A).trans
  apply (Finset.sum_le_sum fun i _ => hA i).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Label,Fintype.card_fin,
    Nat.cast_add,Nat.cast_ofNat]
  change N * Real.exp (-(Real.log N + u)) = _
  rw [show -(Real.log N + u) = -u - Real.log N by ring,Real.exp_sub,Real.exp_log hN,
    mul_div_cancel₀ _ hN.ne']

/-- Uniform atom control at speed h². The ceiling includes the last
birth used by the interpolated record even when NH is nonintegral. -/
theorem historical_atom_moderate (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (hH : 0 ≤ H) (hε : 0 < ε) (hh : Tendsto h atTop atTop)
    (hs : Tendsto (fun n => h n / Real.sqrt (population n)) atTop (𝓝 0)) (hL : 0 < L) :
    ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω | ε * h n ≤
      Real.sqrt (population n) * S.historicalAtomMaximum n ⌈population n * H⌉₊ ω} ≤
      Real.exp (-L * h n ^ 2) := by
  let K := historyConcentrationConstant M H
  have hK : 0 < K := Real.exp_pos _
  filter_upwards [hh.eventually (eventually_gt_atTop (4*K/ε)),
    hs.eventually_lt_const (show 0 < ε/(2*K*L) by positivity)] with n hn hu
  let N := population n
  let R := Real.sqrt N
  have hN : 0 < N := by unfold N population; positivity
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr
    (by unfold N population; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hR0 := one_pos.trans_le hR
  have hp : 0 < h n := lt_trans (by positivity) hn
  have hlog : 2 + Real.log N ≤ 2*R := by
    have ht := Real.log_le_sub_one_of_pos hR0
    unfold R at *
    rw [Real.log_sqrt hN.le] at ht
    linarith
  have ht : K * (2 + Real.log N + L * h n ^ 2) < R * (ε * h n) := by
    have h1 := mul_lt_mul_of_pos_right ((div_lt_iff₀ hε).mp hn) hR0
    have h2 := mul_lt_mul_of_pos_right
      ((div_lt_div_iff₀ hR0 (by positivity : 0 < 2*K*L)).mp hu) hp
    linarith only [h1,h2,mul_le_mul_of_nonneg_left hlog hK.le]
  rw [neg_mul]
  apply le_trans _ (historical_atom_exponential S hInv hH n (L * h n^2))
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  have hw := mul_le_mul_of_nonneg_left hω hR0.le
  change R * (ε * h n) ≤ R * (R * _) at hw
  rw [← mul_assoc R R,show R * R = N by rw [← sq]; exact Real.sq_sqrt hN.le] at hw
  exact ht.trans_le hw

theorem strict_record_atom (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ClockInterval H) {f : Point d → ℝ} (bf : ∀ x, |f x| ≤ 1) :
    let j := completed n t
    let q := S.currentMass n ω j
    |S.recordAt n ω t (cutTest M q f) - S.liveMean n ω j f| ≤
      1 / population n + S.historicalAtomMaximum n ⌈population n * H⌉₊ ω := by
  intro j q
  let N := population n
  let g := cutTest M q f
  have hN : 0 < N := by unfold N population; positivity
  have hj : j ≤ ⌈N*H⌉₊ :=
    (Nat.floor_le_ceil _).trans (Nat.ceil_mono (mul_le_mul_of_nonneg_left t.2.2 hN.le))
  apply (abs_sub_le _ (S.recordMean n ω j g) _).trans
  apply add_le_add
  · have hz : 0 ≤ N*t - j := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le t.2.1))
    have hu : N*t - j ≤ 1 := (Nat.self_sub_floor_lt_one _).le
    have hb (x) : |g x| ≤ 1 := by unfold g cutTest; split <;> simp [bf]
    simp only [RefreshSchedule.recordAt]
    split
    · change |S.recordMean n ω j g - S.recordMean n ω j g| ≤ 1 / N
      rw [sub_self,abs_zero]; positivity
    · change |S.recordMean n ω j g + (N*t-j)*g (S.birth n ω (j+1))/N -
        S.recordMean n ω j g| ≤ 1/N
      rw [add_sub_cancel_left,abs_div,abs_of_pos hN,abs_mul,abs_of_nonneg hz]
      exact div_le_div_of_nonneg_right ((mul_le_of_le_one_right hz (hb _)).trans hu) hN.le
  · rw [S.liveMean_eq_recordMean_cut_add_boundary n ω j f,abs_sub_comm]
    change |S.recordMean n ω j g + _ - S.recordMean n ω j g| ≤ _
    rw [add_sub_cancel_left]
    apply (S.abs_live_boundary_le_record_atom n ω j q bf).trans
    rw [mul_one]
    exact S.recordMean_le_historicalAtomMaximum n _ ω hj q

/-- Exponential equivalence of strict historical and actual live
averages simultaneously in time and over all unit-bounded tests.
The failure bound uses outer probability, with no measurability
required of the selected time or test. -/
theorem strict_record_moderate (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (hH : 0 ≤ H) (hε : 0 < ε) (hh : Tendsto h atTop atTop)
    (hs : Tendsto (fun n => h n / Real.sqrt (population n)) atTop (𝓝 0)) (hL : 0 < L) :
    ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      ∃ t : ClockInterval H, ∃ f : Point d → ℝ, (∀ x, |f x| ≤ 1) ∧
        ε * h n ≤ Real.sqrt (population n) * |S.recordAt n ω t
          (cutTest M (S.currentMass n ω (completed n t)) f) -
          S.liveMean n ω (completed n t) f|} ≤ Real.exp (-L * h n ^ 2) := by
  filter_upwards [historical_atom_moderate S hInv hH (half_pos hε) hh hs hL,
    hh.eventually (eventually_ge_atTop (1/(ε/2)))] with n hn hu
  refine le_trans (measureReal_mono ?_) hn
  rintro ω ⟨t,f,bf,hf⟩
  let N := population n
  let R := Real.sqrt N
  have hN : 0 < N := by unfold N population; positivity
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr
    (by unfold N population; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hR0 := one_pos.trans_le hR
  have hx : R * (1/N) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_one hN]
    nlinarith [show R^2 = N from Real.sq_sqrt hN.le]
  have he := hf.trans (mul_le_mul_of_nonneg_left (strict_record_atom S n ω t bf) hR0.le)
  change ε/2 * h n ≤ R * S.historicalAtomMaximum n ⌈N*H⌉₊ ω
  change ε * h n ≤ R * (1/N + S.historicalAtomMaximum n ⌈N*H⌉₊ ω) at he
  linarith only [hx,he,(div_le_iff₀ (half_pos hε)).mp hu]

/-- At the current cutoff, all missing strict ranks together have
negligible weight on the moderate deviation scale. -/
theorem strict_rank_moderate (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (hH : 0 ≤ H) (hε : 0 < ε) (hh : Tendsto h atTop atTop)
    (hs : Tendsto (fun n => h n / Real.sqrt (population n)) atTop (𝓝 0)) (hL : 0 < L) :
    ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real {ω |
      ∃ t : ClockInterval H, ε * h n ≤ Real.sqrt (population n) *
        |S.recordAt n ω t (cutTest M (S.currentMass n ω (completed n t)) (fun _ => 1)) - 1|} ≤
        Real.exp (-L * h n ^ 2) := by
  filter_upwards [strict_record_moderate S hInv hH hε hh hs hL] with n hn
  refine le_trans (measureReal_mono ?_) hn
  rintro ω ⟨t,ht⟩
  refine ⟨t,fun _ => 1,fun _ => abs_one.le,?_⟩
  have he : S.liveMean n ω (completed n t) (fun _ => 1) = 1 := by
    simp [RefreshSchedule.liveMean,Label,show (n:ℝ)+2 ≠ 0 by positivity]
  rwa [he]

end ParticleReview.Shrinking
