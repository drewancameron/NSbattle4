module

public import CopyMultiplicity
public import SourceFamilyMaximum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Second moment of the largest historical mass-level atom (G3.30) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology

namespace NestedSampling
variable {d : ℕ}

/-- Largest historical mass-level atom over all completed events up to J. -/
def historicalAtomMaximum (M : Model d) (n J : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  sSup {b : ℝ | ∃ j ≤ J, ∃ a : ℝ, b = recordMean M n ω j ({x | M.mass x = a}.indicator 1)}

/-- Index all recorded positions through J, allowing repeated sites. -/
def recordedPosition (D : SamplerData d) (n J : ℕ) (ω : Noise D n) :
    Label n ⊕ Fin J → Point d
  | .inl i => ω.1 i
  | .inr j => birth D n ω (j.val+1)

private theorem range_recordedPosition (D : SamplerData d) (n J : ℕ) (ω : Noise D n) :
    range (recordedPosition D n J ω) = recordedSites D n ω J := by
  ext z
  constructor
  · rintro ⟨i,rfl⟩
    cases i with
    | inl i => exact Or.inl ⟨i,rfl⟩
    | inr j => exact Or.inr ⟨j,j.2,rfl⟩
  · rintro (⟨i,rfl⟩ | ⟨j,hj,rfl⟩)
    · exact ⟨.inl i,rfl⟩
    · exact ⟨.inr ⟨j,hj⟩,rfl⟩

/-- A finite maximum of the accumulated site counts over the actual initial
positions and the first J births. -/
def maximumAccumulatedCopies (D : SamplerData d) (n J : ℕ) (ω : Noise D n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => accumulatedCopies D n J ω (recordedPosition D n J ω i))

private theorem le_maximumAccumulatedCopies_iff (D : SamplerData d) (n J : ℕ) (ω : Noise D n) (y : ℝ) :
    y ≤ maximumAccumulatedCopies D n J ω ↔ ∃ z ∈ recordedSites D n ω J, y ≤ accumulatedCopies D n J ω z := by
  rw [← range_recordedPosition]
  rw [maximumAccumulatedCopies, Finset.le_sup'_iff]
  constructor
  · rintro ⟨i,_,hi⟩
    exact ⟨_, ⟨i,rfl⟩, hi⟩
  · rintro ⟨_, ⟨i,rfl⟩, hi⟩
    exact ⟨i,Finset.mem_univ _,hi⟩

private theorem maximumAccumulatedCopies_bounds (D : SamplerData d) (n J : ℕ) (ω : Noise D n) :
    maximumAccumulatedCopies D n J ω ∈ Icc 0 (population n + J) := by
  constructor
  · exact (le_maximumAccumulatedCopies_iff D n J ω 0).mpr
      ⟨ω.1 0, Or.inl ⟨0,rfl⟩, (accumulatedCopies_bounds ..).1⟩
  · exact Finset.sup'_le _ _ fun i _ => (accumulatedCopies_bounds D n J ω _).2

theorem measurable_maximumAccumulatedCopies (D : SamplerData d) (n J : ℕ) : Measurable (maximumAccumulatedCopies D n J) := by
  have hs (i : Label n ⊕ Fin J) : Measurable[completedFiltration D n J] (fun ω => recordedPosition D n J ω i) := by
    cases i with
    | inl i =>
      change Measurable[completedFiltration D n J]
        ((fun p : (Label n → Point d) × (Fin J → EventNoise D n) => p.1 i) ∘ completedHistory D n J)
      exact ((measurable_pi_apply i).comp measurable_fst).comp (comap_measurable (completedHistory D n J))
    | inr j =>
      exact (measurable_birth_at_completion D n j).mono ((completedFiltration D n).mono j.2) le_rfl
  let C (i : Label n ⊕ Fin J) (ω : Noise D n) := accumulatedCopies D n J ω (recordedPosition D n J ω i)
  have hC (i) : Measurable (C i) := (measurable_accumulatedCopies D n J _ (hs i)).mono
    ((completedFiltration D n).le J) le_rfl
  convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hC i) using 1
  ext ω
  exact (Finset.sup'_apply Finset.univ_nonempty C ω).symm

/-- The mass-level supremum agrees with a measurable finite maximum on one
full-probability row event for all completed horizons J. -/
theorem historicalAtomMaximum_eq_maximumAccumulatedCopies (M : Model d) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ J, historicalAtomMaximum M n J ω =
      maximumAccumulatedCopies M.toSamplerData n J ω / population n := by
  let D := M.toSamplerData
  have hN : 0 < population n := by unfold population; positivity
  filter_upwards [recordMean_mass_atom_iff M n] with ω hω
  intro J
  let m := maximumAccumulatedCopies D n J ω
  have ha := ((hω J m).trans (le_maximumAccumulatedCopies_iff D n J ω m).symm).mpr le_rfl
  obtain ⟨j,hj,a,hy⟩ := ha
  have hup (l) (hl : l ≤ J) (u : ℝ) :
      recordMean M n ω l ({x | M.mass x = u}.indicator 1) ≤ m / population n := by
    rw [le_div_iff₀ hN]
    let b := recordMean M n ω l ({x | M.mass x = u}.indicator 1)
    apply ((hω J (b*population n)).trans (le_maximumAccumulatedCopies_iff D n J ω _).symm).mp
    exact ⟨l,hl,u,by dsimp only [b]; rw [mul_div_cancel_right₀ _ hN.ne']⟩
  unfold historicalAtomMaximum
  apply IsGreatest.csSup_eq
  exact ⟨⟨j,hj,a,le_antisymm hy (hup j hj a)⟩, fun _ ⟨l,hl,u,h⟩ => h ▸ hup l hl u⟩

theorem aemeasurable_historicalAtomMaximum (M : Model d) (n J : ℕ) :
    AEMeasurable (historicalAtomMaximum M n J) (runLaw M.toSamplerData n) :=
  ((measurable_maximumAccumulatedCopies M.toSamplerData n J).div_const _).aemeasurable.congr
    ((historicalAtomMaximum_eq_maximumAccumulatedCopies M n).mono fun _ h => (h J).symm)

/-- Every event and mass level is bounded by the maximum on the same row event.
The mass level may therefore be chosen from the realized cloud. -/
theorem ae_recordMean_le_historicalAtomMaximum (M : Model d) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ J j, j ≤ J → ∀ a : ℝ,
      recordMean M n ω j ({x | M.mass x = a}.indicator 1) ≤ historicalAtomMaximum M n J ω := by
  have hN : 0 < population n := by unfold population; positivity
  filter_upwards [historicalAtomMaximum_eq_maximumAccumulatedCopies M n, recordMean_mass_atom_iff M n]
    with ω he h
  intro J j hj a
  rw [he J, le_div_iff₀ hN, le_maximumAccumulatedCopies_iff, ← h]
  exact ⟨j,hj,a,by rw [mul_div_cancel_right₀ _ hN.ne']⟩

/-- G3.30 for the largest physical mass-level atom on the row through the ceiling
event. Integration of the shifted exponential tail contributes √2. -/
theorem lpNorm_scaled_historicalAtomMaximum_le (M : Model d) (n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    let N := population n
    let J := ⌈N*H⌉₊
    let A := fun ω => sqrt N * historicalAtomMaximum M n J ω
    MemLp A 2 (runLaw M.toSamplerData n) ∧
    lpNorm A 2 (runLaw M.toSamplerData n) ≤
      (log (2*(N+J))+sqrt 2)/(copyExponent (2*H+1)*sqrt N) := by
  intro N J A
  let D := M.toSamplerData
  let μ := runLaw D n
  let rate := copyExponent (2*H+1)
  let K := 2*(N+J)
  let h := log K
  let Y (ω : Noise D n) := rate * maximumAccumulatedCopies D n J ω
  let Q (ω : Noise D n) := max (Y ω - h) 0
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hs := sqrt_pos.mpr hN
  have hrate : 0 < rate := copyExponent_pos (by positivity)
  have hK : 1 ≤ K := by dsimp [K,N,population]; linarith [Nat.cast_nonneg (α := ℝ) n,Nat.cast_nonneg (α := ℝ) J]
  have hh : 0 ≤ h := log_nonneg hK
  have hYm : Measurable Y := (measurable_maximumAccumulatedCopies D n J).const_mul _
  have hYn (ω) : 0 ≤ Y ω := mul_nonneg hrate.le (maximumAccumulatedCopies_bounds D n J ω).1
  have hYb (ω) : Y ω ≤ rate*(N+J) := mul_le_mul_of_nonneg_left (maximumAccumulatedCopies_bounds D n J ω).2 hrate.le
  have hYL : MemLp Y 2 μ := .of_bound hYm.aestronglyMeasurable _ (ae_of_all _ fun ω =>
    (abs_of_nonneg (hYn ω)).le.trans (hYb ω))
  have hQm : Measurable Q := (hYm.sub measurable_const).max measurable_const
  have hQn (ω) : 0 ≤ Q ω := le_max_right _ _
  have hQL : MemLp Q 2 μ := .of_bound hQm.aestronglyMeasurable (rate*(N+J)) (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hQn ω)]
    exact max_le ((sub_le_self _ hh).trans (hYb ω)) ((hYn ω).trans (hYb ω)))
  have hQt (u) (hu : 0 < u) : μ.real {ω | u < Q ω} ≤ exp (-u) := by
    let y := (u+h)/rate
    have hsub : {ω | u < Q ω} ⊆ {ω | ∃ z ∈ recordedSites D n ω J, y ≤ accumulatedCopies D n J ω z} := by
      intro ω hω
      apply (le_maximumAccumulatedCopies_iff D n J ω y).mp
      apply (div_le_iff₀ hrate).mpr
      rcases lt_max_iff.mp (show u < max (Y ω - h) 0 from hω) with hgt | hgt
      · dsimp [Y] at hgt
        linarith
      · linarith
    refine (measureReal_mono hsub).trans ((max_accumulatedCopies_tail_horizon M n hH y).trans_eq ?_)
    change K * exp (-rate*y) = exp (-u)
    rw [show -rate*y = -u-h by dsimp [y]; field_simp; ring,
      Real.exp_sub, Real.exp_log (zero_lt_one.trans_le hK)]
    field_simp
  have hQ₂ := (exponential_excess_moments hQL hQn hQt).2
  rw [← lpNorm_two_sq_eq_integral_sq μ hQm] at hQ₂
  have hq2 : lpNorm Q 2 μ ≤ sqrt 2 := (le_sqrt lpNorm_nonneg (by norm_num)).mpr hQ₂
  have hY2 : lpNorm Y 2 μ ≤ h+sqrt 2 := calc
    _ ≤ lpNorm ((fun _ : Noise D n => h) + Q) 2 μ := lpNorm_mono_real ((memLp_const _).add hQL)
      (fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hYn ω)]
        change Y ω ≤ h+max (Y ω-h) 0
        linarith only [le_max_left (Y ω-h) 0])
    _ ≤ _ := (lpNorm_add_le' hQL (by norm_num)).trans (by simpa [Real.norm_eq_abs, abs_of_nonneg hh] using hq2)
  let c := (rate*sqrt N)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hA : A =ᵐ[μ] c • Y := by
    filter_upwards [historicalAtomMaximum_eq_maximumAccumulatedCopies M n] with ω he
    change sqrt N * historicalAtomMaximum M n J ω = (rate*sqrt N)⁻¹ * (rate*maximumAccumulatedCopies D n J ω)
    rw [he]
    change sqrt N * (_ / N) = _
    field_simp [hN.ne',hs.ne',hrate.ne']
    rw [Real.sq_sqrt hN.le]
  refine ⟨(hYL.const_smul c).ae_eq hA.symm, ?_⟩
  rw [← toReal_eLpNorm, eLpNorm_congr_ae hA, toReal_eLpNorm, lpNorm_const_smul]
  simp only [coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg hc]
  exact (mul_le_mul_of_nonneg_left hY2 hc).trans_eq (by dsimp [c,h,K,rate]; ring)

private theorem lpNorm_scaled_historicalAtomMaximum_le_log (M : Model d) (n : ℕ) {H : ℝ}
    (hH : 0 ≤ H) :
    let N := population n
    lpNorm (fun ω => sqrt N * historicalAtomMaximum M n ⌈N*H⌉₊ ω) 2 (runLaw M.toSamplerData n) ≤
      (log N / sqrt N + (log (2*H+3)+sqrt 2)/sqrt N) / copyExponent (2*H+1) := by
  intro N
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hN₂ : 2 ≤ N := by dsimp [N,population]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hK : 0 < 2*H+3 := by positivity
  have hc := Nat.ceil_lt_add_one (mul_nonneg hN.le hH)
  have hlog := Real.log_le_log (by positivity : 0 < 2*(N+⌈N*H⌉₊)) (y := N*(2*H+3)) (by linarith)
  rw [Real.log_mul hN.ne' hK.ne'] at hlog
  have hu := copyExponent_pos (by positivity : 0 < 2*H+1).le
  have hs := sqrt_pos.mpr hN
  refine (lpNorm_scaled_historicalAtomMaximum_le M n hH).2.trans ?_
  change (log (2*(N+⌈N*H⌉₊)) + sqrt 2)/_ ≤ _
  apply (div_le_div_of_nonneg_right (add_le_add hlog (le_refl (sqrt 2))) (mul_nonneg hu.le hs.le)).trans_eq
  ring

/-- The explicit row-uniform G3.30 constant, including the initial-only horizon. -/
theorem lpNorm_scaled_historicalAtomMaximum_uniform (M : Model d) (n : ℕ) {H : ℝ}
    (hH : 0 ≤ H) :
    let N := population n
    lpNorm (fun ω => sqrt N * historicalAtomMaximum M n ⌈N*H⌉₊ ω) 2 (runLaw M.toSamplerData n) ≤
      ((log (2*H+3)+sqrt 2)/sqrt 2 + 2/exp 1) / copyExponent (2*H+1) := by
  intro N
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hN₂ : 2 ≤ N := by dsimp [N,population]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs := sqrt_pos.mpr hN
  have hlog := Real.log_le_sub_one_of_pos (div_pos hs (exp_pos 1))
  rw [Real.log_div hs.ne' (exp_pos 1).ne', Real.log_exp, Real.log_sqrt hN.le] at hlog
  have hb : log N/sqrt N ≤ 2/exp 1 := (div_le_iff₀ hs).mpr (by rw [show 2/exp 1 * sqrt N = 2*(sqrt N / exp 1) by ring]; linarith only [hlog])
  have hn : 0 ≤ log (2*H+3) + sqrt 2 := add_nonneg (Real.log_nonneg (by linarith)) (sqrt_nonneg _)
  have hv := div_le_div_of_nonneg_left hn (sqrt_pos.mpr (by norm_num : (0:ℝ)<2)) (sqrt_le_sqrt hN₂)
  refine (lpNorm_scaled_historicalAtomMaximum_le_log M n hH).trans ?_
  apply div_le_div_of_nonneg_right _ (copyExponent_pos (by positivity)).le
  linarith only [hb,hv]

/-- The √N-scaled largest historical atom vanishes in L² on the actual row laws. -/
theorem tendsto_lpNorm_scaled_historicalAtomMaximum (M : Model d) {H : ℝ} (hH : 0 ≤ H) :
    Tendsto (fun n => lpNorm (fun ω => sqrt (population n) *
      historicalAtomMaximum M n ⌈population n*H⌉₊ ω) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n => log (population n)/sqrt (population n)) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using
      (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero.comp hN
  have hc : Tendsto (fun n => (log (2*H+3)+sqrt 2)/sqrt (population n)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hlog.add hc).div_const (copyExponent (2*H+1))) (fun _ => lpNorm_nonneg)
    (fun n => lpNorm_scaled_historicalAtomMaximum_le_log M n hH)

end NestedSampling
