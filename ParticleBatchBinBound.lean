module

public import ParticleBatchHigherMoments
public import ParticleBatchClock
public import HistoricalBinBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Historical shell atoms for paired births (G4.19)

Use the N deterministic bins of the mass coordinate. Repeated masses at
different physical sites contribute to the same atom on every noise row. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology
open NestedSampling
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Largest historical mass-level atom over all completed events up to J. -/
def historicalAtomMaximum (n J : ℕ) (ω : Noise M n) : ℝ :=
  sSup {b : ℝ | ∃ j ≤ J, ∃ a : ℝ, b = recordMean S n ω j ({x | M.mass x = a}.indicator 1)}

/-- Index all recorded positions through J, allowing repeated sites. -/
def recordedPosition (n J : ℕ) (ω : Noise M n) :
    Label (n+1) ⊕ Fin J × Bool → Point d
  | .inl i => ω.1 i
  | .inr (j,false) => (birth S n ω (j.val+1)).1
  | .inr (j,true) => (birth S n ω (j.val+1)).2

theorem monotone_recordMean (n : ℕ) (ω : Noise M n)
    {f : Point d → ℝ} (hf : 0 ≤ f) : Monotone (fun k => recordMean S n ω k f) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [recordMean_succ S]
  exact le_add_of_nonneg_right (div_nonneg (add_nonneg (hf _) (hf _)) (by unfold population; positivity))

/-- Monotonicity reduces to the last event. A shell unrepresented among
the recorded masses contributes zero. -/
private theorem recordMean_le_recordedMassMax (n J : ℕ) (ω : Noise M n)
    {j : ℕ} (hj : j ≤ J) (a : ℝ) :
    recordMean S n ω j ({x | M.mass x = a}.indicator 1) ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i => recordMean S n ω J
        ({x | M.mass x = M.mass (recordedPosition S n J ω i)}.indicator 1)) := by
  let z i := M.mass (recordedPosition S n J ω i)
  let f (a : ℝ) := {x | M.mass x = a}.indicator (1 : Point d → ℝ)
  let X := Finset.univ.sup' Finset.univ_nonempty (fun i => recordMean S n ω J (f (z i)))
  have hn (a) : 0 ≤ f a := indicator_nonneg fun _ _ => zero_le_one
  have hx (i) : recordMean S n ω J (f (z i)) ≤ X :=
    Finset.le_sup' (fun k => recordMean S n ω J (f (z k))) (Finset.mem_univ i)
  apply (monotone_recordMean S n ω (hn a) hj).trans
  by_cases h : ∃ i, z i = a
  · obtain ⟨i,rfl⟩ := h
    exact hx i
  push Not at h
  have hi (i : Label (n+1)) : f a (ω.1 i) = 0 :=
    indicator_of_notMem (show ω.1 i ∉ {x | M.mass x = a} from h (.inl i)) _
  have hb (i : ℕ) (hi : i ∈ Finset.range J) :
      f a (birth S n ω (i+1)).1 + f a (birth S n ω (i+1)).2 = 0 := by
    have h₁ : M.mass (birth S n ω (i+1)).1 ≠ a := h (.inr (⟨i,Finset.mem_range.mp hi⟩,false))
    have h₂ : M.mass (birth S n ω (i+1)).2 ≠ a := h (.inr (⟨i,Finset.mem_range.mp hi⟩,true))
    simp [f,h₁,h₂]
  have he : recordMean S n ω J (f a) = 0 := by
    simp only [recordMean,hi,Finset.sum_const_zero,Finset.sum_eq_zero hb,
      zero_div,add_zero]
  apply he.trans_le
  exact (recordMean_nonneg S n ω J (hn _)).trans (hx (.inl 0))

/-- At the last event one need only test the mass values of recorded labels.
Every label on a tested shell contributes, including those at other sites. -/
theorem historicalAtomMaximum_eq_recordedMassMax (n J : ℕ)
    (ω : Noise M n) :
    historicalAtomMaximum S n J ω = Finset.univ.sup' Finset.univ_nonempty
      (fun i => recordMean S n ω J
        ({x | M.mass x = M.mass (recordedPosition S n J ω i)}.indicator 1)) := by
  let z i := M.mass (recordedPosition S n J ω i)
  let f (a : ℝ) := {x | M.mass x = a}.indicator (1 : Point d → ℝ)
  let s := {v : ℝ | ∃ j ≤ J, ∃ a, v = recordMean S n ω j (f a)}
  let X := Finset.univ.sup' Finset.univ_nonempty (fun i => recordMean S n ω J (f (z i)))
  have hu : X ∈ upperBounds s := by
    rintro _ ⟨j,hj,a,rfl⟩
    exact recordMean_le_recordedMassMax S n J ω hj a
  change sSup s = X
  apply le_antisymm (csSup_le (s := s) ⟨recordMean S n ω J (f 0),J,le_rfl,0,rfl⟩ (fun _ hv => hu hv))
  exact Finset.sup'_le _ _ fun i _ => le_csSup (s := s) ⟨X,hu⟩ ⟨J,le_rfl,z i,rfl⟩

theorem recordMean_le_historicalAtomMaximum (n J : ℕ)
    (ω : Noise M n) {j : ℕ} (hj : j ≤ J) (a : ℝ) :
    recordMean S n ω j ({x | M.mass x = a}.indicator 1) ≤ historicalAtomMaximum S n J ω := by
  rw [historicalAtomMaximum_eq_recordedMassMax S]
  exact recordMean_le_recordedMassMax S n J ω hj a

theorem historicalAtomMaximum_nonneg (n J : ℕ) (ω : Noise M n) :
    0 ≤ historicalAtomMaximum S n J ω :=
  (recordMean_nonneg S n ω 0 (indicator_nonneg (fun _ _ => zero_le_one))).trans
    (recordMean_le_historicalAtomMaximum S n J ω (Nat.zero_le _) 0)

/-- The next batch after any grid point through H is covered by the
larger deterministic horizon, also when H = 0. -/
theorem recordMean_shell_le (n : ℕ) (ω : Noise M n) {k : ℕ} {H : ℝ}
    (hk : time n k ≤ H) (a : ℝ) :
    recordMean S n ω (k+1) ({x | M.mass x = a}.indicator 1) ≤
      historicalAtomMaximum S n ⌈population (n+1)*(H+1)⌉₊ ω := by
  apply recordMean_le_historicalAtomMaximum
  have hN : 0 < population (n+1) := by unfold population; positivity
  have hp := (sequential_le_time n k).trans hk
  rw [fraction,← mul_div_assoc,div_le_iff₀ hN] at hp
  apply Nat.add_one_le_ceil_iff.mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) k]

theorem measurable_historicalAtomMaximum (n J : ℕ) :
    Measurable (historicalAtomMaximum S n J) := by
  let z (i : Label (n+1) ⊕ Fin J × Bool) (ω : Noise M n) :=
    M.mass (recordedPosition S n J ω i)
  let g i ω := recordMean S n ω J ({x | M.mass x = z i ω}.indicator 1)
  have hg i : Measurable (g i) := by
    have hz : Measurable (z i) := by
      apply M.measurable_mass.comp
      cases i with
      | inl j => exact (measurable_pi_apply j).comp measurable_fst
      | inr j =>
        rcases j with ⟨j,_|_⟩
        · exact (measurable_birth S n (j.val+1)).fst
        · exact (measurable_birth S n (j.val+1)).snd
    have he {Y : Noise M n → Point d} (hy : Measurable Y) :
        Measurable (fun ω => ({x | M.mass x = z i ω}.indicator (1 : Point d → ℝ)) (Y ω)) :=
      measurable_const.indicator (measurableSet_eq_fun (M.measurable_mass.comp hy) hz)
    simp only [g,recordMean]
    exact ((Finset.measurable_fun_sum _ fun j _ => he ((measurable_pi_apply j).comp measurable_fst)).add
      (Finset.measurable_fun_sum _ fun j _ => (he (measurable_birth S n (j+1)).fst).add
        (he (measurable_birth S n (j+1)).snd))).div_const _
  convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hg i) using 1
  ext ω
  rw [historicalAtomMaximum_eq_recordedMassMax S]
  exact (Finset.sup'_apply Finset.univ_nonempty g ω).symm

/-- Pathwise domination even at a level selected after observing the entire row. -/
theorem historicalAtomMaximum_le_binMax (n J : ℕ) (ω : Noise M n) :
    historicalAtomMaximum S n J ω ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i => recordMean S n ω J (historicalMassBin M (n+1) i)) := by
  rw [historicalAtomMaximum_eq_recordedMassMax S]
  apply Finset.sup'_le
  intro j _
  let x := recordedPosition S n J ω j
  let N := population (n+1)
  have hN : 0 < N := by unfold N population; positivity
  have hn : 0 ≤ M.mass x * N := mul_nonneg ENNReal.toReal_nonneg hN.le
  let i : Label (n+1) := ⟨⌊M.mass x * N⌋₊, (Nat.floor_lt hn).mpr (by
    simpa [N,population] using (mul_lt_mul_of_pos_right (M.mass_lt_one x) hN))⟩
  have hc : M.mass x ∈ Ico (i.val / N) ((i.val + 1 : ℝ) / N) :=
    ⟨(div_le_iff₀ hN).mpr (Nat.floor_le hn), (lt_div_iff₀ hN).mpr (Nat.lt_floor_add_one _)⟩
  have hw (y) : ({y | M.mass y = M.mass x}.indicator (1 : Point d → ℝ)) y ≤
      historicalMassBin M (n+1) i y := by
    by_cases h : M.mass y = M.mass x
    · have hy : y ∈ M.mass ⁻¹' Ico (i.val / N) ((i.val + 1 : ℝ) / N) := by rw [mem_preimage,h]; exact hc
      rw [historicalMassBin,indicator_of_mem hy,indicator_of_mem (show y ∈ {y | M.mass y = M.mass x} from h)]
    · rw [indicator_of_notMem (show y ∉ {y | M.mass y = M.mass x} from h)]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  apply Finset.le_sup'_of_le _ (Finset.mem_univ i)
  exact recordMean_mono S n ω J hw

/-- Alternative G4.19 from G4.15. The horizon constant is the one in G3.10. -/
theorem lpNorm_scaled_historicalAtomMaximum_le_bins (hInv : ∀ R ∈ S.moves, R.Invariant M.prior) (n p : ℕ)
    (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    let N := population (n+1)
    let A := fun ω => sqrt N * historicalAtomMaximum S n ⌈N*H⌉₊ ω
    MemLp A p (runLaw M n) ∧ lpNorm A p (runLaw M n) ≤
      historyConcentrationConstant M (6*(H+1)) * (2 + log N + p) / sqrt N := by
  intro N A
  let J := ⌈N*H⌉₊
  let X := fun ω => Finset.univ.sup' Finset.univ_nonempty
    (fun i => recordMean S n ω J (historicalMassBin M (n+1) i))
  have hN : 0 < N := by unfold N population; positivity
  have hb (i : Label (n+1)) (x) : historicalMassBin M (n+1) i x ≤ 1 := by
    unfold historicalMassBin
    exact indicator_le_self' (fun _ _ => zero_le_one) _
  obtain ⟨hx,hbnd⟩ := recordMean_family_lpNorm_le S hInv n J p hp hH le_rfl (historicalMassBin M (n+1))
    (fun _ => measurable_one.indicator (M.measurable_mass measurableSet_Ico))
    (fun _ => indicator_nonneg (fun _ _ => zero_le_one)) hb (integral_historicalMassBin_le M (n+1))
  have hd (ω) : ‖A ω‖ ≤ (sqrt N • X) ω := by
    have hn := historicalAtomMaximum_nonneg S n J ω
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ A ω from mul_nonneg (sqrt_nonneg _) hn)]
    exact mul_le_mul_of_nonneg_left (historicalAtomMaximum_le_binMax S n J ω) (sqrt_nonneg _)
  refine ⟨(hx.const_smul (sqrt N)).mono'
    ((measurable_historicalAtomMaximum S n J).const_mul _).aestronglyMeasurable
    (ae_of_all _ hd), (lpNorm_mono_real (hx.const_smul (sqrt N)) hd).trans ?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left hbnd (sqrt_nonneg N)).trans_eq
  rw [show (Fintype.card (Label (n+1)) : ℝ) = N by simp [Label,N,population]]
  change sqrt N * (2 * _ * (1 / N) + _ * 1 / N * (log N + p)) = _
  have hs := sqrt_pos.mpr hN
  field_simp
  rw [sq_sqrt hN.le]
  ring

theorem lpNorm_scaled_historicalAtomMaximum_uniform_bins (hInv : ∀ R ∈ S.moves, R.Invariant M.prior) (n p : ℕ)
    (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    let N := population (n+1)
    lpNorm (fun ω => sqrt N * historicalAtomMaximum S n ⌈N*H⌉₊ ω) p (runLaw M n) ≤
      historicalBinMomentBound M (6*(H+1)) p := by
  intro N
  have hN : 0 < N := by unfold N population; positivity
  have hN₂ : 2 ≤ N := by unfold N population; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hs := sqrt_pos.mpr hN
  have hlog := Real.log_le_sub_one_of_pos (div_pos hs (exp_pos 1))
  rw [Real.log_div hs.ne' (exp_pos 1).ne', Real.log_exp, Real.log_sqrt hN.le] at hlog
  have hb : log N/sqrt N ≤ 2/exp 1 := (div_le_iff₀ hs).mpr (by
    rw [show 2/exp 1 * sqrt N = 2*(sqrt N / exp 1) by ring]
    linarith only [hlog])
  have hv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 + (p:ℝ))
    (sqrt_pos.mpr (by norm_num : (0:ℝ)<2)) (sqrt_le_sqrt hN₂)
  refine (lpNorm_scaled_historicalAtomMaximum_le_bins S hInv n p hp hH).2.trans ?_
  rw [mul_div_assoc, historicalBinMomentBound]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [add_right_comm, add_div]
  exact add_le_add hv hb

/-- The root-population scaled maximal shell atom vanishes in every positive
integer moment, without any hypothesis about ties among recorded positions. -/
theorem tendsto_lpNorm_scaled_historicalAtomMaximum_bins (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    Tendsto (fun n => lpNorm (fun ω => sqrt (population (n+1)) *
      historicalAtomMaximum S n ⌈population (n+1)*H⌉₊ ω) p (runLaw M n)) atTop (𝓝 0) := by
  have hN := population_tendsto
  have hlog : Tendsto (fun n => log (population (n+1))/sqrt (population (n+1))) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using
      (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero.comp hN
  have hc : Tendsto (fun n => (2+(p:ℝ))/sqrt (population (n+1))) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) _
  refine squeeze_zero (fun _ => lpNorm_nonneg)
    (fun n => (lpNorm_scaled_historicalAtomMaximum_le_bins S hInv n p hp hH).2) ?_
  simpa only [← add_div,← mul_div_assoc,add_left_comm,add_assoc,add_zero,mul_zero] using
    (hlog.add hc).const_mul (historyConcentrationConstant M (6*(H+1)))

end ParticleReview.Batch
