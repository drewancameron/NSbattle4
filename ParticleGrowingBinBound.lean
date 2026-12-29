module

public import ParticleGrowingHigherMoments
public import ParticleGrowingClock
public import HistoricalBinBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Historical shell atoms for growing batches (G4.19)

Use the N deterministic bins of the mass coordinate. Repeated masses at
different physical sites contribute to the same atom on every noise row. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology
open NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Largest historical mass-level atom over all completed events up to J. -/
def historicalAtomMaximum (k : Width n) (J : ℕ) (ω : Noise M k) : ℝ :=
  sSup {b : ℝ | ∃ l ≤ J, ∃ a : ℝ, b = recordMean S k ω l ({x | M.mass x = a}.indicator 1)}

/-- Index all recorded positions through J, allowing repeated sites. -/
def recordedPosition (k : Width n) (J : ℕ) (ω : Noise M k) :
    Label n ⊕ Fin J × Slot k → Point d
  | .inl i => ω.1 i
  | .inr (l,i) => birth S k ω (l.val+1) i

theorem monotone_recordMean (k : Width n) (ω : Noise M k)
    {f : Point d → ℝ} (hf : 0 ≤ f) : Monotone (fun j => recordMean S k ω j f) := by
  apply monotone_nat_of_le_succ
  intro j
  rw [recordMean_succ S]
  exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun _ _ => hf _) (by unfold population; positivity))

/-- Monotonicity reduces to the last event. A shell unrepresented among
the recorded masses contributes zero. -/
private theorem recordMean_le_recordedMassMax (k : Width n) (J : ℕ) (ω : Noise M k)
    {l : ℕ} (hj : l ≤ J) (a : ℝ) :
    recordMean S k ω l ({x | M.mass x = a}.indicator 1) ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i => recordMean S k ω J
        ({x | M.mass x = M.mass (recordedPosition S k J ω i)}.indicator 1)) := by
  let z i := M.mass (recordedPosition S k J ω i)
  let f (a : ℝ) := {x | M.mass x = a}.indicator (1 : Point d → ℝ)
  let X := Finset.univ.sup' Finset.univ_nonempty (fun i => recordMean S k ω J (f (z i)))
  have hn (a) : 0 ≤ f a := indicator_nonneg fun _ _ => zero_le_one
  have hx (i) : recordMean S k ω J (f (z i)) ≤ X :=
    Finset.le_sup' (fun j => recordMean S k ω J (f (z j))) (Finset.mem_univ i)
  apply (monotone_recordMean S k ω (hn a) hj).trans
  by_cases h : ∃ i, z i = a
  · obtain ⟨i,rfl⟩ := h
    exact hx i
  push Not at h
  have hi (i : Label n) : f a (ω.1 i) = 0 :=
    indicator_of_notMem (show ω.1 i ∉ {x | M.mass x = a} from h (.inl i)) _
  have hb (i : ℕ) (hi : i ∈ Finset.range J) :
      (∑ b, f a (birth S k ω (i+1) b)) = 0 := by
    apply Finset.sum_eq_zero
    intro b _
    exact indicator_of_notMem (show birth S k ω (i+1) b ∉ {x | M.mass x = a} from
      h (.inr (⟨i,Finset.mem_range.mp hi⟩,b))) _
  have he : recordMean S k ω J (f a) = 0 := by
    simp only [recordMean,hi,Finset.sum_const_zero,Finset.sum_eq_zero hb,
      zero_div,add_zero]
  apply he.trans_le
  exact (recordMean_nonneg S k ω J (hn _)).trans (hx (.inl 0))

/-- At the last event one need only test the mass values of recorded labels.
Every label on a tested shell contributes, including those at other sites. -/
theorem historicalAtomMaximum_eq_recordedMassMax (k : Width n) (J : ℕ)
    (ω : Noise M k) :
    historicalAtomMaximum S k J ω = Finset.univ.sup' Finset.univ_nonempty
      (fun i => recordMean S k ω J
        ({x | M.mass x = M.mass (recordedPosition S k J ω i)}.indicator 1)) := by
  let z i := M.mass (recordedPosition S k J ω i)
  let f (a : ℝ) := {x | M.mass x = a}.indicator (1 : Point d → ℝ)
  let s := {v : ℝ | ∃ l ≤ J, ∃ a, v = recordMean S k ω l (f a)}
  let X := Finset.univ.sup' Finset.univ_nonempty (fun i => recordMean S k ω J (f (z i)))
  have hu : X ∈ upperBounds s := by
    rintro _ ⟨l,hj,a,rfl⟩
    exact recordMean_le_recordedMassMax S k J ω hj a
  change sSup s = X
  apply le_antisymm (csSup_le (s := s) ⟨recordMean S k ω J (f 0),J,le_rfl,0,rfl⟩ (fun _ hv => hu hv))
  exact Finset.sup'_le _ _ fun i _ => le_csSup (s := s) ⟨X,hu⟩ ⟨J,le_rfl,z i,rfl⟩

theorem recordMean_le_historicalAtomMaximum (k : Width n) (J : ℕ)
    (ω : Noise M k) {l : ℕ} (hj : l ≤ J) (a : ℝ) :
    recordMean S k ω l ({x | M.mass x = a}.indicator 1) ≤ historicalAtomMaximum S k J ω := by
  rw [historicalAtomMaximum_eq_recordedMassMax S]
  exact recordMean_le_recordedMassMax S k J ω hj a

theorem historicalAtomMaximum_nonneg (k : Width n) (J : ℕ) (ω : Noise M k) :
    0 ≤ historicalAtomMaximum S k J ω :=
  (recordMean_nonneg S k ω 0 (indicator_nonneg (fun _ _ => zero_le_one))).trans
    (recordMean_le_historicalAtomMaximum S k J ω (Nat.zero_le _) 0)

/-- The next batch after any grid point through H is covered by the
larger deterministic horizon, also when H = 0. -/
theorem recordMean_shell_le (k : Width n) (ω : Noise M k) {j : ℕ} {H : ℝ}
    (hk : time k j ≤ H) (a : ℝ) :
    recordMean S k ω (j+1) ({x | M.mass x = a}.indicator 1) ≤
      historicalAtomMaximum S k ⌈(H+1) / fraction k⌉₊ ω := by
  apply recordMean_le_historicalAtomMaximum
  apply Nat.add_one_le_ceil_iff.mpr
  exact (lt_div_iff₀ (fraction_pos k)).mpr
    (((sequential_le_time k j).trans hk).trans_lt (lt_add_one H))

theorem measurable_historicalAtomMaximum (k : Width n) (J : ℕ) :
    Measurable (historicalAtomMaximum S k J) := by
  let z (i : Label n ⊕ Fin J × Slot k) (ω : Noise M k) :=
    M.mass (recordedPosition S k J ω i)
  let g i ω := recordMean S k ω J ({x | M.mass x = z i ω}.indicator 1)
  have hg i : Measurable (g i) := by
    have hz : Measurable (z i) := by
      apply M.measurable_mass.comp
      cases i with
      | inl l => exact (measurable_pi_apply l).comp measurable_fst
      | inr l =>
        rcases l with ⟨l,b⟩
        exact (measurable_pi_apply b).comp (measurable_birth S k (l.val+1))
    have he {Y : Noise M k → Point d} (hy : Measurable Y) :
        Measurable (fun ω => ({x | M.mass x = z i ω}.indicator (1 : Point d → ℝ)) (Y ω)) :=
      measurable_const.indicator (measurableSet_eq_fun (M.measurable_mass.comp hy) hz)
    simp only [g,recordMean]
    exact ((Finset.measurable_fun_sum _ fun l _ => he ((measurable_pi_apply l).comp measurable_fst)).add
      (Finset.measurable_fun_sum _ fun l _ => Finset.measurable_fun_sum _ fun b _ =>
        he ((measurable_pi_apply b).comp (measurable_birth S k (l+1))))).div_const _
  convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hg i) using 1
  ext ω
  rw [historicalAtomMaximum_eq_recordedMassMax S]
  exact (Finset.sup'_apply Finset.univ_nonempty g ω).symm

/-- Pathwise domination even at a level selected after observing the entire row. -/
theorem historicalAtomMaximum_le_binMax (k : Width n) (J : ℕ) (ω : Noise M k) :
    historicalAtomMaximum S k J ω ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i => recordMean S k ω J (historicalMassBin M n i)) := by
  rw [historicalAtomMaximum_eq_recordedMassMax S]
  apply Finset.sup'_le
  intro l _
  let x := recordedPosition S k J ω l
  let N := population n
  have hN : 0 < N := by unfold N population; positivity
  have hn : 0 ≤ M.mass x * N := mul_nonneg ENNReal.toReal_nonneg hN.le
  let i : Label n := ⟨⌊M.mass x * N⌋₊, (Nat.floor_lt hn).mpr (by
    simpa [N,population] using (mul_lt_mul_of_pos_right (M.mass_lt_one x) hN))⟩
  have hc : M.mass x ∈ Ico (i.val / N) ((i.val + 1 : ℝ) / N) :=
    ⟨(div_le_iff₀ hN).mpr (Nat.floor_le hn), (lt_div_iff₀ hN).mpr (Nat.lt_floor_add_one _)⟩
  have hw (y) : ({y | M.mass y = M.mass x}.indicator (1 : Point d → ℝ)) y ≤
      historicalMassBin M n i y := by
    by_cases h : M.mass y = M.mass x
    · have hy : y ∈ M.mass ⁻¹' Ico (i.val / N) ((i.val + 1 : ℝ) / N) := by rw [mem_preimage,h]; exact hc
      rw [historicalMassBin,indicator_of_mem hy,indicator_of_mem (show y ∈ {y | M.mass y = M.mass x} from h)]
    · rw [indicator_of_notMem (show y ∉ {y | M.mass y = M.mass x} from h)]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  apply Finset.le_sup'_of_le _ (Finset.mem_univ i)
  exact recordMean_mono S k ω J hw

/-- Alternative G4.19 from G4.15. The horizon constant is the one in G3.10. -/
theorem lpNorm_scaled_historicalAtomMaximum_le_bins (hInv : ∀ R ∈ S.moves, R.Invariant M.prior) (k : Width n) (p : ℕ)
    (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) (hk : fraction k ≤ 1/2) :
    let N := population n
    let A := fun ω => sqrt N * historicalAtomMaximum S k ⌈H / fraction k⌉₊ ω
    MemLp A p (runLaw M k) ∧ lpNorm A p (runLaw M k) ≤
      historyConcentrationConstant M H * (2 + log N + p) / sqrt N := by
  intro N A
  let J := ⌈H / fraction k⌉₊
  let X := fun ω => Finset.univ.sup' Finset.univ_nonempty
    (fun i => recordMean S k ω J (historicalMassBin M n i))
  have hN : 0 < N := by unfold N population; positivity
  have hb (i : Label n) (x) : historicalMassBin M n i x ≤ 1 := by
    unfold historicalMassBin
    exact indicator_le_self' (fun _ _ => zero_le_one) _
  obtain ⟨hx,hbnd⟩ := recordMean_family_lpNorm_le S hInv k J p hp hH hk le_rfl (historicalMassBin M n)
    (fun _ => measurable_one.indicator (M.measurable_mass measurableSet_Ico))
    (fun _ => indicator_nonneg (fun _ _ => zero_le_one)) hb (integral_historicalMassBin_le M n)
  have hd (ω) : ‖A ω‖ ≤ (sqrt N • X) ω := by
    have hn := historicalAtomMaximum_nonneg S k J ω
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ A ω from mul_nonneg (sqrt_nonneg _) hn)]
    exact mul_le_mul_of_nonneg_left (historicalAtomMaximum_le_binMax S k J ω) (sqrt_nonneg _)
  refine ⟨(hx.const_smul (sqrt N)).mono'
    ((measurable_historicalAtomMaximum S k J).const_mul _).aestronglyMeasurable
    (ae_of_all _ hd), (lpNorm_mono_real (hx.const_smul (sqrt N)) hd).trans ?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left hbnd (sqrt_nonneg N)).trans_eq
  rw [show (Fintype.card (Label n) : ℝ) = N by simp [Label,N,population]]
  change sqrt N * (2 * _ * (1 / N) + _ * 1 / N * (log N + p)) = _
  have hs := sqrt_pos.mpr hN
  field_simp
  rw [sq_sqrt hN.le]
  ring

theorem lpNorm_scaled_historicalAtomMaximum_uniform_bins (hInv : ∀ R ∈ S.moves, R.Invariant M.prior) (k : Width n) (p : ℕ)
    (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) (hk : fraction k ≤ 1/2) :
    let N := population n
    lpNorm (fun ω => sqrt N * historicalAtomMaximum S k ⌈H / fraction k⌉₊ ω) p (runLaw M k) ≤
      historicalBinMomentBound M H p := by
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
  refine (lpNorm_scaled_historicalAtomMaximum_le_bins S hInv k p hp hH hk).2.trans ?_
  rw [mul_div_assoc, historicalBinMomentBound]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [add_right_comm, add_div]
  exact add_le_add hv hb

/-- G4.19 at growing widths. The maximum runs through the ceiling
of H/p batches. Eventually deleting at most half the cloud suffices,
which includes every sequence with p tending to zero. -/
theorem tendsto_lpNorm_scaled_historicalAtomMaximum_bins
    (hInv : ∀ R ∈ S.moves, R.Invariant M.prior) (K : ∀ n, Width n)
    (hk : ∀ᶠ n in atTop, fraction (K n) ≤ 1/2) (p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    Tendsto (fun n => lpNorm (fun ω => sqrt (population n) *
      historicalAtomMaximum S (K n) ⌈H / fraction (K n)⌉₊ ω) p (runLaw M (K n))) atTop (𝓝 0) := by
  have hN := population_tendsto
  have hlog : Tendsto (fun n => log (population n)/sqrt (population n)) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using
      (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero.comp hN
  have hc : Tendsto (fun n => (2+(p:ℝ))/sqrt (population n)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) _
  refine squeeze_zero' (Eventually.of_forall fun _ => lpNorm_nonneg)
    (hk.mono fun n hn => (lpNorm_scaled_historicalAtomMaximum_le_bins S hInv
      (K n) p hp hH hn).2) ?_
  simpa only [← add_div,← mul_div_assoc,add_left_comm,add_assoc,add_zero,mul_zero] using
    (hlog.add hc).const_mul (historyConcentrationConstant M H)

end ParticleReview.Growing
