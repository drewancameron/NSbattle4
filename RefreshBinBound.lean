module

public import RefreshHigherMoments
public import HistoricalBinBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Historical shell atoms for ordered refreshment schedules (G4.19)

Use the N deterministic bins of the mass coordinate. Repeated masses at
different physical sites contribute to the same atom on every noise row. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Largest historical mass-level atom over all completed events up to J. -/
def historicalAtomMaximum (n J : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  sSup {b : ℝ | ∃ j ≤ J, ∃ a : ℝ, b = S.recordMean n ω j ({x | M.mass x = a}.indicator 1)}

/-- Index all recorded positions through J, allowing repeated sites. -/
def recordedPosition (n J : ℕ) (ω : Noise M.toSamplerData n) :
    Label n ⊕ Fin J → Point d
  | .inl i => ω.1 i
  | .inr j => S.birth n ω (j.val+1)

theorem monotone_recordMean (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hf : 0 ≤ f) : Monotone (fun k => S.recordMean n ω k f) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [S.recordMean_succ]
  exact le_add_of_nonneg_right (div_nonneg (hf _) (by unfold population; positivity))

/-- Monotonicity reduces to the last event. A shell unrepresented among
the recorded masses contributes zero. -/
private theorem recordMean_le_recordedMassMax (n J : ℕ) (ω : Noise M.toSamplerData n)
    {j : ℕ} (hj : j ≤ J) (a : ℝ) :
    S.recordMean n ω j ({x | M.mass x = a}.indicator 1) ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i => S.recordMean n ω J
        ({x | M.mass x = M.mass (S.recordedPosition n J ω i)}.indicator 1)) := by
  let z i := M.mass (S.recordedPosition n J ω i)
  let f (a : ℝ) := {x | M.mass x = a}.indicator (1 : Point d → ℝ)
  let X := Finset.univ.sup' Finset.univ_nonempty (fun i => S.recordMean n ω J (f (z i)))
  have hn (a) : 0 ≤ f a := indicator_nonneg fun _ _ => zero_le_one
  have hx (i) : S.recordMean n ω J (f (z i)) ≤ X :=
    Finset.le_sup' (fun k => S.recordMean n ω J (f (z k))) (Finset.mem_univ i)
  apply (S.monotone_recordMean n ω (hn a) hj).trans
  by_cases h : ∃ i, z i = a
  · obtain ⟨i,rfl⟩ := h
    exact hx i
  push Not at h
  have hi (i : Label n) : f a (ω.1 i) = 0 :=
    indicator_of_notMem (show ω.1 i ∉ {x | M.mass x = a} from h (.inl i)) _
  have hb (i : ℕ) (hi : i ∈ Finset.range J) :
      f a (S.birth n ω (i+1)) = 0 :=
    indicator_of_notMem (show S.birth n ω (i+1) ∉ {x | M.mass x = a} from h (.inr ⟨i,Finset.mem_range.mp hi⟩)) _
  have he : S.recordMean n ω J (f a) = 0 := by
    simp only [recordMean,liveMean,live,hi,Finset.sum_const_zero,Finset.sum_eq_zero hb,
      zero_div,add_zero]
  apply he.trans_le
  exact (S.recordMean_nonneg n ω J (hn _)).trans (hx (.inl 0))

/-- At the last event one need only test the mass values of recorded labels.
Every label on a tested shell contributes, including those at other sites. -/
theorem historicalAtomMaximum_eq_recordedMassMax (n J : ℕ)
    (ω : Noise M.toSamplerData n) :
    S.historicalAtomMaximum n J ω = Finset.univ.sup' Finset.univ_nonempty
      (fun i => S.recordMean n ω J
        ({x | M.mass x = M.mass (S.recordedPosition n J ω i)}.indicator 1)) := by
  let z i := M.mass (S.recordedPosition n J ω i)
  let f (a : ℝ) := {x | M.mass x = a}.indicator (1 : Point d → ℝ)
  let s := {v : ℝ | ∃ j ≤ J, ∃ a, v = S.recordMean n ω j (f a)}
  let X := Finset.univ.sup' Finset.univ_nonempty (fun i => S.recordMean n ω J (f (z i)))
  have hu : X ∈ upperBounds s := by
    rintro _ ⟨j,hj,a,rfl⟩
    exact S.recordMean_le_recordedMassMax n J ω hj a
  change sSup s = X
  apply le_antisymm (csSup_le (s := s) ⟨S.recordMean n ω J (f 0),J,le_rfl,0,rfl⟩ (fun _ hv => hu hv))
  exact Finset.sup'_le _ _ fun i _ => le_csSup (s := s) ⟨X,hu⟩ ⟨J,le_rfl,z i,rfl⟩

theorem recordMean_le_historicalAtomMaximum (n J : ℕ)
    (ω : Noise M.toSamplerData n) {j : ℕ} (hj : j ≤ J) (a : ℝ) :
    S.recordMean n ω j ({x | M.mass x = a}.indicator 1) ≤ S.historicalAtomMaximum n J ω := by
  rw [S.historicalAtomMaximum_eq_recordedMassMax]
  exact S.recordMean_le_recordedMassMax n J ω hj a

theorem historicalAtomMaximum_nonneg (n J : ℕ) (ω : Noise M.toSamplerData n) :
    0 ≤ S.historicalAtomMaximum n J ω :=
  (S.recordMean_nonneg n ω 0 (indicator_nonneg (fun _ _ => zero_le_one))).trans
    (S.recordMean_le_historicalAtomMaximum n J ω (Nat.zero_le _) 0)

/-- The ceiling event is needed only for a nonzero fractional birth. -/
theorem recordAt_shell_le_historicalAtomMaximum {H : ℝ} (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) (a : ℝ) :
    S.recordAt n ω t ({x | M.mass x = a}.indicator 1) ≤
      S.historicalAtomMaximum n ⌈population n * H⌉₊ ω := by
  have hN : 0 ≤ population n := by unfold population; positivity
  have hth := mul_le_mul_of_nonneg_left t.property.2 hN
  have hfl := Nat.floor_le (mul_nonneg hN t.property.1)
  simp only [recordAt]
  split_ifs with he
  · exact S.recordMean_le_historicalAtomMaximum n _ ω
      ((Nat.floor_le_ceil _).trans (Nat.ceil_mono hth)) a
  · have hj : completed n t + 1 ≤ ⌈population n * H⌉₊ := by
      apply Nat.add_one_le_ceil_iff.mpr
      exact (lt_of_le_of_ne hfl (fun h => he (sub_eq_zero.mpr h.symm))).trans_le hth
    apply le_trans _ (S.recordMean_le_historicalAtomMaximum n _ ω hj a)
    rw [S.recordMean_succ]
    apply add_le_add_right
    apply div_le_div_of_nonneg_right _ hN
    exact mul_le_of_le_one_left (indicator_nonneg (fun _ _ => zero_le_one) _)
      (Nat.self_sub_floor_lt_one _).le

theorem measurable_historicalAtomMaximum (n J : ℕ) :
    Measurable (S.historicalAtomMaximum n J) := by
  let z (i : Label n ⊕ Fin J) (ω : Noise M.toSamplerData n) :=
    M.mass (S.recordedPosition n J ω i)
  let g i ω := S.recordMean n ω J ({x | M.mass x = z i ω}.indicator 1)
  have hg i : Measurable (g i) := by
    have hz : Measurable (z i) := by
      apply M.measurable_mass.comp
      cases i with
      | inl j => exact (measurable_pi_apply j).comp measurable_fst
      | inr j => exact S.measurable_birth _ _
    have he {Y : Noise M.toSamplerData n → Point d} (hy : Measurable Y) :
        Measurable (fun ω => ({x | M.mass x = z i ω}.indicator (1 : Point d → ℝ)) (Y ω)) :=
      measurable_const.indicator (measurableSet_eq_fun (M.measurable_mass.comp hy) hz)
    simp only [g,recordMean,liveMean,live]
    exact ((Finset.measurable_fun_sum _ fun j _ => he ((measurable_pi_apply j).comp measurable_fst)).div_const _).add
      ((Finset.measurable_fun_sum _ fun j _ => he (S.measurable_birth _ _)).div_const _)
  convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hg i) using 1
  ext ω
  rw [S.historicalAtomMaximum_eq_recordedMassMax]
  exact (Finset.sup'_apply Finset.univ_nonempty g ω).symm

/-- Pathwise domination even at a level selected after observing the entire row. -/
theorem historicalAtomMaximum_le_binMax (n J : ℕ) (ω : Noise M.toSamplerData n) :
    S.historicalAtomMaximum n J ω ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i => S.recordMean n ω J (historicalMassBin M n i)) := by
  rw [S.historicalAtomMaximum_eq_recordedMassMax]
  apply Finset.sup'_le
  intro j _
  let x := S.recordedPosition n J ω j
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
  exact add_le_add (div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => hw _) hN.le)
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => hw _) hN.le)

/-- Alternative G4.19 from G4.15. The horizon constant is the one in G3.10. -/
theorem lpNorm_scaled_historicalAtomMaximum_le_bins (hInv : ∀ R ∈ S.moves, R.Invariant M.prior) (n p : ℕ)
    (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    let N := population n
    let A := fun ω => sqrt N * S.historicalAtomMaximum n ⌈N*H⌉₊ ω
    MemLp A p (runLaw M.toSamplerData n) ∧ lpNorm A p (runLaw M.toSamplerData n) ≤
      historyConcentrationConstant M H * (2 + log N + p) / sqrt N := by
  intro N A
  let J := ⌈N*H⌉₊
  let X := fun ω => Finset.univ.sup' Finset.univ_nonempty
    (fun i => S.recordMean n ω J (historicalMassBin M n i))
  have hN : 0 < N := by unfold N population; positivity
  have hb (i : Label n) (x) : historicalMassBin M n i x ≤ 1 := by
    unfold historicalMassBin
    exact indicator_le_self' (fun _ _ => zero_le_one) _
  obtain ⟨hx,hbnd⟩ := S.recordMean_family_lpNorm_le hInv n J p hp hH le_rfl (historicalMassBin M n)
    (fun _ => measurable_one.indicator (M.measurable_mass measurableSet_Ico))
    (fun _ => indicator_nonneg (fun _ _ => zero_le_one)) hb (integral_historicalMassBin_le M n)
  have hd (ω) : ‖A ω‖ ≤ (sqrt N • X) ω := by
    have hn := S.historicalAtomMaximum_nonneg n J ω
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ A ω from mul_nonneg (sqrt_nonneg _) hn)]
    exact mul_le_mul_of_nonneg_left (S.historicalAtomMaximum_le_binMax n J ω) (sqrt_nonneg _)
  refine ⟨(hx.const_smul (sqrt N)).mono'
    ((S.measurable_historicalAtomMaximum n J).const_mul _).aestronglyMeasurable
    (ae_of_all _ hd), (lpNorm_mono_real (hx.const_smul (sqrt N)) hd).trans ?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left hbnd (sqrt_nonneg N)).trans_eq
  rw [show (Fintype.card (Label n) : ℝ) = N by simp [Label,N,population]]
  change sqrt N * (2 * _ * (1 / N) + _ * 1 / N * (log N + p)) = _
  have hs := sqrt_pos.mpr hN
  field_simp
  rw [sq_sqrt hN.le]
  ring

theorem lpNorm_scaled_historicalAtomMaximum_uniform_bins (hInv : ∀ R ∈ S.moves, R.Invariant M.prior) (n p : ℕ)
    (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    let N := population n
    lpNorm (fun ω => sqrt N * S.historicalAtomMaximum n ⌈N*H⌉₊ ω) p (runLaw M.toSamplerData n) ≤
      historicalBinMomentBound M H p := by
  intro N
  have hN : 0 < N := by unfold N population; positivity
  have hN₂ : 2 ≤ N := by unfold N population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs := sqrt_pos.mpr hN
  have hlog := Real.log_le_sub_one_of_pos (div_pos hs (exp_pos 1))
  rw [Real.log_div hs.ne' (exp_pos 1).ne', Real.log_exp, Real.log_sqrt hN.le] at hlog
  have hb : log N/sqrt N ≤ 2/exp 1 := (div_le_iff₀ hs).mpr (by
    rw [show 2/exp 1 * sqrt N = 2*(sqrt N / exp 1) by ring]
    linarith only [hlog])
  have hv := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 + (p:ℝ))
    (sqrt_pos.mpr (by norm_num : (0:ℝ)<2)) (sqrt_le_sqrt hN₂)
  refine (S.lpNorm_scaled_historicalAtomMaximum_le_bins hInv n p hp hH).2.trans ?_
  rw [mul_div_assoc, historicalBinMomentBound]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [add_right_comm, add_div]
  exact add_le_add hv hb

/-- The root-population scaled maximal shell atom vanishes in every positive
integer moment, without any hypothesis about ties among recorded positions. -/
theorem tendsto_lpNorm_scaled_historicalAtomMaximum_bins (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    Tendsto (fun n => lpNorm (fun ω => sqrt (population n) *
      S.historicalAtomMaximum n ⌈population n*H⌉₊ ω) p (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n => log (population n)/sqrt (population n)) atTop (𝓝 0) := by
    simpa [Real.sqrt_eq_rpow,Function.comp_def] using
      (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).tendsto_div_nhds_zero.comp hN
  have hc : Tendsto (fun n => (2+(p:ℝ))/sqrt (population n)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) _
  refine squeeze_zero (fun _ => lpNorm_nonneg)
    (fun n => (S.lpNorm_scaled_historicalAtomMaximum_le_bins hInv n p hp hH).2) ?_
  simpa only [← add_div,← mul_div_assoc,add_left_comm,add_assoc,add_zero,mul_zero] using
    (hlog.add hc).const_mul (historyConcentrationConstant M H)

end NestedSampling.RefreshSchedule
