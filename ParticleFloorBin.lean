module

public import ParticleFloorStride
public import ParticleFloorFamilyBounds
public import ParticleAdaptiveBinBound

/-! # Uniform moment bound for the largest historical shell

The bin index is independent of the row index. Raising the population
to a fixed integer power absorbs the fractional exponent. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Real
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

/-- Pathwise domination even at a level selected after observing the entire row. -/
theorem historicalAtomMaximum_le_floorBins (n b J : ℕ) (ω : Noise M.toSamplerData n) :
    S.historicalAtomMaximum n J ω ≤ Finset.univ.sup' Finset.univ_nonempty
      (fun i => S.recordMean n ω J (historicalMassBin M b i)) := by
  rw [S.historicalAtomMaximum_eq_recordedMassMax]
  apply Finset.sup'_le
  intro j _
  let x := S.recordedPosition n J ω j
  let N := population b
  have hN : 0 < N := by unfold N population; positivity
  have hn : 0 ≤ M.mass x * N := mul_nonneg ENNReal.toReal_nonneg hN.le
  let i : Label b := ⟨⌊M.mass x * N⌋₊, (Nat.floor_lt hn).mpr (by
    simpa [N,population] using (mul_lt_mul_of_pos_right (M.mass_lt_one x) hN))⟩
  have hc : M.mass x ∈ Ico (i.val / N) ((i.val + 1 : ℝ) / N) :=
    ⟨(div_le_iff₀ hN).mpr (Nat.floor_le hn), (lt_div_iff₀ hN).mpr (Nat.lt_floor_add_one _)⟩
  have hw (y) : ({y | M.mass y = M.mass x}.indicator (1 : Point d → ℝ)) y ≤
      historicalMassBin M b i y := by
    by_cases h : M.mass y = M.mass x
    · have hy : y ∈ M.mass ⁻¹' Ico (i.val / N) ((i.val + 1 : ℝ) / N) := by rw [mem_preimage,h]; exact hc
      rw [historicalMassBin,indicator_of_mem hy,indicator_of_mem (show y ∈ {y | M.mass y = M.mass x} from h)]
    · rw [indicator_of_notMem (show y ∉ {y | M.mass y = M.mass x} from h)]
      exact indicator_nonneg (fun _ _ => zero_le_one) _
  apply Finset.le_sup'_of_le _ (Finset.mem_univ i)
  exact add_le_add (div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => hw _) (show 0 ≤ population n by unfold population; positivity))
    (div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => hw _) (show 0 ≤ population n by unfold population; positivity))

theorem floor_atom_uniform {H θ : ℝ} {p : ℕ} (E : S.FloorFamilyBounds H θ p) :
    ∃ D : ℝ, ∀ n, let N := population n
                   let A := fun ω => sqrt N * S.historicalAtomMaximum n ⌈N*H⌉₊ ω
                   MemLp A p (runLaw M.toSamplerData n) ∧ lpNorm A p (runLaw M.toSamplerData n) ≤ D := by
  obtain ⟨s,hs,hθ⟩ := floor_stride_exists E.theta.1
  refine ⟨E.K * ((1+log 3+p) + s*(2/exp 1)),fun n => ?_⟩
  intro N A
  let b := (n+2)^s - 2
  have hN : 1 ≤ N := by unfold N population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hN' : 0 < N := by linarith
  have hb : population b = N^s := by
    have h : b + 2 = (n+2)^s :=
      Nat.sub_add_cancel (by have := le_self_pow₀ (show 1 ≤ n+2 by omega) (show s ≠ 0 by omega); omega)
    unfold population N
    unfold population
    exact_mod_cast h
  obtain ⟨Y,hY,hbnd,hdom,_⟩ := E.history n (historicalMassBin M b)
    (fun _ => measurable_one.indicator (M.measurable_mass measurableSet_Ico))
    (fun _ => indicator_nonneg (fun _ _ => zero_le_one))
    (fun _ _ => (indicator_le_self' (fun _ _ => zero_le_one) _).trans (by norm_num : (1:ℝ) ≤ 2))
    (integral_historicalMassBin_le M b)
  have hd (ω) : ‖A ω‖ ≤ (sqrt N • Y) ω := by
    have hn := S.historicalAtomMaximum_nonneg n ⌈N*H⌉₊ ω
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ A ω from mul_nonneg (sqrt_nonneg _) hn)]
    exact mul_le_mul_of_nonneg_left ((S.historicalAtomMaximum_le_floorBins n b _ ω).trans
      (Finset.sup'_le _ _ fun i _ => hdom ω i)) (sqrt_nonneg _)
  refine ⟨(hY.const_smul (sqrt N)).mono'
    ((S.measurable_historicalAtomMaximum n _).const_mul _).aestronglyMeasurable
    (ae_of_all _ hd), (lpNorm_mono_real (hY.const_smul (sqrt N)) hd).trans ?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hbnd (sqrt_nonneg N)).trans ?_
  rw [show (Fintype.card (Label b) : ℝ) = population b by simp [Label,population],hb,
    Real.log_mul (by norm_num) (by positivity),Real.log_pow,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ E.pos.le
  have hσ := floor_stride_pow hθ hN
  have hr := sqrt_pos.mpr hN'
  have hlog := Real.log_le_sub_one_of_pos (div_pos hr (exp_pos 1))
  rw [Real.log_div hr.ne' (exp_pos 1).ne',Real.log_exp,Real.log_sqrt hN'.le] at hlog
  have hlog' : log N/sqrt N ≤ 2/exp 1 := (div_le_iff₀ hr).mpr (by
    rw [show 2/exp 1 * sqrt N = 2*(sqrt N / exp 1) by ring]
    linarith only [hlog])
  have h₁ : 1 ≤ sqrt N := Real.one_le_sqrt.mpr hN
  have h₂ : 0 ≤ log 3 := Real.log_nonneg (by norm_num)
  refine (mul_le_mul_of_nonneg_left (add_le_add hσ le_rfl) hr.le).trans ?_
  change sqrt N * (1/N + (log 3 + s * log N + p)/N) ≤ _
  calc
    _ = (1 + log 3 + p) / sqrt N + s * (log N / sqrt N) := by
      field_simp
      rw [sq_sqrt hN'.le]
      ring
    _ ≤ _ := add_le_add (div_le_self (by positivity) h₁)
      (mul_le_mul_of_nonneg_left hlog' (by positivity))

end ParticleReview.AdaptiveRule
