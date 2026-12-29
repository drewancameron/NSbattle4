module

public import ParticleMeshBirthHistory

/-! # Pathwise mixed variation for disjoint rank intervals

Each pair of birth indicators has zero product. Summing the remaining
terms uses the two exact historical count increments. The same square
integrable majorant can cover both counts on the entire prefix. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {l a b c : ℝ}

theorem meshCell_disjoint (hab : a ≤ b) (n : ℕ) (y : Point d) :
    meshCell M l a n y * meshCell M b c n y = 0 := by
  unfold meshCell
  split_ifs <;> simp_all only [mem_Ico,mul_zero,zero_mul,one_mul]
  grind

theorem meshCell_birth_sum (l a : ℝ) (n j : ℕ) (ω : Noise M.toSamplerData n) :
    (∑ k ∈ Finset.range j, meshCell M l a n (birth M.toSamplerData n ω (k+1))) ≤
      (meshHistoryCount M l a n ω j : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ,meshHistoryCount_succ]
    exact add_le_add ih le_rfl

theorem meshCross_majorant (ha : 0 ≤ a) (hc : 0 ≤ c) (J : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∃ U : Noise M.toSamplerData n → ℝ,
      Integrable (fun ω => U ω ^ 2) (runLaw M.toSamplerData n) ∧
      (∫ ω, U ω ^ 2 ∂runLaw M.toSamplerData n) ≤ D ∧
      ∀ ω k, k ≤ completed n J → ∀ l b : ℝ,
        1 + (meshHistoryCount M l a n ω k : ℝ) ≤ U ω ∧
        1 + (meshHistoryCount M b c n ω k : ℝ) ≤ U ω := by
  obtain ⟨A,_,hA⟩ := meshHistory_majorant M ha J
  obtain ⟨C,_,hC⟩ := meshHistory_majorant M hc J
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine ⟨(1+(A+C))^2,sq_nonneg _,?_⟩
  filter_upwards [hN.eventually (eventually_ge_atTop a),hN.eventually (eventually_ge_atTop c)]
    with n ha' hc'
  let μ := runLaw M.toSamplerData n
  obtain ⟨V,hV,hv,hv'⟩ := hA n ha'
  obtain ⟨W,hW,hw,hw'⟩ := hC n hc'
  obtain ⟨U,hU,hu,hu'⟩ := (L2Cap.const μ zero_le_one).add
    ((L2Cap.of_norm hV hv).add (L2Cap.of_norm hW hw))
  have heq : (lpNorm U 2 μ)^2 = ∫ ω, (U ω)^2 ∂μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hU.aestronglyMeasurable]
    norm_num [← Real.sqrt_eq_rpow,← one_div,Real.norm_eq_abs,
      Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg (U ω))]
  refine ⟨U,hU.integrable_sq,heq.ge.trans (pow_le_pow_left₀ lpNorm_nonneg hu 2),?_⟩
  intro ω k hk l b
  have h1 := (hv' ω k hk l).trans (le_abs_self _)
  have h2 := (hw' ω k hk b).trans (le_abs_self _)
  exact ⟨(add_le_add le_rfl (h1.trans (le_add_of_nonneg_right (abs_nonneg _)))).trans (hu' ω),
    (add_le_add le_rfl (h2.trans (le_add_of_nonneg_left (abs_nonneg _)))).trans (hu' ω)⟩

theorem meshCross_bound (hab : a ≤ b) (n J : ℕ) (ω : Noise M.toSamplerData n)
    {A B U : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hU : ∀ k ≤ completed n J,
        1 + (meshHistoryCount M l a n ω k : ℝ) ≤ U ∧
        1 + (meshHistoryCount M b c n ω k : ℝ) ≤ U)
    {F G : ℕ → ℂ}
    (hf : ∀ k < completed n J, ‖F (k+1) - F k‖ ≤
      A / population n * (1 + (meshHistoryCount M l a n ω k : ℝ)) +
        meshCell M l a n (birth M.toSamplerData n ω (k+1)))
    (hg : ∀ k < completed n J, ‖G (k+1) - G k‖ ≤
      B / population n * (1 + (meshHistoryCount M b c n ω k : ℝ)) +
        meshCell M b c n (birth M.toSamplerData n ω (k+1))) :
    (∑ k ∈ Finset.range (completed n J), ‖F (k+1) - F k‖ * ‖G (k+1) - G k‖) ≤
      ((J:ℝ)*A*B+A+B) / population n * U^2 := by
  let N := population n
  let i := fun k => meshCell M l a n (birth M.toSamplerData n ω (k+1))
  let j := fun k => meshCell M b c n (birth M.toSamplerData n ω (k+1))
  let m := completed n J
  have hN : 0 < N := by unfold N population; positivity
  have h1 := hU m le_rfl
  have hi : (∑ k ∈ Finset.range m, i k) ≤ U :=
    (meshCell_birth_sum M l a n m ω).trans ((le_add_of_nonneg_left zero_le_one).trans h1.1)
  have hj : (∑ k ∈ Finset.range m, j k) ≤ U :=
    (meshCell_birth_sum M b c n m ω).trans ((le_add_of_nonneg_left zero_le_one).trans h1.2)
  have hu : 0 ≤ U := (Nat.cast_nonneg _).trans ((le_add_of_nonneg_left zero_le_one).trans h1.1)
  have hm : (m:ℝ) ≤ N * J := Nat.floor_le (by positivity)
  calc
    _ ≤ ∑ k ∈ Finset.range m,
        ((A/N*U)*(B/N*U) + A/N*U*j k + B/N*U*i k) := by
      refine Finset.sum_le_sum fun k hk => ?_
      have h := Finset.mem_range.mp hk
      have hf' := (hf k h).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hU k h.le).1 (div_nonneg hA hN.le)) le_rfl)
      have hg' := (hg k h).trans (add_le_add
        (mul_le_mul_of_nonneg_left (hU k h.le).2 (div_nonneg hB hN.le)) le_rfl)
      refine (mul_le_mul hf' hg' (norm_nonneg _) ((norm_nonneg _).trans hf')).trans_eq ?_
      have hzero : i k * j k = 0 := meshCell_disjoint M hab n _
      change (A/N*U + i k) * (B/N*U + j k) = _
      linarith only [hzero]
    _ ≤ N * J * ((A/N*U)*(B/N*U)) + A/N*U*U + B/N*U*U := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,
        nsmul_eq_mul,← Finset.mul_sum,← Finset.mul_sum]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hm (by positivity))
        (mul_le_mul_of_nonneg_left hj (by positivity))) (mul_le_mul_of_nonneg_left hi (by positivity))
    _ = _ := by
      change _ = ((J:ℝ)*A*B+A+B) / N * U^2
      field_simp

end ParticleReview.Shrinking
