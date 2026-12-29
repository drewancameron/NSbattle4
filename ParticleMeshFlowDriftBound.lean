module

public import ParticleMeshFlowDriftEvent

/-! # Summation of the drift and variation errors

The integrated historical count bound supplies a single square-integrable
majorant on the entire prefix. Its square controls the Taylor remainders.
For variation the pure birth increments telescope before integration. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {x : Point d} {l a t : ℝ} {J : ℕ}

private theorem majorant (M : Model d) (ha : 0 ≤ a) (J : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n, a ≤ population n →
      ∃ U : Noise M.toSamplerData n → ℝ,
        Integrable (fun ω => U ω ^ 2) (runLaw M.toSamplerData n) ∧
        (∫ ω, U ω ^ 2 ∂runLaw M.toSamplerData n) ≤ A ∧
        ∀ k ≤ completed n J, ∀ ω, 1 + (meshHistoryCount M l a n ω k : ℝ) ≤ U ω := by
  obtain ⟨C,_,hc⟩ := meshHistory_majorant M ha J
  refine ⟨(1+C)^2,sq_nonneg _,?_⟩
  intro n hn
  let μ := runLaw M.toSamplerData n
  obtain ⟨V,hV,hv,hle⟩ := hc n hn
  obtain ⟨U,hU,hu,hu'⟩ := (L2Cap.const μ zero_le_one).add (L2Cap.of_norm hV hv)
  have heq : (lpNorm U 2 μ)^2 = ∫ ω, (U ω)^2 ∂μ := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hU.aestronglyMeasurable]
    norm_num [← Real.sqrt_eq_rpow,← one_div,Real.norm_eq_abs,
      Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg (U ω))]
  refine ⟨U,hU.integrable_sq,heq.ge.trans (pow_le_pow_left₀ lpNorm_nonneg hu 2),?_⟩
  exact fun k hk ω => (add_le_add le_rfl ((hle ω k hk l).trans (le_abs_self _))).trans (hu' ω)

theorem meshFlow_prefix (ha : 0 ≤ a) (hl : ∀ s, 0 ≤ meshLog M x J t s)
    (hi : ∀ s ≤ (J:ℝ), 0 ≤ meshImm M x (a-l) J t s) (hs : MeshFlowStep M x (a-l) J t) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      let L := meshIntervalFlow M x l a J t n
      let j := completed n J
      meshDrift M.toSamplerData n j L ≤
        (J:ℝ)*(B^2/population n + ε)*A +
          ∑ k ∈ Finset.range j, ∫ ω,
            |meshCellPrediction M l a n ω k - meshHistoryRate M x l a n ω k|
              ∂runLaw M.toSamplerData n ∧
      meshVariation M.toSamplerData n j L ≤ ((J:ℝ)*B+1)*A := by
  obtain ⟨B,hB,hb⟩ := hs
  obtain ⟨A,hA,h⟩ := majorant (l := l) M ha J
  refine ⟨A,B,hA,hB,?_⟩
  intro ε he
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [hb ε he,hN.eventually (eventually_ge_atTop a)] with n hstep hn
  intro L j
  let μ := runLaw M.toSamplerData n
  let N := population n
  let c := fun k ω => (meshHistoryCount M l a n ω k : ℝ)
  have hp : 0 < N := by unfold N population; positivity
  have hj : (j:ℝ) ≤ N*J := Nat.floor_le (by positivity)
  obtain ⟨U,hU,hu,hu'⟩ := h n hn
  have ht (k) (hk : k < j) := meshFlow_event hl hi hk hB he.le (hstep k hk) (hu' k hk.le)
  have hc (k) (hk : k ≤ j) (ω) : c k ω ≤ U ω ^ 2 := by
    have hh : 1+c k ω ≤ U ω := hu' k hk ω
    nlinarith only [hh,sq_nonneg (U ω-1)]
  have iC (k) (hk : k ≤ j) : Integrable (c k) μ := by
    have hm : Measurable (c k) := (meshHistory_adapted M l a n k).mono
      ((completedFiltration M.toSamplerData n).le k) le_rfl
    exact hU.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ c k ω from Nat.cast_nonneg _)]
      exact hc k hk ω)
  constructor
  · let r := (B/N)^2 + ε/N
    let e := fun k ω => |meshCellPrediction M l a n ω k - meshHistoryRate M x l a n ω k|
    have hr : 0 ≤ r := by unfold r; positivity
    have hh (k) (hk : k ∈ Finset.range j) :
        (∫ ω, ‖μ[L (k+1) - L k | deletionSigma M.toSamplerData n k] ω‖ ∂μ) ≤
          r*A + ∫ ω, e k ω ∂μ := by
      have hk' := Finset.mem_range.mp hk
      have ip : Integrable (fun ω => meshCellPrediction M l a n ω k) μ :=
        ((RefreshSchedule.gaussian M).borelBirthLaw n k _ (meshCell_measurable M _ _ _)
          ⟨1,meshCell_bound M _ _ _⟩).2.2.1
      have iw : Integrable (fun ω => meshHistoryRate M x l a n ω k) μ :=
        (((iC k hk'.le).const_mul _).add (integrable_const _)).div_const _
      have ie : Integrable (e k) μ := (ip.sub iw).abs
      have ii : Integrable (fun ω => r*U ω^2) μ := hU.const_mul _
      apply (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
        (ii.add ie) (ht k hk').2).trans
      simp only [Pi.add_apply]
      rw [integral_add ii ie,integral_const_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hu hr) le_rfl
    apply (Finset.sum_le_sum hh).trans
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    apply add_le_add _ le_rfl
    apply (mul_le_mul_of_nonneg_right hj (mul_nonneg hr hA)).trans_eq
    change N*J*(r*A) = J*(B^2/N + ε)*A
    unfold r
    field_simp
  have iL (k) : Integrable (L k) μ :=
    .of_bound ((meshIntervalFlow_adapted M x l a J t n k).mono
      ((completedFiltration M.toSamplerData n).le k) le_rfl).aestronglyMeasurable
        1 (ae_of_all _ (meshIntervalFlow_bound M x l a J t hl hi n k))
  rw [meshVariation,← integral_finsetSum _ (fun k _ => ((iL (k+1)).sub (iL k)).norm)]
  have hJ : 0 ≤ (J:ℝ)*B+1 := by positivity
  apply (integral_mono_of_nonneg (ae_of_all _ fun _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
    (hU.const_mul (J*B+1)) (ae_of_all _ ?_)).trans
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hu hJ
  intro ω
  apply (Finset.sum_le_sum fun k hk => (ht k (Finset.mem_range.mp hk)).1 ω).trans
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Finset.sum_range_sub (fun i => (meshHistoryCount M l a n ω i : ℝ))]
  have hu1 : 1 ≤ U ω := (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (hu' j le_rfl ω)
  change (j:ℝ)*(B/N*U ω) + _ ≤ (J*B+1)*U ω^2
  rw [add_mul,one_mul]
  apply add_le_add
  · apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (show U ω ≤ U ω ^ 2 by nlinarith) (by positivity : 0 ≤ B/N)) (Nat.cast_nonneg j))
    apply (mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ B/N * U ω ^ 2)).trans_eq
    field_simp
  exact (sub_le_self _ (Nat.cast_nonneg _)).trans (hc j le_rfl ω)

end ParticleReview.Shrinking
