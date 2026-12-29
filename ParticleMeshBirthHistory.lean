module

public import ParticleMeshBirthPrefix
import RefreshCutoffMoments
import RefreshPredictionDrift

/-! # The historical mesh counts

Historical counts retain the initial labels and all births even after
the first deletion inside a cell. Their exact updates on every stream
and the same integrated prediction estimate allow pure birth tests. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {a b : ℝ} {m : Point d} {n k J : ℕ} {ω : Noise M.toSamplerData n}

def meshHistoryCount (M : Model d) (a b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :=
  meshCellCount M a b n ω 0 + ((Finset.range k).filter fun i =>
    population n * M.mass (birth M.toSamplerData n ω (i+1)) ∈ Ico a b).card

theorem meshHistoryCount_cast (M : Model d) (a b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) :
    (meshHistoryCount M a b n ω k : ℝ) = population n *
      (RefreshSchedule.gaussian M).recordMean n ω k (meshCell M a b n) := by
  have hn : 0 < population n := by unfold population; positivity
  rw [meshHistoryCount,Nat.cast_add,meshCellCount_cast,RefreshSchedule.recordMean,mul_add,
    mul_div_cancel₀ _ hn.ne']
  simp only [RefreshSchedule.gaussian_birth,meshCell,← Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul,mul_one]

theorem meshHistoryCount_succ (M : Model d) (a b : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) :
    (meshHistoryCount M a b n ω (k+1) : ℝ) = meshHistoryCount M a b n ω k +
      meshCell M a b n (birth M.toSamplerData n ω (k+1)) := by
  have hn : 0 < population n := by unfold population; positivity
  simp only [meshHistoryCount_cast,RefreshSchedule.recordMean,Finset.sum_range_succ,
    RefreshSchedule.gaussian_birth,mul_add,mul_div_cancel₀ _ hn.ne',add_assoc]

theorem meshHistoryCount_eq (hq : b/population n ≤ currentMass M n ω k) (a : ℝ) :
    meshHistoryCount M a b n ω k = meshCellCount M a b n ω k := by
  have hn : 0 < population n := by unfold population; positivity
  rw [← RefreshSchedule.gaussian_currentMass] at hq
  apply Nat.cast_injective (R := ℝ)
  rw [meshHistoryCount_cast,meshCellCount_cast]
  exact congrArg (population n * ·) (Small.before_cut hq
    (g := meshCell M a b n) (fun _ hx => ite_eq_right
      (fun hy => ((div_le_iff₀' hn).mp hx).not_gt hy.2))).2

theorem meshHistory_gap (a b : ℝ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    (meshHistoryCount M a b n ω k : ℝ) - meshCellCount M a b n ω k ∈ Icc (0:ℝ) k := by
  have hn : 0 < population n := by unfold population; positivity
  rw [meshHistoryCount_cast,meshCellCount_cast,RefreshSchedule.recordMean_eq_liveMean_add_deleted,
    mul_add,mul_div_cancel₀ _ hn.ne',add_sub_cancel_left]
  refine ⟨Finset.sum_nonneg fun _ _ => by unfold meshCell; split <;> norm_num,?_⟩
  exact (Finset.sum_le_sum fun _ _ => (le_abs_self _).trans
    (meshCell_bound M a b n _)).trans_eq (by simp)

theorem meshHistory_majorant (M : Model d) (hb : 0 ≤ b) (J : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, b ≤ population n →
      ∃ U : Noise M.toSamplerData n → ℝ, MemLp U 2 (runLaw M.toSamplerData n) ∧
        lpNorm U 2 (runLaw M.toSamplerData n) ≤ B ∧
        ∀ ω k, k ≤ completed n J → ∀ a : ℝ, (meshHistoryCount M a b n ω k : ℝ) ≤ U ω := by
  obtain ⟨A,hA,h⟩ := meshCount_majorant M hb J
  refine ⟨(1+J)*A,by positivity,?_⟩
  intro n hn
  obtain ⟨V,hV,hv,hc⟩ := h n hn
  have hp : 0 < population n := by unfold population; positivity
  refine ⟨(1+(J:ℝ)) • V,hV.const_smul _,?_,?_⟩
  · rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by positivity : 0 ≤ 1+(J:ℝ))]
    exact mul_le_mul_of_nonneg_left hv (by positivity)
  intro ω k hk a
  have hl : (meshCellCount M a b n ω k : ℝ) ≤ V ω := by
    rw [meshCellCount_cast]
    apply le_trans _ (hc ω k hk)
    apply mul_le_mul_of_nonneg_left _ hp.le
    apply div_le_div_of_nonneg_right _ hp.le
    apply Finset.sum_le_sum
    intro i _
    unfold meshCell rankMark cutTest
    simp only [lt_div_iff₀' hp,mem_Ico]
    split_ifs <;> grind
  rw [Pi.smul_apply,smul_eq_mul,add_mul,one_mul]
  rcases le_or_gt (b/population n) (currentMass M n ω k) with hq|hq
  · rw [meshHistoryCount_eq hq]
    exact hl.trans (le_add_of_nonneg_right (mul_nonneg (by positivity)
      ((Nat.cast_nonneg _).trans hl)))
  rw [← RefreshSchedule.gaussian_currentMass] at hq
  let S := RefreshSchedule.gaussian M
  have hfull : S.liveMean n ω k (rankMark M (b/population n)) = 1 := by
    have he (i) : rankMark M (b/population n) (S.live n ω k i) = 1 :=
      ite_eq_left ((S.mass_live_le_currentMass n ω k i).trans_lt hq)
    simp [RefreshSchedule.liveMean,he,Label,show (n:ℝ)+2 ≠ 0 by positivity]
  have hv' := hc ω k hk
  rw [hfull,mul_one] at hv'
  have hj : (k:ℝ) ≤ population n * J := (Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity))
  linarith only [hl,(meshHistory_gap a b ω k).2,hj,mul_le_mul_of_nonneg_right hv'
    (Nat.cast_nonneg (α := ℝ) J)]

def meshHistoryRate (M : Model d) (m : Point d) (a b : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) :=
  let s := (k:ℝ)/population n
  let h := rareHolding M s m
  (h * meshHistoryCount M a b n ω k + (b-a)*exp s*(1-h))/population n

private theorem rate_gap (M : Model d) (m : Point d) (a b : ℝ) (ω : Noise M.toSamplerData n)
    (hk : k ≤ completed n J) :
    |meshCellRate M m a b n ω k - meshHistoryRate M m a b n ω k| ≤
      {ν | currentMass M n ν (completed n J) < b/population n}.indicator
        (fun _ => (J:ℝ)) ω := by
  have hn : 0 < population n := by unfold population; positivity
  rw [meshCellRate_count,meshHistoryRate]
  rcases le_or_gt (b/population n) (currentMass M n ω (completed n J)) with hq|hq
  · have hq' : b/population n ≤ currentMass M n ω k := by
      rw [← RefreshSchedule.gaussian_currentMass] at hq ⊢
      exact hq.trans ((RefreshSchedule.gaussian M).antitone_currentMass n ω hk)
    rw [meshHistoryCount_eq hq',sub_self,abs_zero,indicator_of_notMem
      (show ω ∉ {ν | currentMass M n ν (completed n J) < b/population n} from hq.not_gt)]
  rw [indicator_of_mem (show ω ∈ {ν | currentMass M n ν (completed n J) < b/population n} from hq),abs_sub_comm,← sub_div,add_sub_add_right_eq_sub,← mul_sub,
    abs_div,abs_of_pos hn,abs_mul,abs_of_nonneg (rareHolding_mem_Icc M (k/population n) m).1,
    abs_of_nonneg (meshHistory_gap a b ω k).1,div_le_iff₀' hn]
  exact (mul_le_of_le_one_left (meshHistory_gap a b ω k).1 (rareHolding_mem_Icc M (k/population n) m).2).trans
    ((meshHistory_gap a b ω k).2.trans ((Nat.cast_le.mpr hk).trans (Nat.floor_le (by positivity))))

/-- Replacing the live count by the historical count preserves the
integrated birth estimate. No stopping or censoring is used. -/
theorem mesh_history_birth_error (hm : M.V m = 0) (ha : 0 ≤ a) (hab : a ≤ b) (J : ℕ) :
    Tendsto (fun n => ∑ k ∈ Finset.range (completed n J), ∫ ω,
      |meshCellPrediction M a b n ω k - meshHistoryRate M m a b n ω k|
        ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  have h := (mesh_cell_birth_error hm ha hab J).add
    ((mesh_early_limit M (ha.trans hab) J).const_mul ((J:ℝ)^2))
  rw [mul_zero,add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => abs_nonneg _) ?_
  intro n
  let j := completed n J
  let μ := runLaw M.toSamplerData n
  let E := {ω | currentMass M n ω j < b/population n}
  let F := {ω | ∃ k ≤ j, currentMass M n ω k < b/population n}
  have hE : MeasurableSet E := by
    simp only [E,← RefreshSchedule.gaussian_currentMass]
    exact measurableSet_lt ((RefreshSchedule.gaussian M).measurable_currentMass n j) measurable_const
  have hn : 0 < population n := by unfold population; positivity
  have he : (∑ _k ∈ Finset.range j, ∫ ω, E.indicator (fun _ => (J:ℝ)) ω ∂μ) ≤
      (J:ℝ)^2 * (population n * μ.real F) := by
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,integral_indicator hE,
      setIntegral_const,smul_eq_mul]
    have hj : (j:ℝ) ≤ population n * J := Nat.floor_le (by positivity)
    have hs : μ.real E ≤ μ.real F := measureReal_mono fun ω hh => ⟨j,le_rfl,hh⟩
    apply (mul_le_mul hj (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg J))
      (by positivity) (by positivity)).trans_eq
    ring
  apply le_trans _ (add_le_add le_rfl he)
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk
  have hp : Integrable (fun ω => meshCellPrediction M a b n ω k) μ :=
    ((RefreshSchedule.gaussian M).borelBirthLaw n k _ (meshCell_measurable M _ _ _)
      ⟨1,meshCell_bound M _ _ _⟩).2.2.1
  have hr : Integrable (fun ω => meshCellRate M m a b n ω k) μ := by
    simp only [meshCellRate_eq M m hab]
    exact (meshRate_integrable M m b n k).sub (meshRate_integrable M m a n k)
  have hi := (hp.sub hr).abs
  simp only [Pi.sub_apply] at hi
  have hj := (integrable_const (μ := μ) (J:ℝ)).indicator hE
  rw [← integral_add hi hj]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (hi.add hj)
    (ae_of_all _ fun ω => (abs_sub_le _ (meshCellRate M m a b n ω k) _).trans
      (add_le_add le_rfl (rate_gap M m a b ω (Finset.mem_range.mp hk).le)))

end ParticleReview.Shrinking
