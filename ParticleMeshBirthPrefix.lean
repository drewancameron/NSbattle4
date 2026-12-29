module

public import ParticleMeshBirthCell
public import ParticleMeshRank
import ParticleLateCutoffNoise
import RefreshRecords

/-! # Counts on the prefix before strict clearance

With probability 1-O(N⁻²) all cell counts through a fixed horizon
increase by exactly the corresponding birth indicator at each event.
At the last index their discounted values agree with differences of
completed mesh totals. Each label contributes once, even in a tie. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {a b : ℝ} {n k J : ℕ} {ω : Noise M.toSamplerData n}

def meshCellCount (M : Model d) (a b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :=
  (Finset.univ.filter fun i : Label n =>
    population n * M.mass (live M.toSamplerData n ω k i) ∈ Ico a b).card

theorem meshCellCount_cast (M : Model d) (a b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) :
    (meshCellCount M a b n ω k : ℝ) = population n *
      (RefreshSchedule.gaussian M).liveMean n ω k (meshCell M a b n) := by
  rw [RefreshSchedule.gaussian_liveMean,liveMean,population,mul_div_cancel₀ _ (by positivity)]
  simp only [meshCellCount,meshCell,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem meshCellRate_count (M : Model d) (m : Point d) (a b : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) :
    let s := (k:ℝ) / population n
    let h := rareHolding M s m
    meshCellRate M m a b n ω k =
      (h * meshCellCount M a b n ω k + (b-a) * exp s * (1-h)) / population n := by
  intro s h
  have he : remainingWeight n k = (exp s)⁻¹ := by
    unfold remainingWeight s population
    rw [neg_div,exp_neg]
  have hp : 0 < population n := by unfold population; positivity
  rw [meshCellCount_cast,meshCellRate,he,div_inv_eq_mul]
  change h*_ + _ = _
  field_simp
  unfold s h
  ring

theorem meshCellCount_succ (hq : b / population n ≤ currentMass M n ω k) (a : ℝ) :
    (meshCellCount M a b n ω (k+1) : ℝ) = meshCellCount M a b n ω k +
      meshCell M a b n (birth M.toSamplerData n ω (k+1)) := by
  let S := RefreshSchedule.gaussian M
  have hn : 0 < population n := by unfold population; positivity
  have hq' : b ≤ population n * M.mass (S.deleted n ω (k+1)) := by
    rw [S.mass_deleted_succ,RefreshSchedule.gaussian_currentMass]
    exact (div_le_iff₀' hn).mp hq
  have hz : meshCell M a b n (S.deleted n ω (k+1)) = 0 :=
    ite_eq_right (fun hx => hq'.not_gt hx.2)
  have h := S.population_mul_liveMean_succ_sub n ω k (meshCell M a b n)
  rw [hz,sub_zero,mul_sub,RefreshSchedule.gaussian_birth] at h
  rw [meshCellCount_cast,meshCellCount_cast]
  exact sub_eq_iff_eq_add'.mp h

theorem meshTotal_count (hq : a / population n ≤ currentMass M n ω k) :
    meshTotal M a n ω k = remainingWeight n k * meshCellCount M 0 a n ω k := by
  have hn : 0 < population n := by unfold population; positivity
  have hf : meshCell M 0 a n = rankMark M (a/population n) := by
    funext x
    have hx : 0 ≤ population n * M.mass x := mul_nonneg hn.le ENNReal.toReal_nonneg
    simp only [meshCell,rankMark,cutTest,mem_Ico,hx,true_and,lt_div_iff₀' hn]
  rw [← RefreshSchedule.gaussian_currentMass] at hq
  rw [meshTotal,meshCellCount_cast,hf,
    (Small.before_cut hq (g := rankMark M (a/population n)) (fun _ hx => ite_eq_right hx.not_gt)).1,
    mul_left_comm]

theorem meshTotal_cell (hab : a ≤ b) (hq : b / population n ≤ currentMass M n ω k) :
    meshTotal M b n ω k - meshTotal M a n ω k =
      remainingWeight n k * meshCellCount M a b n ω k := by
  have hn : 0 < population n := by unfold population; positivity
  have hq' := (div_le_div_of_nonneg_right hab hn.le).trans hq
  rw [← RefreshSchedule.gaussian_currentMass] at hq hq'
  rw [meshTotal,meshTotal,
    (Small.before_cut hq (g := rankMark M (b/population n)) (fun _ hx => ite_eq_right hx.not_gt)).1,
    (Small.before_cut hq' (g := rankMark M (a/population n)) (fun _ hx => ite_eq_right hx.not_gt)).1,
    meshCellCount_cast,meshCell_eq M hab]
  simp only [RefreshSchedule.liveMean,Finset.sum_sub_distrib,sub_div]
  ring

/-- At each fixed horizon the probability of any early strict clearance
at b/N is at most a constant times N⁻². -/
theorem mesh_early_bound (M : Model d) (hb : 0 ≤ b) (J : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, b ≤ population n →
      (population n)^2 * (runLaw M.toSamplerData n).real
        {ω | ∃ k ≤ completed n J, currentMass M n ω k < b / population n} ≤ B := by
  obtain ⟨A,hA,ha⟩ := meshTotal_majorant M hb
  refine ⟨A^2/(exp (-(J:ℝ)))^2,by positivity,?_⟩
  intro n hn
  let j := completed n J
  let t := population n * exp (-(J:ℝ))
  have hp : 0 < population n := by unfold population; positivity
  obtain ⟨U,hU,hu,hle⟩ := ha n hn
  have hc : L2Cap (runLaw M.toSamplerData n) (fun ω => meshTotal M b n ω j) A :=
    ⟨U,hU,hu,fun ω => hle ω j⟩
  have ht := hc.square_tail (show 0 ≤ t by unfold t; positivity)
  rw [le_div_iff₀ (by positivity),mul_right_comm,← mul_pow]
  apply le_trans _ ht
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine measureReal_mono ?_
  rintro ω ⟨k,hk,hk'⟩
  have hq : currentMass M n ω j < b/population n := by
    rw [← RefreshSchedule.gaussian_currentMass] at hk' ⊢
    exact ((RefreshSchedule.gaussian M).antitone_currentMass n ω hk).trans_lt hk'
  have he := (meshTotal_bridge M b n ω j).1.mp hq
  rw [show remainingWeight n j = exp (-(J:ℝ)) from remainingWeight_integer n J] at he
  exact he

theorem mesh_early_limit (M : Model d) (hb : 0 ≤ b) (J : ℕ) :
    Tendsto (fun n => population n * (runLaw M.toSamplerData n).real
      {ω | ∃ k ≤ completed n J, currentMass M n ω k < b / population n}) atTop (𝓝 0) := by
  obtain ⟨B,_,hB⟩ := mesh_early_bound M hb J
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hN.const_div_atTop B)
    (Eventually.of_forall fun n => mul_nonneg (by unfold population; positivity) measureReal_nonneg) ?_
  filter_upwards [hN.eventually (eventually_ge_atTop b)] with n hn
  rw [le_div_iff₀' (by unfold population; positivity),← mul_assoc,← sq]
  exact hB n hn

/-- Simultaneously through the prefix and for every cell below b, a
failure of either the count update or the discounted total identity
has probability o(1/N). -/
theorem mesh_prefix_limit (M : Model d) (hb : 0 ≤ b) (J : ℕ) :
    Tendsto (fun n => population n * (runLaw M.toSamplerData n).real
      {ω | ∃ l u : ℝ, l ≤ u ∧ u ≤ b ∧
        (meshTotal M u n ω (completed n J) - meshTotal M l n ω (completed n J) ≠
          exp (-(J:ℝ)) * meshCellCount M l u n ω (completed n J) ∨
        ∃ k < completed n J, (meshCellCount M l u n ω (k+1) : ℝ) ≠
          meshCellCount M l u n ω k + meshCell M l u n (birth M.toSamplerData n ω (k+1)))})
        atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (mesh_early_limit M hb J)
    (fun _ => mul_nonneg (by unfold population; positivity) measureReal_nonneg) ?_
  intro n
  have hn : 0 < population n := by unfold population; positivity
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) hn.le
  rintro ω ⟨l,u,hl,hu,h⟩
  by_contra hn'
  have hq (k : ℕ) (hk : k ≤ completed n J) : u/population n ≤ currentMass M n ω k :=
    (div_le_div_of_nonneg_right hu hn.le).trans (le_of_not_gt fun ht => hn' ⟨k,hk,ht⟩)
  rcases h with h|⟨k,hk,h⟩
  · exact h (by rw [meshTotal_cell hl (hq _ le_rfl),remainingWeight_integer])
  exact h (meshCellCount_succ (hq k hk.le) l)

/-- In particular, the single completed mesh total is represented by
the discounted count at the last index with failure probability o(1/N). -/
theorem mesh_count_limit (M : Model d) (ha : 0 ≤ a) (J : ℕ) :
    Tendsto (fun n => population n * (runLaw M.toSamplerData n).real
      {ω | meshTotal M a n ω (completed n J) ≠
        exp (-(J:ℝ)) * meshCellCount M 0 a n ω (completed n J)}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (mesh_early_limit M ha J)
    (fun _ => mul_nonneg (by unfold population; positivity) measureReal_nonneg) ?_
  intro n
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by unfold population; positivity)
  intro ω h
  refine ⟨completed n J,le_rfl,lt_of_not_ge ?_⟩
  intro hq
  exact h (by rw [meshTotal_count hq,remainingWeight_integer])

end ParticleReview.Shrinking
