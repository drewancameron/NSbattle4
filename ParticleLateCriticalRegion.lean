module

public import ParticleLateCriticalPrefix
import RefreshBinBound
import ParticleLateTransferChar

/-! # Two late windows for marks on inner cuts

Use a deterministic intermediate volume η. Until that volume the
inner cut is below the observed maximum and its live fraction is at
most η, except on an event controlled by one positive marked total.
In the final window the maximum is at most 2η. All bounds allow ties.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking.Small
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {n i j k : ℕ}
    {a η C A D : ℝ} {ω : Noise M.toSamplerData n}

theorem weight_anti (n : ℕ) : Antitone (remainingWeight n) := by
  exact antitone_nat_of_succ_le fun i => sub_nonneg.mp (eventWeight_succ_pos n i).le

theorem weight_one (n i : ℕ) : remainingWeight n i ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))

theorem weight_cross (hη : 0 < η) (hj : η < remainingWeight n j) :
    ∃ k, j ≤ k ∧ η < remainingWeight n k ∧ remainingWeight n (k+1) ≤ η := by
  classical
  have he : ∃ i, remainingWeight n i ≤ η :=
    ((remainingWeight_tendsto n).eventually_lt_const hη).exists.imp fun _ h => h.le
  have h := Nat.find_spec he
  have ht : j < Nat.find he :=
    lt_of_not_ge fun hh => hj.not_ge ((weight_anti n hh).trans h)
  refine ⟨Nat.find he - 1,by omega,lt_of_not_ge (Nat.find_min he (by omega)),?_⟩
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find he)]

theorem before_cut (h : a ≤ S.currentMass n ω i) {g : Point d → ℝ}
    (hg : ∀ x, a ≤ M.mass x → g x = 0) :
    gridTotal S g n ω i = remainingWeight n i * S.liveMean n ω i g ∧
    S.recordMean n ω i g = S.liveMean n ω i g := by
  have hz (j) (hj : j ∈ Finset.range i) : g (S.deleted n ω (j+1)) = 0 := by
    apply hg
    rw [S.mass_deleted_succ]
    exact h.trans (S.antitone_currentMass n ω (Finset.mem_range.mp hj).le)
  rw [gridTotal,Finset.sum_eq_zero (fun j hj => by rw [hz j hj,mul_zero]),zero_add,
    S.recordMean_eq_liveMean_add_deleted,Finset.sum_eq_zero hz,zero_div,add_zero]
  exact ⟨rfl,rfl⟩

structure Region (S : RefreshSchedule M) (n j k : ℕ) (a η : ℝ)
    (E : Set (Noise M.toSamplerData n)) : Prop where
  start : ∀ ω ∈ E, S.currentMass n ω j ≤ r 1
  middle : ∀ ω ∈ E, ∀ i ≤ k, a ≤ S.currentMass n ω i ∧
    S.liveMean n ω i (rankMark M a) ≤ η
  stop : ∀ ω ∈ E, S.currentMass n ω (k+1) ≤ 2*η

private theorem rank_nonneg (M : Model d) (a : ℝ) : 0 ≤ rankMark M a := by
  intro x
  change 0 ≤ rankMark M a x
  unfold rankMark cutTest
  split <;> simp

private theorem middle_bound (hη : 0 < η) (he : η ≤ 1) (hk : η < remainingWeight n k)
    (ht : gridTotal S (rankMark M a) n ω k < η^2) (i : ℕ) (hi : i ≤ k) :
    a ≤ S.currentMass n ω i ∧ S.liveMean n ω i (rankMark M a) ≤ η := by
  have hq : a ≤ S.currentMass n ω k := by
    by_contra! h
    have hu := rankMark_after S h (le_refl k)
    nlinarith
  have hs (x : Point d) (hx : a ≤ M.mass x) : rankMark M a x = 0 :=
    ite_eq_right hx.not_gt
  have hq' := hq.trans (S.antitone_currentMass n ω hi)
  obtain ⟨hw,hr⟩ := before_cut hq hs
  rw [hw] at ht
  refine ⟨hq',?_⟩
  rw [← (before_cut hq' hs).2]
  apply (S.monotone_recordMean n ω (rank_nonneg M a) hi).trans
  dsimp only
  rw [hr]
  apply le_of_mul_le_mul_left _ (hη.trans hk)
  nlinarith

theorem cap_exception {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {F : Ω → ℝ} (h : L2Cap μ F A) (hη : 0 < η) :
    μ.real {ω | η ≤ F ω} ≤ A / η := by
  obtain ⟨U,hu,hb,hle⟩ := h
  apply le_trans (measureReal_mono (s₂ := {ω | η ≤ ‖U ω‖})
    (fun ω hω => le_trans hω ((hle ω).trans (le_abs_self _))))
  rw [le_div_iff₀' hη]
  exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hu.integrable (by norm_num)).norm η).trans ((late_integral_norm_le hu).trans hb)

private theorem upper (h : TotalControl S n A) (hη : 0 < η) (ha : a ∈ Icc (0:ℝ) 1)
    (hv : remainingWeight n i + η ≤ a) :
    (runLaw M.toSamplerData n).real {ω | a < S.currentMass n ω i} ≤ A / η := by
  apply le_trans _ (cap_exception (h.rank ha (i+1)) hη)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  change a < S.currentMass n ω i at hω
  change η ≤ |gridTotal S (rankMark M a) n ω (i+1) - a|
  apply le_trans _ (neg_le_abs _)
  linarith only [hv, rankMark_before S hω.le (Nat.lt_succ_self i),
    weight_anti n (Nat.le_succ i)]

theorem region_exists (h : TotalControl S n (A / Real.sqrt (population n)))
    (hη : 0 < η) (he : 2*η ≤ 1) (hj : remainingWeight n j + η ≤ r 1)
    (hk : η < remainingWeight n k) (hk' : remainingWeight n (k+1) ≤ η)
    (hD : (∫ ω, gridTotal S (rankMark M a) n ω k ∂runLaw M.toSamplerData n) ≤
      D * (a + 1 / population n)) :
    ∃ E, (runLaw M.toSamplerData n).real Eᶜ ≤
      D * ((a + 1 / population n) / η^2) + (2*A) * (1 / (Real.sqrt (population n) * η)) ∧
      Region S n j k a η E := by
  let X := fun ω => gridTotal S (rankMark M a) n ω k
  let μ := runLaw M.toSamplerData n
  let F := {ω | η^2 ≤ X ω}
  let G := {ω | r 1 < S.currentMass n ω j}
  let H := {ω | 2*η < S.currentMass n ω (k+1)}
  have hX : 0 ≤ X := by
    intro ω
    change 0 ≤ gridTotal S (rankMark M a) n ω k
    unfold gridTotal RefreshSchedule.liveMean
    have hp := rank_nonneg M a
    exact add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (eventWeight_succ_pos ..).le (hp _))
      (mul_nonneg (Real.exp_pos _).le (div_nonneg (Finset.sum_nonneg fun _ _ => hp _) (by positivity)))
  have hi : Integrable X μ := .of_bound
    (measurable_gridTotal S (rankMark_measurable M a) n k).aestronglyMeasurable 1
    (ae_of_all _ fun ω => abs_gridTotal S (rankMark_bound M a) n ω k)
  have hf : μ.real F ≤ D * (a + 1 / population n) / η^2 := by
    rw [le_div_iff₀' (by positivity : 0 < η^2)]
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hX) hi _).trans hD
  have hg : μ.real G ≤ A / Real.sqrt (population n) / η :=
    upper h hη ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by norm_num)⟩ hj
  have hh : μ.real H ≤ A / Real.sqrt (population n) / η :=
    upper h hη ⟨by positivity,he⟩ (by linarith)
  refine ⟨(F ∪ (G ∪ H))ᶜ,?_,?_⟩
  · rw [compl_compl]
    exact (measureReal_union_le _ _).trans ((add_le_add hf
      ((measureReal_union_le _ _).trans (add_le_add hg hh))).trans_eq (by ring))
  · refine ⟨fun ω hω => le_of_not_gt fun ht => hω (.inr (.inl ht)),?_,
      fun ω hω => le_of_not_gt fun ht => hω (.inr (.inr ht))⟩
    exact fun ω hω => middle_bound hη (by linarith) hk
      (lt_of_not_ge fun ht => hω (.inl ht))

end ParticleReview.Shrinking.Small
