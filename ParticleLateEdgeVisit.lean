module

public import ParticleLateEdgeVisitGrowth
public import ParticleLateEntry
import RefreshGaussianRows

/-! # Rare occupancy through a deterministic event

Split off every early visit through a freely chosen index. On its
complement, a late visit has fewer births available to occupy half
the cloud. All thresholds are strict and all ties are retained. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {a C : ℝ}

private theorem growth_factor {n k : ℕ}
    (hk : Real.exp ((k:ℝ)/(n+1)) * remainingWeight n k ≤ 2) (j : ℕ) :
    Real.exp (((k:ℝ)-j)/(n+1)) ≤ 2 * remainingWeight n j / remainingWeight n k := by
  have hj : Real.exp (-(j:ℝ)/(n+1)) ≤ remainingWeight n j := by
    rw [remainingWeight,neg_div,neg_div]
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_left
      (by positivity) (by positivity) (by linarith)))
  rw [le_div_iff₀ (show 0 < remainingWeight n k from Real.exp_pos _),
    sub_eq_add_neg,add_div,Real.exp_add,mul_right_comm]
  exact mul_le_mul hk hj (Real.exp_pos _).le (by norm_num)

private theorem delayed_visit (hca : 0 ≤ C*a)
    (hc : ∀ q x, replacementTest M q (rankMark M a) x ≤ rankMark M a x + C*a)
    {n j k : ℕ} {E : Set (Noise M.toSamplerData n)}
    (hE : MeasurableSet[deletionSigma M.toSamplerData n j] E)
    (h0 : ∀ ω ∈ E, (RefreshSchedule.gaussian M).liveMean n ω j (rankMark M a) = 0)
    (hk : Real.exp ((k:ℝ)/(n+1)) * remainingWeight n k ≤ 2) :
    (runLaw M.toSamplerData n).real ({ω | ∃ i ≤ k,
      1/2 ≤ liveMean M.toSamplerData n ω i (rankMark M a)} ∩ E) ≤
      4*C*a*remainingWeight n j / remainingWeight n k := by
  let S := RefreshSchedule.gaussian M
  let μ := runLaw M.toSamplerData n
  let g := rankMark M a
  let F := {ω | ∃ i ≤ k, 1/2 ≤ liveMean M.toSamplerData n ω i g}
  have hu (ω : Noise M.toSamplerData n) (hω : ω ∈ F) (m : ℕ) (hm : k ≤ m) :
      1/2 ≤ S.liveMean n ω m g := by
    obtain ⟨i,hi,h⟩ := hω
    rw [← RefreshSchedule.gaussian_liveMean M] at h
    exact h.trans (rank_live_monotone S a n ω (hi.trans hm))
  rcases le_total j k with hj|hj
  · let W ω := S.liveMean n ω k g + C*a
    have hm : MeasurableSet E := ((deletionSigma_le_completed_succ M.toSamplerData n j).trans
      ((completedFiltration M.toSamplerData n).le _)) _ hE
    have hi : Integrable W μ :=
      (Integrable.of_bound (measurable_scheduled_liveMean S (rankMark_measurable M a)
        n k).aestronglyMeasurable 1 (ae_of_all _ fun ω =>
        abs_liveMean S (rankMark_bound M a) n ω k)).add (integrable_const (C*a))
    have hn (ω) : 0 ≤ E.indicator W ω :=
      indicator_nonneg (fun _ _ => add_nonneg (rank_live_nonneg S a n _ k) hca) ω
    have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ hn) (hi.indicator hm) (1/2)
    rw [integral_indicator hm] at h
    have hupp := h.trans ((rank_live_growth hca hc hE h0 hj).trans
      (mul_le_mul_of_nonneg_right (growth_factor hk j) hca))
    refine (measureReal_mono (μ := μ) (s₂ := {ω | 1/2 ≤ E.indicator W ω}) ?_).trans ?_
    · rintro ω ⟨hω,he⟩
      change 1/2 ≤ E.indicator W ω
      rw [indicator_of_mem he]
      exact (hu ω hω k le_rfl).trans (le_add_of_nonneg_right hca)
    · change μ.real {ω | 1/2 ≤ E.indicator W ω} ≤ _
      simp only [div_eq_mul_inv] at hupp ⊢
      linarith only [hupp]
  · have hempty : F ∩ E = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ω ⟨hω,he⟩
      have h := hu ω hω j hj
      rw [show S.liveMean n ω j g = 0 from h0 ω he] at h
      norm_num at h
    change μ.real (F ∩ E) ≤ _
    rw [hempty,measureReal_empty,mul_assoc (4:ℝ) C a]
    exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hca) (Real.exp_pos _).le)
      (Real.exp_pos _).le

/-- A two-stage bound on majority occupancy. The first term covers
all visits through j, and the second covers growth from later entries. -/
theorem gaussian_edge_visit (M : Model d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) {a : ℝ}, 0 < a → a ≤ r 1 → ∀ (k : ℕ),
      Real.exp ((k:ℝ)/(n+1:ℝ)) * remainingWeight n k ≤ 2 → ∀ j : ℕ,
      (runLaw M.toSamplerData n).real {ω | ∃ i ≤ k,
        1/2 ≤ liveMean M.toSamplerData n ω i (rankMark M a)} ≤
          (population n + C*j)*a + C*a*remainingWeight n j / remainingWeight n k := by
  obtain ⟨D,hD,hd⟩ := gaussian_peak_visit_bound M
  obtain ⟨C,hC,hc⟩ := gaussian_rank_kernel M
  refine ⟨max D (4*C),hD.trans (le_max_left ..),?_⟩
  intro n a ha ha1 k hk j
  let S := RefreshSchedule.gaussian M
  let μ := runLaw M.toSamplerData n
  let E := {ω | ∀ i, a ≤ M.mass (S.live n ω j i)}
  let F := {ω | ∃ i ≤ k, 1/2 ≤ liveMean M.toSamplerData n ω i (rankMark M a)}
  have hE : MeasurableSet[deletionSigma M.toSamplerData n j] E := by
    let : MeasurableSpace (Noise M.toSamplerData n) := deletionSigma M.toSamplerData n j
    unfold E
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const
      (M.measurable_mass.comp (S.measurable_live_deletionHistory n j).eval)
  have h0 (ω) (hω : ω ∈ E) : S.liveMean n ω j (rankMark M a) = 0 := by
    have h (i) : rankMark M a (S.live n ω j i) = 0 := ite_eq_right (hω i).not_gt
    simp [RefreshSchedule.liveMean,h]
  have hearly : μ.real Eᶜ ≤ (population n + D*j)*a := by
    have hb : 1 ≤ -Real.log a := by
      have h := Real.log_le_log ha ha1
      rw [r,Real.log_exp] at h
      linarith
    have h := hd _ hb n j
    rw [show r (-Real.log a) = a by rw [r,neg_neg,Real.exp_log ha],mul_comm (j:ℝ) D] at h
    refine (measureReal_mono ?_).trans h
    intro ω hω
    obtain ⟨i,hi⟩ := not_forall.mp hω
    refine ⟨j,le_rfl,i,?_⟩
    rw [← RefreshSchedule.gaussian_live M]
    exact lt_of_not_ge hi
  have ha' : a ∈ Icc (0:ℝ) 1 :=
    ⟨ha.le,ha1.trans (Real.exp_le_one_iff.mpr (by norm_num))⟩
  have hlate := delayed_visit (mul_nonneg hC ha.le) (hc a ha') hE h0 hk
  refine (measureReal_mono (μ := μ) (s₂ := Eᶜ ∪ (F ∩ E)) ?_).trans
    ((measureReal_union_le _ _).trans ((add_le_add hearly hlate).trans ?_))
  · intro ω hω
    by_cases he : ω ∈ E
    · exact Or.inr ⟨hω,he⟩
    · exact Or.inl he
  · exact add_le_add
      (mul_le_mul_of_nonneg_right (add_le_add_right
        (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)) _) ha.le)
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right ..) ha.le) (Real.exp_pos _).le)
        (Real.exp_pos _).le)

end ParticleReview.Shrinking
