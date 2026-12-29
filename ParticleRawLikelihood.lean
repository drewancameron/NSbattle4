module

public import ParticleRawMoments
public import ParticleRawLiveBound
public import StoppingCrossing
import CutoffMassCompanion
import CenteredClassError

/-! # The live likelihood on the raw adaptive rows

At a completed event compare the live cloud with the strict historical cut at
a deterministic mass `a`. Every label counted by one and not by the other has
rank between `a` and the current cutoff, with both ends included. The
likelihood is a continuous function of rank, so its variation on that strip
multiplies the count discrepancy. This gives the likelihood companion with the
time supremum inside the row `L²` norm, on the survivor-tuned rule and on its
deterministic oracle, for every positive multiplier and nonnegative horizon.
The comparison uses the two rules only through their moment bounds. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d : ℕ} {M : Model d}

namespace AdaptiveRule
variable (S : AdaptiveRule M)

/-- Strip form of the nesting bound. The envelope is needed only at ranks between
the deterministic cut and the current cutoff. Each tied label, repeated site and
deleted copy is counted at its own label or event. Equality `q = a` belongs to
the case in which the surplus labels are live. -/
theorem live_record_strip_bound (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (a : ℝ)
    {f : Point d → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, min a (S.currentMass n ω k) ≤ M.mass x →
      M.mass x ≤ max a (S.currentMass n ω k) → |f x| ≤ C) :
    |S.liveMean n ω k f - S.recordMean n ω k (cutTest M a f)| ≤
      C * |1 - S.recordMean n ω k (cutTest M a (fun _ => 1))| := by
  exact S.live_record_cut_bound_strip n ω k a hC (fun x hx => hb x hx.1 hx.2)

theorem liveMean_sub_const (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ)
    (f : Point d → ℝ) (c : ℝ) :
    S.liveMean n ω k (fun x => f x - c) = S.liveMean n ω k f - c := by
  have hN : ((n:ℝ)+2) ≠ 0 := by positivity
  simp only [liveMean, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Label,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

theorem recordMean_sub_mul (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ)
    (u v : Point d → ℝ) (c : ℝ) :
    S.recordMean n ω k (fun x => u x - c * v x) =
      S.recordMean n ω k u - c * S.recordMean n ω k v := by
  simp only [recordMean, liveMean, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

theorem cutTest_sub_const (a : ℝ) (f : Point d → ℝ) (c : ℝ) :
    cutTest M a (fun x => f x - c) =
      fun x => cutTest M a f x - c * cutTest M a (fun _ => 1) x := by
  funext x
  by_cases h : M.mass x < a <;> simp [cutTest, h]

/-- The likelihood strip bound from adaptive balance. The envelope is the
variation of the likelihood in the mass coordinate between the deterministic
cut and the current cutoff. It multiplies the unscaled count discrepancy. -/
theorem liveLikelihood_strip (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (a : ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ z ∈ Icc (0:ℝ) 1, min a (S.currentMass n ω k) ≤ z →
      z ≤ max a (S.currentMass n ω k) →
      |M.likelihoodMass z - M.likelihoodMass a| ≤ C) :
    |S.liveMean n ω k M.likelihood - S.recordMean n ω k (cutTest M a M.likelihood) -
        M.likelihoodMass a * (1 - S.recordMean n ω k (cutTest M a (fun _ => 1)))| ≤
      C * |1 - S.recordMean n ω k (cutTest M a (fun _ => 1))| := by
  have h := S.live_record_strip_bound n ω k a
    (f := fun x => M.likelihood x - M.likelihoodMass a) hC (fun x h₁ h₂ => by
      rw [← M.likelihoodMass_mass x]
      exact hb _ ⟨ENNReal.toReal_nonneg, (M.mass_lt_one x).le⟩ h₁ h₂)
  rw [S.liveMean_sub_const, cutTest_sub_const, S.recordMean_sub_mul] at h
  refine le_of_eq_of_le (congrArg abs ?_) h
  ring

private theorem recordAt_fraction (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) :
    S.recordAt n ω t f = S.recordMean n ω (completed n t) f +
      (population n * t - completed n t) * f (S.birth n ω (completed n t + 1)) /
        population n := by
  simp only [recordAt]
  split <;> simp_all

/-- Live likelihood fluctuation minus its record representation. The live mean
reads completed events only. Both records include the fractional birth. -/
def likelihoodResidual (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  sqrt (population n) *
      (S.liveMean n ω (completed n t) M.likelihood - fluidLiveMean M t M.likelihood) -
    (S.centeredRecord n ω t (cutTest M (r t) M.likelihood) -
      M.likelihoodMass (r t) * S.unitCutValue n ω t)

/-- Pathwise bound at one observation time on every stream. The first factor
is the variation of the likelihood across the strip and vanishes with the
cutoff error. The fractional birth costs at most `(1+K)/√N` in the two record
terms and `1/√N` in the count. -/
theorem abs_likelihoodResidual_le (n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ}
    (ht : 0 ≤ t) {ε δ K : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (hK : ∀ x ∈ Icc (0:ℝ) 1, |M.likelihoodMass x| ≤ K)
    (huc : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |x - y| < δ →
      |M.likelihoodMass x - M.likelihoodMass y| ≤ ε) :
    |S.likelihoodResidual n ω t| ≤
      (ε + 2*K*|S.currentMass n ω (completed n t) - r t|/δ) *
        (|S.unitCutValue n ω t| + 1/sqrt (population n)) +
      (1+K)/sqrt (population n) := by
  have hN : 0 < population n := by unfold population; positivity
  have hs : 0 < sqrt (population n) := sqrt_pos.mpr hN
  have hss : sqrt (population n) * sqrt (population n) = population n := mul_self_sqrt hN.le
  have hθ0 : 0 ≤ population n * t - completed n t :=
    sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le ht))
  have hθ1 : population n * t - completed n t ≤ 1 := by
    have h := Nat.lt_floor_add_one (population n * t)
    unfold completed
    linarith
  have ha : r t ∈ Icc (0:ℝ) 1 := ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK _ ha)
  have hC : 0 ≤ ε + 2*K*|S.currentMass n ω (completed n t) - r t|/δ := by positivity
  have hstrip : ∀ z ∈ Icc (0:ℝ) 1, min (r t) (S.currentMass n ω (completed n t)) ≤ z →
      z ≤ max (r t) (S.currentMass n ω (completed n t)) →
      |M.likelihoodMass z - M.likelihoodMass (r t)| ≤
        ε + 2*K*|S.currentMass n ω (completed n t) - r t|/δ := by
    intro z hz h₁ h₂
    have hza : |z - r t| ≤ |S.currentMass n ω (completed n t) - r t| := by
      rcases le_total (r t) (S.currentMass n ω (completed n t)) with h | h
      · rw [min_eq_left h] at h₁
        rw [max_eq_right h] at h₂
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
        linarith
      · rw [min_eq_right h] at h₁
        rw [max_eq_left h] at h₂
        rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
        linarith
    by_cases hlt : |S.currentMass n ω (completed n t) - r t| < δ
    · exact (huc z hz _ ha (hza.trans_lt hlt)).trans (le_add_of_nonneg_right (by positivity))
    · have h1 : 1 ≤ |S.currentMass n ω (completed n t) - r t|/δ :=
        (one_le_div hδ).mpr (not_lt.mp hlt)
      have h2 : |M.likelihoodMass z - M.likelihoodMass (r t)| ≤ 2*K :=
        (abs_sub _ _).trans ((add_le_add (hK z hz) (hK _ ha)).trans_eq (by ring))
      calc |M.likelihoodMass z - M.likelihoodMass (r t)| ≤ 2*K*1 := by linarith
        _ ≤ 2*K*(|S.currentMass n ω (completed n t) - r t|/δ) := by gcongr
        _ = 2*K*|S.currentMass n ω (completed n t) - r t|/δ := by ring
        _ ≤ _ := le_add_of_nonneg_left hε
  have hA := S.liveLikelihood_strip n ω (completed n t) (r t) hC hstrip
  have hb1 : cutTest M (r t) (fun _ => (1:ℝ)) (S.birth n ω (completed n t + 1)) ∈ Icc (0:ℝ) 1 := by
    by_cases h : M.mass (S.birth n ω (completed n t + 1)) < r t <;> simp [cutTest, h]
  have hbL : |cutTest M (r t) M.likelihood (S.birth n ω (completed n t + 1)) -
      M.likelihoodMass (r t) *
        cutTest M (r t) (fun _ => (1:ℝ)) (S.birth n ω (completed n t + 1))| ≤ 1 + K := by
    by_cases h : M.mass (S.birth n ω (completed n t + 1)) < r t
    · simp only [cutTest, h, ite_true, mul_one]
      refine (abs_sub _ _).trans (add_le_add ?_ (hK _ ha))
      rw [abs_of_pos (M.likelihood_pos _)]
      exact M.likelihood_le_one _
    · simp only [cutTest, h, ite_false, mul_zero, sub_zero, abs_zero]
      linarith
  have hU := S.unitCutValue_eq n ω ht
  rw [S.recordAt_fraction] at hU
  have hR : S.likelihoodResidual n ω t =
      sqrt (population n) *
        (S.liveMean n ω (completed n t) M.likelihood - fluidLiveMean M t M.likelihood) -
      (sqrt (population n) * (S.recordAt n ω t (cutTest M (r t) M.likelihood) -
        fluidLiveMean M t M.likelihood) - M.likelihoodMass (r t) * S.unitCutValue n ω t) := by
    rw [likelihoodResidual, centeredRecord, fluidRecordMean_cutTest]
  rw [S.recordAt_fraction, hU] at hR
  generalize S.liveMean n ω (completed n t) M.likelihood = mL at hA hR
  generalize S.recordMean n ω (completed n t) (cutTest M (r t) M.likelihood) = ΛL at hA hR
  generalize S.recordMean n ω (completed n t) (cutTest M (r t) (fun _ => 1)) = Λ1 at hA hR hU
  generalize cutTest M (r t) M.likelihood (S.birth n ω (completed n t + 1)) = bL at hbL hR
  generalize cutTest M (r t) (fun _ => (1:ℝ)) (S.birth n ω (completed n t + 1)) = b1
    at hb1 hbL hR hU
  generalize S.unitCutValue n ω t = U at hU ⊢
  generalize population n * t - completed n t = θ at hθ0 hθ1 hR hU
  generalize ε + 2*K*|S.currentMass n ω (completed n t) - r t|/δ = C at hA hC ⊢
  generalize M.likelihoodMass (r t) = Ga at hA hbL hR
  generalize fluidLiveMean M t M.likelihood = fl at hR
  generalize sqrt (population n) = s at hs hss hR hU ⊢
  generalize population n = N at hN hss hR hU
  subst hss
  have e1 : S.likelihoodResidual n ω t =
      s * (mL - ΛL - Ga * (1 - Λ1)) - (1/s) * (θ * (bL - Ga * b1)) := by
    rw [hR]
    field_simp
    ring
  have e2 : s * (1 - Λ1) = -U + (1/s) * (θ * b1) := by
    rw [hU]
    field_simp
    ring
  have hw : 0 < 1/s := one_div_pos.mpr hs
  calc |S.likelihoodResidual n ω t|
      ≤ s * |mL - ΛL - Ga * (1 - Λ1)| + (1/s) * (θ * |bL - Ga * b1|) := by
        rw [e1]
        refine (abs_sub _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hs, abs_of_pos hw, abs_of_nonneg hθ0]
    _ ≤ s * (C * |1 - Λ1|) + (1/s) * (1 * (1 + K)) := by gcongr
    _ = C * |s * (1 - Λ1)| + (1+K)/s := by
        rw [abs_mul, abs_of_pos hs]
        ring
    _ ≤ C * (|U| + 1/s) + (1+K)/s := by
        rw [e2]
        gcongr
        refine (abs_add_le _ _).trans ?_
        rw [abs_neg, abs_of_nonneg (mul_nonneg hw.le (mul_nonneg hθ0 hb1.1))]
        gcongr
        calc (1/s) * (θ * b1) ≤ (1/s) * (1 * 1) := by
              gcongr
              · exact hb1.1
              · exact hb1.2
          _ = 1/s := by ring

variable {H : ℝ}

/-- The unit cut and the current mass, requested once as a joint list. -/
private def likelihoodList (d : ℕ) : Fin 2 → PhysicalTest d :=
  ![.recordCut (.unitCut d), .mass .current]

/-- For every tolerance on the likelihood variation, the residual is at most the
tolerance times a path supremum with uniformly bounded moments, plus a quadratic
term of order `N^{-1/2}`. The constant depends on the tolerance only through
the uniform continuity radius. -/
private theorem likelihoodResidual_envelope (hH : 0 ≤ H) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (n : ℕ) (ω : Noise M.toSamplerData n), ∀ t ∈ Icc 0 H,
      |S.likelihoodResidual n ω t| ≤
        ε * (pathSup H (S.physicalValue (likelihoodList d) n ω) + 1) +
        c / sqrt (population n) *
          ((pathSup H (S.physicalValue (likelihoodList d) n ω) + 1) *
            (pathSup H (S.physicalValue (likelihoodList d) n ω) + 1)) := by
  have hG := M.continuous_likelihoodMass
  obtain ⟨K₀, hK₀⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hG.continuousOn
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).uniformContinuousOn_of_continuous hG.continuousOn)
    ε hε
  let K := max K₀ 0
  have hK0 : 0 ≤ K := le_max_right _ _
  have hK : ∀ x ∈ Icc (0:ℝ) 1, |M.likelihoodMass x| ≤ K := fun x hx =>
    ((Real.norm_eq_abs _).symm.le.trans (hK₀ x hx)).trans (le_max_left _ _)
  have huc' : ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, |x - y| < δ →
      |M.likelihoodMass x - M.likelihoodMass y| ≤ ε := fun x hx y hy h =>
    (huc x hx y hy (by rwa [Real.dist_eq])).le.trans_eq' (Real.dist_eq _ _).symm
  refine ⟨2*K/δ + 1 + K, by positivity, fun n ω t ht => ?_⟩
  let F := likelihoodList d
  have hN : 0 < population n := by unfold population; positivity
  have hs : 0 < sqrt (population n) := sqrt_pos.mpr hN
  have hs1 : 1 ≤ sqrt (population n) := by
    rw [Real.one_le_sqrt]
    unfold population
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbd := (S.finiteJumpExpansion_physical F hH n).bounded ω
  have hY : ‖S.physicalValue F n ω t‖ ≤ pathSup H (S.physicalValue F n ω) :=
    le_ciSup (f := fun u : ClockInterval H => ‖S.physicalValue F n ω u‖) hbd ⟨t, ht⟩
  have hU : |S.unitCutValue n ω t| ≤ pathSup H (S.physicalValue F n ω) :=
    (norm_le_pi_norm (S.physicalValue F n ω t) 0).trans hY
  have hQ : |S.scaledMass .current n ω t| ≤ pathSup H (S.physicalValue F n ω) :=
    (norm_le_pi_norm (S.physicalValue F n ω t) 1).trans hY
  have hq : |S.currentMass n ω (completed n t) - r t| =
      |S.scaledMass .current n ω t| / sqrt (population n) := by
    rw [scaledMass, abs_mul, abs_of_pos hs, mul_div_cancel_left₀ _ hs.ne']
    rfl
  have h := S.abs_likelihoodResidual_le n ω ht.1 hε.le hδ hK huc'
  rw [hq] at h
  change |S.likelihoodResidual n ω t| ≤
    ε * (pathSup H (S.physicalValue F n ω) + 1) + (2*K/δ + 1 + K) / sqrt (population n) *
      ((pathSup H (S.physicalValue F n ω) + 1) * (pathSup H (S.physicalValue F n ω) + 1))
  generalize pathSup H (S.physicalValue F n ω) = Y at hU hQ ⊢
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans hU
  have hw : 0 < 1 / sqrt (population n) := one_div_pos.mpr hs
  have hw1 : 1 / sqrt (population n) ≤ 1 := (div_le_one hs).mpr hs1
  refine h.trans ?_
  calc (ε + 2*K*(|S.scaledMass .current n ω t| / sqrt (population n))/δ) *
        (|S.unitCutValue n ω t| + 1/sqrt (population n)) + (1+K)/sqrt (population n)
      ≤ (ε + 2*K*(Y / sqrt (population n))/δ) * (Y + 1) + (1+K)/sqrt (population n) := by
        gcongr
    _ ≤ ε * (Y + 1) + (2*K/δ + 1 + K) / sqrt (population n) * ((Y + 1) * (Y + 1)) := by
        have h₁ : 0 ≤ 2*K/δ * (1 / sqrt (population n)) * (Y + 1) := by positivity
        have h₂ : 0 ≤ (1 + K) * (1 / sqrt (population n)) * (Y * (Y + 2)) := by positivity
        have e : ε * (Y + 1) + (2*K/δ + 1 + K) / sqrt (population n) * ((Y + 1) * (Y + 1)) -
            ((ε + 2*K*(Y / sqrt (population n))/δ) * (Y + 1) + (1+K)/sqrt (population n)) =
            2*K/δ * (1 / sqrt (population n)) * (Y + 1) +
              (1 + K) * (1 / sqrt (population n)) * (Y * (Y + 2)) := by
          field_simp
          ring
        linarith

private theorem measurable_likelihood (M : Model d) : Measurable M.likelihood :=
  ((M.continuous_likelihoodMass.comp M.continuous_mass).congr M.likelihoodMass_mass).measurable

private theorem abs_likelihood_le (M : Model d) (x : Point d) : |M.likelihood x| ≤ 1 :=
  (abs_of_pos (M.likelihood_pos x)).le.trans (M.likelihood_le_one x)

/-- The time supremum of the residual is Borel on each row. The path is right
continuous at every time before the horizon, and the value at the horizon is
included separately. -/
theorem measurable_likelihoodResidual_sup (hH : 0 ≤ H) (n : ℕ) :
    Measurable (supError H (S.likelihoodResidual n)) := by
  let FL := fun _ : Fin 1 =>
    (⟨M.likelihood, measurable_likelihood M, ⟨1, abs_likelihood_le M⟩, true⟩ : RecordCutTest d)
  let A := fun _ : Fin 1 => RecordCutTest.unitCut d
  have hr : Continuous fun s => M.likelihoodMass (r s) :=
    M.continuous_likelihoodMass.comp (by unfold r; fun_prop)
  apply measurable_supError_of_right hH
  · intro t _
    have hl : Measurable (fun ω => S.liveMean n ω (completed n t) M.likelihood) :=
      (Finset.measurable_fun_sum _ (fun i _ => (measurable_likelihood M).comp
        ((measurable_pi_apply i).comp (S.measurable_live n _)))).div_const _
    exact ((hl.sub_const _).const_mul _).sub ((S.measurable_recordCutValue FL n t 0).sub
      ((S.measurable_unitCutValue n t).const_mul _))
  · intro ω t ht
    have hl : ContinuousWithinAt (fun s => S.liveMean n ω (completed n s) M.likelihood)
        (Ici t) t :=
      tendsto_const_nhds.congr' ((eventually_completed_eq_right n t).mono fun _ hs =>
        congrArg (fun k => S.liveMean n ω k M.likelihood) hs.symm)
    have hf := (continuous_fluidLiveMean_borel M (measurable_likelihood M)
      (abs_likelihood_le M)).continuousWithinAt (s := Ici t) (x := t)
    have hc : ContinuousWithinAt (fun s => S.recordCutValue FL n ω s 0) (Ici t) t :=
      S.continuousWithinAt_recordCutValue FL n ω 0 t ht.1
    have hu : ContinuousWithinAt (S.unitCutValue n ω) (Ici t) t :=
      S.continuousWithinAt_recordCutValue A n ω 0 t ht.1
    exact (continuousWithinAt_const.mul (hl.sub hf)).sub
      (hc.sub (hr.continuousWithinAt.mul hu))
  · intro ω
    obtain ⟨c, -, hc⟩ := S.likelihoodResidual_envelope hH (ε := 1) one_pos
    exact ⟨_, fun t ht => hc n ω t ht⟩

/-- Live likelihood companion from the physical moment bounds at one horizon.
The supremum over the closed horizon is inside the expectation. Only orders
two and four of the joint unit-cut and current-mass supremum are used. -/
theorem likelihoodCompanion_of_moments (hH : 0 ≤ H) (hm : S.FloorMoments H) :
    VanishesInL2 M H S.likelihoodResidual := by
  let F := likelihoodList d
  let Y := fun n (ω : Noise M.toSamplerData n) => pathSup H (S.physicalValue F n ω)
  let Y1 := fun n (ω : Noise M.toSamplerData n) => Y n ω + 1
  let μ := fun n => runLaw M.toSamplerData n
  obtain ⟨B₂, h₂⟩ := hm.physical F 2 (by decide)
  obtain ⟨B₄, h₄⟩ := hm.physical F 4 (by decide)
  have hy2 (n) : MemLp (Y n) 2 (μ n) ∧ lpNorm (Y n) 2 (μ n) ≤ B₂ := by
    have h := h₂ n
    norm_num only [Nat.cast_ofNat] at h
    exact ⟨h.1, h.2.1⟩
  have hy4 (n) : MemLp (Y n) 4 (μ n) ∧ lpNorm (Y n) 4 (μ n) ≤ B₄ := by
    have h := h₄ n
    norm_num only [Nat.cast_ofNat] at h
    exact ⟨h.1, h.2.1⟩
  have hone (n) (p : ENNReal) : MemLp (fun _ : Noise M.toSamplerData n => (1:ℝ)) p (μ n) :=
    memLp_const _
  have h12 (n) : MemLp (Y1 n) 2 (μ n) ∧ lpNorm (Y1 n) 2 (μ n) ≤ B₂ + 1 :=
    ⟨(hy2 n).1.add (hone n 2), (lpNorm_add_le (hy2 n).1 (by norm_num)).trans
      (add_le_add (hy2 n).2 (by simp [μ]))⟩
  have h14 (n) : MemLp (Y1 n) 4 (μ n) ∧ lpNorm (Y1 n) 4 (μ n) ≤ B₄ + 1 :=
    ⟨(hy4 n).1.add (hone n 4), (lpNorm_add_le (hy4 n).1 (by norm_num)).trans
      (add_le_add (hy4 n).2 (by simp [μ]))⟩
  have hsq (n) : MemLp (Y1 n * Y1 n) 2 (μ n) ∧
      lpNorm (Y1 n * Y1 n) 2 (μ n) ≤ (B₄ + 1) * (B₄ + 1) := by
    obtain ⟨hmem, hle⟩ := lpNorm_mul_four_four_le (h14 n).1 (h14 n).1
    exact ⟨hmem, hle.trans (mul_le_mul (h14 n).2 (h14 n).2 lpNorm_nonneg
      (lpNorm_nonneg.trans (h14 n).2))⟩
  have hB2 : 0 < B₂ + 1 := by linarith [(lpNorm_nonneg (f := Y 0) (p := 2) (μ := μ 0)).trans (hy2 0).2]
  have hmeas := S.measurable_likelihoodResidual_sup hH
  let : Nonempty (ClockInterval H) := ⟨⟨0, le_rfl, hH⟩⟩
  -- one envelope for each tolerance
  have henv {ε : ℝ} (hε : 0 < ε) : ∃ c : ℝ, 0 ≤ c ∧ ∀ n,
      MemLp (supError H (S.likelihoodResidual n)) 2 (μ n) ∧
      lpNorm (supError H (S.likelihoodResidual n)) 2 (μ n) ≤
        ε * (B₂ + 1) + c * ((B₄ + 1) * (B₄ + 1)) / sqrt (population n) := by
    obtain ⟨c, hc, hb⟩ := S.likelihoodResidual_envelope hH hε
    refine ⟨c, hc, fun n => ?_⟩
    let Z := ε • Y1 n + (c / sqrt (population n)) • (Y1 n * Y1 n)
    have hz1 : MemLp (ε • Y1 n) 2 (μ n) := (h12 n).1.const_smul ε
    have hz2 : MemLp ((c / sqrt (population n)) • (Y1 n * Y1 n)) 2 (μ n) :=
      (hsq n).1.const_smul _
    have hz : MemLp Z 2 (μ n) := hz1.add hz2
    have hdom (ω) : ‖supError H (S.likelihoodResidual n) ω‖ ≤ Z ω := by
      have h0 : 0 ≤ supError H (S.likelihoodResidual n) ω :=
        Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
      rw [Real.norm_of_nonneg h0]
      exact ciSup_le fun t : ClockInterval H => hb n ω t t.2
    have hcs : 0 ≤ c / sqrt (population n) := div_nonneg hc (sqrt_nonneg _)
    refine ⟨hz.mono' (hmeas n).aestronglyMeasurable (ae_of_all _ hdom),
      (lpNorm_mono_real hz hdom).trans ?_⟩
    refine (lpNorm_add_le hz1 (by norm_num)).trans ?_
    rw [lpNorm_const_smul, lpNorm_const_smul, coe_nnnorm, coe_nnnorm,
      Real.norm_of_nonneg hε.le, Real.norm_of_nonneg hcs]
    refine (add_le_add (mul_le_mul_of_nonneg_left (h12 n).2 hε.le)
      (mul_le_mul_of_nonneg_left (hsq n).2 hcs)).trans_eq ?_
    ring
  refine ⟨fun n => ?_, ?_⟩
  · obtain ⟨c, -, hc⟩ := henv one_pos
    exact (hc n).1.integrable_sq
  have he (n) : errorNorm (runLaw M.toSamplerData n) H 2 (S.likelihoodResidual n) =
      lpNorm (supError H (S.likelihoodResidual n)) 2 (μ n) := by
    rw [errorNorm, ← lpNorm_two_sq_eq_integral_sq _ (hmeas n),
      Real.pow_rpow_inv_natCast lpNorm_nonneg (by norm_num)]
  simp_rw [he]
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun n => ha.trans_le lpNorm_nonneg,
    fun η hη => ?_⟩
  obtain ⟨c, -, hc⟩ := henv (ε := η / (2 * (B₂ + 1))) (by positivity)
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n => c * ((B₄ + 1) * (B₄ + 1)) / sqrt (population n)) atTop (𝓝 0) :=
    (tendsto_sqrt_atTop.comp hN).const_div_atTop _
  filter_upwards [hlim.eventually_lt_const (half_pos hη)] with n hn
  refine (hc n).2.trans_lt ?_
  have e : η / (2 * (B₂ + 1)) * (B₂ + 1) = η / 2 := by
    field_simp
  rw [e]
  linarith

end AdaptiveRule

/-- The live likelihood companion on the survivor-tuned rule and on its
deterministic oracle, each on its own rows, for every positive multiplier and
every nonnegative horizon. The live mean is the actual post-replacement mean at
the completed index, the records include the fractional birth, and the time
supremum over the closed horizon is inside the row `L²` norm. -/
theorem raw_likelihoodCompanion (M : Model d) {κ H : ℝ} (hκ : 0 < κ) (hH : 0 ≤ H)
    {S : AdaptiveRule M} (hS : S = rawRule M κ ∨ S = rawOracleRule M κ) :
    VanishesInL2 M H (fun n ω t =>
      Real.sqrt (population n) *
        (S.liveMean n ω (completed n t) M.likelihood - fluidLiveMean M t M.likelihood) -
      (S.centeredRecord n ω t (cutTest M (r t) M.likelihood) -
        M.likelihoodMass (r t) * S.unitCutValue n ω t)) :=
  S.likelihoodCompanion_of_moments hH (raw_moments_both M hκ hH hS)

end ParticleReview
