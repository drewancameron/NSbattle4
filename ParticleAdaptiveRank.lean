module

public import ParticleAdaptiveRecords
import FluidWeakEquation
import QuantileStability

/-! # Strict-cut rank for adaptive rows

G3.31 at every interpolated time. The fractional birth weighs strictly less
than a label. The proof uses only pathwise mass balance and the deterministic
fluid distribution, so ties at distinct physical sites are allowed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set
open NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

def centeredRecord (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (f : Point d → ℝ) : ℝ :=
  Real.sqrt (population n) * (S.recordAt n ω t f - fluidRecordMean M t f)

def strictCutError (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  ⨆ a : Icc (0:ℝ) 1, |S.centeredRecord n ω t (cutTest M a (fun _ => 1))|

theorem currentMass_bounds (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    S.currentMass n ω k ∈ Icc 0 1 := by
  rw [← S.mass_deleted_succ]
  exact ⟨ENNReal.toReal_nonneg, (M.mass_lt_one _).le⟩

private theorem recordAt_add_fraction (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) :
    S.recordAt n ω t f = S.recordMean n ω (completed n t) f +
      (population n * t - completed n t) * f (S.birth n ω (completed n t + 1)) / population n := by
  simp only [recordAt]
  split <;> simp_all

theorem abs_recordAt_le (n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ}
    (ht : 0 ≤ t) {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |S.recordAt n ω t f| ≤ C * (1+t) := by
  let N := population n
  let k := completed n t
  let θ := N*t-k
  have hN : 0 < N := by unfold N population; positivity
  have hθ : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le ht))
  have hsum {ι : Type} (s : Finset ι) (g : ι → Point d) :
      |∑ i ∈ s, f (g i)| ≤ s.card * C := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using (Finset.sum_le_sum (s := s) fun i _ => hb (g i))
  have hl : |S.liveMean n ω 0 f| ≤ C := by
    change |(∑ i, f (S.live n ω 0 i))/N| ≤ _
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN, mul_comm]
    simpa [N,population,Label] using hsum Finset.univ (S.live n ω 0)
  have hk : |∑ j ∈ Finset.range k, f (S.birth n ω (j+1))| ≤ k*C := by
    simpa using hsum (Finset.range k) (fun j => S.birth n ω (j+1))
  rw [recordAt_add_fraction,recordMean]
  refine le_trans (b := C + k*C/N + θ*C/N) ?_ ?_
  · refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hl ?_)) ?_)
    · rw [abs_div,abs_of_pos hN]
      exact div_le_div_of_nonneg_right hk hN.le
    · rw [abs_div,abs_of_pos hN,abs_mul,abs_of_nonneg hθ]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb _) hθ) hN.le
  · apply le_of_eq
    dsimp only [θ]
    field_simp
    ring

/-- G2T.53. The interpolated record and the fluid record each have mass 1+t. -/
theorem abs_centeredRecord_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ} (_hf : Measurable f) {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) :
    |S.centeredRecord n ω t f| ≤ 2 * Real.sqrt (population n) * (1+t) * C := by
  have hν := (borelInflow_fluidRecordLaw M t).1.mass t ⟨ht, le_rfl⟩
  have hv := norm_integral_le_of_norm_le_const (μ := fluidRecordLaw M t) (f := f)
    (ae_of_all _ hb)
  rw [Real.norm_eq_abs, hν, integral_fluidRecordLaw] at hv
  rw [centeredRecord, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
    (add_le_add (S.abs_recordAt_le n ω ht hb) hv)) (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- A strict cut contains at least one unit of records exactly when it
contains the current maximum. Equality at the threshold excludes all ties. -/
theorem one_le_recordAt_strictCut_iff (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    1 ≤ S.recordAt n ω t (cutTest M a (fun _ => 1)) ↔ S.currentMass n ω (completed n t) < a := by
  let k := completed n t
  let N := population n
  let θ := N*t-k
  let f := cutTest M a (fun _ => 1)
  let X := S.live n ω k
  let y := S.birth n ω (k+1)
  have hN : 0 < N := by unfold N population; positivity
  have hθ : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le ht))
  have hθ' : θ < 1 := Nat.self_sub_floor_lt_one _
  have hf (x) : f x ∈ Icc (0:ℝ) 1 := by dsimp [f,cutTest]; split <;> norm_num
  rw [recordAt_add_fraction, recordMean_eq_liveMean_add_deleted]
  change 1 ≤ S.liveMean n ω k f + (∑ j ∈ Finset.range k, f (S.deleted n ω (j+1))) / N +
    θ * f y / N ↔ S.currentMass n ω k < a
  constructor
  · intro h
    by_contra! hq
    have hz (j) (hj : j ∈ Finset.range k) : f (S.deleted n ω (j+1)) = 0 := by
      have hle := (hq.trans (S.antitone_currentMass n ω (Finset.mem_range.mp hj).le)).trans_eq
        (S.mass_deleted_succ n ω j).symm
      exact ite_eq_right hle.not_gt
    rw [Finset.sum_eq_zero hz, zero_div, add_zero] at h
    let i := victim M.toSamplerData X (ω.2 k).1
    have hi : f (X i) = 0 := ite_eq_right
      (show a ≤ M.mass (X i) from hq.trans_eq (S.mass_deleted_succ n ω k).symm).not_gt
    have hu : ∑ j, f (X j) ≤ (n+1 : ℝ) := by
      rw [Fin.sum_univ_succAbove (fun j => f (X j)) i,hi,zero_add]
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun j : Fin (n+1) => fun _ =>
        (hf (X (i.succAbove j))).2)
    change 1 ≤ (∑ j, f (X j))/N + θ * f y/N at h
    rw [← add_div,le_div_iff₀ hN,one_mul] at h
    have hpart := (mul_le_of_le_one_right hθ (hf y).2).trans_lt hθ'
    have hsize : N = (n:ℝ)+2 := rfl
    linarith only [hu,h,hpart,hsize]
  · intro hq
    have hl : S.liveMean n ω k f = 1 := by
      have he (i : Label n) : f (S.live n ω k i) = 1 :=
        ite_eq_left ((S.mass_live_le_currentMass n ω k i).trans_lt hq)
      simp [liveMean,he,Label]
      positivity
    rw [hl]
    exact le_trans (le_add_of_nonneg_right
      (div_nonneg (Finset.sum_nonneg fun _ _ => (hf _).1) hN.le))
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg hθ (hf y).1) hN.le))

/-- G3.31 with the strict mass cuts and the actual interpolated record. Testing
at levels strictly between the two quantiles handles both one-sided limits. -/
theorem scaled_currentMass_sub_r_le_strictCutError (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    Real.sqrt (population n) * |S.currentMass n ω (completed n t) - r t| ≤ S.strictCutError n ω t := by
  let N := population n
  let a₀ := r t
  let q := S.currentMass n ω (completed n t)
  let ν := fluidRecordLaw M t
  let A (a : ℝ) := {x | M.mass x < a}
  let F (a : ℝ) := ν.real (A a)
  let G (a : ℝ) : ℝ := S.recordAt n ω t (cutTest M a (fun _ => 1))
  let D := S.strictCutError n ω t
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hs := Real.sqrt_pos.mpr hN
  have hq : q ∈ Icc 0 1 := S.currentMass_bounds n ω _
  have ha₀ : a₀ ∈ Icc 0 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
  have hcut (a : ℝ) : (A a).indicator (1 : Point d → ℝ) = cutTest M a (fun _ => 1) := rfl
  have hMeas (a : ℝ) : Measurable (cutTest M a (fun _ => 1)) :=
    measurable_one.indicator (measurableSet_lt M.measurable_mass measurable_const)
  have hb' (a : ℝ) (x) : |cutTest M a (fun _ => 1) x| ≤ 1 := by dsimp [cutTest]; split <;> norm_num
  have hsup (a : Icc (0:ℝ) 1) : |S.centeredRecord n ω t (cutTest M a (fun _ => 1))| ≤ D := by
    apply le_ciSup (f := fun a : Icc (0:ℝ) 1 => |S.centeredRecord n ω t (cutTest M a (fun _ => 1))|)
    exact ⟨_, forall_mem_range.mpr fun u => S.abs_centeredRecord_le n ω ht (hMeas u) (hb' u)⟩
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hsup ⟨q,hq⟩)
  have hF (a : ℝ) : F a = fluidRecordMean M t (cutTest M a (fun _ => 1)) := by
    rw [← integral_fluidRecordLaw, ← hcut, integral_indicator_one (measurableSet_lt M.measurable_mass measurable_const)]
  have herr (a : ℝ) (ha : a ∈ Icc 0 1) : |G a - F a| ≤ D / Real.sqrt N := by
    rw [le_div_iff₀ hs, hF, mul_comm, ← abs_of_nonneg hs.le, ← abs_mul]
    exact hsup ⟨a,ha⟩
  have hdiff (a : ℝ) : F a = ν.real {x | M.mass x ≤ a} := by
    apply strict_massCDF_eq_closed_of_null
    let := nullSingleton_fluidRecordLaw_mass M t
    change ν (M.mass ⁻¹' {a}) = 0
    rw [← Measure.map_apply M.measurable_mass (measurableSet_singleton a)]
    exact measure_singleton a
  have hinc {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : b-a ≤ F b-F a := by
    rw [hdiff, hdiff]
    exact sub_le_massCDF_sub M (prior_le_fluidRecordLaw M ht) ha hab hb
  have hunit : F a₀ = 1 := (borelInflow_fluidRecordLaw M t).2 t ⟨ht,le_rfl⟩
  have hrank (a : ℝ) : 1 ≤ G a ↔ q < a := S.one_le_recordAt_strictCut_iff n ω ht a
  change Real.sqrt N * |q - a₀| ≤ D
  rw [mul_comm, ← le_div_iff₀ hs, abs_le]
  have he : 0 ≤ D / Real.sqrt N := div_nonneg hD0 hs.le
  constructor
  · by_contra! h
    obtain ⟨a,hqa,ha⟩ := exists_between (show q < a₀-D/Real.sqrt N by linarith)
    have ha' : a ∈ Icc 0 1 := ⟨hq.1.trans hqa.le, (by linarith [ha₀.2] : a ≤ 1)⟩
    have := hinc ha'.1 (by linarith : a ≤ a₀) ha₀.2
    linarith [(abs_le.mp (herr a ha')).2, (hrank a).mpr hqa]
  · by_contra! h
    obtain ⟨a,ha,haq⟩ := exists_between (show a₀+D/Real.sqrt N < q by linarith)
    have ha' : a ∈ Icc 0 1 := ⟨by linarith [ha₀.1], haq.le.trans hq.2⟩
    have := hinc ha₀.1 (by linarith : a₀ ≤ a) ha'.2
    linarith [(abs_le.mp (herr a ha')).1, lt_of_not_ge (fun h => haq.not_ge ((hrank a).mp h).le)]

end ParticleReview.AdaptiveRule
