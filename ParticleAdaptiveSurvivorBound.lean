module

public import ParticleAdaptiveTruncation
public import ParticleAdaptiveOrbit
public import ParticleAdaptivePhysicalDrift
public import ParticleAdaptiveBinBound
import EvidenceProjection

/-! # Grid error of a bounded survivor mark

Use the pre-birth cloud and deletion order at k+1. The G3.31–35
comparison here is for the mark itself, before running a proposal.
The two depth-one letters are plain strict cuts of the mark and one. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Filter Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M) {P : Type} (W : WalkFamily M P)

/-- The largest error among all clouds used to estimate the fit through H. -/
def survivorError (n : ℕ) (H : ℝ) (f : Point d → ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ k : Fin (completed n H + 1),
    |S.survivorMean n k ω f - fluidLiveMean M ((k:ℝ) / population n) f|

theorem measurable_survivorError (n : ℕ) (H : ℝ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (S.survivorError n H f) :=
  Measurable.iSup fun k : Fin (completed n H + 1) => continuous_abs.measurable.comp
    ((S.measurable_survivorMean n k hf).sub_const _)

theorem le_survivorError (n k : ℕ) {H : ℝ} (hk : k ≤ completed n H)
    (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :
    |S.survivorMean n k ω f - fluidLiveMean M ((k:ℝ) / population n) f| ≤ S.survivorError n H f ω :=
  le_ciSup (f := fun j : Fin (completed n H + 1) =>
    |S.survivorMean n j ω f - fluidLiveMean M ((j:ℝ) / population n) f|)
    (finite_range _).bddAbove ⟨k, Nat.lt_succ_of_le hk⟩

theorem survivorError_nonneg (n : ℕ) (H : ℝ) (f : Point d → ℝ) (ω : Noise M.toSamplerData n) :
    0 ≤ S.survivorError n H f ω :=
  (abs_nonneg _).trans (S.le_survivorError n 0 (Nat.zero_le _) ω f)

/-- Removing a single label costs at most two units of the envelope divided by N. -/
theorem abs_survivorMean_sub_liveMean (n k : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |S.survivorMean n k ω f - S.liveMean n ω k f| ≤ 2*C/population n := by
  let z := S.deleted n ω (k+1)
  let X := S.live n ω k
  let i := victim M.toSamplerData X (ω.2 k).1
  let A := S.survivorMean n k ω f
  let L := S.liveMean n ω k f
  have he : (A-L)*population n = A-f z := by
    have h : A * (n+1:ℝ) = population n * L - f z :=
      (eq_div_iff (by positivity : (n+1:ℝ) ≠ 0)).mp (S.survivorMean_eq n k ω f)
    dsimp only [population] at h ⊢
    linarith only [h]
  have hA : |A| ≤ C := by
    change |(∑ j : Fin (n+1), f (X (i.succAbove j))) / (n+1:ℝ)| ≤ _
    rw [abs_div, abs_of_pos (by positivity : (0:ℝ)<n+1), div_le_iff₀ (by positivity), mul_comm]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun j : Fin (n+1) => fun _ => hb (X (i.succAbove j)))
  have hN : 0 < population n := by unfold population; positivity
  change |A-L| ≤ _
  rw [le_div_iff₀ hN, ← abs_of_pos hN, ← abs_mul, he, two_mul]
  exact (abs_sub _ _).trans (add_le_add hA (hb _))

theorem survivor_grid_mem {H : ℝ} (hH : 0 ≤ H) {n k : ℕ} (hk : k ≤ completed n H) :
    (k:ℝ)/population n ∈ Icc 0 H := by
  have hN : 0 < population n := by unfold population; positivity
  refine ⟨by positivity,(div_le_iff₀ hN).mpr ?_⟩
  rw [mul_comm]
  exact (Nat.cast_le.mpr hk).trans (Nat.floor_le (mul_nonneg hN.le hH))

/-- The empirical term uses the actual random cut q. Constant-density balance
for the plain mark is the identity, so G3.33 applies with the same test twice. -/
theorem survivorError_le_orbit {H : ℝ} (hH : 0 ≤ H) {F : Fin 2 → Point d → ℝ}
    (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1) (h₁ : F 0 = fun _ => 1)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    S.survivorError n H (F 1) ω ≤
      ((1 + 2 * Real.exp H) * (⨆ t : ClockInterval H, S.wordOrbitRecord W F 1 n ω t) +
        Real.sqrt (population n) * S.historicalAtomMaximum n ⌈population n*H⌉₊ ω + 2) /
        Real.sqrt (population n) := by
  let N := population n
  let X := ⨆ t : ClockInterval H, S.wordOrbitRecord W F 1 n ω t
  let Y := S.historicalAtomMaximum n ⌈N*H⌉₊ ω
  let f := F 1
  have hN : 0 < N := by unfold N population; positivity
  have hr := Real.sqrt_pos.mpr hN
  have hd : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by
    unfold N population; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hsup (t : ClockInterval H) : S.wordOrbitRecord W F 1 n ω t ≤ X :=
    le_ciSup (f := fun s : ClockInterval H => S.wordOrbitRecord W F 1 n ω s)
      ⟨_, forall_mem_range.mpr fun s => (S.wordOrbitRecord_bounds W hF hB 1 n ω s.2).2⟩ t
  apply ciSup_le
  intro j
  let k := j.val
  let t := (k:ℝ) / N
  let q := S.currentMass n ω k
  let R := S.recordMean n ω k (cutTest M q f)
  let Z := fluidRecordMean M t (cutTest M q f)
  let L := S.liveMean n ω k f
  have hk : k ≤ completed n H := Nat.le_of_lt_succ j.2
  have ht : t ∈ Icc 0 H := survivor_grid_mem hH hk
  have hg : completed n t = k := completed_grid n k
  have hq : q ∈ Icc 0 1 := S.currentMass_bounds n ω k
  let p := W.net 0 (fun _ => 0)
  have hcut (i : Fin 2) (a : Icc (0:ℝ) 1) :
      |S.centeredRecord n ω t (cutTest M a (F i))| ≤ X :=
    (S.le_wordOrbitRecord W hF hB ω ht.1
      (⟨i,[(p,.cut a)],le_rfl⟩ : WalkOrbitIndex P 2 1)).trans (hsup ⟨t,ht⟩)
  have hX : 0 ≤ X := (abs_nonneg _).trans (hcut 1 ⟨q,hq⟩)
  have hqX : Real.sqrt N * |q-r t| ≤ X := by
    have h := S.scaled_currentMass_sub_r_le_strictCutError n ω ht.1
    rw [hg] at h
    apply h.trans
    apply ciSup_le
    intro a
    simpa only [h₁] using hcut 0 a
  have hZ : Real.sqrt N * |Z-fluidLiveMean M t f| ≤ 2 * Real.exp H * X := by
    have h := abs_fluidRecordMean_inflow_sub_live_le_of_setIntegral M ht.1 hq
      (hF 1) (hB 1) (hF 1) (hB 1) rfl
    apply (mul_le_mul_of_nonneg_left h hr.le).trans
    rw [mul_one,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hqX (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) zero_le_two) hX)
  have hR : Real.sqrt N * |R-Z| ≤ X := by
    have h := hcut 1 ⟨q,hq⟩
    have he : population n * t = k := mul_div_cancel₀ _ hN.ne'
    simp only [centeredRecord,recordAt,he,hg,sub_self,ite_true,abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)] at h
    exact h
  have hL : |L-R| ≤ Y := by
    have he := S.liveMean_eq_recordMean_cut_add_boundary n ω k f
    change L = R + _ at he
    rw [he, add_sub_cancel_left]
    refine (S.abs_live_boundary_le_record_atom n ω k q (hB 1)).trans ?_
    rw [mul_one]
    exact S.recordMean_le_historicalAtomMaximum n _ ω (hk.trans (Nat.floor_le_ceil _)) q
  have hA : Real.sqrt N * |S.survivorMean n k ω f - L| ≤ 2 := by
    apply (mul_le_mul_of_nonneg_left (S.abs_survivorMean_sub_liveMean n k ω (hB 1)) hr.le).trans
    change Real.sqrt N * (2*1/N) ≤ _
    rw [← mul_div_assoc, div_le_iff₀ hN]
    nlinarith only [Real.sq_sqrt hN.le,hd]
  have htotal := mul_le_mul_of_nonneg_left ((abs_sub_le (S.survivorMean n k ω f) L
    (fluidLiveMean M t f)).trans (add_le_add le_rfl ((abs_sub_le L R _).trans
    (add_le_add le_rfl (abs_sub_le R Z _))))) hr.le
  change |S.survivorMean n k ω f - fluidLiveMean M t f| ≤
    ((1+2*Real.exp H)*X + Real.sqrt N*Y+2)/Real.sqrt N
  rw [le_div_iff₀ hr,mul_comm]
  linarith only [htotal, hA, hZ, hR, mul_le_mul_of_nonneg_left hL hr.le]

private theorem integral_le_lpNorm_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : MemLp X 1 μ) :
    (∫ ω, X ω ∂μ) ≤ lpNorm X 1 μ := by
  rw [lpNorm_one_eq_integral_norm hX.aestronglyMeasurable]
  exact integral_mono (memLp_one_iff_integrable.mp hX)
    (memLp_one_iff_integrable.mp hX).norm (fun _ => le_abs_self _)

/-- An L¹ bound for the maximum among all survivor clouds on one row.
The depth-one historical record and the entire atom enter separately. -/
theorem integral_survivorError_le_of_orbit {H : ℝ} (E : S.Envelope H) (hH : 0 ≤ H)
    {F : Fin 2 → Point d → ℝ} (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    (h₁ : F 0 = fun _ => 1) (n : ℕ) {C : ℝ}
    (hword : let X := fun ω => ⨆ t : ClockInterval H, S.wordOrbitRecord W F 1 n ω t
      MemLp X 1 (runLaw M.toSamplerData n) ∧ lpNorm X 1 (runLaw M.toSamplerData n) ≤ C) :
    Integrable (S.survivorError n H (F 1)) (runLaw M.toSamplerData n) ∧
    (∫ ω, S.survivorError n H (F 1) ω ∂runLaw M.toSamplerData n) ≤
      ((1+2*Real.exp H)*C + E.binMomentBound 1 + 2) / Real.sqrt (population n) := by
  let N := population n
  let μ := runLaw M.toSamplerData n
  let X (ω) := ⨆ t : ClockInterval H, S.wordOrbitRecord W F 1 n ω t
  let Y (ω) := Real.sqrt N * S.historicalAtomMaximum n ⌈N * H⌉₊ ω
  let b := 1 + 2 * Real.exp H
  let U (ω) := (b*X ω + Y ω + 2) / Real.sqrt N
  have hmX : MemLp X 1 μ := hword.1
  have hmY : MemLp Y 1 μ := by
    simpa only [Nat.cast_one] using (S.lpNorm_scaled_historicalAtomMaximum_le_bins E n 1
      Nat.one_pos hH).1
  have hY : lpNorm Y 1 μ ≤ E.binMomentBound 1 := by
    simpa only [Nat.cast_one] using S.lpNorm_scaled_historicalAtomMaximum_uniform_bins E n 1
      Nat.one_pos hH
  have hX := (memLp_one_iff_integrable.mp hmX).const_mul b
  have hY' := memLp_one_iff_integrable.mp hmY
  have hsum : Integrable (fun ω => b*X ω + Y ω) μ := hX.add hY'
  have hU : Integrable U μ := (hsum.add (integrable_const _)).div_const _
  have hb (ω) : S.survivorError n H (F 1) ω ≤ U ω :=
    S.survivorError_le_orbit W hH hF hB h₁ n ω
  have hi := hU.mono' (S.measurable_survivorError n H (hF 1)).aestronglyMeasurable
    (ae_of_all _ fun ω => (Real.norm_of_nonneg
      (S.survivorError_nonneg n H (F 1) ω)).trans_le (hb ω))
  refine ⟨hi,(integral_mono hi hU hb).trans ?_⟩
  unfold U
  rw [integral_div,integral_add hsum (integrable_const _),integral_add hX hY',
    integral_const_mul, integral_const,probReal_univ,one_smul]
  exact div_le_div_of_nonneg_right (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_left ((integral_le_lpNorm_one hmX).trans hword.2)
      (by unfold b; positivity)) ((integral_le_lpNorm_one hmY).trans hY))
    le_rfl) (Real.sqrt_nonneg _)

end ParticleReview.AdaptiveRule
