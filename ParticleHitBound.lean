module

public import ParticleHitCenter

/-! # Failure probabilities and common moment bounds at external thresholds -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem miss_le_cutoffSup {B H : ℝ} (hB : 0 ≤ B) (hH : B < H)
    (n : ℕ) (ω : Noise M.toSamplerData n) (hm : r B ≤ S.currentMass n ω (completed n H)) :
    Real.sqrt (population n) * (r B - r H) ≤ S.scaledCurrentCutoffSup n H ω := by
  apply le_trans _ (S.le_scaledCurrentCutoffSup n ω (show H ∈ Icc 0 H from
    ⟨hB.trans hH.le,le_rfl⟩))
  exact mul_le_mul_of_nonneg_left ((sub_le_sub hm le_rfl).trans (le_abs_self _)) (Real.sqrt_nonneg _)

/-- A1. The cap can fail, but its failure probability has arbitrarily high
polynomial decay for fixed B strictly below the horizon. -/
theorem hit_failure_bound (hrev : S.Reversible) {B H : ℝ} (hB : 0 ≤ B) (hH : B < H)
    (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (runLaw M.toSamplerData n).real {ω | r B ≤ S.currentMass n ω (completed n H)} ≤
        C / Real.sqrt (population n)^p := by
  obtain ⟨K,hK,hm⟩ := S.scaledCurrentCutoff_moments_order hrev p hp (hB.trans hH.le)
  have hr : 0 < r B - r H := sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hH))
  refine ⟨K^p / (r B-r H)^p, by positivity, ?_⟩
  intro n
  let μ := runLaw M.toSamplerData n
  let X := S.scaledCurrentCutoffSup n H
  let s := Real.sqrt (population n)
  have hs : 0 < s := by dsimp [s,population]; positivity
  have hx : MemLp X p μ := (hm n).1
  have hlim : (∫ ω, ‖X ω‖ ^ p ∂μ) ≤ K^p := by
    have hh := pow_le_pow_left₀ lpNorm_nonneg (hm n).2.1 p
    rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hx.aestronglyMeasurable,
      ENNReal.toReal_natCast] at hh
    simp only [Real.rpow_natCast] at hh
    rwa [Real.rpow_inv_natCast_pow (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _) hp.ne'] at hh
  rw [le_div_iff₀ (pow_pos hs _),le_div_iff₀ (pow_pos hr _),mul_assoc,← mul_pow,mul_comm]
  apply le_trans _ ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => pow_nonneg (norm_nonneg (X ω)) p)
      (hx.integrable_norm_pow hp.ne') ((s*(r B-r H))^p)).trans hlim)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  exact pow_le_pow_left₀ (by positivity : 0 ≤ s*(r B-r H))
    ((miss_le_cutoffSup S hB hH n ω hω).trans (le_abs_self _)) p

/-- All levels and both times in the comparison are covered by this envelope.
On a miss it also covers the entire root scale. -/
structure HitControl (B H : ℝ) (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (Y : ℝ) : Prop where
  one : 1 ≤ Y
  horizon : H ≤ Y
  timing : ∀ b ∈ Icc 0 B, Real.sqrt (population n) * |hitTime S H b n ω-b| ≤ Y
  miss : ∀ b ∈ Icc 0 B, r b ≤ S.currentMass n ω (completed n H) → Real.sqrt (population n) ≤ Y
  mark : ∀ t : ClockInterval H, ∀ a ∈ Icc (0:ℝ) 1,
    |S.centeredRecord n ω t (cutTest M a f)| ≤ Y

private theorem wordBound {H : ℝ} {f : Point d → ℝ} (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (n : ℕ) (ω : Noise M.toSamplerData n) (t : ClockInterval H) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    |S.centeredRecord n ω t (cutTest M a f)| ≤
      ⨆ s : ClockInterval H, S.wordOrbitRecord (fun _ : Fin 1 => f) 1 n ω s := by
  let F := fun _ : Fin 1 => f
  have hF (i) : Measurable (F i) := hf
  have bF (i x) : |F i x| ≤ 1 := bf x
  exact (S.le_wordOrbitRecord hF bF ω t.2.1 (⟨0,[.cut ⟨a,ha⟩],le_rfl⟩ : WordOrbitIndex 1 1)).trans
    (le_ciSup (f := fun s : ClockInterval H => S.wordOrbitRecord F 1 n ω s)
      ⟨_,forall_mem_range.mpr fun s => (S.wordOrbitRecord_bounds hF bF 1 n ω s.2).2⟩ t)

/-- A common fourth moment, including all deterministic and random cuts of both leaves. -/
theorem hitControl_moments (hrev : S.Reversible) {B H : ℝ} (hB : 0 ≤ B) (hH : B < H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∃ Y : Noise M.toSamplerData n → ℝ,
      MemLp Y 4 (runLaw M.toSamplerData n) ∧ lpNorm Y 4 (runLaw M.toSamplerData n) ≤ K ∧
      ∀ ω, HitControl S B H f n ω (Y ω) ∧ HitControl S B H (fun _ => 1) n ω (Y ω) := by
  have hH' := hB.trans hH.le
  have hr : 0 < r B - r H := sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hH))
  have hr' : 0 < r H := Real.exp_pos _
  let c := (r H)⁻¹ + (r B-r H)⁻¹
  have hc : 0 ≤ c := by dsimp [c]; positivity
  obtain ⟨W,hW,hX⟩ := S.wordOrbitRecord_uniform_order_all (m := 1) hrev 4 (by decide) hH'
  obtain ⟨P,hP,hQ⟩ := S.scaledCurrentCutoff_moments_order hrev 4 (by decide) hH'
  refine ⟨1+H + c*P + W*4 + W*4, by positivity, fun n => ?_⟩
  let μ := runLaw M.toSamplerData n
  let X (g : Point d → ℝ) (ω) := ⨆ t : ClockInterval H, S.wordOrbitRecord (fun _ : Fin 1 => g) 1 n ω t
  let Q := S.scaledCurrentCutoffSup n H
  let A : Noise M.toSamplerData n → ℝ := fun _ => 1+H
  let Y := A + c • Q + X f + X (fun _ => 1)
  have ha : MemLp A 4 μ := memLp_const _
  have hq : MemLp Q 4 μ := (hQ n).1
  have hm (g : Point d → ℝ) (hg : Measurable g) (bg : ∀ x, |g x| ≤ 1) :
      MemLp (X g) 4 μ ∧ lpNorm (X g) 4 μ ≤ W*4 := by
    convert hX (fun _ : Fin 1 => g) (fun _ => hg) (fun _ => bg) 1 n using 1
    norm_num [μ,X]
  have hx := hm f hf bf
  have hz := hm (fun _ => 1) measurable_const (fun _ => abs_one.le)
  have hbase := ha.add (hq.const_smul c)
  refine ⟨Y,(hbase.add hx.1).add hz.1,?_,fun ω => ?_⟩
  · refine (lpNorm_add_le (hbase.add hx.1) (by norm_num)).trans (add_le_add ?_ hz.2)
    refine (lpNorm_add_le hbase (by norm_num)).trans (add_le_add ?_ hx.2)
    refine (lpNorm_add_le ha (by norm_num)).trans (add_le_add ?_ ?_)
    · simp [A,μ,Real.norm_of_nonneg (by positivity : 0 ≤ 1+H)]
    · rw [lpNorm_const_smul, coe_nnnorm,Real.norm_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left (hQ n).2.1 hc
  · have hq0 : 0 ≤ Q ω := Real.iSup_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    have x0 (g : Point d → ℝ) (hg : Measurable g) (bg : ∀ x, |g x| ≤ 1) : 0 ≤ X g ω :=
      Real.iSup_nonneg fun t : ClockInterval H => (S.wordOrbitRecord_bounds
        (F := fun _ : Fin 1 => g) (fun _ => hg) (fun _ => bg) 1 n ω t.2).1
    have hxf := x0 f hf bf
    have hx1 := x0 (fun _ => 1) measurable_const (fun _ => abs_one.le)
    have hy : Y ω = 1+H+Q ω/r H + Q ω/(r B-r H)+X f ω+X (fun _ => 1) ω := by
      simp only [Y,Pi.add_apply,Pi.smul_apply,smul_eq_mul,A,c]
      ring
    have hqr : 0 ≤ Q ω/r H := by positivity
    have hqb : 0 ≤ Q ω/(r B-r H) := by positivity
    have all (g : Point d → ℝ) (hg : Measurable g) (bg : ∀ x, |g x| ≤ 1) (hgY : X g ω ≤ Y ω) :
        HitControl S B H g n ω (Y ω) := by
      refine ⟨by linarith,by linarith,?_,?_,fun t _ ha => (wordBound S hg bg n ω t ha).trans hgY⟩
      · intro b hb
        have hN : 1 ≤ population n := by simp [population]; linarith
        have hs : 1 ≤ Real.sqrt (population n) := by simpa using Real.sqrt_le_sqrt hN
        apply (hitTime_bound S (show b ∈ Icc 0 H from ⟨hb.1,hb.2.trans hH.le⟩) n ω).trans
        change Q ω / r H + _ ≤ Y ω
        linarith [one_div_le_one_div_of_le zero_lt_one hs]
      · intro b hb hmiss
        have hmB := (show r B ≤ r b from Real.exp_le_exp.mpr (neg_le_neg hb.2)).trans hmiss
        have hs : Real.sqrt (population n) ≤ Q ω / (r B-r H) :=
          (le_div_iff₀ hr).mpr (miss_le_cutoffSup S hB hH n ω hmB)
        linarith
    exact ⟨all f hf bf (by linarith),all _ measurable_const (fun _ => abs_one.le) (by linarith)⟩

/-- Two deterministic moduli controlling centered records under time substitution. -/
def hitModulus (H : ℝ) (f : Point d → ℝ) (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  S.wordRecordModulus (fun _ : Fin 1 => f) 1 n H δ ω +
    timeModulus (S.movingCutRecord (H := H) n f ω) δ

theorem hitModulus_nonneg {H : ℝ} (hH : 0 ≤ H) {f : Point d → ℝ}
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    0 ≤ hitModulus S H f δ n ω :=
  add_nonneg (S.wordRecordModulus_bounds (F := fun _ : Fin 1 => f)
    (fun _ => hf) (fun _ => bf) 1 n hH δ ω).1 (timeModulus_nonneg
      ⟨_,fun t => S.movingCutRecord_bound n hf bf ω t (r t)⟩ δ)

theorem hitModulus_lpNorm (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      MemLp (hitModulus S H f δ n) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (hitModulus S H f δ n) 2 (runLaw M.toSamplerData n) ≤ ε := by
  filter_upwards [S.movingCut_parameter_lpNorm hrev hH hf bf (half_pos hε),
    S.unit_movingCut_timeModulus_lpNorm hrev hH hf bf (half_pos hε)] with δ hw ht
  filter_upwards [hw, ht] with n hn hm
  exact ⟨hn.1.add hm.1,(lpNorm_add_le hn.1 (by norm_num)).trans
    ((add_le_add hn.2 hm.2).trans_eq (add_halves _))⟩

end ParticleReview
