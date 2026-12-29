module

public import ParticleAdaptiveSuccess
public import ParticleAdaptiveMovingModulus

/-! # Substitution of capped strict clearance times on the adaptive rows -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)
variable {P : Type} (W : WalkFamily M P)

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

/-- A common fourth moment, including all deterministic and random cuts of both leaves. -/
theorem hitControl_moments (κ : ℝ) {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hA : S = clippedRule M c C κ ∨ S = oracleRule M c C κ) {B H : ℝ} (hB : 0 ≤ B) (hH : B < H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, ∃ Y : Noise M.toSamplerData n → ℝ,
      MemLp Y 4 (runLaw M.toSamplerData n) ∧ lpNorm Y 4 (runLaw M.toSamplerData n) ≤ K ∧
      ∀ ω, HitControl S B H f n ω (Y ω) ∧ HitControl S B H (fun _ => 1) n ω (Y ω) := by
  have hH' := hB.trans hH.le
  have hr : 0 < r B - r H := sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hH))
  have hr' : 0 < r H := Real.exp_pos _
  obtain ⟨E,hsel⟩ := S.movingCut_inputs κ hc hcC hA hH'
  let D := clippedFamily M hc hcC hH'
  let G := fun j : Fin 2 => if j = 0 then f else fun _ => (1:ℝ)
  have hG (j) : Measurable (G j) := by
    unfold G
    split
    · exact hf
    · exact measurable_const
  have bG (j x) : |G j x| ≤ 1 := by
    unfold G
    split
    · exact bf x
    · simp
  let L := (r H)⁻¹ + (r B-r H)⁻¹
  have hL : 0 ≤ L := by dsimp [L]; positivity
  obtain ⟨R,hR,hX⟩ := S.wordOrbitRecord_uniform_order D E hsel (m := 2) 4 (by decide) hH'
  obtain ⟨P,hP,hQ⟩ := S.scaledCurrentCutoff_moments_order D E hsel 4 (by decide) hH'
  refine ⟨1+H + L*P + R*4, by positivity, fun n => ?_⟩
  let μ := runLaw M.toSamplerData n
  let X := fun ω => ⨆ t : ClockInterval H, S.wordOrbitRecord D G 1 n ω t
  let Q := S.scaledCurrentCutoffSup n H
  let A : Noise M.toSamplerData n → ℝ := fun _ => 1+H
  let Y := A + L • Q + X
  have ha : MemLp A 4 μ := memLp_const _
  have hq : MemLp Q 4 μ := (hQ n).1
  have hx : MemLp X 4 μ ∧ lpNorm X 4 μ ≤ R*4 := by
    convert hX G hG bG 1 rfl 1 n using 1
    norm_num [μ,X]
  have hbase := ha.add (hq.const_smul L)
  refine ⟨Y,hbase.add hx.1,?_,fun ω => ?_⟩
  · refine (lpNorm_add_le hbase (by norm_num)).trans (add_le_add ?_ hx.2)
    refine (lpNorm_add_le ha (by norm_num)).trans (add_le_add ?_ ?_)
    · simp [A,μ,Real.norm_of_nonneg (by positivity : 0 ≤ 1+H)]
    · rw [lpNorm_const_smul, coe_nnnorm,Real.norm_of_nonneg hL]
      exact mul_le_mul_of_nonneg_left (hQ n).2.1 hL
  · have hq0 : 0 ≤ Q ω := Real.iSup_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
    have x0 : 0 ≤ X ω := Real.iSup_nonneg fun t : ClockInterval H =>
      (S.wordOrbitRecord_bounds D hG bG 1 n ω t.2).1
    have hy : Y ω = 1+H+Q ω/r H + Q ω/(r B-r H)+X ω := by
      simp only [Y,Pi.add_apply,Pi.smul_apply,smul_eq_mul,A,L]
      ring
    have hqr : 0 ≤ Q ω/r H := by positivity
    have hqb : 0 ≤ Q ω/(r B-r H) := by positivity
    have all (j : Fin 2) : HitControl S B H (G j) n ω (Y ω) := by
      refine ⟨by linarith,by linarith,?_,?_,?_⟩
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
      · intro t a ha
        apply le_trans _ (show X ω ≤ Y ω by linarith)
        exact (S.le_wordOrbitRecord D hG bG ω t.2.1
          (⟨j,[(D.net 0 (fun _ => 0),.cut ⟨a,ha⟩)],le_rfl⟩ : WalkOrbitIndex _ 2 1)).trans
          (le_ciSup (f := fun s : ClockInterval H => S.wordOrbitRecord D G 1 n ω s)
            ⟨_,forall_mem_range.mpr fun s => (S.wordOrbitRecord_bounds D hG bG 1 n ω s.2).2⟩ t)
    exact ⟨all 0, all 1⟩

/-- The mass radius δ corresponds to the prior-distance radius √(δ 2^(T+1)).
The second summand moves the time and the strict cut together. -/
def hitModulus (H : ℝ) (f : Point d → ℝ) (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  S.localMaximum W (fun _ : Fin 1 => f) 0 (Real.sqrt (δ * 2^(M.T+1))) n H ω +
    timeModulus (S.movingCutRecord (H := H) n f ω) δ

theorem hitModulus_nonneg {H : ℝ} (_hH : 0 ≤ H) {f : Point d → ℝ}
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (δ : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    0 ≤ hitModulus S W H f δ n ω :=
  add_nonneg (Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _)
    (timeModulus_nonneg ⟨_,fun t => S.movingCutRecord_bound n hf bf ω t (r t)⟩ δ)

theorem hitModulus_lpNorm (κ : ℝ) {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hA : S = clippedRule M c C κ ∨ S = oracleRule M c C κ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      MemLp (hitModulus S (clippedFamily M hc hcC hH) H f δ n) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (hitModulus S (clippedFamily M hc hcC hH) H f δ n) 2 (runLaw M.toSamplerData n) ≤ ε := by
  obtain ⟨E,hsel⟩ := S.movingCut_inputs κ hc hcC hA hH
  have ht : Tendsto (fun δ : ℝ => Real.sqrt (δ * 2^(M.T+1))) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa using (show ContinuousAt (fun δ : ℝ => Real.sqrt (δ * 2^(M.T+1))) 0 by
        fun_prop).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      exact Real.sqrt_pos.mpr (mul_pos hδ (by positivity))
  filter_upwards [ht.eventually (S.movingCut_parameter_lpNorm _ E hsel hH hf bf (half_pos hε)),
    S.unit_movingCut_timeModulus_lpNorm κ hc hcC hA hH hf bf (half_pos hε)] with δ hw ht'
  filter_upwards [hw, ht'] with n hn hm
  exact ⟨hn.1.add hm.1,(lpNorm_add_le hn.1 (by norm_num)).trans
    ((add_le_add hn.2 hm.2).trans_eq (add_halves _))⟩

variable {H B b Y δ : ℝ} {f : Point d → ℝ} {n : ℕ} {ω : Noise M.toSamplerData n}

private theorem r_mem {t : ℝ} (ht : 0 ≤ t) : r t ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩

/-- Random time substitution. When the hit is within δ of the level, apply both
moduli. Otherwise their role is taken by a product of two fourth moment bounds. -/
theorem recordAt_hit_substitution (hH : B ≤ H) (hb : b ∈ Icc 0 B)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hY : HitControl S B H f n ω Y) (hδ : 0 < δ) :
    |S.centeredRecord n ω (hitTime S H b n ω) (cutTest M (r b) f) -
      S.centeredRecord n ω b (cutTest M (r b) f)| ≤
      hitModulus S W H f δ n ω + (2/δ)*(Y^2 / Real.sqrt (population n)) := by
  have hH' := hb.1.trans (hb.2.trans hH)
  let t : ClockInterval H := ⟨hitTime S H b n ω,hitTime_mem S hH' b n ω⟩
  let u : ClockInterval H := ⟨b,hb.1,hb.2.trans hH⟩
  by_cases h : |t.val-b| < δ
  · have hmass : dist (r b) (r t) < δ := by
      rw [Real.dist_eq, abs_sub_comm]
      exact (r_lipschitz t.2.1 hb.1).trans_lt h
    have htime : dist t u < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      exact h
    apply le_add_of_le_of_nonneg _ (by positivity)
    rw [← Real.dist_eq]
    apply (dist_triangle _ (S.movingCutRecord n f ω t) _).trans
    exact add_le_add (S.dist_cutRecord_le_localMaximum W n hf bf ω t (r_mem hb.1)
      (r_mem t.2.1) (by positivity) (by
        rw [Real.sq_sqrt (by positivity),mul_div_cancel_right₀ _ (by positivity)]
        exact hmass)) (dist_le_timeModulus
        ⟨_,fun v => S.movingCutRecord_bound n hf bf ω v (r v)⟩ htime)
  · apply le_add_of_nonneg_of_le (hitModulus_nonneg S W hH' hf bf δ n ω)
    apply (abs_sub _ _).trans
    apply (add_le_add (hY.mark t _ (r_mem hb.1)) (hY.mark u _ (r_mem hb.1))).trans
    have hs : 0 < Real.sqrt (population n) := by unfold population; positivity
    have hy := (mul_le_mul_of_nonneg_left (le_of_not_gt h) hs.le).trans (hY.timing b hb)
    have hy' := mul_le_mul_of_nonneg_left hy (zero_le_one.trans hY.one)
    field_simp
    linarith

end ParticleReview.AdaptiveRule
