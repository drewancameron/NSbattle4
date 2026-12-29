module

public import ParticleAdaptiveHitCoordinates
public import ParticleAdaptiveMovingModulus

/-! # All integer moments for capped strict-level reports

The moment bound includes the cap itself. On a miss the live labels outside the
cut still contribute. Their exact proportion is one minus the strict historical
count in population units. This controls every bounded mark by the same count.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M) {H b : ℝ} {f : Point d → ℝ}

/-- No earlier deletion passes the strict cut, even when clearance failed. -/
theorem hit_record_eq_live_cut (H b : ℝ) (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    S.recordAt n ω (hitTime S H b n ω) (cutTest M (r b) f) =
      S.liveMean n ω (hit S H b n ω) (cutTest M (r b) f) := by
  have hN : 0 < population n := by unfold population; positivity
  have hz (j : ℕ) (hj : j ∈ Finset.range (hit S H b n ω)) :
      cutTest M (r b) f (S.deleted n ω (j+1)) = 0 := by
    have hm := ((lt_hit_iff S H b n ω j).mp (Finset.mem_range.mp hj)).2
    exact ite_eq_right (hm.trans_eq (S.mass_deleted_succ n ω j).symm).not_gt
  simp only [AdaptiveRule.recordAt, hitTime, completed_grid, mul_div_cancel₀ _ hN.ne',
    sub_self, ite_true, S.recordMean_eq_liveMean_add_deleted, Finset.sum_eq_zero hz,
    zero_div, add_zero]

theorem live_sub_hit_record_le (H b : ℝ) {C : ℝ} (bf : ∀ x, |f x| ≤ C)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    |S.liveMean n ω (hit S H b n ω) f -
      S.recordAt n ω (hitTime S H b n ω) (cutTest M (r b) f)| ≤
      C * (1-S.recordAt n ω (hitTime S H b n ω) (cutTest M (r b) (fun _ => 1))) := by
  have ho : S.liveMean n ω (hit S H b n ω) (fun _ => 1) = 1 := by
    simp [AdaptiveRule.liveMean,Label]; positivity
  have he (x : Point d) : |f x-cutTest M (r b) f x| ≤
      C*(1-cutTest M (r b) (fun _ => 1) x) := by
    by_cases h : M.mass x < r b <;> simp [cutTest,h,bf x]
  rw [hit_record_eq_live_cut,hit_record_eq_live_cut]
  conv_rhs => rhs; lhs; rw [← ho]
  unfold AdaptiveRule.liveMean
  rw [← sub_div,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+2),
    ← mul_div_assoc,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,Finset.mul_sum]
  exact div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => he _)) (by positivity)

private theorem hit_record_fluctuation (hb : b ∈ Icc 0 H)
    (hf : Measurable f) {C : ℝ} (bf : ∀ x, |f x| ≤ C)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    let s := Real.sqrt (population n)
    let T := hitTime S H b n ω
    let g := cutTest M (r b) f
    let Z := supError H (fun ω t => S.centeredRecord n ω t g) ω
    s * |S.recordAt n ω T g - fluidLiveMean M b f| ≤ Z + C * (s * |T-b|) := by
  intro s T g Z
  obtain ⟨hg,bg⟩ := movingCut_test_bound M hf bf (r b)
  have ht : T ∈ Icc 0 H := hitTime_mem S (hb.1.trans hb.2) b n ω
  have he : |fluidRecordMean M T g - fluidLiveMean M b f| ≤ C * |T-b| := by
    rw [← fluidRecordMean_cutTest]
    rcases le_total T b with h|h
    · rw [abs_sub_comm,abs_sub_comm T,abs_of_nonneg (sub_nonneg.mpr h)]
      exact abs_fluidRecordMean_time_sub_le M ht.1 h hg bg
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact abs_fluidRecordMean_time_sub_le M hb.1 h hg bg
  have hz : |S.centeredRecord n ω T g| ≤ Z :=
    le_ciSup (f := fun t : ClockInterval H => |S.centeredRecord n ω t g|)
      ⟨_,forall_mem_range.mpr fun t => S.movingCutRecord_bound n hf bf ω t (r b)⟩ ⟨T,ht⟩
  rw [AdaptiveRule.centeredRecord, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hz
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (fluidRecordMean M T g) _)
    (Real.sqrt_nonneg _)).trans
  rw [mul_add]
  exact add_le_add hz ((mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg _)).trans_eq (by ring))

private theorem hit_stat_bound {s p a t b L m C U Z W H : ℝ}
    (hs : 0 ≤ s) (hH : 0 ≤ H) (hC : 0 ≤ C) (hZ : 0 ≤ Z) (hU : 0 ≤ U)
    (ht : s * |t-b| ≤ W) (hp : |p| ≤ 1) (hm : |m| ≤ C)
    (hprob : s * |p-a| ≤ W + H)
    (hL : s * |L-m| ≤ Z+C*(U+2*W)) (i : Fin 4) :
    |s*((if i = 0 then t else if i = 1 then p else if i = 2 then L else p*L) -
      (if i = 0 then b else if i = 1 then a else if i = 2 then m else a*m))| ≤
        Z + (1+C)*(U+3*W+H) := by
  have hw := (mul_nonneg hs (abs_nonneg _)).trans ht
  have hc := mul_nonneg hC hw
  have hh := mul_nonneg hC hH
  have hu := mul_nonneg hC hU
  rw [abs_mul,abs_of_nonneg hs]
  split_ifs
  · linarith
  · linarith
  · linarith
  · rw [show p*L-a*m = p*(L-m)+m*(p-a) by ring]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hs).trans
    rw [abs_mul,abs_mul,mul_add]
    apply (add_le_add (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) hp) hs)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm (abs_nonneg _)) hs)).trans
    linarith only [hL,mul_le_mul_of_nonneg_left hprob hC,hw,hU,hH]

private def markSup (H b : ℝ) (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :=
  supError H (fun ω t => S.centeredRecord n ω t (cutTest M (r b) f)) ω

private def timeSup (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :=
  S.scaledCurrentCutoffSup n H ω / r H + 1

private theorem hit_bound_sup (hb : b ∈ Icc 0 H) (hf : Measurable f)
    {C : ℝ} (bf : ∀ x, |f x| ≤ C) (i : Fin 4) (n : ℕ) (ω : Noise M.toSamplerData n) :
    |Real.sqrt (population n) * (hitValue S H b f i n ω - hitCentre M b f i)| ≤
      markSup S H b f n ω + (1+C)*(markSup S H b (fun _ => 1) n ω + 3*timeSup S H n ω + H) := by
  let s := Real.sqrt (population n)
  let t := hitTime S H b n ω
  let p := (1 - 1/population n)^(hit S H b n ω)
  let W := timeSup S H n ω
  have hH := hb.1.trans hb.2
  have hN : 1 ≤ population n := by simp [population]; linarith
  have hs : 1 ≤ s := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hN
  have hs' := zero_lt_one.trans_le hs
  have ht : t ∈ Icc 0 H := hitTime_mem S hH b n ω
  have hw : s*|t-b| ≤ W := (hitTime_bound S hb n ω).trans
    (add_le_add le_rfl ((div_le_one hs').mpr hs))
  have hp : |p| ≤ 1 := by
    have hm := hitProduct_bounds n (hit S H b n ω)
    exact (abs_of_nonneg hm.1).trans_le hm.2
  have hC := (abs_nonneg _).trans (bf 0)
  have hu (g : Point d → ℝ) : 0 ≤ markSup S H b g n ω := Real.iSup_nonneg fun _ => abs_nonneg _
  refine hit_stat_bound hs'.le hH hC (hu f) (hu _) hw hp (abs_fluidLiveMean M hb.1 bf) ?_ ?_ i
  · apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (r t) _) hs'.le).trans
    rw [mul_add,add_comm]
    apply add_le_add ((mul_le_mul_of_nonneg_left (r_lipschitz ht.1 hb.1) hs'.le).trans hw)
    apply (mul_le_mul_of_nonneg_left (hitProduct_sub_r n _) hs'.le).trans
    change s*(t/population n) ≤ H
    have he : population n = s^2 := (Real.sq_sqrt (zero_le_one.trans hN)).symm
    rw [he,show s*(t/s^2) = t/s by field_simp]
    exact (div_le_self ht.1 hs).trans ht.2
  · have h1 := hit_record_fluctuation S hb measurable_const (fun _ => abs_one.le) n ω
    dsimp only at h1
    rw [fluidLiveMean_one M hb.1, abs_sub_comm,one_mul] at h1
    have h2 := hit_record_fluctuation S hb hf bf n ω
    let R := S.recordAt n ω t (cutTest M (r b) f)
    let R1 := S.recordAt n ω t (cutTest M (r b) (fun _ => 1))
    have hc : s*(C*(1-R1)) ≤ C*(markSup S H b (fun _ => 1) n ω + W) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hs'.le).trans
        (h1.trans (add_le_add le_rfl hw))) hC
    apply (mul_le_mul_of_nonneg_left (abs_sub_le _ R _) hs'.le).trans
    rw [mul_add]
    apply (add_le_add ((mul_le_mul_of_nonneg_left (live_sub_hit_record_le S H b bf n ω) hs'.le).trans hc)
      (h2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hw hC)))).trans_eq
    dsimp only [markSup,W]
    ring

/-- All positive integer moments, even if the threshold coincides with the cap.
A Gaussian approximation of the time at that boundary is not asserted. -/
theorem hit_moments_closed (κ : ℝ) {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hA : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
    (hb : b ∈ Icc 0 H) (hf : Measurable f)
    (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (i : Fin 4) (p : ℕ) (hp : 0 < p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      let X := fun ω => Real.sqrt (population n) * (hitValue S H b f i n ω - hitCentre M b f i)
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ K := by
  have hH := hb.1.trans hb.2
  have hinputs : ∃ _ : S.Envelope H, S.Selects (clippedFamily M hc hcC hH) H := by
    rcases hA with rfl | rfl
    · exact ⟨clippedEnvelope M hc hcC κ hH, clippedSelects M hc hcC κ hH⟩
    · exact ⟨oracleEnvelope M hc hcC κ hH, oracleSelects M hc hcC κ hH⟩
  obtain ⟨E,hsel⟩ := hinputs
  obtain ⟨D,hD⟩ := bf
  have hd := (abs_nonneg _).trans (hD 0)
  have hr : 0 < r H := Real.exp_pos _
  obtain ⟨K,hK,hrec⟩ := S.centeredRecord_sup_moment _ E hsel p hp hH
  obtain ⟨P,hP,hQ⟩ := S.scaledCurrentCutoff_moments_order _ E hsel p hp hH
  obtain ⟨hg,bg⟩ := movingCut_test_bound M hf hD (r b)
  obtain ⟨hg1,bg1⟩ := movingCut_test_bound M measurable_const (fun _ => abs_one.le) (r b)
  have hp' : (1:ENNReal) ≤ p := by exact_mod_cast hp
  refine ⟨K*D + (1+D)*(K*1 + 3*((r H)⁻¹*P+1) + H),by positivity,?_⟩
  intro n X
  let μ := runLaw M.toSamplerData n
  let Q := S.scaledCurrentCutoffSup n H
  let A : Noise M.toSamplerData n → ℝ := fun _ => 1
  let V : Noise M.toSamplerData n → ℝ := fun _ => H
  let W := (r H)⁻¹ • Q + A
  let Z := markSup S H b f n
  let U := markSup S H b (fun _ => 1) n
  let Y := Z + (1+D) • (U + (3:ℝ) • W + V)
  have hX : Measurable X := ((measurable_hitValue S H b hf i n).sub_const _).const_mul _
  have hdom (ω) : ‖X ω‖ ≤ Y ω := by
    have he : W ω = timeSup S H n ω := by
      simp only [W,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Q,A,timeSup]
      ring
    simp only [Y,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he]
    exact hit_bound_sup S hb hf hD i n ω
  have hq : MemLp Q p μ := (hQ n).1
  have ha : MemLp A p μ := memLp_const _
  have hv : MemLp V p μ := memLp_const _
  have hw : MemLp W p μ := (hq.const_smul _).add ha
  have hz : MemLp Z p μ := (hrec n hg bg).1
  have hu : MemLp U p μ := (hrec n hg1 bg1).1
  have hsum := hu.add (hw.const_smul (3:ℝ))
  have hY : MemLp Y p μ := hz.add ((hsum.add hv).const_smul _)
  refine ⟨hY.mono' hX.aestronglyMeasurable (ae_of_all _ hdom),
    (lpNorm_mono_real hY hdom).trans ?_⟩
  refine (lpNorm_add_le hz hp').trans (add_le_add (hrec n hg bg).2 ?_)
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by positivity : 0 ≤ 1+D)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (lpNorm_add_le hsum hp').trans (add_le_add ?_ ?_)
  · refine (lpNorm_add_le hu hp').trans (add_le_add (hrec n hg1 bg1).2 ?_)
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by norm_num : 0 ≤ (3:ℝ))]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (lpNorm_add_le (hq.const_smul _) hp').trans (add_le_add ?_ ?_)
    · rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by positivity : 0 ≤ (r H)⁻¹)]
      exact mul_le_mul_of_nonneg_left (hQ n).2.1 (by positivity)
    · simp [A,μ,hp.ne']
  · simp [V,μ,hp.ne',Real.norm_of_nonneg hH]

theorem hit_moments (κ : ℝ) {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hA : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
    (hb : 0 ≤ b) (hH : b < H) (hf : Measurable f)
    (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (i : Fin 4) (p : ℕ) (hp : 0 < p) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n,
      let X := fun ω => Real.sqrt (population n) * (hitValue S H b f i n ω - hitCentre M b f i)
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ K :=
  hit_moments_closed S κ hc hcC hA ⟨hb,hH.le⟩ hf bf i p hp

end ParticleReview.AdaptiveRule
