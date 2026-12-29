module

public import ParticleLiveRegularity
public import LocalLiveTrimLimit

/-! # Uniform expansion of the physical live fluctuation (G5.36–39) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d m l : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- The physical cut at mass one includes every initial particle. -/
theorem fluctuation_live_sub_correctedCut_zero (F : RefreshTests M S.moves m l)
    (n : ℕ) (ω : Noise M.toSamplerData n) (i : Fin l) :
    S.fluctuation F n ω 0 (.live i) - S.correctedCut F n ω 0 i = 0 := by
  simp [correctedCut, fluctuation, observation, centre, recordAt, recordMean, completed, r,
    cutTest, M.mass_lt_one, liveMean]

private theorem live_record_smul (n : ℕ) (ω : Noise M.toSamplerData n)
    (t c : ℝ) (f : Point d → ℝ) :
    S.centeredRecord n ω t (c • f) = c * S.centeredRecord n ω t f :=
  S.centeredRecord_mul n ω t f c

private theorem normalized_cut_change {G : Fin 2 → Point d → ℝ}
    (hG : ∀ i, Measurable (G i)) (bG : ∀ i x, |G i x| ≤ 1)
    (n : ℕ) (ω : Noise M.toSamplerData n) {H s : ℝ} (hs : s ∈ Icc 0 H) (i : Fin 2) :
    let N := population n
    let u := (completed n s : ℝ) / N
    let q := S.currentMass n ω (completed n s)
    |S.centeredRecord n ω u (cutTest M q (G i)) -
      S.centeredRecord n ω s (cutTest M (r s) (G i))| ≤
      S.wordRecordModulus G 1 n H (S.cutoffLocalizationRadius n H ω) ω + 2/sqrt N := by
  intro N u q
  have hN : 0 < N := by unfold N population; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have hus : u ≤ s := (div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le hs.1))
  have hmesh : s-u ≤ 1/N := by
    unfold u
    rw [sub_div' hN.ne', div_le_div_iff_of_pos_right hN, mul_comm s]
    exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
  let a : Icc (0:ℝ) 1 := ⟨q,S.currentMass_bounds n ω _⟩
  let b : Icc (0:ℝ) 1 := ⟨r s,(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hs.1)⟩
  let z : WordDifferenceIndex 2 1 0 (S.cutoffLocalizationRadius n H ω) :=
    ⟨i,[],[(false,a,b)],by simp,by simp,by
      simpa [a,b,q] using S.abs_currentMass_sub_r_lt_cutoffLocalizationRadius n ω hs⟩
  have hm (v) : Measurable (cutTest M v (G i)) :=
    (hG i).indicator (measurableSet_lt M.measurable_mass measurable_const)
  have hb (v x) : |cutTest M v (G i) x| ≤ 1 := by
    unfold cutTest
    split
    · exact bG i x
    · norm_num
  have hspace : |S.centeredRecord n ω u (cutTest M q (G i)) -
      S.centeredRecord n ω u (cutTest M (r s) (G i))| ≤
      S.wordRecordModulus G 1 n H (S.cutoffLocalizationRadius n H ω) ω := by
    rw [← S.centeredRecord_sub_bounded n ω hu (hm _) (hm _) (hb _) (hb _)]
    exact S.le_wordRecordModulus hG bG (ω := ω) (show u ∈ Icc 0 H from ⟨hu,hus.trans hs.2⟩) z
  have htime : |S.centeredRecord n ω u (cutTest M (r s) (G i)) -
      S.centeredRecord n ω s (cutTest M (r s) (G i))| ≤ 2/sqrt N := by
    rw [abs_sub_comm,centeredRecord,centeredRecord,← mul_sub,abs_mul,abs_of_pos (sqrt_pos.mpr hN),
      sub_sub_sub_comm]
    apply (mul_le_mul_of_nonneg_left (abs_sub ..) (sqrt_nonneg _)).trans
    rw [mul_add,show 2/sqrt N = 1/sqrt N + 1/sqrt N by ring]
    have h := grid_to_time N u s 1 hN zero_le_one hmesh
    exact add_le_add ((mul_le_mul_of_nonneg_left (S.abs_recordAt_sub_le n ω hu hus (hb _))
      (sqrt_nonneg _)).trans h) ((mul_le_mul_of_nonneg_left
        (abs_fluidRecordMean_time_sub_le M hu hus (hm _) (hb _)) (sqrt_nonneg _)).trans h)
  exact (abs_sub_le _ _ _).trans (add_le_add hspace htime)

private theorem cell_shell_comparison (F : RefreshTests M S.moves m l) (i : Fin l)
    {K : ℝ} (hK : 0 < K) (hb : ∀ x, |F.base i x| ≤ K)
    {G : Fin 2 → Point d → ℝ} (hG : ∀ j, Measurable (G j)) (bG : ∀ j x, |G j x| ≤ 1)
    (hf : F.base i = K • G 0) (hone : G 1 = fun _ => 1)
    (n : ℕ) (ω : Noise M.toSamplerData n) {H s : ℝ} (hs : s ∈ Ioc 0 H) :
    let u := (completed n s:ℝ)/population n
    let q := S.currentMass n ω (completed n s)
    let c := tau M (r s) (F.base i)
    |(S.fluctuation F n ω s (.live i) - S.correctedCut F n ω s i) -
      gridTraceResidual M n u q c (F.base i)| ≤
      (2*K) * (S.wordRecordModulus G 1 n H (S.cutoffLocalizationRadius n H ω) ω +
        S.gridTrimEnvelope n H ω + 3/sqrt (population n)) := by
  intro u q c
  let N := population n
  let f := F.base i
  let k := completed n s
  let X := fun t a j => S.centeredRecord n ω t (cutTest M a (G j))
  let W := S.wordRecordModulus G 1 n H (S.cutoffLocalizationRadius n H ω) ω
  have hN : 0 < N := by unfold N population; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have hus : u ≤ s := (div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le hs.1.le))
  have hk : k ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2 hN.le)
  have hmesh : s-u ≤ 1/N := by
    unfold u
    rw [sub_div' hN.ne', div_le_div_iff_of_pos_right hN, mul_comm s]
    exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
  have hc : |c| ≤ K := trace_bound M hs.1 hb
  have hmf := (F.continuous_base i).measurable
  have htest (a : ℝ) : cutTest M a f = K • cutTest M a (G 0) := by
    funext x
    dsimp only [f]
    rw [hf]
    by_cases h : M.mass x < a <;> simp [cutTest,h]
  have hcut1 (a x) : |cutTest M a (G 1) x| ≤ 1 := by
    unfold cutTest
    split
    · exact bG 1 x
    · norm_num
  have hshift : S.centeredRecord n ω u (cutTest M q (fun x => f x - c)) =
      K * X u q 0 - c * X u q 1 := by
    have he : cutTest M q (fun x => f x - c) = fun x =>
        cutTest M q f x - (c • cutTest M q (G 1)) x := by
      funext x
      by_cases h : M.mass x < q <;> simp [cutTest,h,hone]
    have hm : MeasurableSet {x | M.mass x < q} := measurableSet_lt M.measurable_mass measurable_const
    have hm' : Measurable (c • cutTest M q (G 1)) := ((hG 1).indicator hm).const_mul c
    have hbf x : |cutTest M q f x| ≤ K := by
      unfold cutTest
      split
      · exact hb x
      · simpa using hK.le
    have hb1 x : |(c • cutTest M q (G 1)) x| ≤ |c| := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hcut1 _ _)
    have hmq : Measurable (cutTest M q f) := hmf.indicator hm
    rw [he, S.centeredRecord_sub_bounded n ω hu hmq hm' hbf hb1,
      htest,live_record_smul,live_record_smul]
  have hcut : S.fluctuation F n ω s (.cut i) = K * X s (r s) 0 := by
    change sqrt N * (S.recordAt n ω s (cutTest M (r s) f) - fluidLiveMean M s f) = _
    rw [← fluidRecordMean_cutTest]
    change S.centeredRecord n ω s (cutTest M (r s) f) = _
    rw [htest,live_record_smul]
  have hunit : S.fluctuation F n ω s (.cut F.oneIndex) = X s (r s) 1 := by
    simp [fluctuation,observation,centre,X,centeredRecord,F.one_eq,hone,fluidRecordMean_cutTest]
  have hgrid := S.grid_shifted_liveMean_exact n ω k (f := f) hmf hb c rfl
  change sqrt N * (S.liveMean n ω k f - fluidLiveMean M u f) =
    S.centeredRecord n ω u (cutTest M q (fun x => f x - c)) + _ + _ at hgrid
  rw [hshift] at hgrid
  have he : (S.fluctuation F n ω s (.live i) - S.correctedCut F n ω s i) -
      gridTraceResidual M n u q c f =
      (K*(X u q 0 - X s (r s) 0) - c*(X u q 1 - X s (r s) 1)) +
      S.gridTrimRemainder n ω k (fun x => f x-c) + sqrt N*(fluidLiveMean M u f-fluidLiveMean M s f) := by
    simp only [correctedCut,hs.1.ne',ite_false,hcut,hunit]
    change (sqrt N * (S.liveMean n ω k f - fluidLiveMean M s f) -
      (K*X s (r s) 0 - c*X s (r s) 1)) - _ = _
    linear_combination hgrid
  have hd j : |X u q j - X s (r s) j| ≤ W + 2/sqrt N :=
    S.normalized_cut_change hG bG n ω (Ioc_subset_Icc_self hs) j
  have hpair : |K*(X u q 0 - X s (r s) 0) - c*(X u q 1 - X s (r s) 1)| ≤
      2*K*(W+2/sqrt N) := by
    apply (abs_sub ..).trans
    simp only [abs_mul,abs_of_pos hK]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hd 0) hK.le)
      (mul_le_mul hc (hd 1) (abs_nonneg _) hK.le)).trans_eq (by ring)
  have hsum (x) : |f x-c| ≤ 2*K := by
    rw [two_mul]
    exact (abs_sub ..).trans (add_le_add (hb x) hc)
  have hfluid : |sqrt N*(fluidLiveMean M u f - fluidLiveMean M s f)| ≤ 2*K/sqrt N := by
    rw [abs_mul,abs_of_pos (sqrt_pos.mpr hN)]
    exact (mul_le_mul_of_nonneg_left (abs_fluidLiveMean_time_sub_le M hu hus hmf hb)
      (sqrt_nonneg _)).trans (grid_to_time N u s _ hN (by positivity) hmesh)
  rw [he]
  exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add hpair
    (S.abs_gridTrimRemainder_le n ω hk (hs.1.trans_le hs.2).le hsum))) hfluid).trans_eq (by
      dsimp only [W,N]
      ring))

/-- G5.38–39 on the original rows. One normalized pair of deterministic leaves
controls all strictly positive observation times, including the terminal time. -/
theorem liveCompanion_shell_comparison (hrev : S.Reversible) (F : RefreshTests M S.moves m l) (i : Fin l)
    {H : ℝ} (hH : 0 ≤ H) :
    ∃ B : (n : ℕ) → Noise M.toSamplerData n → ℝ,
      (∀ n ω, 0 ≤ B n ω) ∧ (∀ n, MemLp (B n) 2 (runLaw M.toSamplerData n)) ∧
      Tendsto (fun n => lpNorm (B n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
      ∀ n ω s, s ∈ Ioc 0 H →
        |(S.fluctuation F n ω s (.live i) - S.correctedCut F n ω s i) -
          gridTraceResidual M n ((completed n s:ℝ)/population n)
            (S.currentMass n ω (completed n s)) (tau M (r s) (F.base i)) (F.base i)| ≤ B n ω := by
  obtain ⟨C,hC⟩ := F.bounded_base i
  let K := max 1 C
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hb (x) : |F.base i x| ≤ K := (hC x).trans (le_max_right ..)
  let G := fun (j : Fin 2) (x : Point d) => if j=0 then F.base i x/K else 1
  have hG (j) : Measurable (G j) := by
    by_cases h : j=0 <;> simp only [G,h,ite_true,ite_false]
    · exact (F.continuous_base i).measurable.div_const _
    · exact measurable_const
  have bG (j x) : |G j x| ≤ 1 := by
    unfold G
    split
    · rw [abs_div,abs_of_pos hK,div_le_one hK]; exact hb _
    · exact abs_one.le
  have hf : F.base i = K • G 0 := by
    funext x
    simp [G, mul_div_cancel₀, hK.ne']
  have hone : G 1 = fun _ => 1 := by simp [G]
  let W n := fun ω => S.wordRecordModulus G 1 n H (S.cutoffLocalizationRadius n H ω) ω
  let E n := S.gridTrimEnvelope n H
  let D (n : ℕ) := 3/sqrt (population n)
  let μ := runLaw M.toSamplerData
  have hw (n) : MemLp (W n) 2 (μ n) := S.adaptive_wordRecordModulus_memLp hG bG 1 n hH
  have hlw := S.adaptive_wordRecordModulus_tendsto hrev hG bG 1 hH
  obtain ⟨he,hle⟩ := S.gridTrimEnvelope_moments hrev 2 (by decide) hH
  norm_num only [Nat.cast_ofNat] at he hle
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hld : Tendsto D atTop (𝓝 0) := Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) _
  let A n := (2*K) • (W n + E n + fun _ => D n)
  refine ⟨A, ?_, fun n => (((hw n).add (he n)).add (memLp_const _)).const_smul _, ?_,
    fun n ω _ hs => S.cell_shell_comparison F i hK hb hG bG hf hone n ω hs⟩
  · intro n ω
    have hw0 : 0 ≤ W n ω := Real.iSup_nonneg fun t : ClockInterval H =>
      (S.wordDifferenceRecord_bounds hG bG 1 0 _ n ω t.2).1
    have he0 : 0 ≤ E n ω := by
      unfold E gridTrimEnvelope
      have := S.historicalAtomMaximum_nonneg n ⌈population n*H⌉₊ ω
      positivity
    change 0 ≤ (2*K)*(W n ω + E n ω + D n)
    unfold D
    positivity
  · have hlim := ((hlw.add hle).add hld).const_mul (2*K)
    simp only [add_zero,mul_zero] at hlim
    apply squeeze_zero (fun _ => lpNorm_nonneg) _ hlim
    intro n
    change lpNorm ((2*K) • (W n + E n + fun _ => D n)) 2 (μ n) ≤ _
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (show 0 ≤ 2*K by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (lpNorm_add_le ((hw n).add (he n)) (by norm_num)).trans
    refine add_le_add (lpNorm_add_le (hw n) (by norm_num)) ?_
    simp [D,Real.norm_of_nonneg (show 0 ≤ 3/sqrt (population n) by positivity)]

end NestedSampling.RefreshSchedule
