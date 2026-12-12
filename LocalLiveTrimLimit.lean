module

public import LocalPhysicalDriftLimit

/-! # Live trim comparison at fixed positive times and under integration (G4.52–56) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling
variable {d m : ℕ}

/-- G4.52 with the physical trace subtracted inside the strict test.
At time zero the original initial cloud is compared with itself. -/
def liveTrimResidual (M : Model d) (n : ℕ) (f : Point d → ℝ) (s : ℝ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  if s = 0 then 0 else
    sqrt (population n) * (liveMean M.toSamplerData n ω (completed n s) f - fluidLiveMean M s f) -
      centeredRecord M n ω s (cutTest M (r s) (fun x => f x - tau M (r s) f))

theorem liveTrimResidual_eq (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {s : ℝ} (hs : 0 < s) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    liveTrimResidual M n f s ω =
      sqrt (population n) * (liveMean M.toSamplerData n ω (completed n s) f - fluidLiveMean M s f) -
      centeredRecord M n ω s (cutTest M (r s) f) +
      tau M (r s) f * centeredRecord M n ω s (cutTest M (r s) (fun _ => 1)) := by
  let c := tau M (r s) f
  let C := cutTest M (r s)
  have hm : MeasurableSet {x | M.mass x < r s} := measurableSet_lt M.measurable_mass measurable_const
  have h₁ : Measurable (C f) := hf.indicator hm
  have h₂ : Measurable (c • C (fun _ => 1)) :=
    (Measurable.indicator (measurable_const (a := (1:ℝ))) hm).const_mul _
  have b₁ (x) : |C f x| ≤ B := by
    have hB := (abs_nonneg _).trans (hb x)
    by_cases h : M.mass x < r s <;> simp [C,cutTest,h,hb,hB]
  have b₂ (x) : |(c • C (fun _ => 1)) x| ≤ |c| := by
    by_cases h : M.mass x < r s <;> simp [C,cutTest,h]
  have he : C (fun x => f x - c) = fun x => C f x - (c • C (fun _ => 1)) x := by
    funext x
    by_cases h : M.mass x < r s <;> simp [C,cutTest,h]
  rw [liveTrimResidual,ite_eq_right hs.ne']
  change _ - centeredRecord M n ω s (C (fun x => f x - c)) = _
  rw [he,centeredRecord_sub_bounded M n ω hs.le h₁ h₂ b₁ b₂,
    centeredRecord_smul,sub_sub_eq_add_sub,add_sub_right_comm]

private theorem trim_shifted_pair (M : Model d) {f : Point d → ℝ}
    {B c : ℝ} (_hb : ∀ x, |f x| ≤ B) (hc : |c| ≤ B)
    (a b : Icc (0:ℝ) 1) {δ : ℝ} (hd : |a.val-b.val| < δ) :
    ∃ z : WordDifferenceIndex 1 1 0 δ,
      (fun x => cutTest M a (fun y => f y - c) x -
        cutTest M b (fun y => f y - c) x) =
        (2*B+1) • wordDifferenceTest M (shiftedLeaf f c (2*B+1)) z := by
  let K := 2*B+1
  let G := shiftedLeaf f c K
  have hK : 0 < K := by unfold K; linarith [(abs_nonneg c).trans hc]
  have he : (fun x => f x - c) = K • G 0 := by
    funext x
    change f x - c = K * ((f x - c)/K)
    field_simp
  refine ⟨⟨0,[],[(false,a,b)],by simp,by simp,by simpa using hd⟩, ?_⟩
  change (fun x => wordTest M (fun y => f y - c) [.cut a] x -
    wordTest M (fun y => f y - c) [.cut b] x) = _
  rw [he,wordOp_smul,wordOp_smul]
  funext x
  change K * wordTest M (G 0) [.cut a] x - K * wordTest M (G 0) [.cut b] x =
    K * (wordTest M (G 0) [.cut a] x - wordTest M (G 0) [.cut b] x)
  ring

private theorem trim_cell_bound (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H s : ℝ} (hs : s ∈ Ioc 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    let N := population n
    let k := completed n s
    let u := (k:ℝ)/N
    let q := currentMass M n ω k
    let c := tau M (r s) f
    let g := fun a => cutTest M a (fun x => f x - c)
    |liveTrimResidual M n f s ω| ≤
      |centeredRecord M n ω u (fun x => g q x - g (r s) x)| +
        |gridTraceResidual M n u q c f| + (2*B)*gridTrimEnvelope M n H ω + 8*B/sqrt N := by
  intro N k u q c g
  have hN : 0 < N := by unfold N population; positivity
  have hB := (abs_nonneg _).trans (hb 0)
  have hH := (hs.1.trans_le hs.2).le
  have hu : 0 ≤ u := by unfold u; positivity
  have hus : u ≤ s := (div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le hs.1.le))
  have hk : k ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2 hN.le)
  have hmesh : s-u ≤ 1/N := by
    unfold u
    rw [sub_div' hN.ne', div_le_div_iff_of_pos_right hN, mul_comm s]
    exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
  have hc : |c| ≤ B := trace_bound M hs.1 hb
  have hg (a) : Measurable (g a) :=
    (hf.sub_const c).indicator
      (measurableSet_lt M.measurable_mass measurable_const)
  have bp (x) : |f x - c| ≤ 2*B := by
    rw [two_mul]
    exact (abs_sub ..).trans (add_le_add (hb x) hc)
  have bg (a x) : |g a x| ≤ 2*B := by
    by_cases h : M.mass x < a
    · simpa [g,cutTest,h] using bp x
    · simp [g,cutTest,h,hB]
  have h₁ : |sqrt N * (fluidLiveMean M u f - fluidLiveMean M s f)| ≤ 2*B/sqrt N := by
    rw [abs_mul,abs_of_pos (sqrt_pos.mpr hN)]
    exact (mul_le_mul_of_nonneg_left (abs_fluidLiveMean_time_sub_le M hu hus hf hb)
      (sqrt_nonneg _)).trans (grid_to_time N u s _ hN (by positivity) hmesh)
  have h₂ : |centeredRecord M n ω u (g (r s)) - centeredRecord M n ω s (g (r s))| ≤
      2 * (2*B/sqrt N) := by
    rw [abs_sub_comm,centeredRecord,centeredRecord,← mul_sub,abs_mul,abs_of_pos (sqrt_pos.mpr hN),
      sub_sub_sub_comm]
    apply (mul_le_mul_of_nonneg_left (abs_sub ..) (sqrt_nonneg _)).trans
    rw [mul_add,two_mul (2*B/sqrt N)]
    have h := grid_to_time N u s (2*B) hN (by positivity) hmesh
    exact add_le_add ((mul_le_mul_of_nonneg_left (abs_recordAt_sub_le M n ω hu hus (bg _))
      (sqrt_nonneg _)).trans h) ((mul_le_mul_of_nonneg_left
        (abs_fluidRecordMean_time_sub_le M hu hus (hg _) (bg _)) (sqrt_nonneg _)).trans h)
  have he : sqrt N * (liveMean M.toSamplerData n ω k f - fluidLiveMean M u f) -
      centeredRecord M n ω u (g (r s)) =
      (centeredRecord M n ω u (g q) - centeredRecord M n ω u (g (r s))) +
        gridTraceResidual M n u q c f + gridTrimRemainder M n ω k (fun x => f x - c) := by
    have h := grid_shifted_liveMean_exact M n ω k (f := f) hf hb c rfl
    dsimp only at h
    unfold N u q g
    linear_combination h
  have h₃ : |sqrt N * (liveMean M.toSamplerData n ω k f - liveMean M.toSamplerData n ω k f)| ≤
      2*B/sqrt N := by rw [sub_self,mul_zero,abs_zero]; positivity
  have h₄ := abs_gridTrimRemainder_le M n ω hk hH bp
  rw [mul_comm] at h₄
  rw [liveTrimResidual,ite_eq_right hs.1.ne',
    centeredRecord_sub_bounded M n ω hu (hg q) (hg _) (bg q) (bg _),
    show 8*B/sqrt N = 4*(2*B/sqrt N) by ring]
  exact cell_comparison he h₃ h₁ h₂ h₄ le_rfl

private theorem trim_local_comparison (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H s : ℝ} (hs : s ∈ Ioc 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    let u := (completed n s:ℝ)/population n
    let q := currentMass M n ω (completed n s)
    let c := tau M (r s) f
    let K := 2*B+1
    |liveTrimResidual M n f s ω| ≤
      K * wordRecordModulus M (shiftedLeaf f c K) 1 n H (cutoffLocalizationRadius M n H ω) ω +
      |gridTraceResidual M n u q c f| + (2*B)*gridTrimEnvelope M n H ω + 8*B/sqrt (population n) := by
  intro u q c K
  have hN : 0 < population n := by unfold population; positivity
  have hB := (abs_nonneg _).trans (hb 0)
  have hK : 0 ≤ K := by unfold K; positivity
  have hu : u ∈ Icc 0 H :=
    ⟨by unfold u; positivity, ((div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le hs.1.le))).trans hs.2⟩
  have hc : |c| ≤ B := trace_bound M hs.1 hb
  obtain ⟨hm,hh⟩ := shiftedLeaf_properties hf hb hc
  let a : Icc (0:ℝ) 1 := ⟨q,currentMass_bounds M n ω _⟩
  let b : Icc (0:ℝ) 1 := ⟨r s,(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le)⟩
  obtain ⟨z,hz⟩ := trim_shifted_pair M hb hc a b
    (abs_currentMass_sub_r_lt_cutoffLocalizationRadius M n ω (Ioc_subset_Icc_self hs))
  refine (trim_cell_bound M n ω hs hf hb).trans ?_
  refine add_le_add (add_le_add (add_le_add ?_ le_rfl) le_rfl) le_rfl
  change |centeredRecord M n ω u (fun x => cutTest M a (fun y => f y - c) x -
    cutTest M b (fun y => f y - c) x)| ≤ _
  rw [hz,centeredRecord_smul,abs_mul,abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_left (le_wordRecordModulus M hm hh (ω := ω) hu z) hK

/-- The fixed-time form of G4.53 for every bounded Borel test at an interior
continuity point of its physical trace. G4.34 permits the single normalized
leaf (f - τ_{r s} f)/(2B+1), which is deterministic for fixed s. -/
theorem liveTrimResidual_tendsto_of_continuousAt_tau (M : Model d)
    {H s : ℝ} (hs : s ∈ Ioo 0 H) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (hc : ContinuousAt (fun a : ℝ => tau M a f) (r s)) :
    Tendsto (fun n => lpNorm (liveTrimResidual M n f s) 2 (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  let K := 2*B+1
  have hH := (hs.1.trans hs.2).le
  have hB := (abs_nonneg _).trans (hb 0)
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨hF,bF⟩ := shiftedLeaf_properties hf hb (trace_bound M hs.1 hb)
  have ha := adaptive_wordRecordModulus_tendsto M hF bF 1 hH
  have ht := tendsto_lpNorm_gridTraceResidual M hs hf hb hc
  obtain ⟨hm,he⟩ := gridTrimEnvelope_moments M 2 (by decide) hH
  norm_num only [Nat.cast_ofNat] at hm he
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n => 8*B/sqrt (population n)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) _
  have h := (((ha.const_mul K).add ht).add (he.const_mul (2*B))).add hd
  simp only [mul_zero,add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => lpNorm_nonneg) (fun n => norm_comparison _
      (adaptive_wordRecordModulus_memLp M hF bF 1 n hH)
      (memLp_gridTraceResidual M n hs hf hb) (hm n) hK (by positivity) (by positivity)
      (fun ω => trim_local_comparison M n ω ⟨hs.1,hs.2.le⟩ hf hb))

/-- The physical live trim is jointly Borel on the open time interval and
bounded for each fixed row, including tests with jumps on cut shells. -/
theorem liveTrimResidual_regular (M : Model d) (n : ℕ) (H : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Measurable (fun p : Ioo (0:ℝ) H × Noise M.toSamplerData n => liveTrimResidual M n f p.1 p.2) ∧
    ∃ C : ℝ, ∀ s ∈ Ioo 0 H, ∀ ω, |liveTrimResidual M n f s ω| ≤ C := by
  let U := Ioo (0:ℝ) H
  let Ω := Noise M.toSamplerData n
  obtain ⟨x,hx⟩ := M.minimum_zero
  have ht : Measurable (fun p : U × Ω => (p.1:ℝ)) := measurable_subtype_coe.comp measurable_fst
  have hr : Measurable (fun p : U × Ω => r (p.1:ℝ)) := Real.measurable_exp.comp ht.neg
  let a (p : U × Ω) : Ioo (0:ℝ) 1 := ⟨r p.1,exp_pos _,exp_lt_one_iff.mpr (neg_lt_zero.mpr p.1.2.1)⟩
  have hc : Measurable (fun p : U × Ω => tau M (r p.1) f) := by
    change Measurable (fun p => tau M (a p) f)
    simp_rw [M.tau_eq_massAngularTrace hx]
    exact M.measurable_massAngularTrace hx (a := a) hr.subtype_mk (f := fun _ => f)
      (hf.comp measurable_snd)
  have hcut : Measurable (fun q : (U × Ω) × Point d => cutTest M (r q.1.1) f q.2) :=
    Measurable.ite (measurableSet_lt (M.measurable_mass.comp measurable_snd) (hr.comp measurable_fst))
      (hf.comp measurable_snd) measurable_const
  have hfluid : Measurable (fun p : U × Ω => fluidLiveMean M p.1 f) :=
    hcut.stronglyMeasurable.integral_prod_right'.measurable.div hr
  have hΞ := measurable_centeredRecord_param M n (ω := fun p : U × Ω => p.2) measurable_snd ht
    (f := fun p => cutTest M (r p.1) (fun x => f x - tau M (r p.1) f))
    (Measurable.ite (measurableSet_lt (M.measurable_mass.comp measurable_snd) (hr.comp measurable_fst))
      ((hf.comp measurable_snd).sub (hc.comp measurable_fst)) measurable_const)
  have hj : Measurable (fun p : U × Ω => completed n p.1) := (measurable_const.mul ht).nat_floor
  have hL : Measurable (fun q : Ω × ℕ => liveMean M.toSamplerData n q.1 q.2 f) :=
    measurable_from_prod_countable_left (fun k => measurable_liveMean _ n k hf)
  refine ⟨?_,sqrt (population n) * (B+B) + 2*sqrt (population n)*(1+H)*(2*B),?_⟩
  · have he (p : U × Ω) : (p.1:ℝ) ≠ 0 := p.1.2.1.ne'
    simp only [liveTrimResidual,he,ite_false]
    exact (((hL.comp (measurable_snd.prodMk hj)).sub hfluid).const_mul _).sub hΞ
  · intro s hs ω
    have hB := (abs_nonneg _).trans (hb 0)
    have hL' : |liveMean M.toSamplerData n ω (completed n s) f| ≤ B := by
      rw [liveMean,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+2),div_le_iff₀ (by positivity)]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun _ _ => hb _)).trans_eq
        (by simp [Label,mul_comm]))
    have hC : ∀ x, |cutTest M (r s) (fun y => f y - tau M (r s) f) x| ≤ 2*B := by
      intro y
      by_cases h : M.mass y < r s
      · rw [cutTest,ite_eq_left h,two_mul]
        exact (abs_sub ..).trans (add_le_add (hb y) (trace_bound M hs.1 hb))
      · simp [cutTest,h,hB]
    rw [liveTrimResidual,ite_eq_right hs.1.ne']
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    apply add_le_add (mul_le_mul_of_nonneg_left ((abs_sub ..).trans
      (add_le_add hL' (abs_fluidMean_borel_le M hs.1.le hb))) (sqrt_nonneg _))
    exact (abs_centeredRecord_le M n ω hs.1.le ((hf.sub_const _).indicator
      (measurableSet_lt M.measurable_mass measurable_const)) hC).trans (by gcongr; exact hs.2.le)

/-- G4.55 at the second-moment scale. The orbit bound works simultaneously
for all deterministic normalized leaves, hence also for the leaf shifted by
the deterministic trace at each observation time. -/
theorem liveTrimResidual_uniform_lpNorm (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    ∃ C : ℝ, ∀ n, ∀ s ∈ Ioo 0 H,
      lpNorm (liveTrimResidual M n f s) 2 (runLaw M.toSamplerData n) ≤ C := by
  let K := 2*B+1
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let D := exp H * (2*B)
  have hB := (abs_nonneg _).trans (hb 0)
  have hK : 0 ≤ K := by unfold K; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  obtain ⟨W,_,hW⟩ := wordOrbitRecord_uniform_order_all (m := 1) M 2 (by decide) hH
  obtain ⟨P,_,hQ⟩ := scaledCurrentCutoff_moments_order M 2 (by decide) hH
  obtain ⟨hm,he⟩ := gridTrimEnvelope_moments M 2 (by decide) hH
  norm_num only [Nat.cast_ofNat] at hm he hW hQ
  obtain ⟨E,hE⟩ := he.bddAbove_range
  refine ⟨(2*K)*(W*((1:ℝ)+1)^2) + D*P + (2*B)*E + 8*B, ?_⟩
  intro n s hs
  let F := shiftedLeaf f (tau M (r s) f) K
  let X := fun ω => ⨆ t : ClockInterval H, wordOrbitRecord M F 1 n ω t
  let Q := scaledCurrentCutoffGrid M n H
  have hN : 1 ≤ sqrt (population n) := by
    rw [Real.one_le_sqrt]
    unfold population
    linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨hF,bF⟩ := shiftedLeaf_properties hf hb (trace_bound M hs.1 hb)
  obtain ⟨hx,hxn⟩ := hW F hF bF 1 n
  have hbound (ω) : |liveTrimResidual M n f s ω| ≤
      (2*K)*X ω + |(D • Q) ω| + (2*B)*gridTrimEnvelope M n H ω + 8*B := by
    apply (trim_local_comparison M n ω ⟨hs.1,hs.2.le⟩ hf hb).trans
    refine add_le_add (add_le_add (add_le_add ?_ ?_) le_rfl)
      (div_le_self (by positivity) hN)
    · rw [mul_comm 2 K,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hK
      apply ciSup_le
      intro t
      exact (wordDifferenceRecord_le_twice_orbit M hF bF 1 _ n ω t.2.1).trans
        (mul_le_mul_of_nonneg_left (le_ciSup
          (f := fun v : ClockInterval H => wordOrbitRecord M F 1 n ω v)
          ⟨_,forall_mem_range.mpr fun v => (wordOrbitRecord_bounds M hF bF 1 n ω v.2).2⟩ t)
          (by norm_num))
    · exact (abs_gridTraceResidual_global M n ω hs hf hb).trans (le_abs_self _)
  apply (norm_comparison _ hx ((hQ n).2.2.1.const_smul D) (hm n) (by positivity)
    (by positivity) (by positivity) hbound).trans
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hD]
  simp only [Nat.cast_one] at hxn
  exact add_le_add_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hxn (by positivity))
    (mul_le_mul_of_nonneg_left (hQ n).2.2.2 hD)) (mul_le_mul_of_nonneg_left
      (hE (mem_range_self n)) (by positivity))) _

/-- G4.56. Integrate the fixed-time L² norms first, then use Minkowski for
the supremum over upper integration limits. All events use the original row. -/
theorem integrated_liveTrimResidual_tendsto (M : Model d) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (hc : ∀ᵐ s ∂volume.restrict (Ioo 0 H), ContinuousAt (fun a : ℝ => tau M a f) (r s)) :
    Tendsto (fun n => ∫ s in Ioo 0 H, lpNorm (liveTrimResidual M n f s) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
    Tendsto (fun n => lpNorm (supError H (fun ω t => ∫ s in 0..t, liveTrimResidual M n f s ω))
      2 (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  let S := Ioo (0:ℝ) H
  let F (n : ℕ) (s : ℝ) := lpNorm (liveTrimResidual M n f s) 2 (runLaw M.toSamplerData n)
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr (by simp [S])
  obtain ⟨C,hC⟩ := liveTrimResidual_uniform_lpNorm M hH hf hb
  have hi : Tendsto (fun n => ∫ s in S, F n s) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := volume.restrict S)
      (F := F) (f := fun _ => (0:ℝ)) (fun _ => C) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
    · simpa using h
    · obtain ⟨hm,b,hb'⟩ := liveTrimResidual_regular M n H hf hb
      exact (integrableOn_lpNorm_two_section volume (runLaw M.toSamplerData n) measurableSet_Ioo
        (by simp) _ hm hb').aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) (s := S) measurableSet_Ioo] with s hs
      exact (Real.norm_of_nonneg lpNorm_nonneg).trans_le (hC n s hs)
    · filter_upwards [ae_restrict_mem (μ := volume) (s := S) measurableSet_Ioo,hc] with s hs hc'
      exact liveTrimResidual_tendsto_of_continuousAt_tau M hs hf hb hc'
  refine ⟨hi,squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) hi⟩
  obtain ⟨hm,b,hb'⟩ := liveTrimResidual_regular M n H hf hb
  exact (lpNorm_supError_primitive_le (runLaw M.toSamplerData n) hH (liveTrimResidual M n f) hm hb').2

/-- Every fixed finite linear combination of physical words has the two
integrated trim limits, with its own finite exceptional set of times. -/
theorem integrated_liveTrimResidual_of_mem_physicalWordSpan (M : Model d)
    {F : Fin m → Point d → ℝ} (hF : ∀ i, Continuous (F i))
    (bF : ∀ i, ∃ B : ℝ, ∀ x, |F i x| ≤ B) {g : Point d → ℝ}
    (hg : g ∈ physicalWordSpan M F) {H : ℝ} (hH : 0 ≤ H) :
    Tendsto (fun n => ∫ s in Ioo 0 H, lpNorm (liveTrimResidual M n g s) 2
      (runLaw M.toSamplerData n)) atTop (𝓝 0) ∧
    Tendsto (fun n => lpNorm (supError H (fun ω t => ∫ s in 0..t, liveTrimResidual M n g s ω))
      2 (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  obtain ⟨hm,B,hb⟩ := physicalWordSpan_measurable_bound M (fun i => (hF i).measurable) bF hg
  exact integrated_liveTrimResidual_tendsto M hH hm hb
    (ae_continuousAt_tau_of_mem_physicalWordSpan M hF bF hg H)

end NestedSampling
