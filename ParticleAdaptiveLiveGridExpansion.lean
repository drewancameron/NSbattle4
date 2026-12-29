module

public import ParticleAdaptiveLiveGrid
public import ParticleAdaptiveCurrentCut
public import ParticleAdaptiveLocalStrip
public import ParticleRowL2

/-! # The live comparison up to the oriented shell integral (G5.38–39)

Evaluate the centered record on a single shifted test when crossing the
fractional cell. At the observation time, separate the two fixed marks before
applying the random-cut comparison. This keeps the varying trace coefficient
outside the two record suprema. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Real Filter
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

private theorem currentCutGap_shift (n : ℕ) (ω : Noise M.toSamplerData n)
    {s : ℝ} (hs : 0 ≤ s) {f g : Point d → ℝ} {K : ℝ}
    (hg : Measurable g) (bg : ∀ x, |g x| ≤ 1) (he : f = K • g) (c : ℝ) :
    let q := S.currentMass n ω (completed n s)
    S.centeredRecord n ω s (cutTest M q (fun x => f x - c)) -
      (S.centeredRecord n ω s (cutTest M (r s) f) - c * S.unitCutValue n ω s) =
        K * S.currentCutGap n g ω s - c * S.currentCutGap n (fun _ => 1) ω s := by
  intro q
  let one := fun _ : Point d => (1:ℝ)
  have hq (x) : cutTest M q (fun x => f x - c) x =
      K * cutTest M q g x - c * cutTest M q one x := by
    by_cases h : M.mass x < q <;> simp [cutTest,h,he,one]
  have hr (x) : cutTest M (r s) f x = K * cutTest M (r s) g x := by
    by_cases h : M.mass x < r s <;> simp [cutTest,h,he]
  obtain ⟨hm,hm'⟩ := movingCut_test_bound M hg bg q
  obtain ⟨hu,hu'⟩ := movingCut_test_bound M (f := one) measurable_const (fun _ => abs_one.le) q
  have hmul (a b : ℝ) (hb : |b| ≤ 1) : |a*b| ≤ |a| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hb
  rw [funext hq, funext hr, S.centeredRecord_sub_bounded n ω hs (hm.const_mul K)
    (hu.const_mul c) (fun x => hmul _ _ (hm' x)) (fun x => hmul _ _ (hu' x)),
    S.centeredRecord_mul, S.centeredRecord_mul, S.centeredRecord_mul]
  dsimp only [currentCutGap,unitCutValue,q,one]
  ring

private theorem liveResidual_sub_shell_le (n : ℕ) (ω : Noise M.toSamplerData n) {H s : ℝ}
    (hs : s ∈ Ioc 0 H) {f g : Point d → ℝ} {K : ℝ} (hK : 0 < K)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ K) (hg : Measurable g) (bg : ∀ x, |g x| ≤ 1)
    (he : f = K • g) :
    let N := population n
    let u := (completed n s:ℝ)/N
    let q := S.currentMass n ω (completed n s)
    let c := tau M (r s) f
    |S.liveResidual n f ω s - gridTraceResidual M n u q c f| ≤
      K * (supError H (S.currentCutGap n g) ω + supError H (S.currentCutGap n (fun _ => 1)) ω +
        2 * S.gridTrimEnvelope n H ω + 6 / sqrt N) := by
  intro N u q c
  let k := completed n s
  let P := fun x => f x - c
  have hN : 0 < N := by unfold N population; positivity
  have hu : 0 ≤ u := by unfold u; positivity
  have hus : u ≤ s := (div_le_iff₀' hN).mpr (Nat.floor_le (mul_nonneg hN.le hs.1.le))
  have hk : k ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2 hN.le)
  have hmesh : s-u ≤ 1/N := by
    unfold u
    rw [sub_div' hN.ne', div_le_div_iff_of_pos_right hN, mul_comm s]
    exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
  have hc : |c| ≤ K := trace_bound M hs.1 bf
  have bp (x) : |P x| ≤ 2*K := by
    rw [two_mul]
    exact (abs_sub ..).trans (add_le_add (bf x) hc)
  obtain ⟨hm,bm⟩ := movingCut_test_bound M (hf.sub_const c) bp q
  have hcell := S.abs_centeredRecord_cell_le n ω hs.1.le hm bm
  have hgrid := S.grid_shifted_liveMean_exact n ω k (f := f) hf bf c rfl
  have hshift := S.currentCutGap_shift n ω hs.1.le hg bg he c
  have hsum : S.liveResidual n f ω s - gridTraceResidual M n u q c f =
      (K * S.currentCutGap n g ω s - c * S.currentCutGap n (fun _ => 1) ω s) +
      (S.centeredRecord n ω u (cutTest M q P) - S.centeredRecord n ω s (cutTest M q P)) +
      S.gridTrimRemainder n ω k P + sqrt N*(fluidLiveMean M u f-fluidLiveMean M s f) := by
    simp only [liveResidual,liveTraceCoeff,ite_eq_left hs.1]
    dsimp only [q,k,u,N,P,c] at *
    linear_combination hgrid + hshift
  have hpair := (abs_sub (K*S.currentCutGap n g ω s)
      (c*S.currentCutGap n (fun _ => 1) ω s))
  rw [abs_mul,abs_of_pos hK,abs_mul] at hpair
  have hs' := Ioc_subset_Icc_self hs
  have hgap := hpair.trans (add_le_add (mul_le_mul_of_nonneg_left
    (S.le_supError_currentCutGap hg bg n ω hs') hK.le) (mul_le_mul hc
    (S.le_supError_currentCutGap (f := fun _ => 1) measurable_const (fun _ => abs_one.le) n ω hs')
    (abs_nonneg _) hK.le))
  have hfluid : |sqrt N*(fluidLiveMean M u f - fluidLiveMean M s f)| ≤ 2*K/sqrt N := by
    rw [abs_mul,abs_of_pos (sqrt_pos.mpr hN)]
    exact (mul_le_mul_of_nonneg_left (abs_fluidLiveMean_time_sub_le M hu hus hf bf)
      (sqrt_nonneg _)).trans (grid_to_time N u s _ hN (by positivity) hmesh)
  have htrim := S.abs_gridTrimRemainder_le n ω hk (hs.1.le.trans hs.2) bp
  rw [hsum]
  exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add hgap hcell)) htrim)) hfluid).trans_eq
      (by dsimp only [N]; ring))

/-- G5.39 on any selected row. The bound covers the fractional final cell
and all tied copies at the current mass. -/
theorem liveCompanion_shell_comparison {P : Type} {W : WalkFamily M P} {H : ℝ}
    (E : S.Envelope H) (hsel : S.Selects W H) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    ∃ A : (n : ℕ) → Noise M.toSamplerData n → ℝ,
      (∀ n ω, 0 ≤ A n ω) ∧ RowL2 M A ∧ ∀ n ω s, s ∈ Ioc 0 H →
        |S.liveResidual n f ω s - gridTraceResidual M n ((completed n s:ℝ)/population n)
          (S.currentMass n ω (completed n s)) (tau M (r s) f) f| ≤ A n ω := by
  let K := max 1 B
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have bf (x) : |f x| ≤ K := (hb x).trans (le_max_right ..)
  let g := fun x => f x/K
  have hg : Measurable g := hf.div_const _
  have bg (x) : |g x| ≤ 1 := by
    rw [show g x = f x / K from rfl,abs_div,abs_of_pos hK,div_le_one hK]
    exact bf x
  have he : f = K • g := by funext x; simp [g, mul_div_cancel₀, hK.ne']
  let Z := fun n => supError H (S.currentCutGap n g)
  let U := fun n => supError H (S.currentCutGap n (fun _ => 1))
  let T := fun n => S.gridTrimEnvelope n H
  let D := fun n (_ : Noise M.toSamplerData n) => 6 / sqrt (population n)
  have hz : RowL2 M Z := S.currentCutGap_moments hg bg W E hsel hH
  have hu : RowL2 M U := S.currentCutGap_moments (f := fun _ => 1)
    measurable_const (fun _ => abs_one.le) W E hsel hH
  have ht : RowL2 M T := by
    unfold RowL2 T
    simpa only [Nat.cast_ofNat] using S.gridTrimEnvelope_moments W E hsel 2 (by decide) hH
  have hd : RowL2 M D := by
    refine ⟨fun _ => memLp_const _,?_⟩
    have hN : Tendsto population atTop atTop :=
      tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
    simpa [D,abs_of_nonneg (sqrt_nonneg _)] using (Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) (6:ℝ))
  refine ⟨_,?_,(((hz.add hu).add (ht.const_mul 2)).add hd).const_mul K,
    fun n ω _ hs => S.liveResidual_sub_shell_le n ω hs hK hf bf hg bg he⟩
  intro n ω
  have hz0 : 0 ≤ Z n ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
  have hu0 : 0 ≤ U n ω := Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _
  have ht0 : 0 ≤ T n ω := by
    unfold T gridTrimEnvelope
    have := S.historicalAtomMaximum_nonneg n ⌈population n*H⌉₊ ω
    positivity
  unfold D
  positivity

end ParticleReview.AdaptiveRule
