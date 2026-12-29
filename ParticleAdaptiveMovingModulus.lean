module

public import ParticleAdaptivePath
public import MovingCutModulusLimit

/-! # G5.25–30 for strict moving cuts on clipped and oracle rows

At each fixed mass the record of the cut test is tight with a uniform fourth moment.
Two depth-one words control the error from replacing nearby masses by a common
grid point. We fix the mass grid before shrinking the time radius.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M) {H c C : ℝ}
variable (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)

section
include hS hc hcC

theorem movingCut_inputs (hH : 0 ≤ H) :
    ∃ _ : S.Envelope H, S.Selects (clippedFamily M hc hcC hH) H := by
  rcases hS with rfl | rfl
  · exact ⟨clippedEnvelope M hc hcC κ hH, clippedSelects M hc hcC κ hH⟩
  · exact ⟨oracleEnvelope M hc hcC κ hH, oracleSelects M hc hcC κ hH⟩

set_option maxHeartbeats 600000 in
/-- Fixed-test modulus for the actual interpolated record. Only a deterministic
bounded Borel test is needed, so this includes each fixed strict mass cut. -/
theorem fixedRecord_timeModulus_lpNorm (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ n,
      let Y := fun ω => timeModulus (S.fixedRecordPath n hH hf bf ω) δ
      MemLp Y 2 (runLaw M.toSamplerData n) ∧ lpNorm Y 2 (runLaw M.toSamplerData n) ≤ ε := by
  obtain ⟨E,hsel⟩ := S.movingCut_inputs κ hc hcC hS hH
  obtain ⟨B,hB,h4⟩ := S.centeredRecord_sup_moment _ E hsel 4 (by decide) hH
  have hb : 0 ≤ bf.choose := (abs_nonneg _).trans (bf.choose_spec 0)
  refine timeModulus_lpNorm_of_tight (runLaw M.toSamplerData)
    (fun n => S.fixedRecordPath n hH hf bf) (fun n => S.measurable_fixedRecordPath n hH hf bf)
    ?_ (mul_nonneg hB hb) ?_ hε
  · exact S.isTightMeasureSet_fixedRecordPath _ E hsel hH hf bf
  intro n
  have he : (fun ω => ‖S.fixedRecordPath n hH hf bf ω‖) =
      supError H (fun ω s => S.centeredRecord n ω s f) := by
    funext ω
    simp only [ContinuousMap.norm_eq_iSup_norm, Real.norm_eq_abs]
    rfl
  rw [he]
  simpa using h4 n hf bf.choose_spec

/-- The last summand in G5.28 tends to zero in L² uniformly over rows.
The finite grid is fixed before taking the time radius to zero. -/
theorem fixedGrid_timeModulus_lpNorm (hH : 0 ≤ H)
    {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ n,
      let Y := fun ω => ⨆ i, timeModulus (S.fixedRecordPath n hH (hf i) (bf i) ω) δ
      MemLp Y 2 (runLaw M.toSamplerData n) ∧ lpNorm Y 2 (runLaw M.toSamplerData n) ≤ ε := by
  have hcard : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  filter_upwards [eventually_all.mpr (fun i =>
    S.fixedRecord_timeModulus_lpNorm κ hc hcC hS hH (hf i) (bf i) (div_pos hε hcard))] with δ hδ
  intro n Y
  let Z (i : ι) := fun ω => timeModulus (S.fixedRecordPath n hH (hf i) (bf i) ω) δ
  have hm : Measurable Y := Measurable.iSup fun i =>
    (continuous_timeModulus δ).measurable.comp (S.measurable_fixedRecordPath n hH (hf i) (bf i))
  have hn (i ω) : 0 ≤ Z i ω := timeModulus_nonneg (continuousPath_bounded _) _
  have hd (ω) : ‖Y ω‖ ≤ (∑ i, Z i) ω := by
    rw [Real.norm_of_nonneg (Real.iSup_nonneg fun i => hn i ω),Finset.sum_apply]
    exact ciSup_le fun i => Finset.single_le_sum (f := fun i => Z i ω)
      (fun j _ => hn j ω) (Finset.mem_univ i)
  have hsum : MemLp (∑ i, Z i) 2 (runLaw M.toSamplerData n) := by
    simpa only [← Finset.sum_apply] using
      memLp_finsetSum Finset.univ (f := Z) (fun i _ => (hδ i n).1)
  refine ⟨hsum.mono' hm.aestronglyMeasurable (ae_of_all _ hd), (lpNorm_mono_real hsum hd).trans ?_⟩
  refine (lpNorm_sum_le (f := Z) (fun i _ => (hδ i n).1) (by norm_num)).trans ?_
  refine (Finset.sum_le_sum (fun i _ => (hδ i n).2)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hcard.ne']

end

/-- Strict cuts exclude the crossing label at the instant of equality. -/
theorem continuousWithinAt_movingCut_recordAt (n : ℕ)
    (ω : Noise M.toSamplerData n) (f : Point d → ℝ) (t : ℝ) :
    ContinuousWithinAt (fun s => S.recordAt n ω s (cutTest M (r s) f)) (Ici t) t := by
  let g := fun s => cutTest M (r s) f
  let k := completed n t
  have ht : Tendsto (fun s : ℝ => s) (𝓝[≥] t) (𝓝 t) := nhdsWithin_le_nhds
  have hcut (x) : Tendsto (fun s => g s x) (𝓝[≥] t) (𝓝 (g t x)) := by
    apply tendsto_const_nhds.congr'
    by_cases hx : M.mass x < r t
    · have hr : Tendsto r (𝓝[≥] t) (𝓝 (r t)) := Real.continuous_exp.continuousAt.tendsto.comp ht.neg
      filter_upwards [hr.eventually_const_lt hx] with s hs
      exact (ite_eq_left hx : g t x = f x).trans (ite_eq_left hs).symm
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have h : r s ≤ r t := Real.exp_le_exp.mpr (neg_le_neg hs)
      exact (ite_eq_right hx : g t x = 0).trans (ite_eq_right (not_lt.mpr (h.trans (not_lt.mp hx)))).symm
  have hsum : Tendsto (fun s => S.recordMean n ω k (g s)) (𝓝[≥] t)
      (𝓝 (S.recordMean n ω k (g t))) :=
    ((tendsto_finsetSum Finset.univ fun i _ => hcut (S.live n ω 0 i)).div_const _).add
      ((tendsto_finsetSum (Finset.range k) fun i _ => hcut (S.birth n ω (i+1))).div_const _)
  have he (s) (hs : completed n s = k) : S.recordAt n ω s (g s) =
      S.recordMean n ω k (g s) + (population n * s - k) *
        g s (S.birth n ω (k+1)) / population n := by
    simp only [recordAt,hs]
    split_ifs with h
    · simp [h]
    · rfl
  change Tendsto (fun s => S.recordAt n ω s (g s)) _ (𝓝 (S.recordAt n ω t (g t)))
  rw [he t rfl]
  exact (hsum.add ((((ht.const_mul (population n)).sub_const (k:ℝ)).mul
    (hcut (S.birth n ω (k+1)))).div_const _)).congr'
      ((eventually_completed_eq_right n t).mono fun s hs => (he s hs).symm)

/-- The raw moving coordinate, including the strict test at each crossing. -/
def movingCutRecord (n : ℕ) (f : Point d → ℝ)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) : ℝ :=
  S.centeredRecord n ω t (cutTest M (r t) f)

theorem movingCutRecord_bound (n : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (ω : Noise M.toSamplerData n) (t : ClockInterval H) (a : ℝ) :
    |S.centeredRecord n ω t (cutTest M a f)| ≤ 2 * Real.sqrt (population n) * (1+H) * B := by
  obtain ⟨hg,bg⟩ := movingCut_test_bound M hf hb a
  apply (S.abs_centeredRecord_le n ω t.2.1 hg bg).trans
  have hB := (abs_nonneg _).trans (hb 0)
  gcongr
  exact t.2.2

/-- A single depth-one word pair gives the centered difference, including either endpoint. -/
theorem dist_cutRecord_le_localMaximum {P : Type} (W : WalkFamily M P) (n : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (ω : Noise M.toSamplerData n)
    (t : ClockInterval H) {a b η : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb' : b ∈ Icc (0:ℝ) 1)
    (hη : 0 < η) (hd : dist a b < η^2 / 2^(M.T+1)) :
    dist (S.centeredRecord n ω t (cutTest M a f)) (S.centeredRecord n ω t (cutTest M b f)) ≤
      S.localMaximum W (fun _ : Fin 1 => f) 0 η n H ω := by
  obtain ⟨h₁,b₁⟩ := movingCut_test_bound M hf hb a
  obtain ⟨h₂,b₂⟩ := movingCut_test_bound M hf hb b
  rw [Real.dist_eq,← S.centeredRecord_sub_bounded n ω t.2.1 h₁ h₂ b₁ b₂]
  let p := W.net 0 (fun _ => 0)
  let z (u : Icc (0:ℝ) 1) : WalkOrbitIndex P 1 1 := ⟨0,[(p,.cut u)],le_rfl⟩
  let R := W.schedule p
  have hi := R.integral_abs_wordLetter_param_sub_le (R.invariant_moves (W.reversible p))
    false ⟨a,ha⟩ ⟨b,hb'⟩ hf hb
  rw [Real.dist_eq,lt_div_iff₀ (by positivity),mul_comm] at hd
  have h := hi.trans_lt ((mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one)
    (abs_nonneg _)).trans_lt hd)
  let y : W.LocalIndex (fun _ : Fin 1 => f) 0 η :=
    ⟨(z ⟨a,ha⟩,z ⟨b,hb'⟩),h.trans_le (by nlinarith [sq_nonneg η])⟩
  exact S.le_localMaximum W (F := fun _ : Fin 1 => f) (fun _ => hf) (fun _ => hb) hη ω t.2 y

/-- G5.26 with the adaptive prior distance as parameter. -/
theorem movingCut_parameter_lpNorm {P : Type} (W : WalkFamily M P) (E : S.Envelope H)
    (hsel : S.Selects W H) (hH : 0 ≤ H) {f : Point d → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      let X := S.localMaximum W (fun _ : Fin 1 => f) 0 η n H
      MemLp X 2 (runLaw M.toSamplerData n) ∧ lpNorm X 2 (runLaw M.toSamplerData n) ≤ ε := by
  obtain ⟨A,_,hA⟩ := S.localMaximum_moment W hsel E (m := 1) hH
  have hψ : Tendsto (fun η => A*sourcePsi η) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [sourcePsi,zero_mul,mul_zero] using
      (continuousAt_sourcePsi_zero.tendsto.mono_left nhdsWithin_le_nhds).const_mul A
  filter_upwards [hψ.eventually_lt_const hε,self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)] with η hlt hpos hu
  have hlim : Tendsto (fun n => A*(sourcePsi η + sourceRho n)) atTop (𝓝 (A*sourcePsi η)) := by
    simpa only [add_zero] using (tendsto_sourceRho.const_add (sourcePsi η)).const_mul A
  filter_upwards [hlim.eventually_lt_const hlt] with n hn
  have hx := hA (fun _ : Fin 1 => f) (fun _ => hf) (fun _ => hb) n η hpos hu.le
  exact ⟨hx.1,hx.2.trans hn.le⟩

/-- G5.27–28 with one common grid point for the two nearby masses. For δ
small at a fixed η, both masses lie within η² / 2^(T+1) of this point. -/
theorem movingCut_timeModulus_grid {P : Type} (W : WalkFamily M P) (H : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ A : Set ℝ, A.Finite ∧ A.Nonempty ∧ A ⊆ Icc 0 1 ∧ ∀ᶠ δ in 𝓝[>] (0:ℝ),
      ∀ n (ω : Noise M.toSamplerData n),
      timeModulus (S.movingCutRecord (H := H) n f ω) δ ≤
        2*S.localMaximum W (fun _ : Fin 1 => f) 0 η n H ω +
          ⨆ a : A, timeModulus (fun t : ClockInterval H =>
            S.centeredRecord n ω t (cutTest M a f)) δ := by
  let uRadius := η^2 / 2^(M.T+1)
  have huRadius : 0 < uRadius := by unfold uRadius; positivity
  obtain ⟨A,hA,hfin,hcov⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).finite_cover_balls (half_pos huRadius)
  have hgrid (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : ∃ a : A, dist x a.val < uRadius/2 := by
    obtain ⟨a,ha,hx'⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨⟨a,ha⟩,hx'⟩
  obtain ⟨a₀,_⟩ := hgrid 0 ⟨le_rfl,zero_le_one⟩
  have hc : Continuous (fun t : ClockInterval H => r t) :=
    Real.continuous_exp.comp continuous_subtype_val.neg
  obtain ⟨u,hu,huniform⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hc) _ (half_pos huRadius)
  refine ⟨A,hfin,⟨a₀,a₀.2⟩,hA,?_⟩
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hu)] with δ hδ
  intro n ω
  let X := S.localMaximum W (fun _ : Fin 1 => f) 0 η n H ω
  let g (a : A) (t : ClockInterval H) := S.centeredRecord n ω t (cutTest M a f)
  let : Fintype A := hfin.fintype
  have hg (a : A) : ∃ B : ℝ, ∀ t, |g a t| ≤ B :=
    ⟨_,fun t => S.movingCutRecord_bound n hf hb ω t a⟩
  have hr (t : ClockInterval H) : r t ∈ Icc (0:ℝ) 1 :=
    ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr t.2.1)⟩
  have hx : 0 ≤ X := Real.iSup_nonneg (fun _ => Real.iSup_nonneg fun _ => abs_nonneg _)
  have hy : 0 ≤ ⨆ a : A, timeModulus (g a) δ :=
    Real.iSup_nonneg fun a => timeModulus_nonneg (hg a) δ
  apply timeModulus_le (add_nonneg (mul_nonneg (by norm_num) hx) hy)
  intro s t hst
  obtain ⟨a,ha⟩ := hgrid (r s) (hr s)
  have hd : dist (r t) (r s) < uRadius/2 := huniform (a := t) (b := s)
    ((dist_comm t s).trans_lt (hst.trans hδ))
  have ht : dist (r t) a.val < uRadius :=
    (dist_triangle _ (r s) _).trans_lt (by linarith)
  have hs : dist (r s) a.val < uRadius := by linarith
  have h₁ : dist (S.movingCutRecord n f ω s) (g a s) ≤ X :=
    S.dist_cutRecord_le_localMaximum W n hf hb ω s (hr s) (hA a.2) hη hs
  have h₂ : dist (S.movingCutRecord n f ω t) (g a t) ≤ X :=
    S.dist_cutRecord_le_localMaximum W n hf hb ω t (hr t) (hA a.2) hη ht
  have h₃ : dist (g a s) (g a t) ≤ ⨆ b : A, timeModulus (g b) δ :=
    (dist_le_timeModulus (hg a) hst).trans (le_ciSup (Set.finite_range (fun b : A => timeModulus (g b) δ)).bddAbove a)
  apply (dist_triangle4_right _ _ (g a s) (g a t)).trans
  change _ ≤ 2*X + ⨆ b : A, timeModulus (g b) δ
  linarith

/-- G5.25 for the raw moving record. Strict cuts make the path continuous from
the right, and the assigned value at H is retained separately. -/
theorem measurable_movingCut_timeModulus (n : ℕ) (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (δ : ℝ) :
    Measurable (fun ω => timeModulus (S.movingCutRecord (H := H) n f ω) δ) := by
  apply measurable_timeModulus_of_right hH
    (e := fun ω t => S.centeredRecord n ω t (cutTest M (r t) f))
  · intro t _
    exact S.measurable_centeredRecord_param n measurable_id measurable_const
      (f := fun _ => cutTest M (r t) f) ((movingCut_test_bound M hf hb _).1.comp measurable_snd)
  · intro ω t _
    simp only [centeredRecord,fluidRecordMean_cutTest]
    exact continuousWithinAt_const.mul ((S.continuousWithinAt_movingCut_recordAt n ω f t).sub
      (continuous_fluidLiveMean_borel M hf hb).continuousWithinAt)
  · exact fun ω => ⟨_,fun t ht => S.movingCutRecord_bound n hf hb ω
      (⟨t,ht⟩ : ClockInterval H) (r t)⟩

include hc hcC hS

/-- First fix a parameter radius and its finite grid, then send the row to
infinity for sufficiently small time radii. No fixed small row needs a continuous path. -/
theorem unit_movingCut_timeModulus_lpNorm (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      let Z := fun ω => timeModulus (S.movingCutRecord (H := H) n f ω) δ
      MemLp Z 2 (runLaw M.toSamplerData n) ∧ lpNorm Z 2 (runLaw M.toSamplerData n) ≤ ε := by
  obtain ⟨E,hsel⟩ := S.movingCut_inputs κ hc hcC hS hH
  let W := clippedFamily M hc hcC hH
  have ht : 0 < ε/3 := by positivity
  obtain ⟨η,hη,hx⟩ := (eventually_mem_nhdsWithin.and
    (S.movingCut_parameter_lpNorm W E hsel hH hf hb ht)).exists
  obtain ⟨A,hA,hne,_,hgrid⟩ := S.movingCut_timeModulus_grid W H hf hb hη
  let : Fintype A := hA.fintype
  let : Nonempty A := hne.to_subtype
  let g (a : A) := cutTest M a f
  have hg (a : A) : Measurable (g a) := (movingCut_test_bound M hf hb a).1
  have bg (a : A) : ∃ B : ℝ, ∀ x, |g a x| ≤ B := ⟨1,(movingCut_test_bound M hf hb a).2⟩
  filter_upwards [hgrid,S.fixedGrid_timeModulus_lpNorm κ hc hcC hS hH g hg bg ht] with δ hδ hy
  filter_upwards [hx] with n hn
  intro Z
  let X := S.localMaximum W (fun _ : Fin 1 => f) 0 η n H
  let Y := fun ω => ⨆ a, timeModulus (S.fixedRecordPath n hH (hg a) (bg a) ω) δ
  let μ := runLaw M.toSamplerData n
  have hx' : MemLp X 2 μ := hn.1
  have hy' : MemLp Y 2 μ := (hy n).1
  have hs := (hx'.const_smul (2:ℝ)).add hy'
  have hd (ω) : |Z ω| ≤ ((2:ℝ) • X + Y) ω := by
    have hnon : 0 ≤ Z ω := timeModulus_nonneg
      ⟨_,fun t => S.movingCutRecord_bound n hf hb ω t (r t)⟩ δ
    rw [abs_of_nonneg hnon]
    exact hδ n ω
  refine ⟨hs.mono' (S.measurable_movingCut_timeModulus n hH hf hb δ).aestronglyMeasurable
      (ae_of_all _ hd), (lpNorm_mono_real hs hd).trans ?_⟩
  apply (lpNorm_add_le (g := Y) (hx'.const_smul (2:ℝ)) (by norm_num)).trans
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hn.2 (by norm_num)) (hy n).2).trans (by linarith)

/-- G5.30 in iterated filter form for every bounded Borel leaf. First choose
the tolerance, then take the modulus radius small and the row large. -/
theorem movingCut_timeModulus_lpNorm (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ n in atTop,
      let Z := fun ω => timeModulus (S.movingCutRecord (H := H) n f ω) δ
      MemLp Z 2 (runLaw M.toSamplerData n) ∧ lpNorm Z 2 (runLaw M.toSamplerData n) ≤ ε := by
  let K := B+1
  have hK : 0 < K := by dsimp [K]; linarith [(abs_nonneg _).trans (hb 0)]
  let g := fun x => f x/K
  have hg : Measurable g := hf.div_const K
  have bg (x) : |g x| ≤ 1 := by
    rw [show g x = f x/K from rfl,abs_div,abs_of_pos hK,div_le_iff₀ hK]
    dsimp [K]
    linarith [hb x]
  filter_upwards [S.unit_movingCut_timeModulus_lpNorm κ hc hcC hS hH hg bg (div_pos hε hK)] with δ hδ
  filter_upwards [hδ] with n hn
  intro Z
  let Y := fun ω => timeModulus (S.movingCutRecord (H := H) n g ω) δ
  have he (ω) (t : ClockInterval H) : S.movingCutRecord n f ω t = K*S.movingCutRecord n g ω t := by
    rw [movingCutRecord,movingCutRecord,← S.centeredRecord_mul n ω t (cutTest M (r t) g) K]
    have he' : cutTest M (r t) f = fun x => K*cutTest M (r t) g x := by
      funext x
      by_cases h : M.mass x < r t
      · simp [cutTest,h,g,mul_div_cancel₀ _ hK.ne']
      · simp [cutTest,h]
    rw [he']
  have heq : Z = K • Y := by
    funext ω
    change timeModulus (S.movingCutRecord (H := H) n f ω) δ =
      K * timeModulus (S.movingCutRecord (H := H) n g ω) δ
    rw [timeModulus,timeModulus,Real.mul_iSup_of_nonneg hK.le]
    apply iSup_congr
    intro p
    rw [Real.dist_eq,Real.dist_eq,he,he,← mul_sub,abs_mul,abs_of_pos hK]
  rw [heq]
  refine ⟨hn.1.const_smul K,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_pos hK,mul_comm K]
  exact (le_div_iff₀ hK).mp hn.2

end ParticleReview.AdaptiveRule
