module

public import ParticleBatchLocalTrace
public import RefreshBackward
import all RefreshXiCovariance
import all RefreshLocalDrift
import RefreshDrift

/-! # Local drift at deterministic cuts on the two-death row

Fix a differentiability point of the marked cumulative prior integral.
Subtract the trace there before invoking the random-cut estimate. This
preserves the physical drift because the conditional child law and the
right-endpoint fluid law both integrate constants exactly.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Real NestedSampling EvidenceBounds
open scoped Topology
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem four_errors {D X Y T p B U V W : ℝ} (hp : 0 ≤ p) (hD : |D| ≤ B)
    (h : |(1-p)*D - (X+T)| ≤ U) (hx : |X-Y| ≤ V) (ht : |T| ≤ W) :
    |D-Y| ≤ U + V + W + p*B := by
  rw [show D-Y = ((1-p)*D - (X+T)) + (X-Y) + T + p*D by ring]
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add h hx)) ht)) ?_)
  rw [abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left hD hp

private theorem zero_trace (hrev : S.Reversible) {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {g : Point d → ℝ} (hg : Measurable g) (bg : ∀ x, |g x| ≤ 1)
    (hd : HasDerivAt (fun a => ∫ x, cutTest M a g x ∂M.prior) 0 (r s)) :
    Tendsto (fun n => lpNorm (fun ω => predictiveDrift S n ω (completed n s) g -
      centeredRecord S n ω (completed n s) (cutTest M (r s) (refreshProduct M S.moves (r s) g)))
      2 (runLaw M n)) atTop (𝓝 0) := by
  have hH := (hs.1.trans hs.2).le
  obtain ⟨K,hK,hD⟩ := fluctuations_bound S hrev 2 (by decide) hH
  apply tendsto_order.mpr
  refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le lpNorm_nonneg, ?_⟩
  intro ε hε
  have he : 0 < ε/4 := by positivity
  have hp := fraction_tendsto.mul_const K
  rw [zero_mul] at hp
  filter_upwards [drift_approximation S hrev hH he, inflow_random_cut S hrev hH hg bg he,
    priorShift_zero S hrev hs hg bg hd he, hp.eventually_lt_const he] with n hu hv hw hn
  obtain ⟨U,_,mu,lu,hU⟩ := hu
  obtain ⟨V,_,mv,lv,hV⟩ := hv
  obtain ⟨W,_,mw,lw,hW⟩ := hw
  obtain ⟨D,_,md,ld,hD'⟩ := hD n hg bg
  norm_num only [Nat.cast_ofNat] at md ld
  have hm := ((mu.add mv).add mw).add (md.const_smul (fraction n))
  have hj := (time_completed_le n hs.1.le).trans hs.2.le
  have hc : s ∈ Icc (time n (completed n s)) (time n (completed n s+1)) :=
    ⟨time_completed_le n hs.1.le,(lt_time_completed_succ n s).le⟩
  refine lt_of_le_of_lt (lpNorm_mono_real hm (fun ω => ?_)) ?_
  · rw [Real.norm_eq_abs]
    exact four_errors (fraction_pos n).le (hD' ω _ hj).2.2 (hU ω _ hj g hg bg)
      (hV ω _ hj s hc) (hW ω)
  · apply lt_of_le_of_lt (lpNorm_add_le ((mu.add mv).add mw) (by norm_num))
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (fraction_pos n).le]
    have ha := (lpNorm_add_le (g := W) (mu.add mv) (by norm_num)).trans
      (add_le_add_left (lpNorm_add_le (g := V) mu (by norm_num)) _)
    linarith only [ha,lu,lv,lw,(mul_le_mul_of_nonneg_left ld (fraction_pos n).le).trans_lt hn]

private theorem shift_drift (n : ℕ) (ω : Noise M n) (j : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) {c K : ℝ}
    {g : Point d → ℝ} (hg : Measurable g) (bg : ∀ x, |g x| ≤ 1)
    (he : (fun x => f x - c) = fun x => K * g x) :
    predictiveDrift S n ω j f = K * predictiveDrift S n ω j g := by
  have hi (P : Measure (Point d)) [IsProbabilityMeasure P] :
      (∫ x, f x ∂P) - c = K * ∫ x, g x ∂P := by
    have h : Integrable f P := .of_bound hf.aestronglyMeasurable _ (ae_of_all _ hb)
    have hc : (∫ _x, c ∂P) = c := by simp
    rw [← integral_const_mul, ← he, integral_sub h (integrable_const _), hc]
  let a := time n (j+1)
  let : IsProbabilityMeasure (refreshLiveLaw M a) := refreshLiveLaw_probability M (time_nonneg _ _)
  have h₁ := hi (childLaw S (live S n ω j) (ω.2 j).1)
  rw [integral_childLaw S _ _ (show BB f from ⟨hf,_,hb⟩),
    integral_childLaw S _ _ (show BB g from ⟨hg,_,bg⟩)] at h₁
  have h₂ := hi (refreshLiveLaw M a)
  rw [integral_refreshLiveLaw,integral_refreshLiveLaw] at h₂
  unfold predictiveDrift
  rw [mul_left_comm K, mul_sub K, ← h₁, ← h₂]
  ring

/-- The pointwise version of G4.51 for a bounded Borel mark at any differentiability point of its
strict cumulative prior integral. The grid record uses j completed batches.
The physical prediction uses the fresh order of batch j+1. -/
theorem localDrift_of_hasDerivAt (hrev : S.Reversible) {H s : ℝ} (hs : s ∈ Ioo 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B)
    (hd : HasDerivAt (fun a => ∫ x, cutTest M a f x ∂M.prior) (tau M (r s) f) (r s)) :
    Tendsto (fun n => lpNorm (fun ω => predictiveDrift S n ω (completed n s) f -
      centeredRecord S n ω (completed n s) (refreshBackwardGenerator M S.moves s f))
      2 (runLaw M n)) atTop (𝓝 0) := by
  let c := tau M (r s) f
  let K := 2*B+1
  let g := shiftedLeaf f c K 0
  let P := cutTest M (r s) (refreshProduct M S.moves (r s) g)
  have hB := (abs_nonneg _).trans (hb 0)
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨hm,hl⟩ := shiftedLeaf_properties hf hb (trace_bound M hs.1 hb)
  have hg : Measurable g := hm 0
  have bg : ∀ x, |g x| ≤ 1 := hl 0
  have he : (fun x => f x - c) = fun x => K * g x := by
    funext x
    change f x - c = K * ((f x - c)/K)
    field_simp
  have hP : refreshBackwardGenerator M S.moves s f = fun x => K * P x := by
    let a : Icc (0:ℝ) 1 := ⟨r s,(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le)⟩
    rw [refreshBackwardGenerator,ite_eq_right hs.1.ne']
    change cutTest M a (fun x => refreshProduct M S.moves a f x - c) = _
    rw [← S.inflow_shifted a c hf hb,he]
    funext x
    change cutTest M (r s) (refreshProduct M S.moves (r s) (fun y => K*g y)) x = _
    rw [refreshProduct_const_mul]
    by_cases h : M.mass x < r s <;> simp [P, cutTest, h]
  have h := (zero_trace S hrev hs hg bg (shifted_prior_derivative hs.1 hf hb hd K)).const_mul K
  rw [mul_zero] at h
  apply h.congr
  intro n
  let j := completed n s
  let X := fun ω => predictiveDrift S n ω j g - centeredRecord S n ω j P
  have herr : (fun ω => predictiveDrift S n ω j f -
      centeredRecord S n ω j (refreshBackwardGenerator M S.moves s f)) = K • X := by
    funext ω
    rw [shift_drift S n ω j hf hb hg bg he,hP, centeredRecord_const_mul]
    exact (mul_sub K _ _).symm
  change K * lpNorm X 2 (runLaw M n) = lpNorm (fun ω => predictiveDrift S n ω j f -
      centeredRecord S n ω j (refreshBackwardGenerator M S.moves s f)) 2 (runLaw M n)
  rw [herr,lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hK.le]

/-- At almost every interior time the drift is approximated in row L²
by the centered grid record of the scheduled generator. The exceptional
set of times may depend on this fixed bounded Borel mark. -/
theorem localDriftConvergence_of_borel (hrev : S.Reversible) (H : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    ∀ᵐ s ∂volume.restrict (Ioo 0 H),
      Tendsto (fun n => lpNorm (fun ω => predictiveDrift S n ω (completed n s) f -
        centeredRecord S n ω (completed n s) (refreshBackwardGenerator M S.moves s f))
        2 (runLaw M n)) atTop (𝓝 0) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_hasDerivAt_prior_cut M H hf hb] with s hs hd
  exact localDrift_of_hasDerivAt S hrev hs hf hb hd

end ParticleReview.Batch
