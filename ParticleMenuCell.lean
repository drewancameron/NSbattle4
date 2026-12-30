module

public import ParticleAdaptiveLocalCell
public import ParticleAdaptiveDrift
import all ParticleAdaptiveLocalOracle

/-! # A selected walk and a deterministic walk on one physical cell

Use G4.45–46 on the actual cloud, conditional on the fresh order, with
the selected walk frozen before the seed. A single pair of one-letter
words compares the selected walk and mass to the deterministic reference
walk and mass. The trace belongs to the input test throughout. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (A : AdaptiveRule M) {P : Type} (W : WalkFamily M P)
  {H s : ℝ} {f : Point d → ℝ} {B : ℝ}

/-- G4.22 and G4.21 give a fourth moment bound before any localization,
for an arbitrary fixed reference test at the observation time. -/
theorem menuCell_fourth (E : A.Envelope H) (hsel : A.Selects W H) (hs : s ∈ Icc 0 H)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) {g : Point d → ℝ}
    (hg : Measurable g) (bg : ∀ x, |g x| ≤ 2*B) :
    ∃ K : ℝ, ∀ n, let X := fun ω => A.recordPredictiveDrift H n ω s f - A.centeredRecord n ω s g
      MemLp X 4 (runLaw M.toSamplerData n) ∧ lpNorm X 4 (runLaw M.toSamplerData n) ≤ K := by
  obtain ⟨D,_,hD⟩ := A.recordPredictiveDrift_sup_moment W E hsel 4 (by decide) (hs.1.trans hs.2)
  obtain ⟨K,_,hK⟩ := A.centeredRecord_sup_moment W E hsel 4 (by decide) (hs.1.trans hs.2)
  norm_num only [Nat.cast_ofNat] at hD hK
  refine ⟨D*B + K*(2*B),fun n => ?_⟩
  let μ := runLaw M.toSamplerData n
  obtain ⟨hm,hb'⟩ := hD n hf hb
  obtain ⟨hm',hb''⟩ := hK n hg bg
  have hB := (abs_nonneg _).trans (hb 0)
  have hl (ω : Noise M.toSamplerData n) :
      |A.centeredRecord n ω s g| ≤ supError H (fun ω v => A.centeredRecord n ω v g) ω := by
    refine le_ciSup (f := fun v : ClockInterval H => |A.centeredRecord n ω v g|) ?_ ⟨s,hs⟩
    refine ⟨2 * sqrt (population n) * (1+H) * (2*B),forall_mem_range.mpr fun v => ?_⟩
    exact (A.abs_centeredRecord_le n ω v.2.1 hg bg).trans (by gcongr; exact v.2.2)
  have hd (ω) := A.le_sup_recordPredictiveDrift n ω hs hf hb
  have hX : MemLp (fun ω => A.recordPredictiveDrift H n ω s f) 4 μ :=
    hm.mono' (A.measurable_recordPredictiveDrift n H s hf hb).aestronglyMeasurable (ae_of_all _ hd)
  have hY : MemLp (fun ω => A.centeredRecord n ω s g) 4 μ :=
    hm'.mono' (A.measurable_centeredRecord_param n measurable_id (measurable_const (a := s))
      (f := fun _ => g) (hg.comp measurable_snd)).aestronglyMeasurable (ae_of_all _ hl)
  exact ⟨hX.sub hY,(lpNorm_sub_le hX (by norm_num)).trans
    (add_le_add ((lpNorm_mono_real hm hd).trans hb') ((lpNorm_mono_real hm' hl).trans hb''))⟩

/-- G4.51 at fixed positive time, on the event of a close selected walk.
A large mass error is absorbed by the quadratic trim envelope. -/
theorem menuCell_local_bound (p : P) (hs : s ∈ Ioo 0 H)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    let K := 2*B+1
    let a := tau M (r s) f
    let F := shiftedLeaf f a K
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop, ∀ ω : Noise M.toSamplerData n,
      (∃ q, A.select n (completed n s) (A.live n ω (completed n s)) (ω.2 (completed n s)).1 =
        W.schedule q ∧ W.Close q p (ε^2)) →
      |A.recordPredictiveDrift H n ω s f -
        A.centeredRecord n ω s (refreshBackwardGenerator M (W.schedule p).moves s f)| ≤
        K*A.localMaximum W F 0 ε n H ω +
        |gridTraceResidual M n ((completed n s:ℝ)/population n)
          (A.currentMass n ω (completed n s)) a f| +
        D*A.gridTrimEnvelope n H ω + 8*B/sqrt (population n) := by
  intro K a F
  have hB := (abs_nonneg _).trans (hb 0)
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨hm,bm⟩ := shiftedLeaf_properties hf hb (trace_bound M hs.1 hb)
  let D : ℝ := 2^(M.T+1)
  have hD : 0 < D := by unfold D; positivity
  let δ := ε^2/D
  have hδ : 0 < δ := by unfold δ; positivity
  let L := (B+B+2*(1+s)*(2*B))*(8/δ^2)
  have hs' := hs.1
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨2*B + L,by positivity,?_⟩
  have hn : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [(hn.const_div_atTop (1:ℝ)).eventually_lt_const (half_pos hδ)] with n hn'
  rintro ω ⟨q,hq,hclose⟩
  have hT := A.gridTrimEnvelope_nonneg n H ω
  let k := completed n s
  let N := population n
  let u := (k:ℝ)/N
  let z := A.currentMass n ω k
  have hN : 0 < N := by unfold N population; positivity
  have hk : k ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left hs.2.le hN.le)
  rw [recordPredictiveDrift,ite_eq_right (fun h => hs.2.ne h.1)]
  by_cases hz : |z-r s| < δ
  · let x : Icc (0:ℝ) 1 := ⟨z,A.currentMass_bounds n ω k⟩
    let y : Icc (0:ℝ) 1 := ⟨r s,(exp_pos _).le,exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le)⟩
    obtain ⟨i,hi⟩ := localWord_of_close M W x y (hm 0) (bm 0) (ε := ε) hclose
      ((lt_div_iff₀' hD).mp hz)
    have hu : u ∈ Icc 0 H := survivor_grid_mem (hs.1.trans hs.2).le hk
    have hxi := A.le_localMaximum W hm bm hε ω hu i
    let g := fun (U : RefreshSchedule M) b => cutTest M b (refreshProduct M U.moves b (F 0))
    have hchange : |A.centeredRecord n ω u
        (fun v => g (W.schedule q) z v - g (W.schedule p) (r s) v)| ≤
        A.localMaximum W F 0 ε n H ω := by
      change (fun v => g (W.schedule q) z v - g (W.schedule p) (r s) v) = W.localTest F i at hi
      rw [hi]
      exact hxi
    unfold predict
    simp only [hq]
    apply (A.frozenCell_le (W.schedule q) (W.schedule p) (W.reversible q) n ω hs hf hb).trans
    exact add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hchange hK) le_rfl)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hL) hT)) le_rfl
  · have hX : 0 ≤ A.localMaximum W F 0 ε n H ω :=
      Real.iSup_nonneg (fun _ => Real.iSup_nonneg fun _ => abs_nonneg _)
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply le_add_of_nonneg_of_le (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity : 0 ≤ 2*B)) hT)
    let Q := W.schedule p
    have hg : Measurable (refreshBackwardGenerator M Q.moves s f) := by
      rw [refreshBackwardGenerator,ite_eq_right hs.1.ne']
      exact ((measurable_refreshProduct M Q.moves Q.markov_moves (r s) hf).sub_const _).indicator
        (measurableSet_lt M.measurable_mass measurable_const)
    have bg := abs_refreshBackwardGenerator_le M Q.moves Q.markov_moves s hb (trace_bound M hs.1 hb)
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    apply (add_le_add (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add
      (A.abs_predict_le n _ hb ω) (abs_fluidMean_borel_le M hs.1.le hb))) (sqrt_nonneg _))
      (A.abs_centeredRecord_le n ω hs.1.le hg bg)).trans
    unfold L
    rw [mul_assoc (B+B+2*(1+s)*(2*B))]
    exact (show _ = (B+B+2*(1+s)*(2*B))*sqrt (population n) by ring).trans_le
      (mul_le_mul_of_nonneg_left (A.sqrt_le_gridTrimEnvelope n ω hs hδ hn' (le_of_not_gt hz))
        (by positivity))

end ParticleReview.AdaptiveRule
