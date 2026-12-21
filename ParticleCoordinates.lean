module

public import ParticleHit
public import ParticleRowL2

/-! # The four strict threshold statistics and their deterministic record tests -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- The cap is part of the statistic, including the fallback on a failed run. -/
def hitValue (H b : ℝ) (f : Point d → ℝ) (i : Fin 4) (n : ℕ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  let j := hit S H b n ω
  let p := (1 - 1 / population n) ^ j
  let l := S.liveMean n ω j f
  if i = 0 then j / population n else if i = 1 then p else if i = 2 then l else p * l

def hitCentre (M : Model d) (b : ℝ) (f : Point d → ℝ) (i : Fin 4) : ℝ :=
  let m := fluidLiveMean M b f
  if i = 0 then b else if i = 1 then r b else if i = 2 then m else r b * m

/-- Apply the signed row of A1 before solving the backward equation. -/
def hitTest (M : Model d) (b : ℝ) (f : Point d → ℝ) (i : Fin 4) : Point d → ℝ :=
  let u := cutTest M (r b) (fun _ => 1)
  let z := cutTest M (r b) f
  if i = 0 then fun x => (-1) * u x
  else if i = 1 then fun x => r b * u x
  else if i = 2 then fun x => z x - fluidLiveMean M b f * u x
  else fun x => r b * z x

theorem measurable_hitLive (H b : ℝ) {f : Point d → ℝ} (hf : Measurable f)
    (n : ℕ) : Measurable (fun ω => S.liveMean n ω (hit S H b n ω) f) := by
  apply (measurable_from_prod_countable_left
    (f := fun p : Noise M.toSamplerData n × ℕ => S.liveMean n p.1 p.2 f) ?_).comp
      (measurable_id.prodMk (measurable_hit S H b n))
  intro j
  exact (Finset.measurable_fun_sum _ fun i _ =>
    hf.comp ((measurable_pi_apply i).comp (S.measurable_live n j))).div_const _

theorem measurable_hitValue (H b : ℝ) {f : Point d → ℝ} (hf : Measurable f)
    (i : Fin 4) (n : ℕ) : Measurable (hitValue S H b f i n) := by
  have hj := measurable_hit S H b n
  have hp := (measurable_of_countable (fun j : ℕ => (1 - 1 / population n) ^ j)).comp hj
  have hl := measurable_hitLive S H b hf n
  change Measurable (fun ω => hitValue S H b f i n ω)
  fin_cases i <;> simp [hitValue, -one_div] <;> first
    | exact ((measurable_of_countable (fun j : ℕ => (j:ℝ))).comp hj).div_const _
    | exact hp
    | exact hl
    | exact hp.mul hl

theorem measurable_hitError (H b : ℝ) {f : Point d → ℝ} (hf : Measurable f)
    (i : Fin 4) (n : ℕ) : Measurable (fun ω => hitError S H f i n ω b) := by
  have hj := measurable_hit S H b n
  have hp := (measurable_of_countable (fun j : ℕ => (1 - 1 / population n) ^ j)).comp hj
  have hl := measurable_hitLive S H b hf n
  have hx (g : Point d → ℝ) (hg : Measurable g) :
      Measurable (fun ω => S.centeredRecord n ω b (cutTest M (r b) g)) := by
    have hm : Measurable (cutTest M (r b) g) := Measurable.ite
      (measurableSet_lt M.measurable_mass measurable_const) hg measurable_const
    exact S.measurable_centeredRecord_param n measurable_id measurable_const
      (f := fun _ => cutTest M (r b) g) (hm.comp measurable_snd)
  have hu := hx _ (measurable_const (a := (1:ℝ)))
  have hz := hx f hf
  fin_cases i <;> simp [hitError, -one_div]
  · exact (((((measurable_of_countable (fun j : ℕ => (j:ℝ))).comp hj).div_const _).sub_const _).const_mul _).add hu
  · exact ((hp.sub_const _).const_mul _).sub (hu.const_mul _)
  · exact ((hl.sub_const _).const_mul _).sub (hz.sub (hu.const_mul _))
  · exact (((hp.mul hl).sub_const _).const_mul _).sub (hz.const_mul _)

theorem eventually_hit_right (H b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    ∀ᶠ s in 𝓝[≥] b, hit S H s n ω = hit S H b n ω := by
  have h j : ∀ᶠ s in 𝓝[≥] b, r s ≤ S.currentMass n ω j ↔ r b ≤ S.currentMass n ω j := by
    by_cases hj : r b ≤ S.currentMass n ω j
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact iff_of_true ((Real.exp_le_exp.mpr (neg_le_neg hs)).trans hj) hj
    · have hr : Continuous r := Real.continuous_exp.comp continuous_id.neg
      filter_upwards [hr.continuousWithinAt.tendsto.eventually_const_lt (lt_of_not_ge hj)]
        with s hs
      exact iff_of_false hs.not_ge hj
  filter_upwards [eventually_all_finite (Finset.range (completed n H)).finite_toSet |>.mpr
    (fun j _ => h j)] with s hs
  exact congrArg Finset.card (Finset.filter_congr hs)

theorem continuousWithinAt_hitError (H : ℝ) {b : ℝ} (_hb : 0 ≤ b)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hbnd : ∀ x, |f x| ≤ C)
    (i : Fin 4) (n : ℕ) (ω : Noise M.toSamplerData n) :
    ContinuousWithinAt (hitError S H f i n ω) (Ici b) b := by
  have hc {α : Type} [TopologicalSpace α] (g : ℕ → α) :
      ContinuousWithinAt (fun s => g (hit S H s n ω)) (Ici b) b := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_hit_right S H b n ω] with s hs
    exact congrArg g hs.symm
  have hj := hc (fun j => (j:ℝ)/population n)
  have hp := hc (fun j => (1 - 1 / population n) ^ j)
  have hl := hc (fun j => S.liveMean n ω j f)
  have hr : ContinuousWithinAt r (Ici b) b :=
    (show Continuous r from Real.continuous_exp.comp continuous_id.neg).continuousWithinAt
  have hm : ContinuousWithinAt (fun s => fluidLiveMean M s f) (Ici b) b :=
    (continuous_fluidLiveMean_borel M hf hbnd).continuousWithinAt
  have hx {g : Point d → ℝ} (hg : Measurable g) {D : ℝ} (bg : ∀ x, |g x| ≤ D) :
      ContinuousWithinAt (fun s => S.centeredRecord n ω s (cutTest M (r s) g)) (Ici b) b := by
    simp only [RefreshSchedule.centeredRecord,fluidRecordMean_cutTest]
    exact continuousWithinAt_const.mul ((S.continuousWithinAt_movingCut_recordAt n ω g b).sub
      (continuous_fluidLiveMean_borel M hg bg).continuousWithinAt)
  have hu := hx (measurable_const (a := (1:ℝ))) (fun _ => le_rfl)
  have hz := hx hf hbnd
  fin_cases i
  · exact (continuousWithinAt_const.mul (hj.sub continuousWithinAt_id)).add hu
  · exact (continuousWithinAt_const.mul (hp.sub hr)).sub (hr.mul hu)
  · exact (continuousWithinAt_const.mul (hl.sub hm)).sub (hz.sub (hm.mul hu))
  · exact (continuousWithinAt_const.mul ((hp.mul hl).sub (hr.mul hm))).sub (hr.mul hz)

end ParticleReview
