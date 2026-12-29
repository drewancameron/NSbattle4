module

public import ParticleTargetKernel
public import ParticleCovariance

/-! # A3 signed tests and G5.61 on a measurable target

The completed-total forcing is supported strictly inside its own cut.
Consequently only the positive evolution is used under the time integral.
The same representation covers every capped strict threshold coordinate
and every ordinary record whose terminal test has that support. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {H : ℝ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] (P : RankPresentation S E) {π : Measure E} {L : E → ℝ}
    {K : Fin M.T → Kernel E E}

def targetForcing (K : Fin M.T → Kernel E E) (g : E → ℝ) (v : ℝ) (y : E) : ℝ :=
  if P.mass y < r v then targetProduct P K (r v) g y - g y else 0

def targetTotalCurve (K : Fin M.T → Kernel E E) (t : ℝ) (g : E → ℝ) (s : ℝ) (y : E) : ℝ :=
  let u := min s t
  r u * g y + ∫ v in Ioo u t, r v * targetEvolution P K u v (targetForcing P K g v) y

theorem measurable_targetForcing (hK : ∀ i, IsMarkovKernel (K i))
    {g : E → ℝ} (hg : Measurable g) :
    Measurable (Function.uncurry (targetForcing P K g)) := by
  have hr : Measurable r := Real.measurable_exp.comp measurable_id.neg
  have hp := measurable_targetProduct_param P hK hr (f := fun _ => g) (hg.comp measurable_snd)
  exact Measurable.ite (measurableSet_lt (P.measurable_mass.comp measurable_snd)
    (hr.comp measurable_fst)) (hp.sub (hg.comp measurable_snd)) measurable_const

theorem measurable_targetTotalCurve (hK : ∀ i, IsMarkovKernel (K i)) (t : ℝ)
    {g : E → ℝ} (hg : Measurable g) (s : ℝ) :
    Measurable (targetTotalCurve P K t g s) := by
  have hr : Measurable r := Real.measurable_exp.comp measurable_id.neg
  have hf : Measurable (Function.uncurry (fun p : ℝ × E => targetForcing P K g p.1)) :=
    (measurable_targetForcing P hK hg).comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)
  have he := measurable_targetEvolution_param P hK (s := fun _ : ℝ × E => min s t)
    measurable_const measurable_fst measurable_snd hf
  exact (hg.const_mul _).add
    ((hr.comp measurable_fst).mul he).stronglyMeasurable.integral_prod_left'.measurable

theorem targetForcing_encode (h : P.Realizes π L K) {g : E → ℝ} (hg : Measurable g) (v : ℝ) :
    targetForcing P K g v ∘ P.encode = totalForcing S (g ∘ P.encode) v := by
  funext x
  have he := congrFun (targetProduct_encode P h (r v) hg) x
  simp only [Function.comp_apply] at he
  simp only [Function.comp_apply,targetForcing,P.mass_encode,he,totalForcing,cutTest]

theorem targetTotalCurve_encode (h : P.Realizes π L K) {t : ℝ} (ht : 0 ≤ t)
    {g : E → ℝ} (hg : Measurable g) {s : ℝ} (hs : 0 ≤ s) :
    targetTotalCurve P K t g s ∘ P.encode = totalCurve S t (g ∘ P.encode) s := by
  funext x
  simp only [Function.comp_apply,targetTotalCurve,totalCurve]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have hF : Measurable (targetForcing P K g v) :=
    (measurable_targetForcing P (P.realizes_markov h) hg).comp
      (measurable_const.prodMk measurable_id)
  have he := targetEvolution_encode P h (min s t) v hF
  have hz (z) (hz : r v ≤ M.mass z) : totalForcing S (g ∘ P.encode) v z = 0 :=
    ite_eq_right hz.not_gt
  rw [targetForcing_encode P h hg, ← backward_supported S (le_min hs ht) hv.1.le hz] at he
  exact congrArg (r v * ·) (congrFun he x)

namespace TargetReport

/-- This restriction is automatic for thresholds and totals. -/
def Supported (q : TargetReport E H) : Prop :=
  q.kind = .record → ∀ y, r q.time ≤ P.mass y → q.mark y = 0

def signedTest (q : TargetReport E H) (y : E) : ℝ :=
  match q.kind with
  | .threshold i =>
    if P.mass y < r q.time then
      if i = 0 then -1 else if i = 1 then r q.time
      else if i = 2 then q.mark y - targetFluidMean P q.time q.mark
      else r q.time * q.mark y
    else 0
  | _ => q.mark y

theorem measurable_signedTest (q : TargetReport E H) : Measurable (q.signedTest P) := by
  change Measurable (fun y => q.signedTest P y)
  unfold signedTest
  cases q.kind with
  | total | record => exact q.measurable
  | threshold i =>
    refine Measurable.ite (measurableSet_lt P.measurable_mass measurable_const) ?_ measurable_const
    split_ifs
    · exact measurable_const
    · exact measurable_const
    · exact q.measurable.sub_const _
    · exact q.measurable.const_mul _

theorem signedTest_encode (q : TargetReport E H) :
    q.signedTest P ∘ P.encode = (q.lift P).signedTest M := by
  funext x
  simp only [Function.comp_apply,signedTest,Report.signedTest,lift]
  cases q.kind with
  | record | total => rfl
  | threshold i =>
    simp only [hitTest,cutTest,P.mass_encode,Function.comp_apply,targetFluidMean_eq P _ q.measurable]
    by_cases ht : M.mass x < r q.time <;> fin_cases i <;> simp [ht]

/-- For supported records and strict reports, use the positive word
expansion at the reporting level. Totals use the integrated response. -/
def nativeCurve (K : Fin M.T → Kernel E E) (q : TargetReport E H) (s : ℝ) : E → ℝ :=
  match q.kind with
  | .total => targetTotalCurve P K q.time q.mark s
  | _ => targetEvolution P K s q.time (q.signedTest P)

theorem measurable_nativeCurve (hK : ∀ i, IsMarkovKernel (K i))
    (q : TargetReport E H) (s : ℝ) : Measurable (q.nativeCurve P K s) := by
  have hm := measurable_targetEvolution_param P hK (s := fun _ : E => s)
    (t := fun _ => q.time) measurable_const measurable_const measurable_id
    (f := fun _ => q.signedTest P) ((q.measurable_signedTest P).comp measurable_snd)
  unfold nativeCurve
  cases q.kind with
  | total => exact measurable_targetTotalCurve P hK _ q.measurable _
  | record | threshold => exact hm

theorem nativeCurve_encode (h : P.Realizes π L K)
    (q : TargetReport E H) (hq : q.Supported P) {s : ℝ} (hs : s ∈ Icc 0 (q.time : ℝ)) :
    q.nativeCurve P K s ∘ P.encode = reportCurve S (q.lift P) s := by
  have he := targetEvolution_encode P h s q.time (q.measurable_signedTest P)
  rw [q.signedTest_encode] at he
  simp only [nativeCurve,reportCurve,lift]
  cases hk : q.kind with
  | total => exact targetTotalCurve_encode P h q.time.2.1 q.measurable hs.1
  | record =>
    have hz (x) (hx : r q.time ≤ M.mass x) : (q.mark ∘ P.encode) x = 0 :=
      hq hk _ (by rwa [P.mass_encode])
    rw [backward_supported S hs.1 hs.2 hz]
    simpa only [Report.signedTest,lift,hk] using he
  | threshold i =>
    have hz (x) (hx : r q.time ≤ M.mass x) :
        hitTest M q.time (q.mark ∘ P.encode) i x = 0 := by
      fin_cases i <;> simp [hitTest,cutTest,hx.not_gt]
    dsimp only
    rw [backward_supported S hs.1 hs.2 hz]
    simpa only [Report.signedTest,lift,hk] using he

end TargetReport
end ParticleReview
