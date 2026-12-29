module

public import ParticleConullKernel
public import ParticleCovariance

/-! # Native signed responses with almost sure rank agreement

Use the smooth strictly supported forcing at every point of the smooth
space. The target forcing agrees with it on the stable set. This is enough
for every ordered product on that set, while the smooth support condition
needed to eliminate the surface term remains pointwise everywhere. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Conull.Presentation
variable {d : ℕ} {H : ℝ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] (P : Presentation S E) {π : Measure E} {L : E → ℝ}
    {K : Fin M.T → Kernel E E}

def targetForcing (K : Fin M.T → Kernel E E) (g : E → ℝ) (v : ℝ) (y : E) : ℝ :=
  if P.rank y < r v then targetProduct P K (r v) g y - g y else 0

def targetTotalCurve (K : Fin M.T → Kernel E E) (t : ℝ) (g : E → ℝ) (s : ℝ) (y : E) : ℝ :=
  let u := min s t
  r u * g y + ∫ v in Ioo u t, r v * targetEvolution P K u v (targetForcing P K g v) y

theorem measurable_targetForcing (hK : ∀ i, IsMarkovKernel (K i))
    {g : E → ℝ} (hg : Measurable g) :
    Measurable (Function.uncurry (targetForcing P K g)) := by
  have hr : Measurable r := Real.measurable_exp.comp measurable_id.neg
  have hp := measurable_targetProduct_param P hK hr (f := fun _ => g) (hg.comp measurable_snd)
  exact Measurable.ite (measurableSet_lt (P.measurable_rank.comp measurable_snd)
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

variable {A : Set (Point d)}

theorem targetForcing_encode (h : P.Realizes π L K) (hA : P.StableSeeds A)
    {g : E → ℝ} (hg : Measurable g) (v : ℝ) (x : Point d) (hx : x ∈ A) :
    P.targetForcing K g v (P.encode x) = totalForcing S (g ∘ P.encode) v x := by
  have he := P.targetProduct_encode h hA (r v) hg (hg.comp P.measurable_encode)
    (fun _ _ => rfl) x hx
  simp only [targetForcing, (hA x hx).1, he, totalForcing, cutTest, Function.comp_apply]

theorem targetTotalCurve_encode (h : P.Realizes π L K) (hA : P.StableSeeds A)
    {t : ℝ} (ht : 0 ≤ t) {g : E → ℝ} (hg : Measurable g) {s : ℝ} (hs : 0 ≤ s)
    {x : Point d} (hx : x ∈ A) :
    P.targetTotalCurve K t g s (P.encode x) = totalCurve S t (g ∘ P.encode) s x := by
  simp only [Function.comp_apply, targetTotalCurve, totalCurve]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun v hv => ?_
  have hF : Measurable (P.targetForcing K g v) :=
    (P.measurable_targetForcing (P.realizes_markov h) hg).of_uncurry_left
  have hG : Measurable (totalForcing S (g ∘ P.encode) v) :=
    (measurable_totalForcing S (hg.comp P.measurable_encode)).of_uncurry_left
  have he := P.targetEvolution_encode h hA (min s t) v hF hG
    (P.targetForcing_encode h hA hg v) x hx
  have hz (z) (hz : r v ≤ M.mass z) : totalForcing S (g ∘ P.encode) v z = 0 :=
    ite_eq_right hz.not_gt
  rw [← backward_supported S (le_min hs ht) hv.1.le hz] at he
  exact congrArg (r v * ·) he

def signedTest (q : TargetReport E H) (y : E) : ℝ :=
  match q.kind with
  | .threshold i =>
    if P.rank y < r q.time then
      if i = 0 then -1 else if i = 1 then r q.time
      else if i = 2 then q.mark y - P.targetFluidMean q.time q.mark
      else r q.time * q.mark y
    else 0
  | _ => q.mark y

theorem measurable_signedTest (q : TargetReport E H) : Measurable (P.signedTest q) := by
  change Measurable (fun y => P.signedTest q y)
  unfold signedTest
  cases q.kind with
  | total | record => exact q.measurable
  | threshold i =>
    refine Measurable.ite (measurableSet_lt P.measurable_rank measurable_const) ?_ measurable_const
    split_ifs
    · exact measurable_const
    · exact measurable_const
    · exact q.measurable.sub_const _
    · exact q.measurable.const_mul _

theorem signedTest_encode (hA : P.StableSeeds A) (q : TargetReport E H)
    (x : Point d) (hx : x ∈ A) :
    P.signedTest q (P.encode x) = (P.lift q).signedTest M x := by
  simp only [signedTest, Report.signedTest, lift]
  cases q.kind with
  | record | total => rfl
  | threshold i =>
    simp only [hitTest, cutTest, (hA x hx).1, Function.comp_apply, P.targetFluidMean_eq _ q.measurable]
    by_cases ht : M.mass x < r q.time <;> fin_cases i <;> simp [ht]

private theorem measurable_lift_signedTest (q : TargetReport E H) :
    Measurable ((P.lift q).signedTest M) := by
  simp only [Report.signedTest, lift]
  have hg := q.measurable.comp P.measurable_encode
  cases q.kind with
  | record | total => exact hg
  | threshold i =>
    have hcut := measurableSet_lt M.measurable_mass (measurable_const (a := r q.time))
    have hu : Measurable (cutTest M (r q.time) (fun _ => 1)) :=
      Measurable.ite hcut measurable_const measurable_const
    have hz : Measurable (cutTest M (r q.time) (q.mark ∘ P.encode)) :=
      Measurable.ite hcut hg measurable_const
    dsimp only [hitTest]
    split_ifs
    · exact hu.const_mul _
    · exact hu.const_mul _
    · exact hz.sub (hu.const_mul _)
    · exact hz.const_mul _

/-- Native response for strict threshold slots and completed totals.
The correspondence theorem below excludes ordinary records. -/
def nativeCurve (K : Fin M.T → Kernel E E) (q : TargetReport E H) (s : ℝ) : E → ℝ :=
  match q.kind with
  | .total => P.targetTotalCurve K q.time q.mark s
  | _ => P.targetEvolution K s q.time (P.signedTest q)

theorem measurable_nativeCurve (hK : ∀ i, IsMarkovKernel (K i))
    (q : TargetReport E H) (s : ℝ) : Measurable (P.nativeCurve K q s) := by
  have hm := P.measurable_targetEvolution_param hK (s := fun _ : E => s)
    (t := fun _ => q.time) measurable_const measurable_const measurable_id
    (f := fun _ => P.signedTest q) ((P.measurable_signedTest q).comp measurable_snd)
  unfold nativeCurve
  cases q.kind with
  | total => exact P.measurable_targetTotalCurve hK _ q.measurable _
  | record | threshold => exact hm

theorem nativeCurve_encode (h : P.Realizes π L K) (hA : P.StableSeeds A)
    (q : TargetReport E H) (hq : q.kind ≠ .record)
    {s : ℝ} (hs : s ∈ Icc 0 (q.time : ℝ)) {x : Point d} (hx : x ∈ A) :
    P.nativeCurve K q s (P.encode x) = reportCurve S (P.lift q) s x := by
  have he := P.targetEvolution_encode h hA s q.time (P.measurable_signedTest q)
    (P.measurable_lift_signedTest q) (P.signedTest_encode hA q) x hx
  simp only [nativeCurve, reportCurve, lift]
  cases hk : q.kind with
  | total => exact P.targetTotalCurve_encode h hA q.time.2.1 q.measurable hs.1 hx
  | record => exact (hq hk).elim
  | threshold i =>
    have hz (y) (hy : r q.time ≤ M.mass y) :
        hitTest M q.time (q.mark ∘ P.encode) i y = 0 := by
      fin_cases i <;> simp [hitTest,cutTest,hy.not_gt]
    dsimp only
    rw [backward_supported S hs.1 hs.2 hz]
    simpa only [Report.signedTest, lift, hk] using he

end ParticleReview.Conull.Presentation
