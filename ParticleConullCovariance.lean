module

public import ParticleConullResponse
public import ParticleConullTransfer
public import ParticleTargetCovariance

/-! # Native covariance for target trajectories

Only the prior, the rank and the ordered target kernels enter the formula.
The stable set does not depend on either response, time or mark. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Conull.Presentation
variable {d a : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] (P : Presentation S E) {π : Measure E} {z : E → ℝ}
    {K : Fin M.T → Kernel E E} {H : ℝ}

def targetDrivingCov (t : ℝ) (U : ℝ → E → ℝ) (v : ℝ) (V : ℝ → E → ℝ) : ℝ :=
  targetTestCov (fun g => ∫ y, g y ∂P.prior) (U 0) (V 0) +
    ∫ s in Ioo 0 (min t v), targetTestCov (P.targetFluidMean s) (U s) (V s)

def targetReportCov (K : Fin M.T → Kernel E E)
    (Q : Fin a → TargetReport E H) : Matrix (Fin a) (Fin a) ℝ :=
  fun i j => P.targetDrivingCov (Q i).time (P.nativeCurve K (Q i))
    (Q j).time (P.nativeCurve K (Q j))

def targetTotalCov (K : Fin M.T → Kernel E E) (t : ℝ) (f : E → ℝ) (v : ℝ) (g : E → ℝ) :=
  P.targetDrivingCov t (P.targetTotalCurve K t f) v (P.targetTotalCurve K v g)

theorem targetDrivingCov_eq {A : Set (Point d)} (ha : ∀ᵐ x ∂M.prior, x ∈ A)
    {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v)
    {U V : ℝ → E → ℝ} (hU : ∀ s, Measurable (U s)) (hV : ∀ s, Measurable (V s))
    {F G : ℝ → Point d → ℝ}
    (hF : ∀ s ∈ Icc 0 t, ∀ x ∈ A, U s (P.encode x) = F s x)
    (hG : ∀ s ∈ Icc 0 v, ∀ x ∈ A, V s (P.encode x) = G s x) :
    P.targetDrivingCov t U v V = generalDrivingCov M t (F 0) F v (G 0) G := by
  have hprior {f : E → ℝ} {g : Point d → ℝ} (hf : Measurable f)
      (he : ∀ x ∈ A, f (P.encode x) = g x) :
      (∫ y, f y ∂P.prior) = ∫ x, g x ∂M.prior := by
    rw [prior, integral_map P.measurable_encode.aemeasurable hf.aestronglyMeasurable]
    exact integral_congr_ae (ha.mono he)
  have hlive {f : E → ℝ} {g : Point d → ℝ} (s : ℝ) (hf : Measurable f)
      (he : ∀ x ∈ A, f (P.encode x) = g x) :
      P.targetFluidMean s f = fluidLiveMean M s g := by
    rw [P.targetFluidMean_eq s hf, fluidLiveMean, fluidLiveMean]
    congr 1
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    simp only [cutTest, Function.comp_apply, he x hx]
  have hprod (s) (hs : s ∈ Icc 0 t) (hu : s ∈ Icc 0 v) (x) (hx : x ∈ A) :
      U s (P.encode x) * V s (P.encode x) = F s x * G s x := by
    rw [hF s hs x hx, hG s hu x hx]
  unfold targetDrivingCov generalDrivingCov
  congr 1
  · rw [targetTestCov, testCov, hprior (f := fun y => U 0 y * V 0 y) (g := fun x => F 0 x * G 0 x) ((hU 0).mul (hV 0)) (hprod 0 ⟨le_rfl,ht⟩ ⟨le_rfl,hv⟩),
      hprior (hU 0) (hF 0 ⟨le_rfl,ht⟩), hprior (hV 0) (hG 0 ⟨le_rfl,hv⟩)]
  · refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
    have hst : s ∈ Icc 0 t := ⟨hs.1.le,hs.2.le.trans (min_le_left _ _)⟩
    have hsv : s ∈ Icc 0 v := ⟨hs.1.le,hs.2.le.trans (min_le_right _ _)⟩
    rw [targetTestCov,testCov,hlive s (f := fun y => U s y * V s y) (g := fun x => F s x * G s x) ((hU s).mul (hV s)) (hprod s hst hsv),
      hlive s (hU s) (hF s hst),hlive s (hV s) (hG s hsv)]

theorem targetTotalCov_eq (hrev : S.Reversible) (h : P.Realizes π z K)
    {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) {f g : E → ℝ} (hf : Measurable f) (hg : Measurable g) :
    P.targetTotalCov K t f v g =
      generalDrivingCov M t (totalCurve S t (f ∘ P.encode) 0) (totalCurve S t (f ∘ P.encode))
        v (totalCurve S v (g ∘ P.encode) 0) (totalCurve S v (g ∘ P.encode)) := by
  obtain ⟨A,_,ha,hA⟩ := P.exists_stable hrev
  exact P.targetDrivingCov_eq ha ht hv
    (P.measurable_targetTotalCurve (P.realizes_markov h) _ hf)
    (P.measurable_targetTotalCurve (P.realizes_markov h) _ hg)
    (fun _ hs _ hx => P.targetTotalCurve_encode h hA ht hf hs.1 hx)
    (fun _ hs _ hx => P.targetTotalCurve_encode h hA hv hg hs.1 hx)

theorem targetReportCov_eq (hrev : S.Reversible) (h : P.Realizes π z K)
    (Q : Fin a → TargetReport E H) (hQ : ∀ i, (Q i).kind ≠ .record) :
    P.targetReportCov K Q = reportCov S (fun i => P.lift (Q i)) := by
  obtain ⟨A,_,ha,hA⟩ := P.exists_stable hrev
  ext i j
  exact P.targetDrivingCov_eq ha (Q i).time.2.1 (Q j).time.2.1
    (P.measurable_nativeCurve (P.realizes_markov h) (Q i))
    (P.measurable_nativeCurve (P.realizes_markov h) (Q j))
    (fun _ hs _ hx => P.nativeCurve_encode h hA (Q i) (hQ i) hs hx)
    (fun _ hs _ hx => P.nativeCurve_encode h hA (Q j) (hQ j) hs hx)

theorem nativeJointCLT [MeasurableEq E] (hrev : S.Reversible) (h : P.Realizes π z K)
    (hH : 0 ≤ H) (Q : Fin a → TargetReport E H) (hQ : ∀ i, (Q i).kind ≠ .record) :
    JointLimit P.targetLaw (fun i => P.targetStatistic (Q i)) (fun i => P.targetCentre (Q i))
      (P.targetReportCov K Q) := by
  rw [P.targetReportCov_eq hrev h Q hQ]
  exact P.targetJointCLT hrev hH Q

end ParticleReview.Conull.Presentation
