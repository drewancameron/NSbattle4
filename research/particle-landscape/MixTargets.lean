-- Acceptance checks from the public umbrella alone.
import ParticleExtensions

noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace MixTargets
open ParticleReview.Menu
variable {d m : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} [IsProbabilityMeasure π] {z L u : E → ℝ}
    {K : Bool → Fin M.T → Kernel E E} {δ t : ℝ}

/-- The fitted rule and the deterministic clock each use their own first
strict hit. Their posterior limits and actual scaled variances agree. -/
theorem posterior_pair {D : Lift M π z K} {C : Selector E Mix.Weight} {i : ℝ → Mix.Weight}
    (h : D.MixComparison L C i) (hδ : 0 < δ) (hu : Measurable u) (bu : ∃ U, ∀ y, |u y| ≤ U) :
    ∃ t V : ℝ, D.MixStopped L i δ t ∧ 0 ≤ V ∧
      ∀ A : Selector E Mix.Weight, A = C ∨ A = clock E i →
        let Y := fun n ζ => D.mixed.targetPosterior A L u n ζ (D.mixed.targetIndex A L δ n ζ)
        let c := (∫ y, L y * u y ∂π) / (∫ y, L y ∂π)
        TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (Y n ζ - c))
          atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal) ∧
        Tendsto (fun n => Real.sqrt (population n) *
          ((∫ ζ, Y n ζ ∂targetLaw M π n) - c)) atTop (𝓝 0) ∧
        Tendsto (fun n => population n * variance (Y n) (targetLaw M π n)) atTop (𝓝 V) := by
  obtain ⟨t,stop⟩ := h.stopped hδ
  obtain ⟨V,hV,both⟩ := stop.posterior hu bu
  refine ⟨t,V,stop,hV,?_⟩
  rintro A (rfl | rfl)
  · exact (both A h.fitted).2
  · exact (both _ h.reference).2

/-- Integrable fitting features on the physical prior. At every seed,
including exceptional ones, the attempt has the stated mixture law. -/
theorem atomless [StandardBorelSpace E] [NullSingletonClass (π.map L)] (hL : Measurable L)
    (h0 : ∀ y, 0 ≤ L y) (hb : ∃ B : ℝ, ∀ y, |L y| ≤ B) (hm : 0 < m)
    (P : Bool → Fin m → Kernel E E) (hp : ∀ i j, IsMarkovKernel (P i j))
    (hr : ∀ i j, (P i j).IsReversible π) :
    ∃ D : Lift (Plateau.witness m hm) π (RandomRank.scoreRank π L) P,
      (∀ (p : Mix.Weight) (j : Fin m) (y : E),
        ((Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
          ((D.mixed.presentation p).draw j y) = Mix.kernel p (fun b => P b j) y) ∧
      ∀ {r : ℕ} (f : Fin r → E → ℝ) (hf : ∀ j, Measurable (f j)), (∀ j, Integrable (f j) π) →
        ∀ (g : (Fin r → ℝ) → Mix.Weight) (hg : Continuous g),
          D.MixComparison L (Mix.fit _ D.measurable_rank f hf g hg)
            (Mix.value π (RandomRank.scoreRank π L) f g) := by
  obtain ⟨D,h⟩ := Mix.atomlessCLT π hL h0 hb hm P hp hr
  exact ⟨D,D.mixed.draw_law,fun {_} _ hf bf _ hg => h.compare_integrable hf bf hg⟩

/-- The reporting index may inspect the whole native stream. The variance
is chosen before the selector and before the index. -/
theorem consistent_time [MeasurableEq E] (D : Lift M π z K) {i : ℝ → Mix.Weight}
    (hi : Continuous i) (ht : 0 ≤ t) (hu : Measurable u) {U : ℝ} (bu : ∀ y, |u y| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, D.TracksWeight C i →
      ∀ J : ∀ n, TargetNoise M E n → ℕ, (∀ n, Measurable (J n)) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => targetLaw M π n
        {ζ | ε ≤ |(J n ζ : ℝ) / population n - t|}) atTop (𝓝 0)) →
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
        (D.mixed.targetTotal C n ζ (J n ζ) u - ∫ y, u y ∂π))
        atTop id (targetLaw M π) (gaussianReal 0 V.toNNReal) :=
  D.mixed.total_limit_of_common (D.mix_common hi) ht hu bu

open Mix.Covariance in
/-- Two square-integrable coordinates suffice for this regularized covariance
fit. One variance works across both selectors, the uncapped hit and every
sequence of finite searches that eventually clears the crossing by a margin. -/
theorem covariance_deadlines [MeasurableEq E] {D : Lift M π z K} (h : D.MixInference L)
    {x y : E → ℝ} (hx : Measurable x) (hy : Measurable y) (bx : MemLp x 2 π) (by' : MemLp y 2 π)
    {τ B : ℝ} (hτ : 0 < τ) (hL : Measurable L) (h0 : ∀ y, 0 ≤ L y) (hb : ∀ y, |L y| ≤ B)
    (hδ : 0 < δ) (hu : Measurable u) (bu : ∃ U : ℝ, ∀ y, |u y| ≤ U) :
    let C := Mix.fit z D.measurable_rank (features x y) (measurable_features hx hy)
      (weight hτ) (continuous_weight hτ)
    let i := Mix.value π z (features x y) (weight hτ)
    ∃ t V : ℝ, D.MixStopped L i δ t ∧ 0 ≤ V ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => targetLaw M π n {ζ |
        ε ≤ |(D.nextWeight C n ζ (D.mixed.targetIndex C L δ n ζ) : ℝ) -
          (1/2 + cutCov π z x y t / (τ + (spreadAt π z x t + spreadAt π z y t)))|})
        atTop (𝓝 0)) ∧
      ∀ A, A = C ∨ A = clock E i →
        let R := fun J : ∀ n, TargetNoise M E n → ℕ =>
          Mix.Report (targetLaw M π) (fun n ζ => D.mixed.targetPosterior A L u n ζ (J n ζ))
            ((∫ y, L y * u y ∂π) / (∫ y, L y ∂π)) V
        R (D.mixed.targetIndex A L δ) ∧
        ∀ H : ℕ → ℝ, (∃ b > t, ∀ᶠ n in atTop, b ≤ H n) →
          R (fun n => D.mixed.deadlineIndex A L δ (H n) n) := by
  intro C i
  have compare := h.compare_covariance_L2 hx hy bx by' hτ
  obtain ⟨t,stop⟩ := compare.stopped hδ
  obtain ⟨V,hV,both⟩ := stop.posterior_deadline hL h0 hb hδ hu bu
  refine ⟨t,V,stop,hV,D.covariance_weight_stopped_L2 hx hy bx by' hτ stop,?_⟩
  rintro A (rfl | rfl)
  · exact both _ compare.fitted
  · exact both _ compare.reference

namespace Atoms

abbrev State := Fin 2 × Fin 2
abbrev prior := (uniformFinite (Fin 2)).prod (uniformFinite (Fin 2))

/-- One state has score zero. Two share the maximum score. -/
def score (x : State) : ℝ := if x.1 = 1 then 2 else x.2.val

theorem measurable_score : Measurable score := .of_discrete

theorem score_bounds (x : State) : 0 ≤ score x ∧ |score x| ≤ 2 := by
  rcases x with ⟨x,y⟩
  fin_cases x <;> fin_cases y <;> norm_num [score]

theorem positive_score : 0 < (prior {x | 0 < score x}).toReal := by
  have h : ({1} ×ˢ (univ : Set (Fin 2)) : Set State) ⊆ {x | 0 < score x} := by
    intro x hx
    simp [score,show x.1 = 1 from hx.1]
  refine lt_of_lt_of_le ?_ (measureReal_mono (μ := prior) h)
  rw [measureReal_def,prior,Measure.prod_prod,measure_univ,mul_one]
  norm_num [uniformFinite,Measure.uniformOfFinset_apply]
  exact ⟨1,by simp⟩

theorem prior_mean (f : State → ℝ) :
    (∫ x, f x ∂prior) = (f (0,0) + f (0,1) + (f (1,0) + f (1,1))) / 4 := by
  have h (g : Fin 2 → ℝ) : (∫ x, g x ∂uniformFinite (Fin 2)) = (g 0 + g 1) / 2 := by
    rw [integral_fintype (.of_finite (f := g))]
    simp [measureReal_def, uniformFinite, smul_eq_mul, Fin.sum_univ_two]
    ring
  rw [prior, integral_prod f .of_finite, h, h, h]
  ring

def moves (m : ℕ) (b : Bool) (_ : Fin m) : Kernel State State :=
  axis (uniformFinite (Fin 2)) (uniformFinite (Fin 2)) b

def level := RandomRank.rank prior score

def features (_ : Fin 1) (y : State × ℝ) := score y.1 / 2

theorem measurable_features (i) : Measurable (features i) :=
  (measurable_score.comp measurable_fst).div_const _

def fit := Mix.fit level (RandomRank.measurable_rank prior measurable_score)
  features measurable_features CurvedRidge.bandWeight CurvedRidge.continuous_bandWeight

def reference := Mix.value (prior.prod unitDraw) level features CurvedRidge.bandWeight

/-- A concrete atomic prior, a structural zero and two coordinate redraws.
The algorithm carries a tie coordinate. Both centers use only original
states. Each report has its own common variance across the two selectors. -/
theorem paired_reports (hm : 0 < m) :
    ∃ (D : Lift (Plateau.witness m hm) (prior.prod unitDraw) level
          (fun b j => RandomRank.augment (moves m b j))),
      (∀ (p : Mix.Weight) (j : Fin m) (y : State × ℝ),
        ((Plateau.witness m hm).toSamplerData.proposal.prod unitDraw).map
          ((D.mixed.presentation p).draw j y) =
          (Mix.kernel p (fun b => moves m b j) y.1).prod unitDraw) ∧
      ∀ δ : ℝ, 0 < δ → ∃ t V W : ℝ,
      D.MixStopped (fun p => score p.1) reference δ t ∧ 0 ≤ V ∧ 0 ≤ W ∧
      ∀ C, C = fit ∨ C = clock (State × ℝ) reference →
        let μ := targetLaw (Plateau.witness m hm) (prior.prod unitDraw)
        let f := fun p : State × ℝ => score p.1
        let J := D.mixed.targetIndex C f δ
        Mix.Report μ (fun n ζ => D.mixed.targetTotal C n ζ (J n ζ) f) (5/4) V ∧
        Mix.Report μ (fun n ζ => D.mixed.targetPosterior C f f n ζ (J n ζ)) (9/5) W := by
  have hK (b j) : IsMarkovKernel (moves m b j) := by unfold moves; infer_instance
  have hb : ∃ B : ℝ, ∀ x, |score x| ≤ B := ⟨2,fun x => (score_bounds x).2⟩
  obtain ⟨D,h⟩ := Mix.scoreCLT prior measurable_score (fun x => (score_bounds x).1) hb
    positive_score hm (moves m) hK (fun b _ => axis_reversible _ _ b)
  have bf : ∀ j, ∃ B : ℝ, ∀ y, |features j y| ≤ B := by
    intro j
    refine ⟨1,fun y => ?_⟩
    rw [features, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [(score_bounds y.1).2]
  have hfit : D.MixComparison (fun p => score p.1) fit reference :=
    h.compare measurable_features bf CurvedRidge.continuous_bandWeight
  refine ⟨D,D.mixed_augmented_draw_law hK,?_⟩
  intro δ hδ
  obtain ⟨t,stop⟩ := hfit.stopped hδ
  obtain ⟨V,hV,total⟩ := stop.evidence_original measurable_score hb
  obtain ⟨W,hW,post⟩ := stop.posterior_original measurable_score measurable_score hb
  refine ⟨t,V,W,stop,hV,hW,?_⟩
  intro C hC
  have hc : D.TracksWeight C reference := by
    rcases hC with rfl | rfl
    · exact hfit.fitted
    · exact hfit.reference
  have hZ : (∫ x, score x ∂prior) = 5/4 := by rw [prior_mean]; norm_num [score]
  have hP : (∫ x, score x * score x ∂prior) / (∫ x, score x ∂prior) = 9/5 := by
    rw [hZ,prior_mean]
    norm_num [score]
  rw [← hZ, ← hP]
  exact ⟨total C hc,post C hc⟩

end Atoms

open TwinPeaks in
/-- The same implementation crosses before, at and after the split,
then at and after loss of the lower component. At the middle cut the
proposed bridge probability uses the next weight after the fitted stop. -/
theorem two_peaks (hm : 0 < m) :
    ∃ (D : Lift (Plateau.witness m hm) unitDraw (RandomRank.scoreRank unitDraw score) (walks m))
      (a b c d e : ℝ), 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 0 < e ∧
      D.MixComparison score mixFit mixClock ∧
      D.MixStopped score mixClock a (-Real.log (31/32)) ∧
      D.MixStopped score mixClock b (-Real.log (15/16)) ∧
      D.MixStopped score mixClock c (-Real.log (3/4)) ∧
      D.MixStopped score mixClock d (-Real.log (1/4)) ∧
      D.MixStopped score mixClock e (-Real.log (3/16)) ∧
      Icc (1/24:ℝ) (2/3) ⊆ (fun s => (mixClock s : ℝ)) '' Icc 0 (Real.log 4) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => targetLaw (Plateau.witness m hm) unitDraw n
        {ζ | ∃ (j : Fin m) (x : ℝ), x ∈ Ioo (1/8:ℝ) (3/8) ∪ Ioo (5/8) (7/8) ∧
          ε ≤ |(Mix.kernel (D.nextWeight mixFit n ζ (D.mixed.targetIndex mixFit score c n ζ))
            (fun i => walks m i j) x
            ({y | 4 < score y} \ connectedComponentIn {y | 4 < score y} x)).toReal - 41/144|})
          atTop (𝓝 0) := by
  obtain ⟨D,h,all⟩ := physical_mixture hm
  obtain ⟨a,ha,sa⟩ := all (13/4) (by norm_num) (by norm_num)
  obtain ⟨b,hb,sb⟩ := all (7/2) (by norm_num) (by norm_num)
  obtain ⟨c,hc,sc⟩ := all 4 (by norm_num) (by norm_num)
  obtain ⟨d,hd,sd⟩ := all 5 (by norm_num) (by norm_num)
  obtain ⟨e,he,se⟩ := all (21/4) (by norm_num) (by norm_num)
  rw [above_low] at sa
  rw [above_saddle] at sb
  rw [above_four] at sc
  rw [above_five] at sd
  rw [above_high] at se
  exact ⟨D,a,b,c,d,e,ha,hb,hc,hd,he,h,sa,sb,sc,sd,se,mixClock_range D,
    mix_bridge_stopped D sc⟩

open CurvedRidge in
/-- A nonconvex cut and a deterministic clock reaching an endpoint. -/
theorem band (hm : 0 < m) :
    ¬ Convex ℝ (CurvedRidge.band (1/128) ∩ Ioo 0 1 ×ˢ Ioo 0 1) ∧
    (∀ᵐ p ∂prior, RandomRank.scoreRank prior score p < r (bandTime (1/128)) ↔
      p ∈ CurvedRidge.band (1/128)) ∧
    ∃ (D : Lift (Plateau.witness m hm) prior (RandomRank.scoreRank prior score) (axes m))
      (δ : ℝ), 0 < δ ∧ D.MixComparison score mixFit mixClock ∧
      D.MixStopped score mixClock δ (bandTime (1/128)) ∧
      ∀ s : ℝ, 0 ≤ s → ((mixClock s : ℝ) = 1 ↔ bandTime (1/8) ≤ s) := by
  obtain ⟨D,h,all⟩ := physical_mixture hm
  obtain ⟨δ,hδ,stop⟩ := all (1/128) (by norm_num) (by norm_num)
  exact ⟨not_convex_band (by norm_num) (by norm_num),native_cut (by norm_num),
    D,δ,hδ,h,stop,fun _ hs => mixClock_one_iff hs⟩

open CurvedRidge in
/-- The fitted covariance has rank at most one. At this stopping time the
fluid trace first vanishes, and the weight jumps from one to one half.
Inference at the jump only uses tracking away from the jump. -/
theorem zero_trace (hm : 0 < m) :
    ∃ (D : Lift (Plateau.witness m hm) prior (RandomRank.scoreRank prior score) (axes m))
      (δ V : ℝ), 0 < δ ∧ 0 ≤ V ∧ D.MixStopped score rawClock δ (bandTime (1/8)) ∧
      (∀ s : ℝ, 0 ≤ s → (rawClock s : ℝ) = if s < bandTime (1/8) then 1 else 1/2) ∧
      (∀ s > bandTime (1/8), ∀ p : ℕ, Tendsto (fun n => population n ^ p *
        (targetLaw (Plateau.witness m hm) prior n).real
          {ζ | ∃ k ≥ completed n s, (D.nextWeight CurvedRidge.rawFit n ζ k : ℝ) ≠ 1/2}) atTop (𝓝 0)) ∧
      ∀ C, C = CurvedRidge.rawFit ∨ C = clock (ℝ × ℝ) rawClock →
        Mix.Report (targetLaw (Plateau.witness m hm) prior)
          (fun n ζ => D.mixed.targetTotal C n ζ (D.mixed.targetIndex C score δ n ζ) score)
          (∫ y, score y ∂prior) V := by
  obtain ⟨D,h,all⟩ := physical_raw hm
  obtain ⟨δ,hδ,stop⟩ := all (1/8) (by norm_num) (by norm_num)
  obtain ⟨V,hV,both⟩ := stop.total measurable_score score_bound
  refine ⟨D,δ,V,hδ,hV,stop,fun _ hs => rawClock_eq hs,fun _ hs => raw_half_rate D hs,?_⟩
  rintro C (rfl | rfl)
  · exact both _ h.fitted
  · exact both _ h.reference

end MixTargets

#print axioms MixTargets.posterior_pair
#print axioms MixTargets.atomless
#print axioms MixTargets.consistent_time
#print axioms MixTargets.covariance_deadlines
#print axioms MixTargets.Atoms.paired_reports
#print axioms MixTargets.two_peaks
#print axioms MixTargets.band
#print axioms Mix.scoreCLT
#print axioms Mix.atomlessCLT
#print axioms Mix.product_lipschitz
#print axioms Mix.family_close
#print axioms Mix.envelope
#print axioms Mix.draw_law
#print axioms Mix.someCoinDiff_prob
#print axioms Menu.Lift.mixed_birth_interval
#print axioms Menu.Lift.mixed_stable_ae
#print axioms Menu.Lift.mixed_augmented_draw_law
#print axioms Menu.Lift.TracksWeight.follows
#print axioms Menu.Lift.posterior_limit_of_common
#print axioms Menu.Lift.fit_weight_stopped
#print axioms Menu.Lift.covariance_weight_stopped_L2
#print axioms Menu.Lift.Stopped.posterior_deadline
#print axioms Menu.Lift.Stopped.total_deadline
#print axioms Menu.Lift.Stopped.evidence_original
#print axioms Menu.Lift.Stopped.posterior_original
#print axioms TwinPeaks.physical_mixture
#print axioms TwinPeaks.mix_bridge_stopped
#print axioms CurvedRidge.physical_mixture
#print axioms MixTargets.zero_trace
#print axioms Menu.Lift.MixInference.compare_ae
#print axioms Menu.Lift.MixInference.compare_raw_L2
#print axioms Menu.Lift.mix_clear_native_rate
#print axioms Menu.Lift.raw_flat_rate
#print axioms CurvedRidge.physical_raw
#print axioms CurvedRidge.raw_half_rate
