-- Acceptance checks using only the public import.
import ParticleExtensions

noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
namespace PriorTargets
open ParticleReview.Conull

variable {d m : ℕ} {κ δ t : ℝ}

/-- One variance works for either algorithm and for all consistent index choices. -/
theorem total (M : Model d) (hκ : 0 < κ) (ht : 0 ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
      ∀ K : ∀ n, Noise M.toSamplerData n → ℕ, (∀ n, Measurable (K n)) →
      (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
        {ω | ε ≤ |(K n ω : ℝ) / population n - t|}) atTop (𝓝 0)) →
      TendstoInDistribution (fun n ω => Real.sqrt (population n) *
        (A.markedTotal n ω (K n ω) f - ∫ x, f x ∂M.prior)) atTop id (runLaw M.toSamplerData)
        (gaussianReal 0 V.toNNReal) :=
  adaptiveBorelTotalCLT M hκ ht hf hb

/-- A two-valued likelihood with a zero plateau and a maximum plateau. -/
def stepScore (x : ℝ) : ℝ := if x ∈ Ioo (0:ℝ) (1/4) then 4 else 0

theorem measurable_step : Measurable stepScore :=
  Measurable.ite measurableSet_Ioo measurable_const measurable_const

theorem step_nonneg (x : ℝ) : 0 ≤ stepScore x := by
  unfold stepScore
  split <;> norm_num

theorem step_bound : ∃ B : ℝ, ∀ x, |stepScore x| ≤ B := by
  refine ⟨4, fun x => ?_⟩
  unfold stepScore
  split <;> norm_num

theorem quarter : (unitDraw {x | 0 < stepScore x}).toReal = 1/4 := by
  have h : {x | 0 < stepScore x} = Ioo (0:ℝ) (1/4) := by
    ext x
    simp only [stepScore,Set.mem_ofPred_eq]
    split <;> simp_all
  have hs : Ioo (0:ℝ) (1/4) ⊆ Ioo (0:ℝ) 1 := fun _ hx => ⟨hx.1,by linarith [hx.2]⟩
  rw [h,← measureReal_def,unitDraw,measureReal_restrict_apply' measurableSet_Ioo,
    inter_eq_self_of_subset_left hs,Real.volume_real_Ioo]
  norm_num

theorem step_evidence : (∫ x, stepScore x ∂unitDraw) = 1 := by
  have he : stepScore = {x | 0 < stepScore x}.indicator (fun _ => (4:ℝ)) := by
    ext x
    simp only [Set.indicator,Set.mem_ofPred_eq,stepScore]
    split <;> norm_num
  rw [he,integral_indicator (measurableSet_lt measurable_const measurable_step),
    setIntegral_const,measureReal_def,quarter,smul_eq_mul]
  norm_num

theorem zero_initial (n : ℕ) :
    (Measure.pi fun _ : Label n => unitDraw).real (RandomRank.zeroCloud stepScore n) =
      (3/4:ℝ) ^ (n+2) := by
  rw [RandomRank.real_zeroCloud unitDraw measurable_step step_nonneg,quarter]
  norm_num

/-- Start on the entire prior, including the zero plateau. -/
theorem step_law (ht : 0 < m) :
    ∃ (e : Point 2 → ℝ × ℝ) (G : Set (Point 2)),
      RandomEncoding (Plateau.witness m ht) unitDraw stepScore e G ∧
      ∀ {κ δ : ℝ}, 0 < κ → 0 < δ →
        ∃ t, FullPriorStop (Plateau.witness m ht) unitDraw stepScore (fun x => (e x).1) κ δ t :=
  adaptiveFullPriorCLT unitDraw measurable_step step_nonneg step_bound (by rw [quarter]; norm_num) ht

theorem step_evidence_clt (ht : 0 < m) (hκ : 0 < κ) (hδ : 0 < δ) :
    let M := Plateau.witness m ht
    ∃ (e : Point 2 → ℝ × ℝ) (G : Set (Point 2)), RandomEncoding M unitDraw stepScore e G ∧
      ∃ V : ℝ, 0 ≤ V ∧ ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
      let f := stepScore ∘ (fun x => (e x).1)
      let Y := A.zeroObserved f δ f
      Tendsto (fun n => runLaw M.toSamplerData n {ω | ¬ A.zeroHit f δ n ω}) atTop (𝓝 0) ∧
      TendstoInDistribution (fun n ω => Real.sqrt (population n) * (Y n ω - 1))
        atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) ∧
      Tendsto (fun n => Real.sqrt (population n) *
        ((∫ ω, Y n ω ∂runLaw M.toSamplerData n) - 1)) atTop (𝓝 0) ∧
      Tendsto (fun n => population n * variance (Y n) (runLaw M.toSamplerData n)) atTop (𝓝 V) := by
  intro M
  obtain ⟨e,G,h,law⟩ := step_law ht
  obtain ⟨s,stop⟩ := law hκ hδ
  obtain ⟨V,hV,both⟩ := stop.total measurable_step step_bound
  refine ⟨e,G,h,V,hV,?_⟩
  intro A hA f Y
  have htotal := (both A hA).2
  rw [step_evidence] at htotal
  exact ⟨stop.miss A hA,htotal⟩

open ParticleReview.RandomRank

private theorem four_total {M : Model d} (A : AdaptiveRule M) (n : ℕ)
    (ω : Noise M.toSamplerData n) (g : Point d → ℝ)
    (hl : ∀ k i, g (A.live n ω k i) = 4) (hd : ∀ j, g (A.deleted n ω (j+1)) = 4) (k : ℕ) :
    A.markedTotal n ω k g = 4 := by
  have live : A.liveMean n ω k g = 4 := by
    simp only [AdaptiveRule.liveMean,hl,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
    field_simp
  rw [AdaptiveRule.markedTotal,live,AdaptiveRule.markedDeadSum]
  simp only [hd,← Finset.sum_mul,sum_eventWeight]
  ring

/-- The conditional total is almost surely four. The scaled variance
of the corrected estimator converges to three from the pilot alone. -/
theorem step_pilot_variance (ht : 0 < m) (hκ : 0 < κ) (hδ : 0 < δ) :
    let M := Plateau.witness m ht
    letI : IsProbabilityMeasure (positivePrior unitDraw stepScore) :=
      positivePrior_probability unitDraw (by rw [quarter]; norm_num)
    ∃ (e : Point 2 → ℝ × ℝ) (G : Set (Point 2))
      (h : RandomEncoding M (positivePrior unitDraw stepScore) (positiveScore stepScore) e G),
      ∀ A : AdaptiveRule M, A = rawRule M κ ∨ A = rawOracleRule M κ →
        let g := positiveSupportPayoff h step_bound
        let Y := g.adaptiveObserved A hδ g.value
        let R := fun n => (Measure.infinitePi fun _ : ℕ => unitDraw).prod (runLaw M.toSamplerData n)
        let Z := fun n (p : (ℕ → ℝ) × Noise M.toSamplerData n) =>
          supportPilot (positiveSet stepScore) n p.1 * Y n p.2
        (∀ n, ∀ᵐ ω ∂runLaw M.toSamplerData n, Y n ω = 4) ∧
        Tendsto (fun n => population n * variance (Z n) (R n)) atTop (𝓝 3) := by
  intro M
  have hm : 0 < (unitDraw {x | 0 < stepScore x}).toReal := by rw [quarter]; norm_num
  obtain ⟨e,G,h,hpos,law⟩ := adaptiveStoppedSupportCLT unitDraw measurable_step
    step_nonneg step_bound hm ht hκ
  obtain ⟨s,_,_,_,w,_,both⟩ := law hδ
  refine ⟨e,G,h,?_⟩
  intro A hA g Y R Z
  obtain ⟨hlive,_,_,_,_,_,_,hvar,_,_,_,_,hZ⟩ := both A hA
  have hgood (x) (hx : x ∈ G) : g.value x = 4 := by
    have hscore := hpos x hx
    change positiveScore stepScore (e x).1 = 4
    rw [positiveScore_of_pos hscore]
    unfold stepScore at hscore ⊢
    split
    · rfl
    · rename_i hn
      rw [ite_eq_right hn] at hscore
      exact False.elim ((lt_irrefl _) hscore)
  have hy (n : ℕ) : ∀ᵐ ω ∂runLaw M.toSamplerData n, Y n ω = 4 := by
    filter_upwards [hlive n] with ω hω
    exact four_total A n ω g.value (fun k i => hgood _ ((hω k).1 i))
      (fun j => hgood _ (hω j).2.2) (g.adaptiveIndex A hδ n ω)
  refine ⟨hy,?_⟩
  have hzero : Tendsto (fun n => population n * variance (Y n) (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr
    intro n
    have he : Y n =ᵐ[runLaw M.toSamplerData n] (fun _ => 4) := hy n
    rw [variance_congr he,variance_eq_integral aemeasurable_const]
    simp
  have hw := tendsto_nhds_unique hvar hzero
  have hv : (∫ x, positiveScore stepScore x ∂positivePrior unitDraw stepScore)^2 *
      ((unitDraw (positiveSet stepScore)).toReal * (1 - (unitDraw (positiveSet stepScore)).toReal)) +
      (unitDraw (positiveSet stepScore)).toReal^2 * w = 3 := by
    rw [hw,positiveScore_integral unitDraw measurable_step step_nonneg hm,step_evidence,quarter,
      show (unitDraw (positiveSet stepScore)).toReal = 1/4 from quarter]
    ring
  rw [← hv]
  exact hZ

end PriorTargets

#print axioms PriorTargets.step_evidence_clt
#print axioms PriorTargets.step_pilot_variance
#print axioms ParticleReview.adaptiveBorelTotalLaw
#print axioms ParticleReview.Conull.adaptivePriorCLT
#print axioms ParticleReview.Conull.adaptiveFullPriorCLT
#print axioms ParticleReview.RandomRank.stoppedSupportCLT
#print axioms ParticleReview.RandomRank.adaptiveStoppedSupportCLT
#print axioms ParticleReview.TwinPeaks.adaptive_examples
#print axioms ParticleReview.CurvedRidge.adaptive_thin

#print axioms ParticleReview.Conull.FullPriorStop.deadline
