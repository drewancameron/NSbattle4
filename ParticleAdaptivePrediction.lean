module

public import ParticleAdaptive
public import ParticleAdaptivePair
public import ParticleAdaptiveSurvivorBound
import RefreshDrift
import EvidenceProjection
import FluidWeakEquation

/-! # Target A. Physical prediction comparison on a single cloud

At birth k+1, use the realised cut, order and all N−1 survivor slots
twice. Only the walk changes. For a uniform difference bound b we apply
G3.33 to that difference and the zero test by exact strict-cut balance.
The resulting linear fluid term, the full shell atom and the deletion
correction all retain the factor b. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling EvidenceBounds
namespace ParticleReview.AdaptiveRule
variable {d m : ℕ} {M : Model d} (S : AdaptiveRule M) {P : Type} (W : WalkFamily M P)

def predictionGap (c C κ : ℝ) (n k : ℕ) (f : Point d → ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  let X := S.live n ω k
  let o := (ω.2 k).1
  let R := (oracleRule M c C κ).select n k X o
  Real.sqrt (population n) * |S.predict n k f ω - survivorRefreshMean M R.moves X o f|

def predictionMax (c C κ : ℝ) (n : ℕ) (H : ℝ) (f : Point d → ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k : Fin (completed n H + 1) =>
    S.predictionGap c C κ n k f ω

theorem measurable_predictionGap (c C κ : ℝ) (n k : ℕ) {f : Point d → ℝ} (hf : BB f) :
    Measurable (S.predictionGap c C κ n k f) := by
  let p (ω : Noise M.toSamplerData n) := (S.live n ω k,(ω.2 k).1)
  have hm : Measurable p :=
    (S.measurable_live n k).prodMk (((measurable_pi_apply k).comp measurable_snd).fst)
  have h (A : AdaptiveRule M) : Measurable (fun ω =>
      survivorRefreshMean M (A.select n k (p ω).1 (p ω).2).moves (p ω).1 (p ω).2 f) := by
    simp_rw [← A.integral_survivorKernel n k _ _ _ hf.meas hf.bound.choose_spec]
    exact (hf.meas.stronglyMeasurable.integral_kernel (κ := A.survivorKernel n k)).measurable.comp hm
  exact (continuous_abs.measurable.comp ((h S).sub (h (oracleRule M c C κ)))).const_mul _

theorem measurable_predictionMax (c C κ : ℝ) (n : ℕ) (H : ℝ) {f : Point d → ℝ} (hf : BB f) :
    Measurable (S.predictionMax c C κ n H f) := by
  let Z (k : Fin (completed n H + 1)) := S.predictionGap c C κ n k f
  have hm (k) : Measurable (Z k) := S.measurable_predictionGap c C κ n k hf
  convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hm i) using 1
  funext ω
  exact (Finset.sup'_apply Finset.univ_nonempty Z ω).symm

theorem predictionMax_nonneg (c C κ : ℝ) (n : ℕ) (H : ℝ) (f : Point d → ℝ)
    (ω : Noise M.toSamplerData n) : 0 ≤ S.predictionMax c C κ n H f ω :=
  Finset.le_sup'_of_le _ (Finset.mem_univ (0 : Fin (completed n H+1)))
    (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))

theorem predictionMax_le (c C κ : ℝ) (n : ℕ) (H : ℝ) (f : Point d → ℝ)
    (ω : Noise M.toSamplerData n) {B : ℝ} (h : ∀ k ≤ completed n H, S.predictionGap c C κ n k f ω ≤ B) :
    S.predictionMax c C κ n H f ω ≤ B :=
  Finset.sup'_le _ _ fun k _ => h k (Nat.le_of_lt_succ k.2)

theorem predictionMax_mul (c C κ : ℝ) (n : ℕ) (H : ℝ) {f : Point d → ℝ} (_hf : BB f) (a : ℝ) :
    S.predictionMax c C κ n H (fun x => a*f x) = |a| • S.predictionMax c C κ n H f := by
  funext ω
  rw [Pi.smul_apply,smul_eq_mul,predictionMax,predictionMax,Finset.mul₀_sup' (abs_nonneg _)]
  congr 1
  funext k
  simp only [predictionGap,predict,survivorRefreshMean,refreshProduct_const_mul,
    ← Finset.mul_sum, mul_div_assoc,← mul_sub,abs_mul]
  ring

/-- The difference of the two predictions is a single survivor average
with the same cut and law for choosing the seed. -/
theorem predictionGap_eq (c C κ : ℝ) (n k : ℕ) (f : Point d → ℝ) (ω : Noise M.toSamplerData n) :
    let X := S.live n ω k
    let o := (ω.2 k).1
    let Q := S.select n k X o
    let R := (oracleRule M c C κ).select n k X o
    let g := adaptiveDifference Q R (S.currentMass n ω k) f
    S.predictionGap c C κ n k f ω = Real.sqrt (population n) * |S.survivorMean n k ω g| := by
  simp only [predictionGap,predict,survivorRefreshMean,survivorMean,adaptiveDifference,
    ← S.mass_deleted_succ n ω k,Finset.sum_sub_distrib,sub_div]
  rfl

theorem predictionGap_le (c C κ : ℝ) (n k : ℕ) (ω : Noise M.toSamplerData n)
    (hrev : (S.select n k (S.live n ω k) (ω.2 k).1).Reversible)
    {H : ℝ} (hH : 0 ≤ H) (hk : k ≤ completed n H)
    {f : Point d → ℝ} (hf : BB f) {b : ℝ}
    (hb : ∀ x, |adaptiveDifference (S.select n k (S.live n ω k) (ω.2 k).1)
      ((oracleRule M c C κ).select n k (S.live n ω k) (ω.2 k).1) (S.currentMass n ω k) f x| ≤ b) :
    let t := (k:ℝ) / population n
    let q := S.currentMass n ω k
    let Q := S.select n k (S.live n ω k) (ω.2 k).1
    let R := (oracleRule M c C κ).select n k (S.live n ω k) (ω.2 k).1
    S.predictionGap c C κ n k f ω ≤
      |S.centeredRecord n ω t (cutTest M q (adaptiveDifference Q R q f))| +
      b * (2 * Real.exp H * S.strictCutError n ω t +
        Real.sqrt (population n) * S.historicalAtomMaximum n ⌈population n*H⌉₊ ω +
        2 / Real.sqrt (population n)) := by
  intro t q Q R
  let g := adaptiveDifference Q R q f
  let N := population n
  let A := S.survivorMean n k ω g
  let L := S.liveMean n ω k g
  let U := S.recordMean n ω k (cutTest M q g)
  let Z := fluidRecordMean M t (cutTest M q g)
  let Y := S.historicalAtomMaximum n ⌈N*H⌉₊ ω
  have hN : 0 < N := by unfold N population; positivity
  have hr := Real.sqrt_pos.mpr hN
  have hb₀ := (abs_nonneg _).trans (hb 0)
  have ht : t ∈ Icc 0 H := survivor_grid_mem hH hk
  have hg : completed n t = k := completed_grid n k
  have hq := S.scaled_currentMass_sub_r_le_strictCutError n ω ht.1
  rw [hg] at hq
  have hq₀ : 0 ≤ S.strictCutError n ω t := (mul_nonneg hr.le (abs_nonneg _)).trans hq
  have hzero : (∫ x in {x | M.mass x < q}, g x ∂M.prior) = 0 := by
    rw [← integral_indicator (measurableSet_lt M.measurable_mass measurable_const)]
    exact adaptiveDifference_zero Q R hrev (gaussianSchedule_reversible M _) q hf
  have hZ : Real.sqrt N * |Z| ≤ b * (2 * Real.exp H * S.strictCutError n ω t) := by
    have h := abs_fluidRecordMean_inflow_sub_live_le_of_setIntegral M ht.1
      (S.currentMass_bounds n ω k) (f := fun _ => 0) measurable_const (fun _ => by simpa using hb₀)
      (adaptiveDifference_bb Q R q hf).meas hb (by simpa using hzero)
    have hz : fluidLiveMean M t (fun _ => 0) = 0 := by simp [fluidLiveMean,cutTest]
    rw [hz,sub_zero] at h
    apply (mul_le_mul_of_nonneg_left h hr.le).trans
    rw [mul_left_comm, mul_comm (2 * Real.exp t),mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2*Real.exp t)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht.2) zero_le_two) hq₀)) hb₀
  have hU : Real.sqrt N * |U-Z| = |S.centeredRecord n ω t (cutTest M q g)| := by
    have he : population n * t = k := mul_div_cancel₀ _ hN.ne'
    simp only [centeredRecord,recordAt,he,hg,sub_self,ite_true,abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rfl
  have hL : |L-U| ≤ Y*b := by
    have he := S.liveMean_eq_recordMean_cut_add_boundary n ω k g
    change L = U + _ at he
    rw [he,add_sub_cancel_left]
    exact (S.abs_live_boundary_le_record_atom n ω k q hb).trans (mul_le_mul_of_nonneg_right
      (S.recordMean_le_historicalAtomMaximum n _ ω (hk.trans (Nat.floor_le_ceil _)) q) hb₀)
  have hA : Real.sqrt N * |A-L| ≤ b * (2/Real.sqrt N) := by
    apply (mul_le_mul_of_nonneg_left (S.abs_survivorMean_sub_liveMean n k ω hb) hr.le).trans_eq
    change Real.sqrt N * (2*b/N) = _
    field_simp
    rw [Real.sq_sqrt hN.le]
    ring
  have htot : |A| ≤ |A-L| + |L-U| + |U-Z| + |Z| := by
    conv_lhs => rw [show A = A-L+(L-U)+(U-Z)+Z by ring]
    exact (abs_add_le ..).trans (add_le_add_left ((abs_add_le ..).trans
      (add_le_add_left (abs_add_le ..) _)) _)
  rw [S.predictionGap_eq]
  change Real.sqrt N * |A| ≤ |S.centeredRecord n ω t (cutTest M q g)| +
    b * (2 * Real.exp H * S.strictCutError n ω t + Real.sqrt N * Y + 2 / Real.sqrt N)
  linarith only [hU,hA,hZ,mul_le_mul_of_nonneg_left hL hr.le,mul_le_mul_of_nonneg_left htot hr.le]

/-- Exact linearity of the physical centered record for bounded measurable tests. -/
theorem centeredRecord_sub_bounded (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (_ht : 0 ≤ t) {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    {B C : ℝ} (bf : ∀ x, |f x| ≤ B) (bg : ∀ x, |g x| ≤ C) :
    S.centeredRecord n ω t (fun x => f x - g x) =
      S.centeredRecord n ω t f - S.centeredRecord n ω t g := by
  have hsub (μ : Measure (Point d)) [IsFiniteMeasure μ] :
      (∫ x, f x - g x ∂μ) = (∫ x, f x ∂μ) - ∫ x, g x ∂μ :=
    integral_sub (.of_bound hf.aestronglyMeasurable _ (ae_of_all _ bf))
      (.of_bound hg.aestronglyMeasurable _ (ae_of_all _ bg))
  unfold centeredRecord
  rw [← integral_fluidRecordLaw, ← integral_fluidRecordLaw M t f, ← integral_fluidRecordLaw M t g,
    hsub]
  simp only [recordAt,recordMean,liveMean,Finset.sum_sub_distrib]
  split <;> ring

private theorem cutDifference_eq {F : Fin m → Point d → ℝ} (i : Fin m)
    (p r : P) (q : Icc (0:ℝ) 1) :
    cutTest M q (adaptiveDifference (W.schedule p) (W.schedule r) q (F i)) =
      fun x => W.wordOrbitTest F (⟨i,[(p,.inflow q)],le_rfl⟩ : WalkOrbitIndex P m 1) x -
        W.wordOrbitTest F (⟨i,[(r,.inflow q)],le_rfl⟩ : WalkOrbitIndex P m 1) x := by
  funext x
  by_cases h : M.mass x < q <;>
    simp [WalkFamily.wordOrbitTest, WalkFamily.wordTest,refreshWordTest,cutTest,adaptiveDifference,h]

/-- The full family controls the complementary event, where the fitted
and oracle matrices may be far apart. -/
theorem predictionGap_word_le (c C κ : ℝ) (n k : ℕ) (ω : Noise M.toSamplerData n)
    {H : ℝ} (hH : 0 ≤ H) (hk : k ≤ completed n H)
    {F : Fin m → Point d → ℝ} (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    (i : Fin m) {p r : P}
    (hp : S.select n k (S.live n ω k) (ω.2 k).1 = W.schedule p)
    (hr : (oracleRule M c C κ).select n k (S.live n ω k) (ω.2 k).1 = W.schedule r) :
    ∃ z z' : WalkOrbitIndex P m 1,
      S.predictionGap c C κ n k (F i) ω ≤
        |S.centeredRecord n ω ((k:ℝ)/population n) (W.wordOrbitTest F z)| +
        |S.centeredRecord n ω ((k:ℝ)/population n) (W.wordOrbitTest F z')| +
        2 * (2 * Real.exp H * S.strictCutError n ω ((k:ℝ)/population n) +
          Real.sqrt (population n) * S.historicalAtomMaximum n ⌈population n*H⌉₊ ω +
          2 / Real.sqrt (population n)) := by
  let q : Icc (0:ℝ) 1 := ⟨S.currentMass n ω k,S.currentMass_bounds n ω k⟩
  let z : WalkOrbitIndex P m 1 := ⟨i,[(p,.inflow q)],le_rfl⟩
  let z' : WalkOrbitIndex P m 1 := ⟨i,[(r,.inflow q)],le_rfl⟩
  refine ⟨z,z',?_⟩
  have h := S.predictionGap_le c C κ n k ω (by rw [hp]; exact W.reversible p)
    hH hk (f := F i) ⟨hF i,1,hB i⟩ (b := 2) (by
      intro x
      rw [hp,hr]
      exact (abs_sub _ _).trans ((add_le_add
        (abs_refreshProduct_le M _ (W.schedule p).markov_moves _ (hB i) x)
        (abs_refreshProduct_le M _ (W.schedule r).markov_moves _ (hB i) x)).trans_eq (by norm_num)))
  have hl := W.wordOrbitTest_properties hF hB z
  have hr' := W.wordOrbitTest_properties hF hB z'
  have he : cutTest M q (adaptiveDifference (W.schedule p) (W.schedule r) q (F i)) =
      fun x => W.wordOrbitTest F z x - W.wordOrbitTest F z' x :=
    cutDifference_eq W i p r q
  simp only [hp,hr] at h
  apply h.trans
  refine add_le_add_left ?_ _
  rw [he,S.centeredRecord_sub_bounded n ω (survivor_grid_mem hH hk).1 hl.1 hr'.1 hl.2 hr'.2]
  exact abs_sub ..

/-- On the near event the entire record term is a single paired test.
The same strict operator radius also controls the omitted terms. -/
theorem predictionGap_pair_le (c C κ : ℝ) (n k : ℕ) (ω : Noise M.toSamplerData n)
    {H : ℝ} (hH : 0 ≤ H) (hk : k ≤ completed n H)
    {F : Fin m → Point d → ℝ} (hF : ∀ i, Measurable (F i)) (hB : ∀ i x, |F i x| ≤ 1)
    (i : Fin m) {p r : P}
    (hp : S.select n k (S.live n ω k) (ω.2 k).1 = W.schedule p)
    (hr : (oracleRule M c C κ).select n k (S.live n ω k) (ω.2 k).1 = W.schedule r)
    {ε : ℝ} (hne : W.Close p r ε) :
    ∃ z : W.PairIndex m 0 ε,
      S.predictionGap c C κ n k (F i) ω ≤
        |S.centeredRecord n ω ((k:ℝ)/population n) (W.pairTest F z)| +
        ε * (2 * Real.exp H * S.strictCutError n ω ((k:ℝ)/population n) +
          Real.sqrt (population n) * S.historicalAtomMaximum n ⌈population n*H⌉₊ ω +
          2 / Real.sqrt (population n)) := by
  let q : Icc (0:ℝ) 1 := ⟨S.currentMass n ω k,S.currentMass_bounds n ω k⟩
  let z : W.PairIndex m 0 ε := ⟨i,p,r,q,hne,[],le_rfl⟩
  refine ⟨z,?_⟩
  have h := S.predictionGap_le c C κ n k ω (by rw [hp]; exact W.reversible p)
    hH hk (f := F i) ⟨hF i,1,hB i⟩ (b := ε) (by
      intro x
      rw [hp,hr]
      obtain ⟨b,hb,h⟩ := hne
      exact (h q (F i) (hF i) (hB i) x).trans hb.le)
  have he : cutTest M q (adaptiveDifference (W.schedule p) (W.schedule r) q (F i)) =
      W.pairTest F z := cutDifference_eq W i p r q
  simp only [hp,hr] at h
  rw [← he]
  exact h

end ParticleReview.AdaptiveRule
