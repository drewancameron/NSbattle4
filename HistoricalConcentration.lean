module

public import BirthPredictionMass
public import BirthBracket
public import Mathlib.Probability.Moments.Variance
import RecordTightness
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Pi

/-! # Exponential concentration of the historical record and birth variance (G3.8–12) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped BigOperators

namespace NestedSampling
variable {d : ℕ}

private theorem scaled_recordMean_eq (M : Model d) (n k : ℕ) (ω : Noise M.toSamplerData n)
    (f : Point d → ℝ) :
    population n * recordMean M n ω k f =
      (∑ i, f (ω.1 i)) + ∑ j ∈ Finset.range k, f (birth M.toSamplerData n ω (j+1)) := by
  simp [recordMean, liveMean, live, population, mul_add, mul_div_cancel₀, ne_of_gt (by positivity : 0 < (n+2:ℝ))]

private theorem measurable_scaled_recordMean (M : Model d) (n k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) :
    Measurable[completedFiltration M.toSamplerData n k]
      (fun ω => population n * recordMean M n ω k f) := by
  let D := M.toSamplerData
  simp_rw [scaled_recordMean_eq]
  have hInit : Measurable[completedFiltration D n k] (fun ω : Noise D n => ω.1) :=
    (comap_measurable (completedHistory D n k)).fst
  apply Measurable.add (Finset.measurable_fun_sum _ fun i _ => hf.comp ((measurable_pi_apply i).comp hInit))
  apply Finset.measurable_fun_sum
  intro j hj
  have hX := (measurable_live_deletionHistory D n j).mono (deletionSigma_le_completed_succ D n j) le_rfl
  have he : Measurable[completedFiltration D n (j+1)] (fun ω : Noise D n => ω.2 j) :=
    ((measurable_pi_apply (Fin.last j)).comp measurable_snd).comp
      (comap_measurable (completedHistory D n (j+1)))
  have hbirth := @measurable_eventBirth d n (Noise D n) (completedFiltration D n (j+1))
    D _ _ _ hX he ((measurable_victim D n).comp (hX.prodMk he.fst))
  exact hf.comp (hbirth.mono ((completedFiltration D n).mono (Finset.mem_range.mp hj)) le_rfl)

private theorem integrable_exp_recordMean (M : Model d) (n k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, f x ≤ B) :
    Integrable (fun ω => exp (population n * recordMean M n ω k f)) (runLaw M.toSamplerData n) := by
  apply Integrable.of_bound ((measurable_scaled_recordMean M n k hf).mono
    ((completedFiltration M.toSamplerData n).le k) le_rfl).exp.aestronglyMeasurable (exp ((population n+k)*B))
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp, scaled_recordMean_eq]
  have h := add_le_add (Finset.sum_le_sum (s := (Finset.univ : Finset (Label n))) fun i _ => hb (ω.1 i))
    (Finset.sum_le_sum (s := Finset.range k) fun j _ => hb (birth M.toSamplerData n ω (j+1)))
  simpa [Label, population, nsmul_eq_mul, add_mul] using h

/-- G3.8, conditional on the actual deletion order of event k+1. -/
theorem condExp_exp_recordMean_succ (M : Model d) (n k : ℕ) {g : Point d → ℝ}
    (hg : Measurable g) {B : ℝ} (hb : ∀ x, g x ≤ B) :
    let D := M.toSamplerData
    (runLaw D n)[fun ω => exp (population n * recordMean M n ω (k+1) g) | deletionSigma D n k]
      =ᵐ[runLaw D n] fun ω => exp (population n * recordMean M n ω k g) *
        (1 + survivorBirthMean D (live D n ω k) (ω.2 k).1 (fun x => exp (g x) - 1)) := by
  intro D
  let μ := runLaw D n
  let F := deletionSigma D n k
  let A (ω : Noise D n) := exp (population n * recordMean M n ω k g)
  let b (ω : Noise D n) := exp (g (birth D n ω (k+1))) - 1
  have hF := (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)
  have hA : Measurable[F] A :=
    ((measurable_scaled_recordMean M n k hg).mono (completed_le_deletionSigma D n k) le_rfl).exp
  have hAi : Integrable A μ := integrable_exp_recordMean M n k hg hb
  have hsub (x) : |exp (g x) - 1| ≤ exp B + 1 :=
    (abs_sub _ _).trans (by simp [abs_of_pos (exp_pos _), exp_le_exp.mpr (hb x)])
  have hbi : Integrable b μ := (borelBirthLaw D n k _ (hg.exp.sub measurable_const) ⟨_, hsub⟩).2.1
  have heq : (fun ω => exp (population n * recordMean M n ω (k+1) g)) = A + A*b := by
    funext ω
    simp only [Pi.add_apply, Pi.mul_apply, A, b, scaled_recordMean_eq, Finset.sum_range_succ,
      ← add_assoc, exp_add]
    ring
  rw [heq]
  have hAbi : Integrable (A*b) μ := by
    have hi := integrable_exp_recordMean M n (k+1) hg hb
    rw [heq] at hi
    simpa using hi.sub hAi
  filter_upwards [condExp_add hAi hAbi F, condExp_mul_of_stronglyMeasurable_left
    hA.stronglyMeasurable hAbi hbi, condExp_birth D n k _ (hg.exp.sub measurable_const) ⟨_, hsub⟩]
    with ω ha hm hp
  change μ[A + A*b | F] ω = A ω * (1 + _)
  rw [ha, Pi.add_apply, condExp_of_stronglyMeasurable hF hA.stronglyMeasurable hAi, hm, Pi.mul_apply]
  change μ[b | F] ω = _ at hp
  rw [hp, mul_add, mul_one]
  rfl

private def historyTilt (M : Model d) (n : ℕ) (g : Point d → ℝ) (x : Point d) : ℝ :=
  g x + ((attemptEnvelope M)^[M.T] (fun y => exp (g y) - 1)) x / (n+1 : ℝ)

/-- The one-event exponential estimate in G3.8, with the uniform positive comparison kernel. -/
theorem condExp_exp_recordMean_succ_le (M : Model d) (n k : ℕ) {g : Point d → ℝ}
    (hg : Measurable g) (hpos : 0 ≤ g) {B : ℝ} (hb : ∀ x, g x ≤ B) :
    let D := M.toSamplerData
    (runLaw D n)[fun ω => exp (population n * recordMean M n ω (k+1) g) | deletionSigma D n k]
      ≤ᵐ[runLaw D n] fun ω => exp (population n * recordMean M n ω k (fun x =>
        g x + ((attemptEnvelope M)^[M.T] (fun y => exp (g y) - 1)) x / (n+1 : ℝ))) := by
  intro D
  let f (x : Point d) := exp (g x) - 1
  let E := (attemptEnvelope M)^[M.T] f
  have hf : Measurable f := hg.exp.sub measurable_const
  have hn : 0 ≤ f := fun x => sub_nonneg.mpr (one_le_exp_iff.mpr (hpos x))
  have hB (x) : |f x| ≤ exp B := by
    rw [abs_of_nonneg (hn x)]
    exact (sub_le_self _ zero_le_one).trans (exp_le_exp.mpr (hb x))
  have hN : 0 < population n := by unfold population; positivity
  filter_upwards [condExp_exp_recordMean_succ M n k hg hb] with ω he
  rw [he]
  let P := survivorBirthMean D (live D n ω k) (ω.2 k).1 f
  have hP : P ≤ population n * (recordMean M n ω k E / (n+1 : ℝ)) := by
    rw [mul_comm]
    exact (div_le_iff₀ hN).mp (survivorBirthMean_div_le_record M n k ω hf hn hB)
  calc
    _ ≤ exp (population n * recordMean M n ω k g) * exp P :=
      mul_le_mul_of_nonneg_left (by simpa only [add_comm] using add_one_le_exp P) (exp_pos _).le
    _ ≤ exp (population n * recordMean M n ω k g + population n * (recordMean M n ω k E / (n+1 : ℝ))) := by
      rw [← exp_add]
      exact exp_le_exp.mpr (add_le_add_right hP _)
    _ = _ := by
      congr 1
      change _ = population n * recordMean M n ω k (fun x => g x + E x / _)
      simp only [recordMean, liveMean, Finset.sum_add_distrib, ← Finset.sum_div, add_div]
      ring

private theorem exp_recordMean_zero (M : Model d) (n : ℕ) (g : Point d → ℝ) :
    (∫ ω, exp (population n * recordMean M n ω 0 g) ∂runLaw M.toSamplerData n) =
      (∫ x, exp (g x) ∂M.prior)^(n+2) := by
  simp_rw [scaled_recordMean_eq, Finset.range_zero, Finset.sum_empty, add_zero, Real.exp_sum]
  change (∫ ω, (fun X : Label n → Point d => ∏ i, exp (g (X i))) ω.1 ∂
    (Measure.pi fun _ : Label n => M.prior).prod (Measure.infinitePi fun _ : ℕ => eventLaw M.toSamplerData n)) = _
  rw [integral_fun_fst (fun X : Label n → Point d => ∏ i, exp (g (X i)))]
  simpa [Label] using (integral_fintype_prod_eq_pow (ι := Label n) (μ := M.prior) (fun x => exp (g x)))

private def tiltGrowth (M : Model d) (n : ℕ) : ℝ :=
  1 + 2 * (2 : ℝ)^M.T / (n+1 : ℝ)

private theorem tilt_estimates (M : Model d) (n : ℕ) {g : Point d → ℝ}
    (hg : Measurable g) (hn : 0 ≤ g) {B : ℝ} (hb : ∀ x, g x ≤ B) (hB : B ≤ 1) :
    Measurable (historyTilt M n g) ∧ 0 ≤ historyTilt M n g ∧
    (∀ x, historyTilt M n g x ≤ tiltGrowth M n * B) ∧
    (∫ x, historyTilt M n g x ∂M.prior) ≤ tiltGrowth M n * ∫ x, g x ∂M.prior := by
  let f (x : Point d) := exp (g x) - 1
  let E := (attemptEnvelope M)^[M.T] f
  have hf : Measurable f := hg.exp.sub measurable_const
  have hfn : 0 ≤ f := fun x => sub_nonneg.mpr (one_le_exp_iff.mpr (hn x))
  have hfg (x) : |f x| ≤ 2 * g x := by
    have h := Real.abs_exp_sub_one_le (x := g x) (by rw [abs_of_nonneg (hn x)]; exact (hb x).trans hB)
    simpa only [abs_of_nonneg (hn x)] using h
  have hfb (x) := (hfg x).trans (mul_le_mul_of_nonneg_left (hb x) zero_le_two)
  obtain ⟨hE, hEn, hEb⟩ := iterate_attemptEnvelope_properties M M.T hf hfn hfb
  have hgi : Integrable g M.prior := .of_bound hg.aestronglyMeasurable B
    (ae_of_all _ fun x => (abs_of_nonneg (hn x)).le.trans (hb x))
  have hEi : Integrable E M.prior := .of_bound hE.aestronglyMeasurable _ (ae_of_all _ hEb)
  have hfi : Integrable f M.prior := .of_bound hf.aestronglyMeasurable _ (ae_of_all _ hfb)
  have hπ : (∫ x, f x ∂M.prior) ≤ 2 * ∫ x, g x ∂M.prior := by
    rw [← integral_const_mul]
    exact integral_mono hfi (hgi.const_mul _) fun x => (le_abs_self _).trans (hfg x)
  refine ⟨hg.add (hE.div_const _), fun x => add_nonneg (hn x) (div_nonneg (hEn x) (by positivity)), ?_, ?_⟩
  · intro x
    exact (add_le_add (hb x) (div_le_div_of_nonneg_right ((le_abs_self _).trans (hEb x))
      (by positivity : 0 ≤ (n+1:ℝ)))).trans_eq (by unfold tiltGrowth; ring)
  · change (∫ x, g x + E x / (n+1 : ℝ) ∂M.prior) ≤ _
    rw [integral_add hgi (hEi.div_const _), integral_div, integral_iterate_attemptEnvelope M M.T hf hfn hfb]
    apply (add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hπ
      (by positivity : 0 ≤ (2:ℝ)^M.T)) (by positivity : 0 ≤ (n+1:ℝ))) _).trans_eq
    unfold tiltGrowth
    ring

/-- Through k completed events, the exponential estimate can be iterated whenever
the initial value of the backward norm envelope is at most one (G3.8–9). -/
private theorem record_exp_iterate (M : Model d) (n k : ℕ) {g : Point d → ℝ}
    (hg : Measurable g) (hn : 0 ≤ g) {B : ℝ} (hb : ∀ x, g x ≤ B)
    (hsmall : tiltGrowth M n ^ k * B ≤ 1) :
    (∫ ω, exp (population n * recordMean M n ω k g) ∂runLaw M.toSamplerData n) ≤
      exp (2 * population n * tiltGrowth M n ^ k * ∫ x, g x ∂M.prior) := by
  have hgrowth : 1 ≤ tiltGrowth M n := le_add_of_nonneg_right (by positivity)
  have hB0 : 0 ≤ B := (hn 0).trans (hb 0)
  induction k generalizing g B with
  | zero =>
    rw [exp_recordMean_zero, pow_zero, mul_one]
    simp only [pow_zero, one_mul] at hsmall
    have hgi : Integrable g M.prior := .of_bound hg.aestronglyMeasurable B
      (ae_of_all _ fun x => (abs_of_nonneg (hn x)).le.trans (hb x))
    have hi : Integrable (fun x => exp (g x)) M.prior := .of_bound hg.exp.aestronglyMeasurable (exp B)
      (ae_of_all _ fun x => (abs_of_pos (exp_pos _)).le.trans (exp_le_exp.mpr (hb x)))
    have hπ : (∫ x, exp (g x) ∂M.prior) ≤ 1 + 2 * ∫ x, g x ∂M.prior := calc
      _ ≤ ∫ x, 1 + 2*g x ∂M.prior := by
        apply integral_mono hi ((integrable_const _).add (hgi.const_mul _))
        intro x
        have h := Real.abs_exp_sub_one_le (x := g x)
          (by rw [abs_of_nonneg (hn x)]; exact (hb x).trans hsmall)
        rw [abs_of_nonneg (hn x)] at h
        change exp (g x) ≤ 1+2*g x
        linarith [le_abs_self (exp (g x)-1)]
      _ = _ := by rw [integral_add (integrable_const _) (hgi.const_mul _), integral_const_mul]; simp
    have hpow := pow_le_pow_left₀ (integral_nonneg fun x => (exp_pos (g x)).le)
      (hπ.trans (by simpa only [add_comm] using add_one_le_exp (2*∫ x, g x ∂M.prior))) (n+2)
    refine hpow.trans_eq ?_
    rw [← exp_nat_mul]
    congr 1
    simp [population]
    ring
  | succ k ih =>
    let D := M.toSamplerData
    let μ := runLaw D n
    have hB := (le_mul_of_one_le_left hB0 (one_le_pow₀ hgrowth)).trans hsmall
    obtain ⟨htm, htn, htb, hti⟩ := tilt_estimates M n hg hn hb hB
    have hF := (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)
    calc
      _ ≤ ∫ ω, exp (population n * recordMean M n ω k (historyTilt M n g)) ∂μ := by
        rw [← integral_condExp (m := deletionSigma D n k) hF]
        exact integral_mono_ae integrable_condExp (integrable_exp_recordMean M n k htm htb)
          (condExp_exp_recordMean_succ_le M n k hg hn hb)
      _ ≤ exp (2 * population n * tiltGrowth M n ^ k * ∫ x, historyTilt M n g x ∂M.prior) := by
        apply ih htm htn htb
        all_goals first | simpa [pow_succ, mul_assoc] using hsmall | positivity
      _ ≤ _ := by
        apply exp_le_exp.mpr
        exact (mul_le_mul_of_nonneg_left hti (by have h₀ := zero_le_one.trans hgrowth; unfold population; positivity)).trans_eq (by rw [pow_succ]; ring)

/-- Horizon constant K in G3.9–11, with c = 2^T. -/
def historyConcentrationConstant (M : Model d) (H : ℝ) : ℝ :=
  exp (2 * (2 : ℝ)^M.T * (2*H+1))

private theorem tiltGrowth_le_horizon (M : Model d) (n k : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hk : k ≤ ⌈population n * H⌉₊) :
    tiltGrowth M n ^ k ≤ historyConcentrationConstant M H := by
  let A := 2 * (2 : ℝ)^M.T
  have hA : 0 ≤ A := by unfold A; positivity
  have hN : 0 ≤ population n := by unfold population; positivity
  have hk' : (k : ℝ) ≤ population n * H + 1 := (Nat.cast_le.mpr hk).trans
    (Nat.ceil_lt_add_one (mul_nonneg hN hH)).le
  have hratio : (k : ℝ)/(n+1) ≤ 2*H+1 := by
    apply (div_le_iff₀ (by positivity : 0 < (n+1:ℝ))).mpr (hk'.trans ?_)
    unfold population
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hH, Nat.cast_nonneg (α := ℝ) n]
  change (1 + A/(n+1))^k ≤ exp (A*(2*H+1))
  calc
    _ ≤ (exp (A/(n+1)))^k := pow_le_pow_left₀ (by positivity)
      (by simpa only [add_comm] using add_one_le_exp (A/(n+1))) _
    _ = exp ((k : ℝ)*(A/(n+1))) := (exp_nat_mul _ _).symm
    _ ≤ _ := exp_le_exp.mpr (by
      simpa only [div_eq_mul_inv, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left hratio hA)

/-- The G3.10 moment generating function at scale N/(K B), for any deterministic
Borel test w in [0,B] and any completed event up to the ceiling of NH. -/
theorem integral_exp_recordMean_le_horizon (M : Model d) (n k : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hk : k ≤ ⌈population n * H⌉₊) {w : Point d → ℝ} (hw : Measurable w)
    (hn : 0 ≤ w) {B : ℝ} (hB : 0 < B) (hb : ∀ x, w x ≤ B) :
    (∫ ω, exp (population n * recordMean M n ω k w / (historyConcentrationConstant M H * B))
      ∂runLaw M.toSamplerData n) ≤ exp (2 * population n * (∫ x, w x ∂M.prior) / B) := by
  let K := historyConcentrationConstant M H
  let g := fun x => w x / (K*B)
  have hK : 0 < K := exp_pos _
  have hg : Measurable g := hw.div_const _
  have hpos : 0 ≤ g := fun x => div_nonneg (hn x) (mul_pos hK hB).le
  have hbound (x) : g x ≤ 1/K := by
    unfold g
    rw [div_le_div_iff₀ (mul_pos hK hB) hK]
    linarith only [mul_le_mul_of_nonneg_right (hb x) hK.le]
  have hgr := tiltGrowth_le_horizon M n k hH hk
  have hsmall : tiltGrowth M n ^ k * (1/K) ≤ 1 := by
    rw [mul_one_div, div_le_one hK]
    exact hgr
  have hm := record_exp_iterate M n k hg hpos hbound hsmall
  have hrec (ω) : recordMean M n ω k g = recordMean M n ω k w / (K*B) := by
    simp only [g, recordMean, liveMean, ← Finset.sum_div, add_div]
    ring
  simp_rw [hrec, ← mul_div_assoc] at hm
  apply hm.trans
  apply exp_le_exp.mpr
  change 2 * population n * tiltGrowth M n ^ k * (∫ x, w x / (K*B) ∂M.prior) ≤ _
  rw [integral_div]
  have hN : 0 ≤ population n := by unfold population; positivity
  have hπ : 0 ≤ ∫ x, w x ∂M.prior := integral_nonneg hn
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgr
    (by positivity : 0 ≤ 2 * population n)) (div_nonneg hπ (mul_pos hK hB).le)
  refine h.trans_eq ?_
  change _ * K * _ = _
  field_simp

private theorem integrable_exp_scaled_recordMean (M : Model d) (n k : ℕ) {w : Point d → ℝ}
    (hw : Measurable w) {B : ℝ} (hb : ∀ x, w x ≤ B) {c : ℝ} (hc : 0 < c) :
    Integrable (fun ω => exp (population n * recordMean M n ω k w / c)) (runLaw M.toSamplerData n) := by
  have heq (ω) : population n * recordMean M n ω k w / c =
      population n * recordMean M n ω k (fun z => w z / c) := by
    simp only [recordMean, liveMean, ← Finset.sum_div]
    ring
  simp_rw [heq]
  exact integrable_exp_recordMean M n k (hw.div_const c)
    (fun z => div_le_div_of_nonneg_right (hb z) hc.le)

/-- G3.10 under the actual row law. Λ_k counts all initial positions and all k
completed births, including repeated sites. -/
theorem recordMean_exponential_tail (M : Model d) (n k : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hk : k ≤ ⌈population n * H⌉₊) {w : Point d → ℝ} (hw : Measurable w)
    (hn : 0 ≤ w) {B : ℝ} (hB : 0 < B) (hb : ∀ x, w x ≤ B) (x : ℝ) :
    let K := historyConcentrationConstant M H
    (runLaw M.toSamplerData n).real {ω |
      2*K*(∫ z, w z ∂M.prior) + K*B*x/population n < recordMean M n ω k w} ≤ exp (-x) := by
  intro K
  let P := ∫ z, w z ∂M.prior
  let μ := runLaw M.toSamplerData n
  let A := {ω | 2*K*P + K*B*x/population n < recordMean M n ω k w}
  let Y (ω : Noise M.toSamplerData n) := exp (population n * recordMean M n ω k w / (K*B))
  let a := 2 * population n * P / B
  have hK : 0 < K := exp_pos _
  have hN : 0 < population n := by unfold population; positivity
  have hKB := mul_pos hK hB
  have hsub : A ⊆ {ω | exp (a+x) ≤ Y ω} := by
    intro ω h
    apply exp_le_exp.mpr
    change 2*K*P + K*B*x/population n < recordMean M n ω k w at h
    apply (le_div_iff₀ hKB).mpr
    apply le_of_lt
    calc
      (a+x)*(K*B) = population n * (2*K*P + K*B*x/population n) := by
        unfold a
        field_simp
      _ < _ := mul_lt_mul_of_pos_left h hN
  have hi : Integrable Y μ := integrable_exp_scaled_recordMean M n k hw hb hKB
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω => (exp_pos _ : 0 < Y ω).le) hi (exp (a+x))
  have h := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsub) (exp_pos _).le).trans
    (hm.trans (integral_exp_recordMean_le_horizon M n k hH hk hw hn hB hb))
  apply (le_of_mul_le_mul_left _ (exp_pos (a+x)))
  change exp (a+x) * μ.real A ≤ exp (a+x)*exp (-x)
  simpa only [← exp_add, add_neg_cancel_right] using h

private theorem sq_le_exp_excess {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    s^2 ≤ t^2 + (2*t+2) * exp (s-t) := by
  by_cases h : s ≤ t
  · exact (pow_le_pow_left₀ hs h 2).trans (le_add_of_nonneg_right (by positivity))
  · have hst := sub_nonneg.mpr (le_of_not_ge h)
    have hq := quadratic_le_exp_of_nonneg hst
    have hl := add_one_le_exp (s-t)
    nlinarith [mul_nonneg ht (sub_nonneg.mpr hl)]

/-- G3.11. The root second moment of the largest accumulated mass of a nonempty
finite family has logarithmic dependence on its size. All tests share one row. -/
theorem recordMean_family_root_second_moment_le (M : Model d) (n k : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hk : k ≤ ⌈population n * H⌉₊) {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → Point d → ℝ) (hw : ∀ i, Measurable (w i)) (hn : ∀ i, 0 ≤ w i)
    {B : ℝ} (hB : 0 < B) (hb : ∀ i z, w i z ≤ B)
    {a : ℝ} (ha : ∀ i, (∫ z, w i z ∂M.prior) ≤ a) :
    let K := historyConcentrationConstant M H
    let X (ω : Noise M.toSamplerData n) := Finset.univ.sup' Finset.univ_nonempty (fun i => recordMean M n ω k (w i))
    Integrable (fun ω => X ω ^ 2) (runLaw M.toSamplerData n) ∧
    sqrt (∫ ω, X ω^2 ∂runLaw M.toSamplerData n) ≤ 2*K*a + K*B/population n * (log (Fintype.card ι) + 2) := by
  classical
  intro K
  let μ := runLaw M.toSamplerData n
  let N := population n
  let q := K*B/N
  let V i (ω : Noise M.toSamplerData n) := recordMean M n ω k (w i)
  let X (ω : Noise M.toSamplerData n) := Finset.univ.sup' Finset.univ_nonempty (fun i => V i ω)
  let Y i (ω : Noise M.toSamplerData n) := exp (N * V i ω / (K*B))
  let m := 2*N*a/B
  let t := m + log (Fintype.card ι)
  have hK : 0 < K := exp_pos _
  have hN : 0 < N := by unfold N population; positivity
  have hq : 0 < q := div_pos (mul_pos hK hB) hN
  have ha₀ : 0 ≤ a := (integral_nonneg (hn (Classical.arbitrary ι))).trans (ha _)
  have hcard : 1 ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  have ht : 0 ≤ t := add_nonneg (div_nonneg (by positivity) hB.le) (log_nonneg hcard)
  have hY (i) : Integrable (Y i) μ := integrable_exp_scaled_recordMean M n k (hw i) (hb i) (mul_pos hK hB)
  have hI (i) : (∫ ω, Y i ω ∂μ) ≤ exp m :=
    (integral_exp_recordMean_le_horizon M n k hH hk (hw i) (hn i) hB (hb i)).trans
      (exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (ha i) (by positivity : 0 ≤ 2*N)) hB.le))
  have hsum : (∫ ω, ∑ i, Y i ω ∂μ) ≤ exp t := by
    rw [integral_finsetSum _ (fun i _ => hY i)]
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hI i)
    simpa [t, exp_add, exp_log (zero_lt_one.trans_le hcard), nsmul_eq_mul, mul_comm] using h
  have hpoint (ω) : X ω ^ 2 ≤ q^2 * (t^2 + (2*t+2) / exp t * ∑ i, Y i ω) := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => V i ω)
    change X ω = V i ω at hi
    have hVi : 0 ≤ V i ω := by
      unfold V recordMean liveMean population
      exact add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => hn _ _) (by positivity))
        (div_nonneg (Finset.sum_nonneg fun _ _ => hn _ _) (by positivity))
    have hsc : X ω / q = N * V i ω / (K*B) := by rw [hi]; unfold q; field_simp
    have hex : exp (X ω/q-t) ≤ (∑ j, Y j ω) / exp t := by
      rw [exp_sub, hsc]
      exact div_le_div_of_nonneg_right (Finset.single_le_sum (f := fun j => Y j ω)
        (fun j _ => (exp_pos _).le) (Finset.mem_univ i)) (exp_pos _).le
    have hsq := (sq_le_exp_excess (div_nonneg (hi ▸ hVi) hq.le) ht).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hex (by positivity : 0 ≤ 2*t+2)) _)
    have hc := mul_le_mul_of_nonneg_left hsq (sq_nonneg q)
    calc
      X ω ^ 2 = q^2*(X ω/q)^2 := by field_simp
      _ ≤ _ := hc.trans_eq (by ring)
  have hV (i) : Measurable (V i) := by
    have h := ((measurable_scaled_recordMean M n k (hw i)).mono ((completedFiltration M.toSamplerData n).le k) le_rfl).div_const N
    simpa [V, N, mul_div_cancel_left₀ _ hN.ne'] using h
  have hX : Measurable X := by
    convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hV i) using 1
    ext ω
    exact (Finset.sup'_apply Finset.univ_nonempty V ω).symm
  have hdom : Integrable (fun ω => q^2 * (t^2 + (2*t+2) / exp t * ∑ i, Y i ω)) μ :=
    ((integrable_const _).add ((integrable_finsetSum _ fun i _ => hY i).const_mul _)).const_mul _
  have hXi := hdom.mono_nonneg (hX.pow_const 2).aestronglyMeasurable
    (ae_of_all μ fun ω => sq_nonneg (X ω)) (ae_of_all μ hpoint)
  refine ⟨hXi, ?_⟩
  have hbound : (∫ ω, X ω^2 ∂μ) ≤ (q*(t+2))^2 := calc
    _ ≤ ∫ ω, q^2 * (t^2 + (2*t+2) / exp t * ∑ i, Y i ω) ∂μ := by
      exact integral_mono hXi hdom hpoint
    _ ≤ q^2*(t^2 + (2*t+2) / exp t * exp t) := by
      rw [integral_const_mul, integral_add (integrable_const _)
        ((integrable_finsetSum _ fun i _ => hY i).const_mul _), integral_const_mul, integral_const]
      simp
      gcongr
      exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (2*t+2) / exp t)).trans_eq
        (div_mul_cancel₀ _ (exp_pos _).ne')
    _ ≤ _ := by
      rw [div_mul_cancel₀ _ (exp_pos _).ne', mul_pow]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg q)
  have h := (Real.sqrt_le_iff).mpr ⟨mul_nonneg hq.le (by linarith), hbound⟩
  apply h.trans_eq
  change K*B/N*(2*N*a/B + log (Fintype.card ι) + 2) = 2*K*a + K*B/N*(log (Fintype.card ι)+2)
  field_simp
  ring

/-- The variance proxy in G3.12 for an initial empirical projection and its
completed innovations through event J. The initial term is the deterministic
prior variance. Each birth covariance conditions on its own deletion history. -/
def sourceVarianceProxy (M : Model d) (n J : ℕ) (g : Point d → ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  ProbabilityTheory.variance g M.prior +
    (∑ j ∈ Finset.range J, birthPredictableCov M.toSamplerData n j g g ω) / population n

private theorem sourceVarianceProxy_le_record (M : Model d) (n J : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hJ : J ≤ ⌈population n * H⌉₊) {g : Point d → ℝ} (hg : Measurable g)
    {B : ℝ} (hb : ∀ z, |g z| ≤ B) (ω : Noise M.toSamplerData n) :
    sourceVarianceProxy M n J g ω ≤ (∫ z, g z ^ 2 ∂M.prior) +
      (2*H+1) * recordMean M n ω J ((attemptEnvelope M)^[M.T] (fun z => g z ^ 2)) := by
  let f (z : Point d) := g z ^ 2
  let E := (attemptEnvelope M)^[M.T] f
  have hN : 0 < population n := by unfold population; positivity
  have hf : Measurable f := hg.pow_const 2
  have hfn : 0 ≤ f := fun z => sq_nonneg _
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hfb (z) : |f z| ≤ B^2 := by
    simpa [f] using (sq_le_sq.mpr ((hb z).trans (le_abs_self B)))
  obtain ⟨_, hEn, _⟩ := iterate_attemptEnvelope_properties M M.T hf hfn hfb
  have hrec := recordMean_nonneg M n ω J hEn
  have hratio : (J : ℝ)/(n+1) ≤ 2*H+1 := by
    have hj := (Nat.cast_le (α := ℝ)).mpr hJ
    have hj' := hj.trans (Nat.ceil_lt_add_one (mul_nonneg hN.le hH)).le
    apply (div_le_iff₀ (by positivity : 0 < (n+1:ℝ))).mpr (hj'.trans ?_)
    unfold population
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hH, Nat.cast_nonneg (α := ℝ) n]
  unfold sourceVarianceProxy
  apply add_le_add (ProbabilityTheory.variance_le_expectation_sq hg.aestronglyMeasurable) _
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ _j ∈ Finset.range J, recordMean M n ω J E / (n+1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      let P := survivorBirthMean M.toSamplerData (live M.toSamplerData n ω j) (ω.2 j).1
      change (P (g*g) - P g * P g)/population n ≤ _
      calc
        _ ≤ P (g*g) / population n := div_le_div_of_nonneg_right (sub_le_self _ (mul_self_nonneg _)) hN.le
        _ = P f / population n := by congr 2; ext z; simp [f,sq]
        _ ≤ _ := (survivorBirthMean_div_le_record M n j ω hf hfn hfb).trans
          (div_le_div_of_nonneg_right (monotone_recordMean M n ω hEn (Finset.mem_range.mp hj).le) (by positivity))
    _ = ((J:ℝ)/(n+1))*recordMean M n ω J E := by simp [nsmul_eq_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hratio hrec

/-- G3.12 for the actual row. The deterministic initial variance and the summed
deletion-conditional birth variances are bounded using a single historical record
tail. This statement uses no enlarged filtration on the initial sample. -/
theorem sourceVarianceProxy_exponential_tail (M : Model d) (n J : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hJ : J ≤ ⌈population n * H⌉₊) {g : Point d → ℝ} (hg : Measurable g)
    {B : ℝ} (hb : ∀ z, |g z| ≤ B) (x : ℝ) :
    let K := historyConcentrationConstant M H
    let D := 2*H+1
    let c := (2:ℝ)^M.T
    (runLaw M.toSamplerData n).real {ω | (1+2*K*D*c)*(∫ z, g z ^ 2 ∂M.prior) +
      K*D*c*B^2*x/population n < sourceVarianceProxy M n J g ω} ≤ exp (-x) := by
  intro K D c
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  rcases hB₀.eq_or_lt with hB | hB
  · subst B
    have hz : g = fun _ => 0 := by
      funext z
      exact abs_nonpos_iff.mp (hb z)
    subst g
    simp [sourceVarianceProxy, birthPredictableCov, survivorBirthMean, walkTest]
    rw [show ProbabilityTheory.variance (fun _ : Point d => 0) M.prior = 0 from ProbabilityTheory.variance_zero _]
    simp [le_of_lt (exp_pos _)]
  let f (z : Point d) := g z ^ 2
  let E := (attemptEnvelope M)^[M.T] f
  let P := ∫ z, g z ^ 2 ∂M.prior
  have hf : Measurable f := hg.pow_const 2
  have hfn : 0 ≤ f := fun z => sq_nonneg _
  have hfb (z) : |f z| ≤ B^2 := by simpa [f] using (sq_le_sq.mpr ((hb z).trans (le_abs_self B)))
  obtain ⟨hEm,hEn,hEb⟩ := iterate_attemptEnvelope_properties M M.T hf hfn hfb
  have hEπ : (∫ z, E z ∂M.prior) = c*P := integral_iterate_attemptEnvelope M M.T hf hfn hfb
  have hD : 0 < D := by unfold D; positivity
  have hEB : 0 < c * B^2 := by unfold c; positivity
  have htail := recordMean_exponential_tail M n J hH hJ hEm hEn hEB
    (fun z => (le_abs_self _).trans (hEb z)) x
  apply (measureReal_mono (μ := runLaw M.toSamplerData n) (s₂ := {ω | 2*K*(∫ z, E z ∂M.prior) +
    K*(c*B^2)*x/population n < recordMean M n ω J E}) ?_).trans htail
  intro ω h
  change 2*K*(∫ z, E z ∂M.prior) + K*(c*B^2)*x/population n < recordMean M n ω J E
  rw [hEπ]
  have hV : sourceVarianceProxy M n J g ω ≤ P + D * recordMean M n ω J E :=
    sourceVarianceProxy_le_record M n J hH hJ hg hb ω
  change (1+2*K*D*c)*P + K*D*c*B^2*x/population n < sourceVarianceProxy M n J g ω at h
  apply (mul_lt_mul_iff_right₀ hD).mp
  have hscaled := h.trans_le hV
  ring_nf at hscaled ⊢
  linarith only [hscaled]

end NestedSampling
