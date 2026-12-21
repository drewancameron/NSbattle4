module

public import RefreshDomination
public import RefreshRecords
public import RefreshBirth
public import HistoricalConcentration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Pi

/-! # Historical exponential concentration for fixed ordered schedules (G3.8–10)

Only the positive envelope is integrated against the invariant prior. The
one-event recursion conditions on the realized history and deletion order. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem scaled_recordMean_eq (n k : ℕ) (ω : Noise M.toSamplerData n)
    (f : Point d → ℝ) :
    population n * S.recordMean n ω k f =
      (∑ i, f (ω.1 i)) + ∑ j ∈ Finset.range k, f (S.birth n ω (j+1)) := by
  simp [recordMean, liveMean, live, population, mul_add, mul_div_cancel₀, ne_of_gt (by positivity : 0 < (n+2:ℝ))]

private theorem measurable_scaled_recordMean (n k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) :
    Measurable[completedFiltration M.toSamplerData n k]
      (fun ω => population n * S.recordMean n ω k f) := by
  let D := M.toSamplerData
  simp_rw [scaled_recordMean_eq]
  have hInit : Measurable[completedFiltration D n k] (fun ω : Noise D n => ω.1) :=
    (comap_measurable (completedHistory D n k)).fst
  apply Measurable.add (Finset.measurable_fun_sum _ fun i _ => hf.comp ((measurable_pi_apply i).comp hInit))
  apply Finset.measurable_fun_sum
  intro j hj
  have hX := (S.measurable_live_deletionHistory n j).mono (deletionSigma_le_completed_succ D n j) le_rfl
  have he : Measurable[completedFiltration D n (j+1)] (fun ω : Noise D n => ω.2 j) :=
    ((measurable_pi_apply (Fin.last j)).comp measurable_snd).comp
      (comap_measurable (completedHistory D n (j+1)))
  have hbirth := @RefreshSchedule.measurable_eventBirth d n M S (Noise D n)
    (completedFiltration D n (j+1)) _ _ _ hX he ((measurable_victim D n).comp (hX.prodMk he.fst))
  exact hf.comp (hbirth.mono ((completedFiltration D n).mono (Finset.mem_range.mp hj)) le_rfl)

private theorem integrable_exp_recordMean (n k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, f x ≤ B) :
    Integrable (fun ω => exp (population n * S.recordMean n ω k f)) (runLaw M.toSamplerData n) := by
  apply Integrable.of_bound ((S.measurable_scaled_recordMean n k hf).mono
    ((completedFiltration M.toSamplerData n).le k) le_rfl).exp.aestronglyMeasurable (exp ((population n+k)*B))
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp, scaled_recordMean_eq]
  have h := add_le_add (Finset.sum_le_sum (s := (Finset.univ : Finset (Label n))) fun i _ => hb (ω.1 i))
    (Finset.sum_le_sum (s := Finset.range k) fun j _ => hb (S.birth n ω (j+1)))
  simpa [Label, population, nsmul_eq_mul, add_mul] using h

/-- G3.8, conditional on the actual deletion order of event k+1. -/
theorem condExp_exp_recordMean_succ (n k : ℕ) {g : Point d → ℝ}
    (hg : Measurable g) {B : ℝ} (hb : ∀ x, g x ≤ B) :
    let D := M.toSamplerData
    (runLaw D n)[fun ω => exp (population n * S.recordMean n ω (k+1) g) | deletionSigma D n k]
      =ᵐ[runLaw D n] fun ω => exp (population n * S.recordMean n ω k g) *
        (1 + survivorRefreshMean M S.moves (S.live n ω k) (ω.2 k).1 (fun x => exp (g x) - 1)) := by
  intro D
  let μ := runLaw D n
  let F := deletionSigma D n k
  let A (ω : Noise D n) := exp (population n * S.recordMean n ω k g)
  let b (ω : Noise D n) := exp (g (S.birth n ω (k+1))) - 1
  have hF := (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)
  have hA : Measurable[F] A :=
    ((S.measurable_scaled_recordMean n k hg).mono (completed_le_deletionSigma D n k) le_rfl).exp
  have hAi : Integrable A μ := S.integrable_exp_recordMean n k hg hb
  have hsub (x) : |exp (g x) - 1| ≤ exp B + 1 :=
    (abs_sub _ _).trans (by simp [abs_of_pos (exp_pos _), exp_le_exp.mpr (hb x)])
  have hbi : Integrable b μ := (S.borelBirthLaw n k _ (hg.exp.sub measurable_const) ⟨_, hsub⟩).2.1
  have heq : (fun ω => exp (population n * S.recordMean n ω (k+1) g)) = A + A*b := by
    funext ω
    simp only [Pi.add_apply, Pi.mul_apply, A, b, scaled_recordMean_eq, Finset.sum_range_succ,
      ← add_assoc, exp_add]
    ring
  rw [heq]
  have hAbi : Integrable (A*b) μ := by
    have hi := S.integrable_exp_recordMean n (k+1) hg hb
    rw [heq] at hi
    simpa using hi.sub hAi
  filter_upwards [condExp_add hAi hAbi F, condExp_mul_of_stronglyMeasurable_left
    hA.stronglyMeasurable hAbi hbi, S.condExp_birth n k _ (hg.exp.sub measurable_const) ⟨_, hsub⟩]
    with ω ha hm hp
  change μ[A + A*b | F] ω = A ω * (1 + _)
  rw [ha, Pi.add_apply, condExp_of_stronglyMeasurable hF hA.stronglyMeasurable hAi, hm, Pi.mul_apply]
  change μ[b | F] ω = _ at hp
  rw [hp, mul_add, mul_one]
  rfl

private def historyTilt (n : ℕ) (g : Point d → ℝ) (x : Point d) : ℝ :=
  g x + (refreshEnvelope S.moves (fun y => exp (g y) - 1)) x / (n+1 : ℝ)

/-- The one-event exponential estimate in G3.8, with the uniform positive comparison kernel. -/
theorem condExp_exp_recordMean_succ_le (n k : ℕ) {g : Point d → ℝ}
    (hg : Measurable g) (hpos : 0 ≤ g) {B : ℝ} (hb : ∀ x, g x ≤ B) :
    let D := M.toSamplerData
    (runLaw D n)[fun ω => exp (population n * S.recordMean n ω (k+1) g) | deletionSigma D n k]
      ≤ᵐ[runLaw D n] fun ω => exp (population n * S.recordMean n ω k (fun x =>
        g x + (refreshEnvelope S.moves (fun y => exp (g y) - 1)) x / (n+1 : ℝ))) := by
  intro D
  let f (x : Point d) := exp (g x) - 1
  let E := refreshEnvelope S.moves f
  have hf : Measurable f := hg.exp.sub measurable_const
  have hn : 0 ≤ f := fun x => sub_nonneg.mpr (one_le_exp_iff.mpr (hpos x))
  have hB (x) : |f x| ≤ exp B := by
    rw [abs_of_nonneg (hn x)]
    exact (sub_le_self _ zero_le_one).trans (exp_le_exp.mpr (hb x))
  have hN : 0 < population n := by unfold population; positivity
  filter_upwards [S.condExp_exp_recordMean_succ n k hg hb] with ω he
  rw [he]
  let P := survivorRefreshMean M S.moves (S.live n ω k) (ω.2 k).1 f
  have hP : P ≤ population n * (S.recordMean n ω k E / (n+1 : ℝ)) := by
    rw [mul_comm]
    exact (div_le_iff₀ hN).mp (S.survivorRefreshMean_div_le_record n k ω hf hn hB)
  calc
    _ ≤ exp (population n * S.recordMean n ω k g) * exp P :=
      mul_le_mul_of_nonneg_left (by simpa only [add_comm] using add_one_le_exp P) (exp_pos _).le
    _ ≤ exp (population n * S.recordMean n ω k g + population n * (S.recordMean n ω k E / (n+1 : ℝ))) := by
      rw [← exp_add]
      exact exp_le_exp.mpr (add_le_add_right hP _)
    _ = _ := by
      congr 1
      change _ = population n * S.recordMean n ω k (fun x => g x + E x / _)
      simp only [recordMean, liveMean, Finset.sum_add_distrib, ← Finset.sum_div, add_div]
      ring

private theorem exp_recordMean_zero (n : ℕ) (g : Point d → ℝ) :
    (∫ ω, exp (population n * S.recordMean n ω 0 g) ∂runLaw M.toSamplerData n) =
      (∫ x, exp (g x) ∂M.prior)^(n+2) := by
  simp_rw [scaled_recordMean_eq, Finset.range_zero, Finset.sum_empty, add_zero, Real.exp_sum]
  change (∫ ω, (fun X : Label n → Point d => ∏ i, exp (g (X i))) ω.1 ∂
    (Measure.pi fun _ : Label n => M.prior).prod (Measure.infinitePi fun _ : ℕ => eventLaw M.toSamplerData n)) = _
  rw [integral_fun_fst (fun X : Label n → Point d => ∏ i, exp (g (X i)))]
  simpa [Label] using (integral_fintype_prod_eq_pow (ι := Label n) (μ := M.prior) (fun x => exp (g x)))

private def tiltGrowth (M : Model d) (n : ℕ) : ℝ :=
  1 + 2 * (2 : ℝ)^M.T / (n+1 : ℝ)

private theorem tilt_estimates (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (n : ℕ) {g : Point d → ℝ}
    (hg : Measurable g) (hn : 0 ≤ g) {B : ℝ} (hb : ∀ x, g x ≤ B) (hB : B ≤ 1) :
    Measurable (S.historyTilt n g) ∧ 0 ≤ S.historyTilt n g ∧
    (∀ x, S.historyTilt n g x ≤ tiltGrowth M n * B) ∧
    (∫ x, S.historyTilt n g x ∂M.prior) ≤ tiltGrowth M n * ∫ x, g x ∂M.prior := by
  let f (x : Point d) := exp (g x) - 1
  let E := refreshEnvelope S.moves f
  have hf : Measurable f := hg.exp.sub measurable_const
  have hfn : 0 ≤ f := fun x => sub_nonneg.mpr (one_le_exp_iff.mpr (hn x))
  have hfg (x) : |f x| ≤ 2 * g x := by
    have h := Real.abs_exp_sub_one_le (x := g x) (by rw [abs_of_nonneg (hn x)]; exact (hb x).trans hB)
    simpa only [abs_of_nonneg (hn x)] using h
  have hfb (x) := (hfg x).trans (mul_le_mul_of_nonneg_left (hb x) zero_le_two)
  obtain ⟨hE, hEn, hEb⟩ := refreshEnvelope_properties S.moves S.markov_moves hf hfn hfb
  rw [S.length_moves] at hEb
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
    rw [integral_add hgi (hEi.div_const _), integral_div,
      integral_refreshEnvelope M S.moves S.markov_moves hInv hf hfn hfb, S.length_moves]
    apply (add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hπ
      (by positivity : 0 ≤ (2:ℝ)^M.T)) (by positivity : 0 ≤ (n+1:ℝ))) _).trans_eq
    unfold tiltGrowth
    ring

/-- Through k completed events, the exponential estimate can be iterated whenever
the initial value of the backward norm envelope is at most one (G3.8–9). -/
private theorem record_exp_iterate (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (n k : ℕ) {g : Point d → ℝ}
    (hg : Measurable g) (hn : 0 ≤ g) {B : ℝ} (hb : ∀ x, g x ≤ B)
    (hsmall : tiltGrowth M n ^ k * B ≤ 1) :
    (∫ ω, exp (population n * S.recordMean n ω k g) ∂runLaw M.toSamplerData n) ≤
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
    obtain ⟨htm, htn, htb, hti⟩ := S.tilt_estimates hInv n hg hn hb hB
    have hF := (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)
    calc
      _ ≤ ∫ ω, exp (population n * S.recordMean n ω k (S.historyTilt n g)) ∂μ := by
        rw [← integral_condExp (m := deletionSigma D n k) hF]
        exact integral_mono_ae integrable_condExp (S.integrable_exp_recordMean n k htm htb)
          (S.condExp_exp_recordMean_succ_le n k hg hn hb)
      _ ≤ exp (2 * population n * tiltGrowth M n ^ k * ∫ x, S.historyTilt n g x ∂M.prior) := by
        apply ih htm htn htb
        all_goals first | simpa [pow_succ, mul_assoc] using hsmall | positivity
      _ ≤ _ := by
        apply exp_le_exp.mpr
        exact (mul_le_mul_of_nonneg_left hti (by have h₀ := zero_le_one.trans hgrowth; unfold population; positivity)).trans_eq (by rw [pow_succ]; ring)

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
theorem integral_exp_recordMean_le_horizon (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (n k : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hk : k ≤ ⌈population n * H⌉₊) {w : Point d → ℝ} (hw : Measurable w)
    (hn : 0 ≤ w) {B : ℝ} (hB : 0 < B) (hb : ∀ x, w x ≤ B) :
    (∫ ω, exp (population n * S.recordMean n ω k w / (historyConcentrationConstant M H * B))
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
  have hm := S.record_exp_iterate hInv n k hg hpos hbound hsmall
  have hrec (ω) : S.recordMean n ω k g = S.recordMean n ω k w / (K*B) := by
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

private theorem integrable_exp_scaled_recordMean (n k : ℕ) {w : Point d → ℝ}
    (hw : Measurable w) {B : ℝ} (hb : ∀ x, w x ≤ B) {c : ℝ} (hc : 0 < c) :
    Integrable (fun ω => exp (population n * S.recordMean n ω k w / c)) (runLaw M.toSamplerData n) := by
  have heq (ω) : population n * S.recordMean n ω k w / c =
      population n * S.recordMean n ω k (fun z => w z / c) := by
    simp only [recordMean, liveMean, ← Finset.sum_div]
    ring
  simp_rw [heq]
  exact S.integrable_exp_recordMean n k (hw.div_const c)
    (fun z => div_le_div_of_nonneg_right (hb z) hc.le)

/-- G3.10 under the actual row law. Λ_k counts all initial positions and all k
completed births, including repeated sites. -/
theorem recordMean_exponential_tail (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (n k : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hk : k ≤ ⌈population n * H⌉₊) {w : Point d → ℝ} (hw : Measurable w)
    (hn : 0 ≤ w) {B : ℝ} (hB : 0 < B) (hb : ∀ x, w x ≤ B) (x : ℝ) :
    let K := historyConcentrationConstant M H
    (runLaw M.toSamplerData n).real {ω |
      2*K*(∫ z, w z ∂M.prior) + K*B*x/population n < S.recordMean n ω k w} ≤ exp (-x) := by
  intro K
  let P := ∫ z, w z ∂M.prior
  let μ := runLaw M.toSamplerData n
  let A := {ω | 2*K*P + K*B*x/population n < S.recordMean n ω k w}
  let Y (ω : Noise M.toSamplerData n) := exp (population n * S.recordMean n ω k w / (K*B))
  let a := 2 * population n * P / B
  have hK : 0 < K := exp_pos _
  have hN : 0 < population n := by unfold population; positivity
  have hKB := mul_pos hK hB
  have hsub : A ⊆ {ω | exp (a+x) ≤ Y ω} := by
    intro ω h
    apply exp_le_exp.mpr
    change 2*K*P + K*B*x/population n < S.recordMean n ω k w at h
    apply (le_div_iff₀ hKB).mpr
    apply le_of_lt
    calc
      (a+x)*(K*B) = population n * (2*K*P + K*B*x/population n) := by
        unfold a
        field_simp
      _ < _ := mul_lt_mul_of_pos_left h hN
  have hi : Integrable Y μ := S.integrable_exp_scaled_recordMean n k hw hb hKB
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω => (exp_pos _ : 0 < Y ω).le) hi (exp (a+x))
  have h := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsub) (exp_pos _).le).trans
    (hm.trans (S.integral_exp_recordMean_le_horizon hInv n k hH hk hw hn hB hb))
  apply (le_of_mul_le_mul_left _ (exp_pos (a+x)))
  change exp (a+x) * μ.real A ≤ exp (a+x)*exp (-x)
  simpa only [← exp_add, add_neg_cancel_right] using h

end NestedSampling.RefreshSchedule
