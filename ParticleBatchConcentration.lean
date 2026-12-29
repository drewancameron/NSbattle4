module

public import ParticleBatchDomination
public import HistoricalConcentration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Pi

/-! # Exponential concentration of paired historical records

G3.8–10 with the two attempt blocks drawn independently after the order.
Conditioning gives the square of a single prediction. Both children use the
same positive envelope, so the backward tilt has twice the one-child size. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real NestedSampling EvidenceBounds
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem scaled_recordMean_eq (n k : ℕ) (ω : Noise M n) (f : Point d → ℝ) :
    population (n+1) * recordMean S n ω k f =
      (∑ i, f (ω.1 i)) + ∑ j ∈ Finset.range k,
        (f (birth S n ω (j+1)).1 + f (birth S n ω (j+1)).2) := by
  have hN : 0 < population (n+1) := by unfold population; positivity
  rw [recordMean, mul_div_cancel₀ _ hN.ne']

private theorem integrable_exp_recordMean (n k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, f x ≤ B) :
    Integrable (fun ω => exp (population (n+1) * recordMean S n ω k f)) (runLaw M n) := by
  apply Integrable.of_bound (measurable_const.mul
    (measurable_recordMean S n k hf)).exp.aestronglyMeasurable
    (exp (population (n+1)*B + k*(B+B)))
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp, Pi.mul_apply, scaled_recordMean_eq]
  have h := add_le_add
    (Finset.sum_le_sum (s := (Finset.univ : Finset (Label (n+1)))) fun i _ => hb (ω.1 i))
    (Finset.sum_le_sum (s := Finset.range k) fun j _ =>
      add_le_add (hb (birth S n ω (j+1)).1) (hb (birth S n ω (j+1)).2))
  simpa [Label, population, nsmul_eq_mul, mul_add] using h

theorem condExp_exp_recordMean_succ (n k : ℕ) {g : Point d → ℝ}
    (hg : Measurable g) {B : ℝ} (hb : ∀ x, g x ≤ B) :
    (runLaw M n)[fun ω => exp (population (n+1) * recordMean S n ω (k+1) g) |
      MeasurableSpace.comap (history M n k) inferInstance] =ᵐ[runLaw M n] fun ω =>
        exp (population (n+1) * recordMean S n ω k g) *
          prediction S (live S n ω k) (ω.2 k).1 (fun x => exp (g x)) ^ 2 := by
  let μ := runLaw M n
  let F := MeasurableSpace.comap (history M n k) inferInstance
  let A (ω : Noise M n) := exp (population (n+1) * recordMean S n ω k g)
  let b (ω : Noise M n) := exp (g (birth S n ω (k+1)).1) * exp (g (birth S n ω (k+1)).2)
  have hA : Measurable[F] A :=
    (measurable_const.mul (measurable_recordMean_history S n k hg)).exp
  have hbb : BB (fun x => exp (g x)) :=
    ⟨hg.exp, exp B, fun x => (abs_of_pos (exp_pos _)).le.trans (exp_le_exp.mpr (hb x))⟩
  have hy := measurable_birth S n (k+1)
  have hbi : Integrable b μ := .of_bound
    ((hbb.meas.comp hy.fst).mul (hbb.meas.comp hy.snd)).aestronglyMeasurable
    (exp B * exp B) (ae_of_all _ fun ω => by
      simp only [b, Real.norm_eq_abs, abs_of_pos (mul_pos (exp_pos _) (exp_pos _))]
      exact mul_le_mul (exp_le_exp.mpr (hb _)) (exp_le_exp.mpr (hb _))
        (exp_pos _).le (exp_pos _).le)
  have heq : (fun ω => exp (population (n+1) * recordMean S n ω (k+1) g)) = A*b := by
    funext ω
    simp only [Pi.mul_apply, A, b, scaled_recordMean_eq, Finset.sum_range_succ,
      ← add_assoc, exp_add, mul_assoc]
  have hi := integrable_exp_recordMean S n (k+1) hg hb
  rw [heq] at hi ⊢
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hA.stronglyMeasurable hi hbi,
    condExp_birth_mul S n k hbb hbb] with ω hm hp
  change μ[b | F] ω = _ at hp
  rw [hm, Pi.mul_apply, hp, sq]

private def historyTilt (n : ℕ) (g : Point d → ℝ) (x : Point d) : ℝ :=
  g x + refreshEnvelope S.moves (fun y => exp (g y) - 1) x / ((n+1 : ℝ)/2)

theorem condExp_exp_recordMean_succ_le (n k : ℕ) {g : Point d → ℝ}
    (hg : Measurable g) (hpos : 0 ≤ g) {B : ℝ} (hb : ∀ x, g x ≤ B) :
    (runLaw M n)[fun ω => exp (population (n+1) * recordMean S n ω (k+1) g) |
      MeasurableSpace.comap (history M n k) inferInstance] ≤ᵐ[runLaw M n] fun ω =>
        exp (population (n+1) * recordMean S n ω k (fun x =>
          g x + refreshEnvelope S.moves (fun y => exp (g y) - 1) x / ((n+1 : ℝ)/2))) := by
  let f (x : Point d) := exp (g x) - 1
  let E := refreshEnvelope S.moves f
  have hf : Measurable f := hg.exp.sub measurable_const
  have hn : 0 ≤ f := fun x => sub_nonneg.mpr (one_le_exp_iff.mpr (hpos x))
  have hB (x) : |f x| ≤ exp B := by
    rw [abs_of_nonneg (hn x)]
    exact (sub_le_self _ zero_le_one).trans (exp_le_exp.mpr (hb x))
  have hN : 0 < population (n+1) := by unfold population; positivity
  filter_upwards [condExp_exp_recordMean_succ S n k hg hb] with ω he
  rw [he]
  let X := live S n ω k
  let o := (ω.2 k).1
  let P := prediction S X o f
  have hP : P ≤ population (n+1) * (recordMean S n ω k E / (n+1 : ℝ)) := by
    rw [mul_comm]
    exact (div_le_iff₀ hN).mp (prediction_div_le_record S n k ω hf hn hB)
  have hbb : BB (fun x => exp (g x)) :=
    ⟨hg.exp, exp B, fun x => (abs_of_pos (exp_pos _)).le.trans (exp_le_exp.mpr (hb x))⟩
  have hsq : prediction S X o (fun x => exp (g x)) ^ 2 ≤ exp (P+P) := by
    have hi : Integrable (fun x => exp (g x)) (childLaw S X o) :=
      .of_bound hg.exp.aestronglyMeasurable _ (ae_of_all _ hbb.bound.choose_spec)
    rw [← integral_childLaw S X o hbb, exp_add, ← sq]
    apply pow_le_pow_left₀ (integral_nonneg fun x => (exp_pos _).le)
    refine le_trans ?_ (add_one_le_exp P)
    unfold P
    rw [← integral_childLaw S X o (show BB f from ⟨hf, _, hB⟩)]
    unfold f
    rw [integral_sub hi (integrable_const _)]
    simp
  refine (mul_le_mul_of_nonneg_left hsq (exp_pos _).le).trans ?_
  rw [← exp_add]
  apply exp_le_exp.mpr
  refine (add_le_add_right (add_le_add hP hP) _).trans_eq ?_
  change _ = population (n+1) * recordMean S n ω k (fun x => g x + E x / _)
  simp only [recordMean, Finset.sum_add_distrib, ← Finset.sum_div, div_div_eq_mul_div, ← Finset.sum_mul]
  ring

private theorem exp_recordMean_zero (n : ℕ) (g : Point d → ℝ) :
    (∫ ω, exp (population (n+1) * recordMean S n ω 0 g) ∂runLaw M n) =
      (∫ x, exp (g x) ∂M.prior)^(n+1+2) := by
  simp_rw [scaled_recordMean_eq, Finset.range_zero, Finset.sum_empty, add_zero, Real.exp_sum]
  change (∫ ω, (fun X : Label (n+1) → Point d => ∏ i, exp (g (X i))) ω.1 ∂
    (Measure.pi fun _ : Label (n+1) => M.prior).prod (Measure.infinitePi fun _ : ℕ => eventLaw M n)) = _
  rw [integral_fun_fst (fun X : Label (n+1) → Point d => ∏ i, exp (g (X i)))]
  simpa [Label] using (integral_fintype_prod_eq_pow (ι := Label (n+1)) (μ := M.prior) (fun x => exp (g x)))

private def tiltGrowth (M : Model d) (n : ℕ) : ℝ :=
  1 + 2 * (2 : ℝ)^M.T / ((n+1 : ℝ)/2)

private theorem tilt_estimates (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (n : ℕ) {g : Point d → ℝ}
    (hg : Measurable g) (hn : 0 ≤ g) {B : ℝ} (hb : ∀ x, g x ≤ B) (hB : B ≤ 1) :
    Measurable (historyTilt S n g) ∧ 0 ≤ historyTilt S n g ∧
    (∀ x, historyTilt S n g x ≤ tiltGrowth M n * B) ∧
    (∫ x, historyTilt S n g x ∂M.prior) ≤ tiltGrowth M n * ∫ x, g x ∂M.prior := by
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
      (by positivity : 0 ≤ ((n+1:ℝ)/2)))).trans_eq (by unfold tiltGrowth; ring)
  · change (∫ x, g x + E x / ((n+1 : ℝ)/2) ∂M.prior) ≤ _
    rw [integral_add hgi (hEi.div_const _), integral_div,
      integral_refreshEnvelope M S.moves S.markov_moves hInv hf hfn hfb, S.length_moves]
    apply (add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hπ
      (by positivity : 0 ≤ (2:ℝ)^M.T)) (by positivity : 0 ≤ ((n+1:ℝ)/2))) _).trans_eq
    unfold tiltGrowth
    ring

/-- Through k completed batches, the exponential estimate can be iterated whenever
the initial value of the backward norm envelope is at most one (G3.8–9). -/
private theorem record_exp_iterate (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (n k : ℕ) {g : Point d → ℝ}
    (hg : Measurable g) (hn : 0 ≤ g) {B : ℝ} (hb : ∀ x, g x ≤ B)
    (hsmall : tiltGrowth M n ^ k * B ≤ 1) :
    (∫ ω, exp (population (n+1) * recordMean S n ω k g) ∂runLaw M n) ≤
      exp (2 * population (n+1) * tiltGrowth M n ^ k * ∫ x, g x ∂M.prior) := by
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
      (hπ.trans (by simpa only [add_comm] using add_one_le_exp (2*∫ x, g x ∂M.prior))) (n+1+2)
    refine hpow.trans_eq ?_
    rw [← exp_nat_mul]
    congr 1
    simp [population]
    ring
  | succ k ih =>
    let μ := runLaw M n
    have hB := (le_mul_of_one_le_left hB0 (one_le_pow₀ hgrowth)).trans hsmall
    obtain ⟨htm, htn, htb, hti⟩ := tilt_estimates S hInv n hg hn hb hB
    have hF := (history_fresh_preserving M n k).measurable.fst.comap_le
    calc
      _ ≤ ∫ ω, exp (population (n+1) * recordMean S n ω k (historyTilt S n g)) ∂μ := by
        rw [← integral_condExp (m := MeasurableSpace.comap (history M n k) inferInstance) hF]
        exact integral_mono_ae integrable_condExp (integrable_exp_recordMean S n k htm htb)
          (condExp_exp_recordMean_succ_le S n k hg hn hb)
      _ ≤ exp (2 * population (n+1) * tiltGrowth M n ^ k * ∫ x, historyTilt S n g x ∂M.prior) := by
        apply ih htm htn htb
        all_goals first | simpa [pow_succ, mul_assoc] using hsmall | positivity
      _ ≤ _ := by
        apply exp_le_exp.mpr
        exact (mul_le_mul_of_nonneg_left hti (by have h₀ := zero_le_one.trans hgrowth; unfold population; positivity)).trans_eq (by rw [pow_succ]; ring)

private theorem tiltGrowth_le_horizon (M : Model d) (n k : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hk : k ≤ ⌈population (n+1) * H⌉₊) :
    tiltGrowth M n ^ k ≤ historyConcentrationConstant M (6*(H+1)) := by
  let A := 2 * (2 : ℝ)^M.T
  have hA : 0 ≤ A := by unfold A; positivity
  have hN : 0 ≤ population (n+1) := by unfold population; positivity
  have hk' : (k : ℝ) ≤ population (n+1) * H + 1 := (Nat.cast_le.mpr hk).trans
    (Nat.ceil_lt_add_one (mul_nonneg hN hH)).le
  have hratio : (k : ℝ)/((n+1)/2) ≤ 2*(6*(H+1))+1 := by
    apply (div_le_iff₀ (by positivity : 0 < ((n+1:ℝ)/2))).mpr (hk'.trans ?_)
    simp only [population, Nat.cast_add, Nat.cast_one]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hH, Nat.cast_nonneg (α := ℝ) n]
  change (1 + A/((n+1)/2))^k ≤ exp (A*(2*(6*(H+1))+1))
  calc
    _ ≤ (exp (A/((n+1)/2)))^k := pow_le_pow_left₀ (by positivity)
      (by simpa only [add_comm] using add_one_le_exp (A/((n+1)/2))) _
    _ = exp ((k : ℝ)*(A/((n+1)/2))) := (exp_nat_mul _ _).symm
    _ ≤ _ := exp_le_exp.mpr (by
      simpa only [div_eq_mul_inv, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left hratio hA)

/-- The G3.10 moment generating function at scale N/(K B), for any deterministic
Borel test w in [0,B] and any completed batch up to the ceiling of NH. -/
theorem integral_exp_recordMean_le_horizon (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (n k : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hk : k ≤ ⌈population (n+1) * H⌉₊) {w : Point d → ℝ} (hw : Measurable w)
    (hn : 0 ≤ w) {B : ℝ} (hB : 0 < B) (hb : ∀ x, w x ≤ B) :
    (∫ ω, exp (population (n+1) * recordMean S n ω k w / (historyConcentrationConstant M (6*(H+1)) * B))
      ∂runLaw M n) ≤ exp (2 * population (n+1) * (∫ x, w x ∂M.prior) / B) := by
  let K := historyConcentrationConstant M (6*(H+1))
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
  have hm := record_exp_iterate S hInv n k hg hpos hbound hsmall
  have hrec (ω) : recordMean S n ω k g = recordMean S n ω k w / (K*B) := by
    simp only [g, recordMean, Finset.sum_add_distrib, ← Finset.sum_div]
    ring
  simp_rw [hrec, ← mul_div_assoc] at hm
  apply hm.trans
  apply exp_le_exp.mpr
  change 2 * population (n+1) * tiltGrowth M n ^ k * (∫ x, w x / (K*B) ∂M.prior) ≤ _
  rw [integral_div]
  have hN : 0 ≤ population (n+1) := by unfold population; positivity
  have hπ : 0 ≤ ∫ x, w x ∂M.prior := integral_nonneg hn
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgr
    (by positivity : 0 ≤ 2 * population (n+1))) (div_nonneg hπ (mul_pos hK hB).le)
  refine h.trans_eq ?_
  change _ * K * _ = _
  field_simp

private theorem integrable_exp_scaled_recordMean (n k : ℕ) {w : Point d → ℝ}
    (hw : Measurable w) {B : ℝ} (hb : ∀ x, w x ≤ B) {c : ℝ} (hc : 0 < c) :
    Integrable (fun ω => exp (population (n+1) * recordMean S n ω k w / c)) (runLaw M n) := by
  have heq (ω) : population (n+1) * recordMean S n ω k w / c =
      population (n+1) * recordMean S n ω k (fun z => w z / c) := by
    simp only [recordMean, Finset.sum_add_distrib, ← Finset.sum_div]
    ring
  simp_rw [heq]
  exact integrable_exp_recordMean S n k (hw.div_const c)
    (fun z => div_le_div_of_nonneg_right (hb z) hc.le)

/-- G3.10 under the actual row law. Λ_k counts all initial positions and all 2k
completed births, including repeated sites. -/
theorem recordMean_exponential_tail (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (n k : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hk : k ≤ ⌈population (n+1) * H⌉₊) {w : Point d → ℝ} (hw : Measurable w)
    (hn : 0 ≤ w) {B : ℝ} (hB : 0 < B) (hb : ∀ x, w x ≤ B) (x : ℝ) :
    let K := historyConcentrationConstant M (6*(H+1))
    (runLaw M n).real {ω |
      2*K*(∫ z, w z ∂M.prior) + K*B*x/population (n+1) < recordMean S n ω k w} ≤ exp (-x) := by
  intro K
  let P := ∫ z, w z ∂M.prior
  let μ := runLaw M n
  let A := {ω | 2*K*P + K*B*x/population (n+1) < recordMean S n ω k w}
  let Y (ω : Noise M n) := exp (population (n+1) * recordMean S n ω k w / (K*B))
  let a := 2 * population (n+1) * P / B
  have hK : 0 < K := exp_pos _
  have hN : 0 < population (n+1) := by unfold population; positivity
  have hKB := mul_pos hK hB
  have hsub : A ⊆ {ω | exp (a+x) ≤ Y ω} := by
    intro ω h
    apply exp_le_exp.mpr
    change 2*K*P + K*B*x/population (n+1) < recordMean S n ω k w at h
    apply (le_div_iff₀ hKB).mpr
    apply le_of_lt
    calc
      (a+x)*(K*B) = population (n+1) * (2*K*P + K*B*x/population (n+1)) := by
        unfold a
        field_simp
      _ < _ := mul_lt_mul_of_pos_left h hN
  have hi : Integrable Y μ := integrable_exp_scaled_recordMean S n k hw hb hKB
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω => (exp_pos _ : 0 < Y ω).le) hi (exp (a+x))
  have h := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsub) (exp_pos _).le).trans
    (hm.trans (integral_exp_recordMean_le_horizon S hInv n k hH hk hw hn hB hb))
  apply (le_of_mul_le_mul_left _ (exp_pos (a+x)))
  change exp (a+x) * μ.real A ≤ exp (a+x)*exp (-x)
  simpa only [← exp_add, add_neg_cancel_right] using h

end ParticleReview.Batch
