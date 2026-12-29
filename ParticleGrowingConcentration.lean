module

public import ParticleGrowingDomination
public import HistoricalConcentration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Pi

/-! # Exponential concentration of historical records with growing batches

G3.8–10 with K independent blocks conditional on the order. The
conditional exponential moment is the Kth power of a single prediction.
The total backward tilt over the horizon stays bounded for K/N ≤ 1/2. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real NestedSampling EvidenceBounds
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem scaled_recordMean_eq (k : Width n) (j : ℕ) (ω : Noise M k) (f : Point d → ℝ) :
    population n * recordMean S k ω j f =
      (∑ i, f (ω.1 i)) + ∑ l ∈ Finset.range j,
        (∑ a, f (birth S k ω (l+1) a)) := by
  have hN : 0 < population n := by unfold population; positivity
  rw [recordMean, mul_div_cancel₀ _ hN.ne']

private theorem integrable_exp_recordMean (k : Width n) (j : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, f x ≤ B) :
    Integrable (fun ω => exp (population n * recordMean S k ω j f)) (runLaw M k) := by
  apply Integrable.of_bound (measurable_const.mul
    (measurable_recordMean S k j hf)).exp.aestronglyMeasurable
    (exp (population n*B + j*(width k * B)))
  apply ae_of_all
  intro ω
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_le_exp, Pi.mul_apply, scaled_recordMean_eq]
  have h := add_le_add
    (Finset.sum_le_sum (s := (Finset.univ : Finset (Label n))) fun i _ => hb (ω.1 i))
    (Finset.sum_le_sum (s := Finset.range j) fun l _ =>
      Finset.sum_le_sum (s := (Finset.univ : Finset (Slot k))) fun a _ => hb (birth S k ω (l+1) a))
  simpa [Label, Slot, width, population, nsmul_eq_mul, mul_add] using h

theorem condExp_exp_recordMean_succ (k : Width n) (j : ℕ) {g : Point d → ℝ}
    (hg : Measurable g) {B : ℝ} (hb : ∀ x, g x ≤ B) :
    (runLaw M k)[fun ω => exp (population n * recordMean S k ω (j+1) g) |
      historyFiltration M k j] =ᵐ[runLaw M k] fun ω =>
        exp (population n * recordMean S k ω j g) *
          prediction S k (live S k ω j) (ω.2 j).1 (fun x => exp (g x)) ^ width k := by
  let μ := runLaw M k
  let F := historyFiltration M k j
  let A (ω : Noise M k) := exp (population n * recordMean S k ω j g)
  let b (y : Slot k → Point d) := exp (∑ i, g (y i))
  have hA : Measurable[F] A :=
    (measurable_const.mul (measurable_recordMean_history S k j hg)).exp
  have hbb : BB b := by
    refine ⟨(Finset.measurable_fun_sum _ (fun i _ => hg.comp (measurable_pi_apply i))).exp,
      exp (width k * B),fun y => ?_⟩
    rw [abs_of_pos (exp_pos _),exp_le_exp]
    simpa only [Finset.sum_const,Finset.card_univ,Slot,width,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hb (y i))
  let Y := fun ω => b (birth S k ω (j+1))
  have hbi : Integrable Y μ := .of_bound
    (hbb.meas.comp (measurable_birth S k (j+1))).aestronglyMeasurable _
    (ae_of_all _ fun ω => hbb.bound.choose_spec _)
  have heq : (fun ω => exp (population n * recordMean S k ω (j+1) g)) = A*Y := by
    funext ω
    simp only [Pi.mul_apply,A,Y,b,scaled_recordMean_eq,Finset.sum_range_succ,← add_assoc,exp_add]
  have hi := integrable_exp_recordMean S k (j+1) hg hb
  rw [heq] at hi ⊢
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hA.stronglyMeasurable hi hbi,
    condExp_birth_history S k j (hbb.comp measurable_snd)] with ω hm hp
  change μ[Y | F] ω = ∫ y, b y ∂Measure.pi (fun _ : Slot k =>
    childLaw S k (live S k ω j) (ω.2 j).1) at hp
  rw [hm, Pi.mul_apply, hp]
  congr 1
  simp only [b,Real.exp_sum]
  simpa only [Slot,Fintype.card_fin,width,prediction] using
    integral_fintype_prod_eq_pow (ι := Slot k) (μ := childLaw S k (live S k ω j) (ω.2 j).1)
      (fun x => exp (g x))

private def historyTilt (k : Width n) (g : Point d → ℝ) (x : Point d) : ℝ :=
  g x + refreshEnvelope S.moves (fun y => exp (g y) - 1) x / ((↑(n-k.val : ℕ)+1 : ℝ)/width k)

theorem condExp_exp_recordMean_succ_le (k : Width n) (j : ℕ) {g : Point d → ℝ}
    (hg : Measurable g) (hpos : 0 ≤ g) {B : ℝ} (hb : ∀ x, g x ≤ B) :
    (runLaw M k)[fun ω => exp (population n * recordMean S k ω (j+1) g) |
      historyFiltration M k j] ≤ᵐ[runLaw M k] fun ω =>
        exp (population n * recordMean S k ω j (fun x =>
          g x + refreshEnvelope S.moves (fun y => exp (g y) - 1) x / ((↑(n-k.val : ℕ)+1 : ℝ)/width k))) := by
  let f (x : Point d) := exp (g x) - 1
  let E := refreshEnvelope S.moves f
  have hf : Measurable f := hg.exp.sub measurable_const
  have hn : 0 ≤ f := fun x => sub_nonneg.mpr (one_le_exp_iff.mpr (hpos x))
  have hB (x) : |f x| ≤ exp B := by
    rw [abs_of_nonneg (hn x)]
    exact (sub_le_self _ zero_le_one).trans (exp_le_exp.mpr (hb x))
  have hN : 0 < population n := by unfold population; positivity
  filter_upwards [condExp_exp_recordMean_succ S k j hg hb] with ω he
  rw [he]
  let X := live S k ω j
  let o := (ω.2 j).1
  let P := prediction S k X o f
  have hP : P ≤ population n * (recordMean S k ω j E / (↑(n-k.val : ℕ)+1 : ℝ)) := by
    rw [mul_comm]
    exact (div_le_iff₀ hN).mp (prediction_div_le_record S k j ω hf hn hB)
  have hbb : BB (fun x => exp (g x)) :=
    ⟨hg.exp, exp B, fun x => (abs_of_pos (exp_pos _)).le.trans (exp_le_exp.mpr (hb x))⟩
  have hsq : prediction S k X o (fun x => exp (g x)) ^ width k ≤ exp (width k * P) := by
    have hi : Integrable (fun x => exp (g x)) (childLaw S k X o) :=
      .of_bound hg.exp.aestronglyMeasurable _ (ae_of_all _ hbb.bound.choose_spec)
    rw [exp_nat_mul,prediction]
    apply pow_le_pow_left₀ (integral_nonneg fun x => (exp_pos _).le)
    refine le_trans ?_ (add_one_le_exp P)
    unfold P prediction f
    rw [integral_sub hi (integrable_const _)]
    simp
  refine (mul_le_mul_of_nonneg_left hsq (exp_pos _).le).trans ?_
  rw [← exp_add]
  apply exp_le_exp.mpr
  refine (add_le_add_right (mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg _)) _).trans_eq ?_
  change _ = population n * recordMean S k ω j (fun x => g x + E x / _)
  simp only [recordMean, Finset.sum_add_distrib, ← Finset.sum_div, div_div_eq_mul_div, ← Finset.sum_mul]
  ring

private theorem exp_recordMean_zero (k : Width n) (g : Point d → ℝ) :
    (∫ ω, exp (population n * recordMean S k ω 0 g) ∂runLaw M k) =
      (∫ x, exp (g x) ∂M.prior)^(n+2) := by
  simp_rw [scaled_recordMean_eq, Finset.range_zero, Finset.sum_empty, add_zero, Real.exp_sum]
  change (∫ ω, (fun X : Label n → Point d => ∏ i, exp (g (X i))) ω.1 ∂
    (Measure.pi fun _ : Label n => M.prior).prod (Measure.infinitePi fun _ : ℕ => eventLaw M k)) = _
  rw [integral_fun_fst (fun X : Label n → Point d => ∏ i, exp (g (X i)))]
  simpa [Label] using (integral_fintype_prod_eq_pow (ι := Label n) (μ := M.prior) (fun x => exp (g x)))

private def tiltGrowth (M : Model d) (k : Width n) : ℝ :=
  1 + 2 * (2 : ℝ)^M.T / ((↑(n-k.val : ℕ)+1 : ℝ)/width k)

private theorem tilt_estimates (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (k : Width n) {g : Point d → ℝ}
    (hg : Measurable g) (hn : 0 ≤ g) {B : ℝ} (hb : ∀ x, g x ≤ B) (hB : B ≤ 1) :
    Measurable (historyTilt S k g) ∧ 0 ≤ historyTilt S k g ∧
    (∀ x, historyTilt S k g x ≤ tiltGrowth M k * B) ∧
    (∫ x, historyTilt S k g x ∂M.prior) ≤ tiltGrowth M k * ∫ x, g x ∂M.prior := by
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
      (by positivity : 0 ≤ ((↑(n-k.val : ℕ)+1:ℝ)/width k)))).trans_eq (by unfold tiltGrowth; ring)
  · change (∫ x, g x + E x / ((↑(n-k.val : ℕ)+1 : ℝ)/width k) ∂M.prior) ≤ _
    rw [integral_add hgi (hEi.div_const _), integral_div,
      integral_refreshEnvelope M S.moves S.markov_moves hInv hf hfn hfb, S.length_moves]
    apply (add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hπ
      (by positivity : 0 ≤ (2:ℝ)^M.T)) (by positivity : 0 ≤ ((↑(n-k.val : ℕ)+1:ℝ)/width k))) _).trans_eq
    unfold tiltGrowth
    ring

/-- Through j completed batches, the exponential estimate can be iterated whenever
the initial value of the backward norm envelope is at most one (G3.8–9). -/
private theorem record_exp_iterate (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (k : Width n) (j : ℕ) {g : Point d → ℝ}
    (hg : Measurable g) (hn : 0 ≤ g) {B : ℝ} (hb : ∀ x, g x ≤ B)
    (hsmall : tiltGrowth M k ^ j * B ≤ 1) :
    (∫ ω, exp (population n * recordMean S k ω j g) ∂runLaw M k) ≤
      exp (2 * population n * tiltGrowth M k ^ j * ∫ x, g x ∂M.prior) := by
  have hgrowth : 1 ≤ tiltGrowth M k := le_add_of_nonneg_right (by positivity)
  have hB0 : 0 ≤ B := (hn 0).trans (hb 0)
  induction j generalizing g B with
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
  | succ j ih =>
    let μ := runLaw M k
    have hB := (le_mul_of_one_le_left hB0 (one_le_pow₀ hgrowth)).trans hsmall
    obtain ⟨htm, htn, htb, hti⟩ := tilt_estimates S hInv k hg hn hb hB
    have hF := (historyFiltration M k).le j
    calc
      _ ≤ ∫ ω, exp (population n * recordMean S k ω j (historyTilt S k g)) ∂μ := by
        rw [← integral_condExp (m := historyFiltration M k j) hF]
        exact integral_mono_ae integrable_condExp (integrable_exp_recordMean S k j htm htb)
          (condExp_exp_recordMean_succ_le S k j hg hn hb)
      _ ≤ exp (2 * population n * tiltGrowth M k ^ j * ∫ x, historyTilt S k g x ∂M.prior) := by
        apply ih htm htn htb
        all_goals first | simpa [pow_succ, mul_assoc] using hsmall | positivity
      _ ≤ _ := by
        apply exp_le_exp.mpr
        exact (mul_le_mul_of_nonneg_left hti (by have h₀ := zero_le_one.trans hgrowth; unfold population; positivity)).trans_eq (by rw [pow_succ]; ring)

/-- For j ≤ ⌈H/p⌉ the cumulative tilt is controlled by jp/(1-p).
The extra one allows for the ceiling, even when p = 1/2. -/
theorem tilt_ratio_le_horizon (k : Width n) (j : ℕ) (hk : fraction k ≤ 1/2)
    {H : ℝ} (hH : 0 ≤ H) (hj : j ≤ ⌈H / fraction k⌉₊) :
    (j:ℝ) / ((↑(n-k.val : ℕ)+1 : ℝ)/width k) ≤ 2*H+1 := by
  have hN : 0 < population n := by unfold population; positivity
  have hp := fraction_pos k
  have h := (Nat.cast_le.mpr hj).trans (Nat.ceil_lt_add_one (div_nonneg hH hp.le)).le
  have hb := mul_le_mul_of_nonneg_right h hp.le
  rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hb
  have he : ((↑(n-k.val : ℕ)+1 : ℝ)/width k) = (1-fraction k)/fraction k := by
    rw [survivor_fraction, fraction,div_div_div_cancel_right₀ hN.ne']
    simp only [Nat.cast_succ]
  rw [he,div_div_eq_mul_div,div_le_iff₀ (sub_pos.mpr (fraction_lt_one k))]
  nlinarith only [hb,hk,mul_le_mul_of_nonneg_left hk hH]

private theorem tiltGrowth_le_horizon (M : Model d) (k : Width n) (j : ℕ)
    (hk : fraction k ≤ 1/2) {H : ℝ} (hH : 0 ≤ H) (hj : j ≤ ⌈H / fraction k⌉₊) :
    tiltGrowth M k ^ j ≤ historyConcentrationConstant M H := by
  let A := 2 * (2 : ℝ)^M.T
  let D := (↑(n-k.val : ℕ)+1 : ℝ)/width k
  have hA : 0 ≤ A := by unfold A; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hratio : (j : ℝ)/D ≤ 2*H+1 := tilt_ratio_le_horizon k j hk hH hj
  change (1 + A/D)^j ≤ exp (A*(2*H+1))
  calc
    _ ≤ (exp (A/D))^j := pow_le_pow_left₀ (by positivity)
      (by simpa only [add_comm] using add_one_le_exp (A/D)) _
    _ = exp ((j : ℝ)*(A/D)) := (exp_nat_mul _ _).symm
    _ ≤ _ := exp_le_exp.mpr (by
      simpa only [div_eq_mul_inv, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left hratio hA)

/-- The G3.10 moment generating function at scale N/(K B), for any deterministic
Borel test w in [0,B] and any completed batch through the ceiling of H/p. -/
theorem integral_exp_recordMean_le_horizon (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (k : Width n) (j : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hk : fraction k ≤ 1/2) (hj : j ≤ ⌈H / fraction k⌉₊) {w : Point d → ℝ} (hw : Measurable w)
    (hn : 0 ≤ w) {B : ℝ} (hB : 0 < B) (hb : ∀ x, w x ≤ B) :
    (∫ ω, exp (population n * recordMean S k ω j w / (historyConcentrationConstant M H * B))
      ∂runLaw M k) ≤ exp (2 * population n * (∫ x, w x ∂M.prior) / B) := by
  let K := historyConcentrationConstant M H
  let g := fun x => w x / (K*B)
  have hK : 0 < K := exp_pos _
  have hg : Measurable g := hw.div_const _
  have hpos : 0 ≤ g := fun x => div_nonneg (hn x) (mul_pos hK hB).le
  have hbound (x) : g x ≤ 1/K := by
    unfold g
    rw [div_le_div_iff₀ (mul_pos hK hB) hK]
    linarith only [mul_le_mul_of_nonneg_right (hb x) hK.le]
  have hgr := tiltGrowth_le_horizon M k j hk hH hj
  have hsmall : tiltGrowth M k ^ j * (1/K) ≤ 1 := by
    rw [mul_one_div, div_le_one hK]
    exact hgr
  have hm := record_exp_iterate S hInv k j hg hpos hbound hsmall
  have hrec (ω) : recordMean S k ω j g = recordMean S k ω j w / (K*B) := by
    simp only [g, recordMean, ← Finset.sum_div]
    ring
  simp_rw [hrec, ← mul_div_assoc] at hm
  apply hm.trans
  apply exp_le_exp.mpr
  change 2 * population n * tiltGrowth M k ^ j * (∫ x, w x / (K*B) ∂M.prior) ≤ _
  rw [integral_div]
  have hN : 0 ≤ population n := by unfold population; positivity
  have hπ : 0 ≤ ∫ x, w x ∂M.prior := integral_nonneg hn
  have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgr
    (by positivity : 0 ≤ 2 * population n)) (div_nonneg hπ (mul_pos hK hB).le)
  refine h.trans_eq ?_
  change _ * K * _ = _
  field_simp

private theorem integrable_exp_scaled_recordMean (k : Width n) (j : ℕ) {w : Point d → ℝ}
    (hw : Measurable w) {B : ℝ} (hb : ∀ x, w x ≤ B) {c : ℝ} (hc : 0 < c) :
    Integrable (fun ω => exp (population n * recordMean S k ω j w / c)) (runLaw M k) := by
  have heq (ω) : population n * recordMean S k ω j w / c =
      population n * recordMean S k ω j (fun z => w z / c) := by
    simp only [recordMean, ← Finset.sum_div]
    ring
  simp_rw [heq]
  exact integrable_exp_recordMean S k j (hw.div_const c)
    (fun z => div_le_div_of_nonneg_right (hb z) hc.le)

/-- G3.10 under the actual row law. Λ_k counts all initial positions and every
completed birth, including repeated sites. -/
theorem recordMean_exponential_tail (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (k : Width n) (j : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hk : fraction k ≤ 1/2) (hj : j ≤ ⌈H / fraction k⌉₊) {w : Point d → ℝ} (hw : Measurable w)
    (hn : 0 ≤ w) {B : ℝ} (hB : 0 < B) (hb : ∀ x, w x ≤ B) (x : ℝ) :
    let K := historyConcentrationConstant M H
    (runLaw M k).real {ω |
      2*K*(∫ z, w z ∂M.prior) + K*B*x/population n < recordMean S k ω j w} ≤ exp (-x) := by
  intro K
  let P := ∫ z, w z ∂M.prior
  let μ := runLaw M k
  let A := {ω | 2*K*P + K*B*x/population n < recordMean S k ω j w}
  let Y (ω : Noise M k) := exp (population n * recordMean S k ω j w / (K*B))
  let a := 2 * population n * P / B
  have hK : 0 < K := exp_pos _
  have hN : 0 < population n := by unfold population; positivity
  have hKB := mul_pos hK hB
  have hsub : A ⊆ {ω | exp (a+x) ≤ Y ω} := by
    intro ω h
    apply exp_le_exp.mpr
    change 2*K*P + K*B*x/population n < recordMean S k ω j w at h
    apply (le_div_iff₀ hKB).mpr
    apply le_of_lt
    calc
      (a+x)*(K*B) = population n * (2*K*P + K*B*x/population n) := by
        unfold a
        field_simp
      _ < _ := mul_lt_mul_of_pos_left h hN
  have hi : Integrable Y μ := integrable_exp_scaled_recordMean S k j hw hb hKB
  have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun ω => (exp_pos _ : 0 < Y ω).le) hi (exp (a+x))
  have h := (mul_le_mul_of_nonneg_left (measureReal_mono (μ := μ) hsub) (exp_pos _).le).trans
    (hm.trans (integral_exp_recordMean_le_horizon S hInv k j hH hk hj hw hn hB hb))
  apply (le_of_mul_le_mul_left _ (exp_pos (a+x)))
  change exp (a+x) * μ.real A ≤ exp (a+x)*exp (-x)
  simpa only [← exp_add, add_neg_cancel_right] using h

end ParticleReview.Growing
