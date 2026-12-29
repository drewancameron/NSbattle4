module

public import ParticleAdaptiveDriving
public import ParticleAdaptiveDrivingMoment
public import ParticleAdaptiveInnovationParam
public import ParticleAdaptiveBackwardRegularity

/-! # The oracle backward field on a predictable row

G2T.49 and G2T.52–53. The deterministic tests use the oracle response
at each right endpoint. Initialization and birth innovations both come
from the physical run of the specified rule. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (R : AdaptiveRule M) (c₀ c₁ κ : ℝ)

/-- Evaluate the deterministic oracle response on the actual driving noise. -/
def backwardNoise (t : ℝ) (f : Point d → ℝ) :=
  R.generalDrivingNoise t (oracleBackward M c₀ c₁ κ 0 t f) (fun s => oracleBackward M c₀ c₁ κ s t f)

/-- G2T.52 under the original row law. Each completed birth uses its own
event time, and the bound is uniform in the row and the terminal time on [0,H]. -/
theorem integral_backwardNoise_sq_le {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) (n : ℕ) :
    (∫ ω, (R.backwardNoise c₀ c₁ κ t f n ω)^2 ∂runLaw M.toSamplerData n) ≤
      (1+H) * Real.exp (4*H) * C^2 := by
  let N := population n
  have hN : 0 < N := by dsimp [N, population]; positivity
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  let B := C * Real.exp (2*H)
  have hmeas (s : ℝ) (hs : 0 ≤ s) : Measurable (oracleBackward M c₀ c₁ κ s t f) := by
    rcases le_total s t with h | h
    · exact (oracleBackwardRegular_of_model M c₀ c₁ κ t f hf ⟨C,hb⟩ s t hs h le_rfl).1
    · rwa [oracleBackward_eq_of_le M c₀ c₁ κ h]
  have hbound (s : ℝ) (hs : 0 ≤ s) (x) : |oracleBackward M c₀ c₁ κ s t f x| ≤ B := by
    rcases le_total s t with h | h
    · exact (abs_oracleBackward_le_exp M c₀ c₁ κ hs h hb x).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) hC)
    · rw [oracleBackward_eq_of_le M c₀ c₁ κ h]
      exact (hb x).trans (le_mul_of_one_le_right hC (Real.one_le_exp (by linarith [ht.1,ht.2])))
  let s (j : ℕ) := ((j+1 : ℕ) : ℝ) / N
  have hs (j) : 0 ≤ s j := div_nonneg (Nat.cast_nonneg _) hN.le
  have h := R.integral_initial_add_birth_sum_sq_le n (completed n t) (hmeas 0 le_rfl)
    (fun j => oracleBackward M c₀ c₁ κ (s j) t f) (fun j => hmeas _ (hs j)) (hbound 0 le_rfl)
    (fun j => hbound _ (hs j))
  have hfloor : (completed n t : ℝ) ≤ N * t := Nat.floor_le (mul_nonneg hN.le ht.1)
  have hk : (completed n t : ℝ) / N ≤ H :=
    ((div_le_iff₀ hN).mpr (by simpa only [mul_comm t N] using hfloor)).trans ht.2
  apply h.trans ((mul_le_mul_of_nonneg_right (add_le_add_right hk 1) (sq_nonneg B)).trans_eq ?_)
  rw [show 4*H = 2*H + 2*H by ring, Real.exp_add]
  dsimp [B]
  ring

/-- The discrepancy in G2T.59, as a real random variable on the common physical row. -/
def recordComparisonError (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) : ℝ :=
  R.centeredRecord n ω t f - R.backwardNoise c₀ c₁ κ t f n ω

/-- Borel evaluation of the driving field with simultaneous variation of the test,
terminal time, and physical run. In particular it permits the diagonals of G2T.57. -/
theorem measurable_backwardNoise_param {A : Type*} [MeasurableSpace A]
    (n : ℕ) {ω : A → Noise M.toSamplerData n} (hω : Measurable ω)
    {t : A → ℝ} (ht : Measurable t) {f : A → Point d → ℝ}
    (hf : Measurable (Function.uncurry f))
    (bf : ∀ a, ∃ B : ℝ, ∀ x, |f a x| ≤ B) :
    Measurable (fun a => R.backwardNoise c₀ c₁ κ (t a) (f a) n (ω a)) := by
  have hU (s : ℝ) (hs : 0 ≤ s) :
      Measurable (fun p : A × Point d => oracleBackward M c₀ c₁ κ s (t p.1) (f p.1) p.2) :=
    measurable_oracleBackward_param M c₀ c₁ κ
      measurable_const (ht.comp measurable_fst) (fun _ => hs) measurable_snd
      (f := fun p => f p.1) (hf.comp (measurable_fst.fst.prodMk measurable_snd))
  have hi (i : Label n) := (hU 0 le_rfl).comp (measurable_id.prodMk
    ((measurable_pi_apply i).comp hω.fst))
  have hprior := ((hU 0 le_rfl).stronglyMeasurable.integral_prod_right' (ν := M.prior)).measurable
  have hN : 0 < population n := by unfold population; positivity
  have hb (s : ℝ) (hs : 0 ≤ s) (a : A) :
      ∃ B : ℝ, ∀ x, |oracleBackward M c₀ c₁ κ s (t a) (f a) x| ≤ B := by
    rcases le_total s (t a) with h | h
    · exact ⟨_,abs_oracleBackward_le_exp M c₀ c₁ κ hs h (bf a).choose_spec⟩
    · rw [oracleBackward_eq_of_le M c₀ c₁ κ h]
      exact bf a
  let u (j : ℕ) := ((j+1 : ℕ) : ℝ)/population n
  have hu (j : ℕ) : 0 ≤ u j := div_nonneg (Nat.cast_nonneg _) hN.le
  have hη (j : ℕ) := R.measurable_birthInnovation_param n j hω
    (f := fun a => oracleBackward M c₀ c₁ κ (u j) (t a) (f a))
    (hU (u j) (hu j)) (hb (u j) (hu j))
  have hk : Measurable fun a => completed n (t a) := (measurable_const.mul ht).nat_floor
  have hsum := (measurable_from_prod_countable_left
    (f := fun p : A × ℕ => ∑ j ∈ Finset.range p.2, R.birthInnovation n j
      (oracleBackward M c₀ c₁ κ (((j+1 : ℕ) : ℝ)/population n) (t p.1) (f p.1)) (ω p.1))
    (fun k => Finset.measurable_sum (Finset.range k) fun j _ => hη j)).comp (measurable_id.prodMk hk)
  exact ((((Finset.measurable_sum _ (fun i _ => hi i)).div_const _).sub hprior).const_mul _
    |>.add (hsum.div_const _))

/-- A fixed-row envelope on the full time interval. Its growth in N is harmless
for parameter integration at fixed N. -/
theorem abs_backwardNoise_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |R.backwardNoise c₀ c₁ κ t f n ω| ≤ 2 * Real.sqrt (population n) * (1+H) * (C * Real.exp (2*H)) := by
  let N := population n
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hroot := Real.sqrt_pos.mpr hN
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  let B := C * Real.exp (2*H)
  have hB : 0 ≤ B := mul_nonneg hC (Real.exp_pos _).le
  have hU {s : ℝ} (hs : 0 ≤ s) (x) : |oracleBackward M c₀ c₁ κ s t f x| ≤ B := by
    rcases le_total s t with h | h
    · exact (abs_oracleBackward_le_exp M c₀ c₁ κ hs h hb x).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) hC)
    · rw [oracleBackward_eq_of_le M c₀ c₁ κ h]
      exact (hb x).trans (le_mul_of_one_le_right hC (Real.one_le_exp (by linarith [ht.1,ht.2])))
  let D := M.toSamplerData
  have hprior : |∫ x, oracleBackward M c₀ c₁ κ 0 t f x ∂M.prior| ≤ B :=
    (norm_integral_le_of_norm_le_const (μ := M.prior) (f := oracleBackward M c₀ c₁ κ 0 t f) (C := B)
      (ae_of_all _ (hU le_rfl))).trans_eq (by simp)
  have hlive : |NestedSampling.liveMean D n ω 0 (oracleBackward M c₀ c₁ κ 0 t f)| ≤ B := by
    change |(∑ i, oracleBackward M c₀ c₁ κ 0 t f (ω.1 i)) / N| ≤ B
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hU le_rfl (ω.1 i))).trans_eq
      (by simp [Label, N, population, nsmul_eq_mul, mul_comm]))
  have hk : (completed n t : ℝ) ≤ N * H :=
    (Nat.floor_le (mul_nonneg hN.le ht.1)).trans (mul_le_mul_of_nonneg_left ht.2 hN.le)
  let η (j : ℕ) := R.birthInnovation n j (oracleBackward M c₀ c₁ κ (((j+1 : ℕ) : ℝ) / N) t f) ω
  have hη (j : ℕ) : |η j| ≤ 2*B := R.abs_birthInnovation_le n j _
    (hU (s := ((j+1 : ℕ) : ℝ)/N) (by positivity)) ω
  have hsum : |∑ j ∈ Finset.range (completed n t), η j| ≤ N * H * (2*B) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j _ => hη j)).trans
      (by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 2*B)))
  unfold backwardNoise generalDrivingNoise
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (add_le_add (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hlive hprior)) hroot.le)
    (div_le_div_of_nonneg_right hsum hroot.le)).trans_eq
  change Real.sqrt N * (B+B) + N*H*(2*B)/Real.sqrt N = 2*Real.sqrt N*(1+H)*B
  field_simp
  nlinarith only [Real.sq_sqrt hN.le, show Real.sqrt N ^ 2 * (H*B) = N*(H*B)
    by rw [Real.sq_sqrt hN.le], show Real.sqrt N ^ 2 * B = N * B by rw [Real.sq_sqrt hN.le]]

end ParticleReview.AdaptiveRule
