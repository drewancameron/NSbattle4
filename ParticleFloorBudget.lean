module

public import ParticleFloorFamilyBounds
public import ParticleFloorHistory
import RefreshDrift

/-! # Predictable sums under a lower covariance bound

The predictable sum includes the mean of the initial sample. A small
fixed Bernstein tilt bounds the observed record by this sum and a
crossing error. The next conditional mean uses the same sum through
the observed record. Iteration costs a constant on each fixed horizon. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M) {m H θ : ℝ}

def predictableMean (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (f : Point d → ℝ) :=
  (∫ x, f x ∂M.prior) + (∑ j ∈ Finset.range k, S.predict n j f ω) / population n

theorem numerator_eq_predictableMean (n k : ℕ) (f : Point d → ℝ) (ω : Noise M.toSamplerData n) :
    S.sourceNumerator n f k ω =
      population n * (S.recordMean n ω k f - S.predictableMean n ω k f) := by
  rw [sourceNumerator_eq_recordMean,predictableMean]
  have hn : 0 < population n := by unfold population; positivity
  field_simp
  ring

theorem predictableMean_compare (n k : ℕ) (ω : Noise M.toSamplerData n)
    {f g : Point d → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hn : 0 ≤ f) (hle : f ≤ g) {B : ℝ} (hb : ∀ x, g x ≤ B) :
    0 ≤ S.predictableMean n ω k f ∧ S.predictableMean n ω k f ≤ S.predictableMean n ω k g := by
  have bf (x) := (abs_of_nonneg (hn x)).trans_le ((hle x).trans (hb x))
  have bg (x) := (abs_of_nonneg ((hn x).trans (hle x))).trans_le (hb x)
  have hi (μ : Measure (Point d)) [IsFiniteMeasure μ] :
      (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ :=
    integral_mono_of_nonneg (ae_of_all _ hn) (.of_bound hg.aestronglyMeasurable B
      (ae_of_all _ bg)) (ae_of_all _ hle)
  have hp j : 0 ≤ S.predict n j f ω ∧ S.predict n j f ω ≤ S.predict n j g ω := by
    rw [S.predict_eq_integral n j hf bf,S.predict_eq_integral n j hg bg]
    exact ⟨integral_nonneg hn,hi _⟩
  have hN : 0 ≤ population n := by unfold population; positivity
  exact ⟨add_nonneg (integral_nonneg hn)
    (div_nonneg (Finset.sum_nonneg fun j _ => (hp j).1) hN),
    add_le_add (hi _) (div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => (hp j).2) hN)⟩

theorem proxy_le_predictableMean (n k : ℕ) (ω : Noise M.toSamplerData n)
    {g : Point d → ℝ} (hg : Measurable g) :
    S.sourceVarianceProxy n k g ω ≤ S.predictableMean n ω k (fun x => g x ^ 2) := by
  unfold sourceVarianceProxy predictableMean
  apply add_le_add (variance_le_expectation_sq hg.aestronglyMeasurable)
  apply div_le_div_of_nonneg_right _ (by unfold population; positivity)
  apply Finset.sum_le_sum
  intro j _
  rw [show (fun x => g x ^ 2) = g*g by ext; simp [sq]]
  exact sub_le_self _ (mul_self_nonneg _)

private theorem proxy_small (n k : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hf : Measurable f) (hn : 0 ≤ f) (hb : ∀ x, f x ≤ 4) :
    S.sourceVarianceProxy n k f ω ≤ 4 * S.predictableMean n ω k f := by
  have he : S.predictableMean n ω k (fun x => 4 * f x) = 4 * S.predictableMean n ω k f := by
    simp only [predictableMean,predict,survivorRefreshMean,refreshProduct_const_mul,
      integral_const_mul,← Finset.mul_sum,mul_div_assoc,mul_add]
  rw [← he]
  exact (S.proxy_le_predictableMean n k ω hf).trans
    (S.predictableMean_compare n k ω (hf.pow_const 2) (hf.const_mul 4)
      (fun _ => sq_nonneg _) (fun x => by rw [sq]; exact mul_le_mul_of_nonneg_right (hb x) (hn x))
      (B := 16) (fun x => by linarith [hb x])).2

/-- One constant works for all nonnegative tests bounded by four, for
all masses and all covariance eigenvalues above the floor. -/
theorem floor_predict (hm : 0 < m) (hS : InGaussianFloor M S m) (ht : θ ∈ Ioc (0:ℝ) 1) :
    ∃ D : ℝ, 0 < D ∧ ∀ (n k J : ℕ), k ≤ J → ∀ (ω : Noise M.toSamplerData n)
      (f : Point d → ℝ), Measurable f → 0 ≤ f → (∀ x, f x ≤ 4) →
      S.predict n k f ω / population n ≤
        (S.recordMean n ω k f + D * (∫ x, f x ∂M.prior)^θ *
          S.recordMean n ω J (floorWeight M θ)) / (n+1:ℝ) := by
  obtain ⟨D,hD,h⟩ := floorProduct_le M hm ⟨ht.1.le,ht.2⟩ M.T
  refine ⟨4*D,by positivity,?_⟩
  intro n k J hk ω f hf hn hb
  let X := S.live n ω k
  let o := (ω.2 k).1
  let W := floorWeight M θ
  let a := ∫ x, f x ∂M.prior
  have ha : 0 ≤ a := integral_nonneg hn
  have hW : 0 ≤ W := fun x => (floorWeight_pos M θ x).le
  let A := 4*D*a^θ
  have hA : 0 ≤ A := by unfold A; positivity
  obtain ⟨B,hl,he⟩ := hS (k := k) X o
  have hp (q x) : refreshProduct M (S.select n k X o).moves q f x ≤ f x + A * W x := by
    rw [he,gaussianSchedule_moves]
    have hs := h B hl q (fun y => (1/4:ℝ) * f y) (hf.const_mul _)
      (fun y => ⟨mul_nonneg (by norm_num) (hn y),by linarith [hb y]⟩) x
    rw [refreshProduct_const_mul,integral_const_mul] at hs
    have hu := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity : 0 ≤ 1/4*a) (by linarith : 1/4*a ≤ a) ht.1.le)
      hD.le) (hW x)
    unfold A
    change 1/4 * _ ≤ 1/4 * f x + D * (1/4*a)^θ * W x at hs
    linarith
  have hpred : S.predict n k f ω ≤ S.survivorMean n k ω f + A * S.survivorMean n k ω W := by
    unfold predict survivorRefreshMean survivorMean
    dsimp only
    rw [← mul_div_assoc,← add_div,Finset.mul_sum,← Finset.sum_add_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => hp _ _) (by positivity)
  have hN : 0 < population n := by unfold population; positivity
  have hu := hpred.trans (add_le_add (S.survivorMean_le_recordMean n k k ω le_rfl hn)
    (mul_le_mul_of_nonneg_left (S.survivorMean_le_recordMean n k J ω hk hW) hA))
  refine (div_le_div_of_nonneg_right hu hN.le).trans_eq ?_
  change _ = (S.recordMean n ω k f + A * S.recordMean n ω J W) / _
  field_simp

/-- A single noise bound through J controls both sums at every prefix. -/
theorem floor_budget (n J : ℕ) (hH : 0 ≤ H) (hJ : J ≤ ⌈population n * H⌉₊)
    (ω : Noise M.toSamplerData n) {f : Point d → ℝ} (hf : Measurable f)
    (hn : 0 ≤ f) (hb : ∀ x, f x ≤ 4) {U A : ℝ} (hu : 0 ≤ U) (ha : 0 ≤ A)
    (hp : ∀ k ≤ J, S.predict n k f ω / population n ≤ (S.recordMean n ω k f + A) / (n+1:ℝ))
    (hc : ∀ k ≤ J, (1/16:ℝ) * |S.sourceNumerator n f k ω| ≤ U +
      bernsteinCoeff (1/16) 4 * (population n * S.sourceVarianceProxy n k f ω)) :
    ∀ k ≤ J, S.recordMean n ω k f + S.predictableMean n ω k f ≤
      3 * exp (2 * (2*H+1)) * ((∫ x, f x ∂M.prior) + A + 16 * U / population n) := by
  let N := population n
  let R k := S.recordMean n ω k f
  let P k := S.predictableMean n ω k f
  let L := A + 16 * U / N
  have hN : 0 < N := by unfold N population; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hR k (hk : k ≤ J) : R k ≤ 2 * P k + 16 * U / N := by
    have h := hc k hk
    rw [numerator_eq_predictableMean,show bernsteinCoeff (1/16) 4 = 1/256 by
      norm_num [bernsteinCoeff]] at h
    have hV := mul_le_mul_of_nonneg_left (S.proxy_small n k ω hf hn hb) hN.le
    have hP := mul_nonneg hN.le (S.predictableMean_compare n k ω hf hf hn le_rfl hb).1
    rw [← sub_le_iff_le_add',le_div_iff₀ hN]
    unfold R P N at *
    linarith only [h,hV,hP,le_abs_self (population n * (S.recordMean n ω k f - S.predictableMean n ω k f))]
  have hit k (hk : k ≤ J) : P k + L ≤
      (1 + 2 / (n+1:ℝ))^k * ((∫ x, f x ∂M.prior) + L) := by
    induction k with
    | zero => simp [P,predictableMean]
    | succ k ih =>
      have hk' := (Nat.le_succ k).trans hk
      have hs : P (k+1) = P k + S.predict n k f ω / N := by
        simp only [P,predictableMean,N,Finset.sum_range_succ,add_div,add_assoc]
      rw [hs,pow_succ',mul_assoc]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hk') (by positivity))
      have hx : S.predict n k f ω / N ≤ (2 * (P k + L)) / (n+1:ℝ) :=
        (hp k hk').trans (div_le_div_of_nonneg_right (by
          change R k + A ≤ _
          have hl : L = A + 16*U/N := rfl
          linarith [hR k hk']) (by positivity))
      rw [add_mul,one_mul,div_mul_eq_mul_div]
      linarith
  intro k hk
  have hh := (hit k hk).trans (mul_le_mul_of_nonneg_right
    (recordGrowth_le_horizon n k hH (hk.trans hJ) (by norm_num : (0:ℝ) ≤ 2))
    (add_nonneg (integral_nonneg hn) hL))
  change R k + P k ≤ _
  have hl : L = A + 16*U/N := rfl
  rw [mul_assoc (3:ℝ),add_assoc _ A,← show L = A + 16*U/population n from rfl]
  linarith [hR k hk]

end ParticleReview.AdaptiveRule
