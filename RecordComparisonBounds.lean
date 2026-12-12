module

public import BackwardNoiseMoment
public import CenteredRecordRecursion

/-! # Physical coordinates in the iterated record comparison -/

@[expose] public section
noncomputable section
open MeasureTheory Set
namespace NestedSampling
variable {d : ℕ}

/-- The discrepancy in G2T.59, as a real random variable on the common physical row. -/
def recordComparisonError (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) : ℝ :=
  centeredRecord M n ω t f - backwardNoise M t f n ω

/-- Borel evaluation of the driving field with simultaneous variation of the test,
terminal time, and physical run. In particular it permits the diagonals of G2T.57. -/
theorem measurable_backwardNoise_param {A : Type*} [MeasurableSpace A]
    (M : Model d) (n : ℕ) {ω : A → Noise M.toSamplerData n} (hω : Measurable ω)
    {t : A → ℝ} (ht : Measurable t) {f : A → Point d → ℝ}
    (hf : Measurable (Function.uncurry f)) {C : ℝ} (hb : ∀ a x, |f a x| ≤ C) :
    Measurable (fun a => backwardNoise M (t a) (f a) n (ω a)) := by
  obtain ⟨m,hm⟩ := M.minimum_zero
  have hU (s : ℝ) (hs : 0 ≤ s) :
      Measurable (fun p : A × Point d => backward M s (t p.1) (f p.1) p.2) :=
    measurable_backward_param M hm (fun a g _ _ => M.tau_eq_massAngularTrace hm a g)
      measurable_const (ht.comp measurable_fst) (fun _ => hs) measurable_snd
      (f := fun p => f p.1) (hf.comp (measurable_fst.fst.prodMk measurable_snd)) (fun p => hb p.1)
  have hi (i : Label n) := (hU 0 le_rfl).comp (measurable_id.prodMk
    ((measurable_pi_apply i).comp hω.fst))
  have hprior := ((hU 0 le_rfl).stronglyMeasurable.integral_prod_right' (ν := M.prior)).measurable
  have hN : 0 < population n := by unfold population; positivity
  have hη (j : ℕ) := measurable_birthInnovation_param M.toSamplerData n hω
    (measurable_const (a := j)) (f := fun a => backward M (((j+1 : ℕ) : ℝ)/population n) (t a) (f a)) (hU (((j+1 : ℕ) : ℝ)/population n) (by positivity))
  have hk : Measurable fun a => completed n (t a) := (measurable_const.mul ht).nat_floor
  have hsum := (measurable_from_prod_countable_left
    (f := fun p : A × ℕ => ∑ j ∈ Finset.range p.2, birthInnovation M.toSamplerData n j
      (backward M (((j+1 : ℕ) : ℝ)/population n) (t p.1) (f p.1)) (ω p.1))
    (fun k => Finset.measurable_sum (Finset.range k) fun j _ => hη j)).comp (measurable_id.prodMk hk)
  exact ((((Finset.measurable_sum _ (fun i _ => hi i)).div_const _).sub hprior).const_mul _
    |>.add (hsum.div_const _))

/-- A fixed-row envelope on the full time interval; its growth in N is harmless
for parameter integration at fixed N. -/
theorem abs_backwardNoise_le (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |backwardNoise M t f n ω| ≤ 2 * Real.sqrt (population n) * (1+H) * (C * Real.exp (2*H)) := by
  let N := population n
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hroot := Real.sqrt_pos.mpr hN
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb 0)
  let B := C * Real.exp (2*H)
  have hB : 0 ≤ B := mul_nonneg hC (Real.exp_pos _).le
  have hU {s : ℝ} (hs : 0 ≤ s) (x) : |backward M s t f x| ≤ B := by
    rcases le_total s t with h | h
    · exact (abs_backward_le_exp M hs h hb x).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [ht.2])) hC)
    · rw [backward_eq_of_le M h]
      exact (hb x).trans (le_mul_of_one_le_right hC (Real.one_le_exp (by linarith [ht.1,ht.2])))
  let D := M.toSamplerData
  have hprior : |∫ x, backward M 0 t f x ∂M.prior| ≤ B :=
    (norm_integral_le_of_norm_le_const (μ := M.prior) (f := backward M 0 t f) (C := B)
      (ae_of_all _ (hU le_rfl))).trans_eq (by simp)
  have hlive : |liveMean D n ω 0 (backward M 0 t f)| ≤ B := by
    change |(∑ i, backward M 0 t f (ω.1 i)) / N| ≤ B
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hU le_rfl (ω.1 i))).trans_eq
      (by simp [Label, N, population, nsmul_eq_mul, mul_comm]))
  have hk : (completed n t : ℝ) ≤ N * H :=
    (Nat.floor_le (mul_nonneg hN.le ht.1)).trans (mul_le_mul_of_nonneg_left ht.2 hN.le)
  let η (j : ℕ) := birthInnovation D n j (backward M (((j+1 : ℕ) : ℝ) / N) t f) ω
  have hη (j : ℕ) : |η j| ≤ 2*B := abs_birthInnovation_le D n j _
    (hU (s := ((j+1 : ℕ) : ℝ)/N) (by positivity)) ω
  have hsum : |∑ j ∈ Finset.range (completed n t), η j| ≤ N * H * (2*B) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun j _ => hη j)).trans
      (by simpa [nsmul_eq_mul] using mul_le_mul_of_nonneg_right hk (by positivity : 0 ≤ 2*B)))
  unfold backwardNoise
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (add_le_add (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hlive hprior)) hroot.le)
    (div_le_div_of_nonneg_right hsum hroot.le)).trans_eq
  change Real.sqrt N * (B+B) + N*H*(2*B)/Real.sqrt N = 2*Real.sqrt N*(1+H)*B
  field_simp
  nlinarith only [Real.sq_sqrt hN.le, show Real.sqrt N ^ 2 * (H*B) = N*(H*B)
    by rw [Real.sq_sqrt hN.le], show Real.sqrt N ^ 2 * B = N * B by rw [Real.sq_sqrt hN.le]]

end NestedSampling
