module

public import ParticleBatchNoiseEquation
public import ParticleBatchPolygon
public import ParticleBatchMoment
import all CenteredClassDrift

/-! # Parameterized coordinates for the two-death comparison

The diagonals in G2T.53–57 vary the terminal time and the physical
test together. All bounds in this file are deterministic at fixed N. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

section
variable {A : Type*} [MeasurableSpace A] (n : ℕ)
    {ω : A → Noise M n} (hω : Measurable ω) {t : A → ℝ} (ht : Measurable t)
    {f : A → Point d → ℝ} (hf : Measurable (Function.uncurry f))
include hω ht hf

theorem measurable_polygon_param :
    Measurable fun a => polygon S n (ω a) (t a) (f a) := by
  have hinit := (hf.stronglyMeasurable.integral_prod_right' (ν := M.prior)).measurable
  have hfluid (j : ℕ) : Measurable (fun a => fluidLiveMean M (time n (j+1)) (f a)) := by
    simp_rw [fluidLiveMean_eq_setIntegral]
    exact (hf.stronglyMeasurable.integral_prod_right' (ν := M.prior.restrict _)).measurable.div_const _
  have hrec (j : ℕ) : Measurable (fun a => centeredRecord S n (ω a) j (f a)) := by
    have hi (i : Label (n+1)) := hf.comp (measurable_id.prodMk
      ((measurable_pi_apply i).comp hω.fst))
    have hbirth (k : ℕ) := (measurable_birth S n (k+1)).comp hω
    exact measurable_const.mul ((((Finset.measurable_sum _ fun i _ => hi i).add
      (Finset.measurable_sum _ fun k _ => (hf.comp (measurable_id.prodMk (hbirth k).fst)).add
        (hf.comp (measurable_id.prodMk (hbirth k).snd)))).div_const _).sub
          (hinit.add (measurable_const.mul (Finset.measurable_sum _ fun i _ => hfluid i))))
  have hk : Measurable (fun a => completed n (t a)) := (ht.div_const _).nat_floor
  have hX := measurable_from_prod_countable_left (f := fun p : A × ℕ =>
    centeredRecord S n (ω p.1) p.2 (f p.1)) hrec
  have h0 := hX.comp (measurable_id.prodMk hk)
  have h1 := hX.comp (measurable_id.prodMk (hk.add_const 1))
  have hθ : Measurable (fun a => cellFraction n (t a)) :=
    (ht.div_const _).sub ((measurable_of_countable (fun j : ℕ => (j:ℝ))).comp hk)
  exact h0.add (hθ.mul (h1.sub h0))

theorem measurable_backwardNoise_param :
    Measurable fun a => backwardNoise S (t a) (f a) n (ω a) := by
  have hU (s : ℝ) (hs : 0 ≤ s) :
      Measurable (fun p : A × Point d => refreshBackward M S.moves s (t p.1) (f p.1) p.2) :=
    measurable_refreshBackward_param M S.moves S.markov_moves
      measurable_const (ht.comp measurable_fst) (fun _ => hs) measurable_snd
      (f := fun p => f p.1) (hf.comp (measurable_fst.fst.prodMk measurable_snd))
  have hi (i : Label (n+1)) := (hU 0 le_rfl).comp (measurable_id.prodMk
    ((measurable_pi_apply i).comp hω.fst))
  have hprior := ((hU 0 le_rfl).stronglyMeasurable.integral_prod_right' (ν := M.prior)).measurable
  let g j a := refreshBackward M S.moves (time n (j+1)) (t a) (f a)
  have hη (j : ℕ) : Measurable (fun a => innovation S n j (g j a) (ω a)) := by
    have hg := hU _ (time_nonneg n (j+1))
    have hy := (measurable_birth S n (j+1)).comp hω
    have hX := (measurable_live S n j).comp hω
    have ho := ((measurable_pi_apply j).comp hω.snd).fst
    have hp := measurable_survivorRefreshMean_param M S.moves S.markov_moves
      ((measurable_reduced M n).comp (hX.prodMk ho)) (measurable_const (a := orderId n))
      (f := g j) hg
    exact ((hg.comp (measurable_id.prodMk hy.fst)).add
      (hg.comp (measurable_id.prodMk hy.snd))).sub (measurable_const.mul hp)
  have hk : Measurable (fun a => completed n (t a)) := (ht.div_const _).nat_floor
  have hsum := (measurable_from_prod_countable_left
    (f := fun p : A × ℕ => ∑ j ∈ Finset.range p.2, innovation S n j (g j p.1) (ω p.1))
    (fun k => Finset.measurable_sum (Finset.range k) fun j _ => hη j)).comp (measurable_id.prodMk hk)
  simp only [backwardNoise, generalDrivingNoise, centeredRecord_zero]
  exact ((((Finset.measurable_sum _ (fun i _ => hi i)).div_const _).sub hprior).const_mul _
    |>.add (hsum.div_const _))

end

theorem abs_polygon_le (n : ℕ) (ω : Noise M n) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |polygon S n ω t f| ≤ 2 * Real.sqrt (population (n+1)) * (1+H)*C +
      4*C / Real.sqrt (population (n+1)) := by
  let j := completed n t
  have hj : j * fraction n ≤ H :=
    (sequential_le_time n j).trans ((time_completed_le n ht.1).trans ht.2)
  have hC := (abs_nonneg _).trans (hb 0)
  rw [add_comm]
  have h := abs_sub_le (polygon S n ω t f) (centeredRecord S n ω j f) 0
  rw [sub_zero, sub_zero] at h
  refine h.trans
    (add_le_add (abs_polygon_sub_record_le S n ω ht.1 hb) ?_)
  rw [centeredRecord, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add
    (abs_recordMean_le S n ω j hb) (abs_center_le M n j hf hb))) (Real.sqrt_nonneg _)).trans
  rw [← two_mul]
  calc
    _ = 2 * Real.sqrt (population (n+1)) * (1+j*fraction n)*C := by ring
    _ ≤ _ := by gcongr

theorem abs_predictiveDrift_le (n : ℕ) (ω : Noise M n) (j : ℕ)
    {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |predictiveDrift S n ω j f| ≤ Real.sqrt (population (n+1)) * (C+C) := by
  rw [predictiveDrift, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add
    (abs_prediction_le S _ _ hb) (abs_fluidLiveMean_le_bound M (time_nonneg _ _) hb)))
    (Real.sqrt_nonneg _)

end ParticleReview.Batch
