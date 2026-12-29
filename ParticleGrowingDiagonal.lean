module

public import ParticleGrowingNoiseEquation
public import ParticleGrowingPolygon
public import ParticleGrowingMoment
import all CenteredClassDrift

/-! # Parameterized coordinates for the growing-batch comparison

The diagonals in G2T.53–57 vary the terminal time and the physical
test together. All bounds in this file are deterministic at fixed N. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

section
variable {A : Type*} [MeasurableSpace A] (k : Width n)
    {ω : A → Noise M k} (hω : Measurable ω) {t : A → ℝ} (ht : Measurable t)
    {f : A → Point d → ℝ} (hf : Measurable (Function.uncurry f))
include hω ht hf

theorem measurable_polygon_param :
    Measurable fun a => polygon S k (ω a) (t a) (f a) := by
  have hinit := (hf.stronglyMeasurable.integral_prod_right' (ν := M.prior)).measurable
  have hfluid (j : ℕ) : Measurable (fun a => fluidLiveMean M (time k (j+1)) (f a)) := by
    simp_rw [fluidLiveMean_eq_setIntegral]
    exact (hf.stronglyMeasurable.integral_prod_right' (ν := M.prior.restrict _)).measurable.div_const _
  have hrec (j : ℕ) : Measurable (fun a => centeredRecord S k (ω a) j (f a)) := by
    have hi (i : Label n) := hf.comp (measurable_id.prodMk
      ((measurable_pi_apply i).comp hω.fst))
    have hbirth (l : ℕ) := (measurable_birth S k (l+1)).comp hω
    exact measurable_const.mul ((((Finset.measurable_sum _ fun i _ => hi i).add
      (Finset.measurable_sum _ fun l _ => Finset.measurable_sum _ fun i _ =>
        hf.comp (measurable_id.prodMk ((measurable_pi_apply i).comp (hbirth l))))).div_const _).sub
          (hinit.add (measurable_const.mul (Finset.measurable_sum _ fun i _ => hfluid i))))
  have hk : Measurable (fun a => completed k (t a)) := (ht.div_const _).nat_floor
  have hX := measurable_from_prod_countable_left (f := fun p : A × ℕ =>
    centeredRecord S k (ω p.1) p.2 (f p.1)) hrec
  have h0 := hX.comp (measurable_id.prodMk hk)
  have h1 := hX.comp (measurable_id.prodMk (hk.add_const 1))
  have hθ : Measurable (fun a => cellFraction k (t a)) :=
    (ht.div_const _).sub ((measurable_of_countable (fun j : ℕ => (j:ℝ))).comp hk)
  exact h0.add (hθ.mul (h1.sub h0))

theorem measurable_backwardNoise_param :
    Measurable fun a => backwardNoise S (t a) (f a) k (ω a) := by
  have hU (s : ℝ) (hs : 0 ≤ s) :
      Measurable (fun p : A × Point d => refreshBackward M S.moves s (t p.1) (f p.1) p.2) :=
    measurable_refreshBackward_param M S.moves S.markov_moves
      measurable_const (ht.comp measurable_fst) (fun _ => hs) measurable_snd
      (f := fun p => f p.1) (hf.comp (measurable_fst.fst.prodMk measurable_snd))
  have hi (i : Label n) := (hU 0 le_rfl).comp (measurable_id.prodMk
    ((measurable_pi_apply i).comp hω.fst))
  have hprior := ((hU 0 le_rfl).stronglyMeasurable.integral_prod_right' (ν := M.prior)).measurable
  let g j a := refreshBackward M S.moves (time k (j+1)) (t a) (f a)
  have hη (j : ℕ) : Measurable (fun a => batchInnovation S k j (g j a) (ω a)) := by
    have hg := hU _ (time_nonneg k (j+1))
    have hy := (measurable_birth S k (j+1)).comp hω
    have hX := (measurable_live S k j).comp hω
    have ho := ((measurable_pi_apply j).comp hω.snd).fst
    have hp : Measurable (fun a => prediction S k (live S k (ω a) j) ((ω a).2 j).1 (g j a)) := by
      have hdraw := measurable_draw_comp S k (hX.comp (measurable_fst (β := Block M k)))
        (ho.comp measurable_fst) measurable_snd
      have htest := hg.comp (measurable_fst.prodMk hdraw)
      have hmap (a : A) : Measurable (g j a) := hg.comp (measurable_prodMk_left (x := a))
      simp_rw [prediction_eq_integral S k _ _ (hmap _)]
      exact (htest.stronglyMeasurable.integral_prod_right' (ν := blockLaw M k)).measurable
    exact Finset.measurable_sum _ fun i _ =>
      (hg.comp (measurable_id.prodMk ((measurable_pi_apply i).comp hy))).sub hp
  have hk : Measurable (fun a => completed k (t a)) := (ht.div_const _).nat_floor
  have hsum := (measurable_from_prod_countable_left
    (f := fun p : A × ℕ => ∑ j ∈ Finset.range p.2, batchInnovation S k j (g j p.1) (ω p.1))
    (fun l => Finset.measurable_sum (Finset.range l) fun j _ => hη j)).comp (measurable_id.prodMk hk)
  simp only [backwardNoise, generalDrivingNoise, centeredRecord_zero]
  exact ((((Finset.measurable_sum _ (fun i _ => hi i)).div_const _).sub hprior).const_mul _
    |>.add (hsum.div_const _))

end

theorem abs_polygon_le (k : Width n) (ω : Noise M k) {H t : ℝ} (ht : t ∈ Icc 0 H)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |polygon S k ω t f| ≤ 2 * Real.sqrt (population n) * (1+H)*C +
      (width k : ℝ) / Real.sqrt (population n) * (2*C) := by
  let j := completed k t
  have hj : j * fraction k ≤ H :=
    (sequential_le_time k j).trans ((time_completed_le k ht.1).trans ht.2)
  have hC := (abs_nonneg _).trans (hb 0)
  rw [add_comm]
  have h := abs_sub_le (polygon S k ω t f) (centeredRecord S k ω j f) 0
  rw [sub_zero, sub_zero] at h
  refine h.trans
    (add_le_add (abs_polygon_sub_record_le S k ω ht.1 hb) ?_)
  rw [centeredRecord, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add
    (abs_recordMean_le S k ω j hb) (abs_center_le M k j hf hb))) (Real.sqrt_nonneg _)).trans
  rw [← two_mul]
  calc
    _ = 2 * Real.sqrt (population n) * (1+j*fraction k)*C := by ring
    _ ≤ _ := by gcongr

theorem abs_predictiveDrift_le (k : Width n) (ω : Noise M k) (j : ℕ)
    {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |predictiveDrift S k ω j f| ≤ Real.sqrt (population n) * (C+C) := by
  rw [predictiveDrift, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add
    (abs_prediction_le S k _ _ hb) (abs_fluidLiveMean_le_bound M (time_nonneg _ _) hb)))
    (Real.sqrt_nonneg _)

end ParticleReview.Growing
