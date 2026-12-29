module

public import ParticleBandArrayTaylor
public import ParticleLateRank
import Mathlib.MeasureTheory.Integral.Pi

/-! # Rare rank phases on a finite sampler row

The first phase uses all initial labels. Each subsequent phase is
centered given the fresh deletion order for that birth.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d}

private theorem array_start {a t s B : ℝ}
    (ha : 0 ≤ a) (haB : a ≤ B) (hB : B ≤ 1) (ht : |t| ≤ s) (hs : s ≤ 1/2) :
    ‖(∫ x, Complex.exp ((t * (rankMark M a x - a) : ℝ) * Complex.I) ∂M.prior) -
      (exp (-(t^2/2)*a) : ℂ)‖ ≤ 10*s^2*((s+B)*B) := by
  let f := rankMark M a
  let X := fun x => f x - a
  have h1 := haB.trans hB
  have hi : Integrable f M.prior :=
    .of_bound (rankMark_measurable M a).aestronglyMeasurable 1 (ae_of_all _ (rankMark_bound M a))
  have hI : (∫ x, f x ∂M.prior) = a := integral_rankMark M ⟨ha,h1⟩
  have hx x : |X x| ≤ 2 := (abs_sub ..).trans (by
    rw [abs_of_nonneg ha]; exact (add_le_add (rankMark_bound M a x) h1).trans_eq (by norm_num))
  have hz : M.prior[X | ⊥] =ᵐ[M.prior] 0 := by
    rw [condExp_bot]
    simp [X,integral_sub hi (integrable_const _),hI]
    exact EventuallyEq.rfl
  have hv : M.prior[X * X | ⊥] =ᵐ[M.prior] fun _ => a - a*a := by
    have he : X * X = fun x => f x * (1-2*a) + a*a := by
      funext x
      simp only [X,Pi.mul_apply,f,rankMark,cutTest]
      split <;> ring
    rw [condExp_bot,he,integral_add (hi.mul_const _) (integrable_const _),integral_mul_const,hI]
    simp only [integral_const,probReal_univ,one_smul]
    exact EventuallyEq.of_eq (by funext; ring)
  have h := band_array_step (μ := M.prior) (m := ⊥) (p := fun _ => a) bot_le
    ((rankMark_measurable M a).sub_const a) hx hz hv
    (fun _ => by rwa [abs_of_nonneg ha]) (integrable_const a) ha haB hB ht hs
  simpa [condExp_bot] using h

private def orderFiltration (D : SamplerData d) (n : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Noise D n)) where
  seq := deletionSigma D n
  mono' := monotone_nat_of_le_succ fun k =>
    (deletionSigma_le_completed_succ D n k).trans (completed_le_deletionSigma D n (k+1))
  le' k := (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)

private theorem array_birth (S : RefreshSchedule M) (n i : ℕ) (a : ℝ)
    {b t s B : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hB : B ≤ 1)
    (ht : |t| ≤ s) (hs : s ≤ 1/2) :
    let μ := runLaw M.toSamplerData n
    let X := S.birthInnovation n i (rankMark M a)
    (∫ ω, ‖μ[fun x => Complex.exp ((t * X x : ℝ) * Complex.I) | deletionSigma M.toSamplerData n i] ω -
      (exp (-(t^2/2)*b) : ℂ)‖ ∂μ) ≤
        10*s^2*((∫ ω, |survivorRefreshMean M S.moves (S.live n ω i) (ω.2 i).1
          (rankMark M a)-b| ∂μ) + (s+B)*B) := by
  intro μ X
  let f := rankMark M a
  let p := fun ω => survivorRefreshMean M S.moves (S.live n ω i) (ω.2 i).1 f
  have hf := rankMark_measurable M a
  have bf : ∃ C, ∀ x, |f x| ≤ C := ⟨1,rankMark_bound M a⟩
  have hv : μ[X * X | deletionSigma M.toSamplerData n i] =ᵐ[μ] fun x => p x - p x * p x := by
    have he : f * f = f := by
      funext x
      simp only [f,Pi.mul_apply,rankMark,cutTest]
      split <;> simp
    refine (S.condExp_birthInnovation_mul n i f f hf hf bf bf).trans ?_
    apply EventuallyEq.of_eq
    funext ω
    simp only [RefreshSchedule.birthPredictableCov,he,p]
  exact band_array_step ((orderFiltration M.toSamplerData n).le i)
    ((S.measurable_birthInnovation_completed n i f hf bf).mono
      ((completedFiltration M.toSamplerData n).le _) le_rfl)
    (fun ω => by simpa using S.abs_birthInnovation_le n i f (rankMark_bound M a) ω)
    (S.condExp_birthInnovation_deletion n i f hf bf) hv
    (fun _ => S.abs_survivorRefreshMean_le _ _ (rankMark_bound M a))
    (S.borelBirthLaw n i f hf bf).2.2.1 hb hbB hB ht hs

private theorem array_power {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (k : ℕ) :
    ‖z^k - w^k‖ ≤ k * ‖z-w‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (w^k*z) _).trans ?_
    rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_pow]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hz).trans ih)
      (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hw))

private theorem array_contract {b : ℝ} (hb : 0 ≤ b) (t : ℝ) :
    ‖(exp (-(t^2/2)*b) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hb)

/-- Finite comparison on the actual row, including initialization.
The proxy probabilities may vary deterministically from birth to birth. -/
theorem band_array_row (S : RefreshSchedule M) (n K : ℕ) {a c s B : ℝ}
    {w b : ℕ → ℝ} (ha : 0 ≤ a) (haB : a ≤ B) (hB : B ≤ 1)
    (hc : |c| ≤ s) (hs : s ≤ 1/2)
    (hb : ∀ i, 0 ≤ b i) (hbB : ∀ i < K, b i ≤ B) (hw : ∀ i < K, |w i| ≤ s) :
    let μ := runLaw M.toSamplerData n
    let f := rankMark M a
    ‖(∫ ω, Complex.exp ((c * (∑ j : Label n, (f (ω.1 j) - a)) +
          ∑ i ∈ Finset.range K, w i * S.birthInnovation n i f ω : ℝ) * Complex.I) ∂μ) -
      (exp (population n * (-(c^2/2)*a) + ∑ i ∈ Finset.range K, -(w i^2/2)*b i) : ℂ)‖ ≤
      10*s^2*((∑ i ∈ Finset.range K, ∫ ω, |survivorRefreshMean M S.moves
        (S.live n ω i) (ω.2 i).1 f - b i| ∂μ) + (population n + K)*((s+B)*B)) := by
  intro μ f
  let D := M.toSamplerData
  let F := orderFiltration D n
  let G := fun x => Complex.exp ((c * (f x - a) : ℝ) * Complex.I)
  let A (ω : Noise D n) := ∏ i : Label n, G (ω.1 i)
  let Y (i : ℕ) (ω : Noise D n) := Complex.exp ((w i * S.birthInnovation n i f ω : ℝ) * Complex.I)
  let z (i : ℕ) : ℂ := exp (-(w i^2/2)*b i)
  let z₀ : ℂ := exp (-(c^2/2)*a)
  have hf := rankMark_measurable M a
  have hG : Measurable G := Complex.continuous_exp.measurable.comp
    ((Complex.continuous_ofReal.measurable.comp ((hf.sub_const _).const_mul c)).mul_const _)
  have hA : Measurable[F 0] A := by
    have hm : Measurable[F 0] (fun ω : Noise D n => ω.1) :=
      (comap_measurable (completedHistory D n 0)).fst.mono (completed_le_deletionSigma D n 0) le_rfl
    exact Finset.measurable_prod _ fun i _ => hG.comp ((measurable_pi_apply i).comp hm)
  have bG (x) : ‖G x‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I _).le
  have bA (ω) : ‖A ω‖ ≤ 1 := by
    unfold A; rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun _ _ => bG _)
  have hY (i) : Measurable[F (i+1)] (Y i) := by
    have hm : Measurable[F (i+1)] (S.birthInnovation n i f) :=
      (S.measurable_birthInnovation_completed n i f hf ⟨_,rankMark_bound M a⟩).mono
        (completed_le_deletionSigma D n _) le_rfl
    exact Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp (hm.const_mul _)).mul_const _)
  have bz (i) : ‖z i‖ ≤ 1 := array_contract (hb i) _
  have hprod := integral_adapted_prod_sub_prod_le (μ := μ) F A hA bA Y hY
    (fun _ _ => (Complex.norm_exp_ofReal_mul_I _).le) z bz K
  have hstart : ‖(∫ ω, A ω ∂μ) - z₀^(n+2)‖ ≤ population n * (10*s^2*((s+B)*B)) := by
    have iid : (∫ ω, A ω ∂μ) = (∫ x, G x ∂M.prior)^(n+2) := by
      unfold A μ runLaw
      rw [integral_fun_fst (fun X : Label n → Point d => ∏ i, G (X i))]
      simpa [Label] using (integral_fintype_prod_eq_pow (ι := Label n) (μ := M.prior) G)
    have hI : ‖∫ x, G x ∂M.prior‖ ≤ 1 := by
      simpa using norm_integral_le_of_norm_le_const (μ := M.prior) (ae_of_all _ bG)
    rw [iid]
    refine (array_power hI (array_contract ha c) (n+2)).trans ?_
    rw [show ((n+2 : ℕ) : ℝ) = population n by simp [population]]
    exact mul_le_mul_of_nonneg_left (array_start ha haB hB hc hs) (by unfold population; positivity)
  have e1 (ω : Noise D n) : Complex.exp ((c * (∑ j : Label n, (f (ω.1 j) - a)) +
        ∑ i ∈ Finset.range K, w i * S.birthInnovation n i f ω : ℝ) * Complex.I) =
      A ω * ∏ i ∈ Finset.range K, Y i ω := by
    simp only [Finset.mul_sum,Complex.ofReal_add,Complex.ofReal_sum,add_mul,Finset.sum_mul,
      Complex.exp_add,Complex.exp_sum,A,G,Y]
  have e2 : (exp (population n * (-(c^2/2)*a) +
        ∑ i ∈ Finset.range K, -(w i^2/2)*b i) : ℂ) = z₀^(n+2) * ∏ i ∈ Finset.range K, z i := by
    rw [show population n = ((n+2 : ℕ) : ℝ) by simp [population],exp_add,exp_nat_mul,exp_sum]
    simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_prod,z₀,z]
  simp_rw [e1,e2]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add hprod (show _ ≤ population n * (10*s^2*((s+B)*B)) from ?_)).trans ?_)
  · rw [← sub_mul,norm_mul,norm_prod]
    exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
      (fun _ _ => norm_nonneg _) (fun i _ => bz i))).trans hstart
  · have hsum := Finset.sum_le_sum (s := Finset.range K) fun i hi =>
      array_birth S n i a (hb i) (hbB i (Finset.mem_range.mp hi)) hB
        (hw i (Finset.mem_range.mp hi)) hs
    refine (add_le_add hsum le_rfl).trans_eq ?_
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    ring

end ParticleReview.Shrinking
