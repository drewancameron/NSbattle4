module

public import ParticleModerateInitial
public import BorelBirthBracket

/-! # Compensating the exact deletion-order bracket on the original row -/

@[expose] public section
noncomputable section
open MeasureTheory Real NestedSampling
namespace ParticleReview.Moderate

variable {d : ℕ} (D : SamplerData d) (n : ℕ) {u B ε C : ℝ}
  {g : Point d → ℝ} {F : ℕ → Point d → ℝ}

theorem measurable_prediction (j : ℕ) (hg : Measurable g) (bg : ∀ x, |g x| ≤ C) :
    Measurable[deletionSigma D n j] (birthPredictableCov D n j g g) := by
  have hgg (x) : |(g*g) x| ≤ C*C := by
    rw [Pi.mul_apply,abs_mul]
    exact mul_self_le_mul_self (abs_nonneg _) (bg x)
  have hp := (borelBirthLaw D n j g hg ⟨C,bg⟩).1
  exact ((borelBirthLaw D n j (g*g) (hg.mul hg) ⟨_,hgg⟩).1).sub (hp.mul hp)

def tilt (g : Point d → ℝ) (F : ℕ → Point d → ℝ) (u : ℝ) (k : ℕ) (ω : Noise D n) :=
  startTilt D n g u ω * exp (∑ j ∈ Finset.range k, (u * birthInnovation D n j (F j) ω -
      u^2/2 * birthPredictableCov D n j (F j) (F j) ω))

theorem tilt_integral (ht : Sandwich B ε u) (hg : Measurable g)
    (bg : ∀ x, |g x| ≤ C) (hb : 2*C ≤ B) (hv : |priorCov D g| ≤ B)
    (hc : C*C+C*C ≤ B) (k : ℕ) (hf : ∀ j < k, Measurable (F j))
    (bf : ∀ j < k, ∀ x, |F j x| ≤ C) :
    let W := tilt D n g F u k
    let μ := runLaw D n
    Measurable[completedFiltration D n k] W ∧ Integrable W μ ∧
    exp ((population n + k) * (-ε*u^2)) ≤ (∫ ω, W ω ∂μ) ∧
    (∫ ω, W ω ∂μ) ≤ exp ((population n + k) * (ε*u^2)) := by
  induction k with
  | zero =>
    have h0 : tilt D n g F u 0 = startTilt D n g u := by funext ω; simp [tilt]
    rw [h0]
    refine ⟨?_,by simpa using initial_tilt D n ht hg bg hb hv⟩
    have hinit : Measurable[completedFiltration D n 0] (fun ω : Noise D n => ω.1) :=
      (comap_measurable (completedHistory D n 0)).fst
    exact (Finset.measurable_fun_sum _ fun i _ =>
      (((hg.comp ((measurable_pi_apply i).comp hinit)).sub measurable_const).const_mul u).sub
        measurable_const).exp
  | succ k ih =>
    let W := tilt D n g F u k
    let Z := birthInnovation D n k (F k)
    let V := birthPredictableCov D n k (F k) (F k)
    let μ := runLaw D n
    let G := completedFiltration D n
    obtain ⟨hw,hi,hl,hr⟩ := ih (fun j hj => hf j (by omega)) (fun j hj => bf j (by omega))
    have hd := deletionSigma_le_completed_succ D n k
    have hm := hd.trans (G.le _)
    have hdw : Measurable[deletionSigma D n k] W := hw.mono (completed_le_deletionSigma D n k) le_rfl
    have hf' := hf k k.lt_succ_self
    have bf' := bf k k.lt_succ_self
    have hfB : ∃ c, ∀ x, |F k x| ≤ c := ⟨C,bf'⟩
    have hZ := measurable_birthInnovation_completed D n k _ hf' hfB
    have hV := measurable_prediction D n k hf' bf'
    have mz : Measurable Z := hZ.mono (G.le _) le_rfl
    have bz (ω) : |Z ω| ≤ B := (abs_birthInnovation_le D n k _ bf' ω).trans hb
    have bv (ω) : |V ω| ≤ B := (abs_cov_borel_le D n k ω _ _ bf' bf').trans hc
    have eq : tilt D n g F u (k+1) = fun ω => W ω * exp (u*Z ω-u^2/2*V ω) := by
      funext ω
      simp only [W,Z,V,tilt,Finset.sum_range_succ,exp_add,mul_assoc]
    rw [eq]
    refine ⟨(hdw.mono hd le_rfl).mul
      (((hZ.const_mul u).sub ((hV.mono hd le_rfl).const_mul (u^2/2))).exp),?_⟩
    have h0 : (∫ ω, W ω*Z ω ∂μ) = 0 := by
      simpa using weighted_conditional hm hdw hi mz bz
        (condExp_birthInnovation_deletion D n k _ hf' hfB)
    have bzz (ω) : |(Z*Z) ω| ≤ B*B := by
      rw [Pi.mul_apply,abs_mul]
      exact mul_self_le_mul_self (abs_nonneg _) (bz ω)
    have h2 := weighted_conditional hm hdw hi (mz.mul mz) bzz
      (condExp_birthInnovation_mul D n k _ _ hf' hf' hfB hfB)
    have hp (ω) : 0 ≤ W ω := mul_nonneg (exp_pos _).le (exp_pos _).le
    obtain ⟨it,lt,rt⟩ := weighted_step ht hi hp mz (hV.mono hm le_rfl) bz bv h0 h2
    refine ⟨it,?_,?_⟩
    · refine le_trans ?_ ((mul_le_mul_of_nonneg_left hl (exp_pos _).le).trans lt)
      rw [← exp_add,Nat.cast_succ]
      exact le_of_eq (congrArg exp (by ring))
    · refine (rt.trans (mul_le_mul_of_nonneg_left hr (exp_pos _).le)).trans_eq ?_
      rw [← exp_add,Nat.cast_succ]
      congr 1
      ring

end ParticleReview.Moderate
