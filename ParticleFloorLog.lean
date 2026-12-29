module

public import ParticleFloorWalk
public import ParticleAdaptiveLogTail
import HistoricalHigherMoments
import BirthMartingale
import FluidTrim

/-! # Terminal clock moments for unrestricted Gaussian fits

Moving the depth threshold by one walk allowance per birth keeps the
expected historical record exponentially small in the allowance.
The resulting terminal clock has Lᵖ norm at most linear in population
for any measurable fit on the survivors. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Real
namespace ParticleReview
variable {d : ℕ} {M : Model d}

private theorem birth_depth (S : AdaptiveRule M) (n k : ℕ) (s t e : ℝ) (he : 0 ≤ e)
    (h : ∀ ω : Noise M.toSamplerData n, ∀ q x,
      refreshProduct M (S.select n k (S.live n ω k) (ω.2 k).1).moves q (depthTest M t) x ≤
        depthTest M s x + e) :
    (∫ ω, depthTest M t (S.birth n ω (k+1)) / population n ∂runLaw M.toSamplerData n) ≤
      ((∫ ω, S.recordMean n ω k (depthTest M s) ∂runLaw M.toSamplerData n) + e) / (n+1 : ℝ) := by
  let D := M.toSamplerData
  let f := depthTest M t
  have hf := measurable_depthTest M t
  have hb := depthTest_bound M t
  let P (ω : Noise D n) := survivorRefreshMean M (S.select n k (S.live n ω k) (ω.2 k).1).moves
    (S.live n ω k) (ω.2 k).1 f
  have hP : Integrable P (runLaw D n) :=
    integrable_condExp.congr (S.condExp_birth n k f hf ⟨1,hb⟩)
  have heq : (∫ ω, depthTest M t (S.birth n ω (k+1)) ∂runLaw D n) = ∫ ω, P ω ∂runLaw D n := by
    exact (integral_condExp ((deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _))).symm.trans
      (integral_congr_ae (S.condExp_birth n k f hf ⟨1, hb⟩))
  have hi := S.integrable_recordMean n k (measurable_depthTest M s) (depthTest_bound M s)
  rw [integral_div,heq,← integral_div,← show (∫ ω, S.recordMean n ω k (depthTest M s) + e ∂runLaw M.toSamplerData n) = _ + e from by rw [integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul],← integral_div]
  apply integral_mono (hP.div_const _) ((hi.add (integrable_const _)).div_const _)
  intro ω
  let X := S.live n ω k
  let i := victim D X (ω.2 k).1
  let g := depthTest M s
  have hn : 0 ≤ g := depthTest_nonneg M s
  have hN : 0 ≤ population n := by unfold population; positivity
  have hs : (∑ j : Fin (n+1), refreshProduct M (S.select n k X (ω.2 k).1).moves
      (M.mass (X i)) f (X (i.succAbove j))) ≤ ∑ j : Label n, (g (X j) + e) := by
    calc
      _ ≤ ∑ j : Fin (n+1), (g (X (i.succAbove j)) + e) :=
        Finset.sum_le_sum fun _ _ => h ω _ _
      _ ≤ _ := by
        rw [Fin.sum_univ_succAbove (fun j => g (X j)+e) i]
        exact le_add_of_nonneg_left (add_nonneg (hn _) he)
  have hlive : S.liveMean n ω k g ≤ S.recordMean n ω k g := by
    rw [AdaptiveRule.recordMean_eq_liveMean_add_deleted]
    exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun _ _ => hn _) hN)
  change (∑ j : Fin (n+1), refreshProduct M (S.select n k X (ω.2 k).1).moves (M.mass (X i)) f
    (X (i.succAbove j))) / (n+1 : ℝ) / population n ≤ _
  rw [div_div, mul_comm, ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine ((div_le_div_of_nonneg_right hs hN).trans_eq ?_).trans (add_le_add_left hlive e)
  rw [Finset.sum_add_distrib,add_div]
  congr 1
  simp [Label,population]
  field_simp

private theorem depth_record (S : AdaptiveRule M) (n : ℕ) (s a e : ℝ)
    (hs : 0 ≤ s) (ha : 0 ≤ a) (he : 0 ≤ e)
    (h : ∀ k (ω : Noise M.toSamplerData n) (q : ℝ) (x : Point d),
      refreshProduct M (S.select n k (S.live n ω k) (ω.2 k).1).moves q
        (depthTest M (s + k*a + a)) x ≤ depthTest M (s+k*a) x + e)
    (k : ℕ) :
    (∫ ω, S.recordMean n ω k (depthTest M (s+k*a)) ∂runLaw M.toSamplerData n) + e ≤
      (1 + 1 / (n+1)) ^ k * (r s + e) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero,pow_zero,one_mul,
      S.integral_recordMean_zero n (measurable_depthTest M _) (depthTest_bound M _),
      depthTest,integral_indicator_one (measurableSet_lt M.measurable_mass measurable_const)]
    have hp := fluidLiveMean_one M hs
    rw [fluidLiveMean_eq_setIntegral,setIntegral_one_eq_measureReal,div_eq_iff
      (show r s ≠ 0 from (exp_pos _).ne'),one_mul] at hp
    exact (congrArg (· + e) hp).le
  | succ k ih =>
    let t := s+k*a
    have hi (z) := S.integrable_recordMean n k (measurable_depthTest M z) (depthTest_bound M z)
    have hmono : (∫ ω, S.recordMean n ω k (depthTest M (t+a)) ∂runLaw M.toSamplerData n) ≤
        ∫ ω, S.recordMean n ω k (depthTest M t) ∂runLaw M.toSamplerData n := by
      apply integral_mono (hi _) (hi _)
      intro ω
      have hf := depthTest_anti M (le_add_of_nonneg_right (a := t) ha)
      unfold AdaptiveRule.recordMean AdaptiveRule.liveMean
      have hN : 0 ≤ population n := by unfold population; positivity
      exact add_le_add (div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => hf _)
        (by positivity)) (div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => hf _) hN)
    have hb := birth_depth S n k t (t+a) e he (h k)
    simp only [Nat.cast_succ,add_mul,one_mul,← add_assoc,AdaptiveRule.recordMean_succ]
    rw [integral_add (hi _) ((S.integrable_birth_test n k (measurable_depthTest M _)
      (depthTest_bound M _)).div_const _)]
    refine (add_le_add_left (add_le_add hmono hb) e).trans ?_
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right ih
      (show 0 ≤ 1 + 1 / ((n:ℝ)+1) by positivity)).trans_eq (by rw [pow_succ]; ring))
    unfold t
    exact le_of_eq (by ring)

private theorem depth_tail (S : AdaptiveRule M) (n k : ℕ) {s : ℝ} :
    (runLaw M.toSamplerData n).real {ω | s < -log (S.currentMass n ω k)} ≤
      ∫ ω, S.recordMean n ω k (depthTest M s) ∂runLaw M.toSamplerData n := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => S.recordMean_nonneg n ω k (depthTest_nonneg M s))
    (S.integrable_recordMean n k (measurable_depthTest M _) (depthTest_bound M _)) 1
  rw [one_mul] at h
  refine le_trans (measureReal_mono ?_) h
  intro ω hω
  have hx : S.currentMass n ω k < r s := by
    rcases (S.currentMass_bounds n ω k).1.eq_or_lt with h|h
    · exact h.ge.trans_lt (exp_pos _)
    change s < -log (S.currentMass n ω k) at hω
    exact (log_lt_iff_lt_exp h).mp (by linarith)
  change 1 ≤ S.recordMean n ω k (depthTest M s)
  rw [S.recordMean_eq_liveMean_add_deleted]
  have hl : S.liveMean n ω k (depthTest M s) = 1 := by
    have he (i : Label n) : depthTest M s (S.live n ω k i) = 1 :=
      indicator_of_mem (show S.live n ω k i ∈ {x | M.mass x < r s} from
        (S.mass_live_le_currentMass n ω k i).trans_lt hx) _
    simp [AdaptiveRule.liveMean,he,Label]
    positivity
  rw [hl]
  exact le_add_of_nonneg_right (div_nonneg
    (Finset.sum_nonneg fun _ _ => depthTest_nonneg M s _) (by unfold population; positivity))

/-- Any measurable covariance fit has finite terminal clock moments at
every order. One linear bound works for all fits and populations. -/
theorem gaussian_terminal_moment (M : Model d) {H : ℝ} (hH : 0 ≤ H) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (B : (n k : ℕ) → (Fin (n+1) → Point d) → Matrix (Fin d) (Fin d) ℝ)
        (hm : ∀ n k, Measurable (B n k)) (n : ℕ),
      let S := gaussianRule M B hm
      let Y := fun ω => -log (S.currentMass n ω (completed n H))
      MemLp Y p (runLaw M.toSamplerData n) ∧
        lpNorm Y p (runLaw M.toSamplerData n) ≤ C * population n := by
  obtain ⟨C,hC,h⟩ := gaussian_walk_escape M
  let A := 2*H+1+M.T
  have hA : 0 < A := by unfold A; positivity
  refine ⟨(1 + H*M.T*d) * (C + A + p),by positivity,fun B hm n => ?_⟩
  intro S Y
  let k := completed n H
  let L := 1 + (k:ℝ)*M.T*d
  have hL : 0 < L := by unfold L; positivity
  have hY : Measurable Y := (measurable_log.comp (S.measurable_currentMass n _)).neg
  have hn (ω) : 0 ≤ Y ω := by
    obtain ⟨h₀,h₁⟩ := S.currentMass_bounds n ω k
    exact neg_nonneg.mpr (log_nonpos h₀ h₁)
  have ht (v : ℝ) (hv : 0 < v) :
      (runLaw M.toSamplerData n).real {ω | L * (C+A) + L*v < Y ω} ≤ exp (-v) := by
    let u := A+v
    have hu : 0 ≤ u := by unfold u; positivity
    let s := C + u
    let a := M.T * (d*(C+u))
    have hs : 0 ≤ s := by unfold s; positivity
    have ha : 0 ≤ a := by unfold a; positivity
    have he : 0 ≤ M.T * exp (-u) := by positivity
    have hi := depth_record S n s a (M.T*exp (-u)) hs ha he
      (fun j ω q x => h (s+j*a) (le_trans (le_add_of_nonneg_right hu)
        (le_add_of_nonneg_right (by positivity))) u hu
        (B n j (S.live n ω j ∘ (victim M.toSamplerData (S.live n ω j) (ω.2 j).1).succAbove))
        q x) k
    rw [show L * (C+A) + L*v = s+k*a by unfold L s a u; ring]
    refine (depth_tail S n k (s := s+k*a)).trans
      ((le_add_of_nonneg_right he).trans (hi.trans ?_))
    have hr : r s ≤ exp (-u) := exp_le_exp.mpr (by unfold s; linarith)
    have hfactor : r s + M.T * exp (-u) ≤ exp M.T * exp (-u) := by
      refine (add_le_add_left hr _).trans ?_
      rw [← one_add_mul]
      exact mul_le_mul_of_nonneg_right ((add_comm ..).le.trans (add_one_le_exp _)) (exp_pos _).le
    have hg := AdaptiveRule.recordGrowth_le_horizon n k hH (Nat.floor_le_ceil _) zero_le_one
    refine (mul_le_mul hg hfactor (add_nonneg (exp_pos _).le he) (exp_pos _).le).trans_eq ?_
    rw [← exp_add,← exp_add]
    congr 1
    unfold u A
    ring
  obtain ⟨hy,hl⟩ := lpNorm_le_add_mul_nat_of_exp_tail p hp hY hn
    (show 0 ≤ L * (C+A) by positivity) hL.le ht
  refine ⟨hy,hl.trans ?_⟩
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hk : (k:ℝ) ≤ population n * H := Nat.floor_le (by unfold population; positivity)
  have hle : L ≤ (1 + H*M.T*d) * population n := by
    calc
      _ ≤ population n + population n*H*M.T*d := by unfold L; gcongr
      _ = _ := by ring
  rw [← mul_add,mul_right_comm (1+H*M.T*d)]
  exact mul_le_mul_of_nonneg_right hle (by positivity)

end ParticleReview
