module

public import ParticleFloorIntegrable
public import ParticleAdaptiveTruncation
import BirthMartingale
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Moments of historical weights under a Gaussian floor

The truncated weight is mapped below a multiple of itself. The same
bound holds after averaging over the surviving labels. Fatou removes
the truncation and Jensen handles the whole record including births. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Filter Set Topology ProbabilityTheory
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)
variable {m θ : ℝ}

private theorem bounded_history (n k : ℕ) {f : Point d → ℝ} (hf : Measurable f)
    (hp : 0 ≤ f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (h : ∀ j (X : Label n → Point d) (o : OrderCode n) a x,
      refreshProduct M (S.select n j X o).moves a f x ≤ 2^M.T * f x) :
    (∫ ω, S.recordMean n ω k f ∂runLaw M.toSamplerData n) ≤
      (1 + (2:ℝ)^M.T / (n+1)) ^ k * ∫ x, f x ∂M.prior := by
  induction k with
  | zero => simpa using (S.integral_recordMean_zero n hf hb).le
  | succ k ih =>
    let D := M.toSamplerData
    let P (ω : Noise D n) := survivorRefreshMean M
      (S.select n k (S.live n ω k) (ω.2 k).1).moves (S.live n ω k) (ω.2 k).1 f
    have hP : Integrable P (runLaw D n) :=
      integrable_condExp.congr (S.condExp_birth n k f hf ⟨C, hb⟩)
    have heq : (∫ ω, f (S.birth n ω (k+1)) ∂runLaw D n) = ∫ ω, P ω ∂runLaw D n :=
      (integral_condExp ((deletionSigma_le_completed_succ D n k).trans
        ((completedFiltration D n).le _))).symm.trans
          (integral_congr_ae (S.condExp_birth n k f hf ⟨C, hb⟩))
    let A := (2:ℝ)^M.T
    have ha : 0 < A := by unfold A; positivity
    have hN : 0 < population n := by unfold population; positivity
    have hi := S.integrable_recordMean n k hf hb
    have hstep : (∫ ω, P ω ∂runLaw D n) ≤
        A * (population n / (n+1:ℝ)) * ∫ ω, S.recordMean n ω k f ∂runLaw D n := by
      rw [← integral_const_mul]
      apply integral_mono hP (hi.const_mul _)
      intro ω
      dsimp only
      rw [mul_assoc]
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (S.survivorMean_le_recordMean n k k ω le_rfl hp) ha.le)
      unfold P survivorRefreshMean survivorMean
      dsimp only
      rw [← mul_div_assoc,Finset.mul_sum]
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _ _ _ _ _) (by positivity)
    simp only [recordMean_succ]
    rw [integral_add hi ((S.integrable_birth_test n k hf hb).div_const _),integral_div,heq]
    apply (add_le_add ih (div_le_div_of_nonneg_right (hstep.trans
      (mul_le_mul_of_nonneg_left ih (by positivity))) hN.le)).trans_eq
    rw [pow_succ]
    unfold A
    field_simp

private theorem weight_history (hS : InGaussianFloor M S m) (ht : θ ∈ Icc (0:ℝ) 1)
    (hi : Integrable (floorWeight M θ) M.prior)
    {H : ℝ} (n k : ℕ) (hH : 0 ≤ H) (hk : k ≤ ⌈population n * H⌉₊) :
    Integrable (fun ω => S.recordMean n ω k (floorWeight M θ)) (runLaw M.toSamplerData n) ∧
    (∫ ω, S.recordMean n ω k (floorWeight M θ) ∂runLaw M.toSamplerData n) ≤
      Real.exp ((2:ℝ)^M.T * (2*H+1)) * ∫ x, floorWeight M θ x ∂M.prior := by
  let f := floorWeight M θ
  have hp : 0 ≤ f := fun x => (floorWeight_pos M θ x).le
  have hf : Measurable f := measurable_floorWeight M θ
  let μ := runLaw M.toSamplerData n
  let g (j : ℕ) (x : Point d) := min (f x) (j:ℝ)
  let G (j : ℕ) (ω : Noise M.toSamplerData n) := S.recordMean n ω k (g j)
  let F (ω : Noise M.toSamplerData n) := S.recordMean n ω k f
  let C := Real.exp ((2:ℝ)^M.T * (2*H+1)) * ∫ x, f x ∂M.prior
  have hm j : Measurable (g j) := hf.min measurable_const
  have hn j : 0 ≤ g j := fun x => le_min (hp x) (Nat.cast_nonneg _)
  have hb j x : |g j x| ≤ j := (abs_of_nonneg (hn j x)).trans_le (min_le_right _ _)
  have hlim (x) : Tendsto (fun j => g j x) atTop (𝓝 (f x)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (f x))]
      with i hi using (min_eq_left hi).symm
  have hG (ω) : Tendsto (fun j => G j ω) atTop (𝓝 (F ω)) :=
    ((tendsto_finsetSum Finset.univ fun i _ => hlim (ω.1 i)).div_const _).add
      ((tendsto_finsetSum (Finset.range k) fun i _ => hlim (S.birth n ω (i+1))).div_const _)
  have hbound (j) : (∫⁻ ω, ENNReal.ofReal (G j ω) ∂μ) ≤ ENNReal.ofReal C := by
    have hj : Integrable (g j) M.prior :=
      .of_bound (hm j).aestronglyMeasurable _ (ae_of_all _ (hb j))
    have hGj : Integrable (G j) μ := S.integrable_recordMean n k (hm j) (hb j)
    rw [← ofReal_integral_eq_lintegral_ofReal hGj
      (ae_of_all _ fun ω => S.recordMean_nonneg n ω k (hn j))]
    have hprod (l : ℕ) (X : Label n → Point d) (o : OrderCode n) (a : ℝ) (x : Point d) :
        refreshProduct M (S.select n l X o).moves a (g j) x ≤ 2^M.T * g j x := by
      obtain ⟨B,_,hB⟩ := hS (k := l) X o
      rw [hB,gaussianSchedule_moves]
      rw [show g j x = min (f x) j by rfl,mul_min_of_nonneg _ _ (by positivity : (0:ℝ) ≤ 2^M.T)]
      apply le_min
      · exact floorProduct_weight M ht _ _ (hm j) (hb j) (fun _ => min_le_left _ _) _
      · have hr : ∀ R ∈ List.replicate M.T (randomWalkKernel M (multivariateGaussian 0 B)),
            IsMarkovKernel R := by
          intro R hR
          rw [(List.mem_replicate.mp hR).2]
          infer_instance
        exact (le_abs_self _).trans ((abs_refreshProduct_le M _ hr a (hb j) x).trans
          (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))))
    exact ENNReal.ofReal_le_ofReal ((S.bounded_history n k (hm j) (hn j) (hb j) hprod).trans
      (mul_le_mul (recordGrowth_le_horizon n k hH hk (by positivity))
        (integral_mono hj hi (fun _ => min_le_left _ _)) (integral_nonneg (hn j)) (Real.exp_pos _).le))
  have hF : (∫⁻ ω, ENNReal.ofReal (F ω) ∂μ) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ ω, liminf (fun j => ENNReal.ofReal (G j ω)) atTop ∂μ :=
        lintegral_congr fun ω => ((ENNReal.continuous_ofReal.tendsto _).comp (hG ω)).liminf_eq.symm
      _ ≤ _ := (lintegral_liminf_le (f := fun j ω => ENNReal.ofReal (G j ω))
        (fun j => (S.measurable_recordMean n k (hm j)).ennreal_ofReal)).trans
          (liminf_le_of_frequently_le' (.of_forall hbound))
  have hnF : 0 ≤ᵐ[μ] F := ae_of_all _ fun ω => S.recordMean_nonneg n ω k hp
  have hiF : Integrable F μ :=
    ⟨(S.measurable_recordMean n k hf).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hnF).mpr
      (hF.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hiF hnF] at hF
  exact ⟨hiF, (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le (integral_nonneg hp))).mp hF⟩

private theorem record_jensen (n k q : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hp : 0 ≤ f) :
    S.recordMean n ω k f ^ q ≤ ((population n + k) / population n)^q *
      S.recordMean n ω k (fun x => f x ^ q) := by
  let N := population n
  let B := N + k
  have hn : 0 < N := by unfold N population; positivity
  have hB : 0 < B := by unfold B; positivity
  let I := (Finset.univ : Finset (Label n)).disjSum (Finset.range k)
  let X : Label n ⊕ ℕ → Point d := Sum.elim (S.live n ω 0) (fun i => S.birth n ω (i+1))
  have he (g : Point d → ℝ) : S.recordMean n ω k g = (∑ i ∈ I, g (X i)) / N := by
    unfold I
    rw [Finset.sum_disjSum,add_div]
    rfl
  have hw : ∑ _i ∈ I, B⁻¹ = 1 := by
    simp only [I,Finset.sum_const,nsmul_eq_mul,Finset.card_disjSum,Finset.card_univ,Label,
      Fintype.card_fin,Finset.card_range,Nat.cast_add,Nat.cast_ofNat]
    exact mul_inv_cancel₀ hB.ne'
  have hj := Real.pow_arith_mean_le_arith_mean_pow I (fun _ => B⁻¹) (fun i => f (X i))
    (fun _ _ => by positivity) hw (fun _ _ => hp _) q
  rw [← Finset.mul_sum,← Finset.mul_sum,← div_eq_inv_mul,← div_eq_inv_mul] at hj
  rw [he,he]
  have hs : 0 ≤ ∑ i ∈ I, f (X i)^q := Finset.sum_nonneg fun _ _ => pow_nonneg (hp _) _
  have ht : N ≤ B := le_add_of_nonneg_right (Nat.cast_nonneg _)
  rw [show (∑ i ∈ I, f (X i)) / N = B/N * ((∑ i ∈ I, f (X i)) / B) by field_simp,mul_pow]
  exact mul_le_mul_of_nonneg_left
    (hj.trans (div_le_div_of_nonneg_left hs hn ht)) (by positivity)

/-- All historical weight means through the extra fractional birth have
a common row Lᵠ bound. The floor may depend on the fixed horizon. -/
theorem floorWeight_history {H : ℝ} (hS : InGaussianFloor M S m) (hθ : 0 < θ)
    (hH : 0 ≤ H) {q : ℕ} (hq : 1 ≤ q) (hu : (q:ℝ)*θ < 2/((d:ℝ)+2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n k : ℕ, k ≤ completed n H + 1 →
      MemLp (fun ω => S.recordMean n ω k (floorWeight M θ)) q (runLaw M.toSamplerData n) ∧
      lpNorm (fun ω => S.recordMean n ω k (floorWeight M θ)) q (runLaw M.toSamplerData n) ≤ C := by
  have hq' : 0 < q := hq
  have ht : 0 < (q:ℝ)*θ := by positivity
  have ht' : (q:ℝ)*θ ∈ Icc (0:ℝ) 1 :=
    ⟨ht.le,hu.le.trans ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) d]))⟩
  let W := floorWeight M θ
  let V := floorWeight M (q*θ)
  let A := (H+2)^q
  let D := Real.exp ((2:ℝ)^M.T * (2*(H+1)+1)) * ∫ x, V x ∂M.prior
  have hv : 0 ≤ V := fun _ => (floorWeight_pos M _ _).le
  have hd : 0 ≤ D := mul_nonneg (Real.exp_pos _).le (integral_nonneg hv)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨1 + (A*D)^((q:ℝ)⁻¹),by positivity,?_⟩
  intro n k hk
  have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn' := zero_lt_one.trans_le hn
  have hk' : (k:ℝ) ≤ population n * (H+1) := by
    have h1 : (k:ℝ) ≤ completed n H + (1:ℝ) := by exact_mod_cast hk
    have h2 : (completed n H : ℝ) ≤ population n * H := Nat.floor_le (by positivity)
    linarith
  obtain ⟨hi,hi'⟩ := S.weight_history hS ht' (integrable_floorWeight M ht hu)
    n k (by positivity : 0 ≤ H+1) (Nat.cast_le.mp (hk'.trans (Nat.le_ceil _)))
  let F := fun ω => S.recordMean n ω k W
  let G := fun ω => S.recordMean n ω k V
  let μ := runLaw M.toSamplerData n
  have hm : AEStronglyMeasurable F μ :=
    (S.measurable_recordMean n k (measurable_floorWeight M θ)).aestronglyMeasurable
  have hb (ω) : ‖F ω‖ ^ (q : ENNReal).toReal ≤ A * G ω := by
    have hw : 0 ≤ W := fun _ => (floorWeight_pos M _ _).le
    rw [ENNReal.toReal_natCast,Real.rpow_natCast,Real.norm_eq_abs,
      abs_of_nonneg (S.recordMean_nonneg n ω k hw)]
    have hj := S.record_jensen n k q ω hw
    simp only [W,floorWeight_pow] at hj
    exact hj.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hn').mpr (by linarith)) q)
        (S.recordMean_nonneg n ω k hv))
  have hiF : Integrable (fun ω => ‖F ω‖ ^ (q : ENNReal).toReal) μ :=
    (hi.const_mul A).mono' (((S.measurable_recordMean n k (measurable_floorWeight M θ)).norm.pow_const _).aestronglyMeasurable) (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖F ω‖ ^ (q : ENNReal).toReal)]
      exact hb ω)
  refine ⟨(integrable_norm_rpow_iff hm (by positivity) (by simp)).mp hiF,?_⟩
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hm]
  apply le_add_of_nonneg_of_le zero_le_one
  have hI := integral_mono hiF (hi.const_mul A) hb
  rw [integral_const_mul] at hI
  simpa only [ENNReal.toReal_natCast] using Real.rpow_le_rpow
    (integral_nonneg fun _ => by positivity) (hI.trans (mul_le_mul_of_nonneg_left hi' ha.le))
      (by positivity : 0 ≤ (q:ℝ)⁻¹)

end ParticleReview.AdaptiveRule
