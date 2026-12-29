module

public import ParticleBandHighDrift
public import ParticleLateUniform
import all ParticleLateUniform
import all ParticleLateVariation

/-! # Uniform twelfth moment for the entire sequence of completed totals

The noise bound for the unit cut is independent of the start time.
Only the coefficient multiplying the previous total error must contract.
Truncate at a deterministic event with negligible remaining weight
before taking the maximum inside the norm. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking.High
variable {d : ℕ} {M : Model d} {n : ℕ} {f : Point d → ℝ} {A B C η : ℝ}

variable {S : RefreshSchedule M}

private theorem TotalControl.variation {D : ℝ} (hc : TotalControl S n A) (ha : 0 ≤ A)
    (h : ScheduleBound S C) (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    (hη : η ∈ Icc (0:ℝ) (r 1)) (j k : ℕ) (hv : 2 * remainingWeight n j ≤ η^2)
    (hnoise : Cap (runLaw M.toSamplerData n) (lateNoiseSup S f n j) D) :
    Cap (runLaw M.toSamplerData n) (lateGap S f n j k)
      (D + η * (10+10*C) * (1 + Real.sqrt (population n)*A)) := by
  have hr : 1 ≤ Real.sqrt (population n) := Real.one_le_sqrt.mpr
    (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hn : 0 < population n := by unfold population; positivity
  have hw : 0 < remainingWeight n j := Real.exp_pos _
  have ht := (hnoise.add
    ((hc.scheduled_prediction ha h hf bf hη j k hv).mul (Real.sqrt_nonneg (population n)))).add
      (Cap.const _ (by positivity : 0 ≤ 2 * 1 * remainingWeight n j))
  apply Cap.weaken (ht.upper ?_)
  · have he := hη.1
    have hp := h.pos
    have hv' : 2 * remainingWeight n j ≤ η := hv.trans (by
      nlinarith [hη.2.trans (show r 1 ≤ 1 from Real.exp_le_one_iff.mpr (by norm_num))])
    have hq : Real.sqrt (population n) * (2 / population n) ≤ 2 := by
      rw [← mul_div_assoc,div_le_iff₀ hn]
      nlinarith [Real.sq_sqrt hn.le]
    linarith only [hv',mul_le_mul_of_nonneg_left hq (show 0 ≤ η*(1+C) by positivity),
      he,mul_nonneg he hp.le,show 0 ≤ η*Real.sqrt (population n)*A by positivity,
      show 0 ≤ η*C*Real.sqrt (population n)*A by positivity]
  intro ω
  apply ciSup_le
  intro i
  split
  · next hi =>
      rw [gridTotal_late S f n ω hi.1]
      exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add
        (le_lateNoiseSup S bf n j i ω) (prediction_le S ω j hi.2)))
        ((abs_lateWidth_le S bf n ω hi.1).trans (div_le_self (by positivity) hr)))
  · have hv0 : 0 ≤ predictionCost S f n j k ω :=
      Finset.sum_nonneg fun i _ => mul_nonneg (eventWeight_succ_pos n i).le (abs_nonneg _)
    have hn0 := (abs_nonneg _).trans (le_lateNoiseSup S bf n j j ω)
    change 0 ≤ lateNoiseSup S f n j ω + Real.sqrt (population n) * predictionCost S f n j k ω +
      2*1*remainingWeight n j
    positivity

def Full (S : RefreshSchedule M) (n : ℕ) (D : ℝ) : Prop :=
  ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
    ∃ U : Noise M.toSamplerData n → ℝ, MemLp U 12 (runLaw M.toSamplerData n) ∧
      lpNorm U 12 (runLaw M.toSamplerData n) ≤ D ∧ ∀ ω, ∀ i,
        Real.sqrt (population n) * |gridTotal S f n ω i - ∫ x, f x ∂M.prior| ≤ U ω

private theorem Full.control (h : Full S n A) :
    TotalControl S n (A / Real.sqrt (population n)) := by
  intro f hf bf i
  obtain ⟨U,hU,hb,hu⟩ := h hf bf
  have hR : 0 < Real.sqrt (population n) := by unfold population; positivity
  rw [div_eq_inv_mul]
  apply ((Cap.of_norm hU hb).mul (inv_nonneg.mpr hR.le)).upper
  intro ω
  rw [le_inv_mul_iff₀ hR]
  exact (hu ω i).trans (le_abs_self _)

private theorem improve (hm : NoiseBound M) (h : ScheduleBound (.gaussian M) C)
    (hη : η ∈ Icc (0:ℝ) (r 1)) (he : η * (10+10*C) ≤ 1/2) (l : ℕ)
    (hv : 2 * Real.exp (-(l:ℝ)) ≤ η^2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ∀ a : ℝ, 0 ≤ a →
      TotalControl (.gaussian M) n (a / Real.sqrt (population n)) →
      Full (.gaussian M) n (K + (1+a)/2) := by
  let S := RefreshSchedule.gaussian M
  obtain ⟨K,hK,hk⟩ := horizon_total S h.rev 12 (by decide) 1
  obtain ⟨D,hD,hd⟩ := hm
  refine ⟨1 + K * Real.exp ((recordExponent M - 1) * l) + 2*D,by positivity,?_⟩
  intro n a ha hc f hf bf
  let R := Real.sqrt (population n)
  have hn : 0 < population n := by unfold population; positivity
  have hr : 0 < R := Real.sqrt_pos.mpr hn
  have ht := hk l n hf bf
  norm_num only [Nat.cast_ofNat] at ht
  have hnoise := ((hd n (completed n l) ⟨zero_le_one,le_rfl⟩).2 hf bf
    (fun x hx => False.elim ((M.mass_lt_one x).not_ge hx))).1
  have hw : Real.sqrt (1 + 1 / population n) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    have : 1 / population n ≤ 1 := (div_le_one hn).mpr (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
    constructor <;> linarith
  have hlim : Tendsto (fun i => R * (2*1*remainingWeight n i)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((remainingWeight_tendsto n).const_mul (2*1)).const_mul R
  obtain ⟨k,hk⟩ := (hlim.eventually_lt_const zero_lt_one).exists
  have hl := hc.variation (by positivity) h hf bf hη (completed n l) k
    (by rwa [remainingWeight_integer]) hnoise
  rw [mul_div_cancel₀ _ hr.ne'] at hl
  obtain ⟨U,hU,hb,hu⟩ := (Cap.const _ zero_le_one).add ((Cap.of_norm ht.1 ht.2).add hl)
  refine ⟨U,hU,hb.trans ?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hw hD,
      mul_le_mul_of_nonneg_right he (show 0 ≤ 1+a by positivity)]
  intro ω i
  let T := gridTotal S f n ω
  let m := ∫ x, f x ∂M.prior
  have htr : R * |T i - T (min i k)| ≤ 1 := by
    rcases le_total i k with hi|hi
    · simp [min_eq_left hi]
    rw [min_eq_right hi]
    exact (mul_le_mul_of_nonneg_left (gridTotal_tail S bf n ω hi) hr.le).trans hk.le
  refine le_trans ?_ (hu ω)
  change R * |T i - m| ≤ _
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (T (min i k)) _) hr.le).trans
  rw [mul_add]
  refine add_le_add htr ?_
  rcases le_total (min i k) (completed n l) with hi|hi
  · refine (Shrinking.prefix_bound S bf ω l hi).trans (le_add_of_nonneg_right ?_)
    exact Real.iSup_nonneg fun _ => by split <;> first | apply abs_nonneg | exact le_rfl
  have hle := le_lateGap S bf ω hi (min_le_right i k)
  rw [abs_mul,abs_of_nonneg hr.le] at hle
  apply (mul_le_mul_of_nonneg_left (abs_sub_le _ (T (completed n l)) _) hr.le).trans
  rw [mul_add,add_comm]
  exact add_le_add (Shrinking.prefix_bound S bf ω l le_rfl) hle

theorem full_bound (hm : NoiseBound M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, Full (.gaussian M) n K := by
  obtain ⟨C,hc⟩ := walkBound_exists M
  let S := RefreshSchedule.gaussian M
  have h := hc.schedule
  have hC := h.pos
  let η := min (r 1) ((1/2) / (10+10*C))
  have hη : 0 < η := lt_min (Real.exp_pos _) (by positivity)
  have he : η * (10+10*C) ≤ 1/2 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have ht : Tendsto (fun l : ℕ => 2 * Real.exp (-(l:ℝ))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul 2
  obtain ⟨l,hl⟩ := (ht.eventually_lt_const (pow_pos hη 2)).exists
  obtain ⟨K,hK,hk⟩ := improve hm h ⟨hη.le,min_le_left ..⟩ he l hl.le
  refine ⟨K + (1+(2*(K+1)+1))/2,by positivity,fun n => ?_⟩
  let R := Real.sqrt (population n)
  have hr : 0 < R := by unfold R population; positivity
  let a (i : ℕ) := 2*(K+1) + (1/2:ℝ)^i * (2*R)
  have hb (i : ℕ) : TotalControl S n (a i / R) := by
    induction i with
    | zero =>
      intro f hf bf k
      apply (TotalControl.trivial S n hf bf k).weaken
      rw [le_div_iff₀ hr]
      unfold a
      rw [pow_zero,one_mul]
      linarith
    | succ i ih =>
      intro f hf bf k
      apply (Full.control (hk n (a i) (by unfold a; positivity) ih) hf bf k).weaken
      apply div_le_div_of_nonneg_right _ hr.le
      unfold a
      rw [pow_succ]
      linarith
  have hu : Tendsto (fun i : ℕ => (1/2:ℝ)^i * (2*R)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_const (2*R)
  obtain ⟨i,hi⟩ := (hu.eventually_lt_const zero_lt_one).exists
  intro f hf bf
  obtain ⟨U,hU,hb',hu⟩ := hk n (a i) (by unfold a; positivity) (hb i) hf bf
  exact ⟨U,hU,hb'.trans (by unfold a; linarith),hu⟩

theorem total_control (hm : NoiseBound M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, TotalControl (.gaussian M) n (K / Real.sqrt (population n)) := by
  obtain ⟨K,hK,h⟩ := full_bound hm
  exact ⟨K,hK,fun n => Full.control (h n)⟩

end ParticleReview.Shrinking.High
