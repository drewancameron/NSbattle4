module

public import ParticleFamilyLive
public import ParticleRowL2
public import ParticleHitMoments

/-! # G2. Row estimates for the observed threshold coefficients

The cap and its fallback remain part of the statistic. The L² estimates
apply through the right endpoint even though the Gaussian law at a fixed
threshold requires a strict gap to the cap.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {X Y : ∀ n, Noise M.toSamplerData n → ℝ} {a b B H : ℝ} {f : Point d → ℝ}

theorem RowL2.prob (h : RowL2 M X) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ |X n ω|}) atTop (𝓝 0) := by
  have hz : Tendsto (fun n => ENNReal.ofReal
      ((∫ ω, (X n ω)^2 ∂runLaw M.toSamplerData n) / ε^2)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (h.integral_sq.2.div_const (ε^2))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun _ => bot_le)
  intro n
  dsimp only
  rw [← ofReal_measureReal (μ := runLaw M.toSamplerData n)]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (sq_pos_of_pos hε), mul_comm]
  refine le_trans ?_ (mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun _ => sq_nonneg _)) (h.integral_sq.1 n) (ε^2))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  exact fun ω hω => (pow_le_pow_left₀ hε.le hω 2).trans_eq (sq_abs _)

theorem RowL2.abs (h : RowL2 M X) : RowL2 M (fun n ω => |X n ω|) := by
  refine ⟨fun n => (h.1 n).norm, h.2.congr ?_⟩
  intro n
  exact (lpNorm_norm (h.1 n).aestronglyMeasurable _).symm

theorem RowL2.of_dom (h : RowL2 M X) (hm : ∀ n, AEStronglyMeasurable (Y n) (runLaw M.toSamplerData n))
    (hd : ∀ n ω, |Y n ω| ≤ X n ω) : RowL2 M Y :=
  ⟨fun n => (h.1 n).mono' (hm n) (ae_of_all _ (hd n)), squeeze_zero (fun _ => lpNorm_nonneg)
    (fun n => lpNorm_mono_real (h.1 n) (hd n)) h.2⟩

theorem RowL2.add_approx (hX : RowL2 M (fun n ω => X n ω - a))
    (hY : RowL2 M (fun n ω => Y n ω - b)) :
    RowL2 M (fun n ω => X n ω + Y n ω - (a+b)) :=
  (hX.add hY).congr fun _ _ => by ring

theorem RowL2.sub_approx (hX : RowL2 M (fun n ω => X n ω - a))
    (hY : RowL2 M (fun n ω => Y n ω - b)) :
    RowL2 M (fun n ω => X n ω - Y n ω - (a-b)) :=
  (hX.sub hY).congr fun _ _ => by ring

theorem RowL2.mul_approx (hX : RowL2 M (fun n ω => X n ω - a))
    (hY : RowL2 M (fun n ω => Y n ω - b)) (hB : ∀ n ω, |X n ω| ≤ B) :
    RowL2 M (fun n ω => X n ω * Y n ω - a*b) := by
  have h : RowL2 M (fun n ω => X n ω * (Y n ω-b)) := by
    apply (hY.abs.const_mul B).of_dom
    · intro n
      have hx : AEStronglyMeasurable (X n) (runLaw M.toSamplerData n) := by
        simpa only [Pi.add_def, sub_add_cancel] using
          (hX.1 n).aestronglyMeasurable.add (aestronglyMeasurable_const (b := a))
      exact hx.mul (hY.1 n).aestronglyMeasurable
    · intro n ω
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hB n ω) (abs_nonneg _)
  exact (h.add (hX.const_mul b)).congr fun _ _ => by ring

theorem hitValue_limit (hrev : S.Reversible) (hb : b ∈ Icc 0 H) (hf : Measurable f)
    (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (i : Fin 4) :
    RowL2 M (fun n ω => hitValue S H b f i n ω - hitCentre M b f i) := by
  let X n ω := hitValue S H b f i n ω - hitCentre M b f i
  let q n := Real.sqrt (population n)
  have hq (n) : 0 < q n := by unfold q population; positivity
  obtain ⟨K,_,h⟩ := hit_moments_closed S hrev hb hf bf i 2 (by decide)
  have hi n : MemLp (X n) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (X n) 2 (runLaw M.toSamplerData n) ≤ K/q n := by
    have hx : MemLp (q n • X n) 2 (runLaw M.toSamplerData n) ∧
        lpNorm (q n • X n) 2 (runLaw M.toSamplerData n) ≤ K := by
      simpa only [Nat.cast_ofNat, Pi.smul_def, smul_eq_mul, X, q] using h n
    have he : X n = (q n)⁻¹ • (q n • X n) := (inv_smul_smul₀ (hq n).ne' _).symm
    rw [he,lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (inv_nonneg.mpr (hq n).le),div_eq_inv_mul]
    exact ⟨hx.1.const_smul _, mul_le_mul_of_nonneg_left hx.2 (inv_nonneg.mpr (hq n).le)⟩
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  exact ⟨fun n => (hi n).1,squeeze_zero (fun _ => lpNorm_nonneg) (fun n => (hi n).2)
    ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop _)⟩

theorem hitTime_limit (hrev : S.Reversible) (hb : b ∈ Icc 0 H) :
    RowL2 M (fun n ω => hitTime S H b n ω - b) :=
  hitValue_limit S hrev hb measurable_const ⟨1, fun _ => abs_one.le⟩ 0

theorem hitValue_bound (H b : ℝ) (_hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (i : Fin 4) :
    ∃ K : ℝ, ∀ n ω, |hitValue S H b f i n ω| ≤ K := by
  obtain ⟨C,hC⟩ := bf
  have hT n ω : |hitTime S H b n ω| ≤ max 0 H := by
    have hn : 0 < population n := by unfold population; positivity
    have hk : (hit S H b n ω : ℝ) ≤ completed n (max 0 H) :=
      Nat.cast_le.mpr ((hit_le S H b n ω).trans
        (Nat.floor_mono (mul_le_mul_of_nonneg_left (le_max_right ..) hn.le)))
    rw [hitTime, abs_of_nonneg (by positivity), div_le_iff₀' hn]
    exact hk.trans (Nat.floor_le (mul_nonneg hn.le (le_max_left ..)))
  have hp n ω : |(1-1/population n) ^ hit S H b n ω| ≤ 1 := by
    have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h0 : 0 < population n := zero_lt_one.trans_le hn
    rw [abs_pow,abs_of_nonneg (sub_nonneg.mpr ((div_le_one h0).mpr hn))]
    exact pow_le_one₀ (sub_nonneg.mpr ((div_le_one h0).mpr hn)) (sub_le_self _ (by positivity))
  fin_cases i
  · exact ⟨_,hT⟩
  · exact ⟨_,hp⟩
  · exact ⟨C,fun n ω => abs_liveMean S hC n ω (hit S H b n ω)⟩
  · refine ⟨C,fun n ω => ?_⟩
    change |(1-1/population n)^hit S H b n ω * S.liveMean n ω (hit S H b n ω) f| ≤ C
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hp n ω)).trans (abs_liveMean S hC n ω _)

end ParticleReview
