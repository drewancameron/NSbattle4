module

public import ParticleLevelPath
public import ParticleTotalPath
public import ParticleBorelPath
public import ParticleAdaptiveCutCentre
import all ParticleAdaptiveCutScale

/-! # Uniform scaled bias and actual covariance on both observation scales

The polygon interpolates unscaled statistics. A Lipschitz bound lets us
compare its mean with the fluid centre at the observation time itself. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {B H : ℝ}

def PathScaleLimits (M : Model d) (B : ℝ) (D : ℝ → Fin a → ℝ)
    (K : ℝ → Fin a → ℝ → Fin a → ℝ)
    (X : ∀ n, Noise M.toSamplerData n → ℝ → Fin a → ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval B, ∀ i,
    Real.sqrt (population n) * |(∫ ω, X n ω t i ∂runLaw M.toSamplerData n) - D t i| < ε) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval B, ∀ i j,
    |population n * covariance (fun ω => X n ω s i) (fun ω => X n ω t j)
      (runLaw M.toSamplerData n) - K s i t j| < ε)

theorem ScheduledPathCLT.scale
    (X : ∀ n, Noise M.toSamplerData n → ℝ → Fin a → ℝ) (D : ℝ → Fin a → ℝ)
    {K : ℝ → Fin a → ℝ → Fin a → ℝ} {Q : ProbabilityMeasure (LimitPaths B (Fin a))}
    (h : ScheduledPathCLT M B
      (fun n ω t i => Real.sqrt (population n) * (X n ω t i - D t i)) K Q)
    (hd : ∀ i, ∃ L : ℝ, 0 ≤ L ∧ ∀ s t : ClockInterval B, dist (D s i) (D t i) ≤ L * dist s t) :
    PathScaleLimits M B D K X ∧
    PathScaleLimits M B D K (fun n ω => polygon B (n+2) (X n ω)) := by
  refine ⟨AdaptiveRule.physical_scale_of_moments X (fun _ => D) h.rawMoments,?_⟩
  have he : (fun n (ω : Noise M.toSamplerData n) => polygon B (n+2)
      (fun t i => Real.sqrt (population n) * (X n ω t i - D t i))) =
      fun n ω t i => Real.sqrt (population n) *
        (polygon B (n+2) (X n ω) t i - polygon B (n+2) D t i) := by
    funext n ω t i
    unfold polygon
    split <;> ring
  have hp := h.polygonMoments
  rw [he] at hp
  obtain ⟨hb,hc⟩ := AdaptiveRule.physical_scale_of_moments (M := M)
    (fun n ω => polygon B (n+2) (X n ω)) (fun n => polygon B (n+2) D) hp
  refine ⟨?_,hc⟩
  intro ε hε
  choose L hL hl using hd
  have hn : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  filter_upwards [hb _ (half_pos hε),eventually_all.mpr fun i =>
    ((Real.tendsto_sqrt_atTop.comp hn).const_div_atTop (L i)).eventually_lt_const (half_pos hε)]
      with n h₁ h₂ t i
  have hN : 0 < population n := by unfold population; positivity
  have hdist : dist (polygon B (n+2) D t i) (D t i) ≤ L i * (1 / population n) := by
    apply dist_polygon_le_of_nearby (by omega)
    intro u hu
    exact (hl i u t).trans (mul_le_mul_of_nonneg_left (by simpa [population] using hu) (hL i))
  have hgap : Real.sqrt (population n) * |polygon B (n+2) D t i - D t i| < ε/2 := by
    rw [← Real.dist_eq]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hdist (Real.sqrt_nonneg _))
    apply lt_of_eq_of_lt _ (h₂ i)
    have hs := Real.sqrt_pos.mpr hN
    simp only [Function.comp_apply]
    field_simp
    rw [Real.sq_sqrt hN.le,mul_comm]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (abs_sub_le _ (polygon B (n+2) D t i) _) (Real.sqrt_nonneg _)) ?_
  rw [mul_add]
  exact (add_lt_add (h₁ t i) hgap).trans_eq (add_halves ε)

theorem levelCentre_dist (M : Model d) (f : LevelTest d) (s t : ClockInterval B) :
    dist (hitCentre M s f.mark f.kind) (hitCentre M t f.mark f.kind) ≤
      (1+3*f.bounded.choose) * dist s t := by
  wlog h : (s:ℝ) ≤ t generalizing s t
  · rw [dist_comm,dist_comm s t]
    exact this t s (le_of_not_ge h)
  let C := f.bounded.choose
  have hC : 0 ≤ C := (abs_nonneg _).trans (f.bounded.choose_spec 0)
  have hn := sub_nonneg.mpr h
  have hm := abs_fluidLiveMean_time_sub_le M s.2.1 h f.measurable f.bounded.choose_spec
  have hr := r_lipschitz s.2.1 t.2.1
  rw [abs_sub_comm (s:ℝ),abs_of_nonneg hn] at hr
  rw [Real.dist_eq,Subtype.dist_eq,Real.dist_eq,abs_sub_comm (s:ℝ),abs_of_nonneg hn]
  have he : 0 ≤ C * ((t:ℝ)-s) := mul_nonneg hC hn
  unfold hitCentre
  dsimp only
  split_ifs
  · rw [abs_sub_comm,abs_of_nonneg hn]
    linarith
  · linarith
  · linarith
  · let m := fun u => fluidLiveMean M u f.mark
    have hs : |r s| ≤ 1 := (abs_of_pos (Real.exp_pos _)).trans_le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr s.2.1))
    change |r s*m s - r t*m t| ≤ _
    rw [show r s*m s - r t*m t = r s*(m s-m t) + m t*(r s-r t) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hs).trans hm)
      (mul_le_mul (abs_fluidLiveMean M t.2.1 f.bounded.choose_spec) hr
        (abs_nonneg _) hC)).trans (by linarith)

variable (S : RefreshSchedule M)

/-- Uniformity over the level square, including both endpoints. -/
theorem level_bias_covariance (F : Fin a → LevelTest d) (hrev : S.Reversible)
    (hB : 0 ≤ B) (hH : B < H) :
    let X := fun n ω t i => hitValue S H t (F i).mark (F i).kind n ω
    let D := fun t i => hitCentre M t (F i).mark (F i).kind
    PathScaleLimits M B D (levelCov S F) X ∧
    PathScaleLimits M B D (levelCov S F) (fun n ω => polygon B (n+2) (X n ω)) := by
  intro X D
  obtain ⟨Q,hQ⟩ := levelPathCLT S F hrev hB hH
  exact ScheduledPathCLT.scale X D hQ fun i =>
    ⟨_,by have := (abs_nonneg _).trans ((F i).bounded.choose_spec 0); positivity,
      levelCentre_dist M (F i)⟩

theorem total_bias_covariance (F : Fin a → Point d → ℝ) (hrev : S.Reversible) (hH : 0 ≤ H)
    (hf : ∀ i, Measurable (F i)) (bf : ∀ i, ∃ C : ℝ, ∀ x, |F i x| ≤ C) :
    let X := fun n ω t i => totalAt S t (F i) n ω
    let D := fun (_ : ℝ) i => ∫ x, F i x ∂M.prior
    PathScaleLimits M H D (totalPathCov S F) X ∧
    PathScaleLimits M H D (totalPathCov S F) (fun n ω => polygon H (n+2) (X n ω)) := by
  intro X D
  obtain ⟨Q,hQ⟩ := totalPathCLT S F hrev hH hf bf
  exact ScheduledPathCLT.scale X D hQ fun i => ⟨0,le_rfl,fun s t => by simp [D]⟩

theorem scheduledRecord_bias_covariance (F : Fin a → RecordCutTest d) (hrev : S.Reversible)
    (hH : 0 ≤ H) :
    let X := fun n ω t i => S.recordAt n ω t ((F i).test M t)
    PathScaleLimits M H (recordCutCentre M F) (scheduledRecordCov S F) X ∧
    PathScaleLimits M H (recordCutCentre M F) (scheduledRecordCov S F)
      (fun n ω => polygon H (n+2) (X n ω)) := by
  intro X
  obtain ⟨Q,hQ⟩ := scheduledRecordCutPathCLT S F hrev hH
  exact ScheduledPathCLT.scale X (recordCutCentre M F) hQ fun i =>
    ⟨_,mul_nonneg (by norm_num) ((abs_nonneg _).trans ((F i).bounded.choose_spec 0)),
      recordCutCentre_dist_le M F i⟩

end ParticleReview
