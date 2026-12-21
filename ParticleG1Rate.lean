module

public import ParticleFamilyEstimate

/-! # G1. Rate for substitution of the two observed means

Both time suprema are inside the row norm. The constants are uniform over
marks with the stated envelopes. No rate for the raw family Gram is used.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {H C D : ℝ} {f g : Point d → ℝ}

/-- The difference between the fitted error and the raw Gram error. -/
def familyMeanSubstitution (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) (u : ℝ) (g : Point d → ℝ) : ℝ :=
  (1 + min t u) * (fluidLiveMean M t f * fluidLiveMean M u g -
    S.liveMean n ω (completed n t) f * S.liveMean n ω (completed n u) g)

theorem familyMeanSubstitution_eq (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) (f : Point d → ℝ) (u : ℝ) (g : Point d → ℝ) :
    familyMeanSubstitution S n ω t f u g =
      (familyCovarianceFit S n ω t f u g - cutCovariance S t f u g) -
        (markedGram S n ω t f u g - markedGramTarget S t f u g) := by
  unfold familyMeanSubstitution familyCovarianceFit cutCovariance markedGramTarget
  ring

private theorem substitution_right (n : ℕ) (ω : Noise M.toSamplerData n)
    (t u : ℝ) (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) (g : Point d → ℝ) :
    ContinuousWithinAt (fun s => familyMeanSubstitution S n ω s f u g) (Ici t) t := by
  have hm : Continuous (fun s => (1:ℝ) + min s u) :=
    continuous_const.add (continuous_id.min continuous_const)
  have hl : ContinuousWithinAt (fun s => S.liveMean n ω (completed n s) f) (Ici t) t :=
    tendsto_const_nhds.congr' ((eventually_completed_eq_right n t).mono fun _ hs =>
      congrArg (fun k => S.liveMean n ω k f) hs.symm)
  exact hm.continuousWithinAt.mul
    (((continuous_fluidLiveMean_borel M hf bf).continuousWithinAt.mul continuousWithinAt_const).sub
      (hl.mul continuousWithinAt_const))

private theorem substitution_bound (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D)
    (n : ℕ) (ω : Noise M.toSamplerData n) {t u : ℝ} (ht : t ∈ Icc 0 H) (hu : u ∈ Icc 0 H) :
    |familyMeanSubstitution S n ω t f u g| ≤
      (1+H) * (D * |S.liveMean n ω (completed n t) f - fluidLiveMean M t f| +
        C * |S.liveMean n ω (completed n u) g - fluidLiveMean M u g|) := by
  let x := S.liveMean n ω (completed n t) f
  let y := S.liveMean n ω (completed n u) g
  let a := fluidLiveMean M t f
  let b := fluidLiveMean M u g
  have hxy : |a*b-x*y| ≤ D * |x-a| + C * |y-b| := by
    rw [show a*b-x*y = b*(a-x) + x*(b-y) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_sub_comm a, abs_sub_comm b]
    exact add_le_add (mul_le_mul_of_nonneg_right (abs_fluidLiveMean M hu.1 bg) (abs_nonneg _))
      (mul_le_mul_of_nonneg_right (abs_liveMean S bf n ω _) (abs_nonneg _))
  have hk : |1 + min t u| ≤ 1 + H := by
    rw [abs_of_nonneg (add_nonneg zero_le_one (le_min ht.1 hu.1))]
    exact add_le_add le_rfl ((min_le_left ..).trans ht.2)
  rw [familyMeanSubstitution,abs_mul]
  exact mul_le_mul hk hxy (abs_nonneg _) ((abs_nonneg _).trans hk)

theorem liveMean_uniform_rate (hrev : S.Reversible) (hH : 0 ≤ H) (C : ℝ) :
    ∃ A : ℝ, ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ C) → ∀ n,
      let X := supError H (fun ω t => S.liveMean n ω (completed n t) f - fluidLiveMean M t f)
      MemLp X 2 (runLaw M.toSamplerData n) ∧
        lpNorm X 2 (runLaw M.toSamplerData n) ≤ A / Real.sqrt (population n) := by
  obtain ⟨A,hA⟩ := live_sup_moment_order_borel S hrev hH 2 (by decide) C
  refine ⟨A,?_⟩
  intro f hf bf
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let X := fun n (ω : Noise M.toSamplerData n) t =>
    S.liveMean n ω (completed n t) f - fluidLiveMean M t f
  let Y := fun n => supError H (X n)
  let q := fun n => Real.sqrt (population n)
  have hq n : 0 < q n := by unfold q population; positivity
  have hb n ω : BddAbove (range (fun t : ClockInterval H => |X n ω t|)) :=
    ⟨C+C, forall_mem_range.mpr fun t => (abs_sub _ _).trans
      (add_le_add (abs_liveMean S bf n ω _) (abs_fluidLiveMean M t.2.1 bf))⟩
  have hY n : MemLp (Y n) 2 (runLaw M.toSamplerData n) ∧
      lpNorm (Y n) 2 (runLaw M.toSamplerData n) ≤ A / q n := by
    let Z := supError H (fun ω t => q n * X n ω t)
    have hz : MemLp Z 2 (runLaw M.toSamplerData n) ∧
        lpNorm Z 2 (runLaw M.toSamplerData n) ≤ A := by
      simpa only [Nat.cast_ofNat] using hA hf bf n
    have he : Z = q n • Y n := by
      funext ω
      simp only [Z, Y, supError, abs_mul, abs_of_pos (hq n)]
      exact ((OrderIso.mulLeft₀ (q n) (hq n)).map_ciSup (hb n ω)).symm
    have hY : Y n = (q n)⁻¹ • Z := by rw [he,inv_smul_smul₀ (hq n).ne']
    rw [hY,lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (inv_nonneg.mpr (hq n).le),div_eq_inv_mul]
    exact ⟨hz.1.const_smul _, mul_le_mul_of_nonneg_left hz.2 (inv_nonneg.mpr (hq n).le)⟩
  exact hY

/-- Uniform row L² error at most K / √N for the observed-mean component. -/
theorem familyMeanSubstitution_rate (hrev : S.Reversible) (hH : 0 ≤ H) (C D : ℝ) :
    ∃ K : ℝ, ∀ {f g : Point d → ℝ}, Measurable f → Measurable g →
      (∀ x, |f x| ≤ C) → (∀ x, |g x| ≤ D) → ∀ n,
      let Y := pairSup H (fun ω t u => familyMeanSubstitution S n ω t f u g)
      Measurable Y ∧ MemLp Y 2 (runLaw M.toSamplerData n) ∧
        lpNorm Y 2 (runLaw M.toSamplerData n) ≤ K / Real.sqrt (population n) := by
  obtain ⟨A,hA⟩ := liveMean_uniform_rate S hrev hH C
  obtain ⟨B,hB⟩ := liveMean_uniform_rate S hrev hH D
  refine ⟨(1+H)*(D*A+C*B),?_⟩
  intro f g hf hg bf bg n Y
  let : Nonempty (ClockInterval H) := ⟨⟨H,hH,le_rfl⟩⟩
  let F := supError H (fun ω t => S.liveMean n ω (completed n t) f - fluidLiveMean M t f)
  let G := supError H (fun ω t => S.liveMean n ω (completed n t) g - fluidLiveMean M t g)
  let Z := (1+H) • (D • F + C • G)
  let E := fun ω t u => familyMeanSubstitution S n ω t f u g
  have hC := (abs_nonneg _).trans (bf 0)
  have hD := (abs_nonneg _).trans (bg 0)
  have h₁ : 0 ≤ 1 + H := by positivity
  have hd ω (z : ClockInterval H × ClockInterval H) : |E ω z.1 z.2| ≤ Z ω := by
    apply (substitution_bound S bf bg n ω z.1.2 z.2.2).trans
    exact mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (le_ciSup ((liveMean_uniform S hrev hH hf bf).1 n ω) z.1) hD)
      (mul_le_mul_of_nonneg_left (le_ciSup ((liveMean_uniform S hrev hH hg bg).1 n ω) z.2) hC)) h₁
  have hb ω : BddAbove (range fun z : ClockInterval H × ClockInterval H => |E ω z.1 z.2|) :=
    ⟨Z ω,forall_mem_range.mpr (hd ω)⟩
  have hm : Measurable Y := by
    apply measurable_pairSup_of_right hH _ (fun ω t _ u _ => substitution_right S n ω t u hf bf g)
      _ hb
    · intro t _ u _
      exact (((measurable_scheduled_liveMean S hf n _).mul
        (measurable_scheduled_liveMean S hg n _)).const_sub _).const_mul _
    · intro ω t _ u _
      have he (s : ℝ) : familyMeanSubstitution S n ω t f s g =
          familyMeanSubstitution S n ω s g t f := by
        unfold familyMeanSubstitution
        rw [min_comm t,mul_comm (fluidLiveMean M t f),mul_comm (S.liveMean n ω (completed n t) f)]
      change ContinuousWithinAt (fun s => familyMeanSubstitution S n ω t f s g) _ _
      simp_rw [he]
      exact substitution_right S n ω u t hg bg f
  have he ω : ‖Y ω‖ ≤ Z ω := by
    rw [Real.norm_of_nonneg (show 0 ≤ Y ω from Real.iSup_nonneg fun _ => abs_nonneg _)]
    exact ciSup_le (hd ω)
  have hF : MemLp F 2 (runLaw M.toSamplerData n) := (hA hf bf n).1
  have hG : MemLp G 2 (runLaw M.toSamplerData n) := (hB hg bg n).1
  have hz : MemLp Z 2 (runLaw M.toSamplerData n) :=
    ((hF.const_smul D).add (hG.const_smul C)).const_smul _
  refine ⟨hm,hz.mono' hm.aestronglyMeasurable (ae_of_all _ he),(lpNorm_mono_real hz he).trans ?_⟩
  unfold Z
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg h₁,mul_div_assoc,add_div]
  apply mul_le_mul_of_nonneg_left _ h₁
  apply (lpNorm_add_le (hF.const_smul D) (by norm_num)).trans
  rw [lpNorm_const_smul,lpNorm_const_smul,coe_nnnorm,coe_nnnorm,Real.norm_of_nonneg hC,
    Real.norm_of_nonneg hD,mul_div_assoc,mul_div_assoc C]
  exact add_le_add (mul_le_mul_of_nonneg_left (hA hf bf n).2 hD)
    (mul_le_mul_of_nonneg_left (hB hg bg n).2 hC)

end ParticleReview
