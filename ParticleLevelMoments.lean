module

public import ParticleLevelModulus
import all ParticleHitMoments
import MovingCutMeasurability

/-! # Uniform integrability of the four capped level paths

For G5.65 the bound must hold before taking the level supremum. Apply
the word estimate to every time and cut of a normalized mark. The live
bound at a miss retains the labels outside the strict cut. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M) {B H : ℝ}

/-- The supremum estimate even permits equality at the cap. The level
path CLT requires a strict gap. -/
theorem level_sup_moments (hrev : S.Reversible) (F : Fin a → LevelTest d)
    (hB : 0 ≤ B) (hBH : B ≤ H) (i : Fin a) (p : ℕ) (hp : 0 < p) :
    ∃ K : ℝ, ∀ n,
      let X := supError B (fun ω t => levelValue S F H n ω t i)
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ K := by
  have hf := (F i).measurable
  obtain ⟨C,hC⟩ := (F i).bounded
  have hc := (abs_nonneg _).trans (hC 0)
  have hH := hB.trans hBH
  have hr : 0 < r H := Real.exp_pos _
  obtain ⟨K,hZ⟩ := movingCut_envelope S hrev hH hf hC p hp
  obtain ⟨L,hU⟩ := movingCut_envelope S hrev hH (measurable_const (a := (1:ℝ)))
    (fun _ => abs_one.le) p hp
  obtain ⟨P,_,hQ⟩ := S.scaledCurrentCutoff_moments_order hrev p hp hH
  have hp' : (1:ENNReal) ≤ p := by exact_mod_cast hp
  refine ⟨K + (1+C)*(L + 3*((r H)⁻¹*P+1) + H),?_⟩
  intro n X
  obtain ⟨Z,hz,bz,dz⟩ := hZ n
  obtain ⟨U,hu,bu,du⟩ := hU n
  let μ := runLaw M.toSamplerData n
  let Q := S.scaledCurrentCutoffSup n H
  let A : Noise M.toSamplerData n → ℝ := fun _ => 1
  let V : Noise M.toSamplerData n → ℝ := fun _ => H
  let W := (r H)⁻¹ • Q + A
  let Y := Z + (1+C) • (U + (3:ℝ) • W + V)
  have hX : Measurable X := measurable_supError_of_right hB
    (fun t _ => measurable_levelValue S F H n t i)
    (fun ω t ht => continuousWithinAt_levelValue S F H n ω i t ht.1)
    (fun ω => ⟨_,fun t ht => (level_raw_bound S F H n B i).choose_spec ω ⟨t,ht⟩⟩)
  let : Nonempty (ClockInterval B) := ⟨⟨0,le_rfl,hB⟩⟩
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  have hdom (ω) : ‖X ω‖ ≤ Y ω := by
    have he : W ω = timeSup S H n ω := by
      simp only [W,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Q,A,timeSup]
      ring
    rw [Real.norm_of_nonneg (show 0 ≤ X ω from Real.iSup_nonneg fun _ => abs_nonneg _)]
    apply ciSup_le
    intro b
    have ha : r b ∈ Icc (0:ℝ) 1 :=
      ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr b.2.1)⟩
    have hb : (b:ℝ) ∈ Icc 0 H := ⟨b.2.1,b.2.2.trans hBH⟩
    simp only [Y,Pi.add_apply,Pi.smul_apply,smul_eq_mul,he,V]
    apply (hit_bound_sup S hb hf hC (F i).kind n ω).trans
    exact add_le_add (ciSup_le fun s => dz ω s _ ha)
      (mul_le_mul_of_nonneg_left (add_le_add (add_le_add
        (ciSup_le fun s => du ω s _ ha) le_rfl) le_rfl) (by positivity))
  have hq : MemLp Q p μ := (hQ n).1
  have hv : MemLp V p μ := memLp_const _
  have hw : MemLp W p μ := (hq.const_smul _).add (memLp_const _)
  have hsum := hu.add (hw.const_smul (3:ℝ))
  have hY : MemLp Y p μ := hz.add ((hsum.add hv).const_smul _)
  refine ⟨hY.mono' hX.aestronglyMeasurable (ae_of_all _ hdom),
    (lpNorm_mono_real hY hdom).trans ?_⟩
  refine (lpNorm_add_le hz hp').trans (add_le_add bz ?_)
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by positivity : 0 ≤ 1+C)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (lpNorm_add_le hsum hp').trans (add_le_add ?_ ?_)
  · refine (lpNorm_add_le hu hp').trans (add_le_add bu ?_)
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by norm_num : 0 ≤ (3:ℝ))]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (lpNorm_add_le (hq.const_smul _) hp').trans (add_le_add ?_ ?_)
    · rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by positivity : 0 ≤ (r H)⁻¹)]
      exact mul_le_mul_of_nonneg_left (hQ n).2.1 (by positivity)
    · simp [A,μ,hp.ne']
  · simp [V,hp.ne',Real.norm_of_nonneg hH]

end ParticleReview
