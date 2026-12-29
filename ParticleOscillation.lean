module

public import ParticleRowL2
public import RightPathModulus

/-! # Projecting the G5.30 time modulus on the original scheduled rows

The row threshold may depend on the radius. Each majorant dominates every
pair in the open time band on a single run. Measurability of the resulting
supremum uses right continuity and the actual terminal value as in G5.25.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview
variable {d : ℕ} {M : Model d} {B : ℝ}
  {X Y : (n : ℕ) → Noise M.toSamplerData n → ℝ → ℝ}

/-- An asymptotic L² modulus via a common majorant of the increments.
The intermediate terms of a decomposition need no path measurability. -/
def OscillationBound (M : Model d) (B : ℝ)
    (X : (n : ℕ) → Noise M.toSamplerData n → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
    ∃ D : Noise M.toSamplerData n → ℝ,
      MemLp D 2 (runLaw M.toSamplerData n) ∧ lpNorm D 2 (runLaw M.toSamplerData n) ≤ ε ∧
      ∀ ω, ∀ s t : ClockInterval B, dist s t < δ → dist (X n ω s) (X n ω t) ≤ D ω

theorem UniformRowL2.oscillationBound (h : UniformRowL2 M B X) : OscillationBound M B X := by
  intro ε hε
  apply Eventually.of_forall
  intro δ
  filter_upwards [h.2.2.eventually_lt_const (half_pos hε)] with n hn
  let D := supError B (X n)
  have hi := h.2.1 n
  refine ⟨D + D,hi.add hi,(lpNorm_add_le hi (by norm_num)).trans
    ((add_le_add hn.le hn.le).trans_eq (add_halves _)),fun ω s t _ => ?_⟩
  rw [Real.dist_eq]
  exact (abs_sub ..).trans (add_le_add (le_ciSup (h.1 n ω) s) (le_ciSup (h.1 n ω) t))

namespace OscillationBound

theorem add (h : OscillationBound M B X) (k : OscillationBound M B Y) :
    OscillationBound M B (fun n ω t => X n ω t + Y n ω t) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε),k _ (half_pos hε)] with δ hδ kδ
  filter_upwards [hδ,kδ] with n hn kn
  obtain ⟨D,hi,hl,hd⟩ := hn
  obtain ⟨E,hj,hm,he⟩ := kn
  refine ⟨D+E,hi.add hj,(lpNorm_add_le hi (by norm_num)).trans
    ((add_le_add hl hm).trans_eq (add_halves _)),fun ω s t hst => ?_⟩
  have hx := hd ω s t hst
  have hy := he ω s t hst
  rw [Real.dist_eq] at hx hy ⊢
  rw [add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add hx hy)

/-- Compactness controls both the amplitude and the modulus of a deterministic
coefficient. Its increment multiplies the *path* envelope of the source. -/
theorem weight (h : OscillationBound M B X) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 B))
    (hb : ∃ C : ℝ, ∀ n, ∃ Z : Noise M.toSamplerData n → ℝ,
      MemLp Z 2 (runLaw M.toSamplerData n) ∧ lpNorm Z 2 (runLaw M.toSamplerData n) ≤ C ∧
      ∀ ω (t : ClockInterval B), |X n ω t| ≤ Z ω) :
    OscillationBound M B (fun n ω t => g t * X n ω t) := by
  obtain ⟨C,hC⟩ := hb
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  let L := |A| + 1
  have hL : 0 < L := by unfold L; positivity
  intro ε hε
  let η := (ε/2)/(|C|+1)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg) η hη
  filter_upwards [h _ (div_pos (half_pos hε) hL),Ioo_mem_nhdsGT hr] with δ hδ hd
  filter_upwards [hδ] with n hn
  obtain ⟨D,hi,hl,hD⟩ := hn
  obtain ⟨Z,hj,hm,hZ⟩ := hC n
  refine ⟨L • D + η • Z,(hi.const_smul _).add (hj.const_smul _),?_,?_⟩
  · apply (lpNorm_add_le (hi.const_smul L) (by norm_num)).trans
    rw [lpNorm_const_smul,lpNorm_const_smul,coe_nnnorm,coe_nnnorm,
      Real.norm_of_nonneg hL.le,Real.norm_of_nonneg hη.le]
    refine (add_le_add ?_ ?_).trans_eq (add_halves ε)
    · exact (mul_le_mul_of_nonneg_left hl hL.le).trans_eq (mul_div_cancel₀ _ hL.ne')
    · have hbound := hm.trans ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
      exact (mul_le_mul_of_nonneg_left hbound hη.le).trans_eq
        (div_mul_cancel₀ _ (by positivity : |C|+1 ≠ 0))
  intro ω s t hst
  have h1 : |g s| ≤ L := (hA s s.2).trans
    ((le_abs_self A).trans (le_add_of_nonneg_right zero_le_one))
  have h2 := (hu s s.2 t t.2 (hst.trans hd.2)).le
  have hx := hD ω s t hst
  rw [Real.dist_eq] at h2 hx ⊢
  apply (abs_sub_le _ (g s * X n ω t) _).trans
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul]
  exact add_le_add (mul_le_mul h1 hx (abs_nonneg _) hL.le)
    (mul_le_mul h2 (hZ ω t) (abs_nonneg _) hη.le)

theorem timeModulus_lpNorm (h : OscillationBound M B X) (hB : 0 ≤ B)
    (hm : ∀ n t, t ∈ Icc 0 B → Measurable (fun ω => X n ω t))
    (hr : ∀ n ω t, t ∈ Ico 0 B → ContinuousWithinAt (X n ω) (Ici t) t)
    (hb : ∀ n ω, ∃ C : ℝ, ∀ t : ClockInterval B, |X n ω t| ≤ C)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
      let Y := fun ω => timeModulus (fun t : ClockInterval B => X n ω t) δ
      MemLp Y 2 (runLaw M.toSamplerData n) ∧ lpNorm Y 2 (runLaw M.toSamplerData n) ≤ ε := by
  filter_upwards [h _ hε,eventually_mem_nhdsWithin] with δ hδ hd
  filter_upwards [hδ] with n hn
  intro Y
  obtain ⟨D,hi,hl,hD⟩ := hn
  have hY : Measurable Y := measurable_timeModulus_of_right hB (hm n) (hr n)
    (fun ω => ⟨_,fun _ ht => (hb n ω).choose_spec ⟨_,ht⟩⟩) δ
  have hy (ω) : ‖Y ω‖ ≤ D ω := by
    let z : ClockInterval B := ⟨0,le_rfl,hB⟩
    rw [Real.norm_of_nonneg (timeModulus_nonneg (hb n ω) δ)]
    exact timeModulus_le (dist_nonneg.trans (hD ω z z (by rw [dist_self]; exact hd))) (hD ω)
  exact ⟨hi.mono' hY.aestronglyMeasurable (ae_of_all _ hy),(lpNorm_mono_real hi hy).trans hl⟩

end OscillationBound
end ParticleReview
