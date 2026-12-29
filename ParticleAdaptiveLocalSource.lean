module

public import ParticleAdaptiveLocalWords
import all ParticleAdaptivePairSource
public import ParticleAdaptiveLocalizedSource

/-! # G4.30 for two adaptive words with a small prior distance

Apply the localized source bound to half differences, retaining
the actual initialization and partial last cell on each physical row.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d m : ℕ} {M : Model d} (S : AdaptiveRule M) {P : Type} (W : WalkFamily M P)

def localSource (F : Fin m → Point d → ℝ) (k : ℕ) (ε : ℝ) (n : ℕ) (H : ℝ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ z : W.LocalIndex F k ε, supError H (S.interpolatedSource n (W.localTest F z)) ω

theorem le_localSource {F : Fin m → Point d → ℝ} (hf : ∀ i, Measurable (F i))
    (hb : ∀ i x, |F i x| ≤ 1) {k n : ℕ} {ε H t : ℝ}
    (ω : Noise M.toSamplerData n) (ht : t ∈ Icc 0 H) (z : W.LocalIndex F k ε) :
    |S.interpolatedSource n (W.localTest F z) ω t| ≤ S.localSource W F k ε n H ω := by
  let : Nonempty (ClockInterval H) := ⟨⟨t,ht⟩⟩
  have hu (i : W.LocalIndex F k ε) (u : ClockInterval H) :
      |S.interpolatedSource n (W.localTest F i) ω u| ≤ 2*(2*sqrt (population n)*(1+H)) := by
    obtain ⟨hm,hb'⟩ := W.localTest_properties hf hb i
    rw [S.source_double _ hm hb',abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    apply mul_le_mul_of_nonneg_left _ zero_le_two
    have h (x) : |W.localTest F i x / 2| ≤ 1 := by
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_one (by norm_num)]
      exact hb' x
    exact (S.abs_interpolatedSource_unit_le n ω u.2.1 h).trans (by gcongr; exact u.2.2)
  apply le_trans _ (le_ciSup (f := fun i : W.LocalIndex F k ε =>
    supError H (S.interpolatedSource n (W.localTest F i)) ω)
    ⟨_,forall_mem_range.mpr fun i => ciSup_le (hu i)⟩ z)
  exact le_ciSup (f := fun u : ClockInterval H => |S.interpolatedSource n (W.localTest F z) ω u|)
    ⟨_,forall_mem_range.mpr (hu z)⟩ ⟨t,ht⟩

/-- The prior distance controls the source uniformly over both words. -/
theorem localSource_moment_order [NeZero m] {H : ℝ} (E : S.Envelope H)
    (p : ℕ) (hp : 0 < p) (hH : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ (k n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
        MemLp (S.localSource W F k ε n H) p (runLaw M.toSamplerData n) ∧
        lpNorm (S.localSource W F k ε n H) p (runLaw M.toSamplerData n) ≤
          B * ((k:ℝ)+1)^2 * (sourcePsi ε + sourceRho n) := by
  have hw := W.one_le_entropyConstant m
  have hc := E.localizedConstant_nonneg hH p
  refine ⟨2*E.localizedConstant p * (8*W.entropyConstant m),by positivity,?_⟩
  intro F hf hb k n ε hε hε₁
  let : Nonempty (W.LocalIndex F k ε) := W.localIndex_nonempty F k hε
  obtain ⟨Q,hQ,happ⟩ := W.localTest_determined hf hb k hε
  let : Countable Q := hQ.to_subtype
  let : Nonempty Q := ⟨(happ (Classical.arbitrary _)).choose 0⟩
  let G := fun z : W.LocalIndex F k ε => fun x => W.localTest F z x / 2
  have hG (z) : Measurable (G z) := (W.localTest_properties hf hb z).1.div_const _
  have hσ (z) : lpNorm (G z) 2 M.prior ≤ ε := W.lpNorm_half_localTest hf hb hε z
  have hpoint (z) : ∃ u : ℕ → Q, ∀ x, Tendsto (fun j => G (u j).val x) atTop (𝓝 (G z x)) := by
    obtain ⟨u,hu⟩ := happ z
    exact ⟨u,fun x => (hu x).div_const _⟩
  let v := 8*W.entropyConstant m*((k:ℝ)+1)^2
  have hv : 1 ≤ v := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by simp))
  obtain ⟨hm,hl⟩ := S.localized_source_moment E (W.localBrackets F k ε hf hb)
    n p hp hH hG hσ hε₁ hv (fun j => W.pairTemplate_log_card m k j) Subtype.val hpoint
  let X := fun ω => ⨆ z, supError H (S.interpolatedSource n (G z)) ω
  have he : S.localSource W F k ε n H = fun ω => 2*X ω := by
    funext ω
    unfold localSource X
    rw [Real.mul_iSup_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply iSup_congr
    intro z
    unfold supError
    rw [Real.mul_iSup_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply iSup_congr
    intro t
    obtain ⟨h,b⟩ := W.localTest_properties hf hb z
    rw [S.source_double _ h b,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [he]
  refine ⟨hm.const_mul 2, ?_⟩
  have heq : lpNorm (fun ω => 2*X ω) p (runLaw M.toSamplerData n) =
      2*lpNorm X p (runLaw M.toSamplerData n) := by
    simpa using lpNorm_fun_natCast_mul 2 X p (runLaw M.toSamplerData n)
  rw [heq]
  have hv' : sqrt v ≤ v := Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hv,by nlinarith⟩
  refine (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hv' (sourcePsi_nonneg hε.le)) le_rfl) hc)
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  unfold v
  ring

end ParticleReview.AdaptiveRule
