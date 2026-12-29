module

public import ParticleAdaptivePairGrid
public import ParticleAdaptiveLocalizedSource

/-! # Localized common-cut sources on adaptive rows

Use G4.16 on half differences and restore the factor of two afterwards.
The whole source, including the initialization and the fractional last
cell, uses the actual history-dependent predictions at the physical cuts.
The separate deterministic test class has free prefix walks and a pair
of nearby walks at one common terminal mass.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d m : ℕ} {M : Model d} (S : AdaptiveRule M) {P : Type} (W : WalkFamily M P)

def pairSource (F : Fin m → Point d → ℝ) (k : ℕ) (ε : ℝ) (n : ℕ) (H : ℝ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ z : W.PairIndex m k ε, supError H (S.interpolatedSource n (W.pairTest F z)) ω

theorem le_pairSource {F : Fin m → Point d → ℝ} (hf : ∀ i, Measurable (F i))
    (hb : ∀ i x, |F i x| ≤ 1) {k n : ℕ} {ε H t : ℝ} (hε₁ : ε ≤ 1)
    (ω : Noise M.toSamplerData n) (ht : t ∈ Icc 0 H) (z : W.PairIndex m k ε) :
    |S.interpolatedSource n (W.pairTest F z) ω t| ≤ S.pairSource W F k ε n H ω := by
  let : Nonempty (ClockInterval H) := ⟨⟨t,ht⟩⟩
  have hu (i : W.PairIndex m k ε) (x) : |W.pairTest F i x| ≤ 1 :=
    ((W.pairTest_properties hf hb i).2 x).trans hε₁
  refine (S.le_source_sup_unit n ω ht (hu z)).trans ?_
  apply le_ciSup (f := fun i : W.PairIndex m k ε =>
    supError H (S.interpolatedSource n (W.pairTest F i)) ω) _ z
  refine ⟨2*sqrt (population n)*(1+H),forall_mem_range.mpr fun i => ciSup_le fun u => ?_⟩
  exact (S.abs_interpolatedSource_unit_le n ω u.2.1 (hu i)).trans (by gcongr; exact u.2.2)

private theorem source_double (n : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (ω : Noise M.toSamplerData n) (t : ℝ) :
    S.interpolatedSource n f ω t = 2 * S.interpolatedSource n (fun x => f x/2) ω t := by
  let g := fun x => f x/2
  have hg : Measurable g := hf.div_const _
  have hg' (x) : |g x| ≤ B/2 := by
    unfold g
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right (hb x) (by norm_num)
  have h := S.interpolatedSource_sub n hf hg hb hg' ω t
  rw [show f-g = g by funext x; simp only [Pi.sub_apply,g]; ring] at h
  change _ = 2 * S.interpolatedSource n g ω t
  linarith only [h]

/-- A G4.30 estimate with the operator radius, uniform over rows, prefix
depths and deterministic families of Borel leaves in the unit envelope. -/
theorem pairSource_moment_order [NeZero m] {H : ℝ} (E : S.Envelope H)
    (p : ℕ) (hp : 0 < p) (hH : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ (k n : ℕ) (ε : ℝ), 0 < ε → ε ≤ 1 →
        MemLp (S.pairSource W F k ε n H) p (runLaw M.toSamplerData n) ∧
        lpNorm (S.pairSource W F k ε n H) p (runLaw M.toSamplerData n) ≤
          B * ((k:ℝ)+1)^2 * (sourcePsi ε + sourceRho n) := by
  have hw := W.one_le_entropyConstant m
  have hc := E.localizedConstant_nonneg hH p
  refine ⟨2*E.localizedConstant p * (8*W.entropyConstant m),by positivity,?_⟩
  intro F hf hb k n ε hε hε₁
  let : Nonempty (W.PairIndex m k ε) := W.pairIndex_nonempty k hε
  obtain ⟨Q,hQ,happ⟩ := W.pairTest_determined hf hb k hε
  let : Countable Q := hQ.to_subtype
  let : Nonempty Q := ⟨(happ (Classical.arbitrary _)).choose 0⟩
  let G := fun z : W.PairIndex m k ε => fun x => W.pairTest F z x / 2
  have hG (z) : Measurable (G z) := (W.pairTest_properties hf hb z).1.div_const _
  have hσ (z) : lpNorm (G z) 2 M.prior ≤ ε := by
    refine (lpNorm_mono_real (memLp_const ε) (f := G z) ?_).trans_eq (by simp [abs_of_pos hε])
    intro x
    change |W.pairTest F z x / 2| ≤ ε
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [(W.pairTest_properties hf hb z).2 x]
  have hpoint (z) : ∃ u : ℕ → Q, ∀ x, Tendsto (fun j => G (u j).val x) atTop (𝓝 (G z x)) := by
    obtain ⟨u,hu⟩ := happ z
    exact ⟨u,fun x => (hu x).div_const _⟩
  let v := 8*W.entropyConstant m*((k:ℝ)+1)^2
  have hv : 1 ≤ v := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by simp))
  obtain ⟨hm,hl⟩ := S.localized_source_moment E (W.pairBrackets F k ε hf hb)
    n p hp hH hG hσ hε₁ hv (fun j => W.pairTemplate_log_card m k j) Subtype.val hpoint
  let X := fun ω => ⨆ z, supError H (S.interpolatedSource n (G z)) ω
  have he : S.pairSource W F k ε n H = fun ω => 2*X ω := by
    funext ω
    unfold pairSource X
    rw [Real.mul_iSup_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply iSup_congr
    intro z
    unfold supError
    rw [Real.mul_iSup_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    apply iSup_congr
    intro t
    obtain ⟨h,b⟩ := W.pairTest_properties hf hb z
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
