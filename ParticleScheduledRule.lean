module

public import ParticleAdaptiveCurrentCut
public import ParticleAdaptiveCut
public import ParticleAdaptiveLogTail
public import ParticleHitScale

/-! # A fixed ordered schedule as a predictable rule

The singleton family preserves each physical event and all fractional records.
Its envelope is the ordered product of the positive factors I + R. Thus the
G5.20 current-cut estimate and the positivity needed for G5.47 hold for arbitrary reversible
schedules, including pure-copy and atomic attempted moves.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

namespace AdaptiveRule

@[simp] theorem fixed_currentMass (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    (fixed S).currentMass n ω k = S.currentMass n ω k := by
  simp only [currentMass,fixed_live,RefreshSchedule.currentMass]

@[simp] theorem fixed_revealedMass (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    (fixed S).revealedMass n ω k = S.revealedMass n ω k := by
  simp only [revealedMass,fixed_deleted,RefreshSchedule.revealedMass]

@[simp] theorem fixed_liveMean (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ)
    (f : Point d → ℝ) : (fixed S).liveMean n ω k f = S.liveMean n ω k f := by
  simp only [liveMean,fixed_live,RefreshSchedule.liveMean]

@[simp] theorem fixed_recordMean (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ)
    (f : Point d → ℝ) : (fixed S).recordMean n ω k f = S.recordMean n ω k f := by
  simp only [recordMean,fixed_liveMean,fixed_birth,RefreshSchedule.recordMean]

@[simp] theorem fixed_recordAt (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ)
    (f : Point d → ℝ) : (fixed S).recordAt n ω t f = S.recordAt n ω t f := by
  simp only [recordAt,fixed_recordMean,fixed_birth,RefreshSchedule.recordAt]

@[simp] theorem fixed_centeredRecord (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ)
    (f : Point d → ℝ) : (fixed S).centeredRecord n ω t f = S.centeredRecord n ω t f := by
  simp only [centeredRecord,fixed_recordAt,RefreshSchedule.centeredRecord]

theorem fixed_recordCutValue (F : Fin a → RecordCutTest d) :
    (fixed S).recordCutValue F = fun n ω t i => S.centeredRecord n ω t ((F i).test M t) := by
  funext n ω t i
  exact fixed_centeredRecord S n ω t _

/-- A constant schedule needs one walk at every resolution. -/
def fixedFamily (hrev : S.Reversible) : WalkFamily M Unit where
  schedule _ := S
  reversible _ := hrev
  rank := 0
  K := 0
  K_nonneg := le_rfl
  net _ _ := ()
  approx _ _ := ⟨Fin.elim0,by simp⟩

theorem fixed_selects (hrev : S.Reversible) (H : ℝ) :
    (fixed S).Selects (fixedFamily S hrev) H := fun _ _ _ => ⟨(),rfl⟩

/-- Prior invariance of each unrestricted factor yields one deterministic
positive envelope, valid for every seed and every mass. -/
def fixedEnvelope (hrev : S.Reversible) (H : ℝ) : (fixed S).Envelope H where
  L := 2 ^ S.moves.length
  one_le := one_le_pow₀ (by norm_num)
  op := refreshEnvelope S.moves
  properties := by
    intro f B hf hn hb
    obtain ⟨hm,hp,hb'⟩ := refreshEnvelope_properties S.moves S.markov_moves hf hn hb
    exact ⟨hm,hp,hb',(integral_refreshEnvelope M S.moves S.markov_moves
      (S.invariant_moves hrev) hf hn hb).le⟩
  dominates := by
    intro n k hk X o q f B hf hn hb
    exact (refreshProduct_le_envelope M S.moves S.markov_moves q hf hn hb).2

end AdaptiveRule

open AdaptiveRule

/-- Both logarithm arguments are positive at all finite indices on one row
event of probability one. -/
theorem scheduled_positiveCutoffs (hrev : S.Reversible) : S.PositiveCutoffs := by
  simpa only [AdaptiveRule.PositiveCutoffs,RefreshSchedule.PositiveCutoffs,
    fixed_currentMass,fixed_revealedMass] using
    (fixed S).positiveCutoffs (fun H _ => ⟨fixedEnvelope S hrev H⟩)

/-- G5.20 for a bounded Borel mark. Both cuts act on the interpolated record
at the observation time. The current mass uses ⌊(n+2)t⌋ completed events.
Strict trimming at this mass excludes all boundary labels, including ties. -/
theorem scheduled_currentCutGap (hrev : S.Reversible) (hH : 0 ≤ H) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (bf : ∀ x, |f x| ≤ C) :
    UniformRowL2 M H (fun n ω t =>
      S.centeredRecord n ω t (cutTest M (S.currentMass n ω (completed n t)) f) -
      S.centeredRecord n ω t (cutTest M (r t) f)) := by
  let L := max 1 C
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  let g := fun x => f x / L
  have hg : Measurable g := hf.div_const _
  have bg (x) : |g x| ≤ 1 := by
    rw [show g x = f x / L from rfl,abs_div,abs_of_pos hL,div_le_one hL]
    exact (bf x).trans (le_max_right ..)
  have hu : UniformRowL2 M H (fun n => (fixed S).currentCutGap n g) := by
    refine ⟨fun n ω => ⟨_,forall_mem_range.mpr fun t =>
      (fixed S).le_supError_currentCutGap hg bg n ω t.2⟩,?_⟩
    exact (fixed S).currentCutGap_moments hg bg _ (fixedEnvelope S hrev H)
      (fixed_selects S hrev H) hH
  have he (u : ℝ) : cutTest M u f = fun x => L * cutTest M u g x := by
    funext x
    by_cases h : M.mass x < u <;> simp [cutTest,h,g,mul_div_cancel₀ _ hL.ne']
  simpa only [currentCutGap,fixed_currentMass,fixed_centeredRecord,he,
    S.centeredRecord_mul,mul_sub] using hu.const_mul_pos hH hL

end ParticleReview
