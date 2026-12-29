module

public import ParticleBandTotal
import all ParticleLateCriticalRegion

/-! # Localization at the two late weights

Use the uniform total bound for the deterministic cut a, then divide
by each pre-clearance weight. Two rank tests keep the observed maxima
below twice the respective weights at the ends of the window. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking.Small
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {n j k : ℕ}
  {a b u w A η : ℝ} {E : Set (Noise M.toSamplerData n)}

theorem band_region (ht : TotalControl S n A)
    (hE : (runLaw M.toSamplerData n).real Eᶜ ≤ η)
    (hcut : (runLaw M.toSamplerData n).real {ω | ∃ i, w ≤
      |gridTotal S (rankMark M a) n ω i - a|} ≤ η)
    (ha : a ≤ 2*w) (hw : 0 < w) (hb : b ≤ 1) (hbu : b*u = 3*w)
    (hu : 0 < u) (hu' : u < remainingWeight n j) (hv : 2 * remainingWeight n j ≤ 1)
    (hk : u < remainingWeight n k) (hk' : remainingWeight n (k+1) ≤ u)
    (hη : A / u ≤ η) :
    ∃ F ⊆ E, (runLaw M.toSamplerData n).real Fᶜ ≤ 4*η ∧
      (∀ ω ∈ F, S.currentMass n ω j ≤ 2 * remainingWeight n j) ∧
      (∀ ω ∈ F, ∀ i ≤ k, a ≤ S.currentMass n ω i ∧
        S.liveMean n ω i (rankMark M a) ≤ b) ∧
      (∀ ω ∈ F, S.currentMass n ω (k+1) ≤ 2*u) := by
  let μ := runLaw M.toSamplerData n
  let G := {ω | ∃ i, w ≤ |gridTotal S (rankMark M a) n ω i - a|}
  let H := {ω | 2 * remainingWeight n j < S.currentMass n ω j}
  let I := {ω | 2 * u < S.currentMass n ω (k+1)}
  have hp := hu.trans hu'
  have hh : μ.real H ≤ η := (upper ht hu ⟨by positivity,hv⟩ (by linarith)).trans hη
  have hi : μ.real I ≤ η := (upper ht hu ⟨by positivity,by linarith⟩ (by linarith)).trans hη
  refine ⟨(Eᶜ ∪ (G ∪ (H ∪ I)))ᶜ,fun ω hω => not_not.mp (fun hf => hω (.inl hf)),?_,
    fun ω hω => le_of_not_gt fun hx => hω (.inr (.inr (.inl hx))),?_,
    fun ω hω => le_of_not_gt fun hx => hω (.inr (.inr (.inr hx)))⟩
  · rw [compl_compl]
    exact (measureReal_union_le ..).trans ((add_le_add hE ((measureReal_union_le ..).trans
      (add_le_add hcut ((measureReal_union_le ..).trans (add_le_add hh hi))))).trans_eq (by ring))
  · intro ω hω i hi
    have hi' := hk.trans_le (weight_anti n hi)
    have hh' : |gridTotal S (rankMark M a) n ω i - a| < w :=
      lt_of_not_ge fun hx => hω (.inr (.inl ⟨i,hx⟩))
    have hs : gridTotal S (rankMark M a) n ω i < b*u := by
      linarith only [(abs_lt.mp hh').2,ha,hbu]
    have hq : a ≤ S.currentMass n ω i := by
      by_contra! hx
      exact (rankMark_after S hx le_rfl).not_gt
        (hs.trans_le ((mul_le_of_le_one_left hu.le hb).trans hi'.le))
    refine ⟨hq,?_⟩
    rw [(before_cut hq (fun x hx => show rankMark M a x = 0 from ite_eq_right hx.not_gt)).1] at hs
    have hb' : 0 ≤ b := by nlinarith
    exact le_of_mul_le_mul_left (hs.le.trans
      ((mul_le_mul_of_nonneg_left hi'.le hb').trans_eq (mul_comm ..))) (hu.trans hi')

end ParticleReview.Shrinking.Small
