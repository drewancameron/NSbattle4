module

public import ParticleE2Acceptance
public import WordContraction
public import EvidenceResponseTimeMesh

/-! # Decay of the evidence forcing for a fixed Gaussian walk

On the event that every attempt rejects, the walk preserves the likelihood
exactly. Apply the positive remainder estimate to the likelihood and its
complement to bound both signs of the change.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem rejection_le {f : Point d → ℝ} (hf : Measurable f)
    (hb : ∀ x, f x ∈ Icc 0 1) (s : ℝ) (x : Point d) :
    rareHolding M s x * f x ≤ replacementTest M (r s) f x := by
  have hi (y : Point d) : (∫ e, f (y + e) ∂M.proposal) ≤ 1 := by
    refine (le_abs_self _).trans ?_
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := M.proposal)
        (f := fun e => f (y + e)) (C := (1 : ℝ))
        (ae_of_all _ fun e => by rw [Real.norm_eq_abs, abs_of_nonneg (hb _).1]; exact (hb _).2))
  exact sub_nonneg.mp (rareRemainder_iterate M s hf hb hi M.T x).1

theorem abs_evidenceForcing_le_rejections {s : ℝ} (hs : 0 ≤ s) (x : Point d) :
    |evidenceForcing M s x| ≤ 1 - rareHolding M s x := by
  have hr : r s ∈ Icc 0 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)⟩
  have hR := sub_nonneg.mpr (rareHolding_mem_Icc M s x).2
  unfold evidenceForcing cutTest
  split
  · rename_i hx
    have hl : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
    have hL (y) : M.likelihood y ∈ Icc 0 1 := ⟨(M.likelihood_pos y).le,M.likelihood_le_one y⟩
    have h₁ := rejection_le M hl hL s x
    have h₂ := rejection_le M (f := fun y => 1 - M.likelihood y) (measurable_const.sub hl)
      (fun y => show 1 - M.likelihood y ∈ Icc 0 1 from
        ⟨sub_nonneg.mpr (hL y).2,sub_le_self _ (hL y).1⟩) s x
    have ho := congrFun (wordOp_sub M (.inflow ⟨r s,hr⟩)
      (f := fun _ => 1) measurable_const hl (B := 1) (fun _ => by simp)
      (fun y => (abs_of_pos (M.likelihood_pos y)).trans_le (hL y).2)) x
    have hone : replacementTest M (r s) (fun _ => 1) = (fun _ => 1) :=
      Function.iterate_fixed (funext (attemptTest_one M (r s))) M.T
    simp only [wordTest,cutTest,ite_eq_left hx,hone] at ho
    rw [ho] at h₂
    apply abs_le.mpr
    constructor
    · linarith [mul_nonneg hR (sub_nonneg.mpr (hL x).2)]
    · linarith [mul_nonneg hR (hL x).1]
  · simpa using hR

theorem evidenceForcing_decay :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℝ, 0 ≤ s → ∀ x, |evidenceForcing M s x| ≤ C * r s := by
  obtain ⟨C,hC,h⟩ := rareHolding_tail M
  exact ⟨C,hC,fun s hs x => (abs_evidenceForcing_le_rejections M hs x).trans (h s hs x)⟩

end ParticleReview.Shrinking
