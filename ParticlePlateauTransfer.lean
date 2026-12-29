module

public import ParticlePlateauEvidence
public import ParticlePlateauSequenceLaw

/-! # Transfer the evidence law to any realization of the same proposals

The exact finite-row joint laws agree. Applying measurable functions to
the whole vector preserves mixed moments and both slots of each covariance.
Reversibility of the second smooth schedule is unnecessary. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Plateau.Weights
variable {m d a : ℕ} {M : Model d} {S S' : RefreshSchedule M}
  (w : Weights m) (P : RankPresentation S (Fin m × U)) (P' : RankPresentation S' (Fin m × U))
  (T : Fin M.T → w.Transition)

/-- The reference and implementing draws can differ pointwise. -/
theorem evidenceLaw_transfer
    (h : P.Realizes w.prior w.comparison (fun i => (T i).kernel))
    (h' : P'.Realizes w.prior w.comparison (fun i => (T i).kernel))
    {H : ℝ} {g : Fin a → Fin m → ℝ} {C : Matrix (Fin a) (Fin a) ℝ}
    (hl : w.EvidenceLaw P H g C) : w.EvidenceLaw P' H g C := by
  have hm (S : RefreshSchedule M) (Q : RankPresentation S (Fin m × U)) (n : ℕ) :
      Measurable (fun ζ i => estimate Q H (g i) n ζ) :=
    Measurable.of_eval fun i => Q.measurable_targetTotalAt H (measurable_payoff (g i)) n
  have hX (n : ℕ) : IdentDistrib (fun ζ i => estimate P H (g i) n ζ)
      (fun ζ i => estimate P' H (g i) n ζ) (P.targetLaw n) (P'.targetLaw n) :=
    ⟨(hm S P n).aemeasurable, (hm S' P' n).aemeasurable,
      P.targetTotalAt_law_of_realizes P' h h' H (fun i x => g i x.1)
        (fun i => measurable_payoff (g i)) n⟩
  have hx (i : Fin a) (n : ℕ) : IdentDistrib (estimate P H (g i) n)
      (estimate P' H (g i) n) (P.targetLaw n) (P'.targetLaw n) :=
    (hX n).comp (measurable_pi_apply i)
  have hY (n : ℕ) : IdentDistrib (fun ζ i => w.error P H (g i) n ζ)
      (fun ζ i => w.error P' H (g i) n ζ) (P.targetLaw n) (P'.targetLaw n) :=
    (hX n).comp (u := fun (x : Fin a → ℝ) (i : Fin a) =>
      Real.sqrt (population n) * (x i - ∑ j, w.p j * g i j))
      (Measurable.of_eval fun i => by fun_prop)
  have hV (n : ℕ) := (hY n).comp (WithLp.measurable_toLp 2 (Fin a → ℝ))
  obtain ⟨hs, hw, hp, hi, hb, hc⟩ := hl
  refine ⟨hs, ⟨fun n => (hV n).aemeasurable_snd, hw.aemeasurable_limit,
    hw.tendsto.congr (fun n => Subtype.ext (hV n).map_eq)⟩, ?_,
    fun i n => (hx i n).memLp_snd (hi i n), ?_, ?_⟩
  · intro k j
    have hprod (n : ℕ) := (hY n).comp (show Measurable (fun x : Fin a → ℝ => ∏ l, x (j l)) from
      Finset.measurable_fun_prod _ fun l _ => measurable_pi_apply (j l))
    exact ⟨fun n => (hprod n).integrable_snd ((hp k j).1 n), (hp k j).2.1,
      (hp k j).2.2.congr (fun n => (hprod n).integral_eq)⟩
  · intro i
    apply (hb i).congr
    intro n
    rw [(hx i n).integral_eq]
  · intro i j
    apply (hc i j).congr
    intro n
    apply congrArg (population n * ·)
    have hai := (measurable_pi_apply (X := fun _ : Fin a => ℝ) i)
    have haj := (measurable_pi_apply (X := fun _ : Fin a => ℝ) j)
    refine (covariance_map hai.aestronglyMeasurable haj.aestronglyMeasurable
      (hX n).aemeasurable_fst).symm.trans ?_
    rw [(hX n).map_eq]
    exact covariance_map hai.aestronglyMeasurable haj.aestronglyMeasurable (hX n).aemeasurable_snd

end ParticleReview.Plateau.Weights
