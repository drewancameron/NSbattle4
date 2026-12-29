module

public import ParticleConullWalk
public import ParticleConullStable
import all ParticlePlateauSequence

/-! # Agreement throughout a countable run of labelled particles

Before event k+1 the smooth cloud depends only on initialization and the
first k event blocks. Its joint law with block k+1 therefore factors, even
though the live labels are dependent. A countable intersection gives one
event where all steps from good clouds agree. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Conull.Presentation
variable {d n : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] [MeasurableEq E] (P : Presentation S E)
  {A : Set (Point d)}

private theorem live_congr_past (n k : ℕ) (x y : Noise M.toSamplerData n)
    (h : x.1 = y.1) (he : ∀ j < k, x.2 j = y.2 j) : S.live n x k = S.live n y k := by
  induction k with
  | zero => exact h
  | succ k ih =>
    simp only [RefreshSchedule.live, ih (fun j hj => he j (Nat.lt_succ_of_lt hj)),
      he k k.lt_succ_self]

/-- No absolute continuity is required of the joint law of the labels.
Only the *next event block* is independent of the current cloud. -/
private theorem coupled_next (hm : MeasurableSet A) (hA : P.StableSeeds A) (n k : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, (∀ j, S.live n ω k j ∈ A) → ∀ i,
      S.eventBirth (S.live n ω k) (ω.2 k) i ∈ A ∧
      P.eventBirth (P.encode ∘ S.live n ω k) (ω.2 k) i =
        P.encode (S.eventBirth (S.live n ω k) (ω.2 k) i) := by
  let Z := (Label n → Point d) × EventNoise M.toSamplerData n
  let good (z : Z) : Prop := (∀ j, z.1 j ∈ A) → ∀ i,
    S.eventBirth z.1 z.2 i ∈ A ∧
    P.eventBirth (P.encode ∘ z.1) z.2 i = P.encode (S.eventBirth z.1 z.2 i)
  have hgood : MeasurableSet {z | good z} := by
    apply MeasurableSet.imp
    · rw [ofPred_forall]
      exact MeasurableSet.iInter fun j => hm.preimage ((measurable_pi_apply j).comp measurable_fst)
    rw [ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    have hX : Measurable (fun z : Z => P.encode ∘ z.1) :=
      Measurable.of_eval fun j => P.measurable_encode.comp
        ((measurable_pi_apply j).comp measurable_fst)
    have hY : Measurable (fun z : Z => S.eventBirth z.1 z.2 i) :=
      S.measurable_eventBirth measurable_fst measurable_snd measurable_const
    exact (hm.preimage hY).inter (measurableSet_eq_fun
      (P.measurable_eventBirth hX measurable_snd measurable_const) (P.measurable_encode.comp hY))
  have hf : Measurable (fun ω : Noise M.toSamplerData n => (S.live n ω k, ω.2 k)) :=
    (S.measurable_live n k).prodMk measurable_snd.eval
  have hprod := RankPresentation.past_map (Measure.pi fun _ : Label n => M.prior)
    (eventLaw M.toSamplerData n) k (S.measurable_live n k) (live_congr_past n k)
  refine ae_of_ae_map (p := good) hf.aemeasurable ?_
  unfold runLaw
  rw [hprod, Measure.ae_prod_iff_ae_ae hgood]
  apply ae_of_all
  intro X
  by_cases hX : ∀ j, X j ∈ A
  · filter_upwards [P.eventBirth_encode_ae hm hA X hX] with e he
    exact fun _ => he
  · exact ae_of_all _ fun _ hx => (hX hx).elim

private theorem initial_good (ha : ∀ᵐ x ∂M.prior, x ∈ A) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ i, ω.1 i ∈ A := by
  apply ae_all_iff.mpr
  intro i
  have h : MeasurePreserving (fun ω : Noise M.toSamplerData n => ω.1 i)
      (runLaw M.toSamplerData n) M.prior :=
    (measurePreserving_eval (fun _ : Label n => M.prior) i).comp measurePreserving_fst
  exact h.quasiMeasurePreserving.ae ha

/-- Simultaneous agreement on the full row. The cloud at index k precedes
event k+1 and its fresh priority order. Birth indices start at one, with
the conventional duplicate at zero. -/
theorem targetLive_inputs_ae (hrev : S.Reversible) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n,
      (∀ k, P.targetLive n (P.inputs n ω) k = P.live n ω k) ∧
      (∀ k i, P.rank (P.targetLive n (P.inputs n ω) k i) = M.mass (S.live n ω k i)) ∧
      (∀ k, P.victim (P.targetLive n (P.inputs n ω) k) (ω.2 k).1 =
        NestedSampling.victim M.toSamplerData (S.live n ω k) (ω.2 k).1) ∧
      (∀ j, P.targetBirth n (P.inputs n ω) j = P.birth n ω j) := by
  obtain ⟨A,hm,ha,hA⟩ := P.exists_stable hrev
  filter_upwards [initial_good ha n, ae_all_iff.mpr (P.coupled_next hm hA n)] with ω h0 he
  have hg (k : ℕ) : ∀ j, S.live n ω k j ∈ A := by
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro j
      simp only [RefreshSchedule.live, Function.update_apply]
      split
      · exact (he k ih _).1
      · exact ih j
  have hr (k : ℕ) (i : Label n) : P.rank (P.live n ω k i) = M.mass (S.live n ω k i) :=
    (hA _ (hg k i)).1
  have hv (k : ℕ) : P.victim (P.live n ω k) (ω.2 k).1 =
      NestedSampling.victim M.toSamplerData (S.live n ω k) (ω.2 k).1 :=
    P.victim_encode _ (hr k) _
  have hb (k : ℕ) (i : Label n) : P.eventBirth (P.live n ω k) (ω.2 k) i =
      P.encode (S.eventBirth (S.live n ω k) (ω.2 k) i) := (he k (hg k) i).2
  have hl (k : ℕ) : P.targetLive n (P.inputs n ω) k = P.live n ω k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [targetLive, ih]
      change Function.update (P.live n ω k) (P.victim (P.live n ω k) (ω.2 k).1)
        (P.eventBirth (P.live n ω k) (ω.2 k) (P.victim (P.live n ω k) (ω.2 k).1)) = _
      rw [hv, hb]
      simp only [live, RefreshSchedule.live, Function.comp_update]
  refine ⟨hl, fun k i => by rw [hl, hr], fun k => by rw [hl, hv], fun j => ?_⟩
  simp only [targetBirth, hl, birth, RefreshSchedule.birth]
  change P.eventBirth (P.live n ω (j-1)) (ω.2 (j-1))
    (P.victim (P.live n ω (j-1)) (ω.2 (j-1)).1) = _
  rw [hv, hb]

end ParticleReview.Conull.Presentation
