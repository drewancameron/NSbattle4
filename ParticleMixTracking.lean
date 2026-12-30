module

public import ParticleMixShared
public import ParticleMixFamily
public import ParticleMixEnvelope
public import ParticleMenuTracking
public import ParticleMenuNumbersTransfer
public import ParticleMenuFeature

/-! # Continuous mixture weights on the target row

At event k+1 the weight is chosen from the target cloud after k
replacements and the new deletion order. Tracking at almost every
positive time suffices. A weight error less than ε/(2T) gives a strict
operator error less than ε for the whole birth, uniformly over the cut
and the Borel unit ball. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview.Menu.Lift
variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {π : Measure E} {z : E → ℝ} {K : Bool → Fin M.T → Kernel E E}
    (D : Lift M π z K)

def mixFamily : WalkFamily M Mix.Weight :=
  Mix.family D.schedule D.mixed.schedule D.mixed.reversible (fun _ _ => rfl)

theorem mix_inputs (C : Selector E Mix.Weight) (H : ℝ) :
    ∃ _ : (D.mixed.rule C).Envelope H, (D.mixed.rule C).Selects D.mixFamily H :=
  ⟨Mix.envelope D.schedule D.mixed.schedule D.mixed.reversible (fun _ _ => rfl)
    (D.mixed.rule C) (fun _ _ _ _ => ⟨_,rfl⟩) H,fun _ _ _ => ⟨_,rfl⟩⟩

/-- Only the probabilities of errors in the native weight enter this condition. -/
def TracksWeight (C : Selector E Mix.Weight) (i : ℝ → Mix.Weight) : Prop :=
  ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ∀ ε : ℝ, 0 < ε → Tendsto (fun n => targetLaw M π n
    {ζ | ε ≤ |(C.c n (completed n s) (D.mixed.targetLive C n ζ (completed n s))
      (ζ.2 (completed n s)).1 : ℝ) - (i s : ℝ)|}) atTop (𝓝 0)

/-- A continuous deterministic weight tracks itself on the event grid. -/
theorem clock_tracksWeight {i : ℝ → Mix.Weight} (hi : Continuous i) :
    D.TracksWeight (clock E i) i := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  intro ε hε
  have ht := ((continuous_subtype_val.comp hi).tendsto s).comp
    (grid_tendsto (le_of_lt hs))
  apply tendsto_const_nhds.congr'
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with n hn
  change dist (i ((completed n s : ℝ) / population n)).val (i s).val < ε at hn
  rw [Real.dist_eq] at hn
  simp [clock,hn.not_ge]

/-- One jointly measurable time-dependent oracle, before fixing a horizon. -/
def mixOracle (i : ℝ → Mix.Weight) (hi : Measurable i) : MenuOracle M where
  schedule s := D.mixed.schedule (i s)
  measurable_draw j := (D.mixed_measurable_draw j).comp
    ((hi.comp measurable_fst).prodMk measurable_snd)

variable [MeasurableEq E]

theorem weight_prob_eq (C : Selector E Mix.Weight) (n k : ℕ) (p : Mix.Weight) (ε : ℝ) :
    runLaw M.toSamplerData n
      {ω | ε ≤ |(C.c n k (D.mixed.encode ∘ (D.mixed.rule C).live n ω k) (ω.2 k).1 : ℝ) - p.val|} =
    targetLaw M π n
      {ζ | ε ≤ |(C.c n k (D.mixed.targetLive C n ζ k) (ζ.2 k).1 : ℝ) - p.val|} := by
  have hm : Measurable (fun ζ : TargetNoise M E n =>
      C.c n k (D.mixed.targetLive C n ζ k) (ζ.2 k).1) :=
    (C.measurable n k).comp ((D.mixed.measurable_targetLive C n k).prodMk
      ((measurable_pi_apply k).comp measurable_snd).fst)
  refine D.mixed.transfer_measure C (measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((measurable_subtype_coe.comp hm).sub_const _))) ?_
  intro ω h
  simp only [mem_ofPred_eq,h.live]
  rfl

variable {D} {C : Selector E Mix.Weight} {i : ℝ → Mix.Weight}

theorem TracksWeight.tracks (h : D.TracksWeight C i) (hi : Measurable i) (H : ℝ) :
    (D.mixed.rule C).Tracks D.mixFamily (D.mixOracle i hi) H := by
  have ha := ae_mono (Measure.restrict_mono (show Ioo (0:ℝ) H ⊆ Ioi 0 from fun _ hx => hx.1)
    (le_refl (volume : Measure ℝ))) h
  filter_upwards [ha] with s hs
  refine ⟨i s,rfl,fun ε hε => ?_⟩
  have ht : (0:ℝ) < 2 * M.T := by have := M.T_pos; positivity
  have hp := hs _ (div_pos hε ht)
  simp_rw [← D.weight_prob_eq C] at hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hp (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω hω
  by_contra hbad
  apply hω
  refine ⟨_,rfl,Mix.family_close D.schedule D.mixed.schedule D.mixed.reversible
    (fun _ _ => rfl) _ _ ?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ ht).mp (not_le.mp hbad)

/-- Tracking the deterministic weight verifies the inputs to
`AdaptiveRule.Follows.common` for records and moving cuts. -/
theorem TracksWeight.follows (h : D.TracksWeight C i) (hi : Measurable i) :
    (D.mixed.rule C).Follows (D.mixOracle i hi) := by
  intro H _
  obtain ⟨U,hsel⟩ := D.mix_inputs C H
  exact ⟨Mix.Weight,D.mixFamily,U,hsel,h.tracks hi H⟩

end ParticleReview.Menu.Lift
