module

public import ParticleModerateCutoff

/-! # Inner and outer rank restrictions on moving Borel subsets

Presence means that at least one physical live label belongs to the
specified set at the uncapped stopping event, after replacement.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking

variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {A D : ℕ → Set (Point d)} {c : ℝ}

def modeWindow (δ : ℕ → ℝ) (A : ℕ → Set (Point d)) (c : ℝ) (n : ℕ) :=
  A n ∩ {x | M.mass x < c * δ n}

def ModePresent (δ : ℕ → ℝ) (A : ℕ → Set (Point d)) : Prop :=
  Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
    ∀ i, live M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) i ∉ A n})
    atTop (𝓝 0)

def ModeLarge (δ : ℕ → ℝ) (A : ℕ → Set (Point d)) : Prop :=
  Tendsto (fun n => population n * M.prior.real (A n) * log (1 / δ n)) atTop atTop

theorem measurable_modeWindow (hA : ∀ n, MeasurableSet (A n)) (δ : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    MeasurableSet (modeWindow M δ A c n) :=
  (hA n).inter (measurableSet_lt M.measurable_mass measurable_const)

theorem mode_lower_cut (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop) (hc : c < M.evidence) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) < c * δ n}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_)
    (gaussian_stop_cutoff_relative M hδ hd hbig _ (sub_pos.mpr hc))
  intro ω hω
  simp only [mem_ofPred_eq]
  apply le_trans _ (neg_le_abs _)
  linarith [(div_lt_iff₀ (hδ n)).mpr (show currentMass M n ω
    (stopIndex M.toSamplerData n ω (δ n)) < c * δ n from hω)]

theorem mode_upper_cut (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop) (hc : M.evidence < c) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      c * δ n ≤ currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))}) atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => measureReal_mono ?_)
    (gaussian_stop_cutoff_relative M hδ hd hbig _ (sub_pos.mpr hc))
  intro ω hω
  exact le_trans (sub_le_sub ((le_div_iff₀ (hδ n)).mpr hω) le_rfl) (le_abs_self _)

theorem ModePresent.mono {M : Model d} (hm : ModePresent M δ A)
    (h : ∀ᶠ n in atTop, A n ⊆ D n) : ModePresent M δ D := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
    (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [h] with n hn
  exact measureReal_mono (fun ω hω i hi => hω i (hn hi))

theorem ModePresent.outer {M : Model d} (hm : ModePresent M δ A)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop) (hc : M.evidence < c) :
    ModePresent M δ (modeWindow M δ A c) := by
  unfold ModePresent at *
  have hh := hm.add (mode_upper_cut M hδ hd hbig hc)
  rw [zero_add] at hh
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hh
  refine (measureReal_mono ?_).trans (measureReal_union_le ..)
  intro ω hω
  by_cases h : c * δ n ≤ currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))
  · exact Or.inr h
  · exact Or.inl (fun i hi => hω i ⟨hi,(mass_live_le_currentMass M n ω _ i).trans_lt
      (lt_of_not_ge h)⟩)

theorem gaussian_mode_outside (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop) (hc : M.evidence < c)
    (hs : ∀ᶠ n in atTop, ∀ x ∈ A n, c * δ n ≤ M.mass x) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ∃ i, live M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) i ∈ A n})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (mode_upper_cut M hδ hd hbig hc) (.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hs] with n hn
  refine measureReal_mono ?_
  rintro ω ⟨i,hi⟩
  exact (hn _ hi).trans (mass_live_le_currentMass M n ω _ i)

end ParticleReview.Shrinking
