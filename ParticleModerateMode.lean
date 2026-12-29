module

public import ParticleModerateModeEntry
public import ParticleModerateModeMiss
public import ParticleModerateModeWindow

/-! # Moving Borel subsets at the first shrinking-tolerance stop

Below a fixed fraction of the limiting stopped mass, diverging total
entrance opportunity is necessary and sufficient. For arbitrary moving
sets one can use an inner cut for sufficiency and an outer cut for
necessity. The result allows zero-volume sets and all proposal ties.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {δ : ℕ → ℝ} {A : ℕ → Set (Point d)} {c : ℝ}

theorem ModePresent.large (hm : ModePresent M δ A) (hA : ∀ n, MeasurableSet (A n))
    (hs : ∀ᶠ n in atTop, ∀ x ∈ A n, M.mass x < r 1)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) : ModeLarge M δ A := by
  refine gaussian_mode_necessary M hA hs hδ hd ?_
  exact squeeze_zero (fun _ => measureReal_nonneg)
    (fun _ => measureReal_mono (fun _ hw => hw _ le_rfl)) hm

theorem ModePresent.necessary (hm : ModePresent M δ A) (hA : ∀ n, MeasurableSet (A n))
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop) (hc : M.evidence < c) :
    ModeLarge M δ (modeWindow M δ A c) := by
  refine (hm.outer hδ hd hbig hc).large (measurable_modeWindow M hA δ c) ?_ hδ hd
  have ht : Tendsto (fun n => c*δ n) atTop (𝓝 0) := by simpa using hd.const_mul c
  filter_upwards [ht.eventually_lt_const (show 0 < r 1 from exp_pos _)] with n hn x hx
  exact lt_trans hx.2 hn

theorem ModeLarge.sufficient (hm : ModeLarge M δ (modeWindow M δ A c))
    (hA : ∀ n, MeasurableSet (A n)) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop) (hc : c < M.evidence) :
    ModePresent M δ A := by
  have hw : ModePresent M δ (modeWindow M δ A c) :=
    gaussian_mode_sufficient M (measurable_modeWindow M hA δ c)
      (.of_forall fun _ _ hx => hx.2) hδ hd hm (mode_lower_cut M hδ hd hbig hc)
  exact hw.mono (.of_forall fun _ => inter_subset_left)

theorem gaussian_mode_iff (M : Model d)
    (hA : ∀ n, MeasurableSet (A n)) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop) (hc : c < M.evidence)
    (hs : ∀ᶠ n in atTop, ∀ x ∈ A n, M.mass x < c*δ n) :
    ModePresent M δ A ↔ ModeLarge M δ A := by
  refine ⟨fun hm => hm.large hA ?_ hδ hd, fun hl =>
    gaussian_mode_sufficient M hA hs hδ hd hl (mode_lower_cut M hδ hd hbig hc)⟩
  have ht : Tendsto (fun n => c*δ n) atTop (𝓝 0) := by simpa using hd.const_mul c
  filter_upwards [ht.eventually_lt_const (show 0 < r 1 from exp_pos _),hs] with n hn hu x hx
  exact (hu x hx).trans hn

end ParticleReview.Shrinking
