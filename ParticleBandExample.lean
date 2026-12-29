module

public import ParticleBandInside
public import ParticleBandCompare
public import ParticleBandEdge

/-! # Same entrance budget, different live absence at the strict hit

Two half-open strips sit on opposite sides of the exact fluid cut.
Each has the same limiting probability of never having been visited.
At the strict hit the outer strip is empty with probability tending
to one, whereas the inner strip retains its visit probability.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {x : Point d} {δ t w : ℕ → ℝ} {τ : ℝ}

/-- Equal entrance budgets and historical avoidance limits coexist with
distinct stopped absence limits on the original Gaussian row. -/
theorem gaussian_band_strips (hx : M.V x = 0)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (hw : Tendsto w atTop atTop)
    (hw' : Tendsto (fun n => w n * bandWidth n (t n) / r (t n)) atTop (𝓝 0))
    (hτ : 0 < τ) :
    let A := bandStrip M δ t (-w) τ
    let B := bandStrip M δ t w τ
    let p := exp (-(fineRate M x * τ))
    (∀ᶠ n in atTop, bandBudget M δ n (A n) = τ ∧ bandBudget M δ n (B n) = τ) ∧
      Tendsto (fun n => bandAvoid M δ n (A n)) atTop (𝓝 p) ∧
      Tendsto (fun n => bandAvoid M δ n (B n)) atTop (𝓝 p) ∧
      Tendsto (fun n => bandAbsent M δ n (A n)) atTop (𝓝 p) ∧
      Tendsto (fun n => bandAbsent M δ n (B n)) atTop (𝓝 1) := by
  intro A B p
  have hneg := bandStrip_relative_neg hw'
  have ha : ∀ᶠ n in atTop, bandBudget M δ n (A n) = τ :=
    bandStrip_budget M hδ hd hbig ht hneg hτ
  have hb : ∀ᶠ n in atTop, bandBudget M δ n (B n) = τ :=
    bandStrip_budget M hδ hd hbig ht hw' hτ
  have hta : Tendsto (fun n => bandBudget M δ n (A n)) atTop (𝓝 τ) :=
    tendsto_const_nhds.congr' (ha.mono fun _ hn => hn.symm)
  have htb : Tendsto (fun n => bandBudget M δ n (B n)) atTop (𝓝 τ) :=
    tendsto_const_nhds.congr' (hb.mono fun _ hn => hn.symm)
  have hA := measurable_bandStrip M δ t (-w) τ
  have hB := measurable_bandStrip M δ t w τ
  exact ⟨ha.and hb,
    band_visit M hx hδ hd hbig ht hA (bandStrip_support M hδ hd hbig ht hneg τ) hta,
    band_visit M hx hδ hd hbig ht hB (bandStrip_support M hδ hd hbig ht hw' τ) htb,
    band_inside_limit M hx hδ hd hbig ht (hw.atTop_div_const two_pos) hA
      (bandStrip_lower M hδ hd hbig ht hw τ) hta,
    band_outside_limit M hδ hd hbig ht hw (Eventually.of_forall (bandStrip_upper M δ t w τ))⟩

end ParticleReview.Shrinking
