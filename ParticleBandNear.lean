module

public import ParticleBandShared

/-! # Comparing prefixes on the original Gaussian row

The time in sweeps is fixed before taking the population limit. Using
outer probabilities allows the same comparison for arbitrary events. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d}

/-- Two families of variables can be made close in probability by taking
a sufficiently long fixed prefix and then a sufficiently large row. -/
def BandNear (M : Model d) (X Y : ℕ → ∀ n, Noise M.toSamplerData n → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ J in atTop, ∀ᶠ n in atTop,
    (runLaw M.toSamplerData n).real {ω | ε ≤ |X J n ω - Y J n ω|} ≤ ε

namespace BandNear
variable {X Y Z : ℕ → ∀ n, Noise M.toSamplerData n → ℝ}

theorem symm (h : BandNear M X Y) : BandNear M Y X := by
  intro ε he
  simpa only [abs_sub_comm] using h ε he

theorem trans (h : BandNear M X Y) (g : BandNear M Y Z) : BandNear M X Z := by
  intro ε he
  filter_upwards [h _ (half_pos he),g _ (half_pos he)] with J hJ gJ
  filter_upwards [hJ,gJ] with n hn gn
  refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans
    ((add_le_add hn gn).trans_eq (add_halves ε)))
  intro ω hω
  simp only [mem_ofPred_eq, mem_union] at hω ⊢
  by_contra! h'
  exact hω.not_gt ((abs_sub_le _ (Y J n ω) _).trans_lt
    ((add_lt_add h'.1 h'.2).trans_eq (add_halves ε)))

theorem mul (h : BandNear M X Y) {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 1)) :
    BandNear M (fun J n ω => c n * X J n ω) (fun J n ω => c n * Y J n ω) := by
  intro ε he
  filter_upwards [h _ (half_pos he)] with J hJ
  filter_upwards [hJ,hc.abs.eventually_le_const (by norm_num : |(1:ℝ)| < 2)] with n hn hb
  refine (measureReal_mono ?_).trans (hn.trans (half_lt_self he).le)
  intro ω hω
  simp only [mem_ofPred_eq,← mul_sub,abs_mul] at hω ⊢
  rw [div_le_iff₀' two_pos]
  exact hω.trans (mul_le_mul_of_nonneg_right hb (abs_nonneg _))

theorem tendsto {U V : ∀ n, Noise M.toSamplerData n → ℝ}
    (h : BandNear M (fun _ => U) (fun _ => V)) (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ε ≤ |U n ω - V n ω|})
      atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun _ hb => Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg,?_⟩
  intro η hη
  obtain ⟨_,hh⟩ := (h _ (lt_min he (half_pos hη))).exists
  filter_upwards [hh] with n hn
  exact (measureReal_mono (fun _ hω => (min_le_left ε (η/2)).trans hω)).trans_lt
    (hn.trans_lt ((min_le_right ..).trans_lt (half_lt_self hη)))

end BandNear

variable (M : Model d) {x : Point d} {δ t a : ℕ → ℝ}

/-- For each fixed prefix J, the discounted total and the weighted source agree
in probability whenever the deterministic level tends to zero and Na tends to infinity. -/
theorem band_source_near (hx : M.V x = 0) (ha : Tendsto a atTop (𝓝 0))
    (hs : Tendsto (fun n => population n * a n) atTop atTop) :
    BandNear M (fun J n => bandDiscounted M x J (a n) n)
      (fun J n => bandSource M x (a n) J n) := by
  intro ε he
  refine Eventually.of_forall fun J => ?_
  obtain ⟨B,hB,h⟩ := band_live_error M J ha hs
  refine band_fixed_approx M x J ha hs (band_drift hx J ha hs)
    (by positivity : 0 ≤ (J:ℝ)*B) ?_ he he
  filter_upwards [h,Peak.large_cut hs] with n hn hp
  exact band_live_cost M J hB hp.1.le hn

/-- Changing the normalization of the innovation sum from √(Na) to √(Nr)
preserves its comparison with the deficit at the physical stop. -/
theorem band_common_source (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (ha : Tendsto (fun n => a n / r (t n)) atTop (𝓝 1)) :
    BandNear M (fun _ n ω => bandDeficit M δ t n ω (a n))
      (fun J n ω => sqrt (a n / r (t n)) * bandSource M x (a n) J n ω) := by
  obtain ⟨h₀,hlarge⟩ := band_level_limits M hδ hd hbig ht ha
  let X := fun n ω => bandDeficit M δ t n ω (a n)
  let c := fun n => sqrt (a n / r (t n))
  have hc : Tendsto c atTop (𝓝 1) := by simpa only [sqrt_one] using ha.sqrt
  have h : BandNear M (fun _ => X) (fun J n => bandDiscounted M x J (a n) n) :=
    fun _ => band_discounted_close M x hδ hd hbig ht ha
  apply BandNear.trans _ ((h.trans (band_source_near M hx h₀ hlarge)).mul hc)
  intro ε he
  obtain ⟨B,hB,hb⟩ := band_total M hδ hd hbig ht he
  refine Eventually.of_forall fun _ => ?_
  filter_upwards [hb,band_relative_level ha,Metric.tendsto_nhds.mp hc _ (div_pos he hB)]
    with n hn hp hdist
  rw [Real.dist_eq,abs_sub_comm] at hdist
  refine (measureReal_mono ?_).trans (hn _ hp)
  intro ω hω
  refine ⟨stopIndex M.toSamplerData n ω (δ n),le_of_not_gt fun hbad => ?_⟩
  have hb' : |X n ω| < B := by
    unfold X bandDeficit
    rwa [abs_div,abs_of_pos (bandWidth_pos ..),div_lt_iff₀ (bandWidth_pos ..),abs_sub_comm]
  change ε ≤ |X n ω - c n * X n ω| at hω
  rw [← one_sub_mul,abs_mul] at hω
  exact hω.not_gt ((mul_le_mul_of_nonneg_left hb'.le (abs_nonneg _)).trans_lt
    ((lt_div_iff₀ hB).mp hdist))

end ParticleReview.Shrinking
