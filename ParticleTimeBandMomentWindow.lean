module

public import ParticleTimeModelAbove
import all ParticleTimeTravelMesh

/-! # The exceptional delay window at root-population scale

Use the reference row at ρ/N to bound the actual count at a larger
tolerance. A moderate initial volume and failure of the reference travel
bound have negligible cost even after multiplication by the squared
upper cutoff. For the remaining runs, compare the root-population
delay directly to the largest initial radius.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter Set Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ} {ρ : ℝ}

theorem time_delay_root_le {n : ℕ} {ω : Noise M.toSamplerData n}
    (ht : 0 < t n) (hd : ω ∈ timeDelayEvent M δ t n) :
    sqrt (population n) * |t n - firstHitTime M (δ n) n ω| ≤
      (stopIndex M.toSamplerData n ω (δ n):ℝ) := by
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have htime : t n + 2 < firstHitTime M (δ n) n ω := hd
  have hroot : sqrt (population n) ≤ population n :=
    sqrt_le_iff.mpr ⟨zero_le_one.trans hN,le_self_pow₀ hN (by decide)⟩
  rw [abs_of_nonpos (by linarith : t n - firstHitTime M (δ n) n ω ≤ 0)]
  refine (mul_le_mul hroot (by linarith :
    -(t n - firstHitTime M (δ n) n ω) ≤ firstHitTime M (δ n) n ω)
    (by linarith) (by linarith)).trans_eq ?_
  exact mul_div_cancel₀ _ (by linarith : population n ≠ 0)

private theorem window_root_cost (hδ : ∀ n, 0 < δ n)
    (a K : ℝ) (hK : 0 < K)
    (E : ∀ n, Set (Noise M.toSamplerData n)) (hm : ∀ n, MeasurableSet (E n))
    (hs : ∀ n, E n ⊆ timeDelayWindow M δ t a (timeMeshBound (meshTieCost M) K) n)
    (hc : ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real (E n) ≤
      exp (-(exp (population n)) / (2 * population n^2)) + exp (-(population n)^2)) :
    Tendsto (fun n => ∫ ω, ((E n).indicator (fun w => sqrt (population n) *
      (t n - firstHitTime M (δ n) n w)) ω)^2 ∂runLaw M.toSamplerData n)
        atTop (𝓝 0) := by
  have hlim := (time_free_decay _ K (meshTieCost_pos M).le hK.le).add
    (travel_cost (meshTieCost M) K)
  rw [add_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _) ?_ hlim
  filter_upwards [hc] with n hn
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  simp only [sqrt_eq_rpow]
  rw [← mul_add]
  refine (time_volume_second_bound M hδ a K n _ (hm n) (hs n) le_rfl).trans
    (mul_le_mul_of_nonneg_left (hn.trans ?_) (sq_nonneg _))
  exact add_le_add (le_mul_of_one_le_left (exp_nonneg _) hN) le_rfl

/-- The remote window has vanishing second moment already at the
root-population scale, in every dimension. The same upper endpoint
controls the tail of the uncapped number of births. -/
theorem above_time_root_window_model (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hlow : ∀ᶠ n in atTop, ρ ≤ population n * δ n) (ht : ∀ n, 0 < t n) :
    ∃ (a : ℝ) (B : ℕ → ℝ), 0 < a ∧
      (∀ᶠ n in atTop, ∀ y : ℝ, B n ≤ y → (runLaw M.toSamplerData n).real
        {ω | y ≤ (stopIndex M.toSamplerData n ω (δ n):ℝ)} ≤ 1/y^3) ∧
      Tendsto (fun n => ∫ ω, ((timeDelayWindow M δ t a B n).indicator
        (fun w => sqrt (population n) * (t n - firstHitTime M (δ n) n w)) ω)^2
          ∂runLaw M.toSamplerData n) atTop (𝓝 0) := by
  let ε n := ρ / population n
  have hn (n : ℕ) : 0 < population n := by unfold population; positivity
  have hε n : 0 < ε n := div_pos hr (hn n)
  have hρ : Tendsto (fun n => population n * ε n) atTop (𝓝 ρ) :=
    tendsto_const_nhds.congr fun n => (mul_div_cancel₀ ρ (hn n).ne').symm
  obtain ⟨a,ha,hvol⟩ := firstHitTime_mesh_volume M hε hr hρ
  obtain ⟨K,hK,hfar⟩ := firstHitTime_mesh_far M hε hr hρ
  obtain ⟨D,_,htrav⟩ := mesh_travel_exact M hr
  have hle : ∀ᶠ n in atTop, ∀ ω, (stopIndex M.toSamplerData n ω (δ n):ℝ) ≤
      (stopIndex M.toSamplerData n ω (ε n):ℝ) := by
    filter_upwards [hlow] with n hl
    exact fun ω => Nat.cast_le.mpr (stopIndex_antitone M n ω (hε n)
      ((div_le_iff₀' (hn n)).mpr hl))
  let B := timeMeshBound (meshTieCost M) K
  refine ⟨a,B,ha,?_,?_⟩
  · filter_upwards [hfar,hle] with n hf hl
    exact fun y hy => (measureReal_mono fun ω hw => le_trans hw (hl ω)).trans (hf y hy)
  let P := runLaw M.toSamplerData
  let X := fun n ω => sqrt (population n) * (t n - firstHitTime M (δ n) n ω)
  let W := timeDelayWindow M δ t a B
  let R := fun n ω => exp (D*population n) * (1 + timeEnergyMax M (fun x => ‖x‖) n ω 0)
  let E := fun n => W n ∩ {ω | exp (population n) < bestVolume M n ω 0} ∩
    {ω | |X n ω| ≤ R n ω}
  have hX n : MemLp (X n) 2 (P n) := by
    have hi : MemLp (firstHitTime M (δ n) n) 2 (P n) := by
      simpa [P] using firstHitTime_memLp M (hδ n) n 2
    exact ((memLp_const (t n)).sub hi).const_mul _
  have hW n : MeasurableSet (W n) := measurable_timeDelayWindow M δ t a B n
  have hE n : MeasurableSet (E n) := by
    have hy := (measurable_timeEnergyMax M (E := fun x => ‖x‖) measurable_norm n 0).mono
      ((completedFiltration M.toSamplerData n).le 0) le_rfl
    exact (measurable_timeVolumeWindow M δ t a K n).inter (measurableSet_le
      (continuous_abs.measurable.comp (((measurable_firstHitTime M (δ n) n).const_sub _).const_mul _))
      ((hy.const_add _).const_mul _))
  have hgood := time_radius_square_vanish M D X E hX hE
    (fun _ _ h => h.1.2) (fun _ _ h => h.2)
  have hc : ∀ᶠ n in atTop, (P n).real (W n \ E n) ≤
      exp (-(exp (population n)) / (2 * population n^2)) + exp (-(population n)^2) := by
    filter_upwards [hvol,htrav,hle] with n hv hb hl
    refine (measureReal_mono ?_).trans ((measureReal_union_le ..).trans (add_le_add hv hb))
    intro ω hω
    have hw : ω ∈ timeDelayWindow M δ t a B n := hω.1
    have hj := (time_delay_root_le M (ht n) hw.1).trans (hl ω)
    by_cases h : exp (population n) < bestVolume M n ω 0
    · have hu : R n ω < |X n ω| := lt_of_not_ge fun hu => hω.2 ⟨⟨hw,h⟩,hu⟩
      unfold X at hu
      rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)] at hu
      exact Or.inr (hu.trans_le hj)
    exact Or.inl ⟨le_of_not_gt h,hw.2.1.trans_le hj⟩
  have hbad := window_root_cost M hδ a K hK (fun n => W n \ E n)
    (fun n => (hW n).diff (hE n)) (t := t) (fun _ => sdiff_subset) hc
  have hlim := hgood.add hbad
  rw [add_zero] at hlim
  refine hlim.congr fun n => ?_
  rw [← integral_add ((hX n).indicator (hE n).nullMeasurableSet).integrable_sq
    ((hX n).indicator ((hW n).diff (hE n)).nullMeasurableSet).integrable_sq]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  change ((E n).indicator (X n) ω)^2 + ((W n \ E n).indicator (X n) ω)^2 =
    ((W n).indicator (X n) ω)^2
  by_cases he : ω ∈ E n
  · have hw : ω ∈ W n := he.1.1
    simp [he,hw]
  by_cases hw : ω ∈ W n <;> simp [he,hw]

end ParticleReview.Shrinking
