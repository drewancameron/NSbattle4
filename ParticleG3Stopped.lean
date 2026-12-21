module

public import ParticleG3Limit
public import ParticleG3Uniform
public import ParticleG3Gaussian
public import ParticleFamilyTransfer
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.MeasurableSpace
import all StoppedEvidenceLLN
import all PosteriorAnchorInference

/-! # G3. Completed marked totals at the uncapped first strict evidence stop

Localise the observation time in a deterministic interval containing the
crossing. The uniform estimate controls the fit at the random index on this
event. No moment condition on the fit outside the interval is used.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} {H t A B : ℝ}
    {X Y : G3Array M} {K : ℝ → ℝ → ℝ}

private theorem g3Target_diagonal_near (S : RefreshSchedule M)
    (hx : G3Observed S H X A) (hy : G3Observed S H Y B) (h : G3PairLLN H X Y K)
    (ht : 0 ≤ t) (htH : t < H) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ s, 0 ≤ s → |s-t| < η → s ∈ Icc 0 H ∧ |K s s - K t t| < ε := by
  let D := 12*(A*B)^2 * Real.exp (2*H*(2^(3:ℕ)-1))
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨min (H-t) ((ε/2)^2/(D+1)),lt_min (sub_pos.mpr htH) (by positivity),?_⟩
  intro s hs hδ
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hδ
  have hs' : s ∈ Icc 0 H := ⟨hs,by linarith [le_abs_self (s-t)]⟩
  have ht' : t ∈ Icc 0 H := ⟨ht,htH.le⟩
  have h₃ : D * |s-t| < (ε/2)^2 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < D+1)).mp h₂
    nlinarith only [hh,abs_nonneg (s-t)]
  have hnear (a b : ℝ) (hh : (a-b)^2 ≤ D * |s-t|) : |a-b| < ε/2 :=
    (sq_lt_sq₀ (abs_nonneg _) (half_pos hε).le).mp ((sq_abs _).trans_lt (hh.trans_lt h₃))
  have hl := g3GramTarget_modulus S hx hy h hs' ht' hs'
  have hr := g3GramTarget_modulus S hy hx h.swap hs' ht' ht'
  refine ⟨hs',(abs_sub_le _ (K t s) _).trans_lt ?_⟩
  exact (add_lt_add (hnear _ _ (hl.trans_eq (by unfold D; ring)))
    (hnear _ _ (hr.trans_eq (by unfold D; ring)))).trans_eq (add_halves _)

/-- An arbitrary completed-event index converging to a deterministic clock
can be used for both slots, even when the index is unbounded on each row. -/
theorem g3Gram_at_index (S : RefreshSchedule M)
    (hx : G3Observed S H X A) (hy : G3Observed S H Y B) (h : G3PairLLN H X Y K)
    (ht : 0 ≤ t) (htH : t < H) (k : ∀ n, Noise M.toSamplerData n → ℕ)
    (hk : ∀ η : ℝ, 0 < η → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | η ≤ |(k n ω:ℝ) / population n - t|}) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(∑ a, X n (k n ω) a ω * Y n (k n ω) a ω) / population n -
        K t t|}) atTop (𝓝 0) := by
  obtain ⟨η,hη,hnear⟩ := g3Target_diagonal_near S hx hy h ht htH _ (half_pos hε)
  have hu := g3Gram_uniform S (ht.trans htH.le) hx hy h
  apply tendsto_union_bound _ (hk η hη) (hu.rowL2.prob _ (half_pos hε))
  intro n ω hbad
  by_cases ho : η ≤ |(k n ω:ℝ) / population n - t|
  · exact Or.inl ho
  apply Or.inr
  let s := (k n ω:ℝ) / population n
  obtain ⟨hs,hs'⟩ := hnear s (by unfold s population; positivity) (lt_of_not_ge ho)
  have he : completed n s = k n ω := completed_grid ..
  have hpath : ε ≤ |g3Gram X Y n ω s s - K t t| := by
    rw [g3Gram,he]
    exact hbad
  have he' : ε/2 ≤ |g3Gram X Y n ω s s - K s s| := by
    linarith only [hpath,hs',abs_sub_le (g3Gram X Y n ω s s) (K s s) (K t t)]
  exact he'.trans ((le_ciSup (hu.1 n ω) (⟨s,hs⟩,⟨s,hs⟩)).trans (le_abs_self _))

/-- The same Gaussian-walk run supplies all marks at the first strict stop. -/
def g3StoppedCov (M : Model d) (δ : ℝ) (f g : Point d → ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) :=
  (∑ a, totalScore (.gaussian M) n (stopIndex M.toSamplerData n ω δ) a ω f *
    totalScore (.gaussian M) n (stopIndex M.toSamplerData n ω δ) a ω g) / population n

private theorem measurable_natural_selection {Ω : Type*} [MeasurableSpace Ω]
    (F : ℕ → Ω → ℝ) (hF : ∀ j, Measurable (F j)) {k : Ω → ℕ} (hk : Measurable k) :
    Measurable (fun ω => F (k ω) ω) :=
  (measurable_from_prod_countable_left (f := fun p : Ω × ℕ => F p.2 p.1) hF).comp
    (measurable_id.prodMk hk)

theorem measurable_g3TotalCov_at_index (S : RefreshSchedule M) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) (n : ℕ)
    {k : Noise M.toSamplerData n → ℕ} (hk : Measurable k) :
    Measurable (fun ω => (∑ a, totalScore S n (k ω) a ω f *
      totalScore S n (k ω) a ω g) / population n) := by
  apply measurable_natural_selection (fun j ω => (∑ a, totalScore S n j a ω f *
    totalScore S n j a ω g) / population n) _ hk
  intro j
  exact (Finset.measurable_fun_sum _ fun a _ =>
    ((measurable_totalScore S n j a hf).mul (measurable_totalScore S n j a hg)).mono
      ((completedFiltration M.toSamplerData n).le _) le_rfl).div_const _

theorem measurable_g3StoppedCov (M : Model d) (δ : ℝ) {f g : Point d → ℝ}
    (hf : Measurable f) (hg : Measurable g) (n : ℕ) :
    Measurable (g3StoppedCov M δ f g n) :=
  measurable_g3TotalCov_at_index (.gaussian M) hf hg n (measurable_stopIndex _ n δ)

theorem g3StoppedCov_posSemidef (M : Model d) (δ : ℝ) {p : ℕ} (F : Fin p → Point d → ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    Matrix.PosSemidef (fun i j => g3StoppedCov M δ (F i) (F j) n ω :
      Matrix (Fin p) (Fin p) ℝ) :=
  founderGram_posSemidef (n := n) fun i a =>
    totalScore (.gaussian M) n (stopIndex M.toSamplerData n ω δ) a ω (F i)

/-- G5.61 for two marks at an estimated common terminal index. Only the
clock law is required, with no independence assumption on that index. -/
theorem g3TotalCov_at_index (M : Model d) {t : ℝ} {f g : Point d → ℝ}
    (ht : 0 ≤ t) (hf : EvidenceBounds.BB f) (hg : EvidenceBounds.BB g)
    (k : ∀ n, Noise M.toSamplerData n → ℕ)
    (hk : ∀ η : ℝ, 0 < η → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | η ≤ |(k n ω:ℝ) / population n - t|}) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(∑ a, totalScore (.gaussian M) n (k n ω) a ω f *
        totalScore (.gaussian M) n (k n ω) a ω g) / population n -
        markedLimitCov M t f t g|}) atTop (𝓝 0) := by
  let S := RefreshSchedule.gaussian M
  have hH := ht.trans (lt_add_one t).le
  obtain ⟨_,hx⟩ := g3Observed_score S hH .total hf.meas hf.bound.choose_spec
  obtain ⟨_,hy⟩ := g3Observed_score S hH .total hg.meas hg.bound.choose_spec
  have h : G3PairLLN (t+1) (g3Score S .total f) (g3Score S .total g)
      (g3Target S .total f .total g) :=
    g3PairLLN S (RefreshSchedule.gaussian_reversible M) hH .total .total
      hf.meas hg.meas hf.bound.choose_spec hg.bound.choose_spec
  rw [← g3Gaussian_target M ht ht hf hg]
  exact g3Gram_at_index S hx hy h ht (lt_add_one t) k hk ε hε

/-- Convergence in row probability of the fitted covariance at the actual
uncapped stop. The target uses the two responses at the deterministic crossing. -/
theorem g3StoppedCov_consistent (M : Model d) {δ t : ℝ} {f g : Point d → ℝ}
    (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t)
    (hf : EvidenceBounds.BB f) (hg : EvidenceBounds.BB g) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |g3StoppedCov M δ f g n ω - markedLimitCov M t f t g|}) atTop (𝓝 0) :=
  g3TotalCov_at_index M ht.le hf hg (fun n ω => stopIndex M.toSamplerData n ω δ)
    (fun _ => stopIndexLLN M hδ ht heq) ε hε

open scoped Matrix.Norms.Elementwise

/-- For a finite list the fit is measurable and positive semidefinite, and
its maximum absolute entry error tends to zero in probability. Repeating
a mark or using an empty list is allowed. -/
theorem g3StoppedCov_matrix (M : Model d) {δ t : ℝ} {p : ℕ}
    (hδ : 0 < δ) (ht : 0 < t) (heq : remainderCentre M t = δ * deadCentre M t)
    (F : Fin p → Point d → ℝ) (hf : ∀ i, EvidenceBounds.BB (F i)) :
    let C : ∀ n, Noise M.toSamplerData n → Matrix (Fin p) (Fin p) ℝ :=
      fun n ω i j => g3StoppedCov M δ (F i) (F j) n ω
    let V : Matrix (Fin p) (Fin p) ℝ := fun i j => markedLimitCov M t (F i) t (F j)
    (∀ n ω, (C n ω).PosSemidef) ∧ (∀ n, Measurable (C n)) ∧
    (∀ n, Measurable (fun ω => ‖C n ω - V‖)) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ ‖C n ω - V‖}) atTop (𝓝 0) := by
  intro C V
  have hc (i j : Fin p) : PosteriorConsistent M (fun n ω => C n ω i j) (V i j) :=
    ⟨measurable_g3StoppedCov M δ (hf i).meas (hf j).meas,
      g3StoppedCov_consistent M hδ ht heq (hf i) (hf j)⟩
  have hm n : Measurable (C n) :=
    Measurable.of_eval_matrix _ fun i j => (hc i j).meas n
  refine ⟨g3StoppedCov_posSemidef M δ F,hm,fun n => ?_,
    posteriorCov_norm_consistent (C := C) (V := V) hc⟩
  simp_rw [Matrix.norm_def]
  have hx : Measurable (fun ω i j => (C n ω - V) i j) :=
    Measurable.of_eval fun i => Measurable.of_eval fun j => ((hc i j).meas n).sub_const _
  exact hx.norm

end ParticleReview
