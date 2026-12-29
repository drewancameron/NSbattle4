module

public import ParticleLatePositivePosterior
import ParticleConullShrinkingLive

/-! # Characterization of zero limiting variance

Use the identity presentation to place every label of the actual row
in a prescribed prior-conull set. A prior-constant mark then has exact
completed totals almost surely, at all events at once. The fixed-time
second moments identify the corresponding zero population variances.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling NestedSampling.EvidenceBounds
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    {f : Point d → ℝ} {V a H : ℝ}

/-- Prior null sets are avoided at every live position, simultaneously
over the infinite run. -/
theorem live_prior_ae (hrev : S.Reversible) {p : Point d → Prop}
    (hp : ∀ᵐ x ∂M.prior, p x) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ k i, p (S.live n ω k i) := by
  let P : Conull.Presentation S (Point d) :=
    ⟨id,measurable_id,M.mass,M.measurable_mass,ae_of_all _ fun _ => rfl,
      S.draw,S.measurable_draw,fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl⟩
  have hp' : ∀ᵐ x ∂P.prior, p x := by simpa [P,Conull.Presentation.prior] using hp
  have h := (P.measurePreserving_inputs n).quasiMeasurePreserving.ae
    (P.targetLive_prior_ae hrev hp' n)
  filter_upwards [h,P.targetLive_inputs_ae hrev n] with ω hω he
  intro k i
  have hh := hω k i
  rw [he.1] at hh
  exact hh

theorem gridTotal_ae_const (hrev : S.Reversible)
    (ha : f =ᵐ[M.prior] fun _ => a) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ k, gridTotal S f n ω k = a := by
  filter_upwards [live_prior_ae S hrev (p := fun x => f x = a) ha n] with ω hω
  intro k
  have hd (j) : f (S.deleted n ω j) = a := hω _ _
  have hn : (n:ℝ)+2 ≠ 0 := by positivity
  have hm : S.liveMean n ω k f = a := by
    simp [RefreshSchedule.liveMean,hω,Label,hn]
  simp only [gridTotal,hd,hm,← Finset.sum_mul,sum_eventWeight]
  ring

theorem scheduledTotalVariance_eq_zero (hrev : S.Reversible) (hf : BB f)
    (ha : f =ᵐ[M.prior] fun _ => a) (hH : 0 ≤ H) :
    scheduledTotalVariance S H f = 0 := by
  let q : Report d H := .total ⟨H,hH,le_rfl⟩ f hf.meas hf.bound
  have hm : (∫ x, f x ∂M.prior) = a := by rw [integral_congr_ae ha]; simp
  refine tendsto_nhds_unique (reportValue_second_moment S hrev q q) ?_
  apply tendsto_const_nhds.congr
  intro n
  symm
  apply integral_eq_zero_of_ae
  filter_upwards [gridTotal_ae_const S hrev ha n] with ω hω
  have he : reportValue S q n ω = 0 := by
    change Real.sqrt (population n) * (gridTotal S f n ω (completed n H) - ∫ x, f x ∂M.prior) = 0
    rw [hω,hm,sub_self,mul_zero]
  simp [he]

theorem lateMarkedVariance_pos_iff (hrev : S.Reversible) (hf : BB f)
    (hv : Tendsto (fun l : ℕ => scheduledTotalVariance S l f) atTop (𝓝 V)) :
    0 < V ↔ ¬ ∃ a : ℝ, f =ᵐ[M.prior] fun _ => a := by
  refine ⟨?_,fun hn => lateMarkedVariance_pos S hrev hf hn hv⟩
  rintro h ⟨a,ha⟩
  have he : V = 0 := tendsto_nhds_unique hv (tendsto_const_nhds.congr fun l =>
    (scheduledTotalVariance_eq_zero S hrev hf ha (Nat.cast_nonneg l)).symm)
  exact h.ne' he

theorem lateMarkedVariance_zero_iff (hrev : S.Reversible) (hf : BB f)
    (hv : Tendsto (fun l : ℕ => scheduledTotalVariance S l f) atTop (𝓝 V)) :
    V = 0 ↔ ∃ a : ℝ, f =ᵐ[M.prior] fun _ => a := by
  constructor
  · intro hz
    by_contra hn
    exact (lateMarkedVariance_pos S hrev hf hn hv).ne' hz
  · rintro ⟨a,ha⟩
    exact tendsto_nhds_unique hv (tendsto_const_nhds.congr fun l =>
      (scheduledTotalVariance_eq_zero S hrev hf ha (Nat.cast_nonneg l)).symm)

variable (M)

theorem latePosteriorVariance_pos_iff (hf : BB f)
    (hv : Tendsto (fun l : ℕ => scheduledTotalVariance (.gaussian M) l
      (posteriorInfluence M f)) atTop (𝓝 V)) :
    0 < V ↔ ¬ ∃ a : ℝ, f =ᵐ[M.prior] fun _ => a := by
  refine ⟨?_,fun hn => latePosteriorVariance_pos M hf hn hv⟩
  rintro h ⟨a,ha⟩
  have hZ : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hm : posteriorMean M f = a := by
    have he := integral_congr_ae ((Filter.EventuallyEq.refl (ae M.prior) M.likelihood).mul ha)
    simp only [Pi.mul_apply] at he
    unfold posteriorMean
    rw [he,integral_mul_const]
    exact mul_div_cancel_left₀ a hZ.ne'
  apply (lateMarkedVariance_pos_iff (.gaussian M) (RefreshSchedule.gaussian_reversible M)
    (posteriorInfluence_bb M hf.meas hf.bound.choose_spec) hv).mp h
  refine ⟨0,?_⟩
  filter_upwards [ha] with x hx
  simp only [posteriorInfluence,hx,hm,sub_self,mul_zero,zero_div]

end ParticleReview.Shrinking
