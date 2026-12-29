module

public import SpatialEnvelope
import all KernelInvariance

/-! # Accepted proposal mass and improvements from a live seed

The kernel uses the actual prior density ratio of the Gaussian row.
Cutoff one in mass coordinates imposes no restriction on physical
proposals. The sets H count how many strict improvements can be made
with a specified lower bound on the mass of each step.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {A B C : Set (Point d)}

/-- Accepted proposal mass of A, before imposing any deletion level. -/
def timeTravelAccept (x : Point d) (A : Set (Point d)) : ℝ :=
  ∫ g, A.indicator (massAcceptance M 1 x) (x+g) ∂M.proposal

theorem measurable_timeTravelAccept {Ω : Type*} [MeasurableSpace Ω] {X : Ω → Point d}
    {U : Ω → Set (Point d)} (hx : Measurable X)
    (hU : MeasurableSet {p : Ω × Point d | p.2 ∈ U p.1}) :
    Measurable (fun ω => timeTravelAccept M (X ω) (U ω)) := by
  have hX : Measurable (fun p : Ω × Point d => X p.1) := hx.comp measurable_fst
  have hY := hX.add (measurable_snd (α := Ω) (β := Point d))
  have hm : MeasurableSet {p : Ω × Point d | X p.1 + p.2 ∈ U p.1} :=
    hU.preimage (measurable_fst.prodMk hY)
  have h : Measurable (fun p : Ω × Point d =>
      (U p.1).indicator (massAcceptance M 1 (X p.1)) (X p.1+p.2)) := by
    simp only [indicator]
    exact Measurable.ite hm (measurable_massAcceptance M 1 hX hY) measurable_const
  exact (h.stronglyMeasurable.integral_prod_right' (ν := M.proposal)).measurable

theorem integrable_timeTravelAccept (x : Point d) (hA : MeasurableSet A) :
    Integrable (fun g => A.indicator (massAcceptance M 1 x) (x+g)) M.proposal := by
  have hm : Measurable (massAcceptance M 1 x) :=
    measurable_massAcceptance M 1 measurable_const measurable_id
  refine Integrable.of_bound ((hm.indicator hA).comp
    (measurable_const_add x)).aestronglyMeasurable 1 (ae_of_all _ fun g => ?_)
  change ‖A.indicator (massAcceptance M 1 x) (x+g)‖ ≤ 1
  by_cases h : x+g ∈ A
  · rw [indicator_of_mem h,Real.norm_eq_abs,abs_of_nonneg (massAcceptance_mem_Icc ..).1]
    exact (massAcceptance_mem_Icc ..).2
  simp [h]

theorem timeTravelAccept_nonneg (x : Point d) (A : Set (Point d)) :
    0 ≤ timeTravelAccept M x A :=
  integral_nonneg fun _ => indicator_nonneg (fun _ _ => (massAcceptance_mem_Icc ..).1) _

theorem timeTravelAccept_le_proposal (x : Point d) (hA : MeasurableSet A) :
    timeTravelAccept M x A ≤ M.proposal.real {g | x+g ∈ A} := by
  have hm : MeasurableSet {g | x+g ∈ A} := hA.preimage (measurable_const_add x)
  rw [← integral_indicator_one hm]
  refine integral_mono (integrable_timeTravelAccept M x hA)
    ((integrable_const _).indicator hm) ?_
  intro g
  dsimp only
  by_cases h : x+g ∈ A
  · rw [indicator_of_mem h,indicator_of_mem (show g ∈ {g | x+g ∈ A} from h)]
    exact (massAcceptance_mem_Icc ..).2
  rw [indicator_of_notMem h,indicator_of_notMem (show g ∉ {g | x+g ∈ A} from h)]

theorem timeTravelAccept_le_volume (x : Point d) (hA : MeasurableSet A) (hf : volume A ≠ ⊤) :
    timeTravelAccept M x A ≤ (M.toSamplerData.proposalDensityBound:ℝ) * volume.real A := by
  let f := A.indicator (fun _ => (1:ℝ))
  have hi : Integrable f volume := (integrable_indicator_iff hA).mpr (integrableOn_const hf)
  have h := M.toSamplerData.integral_translated_proposal_le
    (measurable_const.indicator hA) (indicator_nonneg (fun _ _ => zero_le_one)) hi x
  rw [← integral_indicator_one (μ := volume) hA]
  refine le_trans ?_ h
  have hm : MeasurableSet {g | x+g ∈ A} := hA.preimage (measurable_const_add x)
  refine (timeTravelAccept_le_proposal M x hA).trans_eq ?_
  rw [← integral_indicator_one hm]
  apply integral_congr_ae
  filter_upwards with g
  by_cases hg : x+g ∈ A <;> simp [indicator,hg]

theorem timeTravelAccept_cover (x : Point d) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hC : MeasurableSet C) (hs : A ⊆ B ∪ C) :
    timeTravelAccept M x A ≤ timeTravelAccept M x B + timeTravelAccept M x C := by
  unfold timeTravelAccept
  have hi := integrable_timeTravelAccept M x hB
  have hj := integrable_timeTravelAccept M x hC
  rw [← integral_add hi hj]
  refine integral_mono (integrable_timeTravelAccept M x hA) (hi.add hj) ?_
  intro g
  dsimp only
  have hn (S : Set (Point d)) : 0 ≤ S.indicator (massAcceptance M 1 x) (x+g) :=
    indicator_nonneg (fun _ _ => (massAcceptance_mem_Icc ..).1) _
  by_cases h : x+g ∈ A
  · rw [indicator_of_mem h]
    rcases hs h with hb|hc
    · rw [indicator_of_mem hb]
      exact le_add_of_nonneg_right (hn C)
    rw [indicator_of_mem hc]
    exact le_add_of_nonneg_left (hn B)
  rw [indicator_of_notMem h]
  exact add_nonneg (hn B) (hn C)

/-- At a point of H (j+1) a strict move into H j has accepted mass
at least α. The walker can then take j further improving steps. -/
def timeTravelH (α : ℝ) : ℕ → Set (Point d)
  | 0 => univ
  | j+1 => {x | α ≤ timeTravelAccept M x
      {y | M.likelihood x < M.likelihood y ∧ y ∈ timeTravelH α j}}

theorem measurableSet_timeTravelH (α : ℝ) (j : ℕ) : MeasurableSet (timeTravelH M α j) := by
  have hL : Measurable M.likelihood := M.toSamplerData.likelihood_measurable
  induction j with
  | zero => exact MeasurableSet.univ
  | succ j ih =>
    have h : Measurable (fun x => timeTravelAccept M x
        {y | M.likelihood x < M.likelihood y ∧ y ∈ timeTravelH M α j}) :=
      measurable_timeTravelAccept M (X := id) (U := fun x =>
        {y | M.likelihood x < M.likelihood y ∧ y ∈ timeTravelH M α j}) measurable_id
        ((measurableSet_lt (hL.comp measurable_fst) (hL.comp measurable_snd)).inter
          (ih.preimage measurable_snd))
    exact measurableSet_le measurable_const h

theorem timeTravelH_step {x : Point d} {α : ℝ} {j : ℕ} (hx : x ∈ timeTravelH M α (j+1)) :
    α ≤ timeTravelAccept M x {y | M.likelihood x < M.likelihood y ∧ y ∈ timeTravelH M α j} := hx

end ParticleReview.Shrinking
