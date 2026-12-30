module

public import ParticleSharedDrift
public import ParticleSharedDriftSection
public import ParticleSharedDriftClosed

/-! # Fixed-row stopping through a shared random auxiliary

A sampler whose bounded tests follow a transition with the drift property
reaches a positive deletion almost surely on every row. The only
quantitative input is a lower bound q on the positive-score section mass
averaged over the auxiliary draw given the seed. No section of any cut
needs a positive lower bound, and a null section keeps the seed.

Before the first positive deletion the victim has score zero, so a set of
positive scores lying strictly inside every such cut gives the drift.
After it nothing more is needed than closure of the invariant set. Three
versions follow. The first uses an invariant set and a positive set chosen by
the caller. The second assumes a pointwise order between positive and
zero scores. The third assumes a threshold for the rank and the mass
bound almost surely under the prior, with one joint law for the seed and
its auxiliary draw.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Shared
open Pool Slice

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z L : X → ℝ} {F : ℝ → X → Ω → X} {T : ℝ → (X → ℝ) → X → ℝ} {r q c : ℝ}
    {S P G : Set X}

/-- Waiting bound and almost sure hits on an invariant set of full prior mass.
The sampler law is used for victims and seeds in the invariant set with the
seed weakly below the cut. The positive set lies strictly inside the cut
of every zero-score victim. -/
theorem Drift.reaches (hT : Drift D Q z T r) (hr : 0 < r) (hr1 : r ≤ 1)
    (hz : Measurable z) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hF : Measurable (fun s : ℝ × X × Ω => F s.1 s.2.1 s.2.2))
    (hS : MeasurableSet S) (hinit : ∀ᵐ x ∂π, x ∈ S) (hc : Closed D Q S)
    (hlaw : ∀ v x, v ∈ S → x ∈ S → z x ≤ z v → ∀ f : X → ℝ, Measurable f →
      (∀ y, |f y| ≤ 1) → (∫ ω, f (F (z v) x ω) ∂μ) = T (z v) f x)
    (hP : MeasurableSet P) (hPL : ∀ y ∈ P, 0 < L y)
    (hcut : ∀ v ∈ S, ¬0 < L v → ∀ y ∈ P, z y < z v)
    (hq : 0 < q) (hdom : ∀ x ∈ S, q ≤ ∫ w, (Q w).real P ∂D x) :
    Reaches π μ z L F (r * q) := by
  have hf (a : ℝ) (x : X) : Measurable (F a x) :=
    hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hq1 : q ≤ 1 := by
    obtain ⟨x,hx⟩ := hinit.exists
    refine (hdom x hx).trans ((le_abs_self _).trans (abs_expect_le (D x) fun w => ?_))
    rw [abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  refine Shared.reaches hz hL h0 hb hF hS hinit ?_ (mul_pos hr hq)
    ((mul_le_mul hr1 hq1 hq.le zero_le_one).trans_eq (one_mul 1)) ?_
  · intro v x hv hx hzx
    refine (ae_map_iff (hf _ _).aemeasurable hS).mpr ?_
    have h := hlaw v x hv hx hzx _ (measurable_const.indicator hS.compl) (abs_outside S)
    rw [hT.null hS (z v) hx (hc x hx)] at h
    change (∫ ω, (F (z v) x ⁻¹' Sᶜ).indicator (1 : Ω → ℝ) ω ∂μ) = 0 at h
    rw [integral_indicator_one (hf _ _ hS.compl)] at h
    rw [ae_iff,← measureReal_eq_zero_iff]
    exact h
  · intro v x hv hx hLv hzx
    rw [integral_map (hf _ _).aemeasurable (measurable_positive hL).aestronglyMeasurable,
      hlaw v x hv hx hzx _ (measurable_positive hL) (abs_positive L)]
    exact (mul_le_mul_of_nonneg_left (hdom x hx) hr.le).trans
      (hT.lower hL hP (z v) x fun y hy => ⟨hPL y hy,hcut v hv hLv y hy⟩)

/-- Pointwise order between positive and zero scores. Every seed has
averaged positive section mass at least q. No joint law is assumed. -/
theorem Drift.reaches_order (hT : Drift D Q z T r) (hr : 0 < r) (hr1 : r ≤ 1)
    (hz : Measurable z) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hF : Measurable (fun s : ℝ × X × Ω => F s.1 s.2.1 s.2.2))
    (hlaw : ∀ a x, z x ≤ a → ∀ f : X → ℝ, Measurable f →
      (∀ y, |f y| ≤ 1) → (∫ ω, f (F a x ω) ∂μ) = T a f x)
    (ho : ∀ y v, 0 < L y → ¬0 < L v → z y < z v)
    (hq : 0 < q) (hdom : ∀ x, q ≤ ∫ w, (Q w).real {y | 0 < L y} ∂D x) :
    Reaches π μ z L F (r * q) :=
  hT.reaches hr hr1 hz hL h0 hb hF MeasurableSet.univ (ae_of_all _ fun _ => mem_univ _)
    (closed_univ D Q) (fun v x _ _ hzx => hlaw (z v) x hzx)
    (measurableSet_lt measurable_const hL) (fun _ hy => hy)
    (fun v _ hv y hy => ho y v hy hv) hq (fun x _ => hdom x)

/-- Almost sure hypotheses under the prior. The positive scores are the
strict rank cut at c up to a null set, almost every seed has averaged
positive section mass at least q, and the sampler law is needed only on a
measurable set of full prior mass. -/
theorem Drift.reaches_ae {η : Measure W} [SFinite η]
    (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hT : Drift D Q z T r) (hr : 0 < r) (hr1 : r ≤ 1)
    (hz : Measurable z) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hF : Measurable (fun s : ℝ × X × Ω => F s.1 s.2.1 s.2.2))
    (hG : MeasurableSet G) (hπG : ∀ᵐ x ∂π, x ∈ G)
    (hlaw : ∀ v x, v ∈ G → x ∈ G → z x ≤ z v → ∀ f : X → ℝ, Measurable f →
      (∀ y, |f y| ≤ 1) → (∫ ω, f (F (z v) x ω) ∂μ) = T (z v) f x)
    (hc : ∀ᵐ x ∂π, 0 < L x ↔ z x < c)
    (hq : 0 < q) (hdom : ∀ᵐ x ∂π, q ≤ ∫ w, (Q w).real {y | 0 < L y} ∂D x) :
    Reaches π μ z L F (r * q) := by
  let P₀ : Set X := {y | 0 < L y}
  let P : Set X := {y | 0 < L y ∧ z y < c}
  have hP₀ : MeasurableSet P₀ := measurableSet_lt measurable_const hL
  have hP : MeasurableSet P := hP₀.inter (measurableSet_lt hz measurable_const)
  let A : Set X := (G ∩ {x | 0 < L x ↔ z x < c}) ∩ {x | q ≤ ∫ w, (Q w).real P₀ ∂D x}
  have hA : MeasurableSet A :=
    (hG.inter (hP₀.iff (measurableSet_lt hz measurable_const))).inter
      (measurableSet_le measurable_const
        ((Q.measurable_coe hP₀).ennreal_toReal.stronglyMeasurable.integral_kernel
          (κ := D)).measurable)
  have hπA : ∀ᵐ x ∂π, x ∈ A := by
    filter_upwards [hπG,hc,hdom] with x h₁ h₂ h₃
    exact ⟨⟨h₁,h₂⟩,h₃⟩
  obtain ⟨S,hS,hSA,hπS,hcl⟩ := exists_closed_of_joint h hA hπA
  refine hT.reaches hr hr1 hz hL h0 hb hF hS hπS hcl
    (fun v x hv hx => hlaw v x (hSA hv).1.1 (hSA hx).1.1) hP (fun _ hy => hy.1) ?_ hq ?_
  · intro v hv hLv y hy
    exact hy.2.trans_le (not_lt.mp fun hlt => hLv ((hSA hv).1.2.mpr hlt))
  · intro x hx
    refine (hSA hx).2.trans_eq (integral_congr_ae ?_)
    filter_upwards [hcl x hx] with w hw
    refine measureReal_congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hw] with y hy
    have hyS : y ∈ S := not_not.mp hy
    exact propext (show 0 < L y ↔ 0 < L y ∧ z y < c from
      ⟨fun hl => ⟨hl,(hSA hyS).1.2.mp hl⟩,fun hl => hl.1⟩)

end ParticleReview.Shared
