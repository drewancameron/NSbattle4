module

public import ParticleAdaptivePhysicalPath
public import ParticleAdaptiveRawTransfer

/-! # Transfer of the joint physical path law

On the complement of one exceptional event the full paths coincide,
including the terminal observation. Each polygon uses endpoints in the
same closed interval, even on the last partial cell. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d a : ℕ} {M : Model d} {H : ℝ}

/-- Equal observations through H give equal polygons on the whole interval. -/
private theorem polygon_eq_of_eqOn {N : ℕ} (hN : 0 < N) {w v : ℝ → Fin a → ℝ}
    (h : ∀ t ∈ Icc 0 H, w t = v t) (t : ClockInterval H) :
    polygon H N w t = polygon H N v t := by
  by_cases ht : H = 0 ∨ (t : ℝ) = H
  · simpa only [polygon,ite_eq_left ht] using h t t.2
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  let k := ⌊(N:ℝ) * t⌋₊
  have hl : (k:ℝ) / N ∈ Icc 0 H := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) hp.le,le_trans ?_ t.2.2⟩
    rw [div_le_iff₀ hp,mul_comm]
    exact Nat.floor_le (mul_nonneg hp.le t.2.1)
  have hr : min H (((k:ℝ)+1)/N) ∈ Icc 0 H :=
    ⟨le_min (t.2.1.trans t.2.2) (by positivity),min_le_left _ _⟩
  simp only [polygon,ite_eq_right ht,h _ hl,h _ hr,k]

private theorem dPath_eq_of_val {p q : DPath H (Fin a)} (h : ∀ t, p.val t = q.val t) : p = q := by
  cases p
  cases q
  exact DPath.mk.injEq .. |>.mpr (funext h)

/-- The physical vector converges in J₁ and its polygon converges in the
uniform topology. These are weak limits on the same continuous law. -/
structure PhysicalPathWeak (Y : AdaptiveRule M) (F : Fin a → PhysicalTest d)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a))) : Prop where
  raw : J1Weak H (runLaw M.toSamplerData) Q.toMeasure (Y.physicalValue F) pathValue
  uniform : UniformWeak H (runLaw M.toSamplerData) Q.toMeasure (Y.physicalPolygon F H) pathValue

/-- Preserve both weak limits by agreement with the reference rule on a
single event for every time. Use the measurable paths of the new rule on
all outcomes, including the exceptional ones. -/
theorem physicalPathWeak_of_agreement (Y : AdaptiveRule M) (hH : 0 ≤ H)
    {X : AdaptiveRule M} {F : Fin a → PhysicalTest d}
    {Q : ProbabilityMeasure (LimitPaths H (Fin a))} {c C κ : ℝ}
    (h : X.PhysicalPathCLT c C κ F Q)
    {B : ∀ n, Set (Noise M.toSamplerData n)} (hm : ∀ n, MeasurableSet (B n))
    (ht : Tendsto (fun n => (runLaw M.toSamplerData n).real (B n)) atTop (𝓝 0))
    (he : ∀ n ω, ω ∉ B n → ∀ t ∈ Icc 0 H, Y.physicalValue F n ω t = X.physicalValue F n ω t) :
    Y.PhysicalPathWeak F Q := by
  constructor
  · obtain ⟨W,V,hW,hV,_,_,hw⟩ := h.raw
    refine ⟨Y.physicalRawPath F hH,V,fun _ => ae_of_all _ fun _ _ => rfl,
      hV,inferInstance,inferInstance,?_⟩
    apply tendstoInDistribution_of_agreement hw (Y.measurable_physicalRawPath F hH) hm ht
    intro n
    filter_upwards [hW n] with ω hω
    intro hb
    exact dPath_eq_of_val fun t => (he n ω hb t t.2).trans (hω t).symm
  · obtain ⟨W,V,hW,hV,_,_,hw⟩ := h.uniform
    refine ⟨Y.physicalPolygonPath F H,V,fun _ => ae_of_all _ fun _ _ => rfl,
      hV,inferInstance,inferInstance,?_⟩
    apply tendstoInDistribution_of_agreement hw (Y.measurable_physicalPolygonPath F H) hm ht
    intro n
    filter_upwards [hW n] with ω hω
    intro hb
    exact ContinuousMap.ext fun t =>
      (polygon_eq_of_eqOn (by omega : 0 < n+2) (he n ω hb) t).trans (hω t).symm

end ParticleReview.AdaptiveRule
