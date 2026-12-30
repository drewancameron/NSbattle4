module

public import ParticleGrowingPriorMass
public import ParticleGrowingPriorPhysical
public import ParticleGrowingSample

/-! # Growing independent pools and pools retaining a finite coordinate

The reference uses an exact strict redraw on the same section as the
pool. A carried tie uniform is part of a point and is refreshed with it.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing

variable {X : Type} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {z L : X → ℝ} {q : ℝ} {moments : Bool} {m : ℕ → ℕ}

/-- An extra factor of the population suffices at either moment setting.
Only the eventual lower bound on the number of proposals matters. -/
theorem Fast.of_eventually_pow_le (h : ∀ᶠ n in atTop, (n+2)^(moments.toNat+2) ≤ m n) :
    Fast moments m := by
  have ht : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun n => by unfold population; positivity)
    ?_ (ht.const_div_atTop 1)
  filter_upwards [h] with n hn
  have hN : 0 < population n := by unfold population; positivity
  have hm : population n ^ (moments.toNat+2) ≤ (m n : ℝ) := by
    unfold population
    exact_mod_cast hn
  rw [div_le_div_iff₀ (by positivity) hN,one_mul,← pow_succ]
  exact hm.trans (le_add_of_nonneg_right zero_le_one)

theorem Fast.quadratic : Fast false (fun n => (n+2)^2) :=
  Fast.of_eventually_pow_le (Eventually.of_forall fun _ => le_rfl)

theorem Fast.cubic : Fast true (fun n => (n+2)^3) :=
  Fast.of_eventually_pow_le (Eventually.of_forall fun _ => le_rfl)

/-- One fixed exact sampler and the actual array of independent pools. -/
def Full (moments : Bool) (m : ℕ → ℕ) (π : Measure X) [IsProbabilityMeasure π]
    (z L : X → ℝ) (q : ℝ) : Prop :=
  ∃ J : ℝ → X → ℝ → X, Measurable (fun t : ℝ × X × ℝ => J t.1 t.2.1 t.2.2) ∧
    (∀ a x, unitDraw.map (J a x) = Slice.exact π z a x) ∧
    Slice.Laws π unitDraw z L J q ∧
    Comparison moments π unitDraw (fun n => Pool.blockLaw π (m n)) z L J
      (fun n => Pool.sample (m n) z (fun _ => id))

variable [StandardBorelSpace X]

theorem of_full (hm : Fast moments m) (hz : Measurable z) (hu : π.map z = unitDraw)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (h : Slice.Full π z L q) :
    Full moments m π z L q := by
  obtain ⟨J,hJ,he,hj⟩ := h
  refine ⟨J,hJ,he,hj,?_⟩
  refine compare_sample (R := Kernel.const X π) (g := fun _ => id) hz hL h0
    hj.toInference hJ measurable_snd (fun _ => Measure.map_id) he hm ?_
  intro c hc hc1
  exact ⟨c,hc,fun _ => (full_mass hz hu hc hc1).ge⟩

theorem ranked (hm : Fast moments m) (hz : Measurable z) (hu : π.map z = unitDraw)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hq : 0 < q) (hq1 : q ≤ 1) (hs : ∀ᵐ x ∂π, 0 < L x ↔ z x < q) :
    Full moments m π z L q :=
  of_full hm hz hu hL h0 (Slice.ranked hz hu hL h0 hb hq hq1 hs)

theorem atomless (π : Measure X) [IsProbabilityMeasure π] (hm : Fast moments m)
    (hL : Measurable L) [NullSingletonClass (π.map L)] (h0 : ∀ x, 0 ≤ L x)
    (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B) :
    Full moments m π (RandomRank.scoreRank π L) L 1 :=
  of_full hm (RandomRank.measurable_scoreRank π hL) (RandomRank.scoreRank_preserving π hL).map_eq
    hL h0 (Slice.atomless π hL h0 hb)

theorem score (π : Measure X) [IsProbabilityMeasure π] (hm : Fast moments m)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (ha : 0 < (π {x | 0 < L x}).toReal) :
    Full moments m (π.prod unitDraw) (RandomRank.rank π L) (L ∘ Prod.fst)
      (π {x | 0 < L x}).toReal :=
  of_full hm (RandomRank.measurable_rank π hL) (RandomRank.map_rank π hL)
    (hL.comp measurable_fst) (fun _ => h0 _) (Slice.score π hL h0 hb ha)

/-- The finite retained flag can have a different conditional rank law
in every section. Positivity is required only at each positive cut. -/
theorem retained {r : ℕ} (ν : Measure (Fin r)) (π : Measure X)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure π]
    {w A : Fin r × X → ℝ} (hm : Fast moments m) (hν : ∀ i, ν {i} ≠ 0)
    (hw : Measurable w) (hu : (ν.prod π).map w = unitDraw)
    (hp : ∀ i b, 0 < b → 0 < Slice.cdf π (fun y => w (i,y)) b)
    (hL : Measurable A) (h0 : ∀ x, 0 ≤ A x) (hb : ∃ B : ℝ, ∀ x, |A x| ≤ B)
    (hq : 0 < q) (hq1 : q ≤ 1) (hs : ∀ᵐ x ∂ν.prod π, 0 < A x ↔ w x < q) :
    ∃ J : ℝ → Fin r × X → ℝ → Fin r × X,
      Measurable (fun t : ℝ × (Fin r × X) × ℝ => J t.1 t.2.1 t.2.2) ∧
      (∀ a x u, (J a x u).1 = x.1) ∧
      (∀ a x, unitDraw.map (J a x) = Slice.exact (Menu.redrawSnd π x) w a x) ∧
      Slice.Inference (ν.prod π) unitDraw w J A ∧
      Comparison moments (ν.prod π) unitDraw (fun n => Pool.blockLaw π (m n)) w A J
        (fun n => Pool.sample (m n) w Pool.replace) := by
  obtain ⟨J,hJ,hold,hd,hj⟩ := Slice.retained ν π hν hw hu hp hL h0 hb hq hq1 hs
  have he := fun a x => (hd a x).trans (exact_retained π hw a x)
  let := nonempty_of_isProbabilityMeasure ν
  exact ⟨J,hJ,hold,he,hj,compare_sample (R := Menu.redrawSnd π) (g := Pool.replace)
    hw hL h0 hj hJ (measurable_fst.fst.prodMk measurable_snd) (Pool.replace_law π)
    he hm (fun c hc _ => retained_floor hw hp c hc)⟩

end ParticleReview.Growing

namespace ParticleReview

theorem TwinPeaks.growing {moments : Bool} {m : ℕ → ℕ} (hm : Growing.Fast moments m) :
    Growing.Full moments m unitDraw (RandomRank.scoreRank unitDraw TwinPeaks.score)
      TwinPeaks.score 1 :=
  Growing.atomless unitDraw hm TwinPeaks.measurable_score (fun x => (TwinPeaks.score_pos x).le)
    TwinPeaks.score_bound

namespace Slice.Example

/-- At cut 1/2 the two sections have masses 3/4 and 1/4. -/
theorem growing {moments : Bool} {m : ℕ → ℕ} (hm : Growing.Fast moments m) :
    ∃ J : ℝ → Fin 2 × ℝ → ℝ → Fin 2 × ℝ,
      (∀ a x u, (J a x u).1 = x.1) ∧
      (∀ a x, unitDraw.map (J a x) = Slice.exact (Menu.redrawSnd unitDraw x) z a x) ∧
      Growing.Comparison moments (ν.prod unitDraw) unitDraw
        (fun n => Pool.blockLaw unitDraw (m n)) z score J
        (fun n => Pool.sample (m n) z Pool.replace) := by
  obtain ⟨J,_,hold,he,_,h⟩ := Growing.retained ν unitDraw (A := score) hm full
    measurable_z uniform positive
    (Measurable.ite (measurableSet_lt measurable_z measurable_const)
      measurable_const measurable_const)
    (fun x => by unfold score; split <;> norm_num)
    ⟨1, fun x => by unfold score; split <;> norm_num⟩
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    (ae_of_all _ fun x => by unfold score; split <;> simp_all)
  exact ⟨J,hold,he,h⟩

end Slice.Example
end ParticleReview
