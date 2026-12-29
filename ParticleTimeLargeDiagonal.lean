module

public import ParticleTimeClosureDefs
import Mathlib.Data.Nat.Find
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Diagonal passage from positive to diverging mesh mass

A fixed mass gives a limit along rows. Suppose that along every diverging
sequence of masses with shrinking tolerance the same row statistic has
a common limit. Then the fixed-mass limits approach this common value.
The construction uses the original row numbers throughout.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Set Topology

namespace ParticleReview.Shrinking.TimeClosure

/-- If there are arbitrarily late bad masses, on each row use the largest
index up to the row number with a bad row statistic and small tolerance.
Every fixed bad mass qualifies eventually, so these indices diverge. -/
theorem large_mass_diagonal {B : Type*} [TopologicalSpace B] [RegularSpace B]
    {Z : ℝ} (hZ : 0 < Z) (F : ℕ → Ioi (0:ℝ) → B) (f : Ioi (0:ℝ) → B) (L : B)
    (hfix : ∀ w, Tendsto (fun n => F n w) atTop (𝓝 (f w)))
    (hdiv : ∀ v : ℕ → Ioi (0:ℝ), Tendsto (fun n => (v n).val) atTop atTop →
      Tendsto (fun n => (v n).val / Z / population n) atTop (𝓝 0) →
      Tendsto (fun n => F n (v n)) atTop (𝓝 L))
    (u : ℕ → Ioi (0:ℝ)) (hu : Tendsto (fun k => (u k).val) atTop atTop) :
    Tendsto (fun k => f (u k)) atTop (𝓝 L) := by
  classical
  intro U hU
  change ∀ᶠ k in atTop, f (u k) ∈ U
  obtain ⟨V,hV,hc,hsub⟩ := exists_mem_nhds_isClosed_subset hU
  by_contra hbad
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hn (n : ℕ) : 0 < population n := by unfold population; positivity
  let P (n k : ℕ) := F n (u k) ∉ V ∧ (u k).val / Z / population n < 1 / population k
  have hP (m : ℕ) : ∃ k, m ≤ k ∧ ∀ᶠ n in atTop, P n k := by
    obtain ⟨k,hk,hf⟩ := frequently_atTop.mp (not_eventually.mp hbad) m
    have hv : f (u k) ∈ Vᶜ := fun h => hf (hsub h)
    exact ⟨k,hk,((hfix (u k)).eventually_mem (hc.isOpen_compl.mem_nhds hv)).and
      ((hN.const_div_atTop ((u k).val / Z)).eventually_lt_const (one_div_pos.mpr (hn k)))⟩
  let j (n : ℕ) := Nat.findGreatest (P n) n
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    obtain ⟨k,hk,hq⟩ := hP m
    filter_upwards [eventually_ge_atTop k,hq] with n hn' hp
    exact hk.trans (Nat.le_findGreatest hn' hp)
  have hq : ∀ᶠ n in atTop, P n (j n) := by
    obtain ⟨k,_,hk⟩ := hP 0
    filter_upwards [eventually_ge_atTop k,hk] with n hn' hp
    exact Nat.findGreatest_spec hn' hp
  have hd : Tendsto (fun n => (u (j n)).val / Z / population n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      ((hN.const_div_atTop 1).comp hj)
      (Eventually.of_forall fun n => (div_pos (div_pos (u (j n)).property hZ) (hn n)).le)
      (hq.mono fun _ h => h.2.le)
  obtain ⟨_,hh,hv⟩ := (hq.and ((hdiv (u ∘ j) (hu.comp hj) hd).eventually_mem hV)).exists
  exact hh.1 hv

/-- A single frequency, mean and variance can be compared on the same rows. -/
def largeTest {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (s : ℝ) :
    ℂ × ℝ × ℝ :=
  (charFun (P.map X) s, ∫ ω, X ω ∂P, variance X P)

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {X : ∀ n, Ω n → ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q]

theorem largeTest_tendsto (hw : TendstoInDistribution X atTop id P Q)
    (hm : TimeMoments P X Q id) (s : ℝ) :
    Tendsto (fun n => largeTest (P n) (X n) s) atTop (𝓝 (largeTest Q id s)) :=
  (hw.tendsto_charFun s).prodMk_nhds (hm.2.2.1.prodMk_nhds hm.2.2.2.2)

/-- Scale before the fixed-mass limit. Here the scale may depend on
the mass and is constant as the population increases. -/
theorem largeTest_const_mul (hw : TendstoInDistribution X atTop id P Q)
    (hm : TimeMoments P X Q id) (a s : ℝ) :
    Tendsto (fun n => largeTest (P n) (fun ω => a * X n ω) s)
      atTop (𝓝 (largeTest Q (fun y => a * id y) s)) := by
  have hc := (hw.continuous_comp (continuous_const.mul continuous_id' :
    Continuous (fun x : ℝ => a * x))).tendsto_charFun s
  simp only [largeTest,integral_const_mul,variance_const_mul]
  exact hc.prodMk_nhds ((hm.2.2.1.const_mul a).prodMk_nhds (hm.2.2.2.2.const_mul (a^2)))

end ParticleReview.Shrinking.TimeClosure
