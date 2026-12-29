module

public import ParticleAdaptivePhysical

/-! # Measurability and pointwise control of physical suprema

For fixed cutoff, each expression is continuous in time and in the unit cut.
The physical cutoff takes finitely many values, even on exceptional runs. Thus
no continuity of log at zero or deterministic lower bound is needed. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M) (h : CutoffKind) (n : ℕ) {H : ℝ}

private theorem physical_sup (hH : 0 ≤ H) (F : ℝ → ℝ × ℝ → ℝ)
    (hc : ∀ q, Continuous (F q))
    (hm : ∀ t, Measurable (fun ω => F (S.cutoffAt h n ω t) (t,S.unitCutValue n ω t))) :
    let Y := fun ω t => F (S.cutoffAt h n ω t) (t,S.unitCutValue n ω t)
    Measurable (supError H Y) ∧ ∀ ω, ∀ t ∈ Icc 0 H, |Y ω t| ≤ supError H Y ω := by
  intro Y
  let A := fun _ : Fin 1 => RecordCutTest.unitCut d
  obtain ⟨B,hB⟩ := S.recordCut_raw_bound A n H 0
  have hb (ω) : ∃ D : ℝ, ∀ t ∈ Icc 0 H, |Y ω t| ≤ D := by
    let q (j : Fin (completed n H + 1)) := match h with
      | .current => S.currentMass n ω j
      | .revealed => S.revealedMass n ω j
    have hK : IsCompact (Icc 0 H ×ˢ Icc (-B) B) := isCompact_Icc.prod isCompact_Icc
    choose D hD using fun j => hK.exists_bound_of_continuousOn (hc (q j)).continuousOn
    obtain ⟨L,hL⟩ := (finite_range D).bddAbove
    refine ⟨L,fun t ht => ?_⟩
    have hj : completed n t ≤ completed n H :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 (by unfold population; positivity))
    let j : Fin (completed n H + 1) := ⟨_, Nat.lt_succ_of_le hj⟩
    have he : S.cutoffAt h n ω t = q j := by cases h <;> rfl
    have hu : |S.unitCutValue n ω t| ≤ B := hB ω ⟨t,ht⟩
    dsimp only [Y]
    rw [he, ← Real.norm_eq_abs]
    exact (hD j _ ⟨ht,abs_le.mp hu⟩).trans (hL (mem_range_self j))
  constructor
  · refine measurable_supError_of_right hH (fun t _ => hm t) ?_ hb
    intro ω t ht
    have hu : ContinuousWithinAt (S.unitCutValue n ω) (Ici t) t :=
      S.continuousWithinAt_recordCutValue A n ω 0 t ht.1
    have ht' := (hc (S.cutoffAt h n ω t)).continuousAt.comp_continuousWithinAt
      (continuousWithinAt_id.prodMk hu)
    exact ht'.tendsto.congr' ((S.eventually_cutoffAt_eq_right h n ω t).mono fun s hs =>
      congrArg (fun q => F q (s,S.unitCutValue n ω s)) hs.symm)
  · intro ω t ht
    obtain ⟨D,hD⟩ := hb ω
    exact le_ciSup (f := fun u : ClockInterval H => |Y ω u|)
      ⟨D,forall_mem_range.mpr fun u => hD _ u.2⟩ ⟨t, ht⟩

theorem scaledMass_sup (hH : 0 ≤ H) :
    Measurable (supError H (S.scaledMass h n)) ∧
      ∀ ω, ∀ t ∈ Icc 0 H, |S.scaledMass h n ω t| ≤ supError H (S.scaledMass h n) ω :=
  S.physical_sup h n hH (fun q z => sqrt (population n) * (q - r z.1))
    (by unfold r; fun_prop) (S.measurable_scaledMass h n)

theorem scaledLogClock_sup (hH : 0 ≤ H) :
    Measurable (supError H (S.scaledLogClock h n)) ∧
      ∀ ω, ∀ t ∈ Icc 0 H, |S.scaledLogClock h n ω t| ≤ supError H (S.scaledLogClock h n) ω :=
  S.physical_sup h n hH (fun q z => sqrt (population n) * (-log q - z.1))
    (by fun_prop) (S.measurable_scaledLogClock h n)

theorem massResidual_sup (hH : 0 ≤ H) :
    Measurable (supError H (S.massResidual h n)) ∧
      ∀ ω, ∀ t ∈ Icc 0 H, |S.massResidual h n ω t| ≤ supError H (S.massResidual h n) ω :=
  S.physical_sup h n hH (fun q z => sqrt (population n) * (q - r z.1) + r z.1 * z.2)
    (by unfold r; fun_prop) (fun t => (S.measurable_scaledMass h n t).add
      ((S.measurable_unitCutValue n t).const_mul (r t)))

theorem clockResidual_sup (hH : 0 ≤ H) :
    Measurable (supError H (S.clockResidual h n)) ∧
      ∀ ω, ∀ t ∈ Icc 0 H, |S.clockResidual h n ω t| ≤ supError H (S.clockResidual h n) ω :=
  S.physical_sup h n hH (fun q z => sqrt (population n) * (-log q - z.1) - z.2)
    (by fun_prop) (fun t => (S.measurable_scaledLogClock h n t).sub (S.measurable_unitCutValue n t))

theorem logTaylorError_sup (hH : 0 ≤ H) :
    Measurable (supError H (S.logTaylorError h n)) ∧
      ∀ ω, ∀ t ∈ Icc 0 H, |S.logTaylorError h n ω t| ≤ supError H (S.logTaylorError h n) ω :=
  S.physical_sup h n hH (fun q z => sqrt (population n) * (-log q - z.1) +
      sqrt (population n) * (q - r z.1) / r z.1)
    (by unfold r; fun_prop (disch := intro z; exact (exp_pos _).ne'))
    (fun t => (S.measurable_scaledLogClock h n t).add ((S.measurable_scaledMass h n t).div_const (r t)))

end ParticleReview.AdaptiveRule
