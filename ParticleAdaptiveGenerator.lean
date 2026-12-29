module

public import ParticleAdaptive
public import RefreshBackwardRegularity
import ShellChartGluing

/-! # Full strict-cut generator for the oracle covariance

G2T.31 uses the physical shell average of the input test. Each of the
T attempts at a fixed time uses the same covariance. The Borel argument
below integrates one attempt at a time so it also works for measurable
families without a common bound. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} (M : Model d)

theorem measurable_gaussianProduct_param {A : Type*} [MeasurableSpace A]
    {B : A → Matrix (Fin d) (Fin d) ℝ} (hB : Measurable B)
    {a : A → ℝ} (ha : Measurable a)
    {f : A → Point d → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : A × Point d =>
      refreshProduct M (gaussianSchedule M (B p.1)).moves (a p.1) (f p.1) p.2) := by
  let S z := gaussianSchedule M (B z)
  suffices h : ∀ (m : ℕ) (σ : Fin m → Fin M.T), Measurable (fun p : A × Point d =>
      refreshProduct M (List.ofFn fun i => (S p.1).kernel (σ i)) (a p.1) (f p.1) p.2) from
    h M.T id
  intro m
  induction m with
  | zero => intro σ; simpa [refreshProduct, Function.uncurry_def] using hf
  | succ m ih =>
    intro σ
    let g z := refreshProduct M (List.ofFn fun i : Fin m => (S z).kernel (σ i.succ))
      (a z) (f z)
    have hg : Measurable (Function.uncurry g) := ih (fun i => σ i.succ)
    have hstep : Measurable (fun p : (A × Point d) × Point d × ℝ =>
        (S p.1.1).step (σ 0) (a p.1.1) p.1.2 p.2) := by
      have hy : Measurable (fun p : (A × Point d) × Point d × ℝ =>
          gaussianDraw M (B p.1.1) p.1.2 p.2) :=
        measurable_gaussianDraw M (hB.comp measurable_fst.fst) measurable_fst.snd measurable_snd
      exact Measurable.ite (measurableSet_lt (M.measurable_mass.comp hy)
        (ha.comp measurable_fst.fst)) hy measurable_fst.snd
    have hi := (hg.comp (measurable_fst.fst.prodMk hstep)).stronglyMeasurable.integral_prod_right'
      (ν := M.toSamplerData.proposal.prod unitDraw)
    convert hi.measurable using 1
    funext p
    rw [List.ofFn_succ]
    exact ((S p.1).integral_step (σ 0) (a p.1) p.2 (g p.1) hg.of_uncurry_left).symm

variable (c C κ : ℝ)

/-- The prescribed oracle at time s acts before the unmodified surface
trace is subtracted. At time zero the whole generator is zero. -/
def oracleGenerator (s : ℝ) : (Point d → ℝ) → Point d → ℝ :=
  refreshBackwardGenerator M (gaussianSchedule M (oracleFit M c C κ s)).moves s

theorem oracleGenerator_properties (s : ℝ) (hs : 0 < s)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Measurable (oracleGenerator M c C κ s f) ∧
    ∀ x, |oracleGenerator M c C κ s f x| ≤ 2*B := by
  let S := gaussianSchedule M (oracleFit M c C κ s)
  have hr : r s ∈ Ioo (0:ℝ) 1 :=
    ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)⟩
  refine ⟨?_, abs_refreshBackwardGenerator_le M S.moves S.markov_moves s hb
    (abs_tau_le_of_unit M (surface_unit_of_model M _ hr) hb)⟩
  simp only [oracleGenerator,refreshBackwardGenerator,hs.ne',ite_false]
  exact Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
    ((measurable_refreshProduct M S.moves S.markov_moves (r s) hf).sub_const _) measurable_const

theorem measurable_oracleGenerator_param {A : Type*} [MeasurableSpace A]
    {u : A → ℝ} (hu : Measurable u) (hpos : ∀ v, 0 < u v)
    {f : A → Point d → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : A × Point d => oracleGenerator M c C κ (u p.1) (f p.1) p.2) := by
  obtain ⟨m, hm⟩ := M.minimum_zero
  let a (v : A) : Ioo (0 : ℝ) 1 :=
    ⟨r (u v), Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hpos v))⟩
  have ha : Measurable a := (Real.measurable_exp.comp hu.neg).subtype_mk
  have hb : Measurable (fun v => tau M (a v) (f v)) := by
    simp_rw [M.tau_eq_massAngularTrace hm]
    exact M.measurable_massAngularTrace hm ha hf
  have hcut := measurableSet_lt (M.measurable_mass.comp measurable_snd)
    ((measurable_subtype_coe.comp ha).comp measurable_fst)
  have hK := measurable_gaussianProduct_param M
    ((continuous_oracleFit M c C κ).measurable.comp hu) (measurable_subtype_coe.comp ha) hf
  simp only [oracleGenerator, refreshBackwardGenerator, (hpos _).ne', ite_false, cutTest]
  exact Measurable.ite hcut (hK.sub (hb.comp measurable_fst)) measurable_const

end ParticleReview
