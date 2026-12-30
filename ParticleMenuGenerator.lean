module

public import ParticleAdaptive
public import RefreshBackwardRegularity
import ShellChartGluing

/-! # Full strict-cut generator for the time-dependent oracle

G2T.31 uses the physical shell average of the input test. The oracle
schedule may change measurably over time. The Borel argument
below integrates one attempt at a time so it also works for measurable
families without a common bound. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} (M : Model d)

/-- Deterministic time-dependent proposals. The draw of each attempted move
is jointly measurable in time, seed, and attempt noise. The schedule can
have jumps, and the attempt kernels need not commute. -/
structure MenuOracle (M : Model d) where
  schedule : ℝ → RefreshSchedule M
  measurable_draw : ∀ i, Measurable (fun p : ℝ × Point d × Point d × ℝ =>
    (schedule p.1).draw i p.2.1 p.2.2)

variable (O : MenuOracle M)

theorem measurable_menuProduct_param {A : Type*} [MeasurableSpace A]
    {u : A → ℝ} (hu : Measurable u)
    {a : A → ℝ} (ha : Measurable a)
    {f : A → Point d → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : A × Point d =>
      refreshProduct M (O.schedule (u p.1)).moves (a p.1) (f p.1) p.2) := by
  let S z := O.schedule (u z)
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
          (S p.1.1).draw (σ 0) p.1.2 p.2) :=
        (O.measurable_draw (σ 0)).comp ((hu.comp measurable_fst.fst).prodMk
          (measurable_fst.snd.prodMk measurable_snd))
      exact Measurable.ite (measurableSet_lt (M.measurable_mass.comp hy)
        (ha.comp measurable_fst.fst)) hy measurable_fst.snd
    have hi := (hg.comp (measurable_fst.fst.prodMk hstep)).stronglyMeasurable.integral_prod_right'
      (ν := M.toSamplerData.proposal.prod unitDraw)
    convert hi.measurable using 1
    funext p
    rw [List.ofFn_succ]
    exact ((S p.1).integral_step (σ 0) (a p.1) p.2 (g p.1) hg.of_uncurry_left).symm

/-- The prescribed oracle at time s acts before the unmodified surface
trace is subtracted. At time zero the whole generator is zero. -/
def menuGenerator (s : ℝ) : (Point d → ℝ) → Point d → ℝ :=
  refreshBackwardGenerator M (O.schedule s).moves s

theorem menuGenerator_properties (s : ℝ) (hs : 0 < s)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Measurable (menuGenerator M O s f) ∧
    ∀ x, |menuGenerator M O s f x| ≤ 2*B := by
  let S := O.schedule s
  have hr : r s ∈ Ioo (0:ℝ) 1 :=
    ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)⟩
  refine ⟨?_, abs_refreshBackwardGenerator_le M S.moves S.markov_moves s hb
    (abs_tau_le_of_unit M (surface_unit_of_model M _ hr) hb)⟩
  simp only [menuGenerator,refreshBackwardGenerator,hs.ne',ite_false]
  exact Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
    ((measurable_refreshProduct M S.moves S.markov_moves (r s) hf).sub_const _) measurable_const

theorem measurable_menuGenerator_param {A : Type*} [MeasurableSpace A]
    {u : A → ℝ} (hu : Measurable u) (hpos : ∀ v, 0 < u v)
    {f : A → Point d → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun p : A × Point d => menuGenerator M O (u p.1) (f p.1) p.2) := by
  obtain ⟨m, hm⟩ := M.minimum_zero
  let a (v : A) : Ioo (0 : ℝ) 1 :=
    ⟨r (u v), Real.exp_pos _, Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hpos v))⟩
  have ha : Measurable a := (Real.measurable_exp.comp hu.neg).subtype_mk
  have hb : Measurable (fun v => tau M (a v) (f v)) := by
    simp_rw [M.tau_eq_massAngularTrace hm]
    exact M.measurable_massAngularTrace hm ha hf
  have hcut := measurableSet_lt (M.measurable_mass.comp measurable_snd)
    ((measurable_subtype_coe.comp ha).comp measurable_fst)
  have hK := measurable_menuProduct_param M O hu (measurable_subtype_coe.comp ha) hf
  simp only [menuGenerator, refreshBackwardGenerator, (hpos _).ne', ite_false, cutTest]
  exact Measurable.ite hcut (hK.sub (hb.comp measurable_fst)) measurable_const

end ParticleReview
