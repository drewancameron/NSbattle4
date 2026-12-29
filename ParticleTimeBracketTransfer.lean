module

public import ParticleTimeUniformTail
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Transferring a one-sided approximation to limiting tail probabilities

The exact variable and its approximation share the row, but only their
marginal laws need to converge. We take the lower bound on an open ray
and the upper bound on a closed ray, allowing atoms in the approximate law.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology
namespace ParticleReview.Shrinking.TimeClosure

/-- The error exceeds the width on a set of asymptotic probability at most
τ. An atom at the shifted threshold is retained in the upper bound. -/
theorem tail_bracket {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {A : Type} [MeasurableSpace A] {R : Measure A} [IsProbabilityMeasure R]
    {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X Y : ∀ n, Ω n → ℝ} {Z : A → ℝ} {w τ : ℝ}
    (hx : TendstoInDistribution X atTop id P Q)
    (hy : TendstoInDistribution Y atTop Z P R)
    (hq : NullSingletonClass Q) (hle : ∀ n ω, Y n ω ≤ X n ω)
    (hb : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (P n).real {ω | Y n ω + w < X n ω} ≤ τ + ε) (y : ℝ) :
    R.real {a | y < Z a} ≤ Q.real (Ioi y) ∧
    Q.real (Ioi y) ≤ R.real {a | y - w ≤ Z a} + τ := by
  constructor
  · have ho := ProbabilityMeasure.le_liminf_measure_open_of_tendsto
      hy.tendsto (isOpen_Ioi (a := y))
    simp only [ProbabilityMeasure.coe_mk,
      Measure.map_apply_of_aemeasurable hy.aemeasurable_limit measurableSet_Ioi,
      Measure.map_apply_of_aemeasurable (hy.forall_aemeasurable _) measurableSet_Ioi] at ho
    apply le_of_forall_pos_le_add
    intro ε he
    by_contra! hbad
    have hp : 0 ≤ Q.real (Ioi y) + ε := add_nonneg measureReal_nonneg he.le
    have hlt : ENNReal.ofReal (Q.real (Ioi y) + ε) < R (Z ⁻¹' Ioi y) :=
      (ENNReal.ofReal_lt_iff_lt_toReal hp (measure_ne_top _ _)).mpr hbad
    obtain ⟨n,hn,hx'⟩ := ((eventually_lt_of_lt_liminf (hlt.trans_le ho)).and
      (uniform_tail hx hq ε he)).exists
    have hy' : Q.real (Ioi y) + ε < (P n).real {ω | y < Y n ω} :=
      (ENNReal.ofReal_lt_iff_lt_toReal hp (measure_ne_top _ _)).mp hn
    have hsub : (P n).real {ω | y < Y n ω} ≤ (P n).real {ω | y < X n ω} :=
      measureReal_mono fun ω hω => lt_of_lt_of_le hω (hle n ω)
    linarith only [hy',hsub,(abs_lt.mp (hx' y)).2]
  · have hc := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto
      hy.tendsto (isClosed_Ici (a := y - w))
    simp only [ProbabilityMeasure.coe_mk,
      Measure.map_apply_of_aemeasurable hy.aemeasurable_limit measurableSet_Ici,
      Measure.map_apply_of_aemeasurable (hy.forall_aemeasurable _) measurableSet_Ici] at hc
    apply le_of_forall_pos_le_add
    intro ε he
    have hε : 0 < ε / 3 := by positivity
    have hlt : R (Z ⁻¹' Ici (y - w)) < ENNReal.ofReal (R.real {a | y - w ≤ Z a} + ε / 3) :=
      (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr (lt_add_of_pos_right _ hε)
    obtain ⟨n,hn,hx',hb'⟩ := ((eventually_lt_of_limsup_lt (hc.trans_lt hlt)).and
      ((uniform_tail hx hq _ hε).and (hb _ hε))).exists
    have hy' : (P n).real {ω | y - w ≤ Y n ω} < R.real {a | y - w ≤ Z a} + ε / 3 :=
      ENNReal.toReal_lt_of_lt_ofReal hn
    have hsub : {ω | y < X n ω} ⊆ {ω | y - w ≤ Y n ω} ∪ {ω | Y n ω + w < X n ω} := by
      intro ω hω
      rcases le_or_gt (y - w) (Y n ω) with h | h
      · exact Or.inl h
      · exact Or.inr ((lt_sub_iff_add_lt.mp h).trans hω)
    have hm := (measureReal_mono (μ := P n) hsub).trans (measureReal_union_le _ _)
    linarith only [hy',hm,hb',(abs_lt.mp (hx' y)).1]

end ParticleReview.Shrinking.TimeClosure
