module

public import ParticleSliceSampler
public import ParticlePoolLimit

/-! # One exact sampler for every section of a shared auxiliary kernel

For an arbitrary Markov kernel `Q : Kernel W X` the exact strict-cut
redraw from the section `Q w` is a jointly measurable Markov kernel in the
auxiliary value, the cut and the seed. On a standard Borel space one
measurable function of these and one uniform implements it at every
auxiliary value, cut and seed. No lower bound on a section mass and no
rank law for the score is assumed. A null section holds the seed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
open scoped ProbabilityTheory
namespace ParticleReview.Shared

variable {X W U : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace U]
    {z : X → ℝ}

/-- The strict section probability is jointly measurable in the auxiliary
value and the cut. -/
theorem measurable_section (Q : Kernel W X) [IsSFiniteKernel Q] (hz : Measurable z)
    {B : Set X} (hB : MeasurableSet B) :
    Measurable (fun t : W × ℝ => Q t.1 ({y | z y < t.2} ∩ B)) := by
  have hS : MeasurableSet {p : (W × ℝ) × X | z p.2 < p.1.2 ∧ p.2 ∈ B} :=
    (measurableSet_lt (hz.comp measurable_snd) measurable_fst.snd).inter (measurable_snd hB)
  exact Kernel.measurable_kernel_prodMk_left (κ := Q.comap Prod.fst measurable_fst) hS

/-- The strict section mass is jointly measurable in the auxiliary value
and the cut. -/
theorem measurable_mass (Q : Kernel W X) [IsSFiniteKernel Q] (hz : Measurable z) :
    Measurable (fun t : W × ℝ => Pool.mass (Q t.1) z t.2) := by
  have hm : Measurable (fun u : (W × ℝ) × X => if z u.2 < u.1.2 then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_lt (hz.comp measurable_snd) measurable_fst.snd)
      measurable_const measurable_const
  exact (hm.stronglyMeasurable.integral_kernel_prod_right'
    (κ := Q.comap Prod.fst measurable_fst)).measurable

/-- The mass is the real section probability. -/
theorem mass_eq (μ : Measure X) (hz : Measurable z) (a : ℝ) :
    Pool.mass μ z a = μ.real {y | z y < a} :=
  integral_indicator_one (measurableSet_lt hz measurable_const)

theorem mass_eq_zero_iff (μ : Measure X) [IsFiniteMeasure μ] (hz : Measurable z) (a : ℝ) :
    Pool.mass μ z a = 0 ↔ μ {y | z y < a} = 0 := by
  rw [mass_eq μ hz, measureReal_eq_zero_iff]

/-- The exact redraw from the section of `Q` at the auxiliary value, as a
kernel in the auxiliary value, the cut and the seed. Null sections hold the seed. -/
def kernel (Q : Kernel W X) [IsMarkovKernel Q] (hz : Measurable z) :
    Kernel (W × ℝ × X) X where
  toFun t := Slice.exact (Q t.1) z t.2.1 t.2.2
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have h0 : Measurable fun t : W × ℝ => Q t.1 {y | z y < t.2} := by
      simpa only [inter_univ] using measurable_section Q hz MeasurableSet.univ
    have hm : Measurable fun t : W × ℝ × X => Q t.1 {y | z y < t.2.1} :=
      h0.comp
        (measurable_fst.prodMk measurable_snd.fst : Measurable fun t : W × ℝ × X => (t.1,t.2.1))
    have hmB : Measurable fun t : W × ℝ × X => Q t.1 ({y | z y < t.2.1} ∩ B) :=
      (measurable_section Q hz hB).comp
        (measurable_fst.prodMk measurable_snd.fst : Measurable fun t : W × ℝ × X => (t.1,t.2.1))
    simp_rw [Slice.exact_apply _ hz _ _ hB]
    exact Measurable.ite (hm (measurableSet_singleton 0))
      ((measurable_one.indicator hB).comp measurable_snd.snd) (hm.inv.mul hmB)

instance (Q : Kernel W X) [IsMarkovKernel Q] (hz : Measurable z) :
    IsMarkovKernel (kernel Q hz) :=
  ⟨fun t => Slice.isProbabilityMeasure_exact (Q t.1) z t.2.1 t.2.2⟩

theorem kernel_apply (Q : Kernel W X) [IsMarkovKernel Q] (hz : Measurable z)
    (w : W) (a : ℝ) (x : X) : kernel Q hz (w,a,x) = Slice.exact (Q w) z a x := rfl

/-- One jointly measurable function of the auxiliary value, the cut, the
seed and one uniform has the exact strict-cut redraw law of the section
at every auxiliary value, every cut and every seed. -/
theorem sampler [StandardBorelSpace X] (Q : Kernel W X) [IsMarkovKernel Q]
    (hz : Measurable z) :
    ∃ G : W → ℝ → X → ℝ → X,
      Measurable (fun t : W × ℝ × X × ℝ => G t.1 t.2.1 t.2.2.1 t.2.2.2) ∧
      ∀ w a x, unitDraw.map (G w a x) = Slice.exact (Q w) z a x := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨fun _ _ x _ => x, measurable_snd.snd.fst, fun _ _ x => (hX.false x).elim⟩
  obtain ⟨f,hf,hl⟩ := Conull.uniform_draw (kernel Q hz)
  exact ⟨fun w a x u => f (w,a,x) u,
    hf.comp ((measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)).prodMk
      measurable_snd.snd.snd),
    fun w a x => hl (w,a,x)⟩

/-- Draw the auxiliary value from the seed and its own variable, then use
the exact sampler of that section with one further uniform. -/
def exactDraw (d : X → U → W) (G : W → ℝ → X → ℝ → X) (a : ℝ) (x : X) (e : U × ℝ) : X :=
  G (d x e.1) a x e.2

theorem measurable_exactDraw {d : X → U → W} {G : W → ℝ → X → ℝ → X}
    (hd : Measurable (Function.uncurry d))
    (hG : Measurable (fun t : W × ℝ × X × ℝ => G t.1 t.2.1 t.2.2.1 t.2.2.2)) :
    Measurable (fun t : ℝ × X × U × ℝ => exactDraw d G t.1 t.2.1 t.2.2) :=
  hG.comp ((hd.comp (measurable_snd.fst.prodMk measurable_snd.snd.fst)).prodMk
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)))

/-- Measurability in the two driving variables at a fixed cut and seed. -/
theorem measurable_exactDraw_right {d : X → U → W} {G : W → ℝ → X → ℝ → X}
    (hd : Measurable (Function.uncurry d))
    (hG : Measurable (fun t : W × ℝ × X × ℝ => G t.1 t.2.1 t.2.2.1 t.2.2.2))
    (a : ℝ) (x : X) : Measurable (exactDraw d G a x) :=
  (measurable_exactDraw hd hG).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

end ParticleReview.Shared
