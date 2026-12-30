module

public import ParticleSharedSamplerLaw
public import ParticleGrowingIndex
public import ParticleGrowingCost
public import ParticlePoolAuxiliary

/-! # Coupling a whole pool through one parent-dependent auxiliary -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Shared
open Pool Growing Location

variable {X W U V : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel X W} {Q : Kernel W X}
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {z L : X → ℝ} {π : Measure X} [IsProbabilityMeasure π]

attribute [local irreducible] Pool.pickIndex Pool.pick

/-- One implementation for all cuts, seeds and pool sizes. The variables
for the auxiliary and a single candidate have laws ρ and ν. -/
structure Draws (D : Kernel X W) (Q : Kernel W X) (z : X → ℝ)
    (ρ : Measure U) (ν : Measure V) where
  d : X → U → W
  g : W → V → X
  G : W → ℝ → X → ℝ → X
  rank : Measurable z
  md : Measurable (Function.uncurry d)
  mg : Measurable (Function.uncurry g)
  mG : Measurable (fun t : W × ℝ × X × ℝ => G t.1 t.2.1 t.2.2.1 t.2.2.2)
  aux : ∀ x, ρ.map (d x) = D x
  point : ∀ w, ν.map (g w) = Q w
  redraw : ∀ w a x, unitDraw.map (G w a x) = Slice.exact (Q w) z a x

theorem draws [StandardBorelSpace X] [StandardBorelSpace W] [Nonempty X]
    (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]
    (hz : Measurable z) : Nonempty (Draws D Q z unitDraw unitDraw) := by
  have : Nonempty W := nonempty_of_isProbabilityMeasure (D (Classical.arbitrary X))
  obtain ⟨d,hd,hl⟩ := Conull.uniform_draw D
  obtain ⟨g,hg,hk⟩ := Conull.uniform_draw Q
  obtain ⟨G,hG,he⟩ := sampler Q hz
  exact ⟨⟨d,g,G,hz,hd,hg,hG,hl,hk,he⟩⟩

abbrev jointNoise (U V : Type) (m : ℕ) := U × Block V m × ℝ

abbrev jointLaw (ρ : Measure U) (ν : Measure V) (m : ℕ) : Measure (jointNoise U V m) :=
  ρ.prod (indexLaw ν m)

namespace Draws

variable (S : Draws D Q z ρ ν)

/-- The same auxiliary value supplies every candidate and, on a seed vote,
the independent exact redraw. -/
def reference (m : ℕ) (a : ℝ) (x : X) (e : jointNoise U V m) :=
  let w := S.d x e.1
  coupled m z (S.g w) (S.G w) a x e.2

def finite (m : ℕ) (a : ℝ) (x : X) (e : jointNoise U V m) :=
  auxiliary m z S.d S.g a x (e.1,e.2.1)

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] in
theorem measurable_reference (m : ℕ) :
    Measurable (fun t : ℝ × X × jointNoise U V m => S.reference m t.1 t.2.1 t.2.2) :=
  (measurable_coupled_of m S.rank S.mg S.mG).comp
    ((S.md.comp (measurable_snd.fst.prodMk measurable_snd.snd.fst)).prodMk
      (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.snd)))

omit [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] in
theorem measurable_finite (m : ℕ) :
    Measurable (fun t : ℝ × X × jointNoise U V m => S.finite m t.1 t.2.1 t.2.2) :=
  (measurable_auxiliary m S.rank S.md S.mg).comp
    (measurable_fst.prodMk (measurable_snd.fst.prodMk
      (measurable_snd.snd.fst.prodMk measurable_snd.snd.snd.fst)))

omit [IsProbabilityMeasure ρ] in
theorem reference_law (m : ℕ) (a : ℝ) (x : X) :
    (ρ.prod unitDraw).map (exactDraw S.d S.G a x) =
      (jointLaw ρ ν m).map (S.reference m a x) := by
  refine map_prod_eq ρ unitDraw (indexLaw ν m) (measurable_exactDraw_right S.md S.mG a x)
    ((S.measurable_reference m).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))) fun u => ?_
  let w := S.d x u
  exact (S.redraw w a x).trans
    (map_coupled_of (G := S.G w) m S.rank S.mg.of_uncurry_left (S.point w)
      (measurable_draw S.mG w a x) (S.redraw w a x)).symm

omit [IsProbabilityMeasure ρ] in
theorem finite_law (m : ℕ) (a : ℝ) (x : X) :
    (jointLaw ρ ν m).map (S.finite m a x) =
      (ρ.prod (blockLaw ν m)).map (auxiliary m z S.d S.g a x) := by
  have hm : Measurable (auxiliary m z S.d S.g a x) :=
    (measurable_auxiliary m S.rank S.md S.mg).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  refine map_prod_eq ρ (indexLaw ν m) (blockLaw ν m) ((S.measurable_finite m).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))) hm fun u => ?_
  let f := fun b => auxiliary m z S.d S.g a x (u,b)
  have hf : Measurable f := hm.comp measurable_prodMk_left
  change (indexLaw ν m).map (f ∘ Prod.fst) = (blockLaw ν m).map f
  rw [← Measure.map_map hf measurable_fst,indexLaw,Measure.map_fst_prod,measure_univ,one_smul]

theorem exact_history (π : Measure X) [IsProbabilityMeasure π] (n m : ℕ) :
    IdentDistrib (directHistory z (exactDraw S.d S.G) n) (directHistory z (S.reference m) n)
      (directLaw π (ρ.prod unitDraw) n) (directLaw π (jointLaw ρ ν m) n) :=
  Slice.direct_identical π (ρ.prod unitDraw) (jointLaw ρ ν m) S.rank
    (measurable_exactDraw S.md S.mG) (S.measurable_reference m) (S.reference_law m) n

theorem pool_history (π : Measure X) [IsProbabilityMeasure π] (n m : ℕ) :
    IdentDistrib (directHistory z (S.finite m) n) (directHistory z (auxiliary m z S.d S.g) n)
      (directLaw π (jointLaw ρ ν m) n) (directLaw π (ρ.prod (blockLaw ν m)) n) :=
  Slice.direct_identical π (jointLaw ρ ν m) (ρ.prod (blockLaw ν m)) S.rank
    (S.measurable_finite m) (measurable_auxiliary m S.rank S.md S.mg) (S.finite_law m) n

def failure (π : Measure X) (n m l : ℕ) :=
  (directLaw π (jointLaw ρ ν m) n).real {ζ | ¬ Slice.Through
    (directHistory z (S.reference m) n ζ) (directHistory z (S.finite m) n ζ) l}

end Draws
end ParticleReview.Shared
