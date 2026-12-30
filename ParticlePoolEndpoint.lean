module

public import ParticlePoolPrior
public import ParticlePoolPeaks
public import ParticlePoolSquare

/-! # Finite and continuous retained coordinates

For a finite retained coordinate each positive prior slice can have
its own rank law. On the folded square the conditional mass varies over
an interval. The implementation in either case simply draws the second
coordinate and compares ranks. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview
namespace Pool

variable {X A : Type} [MeasurableSpace X] [MeasurableSpace A] {m r : ℕ}

def replace (x : A × X) (y : X) : A × X := (x.1,y)

theorem replace_law (μ : Measure X) [IsProbabilityMeasure μ] (x : A × X) :
    μ.map (replace x) = Menu.redrawSnd μ x := by
  rw [Menu.redrawSnd, Kernel.prod_apply, Kernel.deterministic_apply, Kernel.const_apply,
    Measure.dirac_prod]
  rfl

def replacePair (x : (A × X) × ℝ) (y : X × ℝ) : (A × X) × ℝ := ((x.1.1,y.1),y.2)

theorem pair_law (μ : Measure X) [IsProbabilityMeasure μ] (x : (A × X) × ℝ) :
    (μ.prod unitDraw).map (replacePair x) = RandomRank.augment (Menu.redrawSnd μ) x := by
  rw [RandomRank.augment_apply, ← replace_law]
  exact (Measure.map_prod_map μ unitDraw (show Measurable (replace x.1) from
    measurable_const.prodMk measurable_id) measurable_id).symm.trans (by rw [Measure.map_id])

section
variable [StandardBorelSpace X] (ν : Measure (Fin r)) (μ : Measure X)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {L : Fin r × X → ℝ}

theorem product_atomless (hν : ∀ i, ν {i} ≠ 0) (hm : 0 < m)
    (hL : Measurable L) [NullSingletonClass ((ν.prod μ).map L)]
    (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B) :
    Inference hm (ν.prod μ) (RandomRank.scoreRank (ν.prod μ) L) L
      (Menu.redrawSnd μ) μ replace :=
  ranked_atomless hm hL h0 hb (Menu.redrawSnd_reversible ν μ)
    ((productFibres ν μ hν (RandomRank.measurable_scoreRank _ hL)
      (RandomRank.scoreRank_preserving _ hL).map_eq).representation hm)
    (measurable_fst.fst.prodMk measurable_snd) (replace_law μ)

/-- The conditional proposal retains the discrete coordinate. The
second coordinate and its independent tie variable form one candidate. -/
theorem product_score (hν : ∀ i, ν {i} ≠ 0) (hm : 0 < m) (hL : Measurable L)
    (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (ha : 0 < ((ν.prod μ) {x | 0 < L x}).toReal) :
    Inference hm ((ν.prod μ).prod unitDraw) (RandomRank.rank (ν.prod μ) L)
      (fun p => L p.1) (RandomRank.augment (Menu.redrawSnd μ)) (μ.prod unitDraw) replacePair :=
  ranked_score hm hL h0 hb ha (RandomRank.augment_reversible _ (Menu.redrawSnd_reversible ν μ))
    ((carriedFibres ν μ hν (RandomRank.measurable_rank _ hL)
      (RandomRank.map_rank _ hL)).representation hm)
    ((measurable_fst.fst.fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd) (pair_law μ)
end

namespace Square

def score (x : ℝ × ℝ) := 1 - rank x

theorem stopped (hm : 0 < m) :
    Inference hm (unitDraw.prod unitDraw) rank score (Menu.redrawSnd unitDraw)
      unitDraw replace := by
  have h0 (x) : 0 ≤ score x := sub_nonneg.mpr (rank_mem x).2
  exact ranked hm measurable_rank map_rank (measurable_const.sub measurable_rank)
    h0 ⟨1,fun x => by rw [abs_of_nonneg (h0 x)]; exact sub_le_self _ (rank_mem x).1⟩
    zero_lt_one le_rfl (ae_of_all _ fun _ => sub_pos)
    (Menu.redrawSnd_reversible _ _) (representation hm)
    (measurable_fst.fst.prodMk measurable_snd) (replace_law unitDraw)

end Square
end Pool

namespace TwinPeaks

theorem pool {m : ℕ} (hm : 0 < m) :
    Pool.Inference hm unitDraw (RandomRank.scoreRank unitDraw score) score
      (Kernel.const _ unitDraw) unitDraw (fun _ => id) :=
  Pool.atomless unitDraw hm measurable_score (fun x => (score_pos x).le) score_bound

end TwinPeaks
end ParticleReview
