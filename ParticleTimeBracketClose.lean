module

public import ParticleTimeBracket
public import ParticleTimeBracketWidth

/-! # Width of the finite upper and lower bounds

The width can be specified using only the mass of a closed interval
under the finite cube law and a Laplace bound. It goes to zero locally
uniformly in mass, with no restriction on the threshold. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory ProbabilityTheory Filter Set Topology
namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ} (M : Model d) {x : Point d} {l : ℝ}

/-- The difference of the two explicit bounds in `cube_bracket` tends
to zero uniformly over every compact set of masses and the real line. -/
theorem cube_bracket_close (hx : M.V x = 0) (hdim : 4*M.b ≤ (d:ℝ)) (hl : 0 < l)
    (ν : ∀ j : ℕ, ProbabilityMeasure (Fin (meshSize j) → Icc (0:ℝ) 1))
    (hν : ∀ j, MeshGridMoments M x (peakExponent M) (meshWidth j) (ν j))
    (K : Set (Ioi (0:ℝ))) (hK : IsCompact K) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ u ∈ K, ∀ y : ℝ,
      let B := meshCubeGrid (peakExponent M) (meshWidth j) (meshSize j) u.val
      (ν j : Measure _).real {z | y - meshWidth j ≤ B z} +
        budget M x (peakExponent M) u.val l j - (ν j : Measure _).real {z | y < B z} < ε := by
  obtain ⟨b,hb⟩ := (hK.image continuous_subtype_val).bddAbove
  have hε : 0 < ε / 3 := by positivity
  have hp := peakExponent_pos M
  filter_upwards [(budget_tendsto M x b hp hl).eventually_lt_const hε,
    rank_tail_shift M hdim K hK _ hε, cube_tails M x hx hdim ν hν K hK _ hε]
    with j ht hs hc u hu y
  intro B
  have hτ : budget M x (peakExponent M) u.val l j < ε/3 := by
    refine lt_of_le_of_lt ?_ ht
    exact Real.exp_le_exp.mpr (sub_le_sub
      (mul_le_mul_of_nonneg_left (hb (mem_image_of_mem _ hu)) hl.le) le_rfl)
  have hw := meshWidth_pos j
  have hupper : (ν j : Measure _).real {z | y - meshWidth j ≤ B z} ≤
      (rankLaw M u).real (Ioi (y - 2 * meshWidth j)) := by
    refine le_trans ?_ (cube_bracket M hx hp (timeFit_power_le M hdim) u.property hl
      (hν j) (y - 2 * meshWidth j)).1
    exact measureReal_mono fun z hz => lt_of_lt_of_le (show y - 2 * meshWidth j < y - meshWidth j by linarith only [hw]) hz
  have hlow : - (ε/3) < (ν j : Measure _).real {z | y < B z} - (rankLaw M u).real (Ioi y) :=
    (abs_lt.mp (hc u hu y)).1
  linarith only [hτ,hupper,hs u hu y,hlow]

end ParticleReview.Shrinking.TimeClosure
