module

public import ParticleRandomRankCLT
import FluidTrim

/-! # Representing a general target prior on the smooth plane rows

For a standard Borel probability and a measurable score whose law has no
atoms, the plane witness with any positive attempt count carries a measurable
encoding of its prior onto the target. On one measurable set of full prior
mass the upper score rank of the encoded point is the smooth mass, and the
score order of every pair of encoded points is the reversed order of their
masses, ties included. Prior integrals and the strict cut live means of the
target are those of the pulled-back marks on the smooth model. No kernel or
adaptive rule enters here. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Conull
open Plateau (witness)
open RandomRank (scoreRank scoreGood)

variable {d : ℕ} {E : Type*} [MeasurableSpace E]

/-- A measurable encoding of the smooth prior onto the target `π`, with one
measurable conull set `G` of smooth points on which the upper score rank is
the smooth mass and the score comparison agrees with the mass comparison for
all pairs simultaneously. -/
structure ScoreEncoding (M : Model d) (π : Measure E) [IsProbabilityMeasure π]
    (L : E → ℝ) (encode : Point d → E) (G : Set (Point d)) : Prop where
  measurable_score : Measurable L
  measurable_encode : Measurable encode
  measurableSet_good : MeasurableSet G
  map_prior : M.prior.map encode = π
  ae_good : ∀ᵐ x ∂M.prior, x ∈ G
  rank_eq : ∀ x ∈ G, scoreRank π L (encode x) = M.mass x
  score_lt_iff : ∀ x ∈ G, ∀ y ∈ G, (L (encode x) < L (encode y) ↔ M.mass y < M.mass x)
  score_eq_iff : ∀ x ∈ G, ∀ y ∈ G, (L (encode x) = L (encode y) ↔ M.mass x = M.mass y)

/-- The strict upper rank cut of an atomless score law has exactly its nominal mass. -/
theorem scoreRank_cut (π : Measure E) [IsProbabilityMeasure π] {L : E → ℝ}
    (hL : Measurable L) [NullSingletonClass (π.map L)] {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    π.real {y | scoreRank π L y < a} = a := by
  have hs : {y | scoreRank π L y < a} = scoreRank π L ⁻¹' Iio a := rfl
  have hi : Iio a ∩ Ioo (0 : ℝ) 1 = Ioo 0 a := by
    ext z
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨ha, hz, -⟩
      exact ⟨hz, ha⟩
    · rintro ⟨hz, ha⟩
      exact ⟨ha, hz, ha.trans_le h1⟩
  rw [hs, ← map_measureReal_apply (RandomRank.measurable_scoreRank π hL) measurableSet_Iio,
    (RandomRank.scoreRank_preserving π hL).map_eq, unitDraw,
    measureReal_restrict_apply measurableSet_Iio, hi, Real.volume_real_Ioo_of_le h0, sub_zero]

namespace ScoreEncoding
variable {M : Model d} {π : Measure E} [IsProbabilityMeasure π] {L : E → ℝ}
  {encode : Point d → E} {G : Set (Point d)}

theorem measurePreserving (h : ScoreEncoding M π L encode G) :
    MeasurePreserving encode M.prior π :=
  ⟨h.measurable_encode, h.map_prior⟩

theorem ae_rank (h : ScoreEncoding M π L encode G) :
    ∀ᵐ x ∂M.prior, scoreRank π L (encode x) = M.mass x := by
  filter_upwards [h.ae_good] with x hx using h.rank_eq x hx

/-- The reverse strict comparison, for use with a least-score deletion rule. -/
theorem mass_lt_iff (h : ScoreEncoding M π L encode G) {x y : Point d}
    (hx : x ∈ G) (hy : y ∈ G) : M.mass x < M.mass y ↔ L (encode y) < L (encode x) :=
  (h.score_lt_iff y hy x hx).symm

theorem score_le_iff (h : ScoreEncoding M π L encode G) {x y : Point d}
    (hx : x ∈ G) (hy : y ∈ G) : L (encode x) ≤ L (encode y) ↔ M.mass y ≤ M.mass x := by
  rw [← not_lt, ← not_lt, h.score_lt_iff y hy x hx]

/-- The prior integral of any measurable mark. Boundedness is not used:
both sides vanish together when the mark is not integrable. -/
theorem integral_comp (h : ScoreEncoding M π L encode G) {f : E → ℝ} (hf : Measurable f) :
    ∫ x, f (encode x) ∂M.prior = ∫ y, f y ∂π := by
  have he := integral_map (μ := M.prior) h.measurable_encode.aemeasurable
    hf.aestronglyMeasurable
  rw [h.map_prior] at he
  exact he.symm

/-- The unnormalized strict cut at every real level. -/
theorem setIntegral_cut (h : ScoreEncoding M π L encode G) (a : ℝ) {f : E → ℝ}
    (hf : Measurable f) :
    ∫ x in {x | M.mass x < a}, f (encode x) ∂M.prior =
      ∫ y in {y | scoreRank π L y < a}, f y ∂π := by
  have hs : MeasurableSet {y | scoreRank π L y < a} :=
    measurableSet_lt (RandomRank.measurable_scoreRank π h.measurable_score) measurable_const
  have he := setIntegral_map (μ := M.prior) hs hf.aestronglyMeasurable
    h.measurable_encode.aemeasurable
  rw [h.map_prior] at he
  rw [he]
  apply setIntegral_congr_set
  filter_upwards [h.ae_good] with x hx
  change (M.mass x < a) = (scoreRank π L (encode x) < a)
  rw [h.rank_eq x hx]

/-- The fluid live mean of the pulled-back mark is the target integral over
the strict rank cut at `r s`, divided by `r s`. -/
theorem fluidLiveMean_comp (h : ScoreEncoding M π L encode G) (s : ℝ) {f : E → ℝ}
    (hf : Measurable f) :
    fluidLiveMean M s (f ∘ encode) =
      (∫ y in {y | scoreRank π L y < r s}, f y ∂π) / r s := by
  rw [fluidLiveMean_eq_setIntegral, ← h.setIntegral_cut (r s) hf]
  rfl

/-- The same identity in the indicator form used for target centres. -/
theorem fluidLiveMean_comp_ite (h : ScoreEncoding M π L encode G) (s : ℝ) {f : E → ℝ}
    (hf : Measurable f) :
    fluidLiveMean M s (f ∘ encode) =
      (∫ y, (if scoreRank π L y < r s then f y else 0) ∂π) / r s := by
  rw [h.fluidLiveMean_comp s hf, ← integral_indicator
    (measurableSet_lt (RandomRank.measurable_scoreRank π h.measurable_score) measurable_const)]
  rfl

/-- For nonnegative time the strict cut has mass `r s`, so the fluid live
mean is the target expectation conditioned on the cut. -/
theorem fluidLiveMean_cond (h : ScoreEncoding M π L encode G) [NullSingletonClass (π.map L)]
    {s : ℝ} (hs : 0 ≤ s) {f : E → ℝ} (hf : Measurable f) :
    fluidLiveMean M s (f ∘ encode) =
      ∫ y, f y ∂(ProbabilityTheory.cond π {y | scoreRank π L y < r s}) := by
  have hr : π.real {y | scoreRank π L y < r s} = r s :=
    scoreRank_cut π h.measurable_score (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  rw [h.fluidLiveMean_comp s hf, ProbabilityTheory.cond, integral_smul_measure,
    ENNReal.toReal_inv, ← measureReal_def, hr, smul_eq_mul, div_eq_inv_mul]

end ScoreEncoding

variable [StandardBorelSpace E] (π : Measure E) [IsProbabilityMeasure π] {L : E → ℝ}

/-- Any smooth model with an independent uniform coordinate encodes every
standard Borel prior ordered by a score with atomless law. -/
theorem exists_scoreEncoding_of_uniform (M : Model d) (hM : HasUniform M)
    (hL : Measurable L) [NullSingletonClass (π.map L)] :
    ∃ (encode : Point d → E) (G : Set (Point d)), ScoreEncoding M π L encode G := by
  have hr := RandomRank.measurable_scoreRank π hL
  obtain ⟨e, he, hmap, hrank⟩ := exists_encoding M hM π (scoreRank π L) hr
    (RandomRank.scoreRank_preserving π hL).map_eq
  have hp : MeasurePreserving e M.prior π := ⟨he, hmap⟩
  have hgood : ∀ᵐ x ∂M.prior, e x ∈ scoreGood π L :=
    hp.quasiMeasurePreserving.ae (RandomRank.ae_scoreGood π hL)
  refine ⟨e, e ⁻¹' scoreGood π L ∩ {x | scoreRank π L (e x) = M.mass x}, hL, he,
    (he (RandomRank.measurableSet_scoreGood π hL)).inter
      (measurableSet_eq_fun (hr.comp he) M.measurable_mass), hmap, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hgood, hrank] with x hx hz using ⟨hx, hz⟩
  · exact fun x hx => hx.2
  · intro x hx y hy
    rw [← hx.2, ← hy.2]
    exact (RandomRank.scoreRank_lt_iff π hL hy.1 hx.1).symm
  · intro x hx y hy
    rw [← hx.2, ← hy.2]
    exact (RandomRank.scoreRank_eq_iff π hL hx.1 hy.1).symm

/-- The plane witness with the requested attempt count carries the encoding. -/
theorem exists_scoreEncoding (hL : Measurable L) [NullSingletonClass (π.map L)]
    {t : ℕ} (ht : 0 < t) :
    ∃ (encode : Point 2 → E) (G : Set (Point 2)),
      ScoreEncoding (witness t ht) π L encode G :=
  exists_scoreEncoding_of_uniform π (witness t ht) (plane_uniform ht) hL

/-- The target representation for adaptive Gaussian auxiliary rows, with
every conclusion stated directly. One measurable conull set of smooth points
serves the rank identity and both comparisons for all pairs. The integral
identities hold for every measurable mark, in particular every bounded one,
and the conditional form holds at every nonnegative time. -/
theorem exists_targetEncoding (hL : Measurable L) [NullSingletonClass (π.map L)]
    {t : ℕ} (ht : 0 < t) :
    ∃ (encode : Point 2 → E) (G : Set (Point 2)),
      Measurable encode ∧ MeasurableSet G ∧
      (witness t ht).prior.map encode = π ∧
      (∀ᵐ x ∂(witness t ht).prior, x ∈ G) ∧
      (∀ᵐ x ∂(witness t ht).prior, scoreRank π L (encode x) = (witness t ht).mass x) ∧
      (∀ x ∈ G, scoreRank π L (encode x) = (witness t ht).mass x) ∧
      (∀ x ∈ G, ∀ y ∈ G, (L (encode x) < L (encode y) ↔
        (witness t ht).mass y < (witness t ht).mass x)) ∧
      (∀ x ∈ G, ∀ y ∈ G, (L (encode x) = L (encode y) ↔
        (witness t ht).mass x = (witness t ht).mass y)) ∧
      ∀ f : E → ℝ, Measurable f →
        (∫ x, f (encode x) ∂(witness t ht).prior = ∫ y, f y ∂π) ∧
        (∀ s : ℝ, fluidLiveMean (witness t ht) s (f ∘ encode) =
          (∫ y in {y | scoreRank π L y < r s}, f y ∂π) / r s) ∧
        (∀ s : ℝ, 0 ≤ s → fluidLiveMean (witness t ht) s (f ∘ encode) =
          ∫ y, f y ∂(ProbabilityTheory.cond π {y | scoreRank π L y < r s})) := by
  obtain ⟨e, G, h⟩ := exists_scoreEncoding π hL ht
  exact ⟨e, G, h.measurable_encode, h.measurableSet_good, h.map_prior, h.ae_good, h.ae_rank,
    h.rank_eq, h.score_lt_iff, h.score_eq_iff, fun f hf =>
      ⟨h.integral_comp hf, fun s => h.fluidLiveMean_comp s hf,
        fun s hs => h.fluidLiveMean_cond hs hf⟩⟩

end ParticleReview.Conull
