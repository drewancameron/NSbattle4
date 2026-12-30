module

public import ParticleRandomRankCLT
public import ParticleAdaptiveConull
import FluidTrim

/-! # Representing a prior with score atoms on the smooth plane rows

For a standard Borel probability `π` and any measurable score `L`, atoms and
plateaus of the score law included, the plane witness with any positive
attempt count carries a measurable encoding of its prior onto `π.prod unitDraw`.
The first coordinate of the encoded point is the target state and the second
is an auxiliary coordinate in the open unit interval. On one measurable set
of full prior mass the randomized upper rank of the encoded pair is the smooth
mass, and the mass order of every pair of smooth points is the lexicographic
order of the encoded pairs: larger score first, and on a score level of
positive mass the smaller auxiliary coordinate first. Equal scores on a null
level have equal masses.

The auxiliary coordinate is a measurable function of the smooth point. Under
the prior it is uniform and independent of the state. Nothing here says that
a proposal of an adaptive row draws a fresh independent auxiliary coordinate.
The live statement only places every live state, birth and deletion of the
raw survivor rule and of its oracle in the good set on one conull event. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Conull
open Plateau (witness)

variable {d : ℕ} {E : Type*} [MeasurableSpace E]

/-- A measurable encoding of the smooth prior onto `π.prod unitDraw`, with one
measurable conull set `G` of smooth points on which the randomized upper rank
is the smooth mass, the auxiliary coordinate is strictly inside the unit
interval, and the mass comparison is the lexicographic comparison of the
encoded pairs for all pairs of points simultaneously. -/
structure RandomEncoding (M : Model d) (π : Measure E) [IsProbabilityMeasure π]
    (L : E → ℝ) (encode : Point d → E × ℝ) (G : Set (Point d)) : Prop where
  measurable_score : Measurable L
  measurable_encode : Measurable encode
  measurableSet_good : MeasurableSet G
  map_prior : M.prior.map encode = π.prod unitDraw
  ae_good : ∀ᵐ x ∂M.prior, x ∈ G
  rank_eq : ∀ x ∈ G, RandomRank.rank π L (encode x) = M.mass x
  coordinate_mem : ∀ x ∈ G, (encode x).2 ∈ Ioo (0 : ℝ) 1
  mass_lt_iff : ∀ x ∈ G, ∀ y ∈ G, (M.mass x < M.mass y ↔
    L (encode y).1 < L (encode x).1 ∨
      (L (encode x).1 = L (encode y).1 ∧ 0 < RandomRank.atom π L (L (encode x).1) ∧
        (encode x).2 < (encode y).2))
  mass_eq_iff : ∀ x ∈ G, ∀ y ∈ G, (M.mass x = M.mass y ↔
    L (encode x).1 = L (encode y).1 ∧
      (RandomRank.atom π L (L (encode x).1) = 0 ∨ (encode x).2 = (encode y).2))

/-- The strict cut of the randomized rank has exactly its nominal mass. No
condition on the atoms of the score law is used. -/
theorem randomRank_cut (π : Measure E) [IsProbabilityMeasure π] {L : E → ℝ}
    (hL : Measurable L) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    (π.prod unitDraw).real {p | RandomRank.rank π L p < a} = a := by
  have hs : {p | RandomRank.rank π L p < a} = RandomRank.rank π L ⁻¹' Iio a := rfl
  have hi : Iio a ∩ Ioo (0 : ℝ) 1 = Ioo 0 a := by
    ext z
    simp only [mem_inter_iff, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨ha, hz, -⟩
      exact ⟨hz, ha⟩
    · rintro ⟨hz, ha⟩
      exact ⟨ha, hz, ha.trans_le h1⟩
  rw [hs, ← map_measureReal_apply (RandomRank.measurable_rank π hL) measurableSet_Iio,
    RandomRank.map_rank π hL, unitDraw,
    measureReal_restrict_apply measurableSet_Iio, hi, Real.volume_real_Ioo_of_le h0, sub_zero]

namespace RandomEncoding
variable {M : Model d} {π : Measure E} [IsProbabilityMeasure π] {L : E → ℝ}
  {encode : Point d → E × ℝ} {G : Set (Point d)}

theorem measurePreserving (h : RandomEncoding M π L encode G) :
    MeasurePreserving encode M.prior (π.prod unitDraw) :=
  ⟨h.measurable_encode, h.map_prior⟩

/-- The target state carried by a smooth point. -/
theorem measurable_state (h : RandomEncoding M π L encode G) :
    Measurable fun x => (encode x).1 :=
  measurable_fst.comp h.measurable_encode

/-- The auxiliary coordinate carried by a smooth point. -/
theorem measurable_coordinate (h : RandomEncoding M π L encode G) :
    Measurable fun x => (encode x).2 :=
  measurable_snd.comp h.measurable_encode

/-- The state alone has the target prior. -/
theorem map_state (h : RandomEncoding M π L encode G) :
    M.prior.map (fun x => (encode x).1) = π :=
  ((measurePreserving_fst (μ := π) (ν := unitDraw)).comp h.measurePreserving).map_eq

/-- The auxiliary coordinate alone is uniform. -/
theorem map_coordinate (h : RandomEncoding M π L encode G) :
    M.prior.map (fun x => (encode x).2) = unitDraw :=
  ((measurePreserving_snd (μ := π) (ν := unitDraw)).comp h.measurePreserving).map_eq

theorem ae_rank (h : RandomEncoding M π L encode G) :
    ∀ᵐ x ∂M.prior, RandomRank.rank π L (encode x) = M.mass x := by
  filter_upwards [h.ae_good] with x hx using h.rank_eq x hx

/-- The randomized rank comparison in the form of `RandomRank.rank_lt_iff`. -/
theorem rank_lt_iff (h : RandomEncoding M π L encode G) {x y : Point d}
    (hx : x ∈ G) (hy : y ∈ G) :
    RandomRank.rank π L (encode x) < RandomRank.rank π L (encode y) ↔
      L (encode y).1 < L (encode x).1 ∨
        (L (encode x).1 = L (encode y).1 ∧ 0 < RandomRank.atom π L (L (encode x).1) ∧
          (encode x).2 < (encode y).2) := by
  rw [h.rank_eq x hx, h.rank_eq y hy]
  exact h.mass_lt_iff x hx y hy

/-- The randomized rank tie in the form of `RandomRank.rank_eq_iff`. -/
theorem rank_eq_iff (h : RandomEncoding M π L encode G) {x y : Point d}
    (hx : x ∈ G) (hy : y ∈ G) :
    RandomRank.rank π L (encode x) = RandomRank.rank π L (encode y) ↔
      L (encode x).1 = L (encode y).1 ∧
        (RandomRank.atom π L (L (encode x).1) = 0 ∨ (encode x).2 = (encode y).2) := by
  rw [h.rank_eq x hx, h.rank_eq y hy]
  exact h.mass_eq_iff x hx y hy

/-- A strictly larger score has strictly smaller mass. -/
theorem mass_lt_of_score_lt (h : RandomEncoding M π L encode G) {x y : Point d}
    (hx : x ∈ G) (hy : y ∈ G) (hs : L (encode y).1 < L (encode x).1) :
    M.mass x < M.mass y :=
  (h.mass_lt_iff x hx y hy).mpr (.inl hs)

/-- The larger mass never has the larger score, so a deletion of largest mass
has least score among points of the good set. -/
theorem score_le_of_mass_le (h : RandomEncoding M π L encode G) {x y : Point d}
    (hx : x ∈ G) (hy : y ∈ G) (hm : M.mass x ≤ M.mass y) :
    L (encode y).1 ≤ L (encode x).1 :=
  not_lt.mp fun hs => hm.not_gt (h.mass_lt_of_score_lt hy hx hs)

/-- Equal masses force equal scores. -/
theorem score_eq_of_mass_eq (h : RandomEncoding M π L encode G) {x y : Point d}
    (hx : x ∈ G) (hy : y ∈ G) (hm : M.mass x = M.mass y) :
    L (encode x).1 = L (encode y).1 :=
  ((h.mass_eq_iff x hx y hy).mp hm).1

/-- On a null score level equal scores give equal masses, for every pair of
auxiliary coordinates. -/
theorem mass_eq_of_null (h : RandomEncoding M π L encode G) {x y : Point d}
    (hx : x ∈ G) (hy : y ∈ G) (hs : L (encode x).1 = L (encode y).1)
    (h0 : RandomRank.atom π L (L (encode x).1) = 0) : M.mass x = M.mass y :=
  (h.mass_eq_iff x hx y hy).mpr ⟨hs, .inl h0⟩

/-- The prior integral of any measurable mark of the encoded pair. -/
theorem integral_comp_pair (h : RandomEncoding M π L encode G) {g : E × ℝ → ℝ}
    (hg : Measurable g) :
    ∫ x, g (encode x) ∂M.prior = ∫ p, g p ∂(π.prod unitDraw) := by
  have he := integral_map (μ := M.prior) h.measurable_encode.aemeasurable
    hg.aestronglyMeasurable
  rw [h.map_prior] at he
  exact he.symm

/-- The prior integral of any measurable mark of the state. Boundedness is
not used: both sides vanish together when the mark is not integrable. -/
theorem integral_comp (h : RandomEncoding M π L encode G) {f : E → ℝ} (hf : Measurable f) :
    ∫ x, (f ∘ fun x => (encode x).1) x ∂M.prior = ∫ y, f y ∂π := by
  have he := integral_map (μ := M.prior) h.measurable_state.aemeasurable
    hf.aestronglyMeasurable
  rw [h.map_state] at he
  exact he.symm

/-- The unnormalized strict cut at every real level, for a mark of the
encoded pair. -/
theorem setIntegral_cut (h : RandomEncoding M π L encode G) (a : ℝ) {g : E × ℝ → ℝ}
    (hg : Measurable g) :
    ∫ x in {x | M.mass x < a}, g (encode x) ∂M.prior =
      ∫ p in {p | RandomRank.rank π L p < a}, g p ∂(π.prod unitDraw) := by
  have hs : MeasurableSet {p | RandomRank.rank π L p < a} :=
    measurableSet_lt (RandomRank.measurable_rank π h.measurable_score) measurable_const
  have he := setIntegral_map (μ := M.prior) hs hg.aestronglyMeasurable
    h.measurable_encode.aemeasurable
  rw [h.map_prior] at he
  rw [he]
  apply setIntegral_congr_set
  filter_upwards [h.ae_good] with x hx
  change (M.mass x < a) = (RandomRank.rank π L (encode x) < a)
  rw [h.rank_eq x hx]

/-- The fluid live mean of the pulled-back mark is the integral over the
strict randomized rank cut at `r s`, divided by `r s`. -/
theorem fluidLiveMean_comp (h : RandomEncoding M π L encode G) (s : ℝ) {g : E × ℝ → ℝ}
    (hg : Measurable g) :
    fluidLiveMean M s (g ∘ encode) =
      (∫ p in {p | RandomRank.rank π L p < r s}, g p ∂(π.prod unitDraw)) / r s := by
  rw [fluidLiveMean_eq_setIntegral, ← h.setIntegral_cut (r s) hg]
  rfl

/-- The same identity for a mark of the state alone. -/
theorem fluidLiveMean_state (h : RandomEncoding M π L encode G) (s : ℝ) {f : E → ℝ}
    (hf : Measurable f) :
    fluidLiveMean M s (f ∘ fun x => (encode x).1) =
      (∫ p in {p | RandomRank.rank π L p < r s}, f p.1 ∂(π.prod unitDraw)) / r s :=
  h.fluidLiveMean_comp s (hf.comp measurable_fst)

/-- For nonnegative time the strict cut has mass `r s`, so the fluid live
mean is the expectation conditioned on the cut. Score atoms are allowed. -/
theorem fluidLiveMean_cond (h : RandomEncoding M π L encode G) {s : ℝ} (hs : 0 ≤ s)
    {g : E × ℝ → ℝ} (hg : Measurable g) :
    fluidLiveMean M s (g ∘ encode) =
      ∫ p, g p ∂(ProbabilityTheory.cond (π.prod unitDraw)
        {p | RandomRank.rank π L p < r s}) := by
  have hr : (π.prod unitDraw).real {p | RandomRank.rank π L p < r s} = r s :=
    randomRank_cut π h.measurable_score (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))
  rw [h.fluidLiveMean_comp s hg, ProbabilityTheory.cond, integral_smul_measure,
    ENNReal.toReal_inv, ← measureReal_def, hr, smul_eq_mul, div_eq_inv_mul]

/-- On the raw survivor rule and on its oracle, with the original row law,
one probability-one set carries every live smooth point, every birth and
every deletion into the good set at all finite indices. On that set the rank
identity and both comparisons hold for all pairs among these points. -/
theorem live (h : RandomEncoding M π L encode G) {κ : ℝ} (hκ : 0 < κ) (A : AdaptiveRule M)
    (hA : A = rawRule M κ ∨ A = rawOracleRule M κ) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ k,
      (∀ i, A.live n ω k i ∈ G) ∧ A.birth n ω (k+1) ∈ G ∧ A.deleted n ω (k+1) ∈ G :=
  raw_live_conull M hκ A hA h.measurableSet_good h.ae_good n

end RandomEncoding

variable [StandardBorelSpace E] (π : Measure E) [IsProbabilityMeasure π] {L : E → ℝ}

/-- Any smooth model with an independent uniform coordinate encodes every
standard Borel prior ordered by a measurable score through the randomized
rank. The score law may have atoms. -/
theorem exists_randomEncoding_of_uniform (M : Model d) (hM : HasUniform M)
    (hL : Measurable L) :
    ∃ (encode : Point d → E × ℝ) (G : Set (Point d)), RandomEncoding M π L encode G := by
  have hr := RandomRank.measurable_rank π hL
  obtain ⟨e, he, hmap, hrank⟩ := exists_encoding M hM (π.prod unitDraw) (RandomRank.rank π L) hr
    (RandomRank.map_rank π hL)
  have hp : MeasurePreserving e M.prior (π.prod unitDraw) := ⟨he, hmap⟩
  have hgood : ∀ᵐ x ∂M.prior, e x ∈ RandomRank.good π L :=
    hp.quasiMeasurePreserving.ae (RandomRank.ae_good π hL)
  refine ⟨e, e ⁻¹' RandomRank.good π L ∩ {x | RandomRank.rank π L (e x) = M.mass x}, hL, he,
    (he (RandomRank.measurableSet_good π hL)).inter
      (measurableSet_eq_fun (hr.comp he) M.measurable_mass), hmap, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hgood, hrank] with x hx hz using ⟨hx, hz⟩
  · exact fun x hx => hx.2
  · exact fun x hx => hx.1.1
  · intro x hx y hy
    have hc := RandomRank.rank_lt_iff π hL hx.1 hy.1
    rwa [show RandomRank.rank π L (e x) = M.mass x from hx.2,
      show RandomRank.rank π L (e y) = M.mass y from hy.2] at hc
  · intro x hx y hy
    have hc := RandomRank.rank_eq_iff π hL hx.1 hy.1
    rwa [show RandomRank.rank π L (e x) = M.mass x from hx.2,
      show RandomRank.rank π L (e y) = M.mass y from hy.2] at hc

/-- The plane witness with the requested attempt count carries the encoding. -/
theorem exists_randomEncoding (hL : Measurable L) {t : ℕ} (ht : 0 < t) :
    ∃ (encode : Point 2 → E × ℝ) (G : Set (Point 2)),
      RandomEncoding (witness t ht) π L encode G :=
  exists_randomEncoding_of_uniform π (witness t ht) (plane_uniform ht) hL

/-- The representation for adaptive Gaussian auxiliary rows on a prior with
score atoms, with every conclusion stated directly. One measurable conull set
of smooth points serves the rank identity and both comparisons for all pairs.
The integral identities hold for every measurable mark of the state. On both
raw rows one probability-one set carries all live points, births and
deletions into the conull set. The auxiliary coordinate is a function of the
smooth point, with no statement about its law after a proposal. -/
theorem exists_randomTargetEncoding (hL : Measurable L) {t : ℕ} (ht : 0 < t) :
    ∃ (encode : Point 2 → E × ℝ) (G : Set (Point 2)),
      Measurable encode ∧ MeasurableSet G ∧
      (witness t ht).prior.map encode = π.prod unitDraw ∧
      (witness t ht).prior.map (fun x => (encode x).1) = π ∧
      (∀ᵐ x ∂(witness t ht).prior, x ∈ G) ∧
      (∀ x ∈ G, RandomRank.rank π L (encode x) = (witness t ht).mass x) ∧
      (∀ x ∈ G, (encode x).2 ∈ Ioo (0 : ℝ) 1) ∧
      (∀ x ∈ G, ∀ y ∈ G, ((witness t ht).mass x < (witness t ht).mass y ↔
        L (encode y).1 < L (encode x).1 ∨
          (L (encode x).1 = L (encode y).1 ∧ 0 < RandomRank.atom π L (L (encode x).1) ∧
            (encode x).2 < (encode y).2))) ∧
      (∀ x ∈ G, ∀ y ∈ G, ((witness t ht).mass x = (witness t ht).mass y ↔
        L (encode x).1 = L (encode y).1 ∧
          (RandomRank.atom π L (L (encode x).1) = 0 ∨ (encode x).2 = (encode y).2))) ∧
      (∀ f : E → ℝ, Measurable f →
        (∫ x, f (encode x).1 ∂(witness t ht).prior = ∫ y, f y ∂π) ∧
        (∀ s : ℝ, fluidLiveMean (witness t ht) s (fun x => f (encode x).1) =
          (∫ p in {p | RandomRank.rank π L p < r s}, f p.1 ∂(π.prod unitDraw)) / r s) ∧
        (∀ s : ℝ, 0 ≤ s → fluidLiveMean (witness t ht) s (fun x => f (encode x).1) =
          ∫ p, f p.1 ∂(ProbabilityTheory.cond (π.prod unitDraw)
            {p | RandomRank.rank π L p < r s}))) ∧
      ∀ (κ : ℝ), 0 < κ → ∀ A : AdaptiveRule (witness t ht),
        A = rawRule (witness t ht) κ ∨ A = rawOracleRule (witness t ht) κ → ∀ n : ℕ,
          ∀ᵐ ω ∂runLaw (witness t ht).toSamplerData n, ∀ k,
            (∀ i, A.live n ω k i ∈ G) ∧ A.birth n ω (k+1) ∈ G ∧ A.deleted n ω (k+1) ∈ G := by
  obtain ⟨e, G, h⟩ := exists_randomEncoding π hL ht
  exact ⟨e, G, h.measurable_encode, h.measurableSet_good, h.map_prior, h.map_state, h.ae_good,
    h.rank_eq, h.coordinate_mem, h.mass_lt_iff, h.mass_eq_iff, fun f hf =>
      ⟨h.integral_comp hf, fun s => h.fluidLiveMean_state s hf,
        fun s hs => h.fluidLiveMean_cond hs (hf.comp measurable_fst)⟩,
    fun _ hκ A hA n => h.live hκ A hA n⟩

end ParticleReview.Conull
