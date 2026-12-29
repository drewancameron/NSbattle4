module

public import ParticleAdaptiveInnovation
public import ParticleAdaptiveRecords
public import RefreshApproximation
public import WordApproximation
import FluidWeakEquation
import BirthSourceMoments

/-! # Countable determination of source evaluations on predictable rows (G3.20) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
open NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

/-- Cumulative errors of the deletion-history predictions, before division by N. -/
def birthNoiseSum (n : ℕ) (f : Point d → ℝ) (k : ℕ)
    (ω : Noise M.toSamplerData n) : ℝ := ∑ j ∈ Finset.range k, S.birthInnovation n j f ω

/-- Interpolated innovations in record units, with the full N denominator. -/
def birthNoiseAt (n : ℕ) (f : Point d → ℝ) (t : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  (S.birthNoiseSum n f (completed n t) ω +
    (population n * t - completed n t) * S.birthInnovation n (completed n t) f ω) / population n

/-- The initial fluctuation and the interpolated, deletion-centred innovations. -/
def interpolatedSource (n : ℕ) (f : Point d → ℝ) (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  Real.sqrt (population n) * (S.liveMean n ω 0 f - ∫ x, f x ∂M.prior) +
    Real.sqrt (population n) * S.birthNoiseAt n f t ω

theorem tendsto_interpolatedSource_of_pointwise (n : ℕ)
    {ι : Type*} {G : ι → Point d → ℝ} (hG : ∀ i, Measurable (G i))
    {B : ℝ} (hb : ∀ i x, |G i x| ≤ B) {u : ℕ → ι} {z : ι}
    (hp : ∀ x, Tendsto (fun j => G (u j) x) atTop (𝓝 (G z x))) (ω : Noise M.toSamplerData n) (t : ℝ) :
    Tendsto (fun j => S.interpolatedSource n (G (u j)) ω t) atTop
      (𝓝 (S.interpolatedSource n (G z) ω t)) := by
  have h (μ : Measure (Point d)) [IsFiniteMeasure μ] :
      Tendsto (fun j => ∫ x, G (u j) x ∂μ) atTop (𝓝 (∫ x, G z x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ => B) (fun j => (hG _).aestronglyMeasurable)
      (integrable_const _) (fun j => ae_of_all μ (hb (u j))) (ae_of_all μ hp)
  have hpred (i : ℕ) : Tendsto (fun j => S.predict n i (G (u j)) ω)
      atTop (𝓝 (S.predict n i (G z) ω)) := by
    simp_rw [S.predict_eq_integral n i (hG _) (hb _)]
    exact h _
  have hI (i : ℕ) : Tendsto (fun j => S.birthInnovation n i (G (u j)) ω) atTop
      (𝓝 (S.birthInnovation n i (G z) ω)) := (hp _).sub (hpred i)
  have hS (i : ℕ) : Tendsto (fun j => S.birthNoiseSum n (G (u j)) i ω) atTop
      (𝓝 (S.birthNoiseSum n (G z) i ω)) := tendsto_finsetSum _ fun i _ => hI i
  have hinit : Tendsto (fun j => S.liveMean n ω 0 (G (u j))) atTop (𝓝 (S.liveMean n ω 0 (G z))) :=
    (tendsto_finsetSum Finset.univ fun i _ => hp (ω.1 i)).div_const _
  exact (((hinit.sub (h M.prior)).const_mul _).add
    ((((hS (completed n t)).add ((hI (completed n t)).const_mul _)).div_const _).const_mul _))


def sourceNumerator (n : ℕ) (f : Point d → ℝ) (k : ℕ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  (∑ i : Label n, (f (ω.1 i) - ∫ x, f x ∂M.prior)) + S.birthNoiseSum n f k ω

/-- One pair of knot indices and one interpolation weight work simultaneously
for all tests and all noise realizations on the physical horizon. -/
theorem interpolatedSource_common_knots (n : ℕ) (H : ℝ) :
    let J := ⌈population n * H⌉₊
    ∃ (i j : ClockInterval H → Fin (J+1)) (a : ClockInterval H → ℝ),
    (∀ t, a t ∈ Icc (0:ℝ) 1) ∧ ∀ (f : Point d → ℝ) ω (t : ClockInterval H), S.interpolatedSource n f ω t =
      (1-a t) * (S.sourceNumerator n f (i t) ω / Real.sqrt (population n)) +
      a t * (S.sourceNumerator n f (j t) ω / Real.sqrt (population n)) := by
  intro J
  let N := population n
  have hN : 0 < N := by dsimp [N,population]; positivity
  let i (t : ClockInterval H) : Fin (J+1) := ⟨completed n t,Nat.lt_succ_of_le
    ((Nat.floor_le_ceil _).trans (Nat.ceil_mono (mul_le_mul_of_nonneg_left t.2.2 hN.le)))⟩
  let j (t : ClockInterval H) : Fin (J+1) := ⟨⌈N*(t:ℝ)⌉₊,Nat.lt_succ_of_le
    (Nat.ceil_mono (mul_le_mul_of_nonneg_left t.2.2 hN.le))⟩
  let a (t : ClockInterval H) := N*(t:ℝ) - completed n t
  refine ⟨i,j,a,fun t => ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le t.2.1)),
    (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)).le⟩,?_⟩
  intro f ω t
  let m := ∫ x, f x ∂M.prior
  let Y := S.birthNoiseSum n f
  let I := ∑ k : Label n, (f (ω.1 k) - m)
  have hb' := Real.sqrt_pos.mpr hN
  have hsq := Real.sq_sqrt hN.le
  have scale (x : ℝ) : Real.sqrt N * (x/N) = x / Real.sqrt N := by
    field_simp; nlinarith only [congrArg (x * ·) hsq]
  have hinit : S.liveMean n ω 0 f - m = I/N := by
    change (∑ i : Label n, f (ω.1 i)) / N - m = (∑ i : Label n, (f (ω.1 i)-m))/N
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Label,Fintype.card_fin,nsmul_eq_mul]
    dsimp only [N,population]; push_cast; field_simp
  change Real.sqrt N * (S.liveMean n ω 0 f - m) + Real.sqrt N * ((Y (completed n t) ω +
    a t * S.birthInnovation n (completed n t) f ω)/N) = (1-a t)*((I+Y (completed n t) ω)/Real.sqrt N) +
      a t *((I + Y ⌈N*(t:ℝ)⌉₊ ω)/Real.sqrt N)
  rw [hinit,scale,scale]
  by_cases he : ⌈N*(t:ℝ)⌉₊ = completed n t
  · have hi := Nat.le_ceil (N*(t:ℝ))
    rw [he] at hi
    have h0 : a t = 0 := sub_eq_zero.mpr (hi.antisymm (Nat.floor_le (mul_nonneg hN.le t.2.1)))
    simp [h0,add_div]
  · have hc : ⌈N*(t:ℝ)⌉₊ = completed n t + 1 := by
      have h₁ := Nat.floor_le_ceil (N*(t:ℝ))
      have h₂ := Nat.ceil_le_floor_add_one (N*(t:ℝ))
      change ⌈N*(t:ℝ)⌉₊ ≠ ⌊N*(t:ℝ)⌋₊ at he
      change ⌈N*(t:ℝ)⌉₊ = ⌊N*(t:ℝ)⌋₊ + 1
      omega
    rw [hc]
    simp only [Y,birthNoiseSum,Finset.sum_range_succ]
    ring

/-- On the physical horizon the source is a convex interpolation of finitely many knots. -/
theorem interpolatedSource_knots (n : ℕ) (f : Point d → ℝ) (H : ℝ) :
    let J := ⌈population n * H⌉₊
    ∃ (i j : ClockInterval H → Fin (J+1)) (a : ClockInterval H → ℝ),
    (∀ t, a t ∈ Icc (0:ℝ) 1) ∧ ∀ ω (t : ClockInterval H), S.interpolatedSource n f ω t =
      (1-a t) * (S.sourceNumerator n f (i t) ω / Real.sqrt (population n)) +
      a t * (S.sourceNumerator n f (j t) ω / Real.sqrt (population n)) := by
  obtain ⟨i,j,a,ha,he⟩ := S.interpolatedSource_common_knots n H
  exact ⟨i,j,a,ha,he f⟩

/-- Borel measurability of the exact source supremum, including its fractional last cell. -/
theorem measurable_interpolatedSource_sup (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {f : Point d → ℝ} (hf : Measurable f) {B : ℝ} (hb : ∀ z, |f z| ≤ B) :
    Measurable (supError H (S.interpolatedSource n f)) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  obtain ⟨i,j,a,ha,he⟩ := S.interpolatedSource_knots n f H
  have hS (k : ℕ) : Measurable (S.birthNoiseSum n f k) :=
    Finset.measurable_fun_sum _ fun j _ =>
      (S.measurable_birthInnovation_completed n j f hf ⟨B,hb⟩).mono
        ((completedFiltration M.toSamplerData n).le _) le_rfl
  have hm (k : ℕ) : Measurable (S.sourceNumerator n f k) :=
    (Finset.measurable_fun_sum Finset.univ fun i _ => ((hf.comp ((measurable_pi_apply i).comp measurable_fst)).sub_const _)).add
      (hS k)
  have hgrid : Measurable (fun ω (k : Fin (⌈population n*H⌉₊+1)) => S.sourceNumerator n f k ω / Real.sqrt (population n)) :=
    Measurable.of_eval fun k => (hm k).div_const _
  change Measurable (fun ω => ⨆ t : ClockInterval H, |S.interpolatedSource n f ω t|)
  simp_rw [he]
  exact (measurable_grid_sup i j a ha).comp hgrid

/-- The actual single-test source is bounded uniformly over the full Borel unit ball. -/
theorem abs_interpolatedSource_unit_le (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ} (hf : ∀ x, |f x| ≤ 1) :
    |S.interpolatedSource n f ω t| ≤ 2 * Real.sqrt (population n) * (1+t) := by
  let N := population n
  let k := completed n t
  let θ := N*t-k
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hθ : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le ht))
  have hi : |S.liveMean n ω 0 f| ≤ 1 := by
    change |(∑ i : Label n, f (ω.1 i)) / N| ≤ 1
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => hf (ω.1 i))).trans_eq
      (by simp [N,population,Label]))
  have hp : |∫ x, f x ∂M.prior| ≤ 1 := by
    simpa using norm_integral_le_of_norm_le_const (f := f) (μ := M.prior) (C := 1) (ae_of_all _ hf)
  have hb (j) : |S.birthInnovation n j f ω| ≤ 2 := by simpa using S.abs_birthInnovation_le n j f hf ω
  have hsum : |S.birthNoiseSum n f k ω| ≤ (k:ℝ)*2 :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hb j).trans_eq (by simp))
  have hnoise : |S.birthNoiseAt n f t ω| ≤ 2*t := by
    change |(S.birthNoiseSum n f k ω + θ * S.birthInnovation n k f ω) / N| ≤ _
    rw [abs_div,abs_of_pos hN,div_le_iff₀ hN]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg hθ]
    apply (add_le_add hsum (mul_le_mul_of_nonneg_left (hb k) hθ)).trans
    dsimp [θ]; linarith
  unfold interpolatedSource
  apply (abs_add_le ..).trans
  simp only [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hbase := (abs_sub ..).trans (add_le_add hi hp)
  exact (add_le_add (mul_le_mul_of_nonneg_left hbase (Real.sqrt_nonneg _))
    (mul_le_mul_of_nonneg_left hnoise (Real.sqrt_nonneg _))).trans_eq (by ring)

theorem le_source_sup_unit (n : ℕ) (ω : Noise M.toSamplerData n) {H t : ℝ}
    (ht : t ∈ Icc 0 H) {f : Point d → ℝ} (hB : ∀ x, |f x| ≤ 1) :
    |S.interpolatedSource n f ω t| ≤ supError H (S.interpolatedSource n f) ω := by
  apply le_ciSup (f := fun u : ClockInterval H => |S.interpolatedSource n f ω u|) _ (⟨t,ht⟩ : ClockInterval H)
  exact ⟨2*Real.sqrt (population n)*(1+H),forall_mem_range.mpr fun s =>
    (S.abs_interpolatedSource_unit_le n ω s.2.1 hB).trans (by gcongr; exact s.2.2)⟩

/-- An everywhere pointwise determining subfamily recovers the source supremum
on every run, including the endpoint of the observed time interval. -/
theorem sourceSup_eq_of_pointwise (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {ι q : Type*} [Nonempty ι] [Nonempty q] {G : ι → Point d → ℝ}
    (hG : ∀ i, Measurable (G i)) (hb : ∀ i x, |G i x| ≤ 1)
    (r : q → ι) (happrox : ∀ i, ∃ u : ℕ → q, ∀ x,
      Tendsto (fun j => G (r (u j)) x) atTop (𝓝 (G i x))) (ω : Noise M.toSamplerData n) :
    (⨆ i, supError H (S.interpolatedSource n (G i)) ω) =
      ⨆ a, supError H (S.interpolatedSource n (G (r a))) ω := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let U i := supError H (S.interpolatedSource n (G i)) ω
  have hS i : U i ≤ 2 * Real.sqrt (population n) * (1+H) :=
    ciSup_le fun t => (S.abs_interpolatedSource_unit_le n ω t.2.1 (hb i)).trans (by gcongr; exact t.2.2)
  change (⨆ i, U i) = ⨆ a, U (r a)
  apply le_antisymm
  · apply ciSup_le
    intro i
    obtain ⟨u, hu⟩ := happrox i
    apply ciSup_le
    intro t
    apply le_of_tendsto (S.tendsto_interpolatedSource_of_pointwise n hG hb
      (u := fun j => r (u j)) hu ω t).abs
    exact Eventually.of_forall fun j => (S.le_source_sup_unit n ω t.2 (hb _)).trans
      (le_ciSup (f := fun a => U (r a)) ⟨_,forall_mem_range.mpr fun a => hS (r a)⟩ (u j))
  · exact ciSup_le fun a => le_ciSup (f := U) ⟨_,forall_mem_range.mpr hS⟩ (r a)

/-- Countable pointwise determination supplies the measurability used in G4.16. -/
theorem measurable_sourceSup_of_pointwise (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {ι q : Type*} [Nonempty ι] [Nonempty q] [Countable q] {G : ι → Point d → ℝ}
    (hG : ∀ i, Measurable (G i)) (hb : ∀ i x, |G i x| ≤ 1)
    (r : q → ι) (happrox : ∀ i, ∃ u : ℕ → q, ∀ x,
      Tendsto (fun j => G (r (u j)) x) atTop (𝓝 (G i x))) :
    Measurable (fun ω => ⨆ i, supError H (S.interpolatedSource n (G i)) ω) := by
  simp_rw [S.sourceSup_eq_of_pointwise n hH hG hb r happrox]
  exact Measurable.iSup fun a => S.measurable_interpolatedSource_sup n hH (hG (r a)) (hb (r a))

end ParticleReview.AdaptiveRule
