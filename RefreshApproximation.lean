module

public import RefreshRecursion
public import RefreshTests
public import WordApproximation
import FluidWeakEquation
import BirthSourceMoments

/-! # Determining words and source evaluations on scheduled rows (G3.20) -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- The initial fluctuation and the interpolated, deletion-centred innovations. -/
def interpolatedSource (n : ℕ) (f : Point d → ℝ) (ω : Noise M.toSamplerData n) (t : ℝ) : ℝ :=
  Real.sqrt (population n) * (S.liveMean n ω 0 f - ∫ x, f x ∂M.prior) +
    Real.sqrt (population n) * S.birthNoiseAt n f t ω

private theorem tendsto_cutTest_from_below {M : Model d} {a : ℕ → ℝ} {v : ℝ}
    (ha : ∀ j, a j ≤ v) (ht : Tendsto a atTop (𝓝 v))
    {g : ℕ → Point d → ℝ} {f : Point d → ℝ} (x : Point d)
    (hg : Tendsto (fun j => g j x) atTop (𝓝 (f x))) :
    Tendsto (fun j => cutTest M (a j) (g j) x) atTop (𝓝 (cutTest M v f x)) := by
  by_cases h : M.mass x < v
  · simp only [cutTest, h, ↓reduceIte]
    apply hg.congr'
    filter_upwards [ht.eventually_const_lt h] with j hj
    simp [hj]
  · simp only [cutTest, h, ↓reduceIte]
    apply tendsto_nhds_of_eventually_eq
    exact Filter.Eventually.of_forall fun j => by simp [not_lt.mpr ((ha j).trans (le_of_not_gt h))]

private theorem tendsto_wordTest_decode {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) {α : Type*} (v : α → Icc (0 : ℝ) 1)
    (q : Icc (0 : ℝ) 1 → ℕ → α) (hle : ∀ a j, (v (q a j)).val ≤ a)
    (ht : ∀ a, Tendsto (fun j => (v (q a j)).val) atTop (𝓝 a.val)) (w : List WordOp) (x : Point d) :
    Tendsto (fun j => refreshWordTest M S.moves f ((encodeWord (fun a => q a j) w).map (decodeWordOp v)) x)
      atTop (𝓝 (refreshWordTest M S.moves f w x)) := by
  induction w generalizing x with
  | nil => exact tendsto_const_nhds
  | cons op w ih =>
    have hw j := refreshWordTest_measurable_bound M S.moves S.markov_moves hf hb ((encodeWord (fun a => q a j) w).map (decodeWordOp v))
    cases op with
    | cut a => exact tendsto_cutTest_from_below (M := M) (hle a) (ht a) x (ih x)
    | inflow a =>
      apply tendsto_cutTest_from_below (M := M) (hle a) (ht a)
      exact tendsto_refreshProduct_from_below M S.moves S.markov_moves (hle a) (ht a) (fun j => (hw j).1) (fun j => (hw j).2) ih x

/-- G3.20 for an entire finite word. The convergence includes every point of
each cutoff shell, for the actual strict values of the test. -/
theorem tendsto_refreshWordTest_approx {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (w : List WordOp) (x : Point d) :
    Tendsto (fun j => refreshWordTest M S.moves f ((rationalWordApprox j w).map RationalWordOp.toWordOp) x)
      atTop (𝓝 (refreshWordTest M S.moves f w x)) :=
  S.tendsto_wordTest_decode hf hb castWordMass rationalWordMass
    (fun a => (rationalWordMass_from_below a).2.1) (fun a => (rationalWordMass_from_below a).2.2) w x

/-- Every prescribed cut is kept fixed. All other cuts are approximated from
below with the same sequence at each occurrence in the word. -/
theorem tendsto_refreshWordTest_withFixed {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (A : Set (Icc (0 : ℝ) 1)) (w : List WordOp) (x : Point d) :
    Tendsto (fun j => refreshWordTest M S.moves f
      ((encodeWord (fun a => wordMassApproxWithFixed A a j) w).map (decodeWordOp Subtype.val)) x)
      atTop (𝓝 (refreshWordTest M S.moves f w x)) :=
  S.tendsto_wordTest_decode hf hb Subtype.val (wordMassApproxWithFixed A)
    (fun a => (wordMassApproxWithFixed_from_below A a).1)
    (fun a => (wordMassApproxWithFixed_from_below A a).2) w x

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
  have hpred (i : ℕ) : Tendsto (fun j => survivorRefreshMean M S.moves (S.live n ω i) (ω.2 i).1 (G (u j)))
      atTop (𝓝 (survivorRefreshMean M S.moves (S.live n ω i) (ω.2 i).1 (G z))) := by
    unfold survivorRefreshMean
    dsimp only
    apply Tendsto.div_const
    apply tendsto_finsetSum
    intro q _
    exact tendsto_refreshProduct_from_below M S.moves S.markov_moves (fun _ => le_rfl)
      tendsto_const_nhds (fun j => hG (u j)) (fun j => hb (u j)) hp _
  have hI (i : ℕ) : Tendsto (fun j => S.birthInnovation n i (G (u j)) ω) atTop
      (𝓝 (S.birthInnovation n i (G z) ω)) := (hp _).sub (hpred i)
  have hS (i : ℕ) : Tendsto (fun j => S.birthNoiseSum n (G (u j)) i ω) atTop
      (𝓝 (S.birthNoiseSum n (G z) i ω)) := tendsto_finsetSum _ fun i _ => hI i
  have hinit : Tendsto (fun j => S.liveMean n ω 0 (G (u j))) atTop (𝓝 (S.liveMean n ω 0 (G z))) :=
    (tendsto_finsetSum Finset.univ fun i _ => hp (ω.1 i)).div_const _
  exact (((hinit.sub (h M.prior)).const_mul _).add
    ((((hS (completed n t)).add ((hI (completed n t)).const_mul _)).div_const _).const_mul _))


theorem tendsto_centeredRecord_of_pointwise (n : ℕ)
    {ι : Type*} {G : ι → Point d → ℝ} (hG : ∀ i, Measurable (G i))
    {B : ℝ} (hb : ∀ i x, |G i x| ≤ B) {u : ℕ → ι} {z : ι}
    (hp : ∀ x, Tendsto (fun j => G (u j) x) atTop (𝓝 (G z x)))
    (ω : Noise M.toSamplerData n) {t : ℝ} (_ht : 0 ≤ t) :
    Tendsto (fun j => S.centeredRecord n ω t (G (u j))) atTop
      (𝓝 (S.centeredRecord n ω t (G z))) := by
  have hfluid : Tendsto (fun j => fluidRecordMean M t (G (u j))) atTop
      (𝓝 (fluidRecordMean M t (G z))) := by
    simp_rw [← integral_fluidRecordLaw]
    exact tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun j => (hG _).aestronglyMeasurable) (integrable_const _)
      (fun j => ae_of_all _ (hb (u j))) (ae_of_all _ hp)
  have hinit : Tendsto (fun j => S.liveMean n ω 0 (G (u j))) atTop (𝓝 (S.liveMean n ω 0 (G z))) :=
    (tendsto_finsetSum Finset.univ fun i _ => hp (ω.1 i)).div_const _
  have hrec : Tendsto (fun j => S.recordMean n ω (completed n t) (G (u j))) atTop
      (𝓝 (S.recordMean n ω (completed n t) (G z))) :=
    hinit.add ((tendsto_finsetSum _ fun i _ => hp (S.birth n ω (i+1))).div_const _)
  have hat : Tendsto (fun j => S.recordAt n ω t (G (u j))) atTop (𝓝 (S.recordAt n ω t (G z))) := by
    unfold recordAt
    dsimp only
    split_ifs
    · exact hrec
    · exact hrec.add (((hp _).const_mul _).div_const _)
  exact (hat.sub hfluid).const_mul _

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

end NestedSampling.RefreshSchedule
