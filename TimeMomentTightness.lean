module

public import Challenge
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.UniformSpace.Ascoli
public import Mathlib.Tactic.FieldSimp

/-! # A fourth moment criterion for the interpolated sources in G3.48 -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace NestedSampling
namespace TimeGrid
variable {H : ℝ} (hH : 0 ≤ H)

/-- At level n we test at most 32^n adjacent increments, against a threshold A/2^n.
The fourth moment and the union bound then cost order 2^(-n). -/
def mesh (H : ℝ) (n : ℕ) : ℝ := (H+1) / 32^n

include hH in
lemma mesh_pos (n : ℕ) : 0 < mesh H n := by unfold mesh; positivity

def node (n j : ℕ) : ClockInterval H :=
  ⟨min H (j * mesh H n), le_min hH (mul_nonneg (Nat.cast_nonneg _) (mesh_pos hH n).le),
    min_le_left _ _⟩

def idx (t : ClockInterval H) (n : ℕ) := ⌊(t:ℝ) / mesh H n⌋₊

include hH in
lemma idx_spec (t : ClockInterval H) (n : ℕ) :
    idx t n * mesh H n ≤ (t:ℝ) ∧ (t:ℝ) < (idx t n + 1 : ℝ) * mesh H n := by
  exact ⟨(le_div_iff₀ (mesh_pos hH n)).mp
    (Nat.floor_le (div_nonneg t.2.1 (mesh_pos hH n).le)),
    (div_lt_iff₀ (mesh_pos hH n)).mp (Nat.lt_floor_add_one _)⟩

def approxTime (t : ClockInterval H) (n : ℕ) := node hH n (idx t n)

lemma approxTime_coe (t : ClockInterval H) (n : ℕ) :
    (approxTime hH t n : ℝ) = idx t n * mesh H n :=
  min_eq_right ((idx_spec hH t n).1.trans t.2.2)

lemma node_dist (n j : ℕ) :
    dist (node hH n j) (node hH n (j+1)) ≤ mesh H n := by
  rw [Subtype.dist_eq, Real.dist_eq]
  simp only [node, Nat.cast_add, Nat.cast_one]
  have hp := mesh_pos hH n
  rw [abs_le]
  simp only [min_def]; split_ifs <;> constructor <;> linarith

lemma node_end (n j : ℕ) (hj : 32^n ≤ j) : (node hH n j : ℝ) = H := by
  have hj' : (32:ℝ)^n ≤ j := by exact_mod_cast hj
  apply min_eq_left
  calc
    _ ≤ (32:ℝ)^n * mesh H n := by
      unfold mesh
      rw [mul_div_cancel₀ _ (by positivity : (32:ℝ)^n ≠ 0)]
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_right hj' (mesh_pos hH n).le

def good (A : ℝ) : Set C(ClockInterval H, ℝ) :=
  {f | f ⟨0,le_rfl,hH⟩ = 0 ∧ ∀ n j : ℕ, j < 32^n →
    dist (f (node hH n j)) (f (node hH n (j+1))) ≤ A / 2^n}

variable {A : ℝ} (hA : 0 ≤ A) {f : C(ClockInterval H, ℝ)} (hf : f ∈ good hH A)

include hf hA in
lemma steps (n i j : ℕ) :
    dist (f (node hH n i)) (f (node hH n j)) ≤ |(i:ℝ)-j| * (A / 2^n) := by
  wlog hij : i ≤ j generalizing i j
  · rw [dist_comm, abs_sub_comm]
    exact this j i (le_of_not_ge hij)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hij
  have h := dist_le_range_sum_of_dist_le (f := fun l => f (node hH n (i+l))) k
    (d := fun _ => A / 2^n) (by
      intro l _
      rw [← Nat.add_assoc]
      by_cases hl : i+l < 32^n
      · exact hf.2 _ _ hl
      have he : node hH n (i+l) = node hH n (i+l+1) :=
        Subtype.ext ((node_end hH n _ (le_of_not_gt hl)).trans
          (node_end hH n _ (by omega)).symm)
      rw [he, dist_self]
      positivity)
  simpa [abs_sub_comm (i:ℝ), sub_add_cancel_left, add_sub_cancel_left] using h

lemma tends (t : ClockInterval H) : Tendsto (approxTime hH t) atTop (𝓝 t) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (mesh H) atTop (𝓝 0) from
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
    (fun _ => dist_nonneg) ?_
  intro n
  change dist (approxTime hH t n) t ≤ _
  rw [Subtype.dist_eq, Real.dist_eq, approxTime_coe, abs_of_nonpos (sub_nonpos.mpr
    (idx_spec hH t n).1)]
  linarith [(idx_spec hH t n).2]


include hf hA in
lemma tail (t : ClockInterval H) (n : ℕ) :
    dist (f (approxTime hH t n)) (f t) ≤ 32 * A / 2^n := by
  refine dist_le_of_le_geometric_two_of_tendsto
    (f := fun i => f (approxTime hH t i)) ?_
    ((f.continuous.tendsto t).comp (tends hH t)) n
  intro k
  have e : mesh H k = 32 * mesh H (k+1) := by
    unfold mesh
    rw [pow_succ]
    field_simp
  have he : approxTime hH t k = node hH (k+1) (idx t k * 32) := by
    apply Subtype.ext
    rw [approxTime_coe]
    change _ = min H _
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, ← e, min_eq_right ((idx_spec hH t k).1.trans t.2.2)]
  change dist (f (approxTime hH t k)) _ ≤ _
  rw [he]
  refine (steps hH hA hf _ _ _).trans ?_
  have hb : |((idx t k * 32 : ℕ):ℝ) - idx t (k+1)| ≤ 32 := by
    apply le_of_mul_le_mul_right _ (mesh_pos hH (k+1))
    rw [← abs_of_pos (mesh_pos hH (k+1))]
    rw [← abs_mul, abs_of_pos (mesh_pos hH (k+1)), abs_le]
    push_cast
    obtain ⟨h1,h2⟩ := idx_spec hH t k
    rw [e] at h1 h2
    constructor <;> linarith [(idx_spec hH t (k+1)).1, (idx_spec hH t (k+1)).2, mesh_pos hH (k+1)]
  refine (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ A / 2^(k+1))).trans ?_
  rw [pow_succ]
  exact le_of_eq (by ring)

include hf hA in
lemma modulus (s t : ClockInterval H) (n : ℕ) (hst : dist s t < mesh H n) :
    dist (f s) (f t) ≤ 66*A / 2^n := by
  have hb : |(idx s n:ℝ) - idx t n| ≤ 2 := by
    apply le_of_mul_le_mul_right _ (mesh_pos hH n)
    rw [← abs_of_pos (mesh_pos hH n), ← abs_mul, abs_of_pos (mesh_pos hH n), abs_le]
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt] at hst
    obtain ⟨hs1,hs2⟩ := idx_spec hH s n
    obtain ⟨ht1,ht2⟩ := idx_spec hH t n
    constructor <;> linarith
  have middle : dist (f (approxTime hH s n)) (f (approxTime hH t n)) ≤ 2*(A/2^n) :=
    (steps hH hA hf n _ _).trans (mul_le_mul_of_nonneg_right hb (by positivity))
  refine (dist_triangle4_right _ _ (f (approxTime hH s n)) (f (approxTime hH t n))).trans ?_
  rw [dist_comm (f s), dist_comm (f t)]
  refine (add_le_add (add_le_add (tail hH hA hf s n) (tail hH hA hf t n)) middle).trans_eq ?_
  ring

include hA in
lemma compact : IsCompact (closure (good hH A)) := by
  have : T2Space (UniformOnFun (ClockInterval H) ℝ {K | IsCompact K}) :=
    UniformOnFun.t2Space_of_covering (eq_univ_iff_forall.mpr fun x =>
      mem_sUnion_of_mem (mem_singleton x) isCompact_singleton)
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun f : C(ClockInterval H, ℝ) => fun t => f t)
    (𝔖 := {K | IsCompact K}) (fun _ h => h)
    ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isClosedEmbedding ?_ ?_
  · intro K _
    apply Equicontinuous.equicontinuousOn
    intro t
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have h : Tendsto (fun n : ℕ => 66*A / 2^n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds hε)).exists
    exact ⟨mesh H n, mesh_pos hH n, fun s hs i =>
      (modulus hH hA i.2 t s n ((dist_comm _ _).trans_lt hs)).trans_lt hn⟩
  · intro K _ t _
    refine ⟨Metric.closedBall (0:ℝ) (66*A), isCompact_closedBall _ _, ?_⟩
    intro f hf
    have ht : dist t (⟨0,le_rfl,hH⟩ : ClockInterval H) < mesh H 0 := by
      rw [Subtype.dist_eq, Real.dist_eq]
      simp only [mesh, sub_zero, abs_of_nonneg t.2.1, pow_zero, div_one]
      linarith [t.2.2]
    change dist (f t) 0 ≤ _
    simpa only [hf.1, pow_zero, div_one] using modulus hH hA hf _ _ 0 ht


variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → C(ClockInterval H, ℝ)} {B : ℝ}

def bad (X : Ω → C(ClockInterval H, ℝ)) (A : ℝ) (n j : ℕ) : Set Ω :=
  {ω | A / 2^n < dist (X ω (node hH n j)) (X ω (node hH n (j+1)))}

lemma bad_le (hpos : 0 < A) (hB : 0 ≤ B)
    (h4 : ∀ s t : ClockInterval H, Integrable (fun ω => (X ω s - X ω t)^4) μ ∧
      (∫ ω, (X ω s - X ω t)^4 ∂μ) ≤ B * ((s:ℝ) - t)^2) (n j : ℕ) :
    μ (bad hH X A n j) ≤ ENNReal.ofReal (B*(H+1)^2 / A^4 / 2^n / 32^n) := by
  let s := node hH n j
  let t := node hH n (j+1)
  let T := {ω | (A / 2^n)^4 ≤ (X ω s - X ω t)^4}
  have hsub : bad hH X A n j ⊆ T := by
    intro ω hω
    change A / 2^n < dist (X ω s) (X ω t) at hω
    rw [Real.dist_eq] at hω
    change _ ≤ _
    simpa only [Even.pow_abs (by decide : Even 4)] using
      pow_le_pow_left₀ (by positivity) hω.le 4
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_mul_le_mul_left _ (show 0 < (A/2^n)^4 by positivity)
  refine (mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => by dsimp; positivity) (h4 s t).1 _).trans
    ((h4 s t).2.trans ?_)
  have hd : ((s:ℝ)-t)^2 ≤ (mesh H n)^2 := by
    rw [← sq_abs, ← Real.dist_eq]
    exact pow_le_pow_left₀ dist_nonneg (node_dist hH n j) 2
  refine (mul_le_mul_of_nonneg_left hd hB).trans_eq ?_
  have e : (32:ℝ)^n = (2^n)^5 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  unfold mesh
  rw [e]
  field_simp


lemma failure_le (hpos : 0 < A) (hB : 0 ≤ B) (h0 : ∀ ω, X ω ⟨0, le_rfl, hH⟩ = 0)
    (h4 : ∀ s t : ClockInterval H, Integrable (fun ω => (X ω s - X ω t)^4) μ ∧
      (∫ ω, (X ω s - X ω t)^4 ∂μ) ≤ B * ((s:ℝ) - t)^2) :
    μ (X ⁻¹' (closure (good hH A))ᶜ) ≤ ENNReal.ofReal (2*(B*(H+1)^2 / A^4)) := by
  let c := B*(H+1)^2 / A^4
  have hc : 0 ≤ c := by unfold c; positivity
  have hsub : X ⁻¹' (closure (good hH A))ᶜ ⊆
      ⋃ n : ℕ, ⋃ j ∈ Finset.range (32^n), bad hH X A n j := by
    intro ω hω
    by_contra hh
    apply hω
    refine subset_closure ⟨h0 ω, fun n j hj => le_of_not_gt fun he => hh ?_⟩
    exact mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj, he⟩⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  have hs : HasSum (fun n : ℕ => c / 2^n) (2*c) := by
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] using hasSum_geometric_two' (2*c)
  change _ ≤ ENNReal.ofReal (2*c)
  rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hs.summable]
  apply ENNReal.tsum_le_tsum
  intro n
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum (fun j _ => bad_le hH hpos hB h4 n j)).trans_eq ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_div_cancel₀ _ (by positivity : (32:ℝ)^n ≠ 0)]

end TimeGrid

/-- G3.48, innovation component. A uniform fourth moment bound on increments
of continuous interpolants starting at zero yields tightness in the uniform topology.
The probability space may vary with the row, and the horizon may be zero. -/
theorem isTightMeasureSet_of_fourth_increments {H : ℝ} (hH : 0 ≤ H)
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (X : ∀ n, Ω n → C(ClockInterval H, ℝ)) (hm : ∀ n, Measurable (X n))
    (h0 : ∀ n ω, X n ω ⟨0,le_rfl,hH⟩ = 0) {B : ℝ} (hB : 0 ≤ B)
    (h4 : ∀ n (s t : ClockInterval H), Integrable (fun ω => (X n ω s - X n ω t)^4) (μ n) ∧
      (∫ ω, (X n ω s - X n ω t)^4 ∂μ n) ≤ B * ((s:ℝ) - t)^2) :
    IsTightMeasureSet (Set.range fun n => (μ n).map (X n)) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨r,_,hr,hrε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  have h : Tendsto (fun a : ℝ => 2 * (B*(H+1)^2 / a^4)) atTop (𝓝 0) := by
    simpa using
      (tendsto_const_nhds (x := (2:ℝ))).mul ((tendsto_const_nhds (x := B*(H+1)^2)).div_atTop
        (tendsto_pow_atTop (by decide : 4 ≠ 0)))
  obtain ⟨A,hA,ha⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (h.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mp hr)))).exists
  refine ⟨_,TimeGrid.compact hH hA.le, ?_⟩
  rintro _ ⟨n,rfl⟩
  rw [Measure.map_apply (hm n) (TimeGrid.compact hH hA.le).isClosed.measurableSet.compl]
  exact (TimeGrid.failure_le hH hA hB (h0 n) (h4 n)).trans
    ((ENNReal.ofReal_le_ofReal ha.le).trans hrε.le)

end NestedSampling


