module

public import ParticleGrowingMesh
public import BirthFiniteCLT
import all DirectBirthBracket
import all BirthFiniteVariance

/-! # Deterministic birth variances for a finite chronological projection

G2T.19–21. The covariance of two coordinates is accumulated up to their
earlier terminal time. Every child in one completed batch uses the same
right endpoint. Summing over slots before division by N gives the weight p.
Initialization is separate from this calculation. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Growing
variable {d m n : ℕ} {H : ℝ}

/-- Regroup the per-child comparison variances by batch. The child at
index ℓ belongs to batch ℓ / width + 1, with ℓ starting at zero. -/
theorem sum_chronological (k : Width n) (J : ℕ) (v : ℕ → ℝ) :
    (∑ l ∈ Finset.range (J * width k), v (l / width k)) =
      width k * ∑ j ∈ Finset.range J, v j := by
  have hk : 0 < width k := Nat.succ_pos _
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ v J, mul_add (width k : ℝ)]
    congr 1
    calc
      _ = ∑ _i ∈ Finset.range (width k), v J := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (Finset.mem_range.mp hi),
          Nat.zero_add]
      _ = _ := by simp [nsmul_eq_mul]

/-- Mask the coordinates which have finished. Clamping extends every
test to unused indices without imposing hypotheses outside [0,H]. -/
def projectionTest (k : Width n) (hH : 0 ≤ H) (t : Fin m → ClockInterval H)
    (f : Fin m → ℝ → Point d → ℝ) (a : Fin m → ℝ) (j : ℕ) (x : Point d) : ℝ :=
  ∑ i, (if j < completed k (t i) then a i else 0) *
    f i (projIcc 0 H hH (time k (j+1))) x

def projectionVariance (M : Model d) (k : Width n) (hH : 0 ≤ H)
    (t : Fin m → ClockInterval H) (f : Fin m → ℝ → Point d → ℝ) (a : Fin m → ℝ) (j : ℕ) : ℝ :=
  testCov (fluidLiveMean M (projIcc 0 H hH (time k (j+1))))
    (projectionTest k hH t f a j) (projectionTest k hH t f a j)

theorem measurable_projectionTest (k : Width n) (hH : 0 ≤ H) (t : Fin m → ClockInterval H)
    (f : Fin m → ℝ → Point d → ℝ) (hf : ∀ i s, s ∈ Icc 0 H → Measurable (f i s))
    (a : Fin m → ℝ) (j : ℕ) : Measurable (projectionTest k hH t f a j) :=
  Finset.measurable_sum _ fun i _ => (hf i _ (projIcc 0 H hH (time k (j+1))).2).const_mul _

theorem abs_projectionTest_le (k : Width n) (hH : 0 ≤ H) (t : Fin m → ClockInterval H)
    (f : Fin m → ℝ → Point d → ℝ) {B : ℝ} (hb : ∀ i s, s ∈ Icc 0 H → ∀ x, |f i s x| ≤ B)
    (a : Fin m → ℝ) (j : ℕ) (x : Point d) :
    |projectionTest k hH t f a j x| ≤ ∑ i, |a i| * |B| := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  apply mul_le_mul _ ((hb i _ (projIcc 0 H hH (time k (j+1))).2 x).trans (le_abs_self _))
    (abs_nonneg _) (abs_nonneg _)
  split <;> simp

theorem projectionVariance_bounds (M : Model d) (k : Width n) (hH : 0 ≤ H)
    (t : Fin m → ClockInterval H) (f : Fin m → ℝ → Point d → ℝ)
    (hf : ∀ i s, s ∈ Icc 0 H → Measurable (f i s))
    {B : ℝ} (hb : ∀ i s, s ∈ Icc 0 H → ∀ x, |f i s x| ≤ B) (a : Fin m → ℝ) (j : ℕ) :
    projectionVariance M k hH t f a j ∈ Icc 0 ((∑ i, |a i| * |B|)^2) :=
  fluidLiveVariance_bounds M hH _ (measurable_projectionTest k hH t f hf a j)
    (abs_projectionTest_le k hH t f hb a j)

theorem projectionVariance_sum_eq (M : Model d) (k : Width n) (hH : 0 ≤ H)
    (t : Fin m → ClockInterval H) (f : Fin m → ℝ → Point d → ℝ)
    (hf : ∀ i s, s ∈ Icc 0 H → Measurable (f i s))
    {B : ℝ} (hb : ∀ i s, s ∈ Icc 0 H → ∀ x, |f i s x| ≤ B) (a : Fin m → ℝ) :
    fraction k * (∑ l ∈ Finset.range (completed k H), projectionVariance M k hH t f a l) =
      ∑ i, ∑ j, a i * a j * (fraction k *
        ∑ l ∈ Finset.range (completed k (min (t i : ℝ) (t j))),
          testCov (fluidLiveMean M (time k (l+1))) (f i (time k (l+1))) (f j (time k (l+1)))) := by
  let J i := completed k (t i)
  let b l i := if l < J i then a i else 0
  let V l i j := testCov (fluidLiveMean M (time k (l+1))) (f i (time k (l+1))) (f j (time k (l+1)))
  have he l (hl : l ∈ Finset.range (completed k H)) :
      projectionVariance M k hH t f a l = ∑ i, ∑ j, b l i * b l j * V l i j := by
    let q := projIcc 0 H hH (time k (l+1))
    have hq : (q:ℝ) = time k (l+1) :=
      congrArg Subtype.val (projIcc_of_mem hH
        ⟨time_nonneg k _, time_succ_le_of_lt_completed k (Finset.mem_range.mp hl)⟩)
    have h := fluidLiveVariance_linearCombination M hH q (b l) (fun i => f i q)
      (fun i => hf i _ q.2) (fun i => ⟨B,hb i _ q.2⟩)
    refine h.trans ?_
    simp only [V, hq]
  rw [Finset.sum_congr rfl he,
    sum_masked_prefix _ J (fun i => completed_mono k (t i).2.2) a V]
  simp only [(completed_mono k).map_min,J,Finset.mul_sum,V]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun l _ => mul_left_comm ..

variable (M : Model d) (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0))
include hp

/-- Uniform in the endpoint of a single pair of curves. -/
theorem covariance_mesh_uniform (hH : 0 ≤ H) (f g : ℝ → Point d → ℝ)
    (hf : ∀ s ∈ Icc 0 H, Measurable (f s)) (hg : ∀ s ∈ Icc 0 H, Measurable (g s))
    {B : ℝ} (bf : ∀ s ∈ Icc 0 H, ∀ x, |f s x| ≤ B) (bg : ∀ s ∈ Icc 0 H, ∀ x, |g s x| ≤ B)
    (uf : UniformTimeTest H f) (ug : UniformTimeTest H g) {ε : ℝ} (hε : 0 < ε) :
    let V s := testCov (fluidLiveMean M s) (f s) (g s)
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 H,
      |fraction (K n) * ∑ l ∈ Finset.range (completed (K n) t), V (time (K n) (l+1)) -
        ∫ s in 0..t, V s| < ε :=
  mesh_uniform K hp hH (continuousOn_event_covariance M hH f g hf hg bf bg uf ug) hε

theorem projectionVariance_limit (hH : 0 ≤ H)
    (t : Fin m → ClockInterval H) (f : Fin m → ℝ → Point d → ℝ)
    (hf : ∀ i s, s ∈ Icc 0 H → Measurable (f i s))
    {B : ℝ} (hb : ∀ i s, s ∈ Icc 0 H → ∀ x, |f i s x| ≤ B)
    (uf : ∀ i, UniformTimeTest H (f i)) (a : Fin m → ℝ) :
    Tendsto (fun n => fraction (K n) * ∑ l ∈ Finset.range (completed (K n) H),
      projectionVariance M (K n) hH t f a l) atTop (𝓝 (finiteBirthVariance M t f a)) := by
  simp_rw [fun n => projectionVariance_sum_eq M (K n) hH t f hf hb a]
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  apply Tendsto.const_mul
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [covariance_mesh_uniform M K hp hH (f i) (f j) (hf i) (hf j) (hb i) (hb j)
    (uf i) (uf j) hε] with n hn
  rw [Real.dist_eq]
  exact hn (min (t i : ℝ) (t j)) ⟨le_min (t i).2.1 (t j).2.1, (min_le_left ..).trans (t i).2.2⟩

/-- Variance sum in the order in which the children are revealed.
Every batch contributes width k copies of its one-child variance. -/
theorem chronologicalVariance_limit (hH : 0 ≤ H)
    (t : Fin m → ClockInterval H) (f : Fin m → ℝ → Point d → ℝ)
    (hf : ∀ i s, s ∈ Icc 0 H → Measurable (f i s))
    {B : ℝ} (hb : ∀ i s, s ∈ Icc 0 H → ∀ x, |f i s x| ≤ B)
    (uf : ∀ i, UniformTimeTest H (f i)) (a : Fin m → ℝ) :
    Tendsto (fun n => (∑ l ∈ Finset.range (completed (K n) H * width (K n)),
      projectionVariance M (K n) hH t f a (l / width (K n))) / population n)
      atTop (𝓝 (finiteBirthVariance M t f a)) := by
  refine (projectionVariance_limit M K hp hH t f hf hb uf a).congr fun n => ?_
  rw [sum_chronological, fraction, div_mul_eq_mul_div]

end ParticleReview.Growing
