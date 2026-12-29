module

public import ParticleFloorWords
public import ParticleFloorMesh
public import ParticleFloorTail
import ParticleFloorIntegrable
import all ParticleAdaptiveVariation

/-! # Gaussian walk family with a covariance floor

A single representative covers the outer region by comparing both walks
to the identity. In the ball, variation is Lipschitz with a constant
depending only on the lower spectral bound, dimension and attempt count. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set Filter
open scoped MatrixOrder Matrix.Norms.L2Operator Topology
namespace ParticleReview
variable {d : ℕ} (M : Model d) {m : ℝ}

abbrev covarianceFloor (d : ℕ) (m : ℝ) :=
  Ici (m • (1 : Matrix (Fin d) (Fin d) ℝ))

theorem floorFamily_exists (hm : 0 < m) :
    ∃ W : FloorWalkFamily M (covarianceFloor d m), ∀ p, W.schedule p = gaussianSchedule M p.val := by
  let θ := 1 / (2 * ((d:ℝ)+2))
  have ht : 0 < θ := by unfold θ; positivity
  have ht' : θ ≤ 1 := by unfold θ; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hi : MemLp (floorWeight M θ) 2 M.prior := by
    apply (memLp_two_iff_integrable_sq (measurable_floorWeight M θ).aestronglyMeasurable).mpr
    simp only [floorWeight_pow]
    apply integrable_floorWeight M (by positivity)
    unfold θ
    push_cast
    field_simp
    norm_num
  obtain ⟨n,C,hC,hT⟩ := floor_walk_tail M hm ⟨ht,ht'⟩
  obtain ⟨r,K,hK,G,hG⟩ := floorSet_mesh (s := covarianceFloor d m) nonempty_Ici n
  let D := (M.T:ℝ) * (2*d/m)
  have hD : 0 ≤ D := by unfold D; positivity
  let e := fun x => 2 + D*K + 2*C*floorWeight M θ x
  have he (x) : 0 ≤ 2*C*floorWeight M θ x :=
    mul_nonneg (by positivity) (floorWeight_pos M θ x).le
  have he' (x) : 0 ≤ e x := add_nonneg (by positivity) (he x)
  have hmem : MemLp e 2 M.prior := (memLp_const _).add (hi.const_mul (2*C))
  let δ := fun j : ℕ => Real.sqrt (1 / ((j:ℝ)+1))
  have hδ (j) : 0 ≤ δ j := Real.sqrt_nonneg _
  refine ⟨{
    schedule := fun p => gaussianSchedule M p.val
    reversible := fun p => gaussianSchedule_reversible M p.val
    rank := r
    K := lpNorm e 2 M.prior
    K_nonneg := lpNorm_nonneg
    error := fun j => δ j • e
    error_meas := fun j => measurable_const.mul (measurable_const.add
      (measurable_const.mul (measurable_floorWeight M θ)))
    error_nonneg := fun j x => mul_nonneg (hδ j) (he' x)
    error_mem := fun j => hmem.const_smul (δ j)
    error_norm := ?_
    error_limit := ?_
    net := G
    approx := ?_ },fun _ => rfl⟩
  · intro j
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (hδ j),mul_comm]
  · intro x
    simpa [δ] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).sqrt.mul_const (e x)
  · intro j p
    obtain ⟨i,h⟩ := hG j p
    refine ⟨i,fun a f hf hb x => ?_⟩
    let q := G j i
    let U := fun b : covarianceFloor d m => refreshProduct M (gaussianSchedule M b.val).moves a f x
    change |U p - U q| ≤ δ j * e x
    rw [mul_comm]
    rcases h with h | h | ⟨hp,hq⟩
    · subst j
      have hU (b : covarianceFloor d m) : |U b| ≤ 1 :=
        abs_refreshProduct_le M _ (gaussianSchedule M b.val).markov_moves a hb x
      simp only [δ,Nat.cast_zero,zero_add,div_one,Real.sqrt_one,mul_one]
      refine (abs_sub _ _).trans ((add_le_add (hU _) (hU _)).trans ?_)
      unfold e
      linarith [he x,mul_nonneg hD hK]
    · have hp : |U p - U q| ≤ D * ‖p.val-q.val‖ := by
        unfold U D
        rw [gaussianSchedule_moves,gaussianSchedule_moves,mul_assoc]
        exact gaussian_replicate_change M hm p.property q.property a hf hb M.T x
      refine hp.trans ((mul_le_mul_of_nonneg_left h hD).trans ?_)
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by unfold e; linarith [he x]) (hδ j)
    · refine (abs_sub_le _ (f x) _).trans ?_
      rw [abs_sub_comm (f x)]
      refine (add_le_add (hT j p.val p.property hp a f hf hb x)
        (hT j q.val q.property hq a f hf hb x)).trans ?_
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (hδ j)
      unfold e
      linarith [mul_nonneg hD hK]

def floorGaussianWalkFamily (hm : 0 < m) : FloorWalkFamily M (covarianceFloor d m) :=
  (floorFamily_exists M hm).choose

theorem floorGaussianWalkFamily_schedule (hm : 0 < m) (p : covarianceFloor d m) :
    (floorGaussianWalkFamily M hm).schedule p = gaussianSchedule M p.val :=
  (floorFamily_exists M hm).choose_spec p

end ParticleReview
