module

public import ParticleLateMatrix
public import ParticleLateLaw
import BackwardNoiseVector

/-! # Joint late totals, actual covariance and fitted contrasts

Every coordinate can have its own observation rule on one row. The
estimator for a contrast uses its combined mark at one common late
index. Neither invertibility nor a distinctness condition is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {n : ℕ} {f : Point d → ℝ} {A B C η : ℝ}
open ProbabilityTheory EvidenceBounds
variable {S : RefreshSchedule M} {g : Point d → ℝ}
  {X Y : ∀ n, Noise M.toSamplerData n → ℝ} {a : ℕ} {F : Fin a → Point d → ℝ}
  {V : ∀ n, Noise M.toSamplerData n → Fin a → ℝ}

private theorem matrix_positive (hrev : S.Reversible) (hf : ∀ i, BB (F i))
    (hv : ∀ i, LateApprox S (F i) (fun n ω => V n ω i)) :
    (lateMatrix S F).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    have hs := lateScale hrev hf hv
    apply tendsto_nhds_unique (hs.covariance j i)
    exact (hs.covariance i j).congr fun _ => by rw [covariance_comm]
  · intro c
    have hp := ge_of_tendsto' (lateQuadratic hrev hf hv c) (fun n =>
      mul_nonneg (by unfold population; positivity) (variance_nonneg _ _))
    simp only [star_trivial,dotProduct,Matrix.mulVec,Finset.mul_sum]
    refine hp.trans_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    ring

theorem lateContrast (hrev : S.Reversible) (hf : ∀ i, BB (F i))
    (hv : ∀ i, LateApprox S (F i) (fun n ω => V n ω i))
    (c : Fin a → ℝ) {J : EventRule M} (hm : ∀ n, Measurable (J n))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ J n ω) :
    LateMarkLimits S (fun x => ∑ i, c i * F i x) (fun n ω => ∑ i, c i * V n ω i)
      J (∑ i, ∑ j, c i * c j * lateMatrix S F i j) := by
  obtain ⟨hg,hy⟩ := late_linear hf hv c
  obtain ⟨v,h⟩ := hy.marked hrev hg.meas hg.bound.choose_spec hm hl
  rwa [← tendsto_nhds_unique h.variance (lateQuadratic hrev hf hv c)]

theorem lateJointCLT (hrev : S.Reversible) (hf : ∀ i, BB (F i))
    (hv : ∀ i, LateApprox S (F i) (fun n ω => V n ω i)) :
    let K := lateMatrix S F
    let m := fun i => ∫ x, F i x ∂M.prior
    let W := fun n ω i => Real.sqrt (population n) * (V n ω i - m i)
    K.PosSemidef ∧ ReportScale M V m K ∧
      TendstoInDistribution (fun n ω => WithLp.toLp 2 (W n ω)) atTop id
        (runLaw M.toSamplerData) (multivariateGaussian 0 K) := by
  intro K m W
  have hk := matrix_positive hrev hf hv
  refine ⟨hk,lateScale hrev hf hv,gaussianVector_clt_of_projections _ W
    (fun n i => ((((hv i).1 n).sub_const _).const_mul _).aemeasurable) K hk ?_⟩
  intro c
  obtain ⟨hg,hy⟩ := late_linear hf hv c
  obtain ⟨v,_,_,hd,_,ht⟩ := hy.clt hrev hg.meas hg.bound.choose_spec
  have hi (i) : Integrable (F i) M.prior :=
    Integrable.of_bound (hf i).meas.aestronglyMeasurable (hf i).bound.choose
      (ae_of_all _ (hf i).bound.choose_spec)
  have he : (fun n ω => ∑ i, c i * W n ω i) = fun n ω => Real.sqrt (population n) *
      ((∑ i, c i * V n ω i) - ∫ x, ∑ i, c i * F i x ∂M.prior) := by
    funext n ω
    rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
    simp only [W,m,integral_const_mul,← Finset.sum_sub_distrib,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [he,← tendsto_nhds_unique ht (lateQuadratic hrev hf hv c)]
  exact hd

/-- A finite list on the original Gaussian row. The rule of each
coordinate may vary between a diverging horizon, an uncapped shrinking
stop, any other uniformly late index, or the infinite sum. -/
theorem gaussian_late_joint (M : Model d) (F : Fin a → Point d → ℝ) (hf : ∀ i, BB (F i))
    (V : ∀ n, Noise M.toSamplerData n → Fin a → ℝ)
    (hv : ∀ i, (∀ n ω, V n ω i = infiniteTotal (.gaussian M) (F i) n ω) ∨
      ∃ k : EventRule M, (∀ n, Measurable (k n)) ∧
        (∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ k n ω) ∧
        ∀ n ω, V n ω i = markedTotal M n ω (k n ω) (F i)) :
    let K := lateMatrix (.gaussian M) F
    let m := fun i => ∫ x, F i x ∂M.prior
    let W := fun n ω i => Real.sqrt (population n) * (V n ω i - m i)
    K.PosSemidef ∧ ReportScale M V m K ∧
      TendstoInDistribution (fun n ω => WithLp.toLp 2 (W n ω)) atTop id
        (runLaw M.toSamplerData) (multivariateGaussian 0 K) ∧
      ∀ (c : Fin a → ℝ) {J : EventRule M}, (∀ n, Measurable (J n)) →
        (∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ J n ω) →
        LateMarkLimits (.gaussian M) (fun x => ∑ i, c i * F i x)
          (fun n ω => ∑ i, c i * V n ω i) J (∑ i, ∑ j, c i * c j * K i j) := by
  have h (i) : LateApprox (.gaussian M) (F i) (fun n ω => V n ω i) := by
    have u := gaussian_uniformLate M (hf i).meas (hf i).bound.choose_spec
    rcases hv i with he | ⟨k,hm,hl,he⟩
    · simp_rw [he]
      exact u.infinite (hf i).meas (hf i).bound.choose_spec
    · simp_rw [he]
      simpa only [gaussian_gridTotal] using u.index (hf i).meas (hf i).bound.choose_spec hm hl
  obtain ⟨hp,hs,hd⟩ := lateJointCLT (RefreshSchedule.gaussian_reversible M) hf h
  exact ⟨hp,hs,hd,fun c {_} => lateContrast (RefreshSchedule.gaussian_reversible M) hf h c⟩

end ParticleReview.Shrinking
