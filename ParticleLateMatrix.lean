module

public import ParticleLateLinear
public import ParticleAdaptiveReportScale

/-! # Limiting covariance of late totals

Polarization uses the limit of fixed-horizon variances for sums of marks.
The two actual totals need not have the same terminal event.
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

def lateMarkVariance (S : RefreshSchedule M) (f : Point d → ℝ) : ℝ :=
  limUnder atTop (fun l : ℕ => scheduledTotalVariance S l f)

def lateMatrix (S : RefreshSchedule M) (F : Fin a → Point d → ℝ) : Matrix (Fin a) (Fin a) ℝ :=
  fun i j => (lateMarkVariance S (fun x => F i x + F j x) - lateMarkVariance S (F i) -
    lateMarkVariance S (F j)) / 2

theorem LateApprox.variance (hx : LateApprox S f X) (hrev : S.Reversible) (hf : BB f) :
    Tendsto (fun n => population n * ProbabilityTheory.variance (X n) (runLaw M.toSamplerData n))
      atTop (𝓝 (lateMarkVariance S f)) := by
  obtain ⟨v,_,ht,_,_,hv⟩ := hx.clt hrev hf.meas hf.bound.choose_spec
  rwa [lateMarkVariance,ht.limUnder_eq]

theorem LateApprox.covariance (hx : LateApprox S f X) (hy : LateApprox S g Y)
    (hrev : S.Reversible) (hf : BB f) (hg : BB g) :
    Tendsto (fun n => population n * ProbabilityTheory.covariance (X n) (Y n)
      (runLaw M.toSamplerData n)) atTop
      (𝓝 ((lateMarkVariance S (fun x => f x + g x) - lateMarkVariance S f -
        lateMarkVariance S g) / 2)) := by
  have ha := (hx.add hy hf).variance hrev (hf.add hg)
  apply (((ha.sub (hx.variance hrev hf)).sub (hy.variance hrev hg)).div_const 2).congr
  intro n
  change (population n * ProbabilityTheory.variance (X n + Y n) (runLaw M.toSamplerData n) -
    _ - _) / 2 = _
  rw [variance_add (hx.2.1 n) (hy.2.1 n)]
  ring

theorem lateScale (hrev : S.Reversible) (hf : ∀ i, BB (F i))
    (hv : ∀ i, LateApprox S (F i) (fun n ω => V n ω i)) :
    ReportScale M V (fun i => ∫ x, F i x ∂M.prior) (lateMatrix S F) := by
  refine ⟨fun i => (hv i).2.1,fun i => ?_,fun i j =>
    (hv i).covariance (hv j) hrev (hf i) (hf j)⟩
  obtain ⟨_,_,_,_,hb,_⟩ := (hv i).clt hrev (hf i).meas (hf i).bound.choose_spec
  exact hb

theorem lateQuadratic (hrev : S.Reversible) (hf : ∀ i, BB (F i))
    (hv : ∀ i, LateApprox S (F i) (fun n ω => V n ω i)) (c : Fin a → ℝ) :
    Tendsto (fun n => population n * variance (fun ω => ∑ i, c i * V n ω i)
      (runLaw M.toSamplerData n)) atTop (𝓝 (∑ i, ∑ j, c i * c j * lateMatrix S F i j)) := by
  have hs := lateScale hrev hf hv
  apply (tendsto_finsetSum Finset.univ fun i _ =>
    tendsto_finsetSum Finset.univ fun j _ => (hs.covariance i j).const_mul (c i * c j)).congr
  intro n
  let U : Fin a → Noise M.toSamplerData n → ℝ := fun i ω => c i * V n ω i
  have he : (fun ω => ∑ i, c i * V n ω i) = ∑ i, U i := by
    funext ω
    rw [Finset.sum_apply]
  have hm (i) : MemLp (U i) 2 (runLaw M.toSamplerData n) := (hs.memLp i n).const_mul _
  rw [he,variance_sum hm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show U i = fun ω => c i * V n ω i from rfl,show U j = fun ω => c j * V n ω j from rfl,
    covariance_const_mul_left,covariance_const_mul_right]
  ring

end ParticleReview.Shrinking
