module

public import ParticleLateMark
public import EvidenceCovarianceRegular

/-! # Linear combinations of late observations

Coordinates may use different indices or the infinite deletion sum.
Only the approximating totals use the same deterministic time.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {n : ℕ} {f : Point d → ℝ} {A B C η : ℝ}
open EvidenceBounds
variable {S : RefreshSchedule M} {g : Point d → ℝ}
  {X Y : ∀ n, Noise M.toSamplerData n → ℝ}

theorem LateApprox.add (hx : LateApprox S f X) (hy : LateApprox S g Y) (hf : BB f) :
    LateApprox S (fun x => f x + g x) (fun n ω => X n ω + Y n ω) := by
  refine ⟨fun n => (hx.1 n).add (hy.1 n),fun n => (hx.2.1 n).add (hy.2.1 n),?_⟩
  intro ε hε
  filter_upwards [hx.2.2 _ (half_pos hε),hy.2.2 _ (half_pos hε)] with l hl hl'
  filter_upwards [hl,hl'] with n hn hn'
  have ht : MemLp (totalAt S l f n) 2 (runLaw M.toSamplerData n) :=
    MemLp.of_bound (measurable_totalAt S l hf.meas n).aestronglyMeasurable hf.bound.choose
      (ae_of_all _ fun ω => abs_gridTotal S hf.bound.choose_spec n ω _)
  let U (a : Point d → ℝ) (Z : Noise M.toSamplerData n → ℝ) :=
    fun ω => Real.sqrt (population n) * (Z ω - totalAt S l a n ω)
  have he : U (fun x => f x + g x) (fun ω => X n ω + Y n ω) = U f (X n) + U g (Y n) := by
    funext ω
    simp only [U,Pi.add_apply,totalAt,RefreshSchedule.liveMean,mul_add,Finset.sum_add_distrib,add_div]
    ring
  change lpNorm (U _ _) _ _ ≤ ε
  rw [he]
  have hm : MemLp (U f (X n)) 2 (runLaw M.toSamplerData n) := ((hx.2.1 n).sub ht).const_mul _
  exact (lpNorm_add_le hm (by norm_num)).trans ((add_le_add hn hn').trans_eq (add_halves ε))

theorem LateApprox.mul (hx : LateApprox S f X) (hf : BB f) (c : ℝ) :
    LateApprox S (fun x => c * f x) (fun n ω => c * X n ω) := by
  refine ⟨fun n => (hx.1 n).const_mul _,fun n => (hx.2.1 n).const_mul _,?_⟩
  intro ε hε
  have hc : 0 < |c|+1 := by positivity
  filter_upwards [hx.2.2 _ (div_pos hε hc)] with l hl
  filter_upwards [hl] with n hn
  have ht : MemLp (totalAt S l f n) 2 (runLaw M.toSamplerData n) :=
    MemLp.of_bound (measurable_totalAt S l hf.meas n).aestronglyMeasurable hf.bound.choose
      (ae_of_all _ fun ω => abs_gridTotal S hf.bound.choose_spec n ω _)
  let U := fun ω => Real.sqrt (population n) * (X n ω - totalAt S l f n ω)
  have hm : MemLp U 2 (runLaw M.toSamplerData n) := ((hx.2.1 n).sub ht).const_mul _
  have he : (fun ω => Real.sqrt (population n) * (c * X n ω -
      totalAt S l (fun x => c * f x) n ω)) = c • U := by
    funext ω
    simp only [U,Pi.smul_apply,smul_eq_mul,totalAt,RefreshSchedule.liveMean,
      mul_left_comm (eventWeight _ _) c,← Finset.mul_sum]
    ring
  rw [he,lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs]
  exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) hn lpNorm_nonneg hc.le).trans
    (mul_div_cancel₀ ε hc.ne').le

theorem late_linear {a : ℕ} {F : Fin a → Point d → ℝ} (hf : ∀ i, BB (F i))
    {V : ∀ n, Noise M.toSamplerData n → Fin a → ℝ}
    (hv : ∀ i, LateApprox S (F i) (fun n ω => V n ω i)) (c : Fin a → ℝ) :
    BB (fun x => ∑ i, c i * F i x) ∧
    LateApprox S (fun x => ∑ i, c i * F i x) (fun n ω => ∑ i, c i * V n ω i) := by
  suffices ∀ s : Finset (Fin a), BB (fun x => ∑ i ∈ s, c i * F i x) ∧
      LateApprox S (fun x => ∑ i ∈ s, c i * F i x) (fun n ω => ∑ i ∈ s, c i * V n ω i)
      from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨BB.const _,fun _ => measurable_const,fun _ => memLp_const _,?_⟩
    intro ε hε
    exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => by
      simpa [totalAt,RefreshSchedule.liveMean] using hε.le
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hb := (BB.const (c i)).mul (hf i)
    exact ⟨hb.add ih.1,((hv i).mul (hf i) (c i)).add ih.2 hb⟩

end ParticleReview.Shrinking
