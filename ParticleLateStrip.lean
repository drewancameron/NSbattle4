module

public import ParticleLateRegular
public import RefreshPriorRedraw
public import ParticleUncappedCopy
import RefreshEnvelope

/-! # Checking the late cutoff estimate one proposal at a time

Uniform control of proposal mass on half-open rank intervals near
zero suffices. Identity factors are allowed separately because their
destination may hit an atom but their step never changes the test. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {D v q : ℝ}

def RankStripBound (M : Model d) (D : ℝ) (R : Kernel (Point d) (Point d)) : Prop :=
  R = Kernel.id ∨ ∀ l u : ℝ, 0 ≤ l → l ≤ u → u ≤ r 1 → ∀ x,
    (R x).real (M.mass ⁻¹' Ico l u) ≤ D * (u-l)

private theorem ordered_strip (Rs : List (Kernel (Point d) (Point d)))
    (hRs : ∀ R ∈ Rs, IsMarkovKernel R) (hs : ∀ R ∈ Rs, RankStripBound M D R)
    (hd : 0 ≤ D) (hv : v ∈ Icc 0 (r 1)) (hq : q ∈ Icc 0 (r 1))
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1) (x : Point d) :
    |refreshProduct M Rs q f x - refreshProduct M Rs v f x| ≤
      (Rs.length : ℝ) * (2*D) * |q-v| := by
  induction Rs generalizing x with
  | nil => simp [refreshProduct]
  | cons R Rs ih =>
    obtain ⟨hR,hRs⟩ := List.forall_mem_cons.mp hRs
    obtain ⟨h,hrest⟩ := List.forall_mem_cons.mp hs
    let F := fun a => refreshProduct M Rs a f
    have hm a : Measurable (F a) := measurable_refreshProduct M Rs hRs _ hf
    have hb a := abs_refreshProduct_le M Rs hRs a bf
    have h₁ : |refreshStep M R q (F q) x - refreshStep M R v (F q) x| ≤ 2*D*|q-v| := by
      rcases h with h|h
      · subst R
        simp only [refreshStep,Kernel.id_apply,integral_dirac,ite_self,sub_self,abs_zero]
        positivity
      have hi := h (min q v) (max q v) (le_min hq.1 hv.1)
        ((min_le_left ..).trans (le_max_left ..)) (max_le hq.2 hv.2) x
      rw [max_sub_min_eq_abs,abs_sub_comm] at hi
      refine (abs_refreshStep_sub_le_strip M R
        ⟨min_le_left q v,le_max_left q v⟩ ⟨min_le_right q v,le_max_right q v⟩
        (hm q) (hb q) x).trans ?_
      linarith
    let G := fun a y => if M.mass y < v then F a y else F a x
    have hg a : Integrable (G a) (R x) := by
      refine .of_bound (Measurable.ite (measurableSet_lt M.measurable_mass measurable_const)
        (hm a) measurable_const).aestronglyMeasurable 1 (ae_of_all _ fun y => ?_)
      unfold G
      split <;> exact hb a _
    have h₂ : |refreshStep M R v (F q) x - refreshStep M R v (F v) x| ≤
        (Rs.length : ℝ) * (2*D) * |q-v| := by
      change |(∫ y, G q y ∂R x) - ∫ y, G v y ∂R x| ≤ _
      rw [← integral_sub (hg q) (hg v)]
      have ht (y) : ‖G q y - G v y‖ ≤ (Rs.length : ℝ) * (2*D) * |q-v| := by
        unfold G
        split <;> exact ih hRs hrest _
      simpa using norm_integral_le_of_norm_le_const (μ := R x)
        (f := fun y => G q y - G v y) (ae_of_all _ ht)
    exact (abs_sub_le _ (refreshStep M R v (F q) x) _).trans
      ((add_le_add h₁ h₂).trans_eq (by rw [List.length_cons]; push_cast; ring))

theorem scheduleBound_of_strips (S : RefreshSchedule M) (hrev : S.Reversible)
    (hd : 0 ≤ D) (hs : ∀ i, RankStripBound M D (S.kernel i)) :
    ScheduleBound S (max (M.T * (2*D)) (4 / r 1)) := by
  have hr : 0 < r 1 := Real.exp_pos _
  refine ⟨hrev,lt_of_lt_of_le (by positivity) (le_max_right ..),?_⟩
  intro v q hv hv' hq f hf bf x
  rcases le_total q (r 1) with ha|ha
  · have hw : ∀ R ∈ S.moves, RankStripBound M D R := by
      intro R hR
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hR
      exact hs i
    have hu := ordered_strip S.moves S.markov_moves hw hd ⟨hv,by linarith⟩ ⟨hq,ha⟩ hf bf x
    rw [S.length_moves] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (abs_nonneg _))
  apply (abs_sub ..).trans
  apply (add_le_add (abs_refreshProduct_le M S.moves S.markov_moves q bf x)
    (abs_refreshProduct_le M S.moves S.markov_moves v bf x)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (abs_nonneg _))
  rw [div_mul_eq_mul_div,le_div_iff₀ hr]
  linarith [le_abs_self (q-v)]

theorem priorRedraw_scheduleBound (M : Model d) :
    ScheduleBound (.priorRedraw M) (max (M.T * (2*1:ℝ)) (4 / r 1)) := by
  apply scheduleBound_of_strips _ (RefreshSchedule.priorRedraw_reversible M) zero_le_one
  intro i
  right
  intro l u _ hlu _ x
  change M.prior.real (M.mass ⁻¹' Ico l u) ≤ _
  rw [← map_measureReal_apply M.measurable_mass measurableSet_Ico,M.map_mass,
    measureReal_restrict_apply measurableSet_Ico]
  apply (measureReal_mono inter_subset_left (by simp)).trans
  simp [Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr hlu)]

theorem pureCopy_scheduleBound (M : Model d) :
    ScheduleBound (pureCopy M) (max (M.T * (2*0:ℝ)) (4 / r 1)) :=
  scheduleBound_of_strips _ (pureCopy_reversible M) le_rfl (fun _ => Or.inl rfl)

end ParticleReview.Shrinking
