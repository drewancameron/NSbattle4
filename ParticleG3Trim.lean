module

public import ParticleG3Decrement
import all ParticleFamilyTrim

/-! # G3. Transferring a weighted parent mark to the strict cut

The total's subtraction at the seed uses a mark of the seed itself. This
version of the trim estimate omits the proposal product. The weights may
depend on the revealed deletion order and all previous events.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
    {t B : ℝ}

/-- The comparison includes the change of denominator from N−1 to N. -/
def parentTrimError (n k : ℕ) (ω : Noise M.toSamplerData n) (W : Label n → ℝ)
    (g : Point d → ℝ) :=
  (∑ a, W a * (population n / (n+1:ℝ) * familySurvivor S n k a ω g -
    familyRecord S n k a ω (cutTest M (r (familyGrid n k)) g))) / population n

theorem measurable_parentTrimError (n k : ℕ) {W : Label n → Noise M.toSamplerData n → ℝ}
    {g : Point d → ℝ} (hW : ∀ a, Measurable[deletionSigma M.toSamplerData n k] (W a))
    (hg : Measurable g) :
    Measurable (fun ω => parentTrimError S n k ω (fun a => W a ω) g) := by
  have hf : Measurable (cutTest M (r (familyGrid n k)) g) :=
    Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) hg measurable_const
  have hle := (deletionSigma_le_completed_succ M.toSamplerData n k).trans
    ((completedFiltration M.toSamplerData n).le _)
  refine (Finset.measurable_fun_sum _ fun a _ => ((hW a).mono hle le_rfl).mul ?_).div_const _
  exact (((measurable_survivorSum_deletion S n k a hg).mono hle le_rfl).const_mul _).sub
    ((measurable_familyRecord S n k a hf).mono ((completedFiltration M.toSamplerData n).le _) le_rfl)

theorem parentTrim_small (hrev : S.Reversible) (ht : 0 ≤ t) (hB : 0 ≤ B)
    (W : ∀ n, ℕ → Label n → Noise M.toSamplerData n → ℝ)
    (f : ℕ → ℕ → Point d → ℝ)
    (hW : ∀ n k, k < completed n t → ∀ a, Measurable[deletionSigma M.toSamplerData n k] (W n k a))
    (bW : ∀ n k, k < completed n t → ∀ a ω, |W n k a ω| ≤ B * familyRecordCount S n k a ω)
    (hf : ∀ n k, k < completed n t → Measurable (f n k))
    (bf : ∀ n k, k < completed n t → ∀ x, |f n k x| ≤ B) :
    FamilySmall M (fun n ω => (∑ k ∈ Finset.range (completed n t),
      parentTrimError S n k ω (fun a => W n k a ω) (f n k)) / population n) := by
  obtain ⟨R,hR,hr⟩ := family_weighted_rate S hrev ht hB
  let X n k := fun ω => parentTrimError S n k ω (fun a => W n k a ω) (f n k)
  let μ := runLaw M.toSamplerData
  have hs (n k) (hk : k < completed n t) :
      Integrable (X n k) (μ n) ∧
      (∫ ω, |X n k ω| ∂μ n) ≤ R/Real.sqrt (Real.sqrt (population n)) := by
    apply hr n _ (familyGrid_mem ht hk.le) _ (measurable_parentTrimError S n k (hW n k hk) (hf n k hk))
    intro ω
    let b := r (familyGrid n k)
    obtain ⟨he,hu⟩ := survivor_record_error S n k ω (bf n k hk) b
    refine ⟨fun a => W n k a ω,fun a => population n / (n+1:ℝ) * familySurvivor S n k a ω (f n k) -
      familyRecord S n k a ω (cutTest M b (f n k)),rfl,?_,?_,?_⟩
    · exact fun a => (bW n k hk a ω).trans
        (mul_le_mul_of_nonneg_left (familyRecordCount_mono S n a ω hk.le) hB)
    · exact fun a => (he a).trans
        (mul_le_mul_of_nonneg_left (familyRecordCount_mono S n a ω hk.le) (by positivity))
    · rw [familyGrid,completed_grid]
      exact hu
  let Z n := fun ω => (∑ k ∈ Finset.range (completed n t), |X n k ω|) / population n
  have hi n k (hk : k ∈ Finset.range (completed n t)) := (hs n k (Finset.mem_range.mp hk)).1.abs
  refine ⟨Z,fun n => (integrable_finsetSum _ (hi n)).div_const _,?_,?_⟩
  · have hpop : Tendsto population atTop atTop :=
      tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
    have hlim : Tendsto (fun n => (t*R)/Real.sqrt (Real.sqrt (population n))) atTop (𝓝 0) :=
      (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hpop)).const_div_atTop _
    refine squeeze_zero (fun n => integral_nonneg fun ω => div_nonneg
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by unfold population; positivity))
      (fun n => ?_) hlim
    have hN : 0 < population n := by unfold population; positivity
    unfold Z
    rw [integral_div,integral_finsetSum _ (hi n)]
    apply (div_le_div_of_nonneg_right (Finset.sum_le_sum fun k hk =>
      (hs n k (Finset.mem_range.mp hk)).2) hN.le).trans
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_range]
    have hK : (completed n t : ℝ) ≤ population n*t := Nat.floor_le (mul_nonneg hN.le ht)
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hK
      (by positivity : 0 ≤ R/Real.sqrt (Real.sqrt (population n)))) hN.le).trans_eq
        (by field_simp)
  · intro n ω
    have hN : 0 < population n := by unfold population; positivity
    rw [abs_div,abs_of_pos hN]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs ..) hN.le

end ParticleReview
