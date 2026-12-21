module

public import ParticleG3Cut
public import ParticleG3CutDrift
public import ParticleG3Error
import all ParticleFamilyTerminal
import all ParticleFamilyEndpoint
import all ParticleFamilyProduct

/-! # G3. Terminal replacement for a cut in a mixed product

The multiplier can see the entire stream. The terminal mean error is handled
only here, after summing the predictable increments in the auxiliary process.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {t H B C : ℝ} {f : Point d → ℝ} {U : ℝ → Point d → ℝ}

private theorem cut_history_small (hrev : S.Reversible) (ht : 0 ≤ t) (hH : t ≤ H)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ C)
    (W : ∀ n, Label n → Noise M.toSamplerData n → ℝ)
    (hW : ∀ n a, Measurable (W n a))
    (bW : ∀ n a ω, |W n a ω| ≤ B * familyRecordCount S n (completed n H) a ω) :
    FamilySmall M (fun n ω => (∑ a, W n a ω * (familyLive S n (completed n t) a ω f -
      familyRecord S n (completed n t) a ω (cutTest M (r t) f))) / population n) := by
  have hmax : 0 ≤ max B C := ((abs_nonneg _).trans (bf 0)).trans (le_max_right ..)
  obtain ⟨R,_,hr⟩ := terminal_slot S hrev (ht.trans hH) hmax
  have hi n := hr n t ⟨ht,hH⟩ f hf (fun x => (bf x).trans (le_max_right ..)) (W n) (hW n)
    (fun a ω => (bW n a ω).trans (mul_le_mul_of_nonneg_right (le_max_left ..)
      (zero_le_one.trans (familyRecordCount_bounds S n _ a ω).1)))
  have hpop : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  exact FamilySmall.of_limit (fun n => (hi n).1)
    (squeeze_zero (fun _ => integral_nonneg fun _ => abs_nonneg _) (fun n => (hi n).2)
      ((Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hpop)).const_div_atTop R))

private theorem cut_endpoint_small (h : FamilyCurve S t U C) (hH : t ≤ H)
    (W : ∀ n, Label n → Noise M.toSamplerData n → ℝ)
    (bW : ∀ n a ω, |W n a ω| ≤ B * familyRecordCount S n (completed n H) a ω) :
    FamilySmall M (fun n ω => (∑ a, W n a ω * (familyRecord S n (completed n t) a ω (U t) -
      familyRecord S n (completed n t) a ω (U (familyGrid n (completed n t))))) / population n) := by
  apply (familySmall_mesh S (h.time.trans hH) (B*C)).mono
  intro n ω
  have hN : 0 < population n := by unfold population; positivity
  rw [abs_div,abs_of_pos hN]
  apply (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans ?_) hN.le).trans_eq
    (show (∑ a, B*C/population n * familyRecordCount S n (completed n H) a ω ^ 2) /
      population n = _ by rw [← Finset.mul_sum,mul_div_assoc]; rfl)
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul]
  have hw := bW n a ω
  exact (mul_le_mul hw (endpoint_record S h hH n ω a).2.2 (abs_nonneg _)
    ((abs_nonneg _).trans hw)).trans_eq (by ring)

private theorem cut_mean_small (hrev : S.Reversible) (ht : 0 ≤ t) (hH : t ≤ H)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ C)
    (W : ∀ n, Label n → Noise M.toSamplerData n → ℝ)
    (bW : ∀ n a ω, |W n a ω| ≤ B * familyRecordCount S n (completed n H) a ω) :
    FamilySmall M (fun n ω => (∑ a, W n a ω *
      ((S.liveMean n ω (completed n t) f - fluidLiveMean M t f) *
        seedControl S n (completed n t) a ω)) / population n) := by
  apply (g3Small_liveMean S hrev ht hH hf bf (B*(1+2*t))).mono
  intro n ω
  let X := supError t (fun ω s => S.liveMean n ω (completed n s) f - fluidLiveMean M s f) ω
  have hX : |S.liveMean n ω (completed n t) f - fluidLiveMean M t f| ≤ X :=
    le_ciSup ((liveMean_uniform S hrev ht hf bf).1 n ω) (⟨t,ht,le_rfl⟩ : ClockInterval t)
  have hN : 0 < population n := by unfold population; positivity
  have hK : completed n t ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left hH hN.le)
  rw [abs_div,abs_of_pos hN,familyEnvelope,← mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ hN.le
  apply (Finset.abs_sum_le_sum_abs ..).trans
  refine Finset.sum_le_sum fun a _ => ?_
  rw [abs_mul,abs_mul]
  have hw := bW n a ω
  have hq := (seedControl_bound S ht n (completed n t) le_rfl a ω).trans
    (mul_le_mul_of_nonneg_left (familyRecordCount_mono S n a ω hK) (by positivity))
  exact (mul_le_mul hw (mul_le_mul hX hq (abs_nonneg _) ((abs_nonneg _).trans hX))
    (by positivity) ((abs_nonneg _).trans hw)).trans_eq (by unfold X; ring)

/-- G3 for one moving cut at a deterministic terminal time. The linear term
is tested against predictable weights. The terminal product comparison
permits arbitrary measurable weights from a larger fixed horizon. -/
theorem g3Slot_cut (hrev : S.Reversible) (ht : 0 ≤ t) (hf : Measurable f)
    (bf : ∀ x, |f x| ≤ C) :
    ∃ D, G3Slot S t (fun s => refreshBackward M S.moves s t (cutTest M (r t) f))
      D (fun n k a ω => cutScore S n k a ω f) := by
  let U s := refreshBackward M S.moves s t (cutTest M (r t) f)
  let m := fluidLiveMean M t f
  obtain ⟨h,he⟩ := familyCurve_cut S ht hf bf le_rfl
  have hm (s) (hs : s ∈ Icc 0 t) : fluidLiveMean M s (U s) = m :=
    fluidLiveMean_backward_cut S hrev hs.1 hs.2 hf bf
  refine ⟨cutDecrement S U m,ht,response_curve S ht le_rfl hf bf,
    measurable_cutDecrement S h m,
    ⟨_,add_nonneg h.pos (show 0 ≤ 2*|m| by positivity),cutDecrement_bound S h m⟩,?_,?_⟩
  · intro W B _ hW bW
    obtain ⟨g,_⟩ := familyCurve_cut S ht hf bf (le_max_left _ B)
    exact cutDecrement_weighted_small S hrev g hm W hW (fun n j hj a ω =>
      (bW n j hj a ω).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
        (zero_le_one.trans (familyRecordCount_bounds S n j a ω).1)))
  · intro H hH W B _ hW bW
    have h₁ := cut_history_small S hrev ht hH hf bf W hW bW
    have h₂ := cut_endpoint_small S h hH W bW
    have h₃ := cut_mean_small S hrev ht hH hf bf W bW
    apply ((h₁.add h₂).sub h₃).congr
    intro n ω
    rw [← add_div,← sub_div,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [he,g3Path_cut_eq S ht hm n _ le_rfl a ω,cutScore]
    unfold U m
    ring

end ParticleReview
