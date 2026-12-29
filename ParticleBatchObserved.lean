module

public import ParticleBatchBalance
public import ParticleBatchInnovation
import all ConditionalBirth

/-! # Observations before either parent draw

The two victim labels, both deleted points, the cutoff and the frozen
parent list are measurable in the history ending with the fresh order. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) (n k : ℕ)

theorem measurable_order_history (M : Model d) (n k : ℕ) :
    Measurable[MeasurableSpace.comap (history M n k) inferInstance]
      (fun ω : Noise M n => (ω.2 k).1) :=
  (comap_measurable (history M n k)).snd.snd

private theorem observed {Y : Type*} [MeasurableSpace Y]
    (F : (Label (n+1) → Point d) → OrderCode (n+1) → Y)
    (hF : Measurable (fun p : (Label (n+1) → Point d) × OrderCode (n+1) => F p.1 p.2)) :
    Measurable[MeasurableSpace.comap (history M n k) inferInstance]
      (fun ω => F (live S n ω k) (ω.2 k).1) := by
  let : MeasurableSpace (Noise M n) := MeasurableSpace.comap (history M n k) inferInstance
  exact hF.comp ((measurable_live_history S n k).prodMk (measurable_order_history M n k))

theorem measurable_threshold :
    Measurable[MeasurableSpace.comap (history M n k) inferInstance]
      (fun ω => threshold S n ω k) := by
  exact observed S n k (cut M) (measurable_cut M n)

theorem measurable_deleted_history :
    Measurable[MeasurableSpace.comap (history M n k) inferInstance]
      (fun ω => deleted S n ω (k+1)) := by
  refine observed S n k (fun X o => (X (first M X o),X (second M X o))) ?_
  exact (measurable_select measurable_fst (measurable_first M n)).prodMk
    (measurable_select measurable_fst (measurable_second M n))

theorem measurable_survivor (M : Model d) (n : ℕ) (j : Fin (n+1)) :
    Measurable (fun p : (Label (n+1) → Point d) × OrderCode (n+1) =>
      survivor M p.1 p.2 j) := by
  have hi := (measurable_victim M.toSamplerData n).comp
    ((measurable_reduced M n).prodMk (measurable_const (a := orderId n)))
  exact measurable_select (measurable_remaining M n)
    ((Measurable.of_discrete (f := fun i : Label n => i.succAbove j)).comp hi)

theorem measurable_survivors_history :
    Measurable[MeasurableSpace.comap (history M n k) inferInstance]
      (fun ω j => live S n ω k (survivor M (live S n ω k) (ω.2 k).1 j)) := by
  refine observed S n k (fun X o j => X (survivor M X o j)) ?_
  exact Measurable.of_eval fun j => measurable_select measurable_fst (measurable_survivor M n j)

def liveMean (n : ℕ) (ω : Noise M n) (k : ℕ) (f : Point d → ℝ) :=
  (∑ i, f (live S n ω k i)) / population (n+1)

/-- Exact correction for both deleted labels before the batch. -/
theorem prediction_sub_liveProduct (n : ℕ) (ω : Noise M n) (k : ℕ) (f : Point d → ℝ) :
    let z := deleted S n ω (k+1)
    let g := refreshProduct M S.moves (threshold S n ω k) f
    let P := prediction S (live S n ω k) (ω.2 k).1 f
    (P - liveMean S n ω k g) * population (n+1) = 2*P - (g z.1 + g z.2) := by
  let X := live S n ω k
  let o := (ω.2 k).1
  let g := refreshProduct M S.moves (threshold S n ω k) f
  let P := prediction S X o f
  have hP : P * (n+1:ℝ) = ∑ i, g (X (survivor M X o i)) :=
    div_mul_cancel₀ _ (by positivity)
  change (P - (∑ i, g (X i)) / population (n+1)) * population (n+1) =
    2*P - (g (X (first M X o)) + g (X (second M X o)))
  rw [sub_mul,div_mul_cancel₀ _ (by unfold population; positivity),
    partition_sum M X o (fun i => g (X i)),← hP,population,Nat.cast_succ]
  ring

/-- G3.35 for two simultaneous deaths. The bound is pathwise. -/
theorem abs_prediction_sub_liveProduct (n : ℕ) (ω : Noise M n) (k : ℕ)
    {f : Point d → ℝ} {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |prediction S (live S n ω k) (ω.2 k).1 f -
      liveMean S n ω k (refreshProduct M S.moves (threshold S n ω k) f)| ≤
      4*C/population (n+1) := by
  have hN : 0 < population (n+1) := by unfold population; positivity
  have h := prediction_sub_liveProduct S n ω k f
  dsimp only at h
  rw [le_div_iff₀ hN,← abs_of_pos hN,← abs_mul,h]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hg := abs_refreshProduct_le M S.moves S.markov_moves (threshold S n ω k) hb
  refine (add_le_add (mul_le_mul_of_nonneg_left (abs_prediction_le S _ _ hb)
    (by norm_num : (0:ℝ) ≤ 2)) ((abs_add_le _ _).trans (add_le_add (hg _) (hg _)))).trans_eq ?_
  ring

end ParticleReview.Batch
