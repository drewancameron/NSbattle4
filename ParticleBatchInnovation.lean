module

public import ParticleBatchBirth
import RefreshPredictionDrift

/-! # The paired birth innovation

Center the sum of both newborn tests given the common order and all
previous batches. Its conditional bracket is twice the one-child bracket. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling EvidenceBounds
namespace ParticleReview.Batch

section
variable {A : Type*} [MeasurableSpace A] (P : Measure A) [IsProbabilityMeasure P]
    {f g : A → ℝ}

private theorem intBB (hf : BB f) : Integrable f P :=
  .of_bound hf.meas.aestronglyMeasurable _ (ae_of_all _ hf.bound.choose_spec)

private def centered (f : A → ℝ) (z : A × A) :=
  f z.1 + f z.2 - 2 * ∫ y, f y ∂P

private theorem centered_mean (hf : BB f) : (∫ z, centered P f z ∂P.prod P) = 0 := by
  unfold centered
  rw [integral_sub (intBB _ ((hf.comp measurable_fst).add (hf.comp measurable_snd)))
    (integrable_const _), integral_add (intBB _ (hf.comp measurable_fst))
    (intBB _ (hf.comp measurable_snd)), integral_fun_fst, integral_fun_snd, integral_const]
  simp only [probReal_univ, one_smul]
  ring

private theorem centered_mul (hf : BB f) (hg : BB g) :
    (∫ z, centered P f z * centered P g z ∂P.prod P) =
      2 * ((∫ y, f y * g y ∂P) - (∫ y, f y ∂P) * ∫ y, g y ∂P) := by
  have hc : BB (centered P g) :=
    ((hg.comp measurable_fst).add (hg.comp measurable_snd)).sub (BB.const _)
  have hfst : BB (fun z : A × A => f z.1) := hf.comp measurable_fst
  have hsnd : BB (fun z : A × A => f z.2) := hf.comp measurable_snd
  have h (a : A × A → ℝ) (ha : BB a) :
      (∫ z, a z * centered P g z ∂P.prod P) =
        (∫ z, a z * g z.1 ∂P.prod P) + (∫ z, a z * g z.2 ∂P.prod P) -
        (∫ z, a z ∂P.prod P) * (2 * ∫ y, g y ∂P) := by
    have hi := intBB (P.prod P) (ha.mul (hg.comp measurable_fst))
    have hj := intBB (P.prod P) (ha.mul (hg.comp measurable_snd))
    simp only [centered, mul_sub, mul_add]
    rw [integral_sub (hi.add hj : Integrable (fun z => _ + _) _) ((intBB _ ha).mul_const _),integral_add hi hj,
      integral_mul_const]
  simp_rw [show ∀ z, centered P f z * centered P g z =
    f z.1 * centered P g z + f z.2 * centered P g z -
      (2 * ∫ y, f y ∂P) * centered P g z from fun z => by
      unfold centered; ring]
  have hi := intBB (P.prod P) (hfst.mul hc)
  have hj := intBB (P.prod P) (hsnd.mul hc)
  rw [integral_sub (hi.add hj : Integrable (fun z => _ + _) _) ((intBB _ hc).const_mul _),integral_add hi hj,
    integral_const_mul, centered_mean P hg, h _ hfst, h _ hsnd]
  simp only [mul_comm (f (Prod.snd _)) (g (Prod.fst _))]
  rw [integral_fun_fst (fun y => f y * g y),integral_fun_snd (fun y => f y * g y),
    integral_prod_mul,integral_prod_mul,integral_fun_fst,integral_fun_snd]
  simp only [probReal_univ, one_smul]
  ring
end

variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem abs_prediction_le (X : Label (n+1) → Point d) (o : OrderCode (n+1))
    {f : Point d → ℝ} {B : ℝ} (hb : ∀ x, |f x| ≤ B) : |prediction S X o f| ≤ B :=
  S.abs_survivorRefreshMean_le (reduced M X o) (orderId n) hb

theorem measurable_prediction {A : Type*} [MeasurableSpace A]
    {X : A → Label (n+1) → Point d} {o : A → OrderCode (n+1)} {f : Point d → ℝ}
    (hX : Measurable X) (ho : Measurable o) (hf : Measurable f) :
    Measurable (fun a => prediction S (X a) (o a) f) :=
  measurable_survivorRefreshMean_param M S.moves S.markov_moves
    ((measurable_reduced M n).comp (hX.prodMk ho)) (measurable_const (a := orderId n))
    (f := fun _ => f) (hf.comp measurable_snd)

def innovation (n k : ℕ) (f : Point d → ℝ) (ω : Noise M n) :=
  f (birth S n ω (k+1)).1 + f (birth S n ω (k+1)).2 -
    2 * prediction S (live S n ω k) (ω.2 k).1 f

theorem measurable_innovation (n k : ℕ) {f : Point d → ℝ} (hf : BB f) :
    Measurable (innovation S n k f) := by
  have hy := measurable_birth S n (k+1)
  exact ((hf.meas.comp hy.fst).add (hf.meas.comp hy.snd)).sub
    (measurable_const.mul (measurable_prediction S (measurable_live S n k)
      ((measurable_pi_apply k).comp measurable_snd).fst hf.meas))

theorem abs_innovation_le (n k : ℕ) {f : Point d → ℝ}
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (ω : Noise M n) :
    |innovation S n k f ω| ≤ 4 * B := by
  unfold innovation
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h := (abs_add_le _ _).trans
    (add_le_add (hb (birth S n ω (k+1)).1) (hb (birth S n ω (k+1)).2))
  linarith only [h,abs_prediction_le S (live S n ω k) (ω.2 k).1 hb]

theorem integrable_innovation (n k : ℕ) {f : Point d → ℝ} (hf : BB f) :
    Integrable (innovation S n k f) (runLaw M n) :=
  intBB _ ⟨measurable_innovation S n k hf, _, abs_innovation_le S n k hf.bound.choose_spec⟩

private def centeredTest (n k : ℕ) (f : Point d → ℝ)
    (p : History M n k × Point d × Point d) :=
  centered (childLaw S (historyLive S n k p.1) p.1.2.2) f p.2

private theorem centeredTest_bb (n k : ℕ) {f : Point d → ℝ} (hf : BB f) :
    BB (centeredTest S n k f) := by
  have h : BB (fun p : History M n k × Point d × Point d =>
      prediction S (historyLive S n k p.1) p.1.2.2 f) :=
    ⟨measurable_prediction S ((measurable_historyLive S n k).comp measurable_fst)
      measurable_fst.snd.snd hf.meas,_,fun p => abs_prediction_le S _ _ hf.bound.choose_spec⟩
  unfold centeredTest centered
  simp only [integral_childLaw S _ _ hf]
  exact ((hf.comp measurable_snd.fst).add (hf.comp measurable_snd.snd)).sub
    ((BB.const 2).mul h)

private theorem centeredTest_eq (n k : ℕ) {f : Point d → ℝ} (hf : BB f) (ω : Noise M n) :
    centeredTest S n k f (history M n k ω,birth S n ω (k+1)) = innovation S n k f ω := by
  simp only [centeredTest,centered,historyLive_eq,integral_childLaw S _ _ hf]
  rfl

theorem condExp_innovation (n k : ℕ) {f : Point d → ℝ} (hf : BB f) :
    (runLaw M n)[innovation S n k f | MeasurableSpace.comap (history M n k) inferInstance]
      =ᵐ[runLaw M n] 0 := by
  have h := condExp_birth_history S n k (centeredTest_bb S n k hf)
  simp only [centeredTest_eq S n k hf] at h
  refine h.trans (Filter.Eventually.of_forall fun ω => ?_)
  simp only [centeredTest,historyLive_eq,Pi.zero_apply]
  exact centered_mean _ hf

theorem condExp_innovation_mul (n k : ℕ) {f g : Point d → ℝ} (hf : BB f) (hg : BB g) :
    (runLaw M n)[innovation S n k f * innovation S n k g |
      MeasurableSpace.comap (history M n k) inferInstance] =ᵐ[runLaw M n]
      fun ω =>
        let X := live S n ω k
        let o := (ω.2 k).1
        2 * (prediction S X o (fun y => f y * g y) - prediction S X o f * prediction S X o g) := by
  have h := condExp_birth_history S n k
    ((centeredTest_bb S n k hf).mul (centeredTest_bb S n k hg))
  simp only [centeredTest_eq S n k hf,centeredTest_eq S n k hg] at h
  refine h.trans (Filter.Eventually.of_forall fun ω => ?_)
  simp only [centeredTest,historyLive_eq]
  exact (centered_mul (childLaw S (live S n ω k) (ω.2 k).1) hf hg).trans (by
    rw [integral_childLaw S _ _ (hf.mul hg),integral_childLaw S _ _ hf,integral_childLaw S _ _ hg])

end ParticleReview.Batch
