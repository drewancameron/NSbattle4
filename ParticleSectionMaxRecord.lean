module

public import ParticleSectionMaxHistory
public import ParticleSectionMaxTilt
import all ConditionalBirth

/-! # Historical sums before and after a direct birth -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Growing
open Pool Menu

variable {X Ω : Type} {n k : ℕ}

/-- All live labels plus each previously deleted label, with multiplicity. -/
def recordSum (z f : X → ℝ) (t : Slice.Past X n k) :=
  (∑ i, f (t.2 i)) + ∑ i, f ((t.1 i).1 (victimRank z (t.1 i).1 (t.1 i).2.1))

theorem recordSum_succ (z f : X → ℝ) (F : ℝ → X → Ω → X)
    (ζ : DirectNoise X Ω n) (k : ℕ) :
    recordSum z f (Slice.past z F (k+1) ζ) =
      recordSum z f (Slice.past z F k ζ) + f (eventBirth z F n k ζ) := by
  let Y := (directHistory z F n ζ k).1
  let v := victimRank z Y (ζ.2 k).1
  let y := eventBirth z F n k ζ
  let d := fun i : ℕ => f ((directHistory z F n ζ i).1
    (victimRank z (directHistory z F n ζ i).1 (ζ.2 i).1))
  change (∑ i, f (Function.update Y v y i)) + (∑ i : Fin (k+1), d i) =
    (∑ i, f (Y i)) + (∑ i : Fin k, d i) + f y
  rw [Fin.sum_univ_castSucc (fun i : Fin (k+1) => d i),Fin.sum_univ_succAbove (fun i => f (Function.update Y v y i)) v,
    Fin.sum_univ_succAbove (fun i => f (Y i)) v]
  simp only [Function.update_self,Function.update_of_ne (Fin.succAbove_ne _ _),
    Fin.val_castSucc,Fin.val_last, show d k = f (Y v) from rfl]
  ring

theorem recordSum_le (z : X → ℝ) {f : X → ℝ} {B : ℝ} (hb : ∀ x, f x ≤ B)
    (t : Slice.Past X n k) : recordSum z f t ≤ (population n+k)*B := by
  unfold recordSum
  refine (add_le_add (Finset.sum_le_sum fun _ _ => hb _) (Finset.sum_le_sum fun _ _ => hb _)).trans_eq ?_
  simp [Label,population,nsmul_eq_mul,add_mul]

variable [MeasurableSpace X] [MeasurableSpace Ω] {z f : X → ℝ}

theorem recordSum_measurable (hz : Measurable z) (hf : Measurable f) (n k : ℕ) :
    Measurable (recordSum (n := n) (k := k) z f) := by
  refine (Finset.measurable_fun_sum _ fun _ _ => hf.comp measurable_snd.eval).add
    (Finset.measurable_fun_sum _ fun j _ => ?_)
  have hj : Measurable (fun t : Slice.Past X n k => t.1 j) := measurable_fst.eval
  exact hf.comp (Mix.measurable_select hj.fst ((measurable_victimRank hz n).comp
    (hj.fst.prodMk hj.snd.fst)))

variable {W : Type} [MeasurableSpace W] {D : Kernel X W} {Q : Kernel W X}
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {F : ℝ → X → Ω → X}

def freshBirth (z : X → ℝ) (F : ℝ → X → Ω → X) (Y : Label n → X)
    (e : DirectEvent Ω n) :=
  let u := input z Y e.1 e.2.1
  F u.1 u.2 e.2.2

theorem measurable_freshBirth (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2)) (n : ℕ) :
    Measurable (Function.uncurry (freshBirth (n := n) z F)) := by
  have hu : Measurable (fun t : (Label n → X) × DirectEvent Ω n =>
      input z t.1 t.2.1 t.2.2.1) := (measurable_input hz n).comp
    (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))
  exact hF.comp (hu.fst.prodMk (hu.snd.prodMk measurable_snd.snd.snd))

theorem freshBirth_le (hz : Measurable z)
    (hF : Measurable (fun t : ℝ × X × Ω => F t.1 t.2.1 t.2.2))
    (hl : BirthBound μ D Q z F) (t : Slice.Past X n k)
    (hf : Measurable f) (h0 : 0 ≤ f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    (∫ e, f (freshBirth z F t.2 e) ∂directEventLaw μ n) ≤
      recordSum z (maxStep D Q z f) t / (n+1:ℝ) := by
  have hm : Measurable (fun e => f (freshBirth z F t.2 e)) :=
    hf.comp (measurable_freshBirth hz hF n).of_uncurry_left
  have hi : Integrable (fun e => f (freshBirth z F t.2 e)) (directEventLaw μ n) :=
    .of_bound hm.aestronglyMeasurable B (ae_of_all _ fun _ => hb _)
  unfold directEventLaw at hi ⊢
  rw [integral_prod _ hi]
  refine (integral_mono hi.integral_prod_left (integrable_const
    (recordSum z (maxStep D Q z f) t / (n+1:ℝ))) fun o => ?_).trans_eq (by simp)
  have hio : Integrable (fun e => f (freshBirth z F t.2 (o,e))) ((uniformFinite (Fin (n+1))).prod μ) :=
    .of_bound (hm.comp measurable_prodMk_left).aestronglyMeasurable B (ae_of_all _ fun _ => hb _)
  rw [integral_prod _ hio,integral_uniform_seed]
  apply div_le_div_of_nonneg_right _ (by positivity)
  let v := victimRank z t.2 o
  let M := maxStep D Q z f
  have hn : 0 ≤ M := maxStep_nonneg D Q z h0
  unfold recordSum
  rw [Fin.sum_univ_succAbove (fun i => maxStep D Q z f (t.2 i)) v]
  exact (Finset.sum_le_sum fun i _ => hl hf h0 hb _ (t.2 (v.succAbove i))
    (Slice.le_cut z t.2 o _)).trans ((le_add_of_nonneg_left (hn _)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hn _)))

end ParticleReview.Growing
