module

public import ParticleHardIdentity
public import ParticleHardGate
public import ParticleHardSupport
public import ParticleGatePhysical

/-! # Separation of hard ellipsoid proposals on the square

Inside the square the hard and tapered kernels charge the same sets
away from their seed. This identifies the matrix from off-diagonal
support alone. The initial fit almost surely escapes any prescribed
countable collection of finite menus. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
open scoped ENNReal
namespace ParticleReview.Hard
open Gate CurvedRidge Menu

def move (p : Shape) : Kernel (ℝ × ℝ) (ℝ × ℝ) :=
  Gate.kernel (Kernel.const _ prior) (ellipsoid.prob p) (ellipsoid.section_measurable p)

instance (p : Shape) : IsMarkovKernel (move p) := by unfold move; infer_instance

theorem move_reversible (p : Shape) : (move p).IsReversible prior := by
  apply Gate.reversible _ _ _ _ (ellipsoid.symm p)
  intro A B hA hB
  simp only [Kernel.const_apply,setLIntegral_const,mul_comm]

private theorem square_ae : ∀ᵐ a ∂prior, a ∈ Icc ((0:ℝ),0) (1,1) := by
  rw [prior,unitDraw,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with a ha
  exact ⟨⟨ha.1.1.le,ha.2.1.le⟩,⟨ha.1.2.le,ha.2.2.le⟩⟩

/-- On the closed square the displacement restriction is automatic. -/
theorem move_pos_iff (p : Shape) {a : ℝ × ℝ} (ha : a ∈ Icc ((0:ℝ),0) (1,1))
    {V : Set (ℝ × ℝ)} (hV : MeasurableSet V) (hn : a ∉ V) :
    0 < move p a V ↔ 0 < planeMove p a V := by
  apply kernel_pos_iff (Kernel.const _ prior) (ellipsoid.prob p) (ballGate.prob p)
    (ellipsoid.section_measurable p) (ballGate.section_measurable p) a hV hn
  rw [Kernel.const_apply]
  filter_upwards [square_ae] with b hb
  have hd : b - a ∈ box := by
    change 0 ≤ a ∧ a ≤ (1,1) at ha
    change 0 ≤ b ∧ b ≤ (1,1) at hb
    change -((1:ℝ), (1:ℝ)) ≤ b - a ∧ b - a ≤ (1,1)
    exact ⟨by simpa only [zero_sub] using sub_le_sub hb.1 ha.2,
      by simpa only [sub_zero] using sub_le_sub hb.2 ha.1⟩
  rw [prob_eq,ballGate,ball_apply,ball_pos]
  change _ ↔ level p (a-b) < 1
  rw [← neg_sub b a,level_neg]
  by_cases hl : level p (b-a) < 1 <;> simp [pass,hd,hl]

/-- Each open set may have its own prior-null exceptional set of seeds. -/
theorem move_support_identifies {p q : Shape}
    (h : ∀ V : Set (ℝ × ℝ), IsOpen V → ∀ᵐ a ∂prior, a ∉ V →
      (0 < move p a V ↔ 0 < move q a V)) : p = q := by
  apply plane_identifies
  intro V hV
  filter_upwards [square_ae,h V hV] with a ha he
  intro hn
  rw [← move_pos_iff p ha hV.measurableSet hn,← move_pos_iff q ha hV.measurableSet hn]
  exact he hn

section Menu

variable {ι : Type*} [Fintype ι] (K : ι → Kernel (ℝ × ℝ) (ℝ × ℝ))

/-- Weights need only be nonnegative and common to almost every seed. -/
def Represented (p : Shape) : Prop :=
  ∃ w : ι → ℝ≥0∞, ∀ᵐ a ∂prior, move p a = ∑ j, w j • K j a

private theorem active (w : ι → ℝ≥0∞) (a : ℝ × ℝ) (V : Set (ℝ × ℝ)) :
    0 < (∑ j, w j • K j a) V ↔ ∃ j ∈ {i | w i ≠ 0}, 0 < K j a V := by
  rw [Measure.finsetSum_apply,Finset.sum_pos_iff_of_nonneg (fun _ _ => zero_le)]
  simp only [Measure.smul_apply,smul_eq_mul,Finset.mem_univ,true_and,mem_ofPred_eq,
    pos_iff_ne_zero,ne_eq,mul_eq_zero,not_or]

private theorem menu_injection :
    ∃ A : {p | Represented K p} → Set ι, Function.Injective A := by
  classical
  choose w hw using (fun p : {p | Represented K p} => p.property)
  let A := fun p : {p | Represented K p} => {j | w p j ≠ 0}
  refine ⟨A,?_⟩
  intro p q hpq
  apply Subtype.ext
  apply move_support_identifies
  intro V _
  filter_upwards [hw p,hw q] with a ha hb
  intro _
  rw [ha,hb,active,active]
  exact Iff.of_eq (congrArg (fun S : Set ι => ∃ j ∈ S, 0 < K j a V) hpq)

theorem possible_finite : {p | Represented K p}.Finite := by
  obtain ⟨A,hA⟩ := menu_injection K
  exact finite_coe_iff.mp (Finite.of_injective A hA)

theorem possible_bound : {p | Represented K p}.ncard ≤ 2 ^ Fintype.card ι := by
  classical
  obtain ⟨A,hA⟩ := menu_injection K
  rw [Set.ncard_def,← Fintype.card_set,← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_injective A hA

end Menu

variable {m n : ℕ} {τ : ℝ}

/-- The full initial cloud law, simultaneously for every deletion order. -/
theorem not_finite (hτ : 0 < τ) (hn : 0 < n) {ι : Type*} [Fintype ι]
    (K : ι → Kernel (ℝ × ℝ) (ℝ × ℝ)) :
    ∀ᵐ X ∂Measure.pi (fun _ : Label n => prior), ∀ o : OrderCode n,
      ¬ Represented K ((physicalBallFit hτ).c n 0 X o) := by
  have hu : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) prior unitDraw :=
    measurePreserving_fst
  let : NullSingletonClass (prior.map (Prod.fst : ℝ × ℝ → ℝ)) := by
    rw [hu.map_eq,unitDraw]
    infer_instance
  have h := Gate.shape_avoids (π := prior) measurable_fst Prod.snd hτ hn
    (possible_finite K).countable
  exact h.mono fun _ hX => hX (RandomRank.scoreRank prior score)

/-- The menu can be selected from a prescribed countable collection after
seeing the initial cloud and the fresh order. The fitted attempted kernel
is evaluated before the external strict rank test. -/
theorem first_attempt_not_mixture {hm : 0 < m}
    (D : Lift (Plateau.witness m hm) prior (RandomRank.scoreRank prior score)
      (Gate.base hm (ballBase m))) (hτ : 0 < τ) (hn : 0 < n)
    {ι : ℕ → Type*} [∀ l, Fintype (ι l)]
    (K : ∀ l, ι l → Kernel (ℝ × ℝ) (ℝ × ℝ)) :
    ∀ᵐ ζ ∂targetLaw (Plateau.witness m hm) prior n, ∀ l (j : Fin m),
      let p := (D.screened ellipsoid).nextVector (physicalBallFit hτ) n ζ 0
      ¬ ∃ w : ι l → ℝ≥0∞, ∀ᵐ a ∂prior,
        D.screenKernel ellipsoid p j a = ∑ i, w i • K l i a := by
  have hp : MeasurePreserving Prod.fst (targetLaw (Plateau.witness m hm) prior n)
      (Measure.pi (fun _ : Label n => prior)) := measurePreserving_fst
  filter_upwards [hp.quasiMeasurePreserving.ae
    (ae_all_iff.mpr fun l => not_finite hτ hn (K l))] with ζ hζ
  exact fun l _ => hζ l (ζ.2 0).1

end ParticleReview.Hard
