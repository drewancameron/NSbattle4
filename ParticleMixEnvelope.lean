module

public import ParticleMixKernel
public import ParticleAdaptiveRecords
public import RefreshEnvelope

/-! # One positive envelope for continuously mixed schedules

For G3.7–10 the same deterministic operator must cover every choice of
weight, strict cut and survivor. A reference schedule dominating each
proposed transition up to a factor ρ gives the ordered factors I + ρ Rⱼ.
In the binary mixture the midpoint doubles to the sum of the two moves,
so each attempt multiplies the prior integral by exactly three. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Mix
variable {d : ℕ} {M : Model d}

/-- Apply the positive factors in the same order as the proposed moves. -/
def majorant (R : RefreshSchedule M) (ρ : ℝ) (f : Point d → ℝ) :
    List (Fin M.T) → Point d → ℝ
  | [] => f
  | j :: js => fun x => majorant R ρ f js x +
      ρ * ∫ y, majorant R ρ f js y ∂R.kernel j x

theorem majorant_properties (R : RefreshSchedule M) (hR : R.Reversible)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {f : Point d → ℝ} {B : ℝ} (hf : Measurable f)
    (hn : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) (js : List (Fin M.T)) :
    let g := majorant R ρ f js
    Measurable g ∧ 0 ≤ g ∧ (∀ x, |g x| ≤ (1+ρ)^js.length * B) ∧
      (∫ x, g x ∂M.prior) = (1+ρ)^js.length * ∫ x, f x ∂M.prior := by
  induction js with
  | nil => simpa [majorant] using And.intro hf (And.intro hn hb)
  | cons j js ih =>
    let := R.markov j
    obtain ⟨hm,hp,hb',hi⟩ := ih
    let g := majorant R ρ f js
    let u x := ∫ y, g y ∂R.kernel j x
    have hu : Measurable u := (hm.stronglyMeasurable.integral_kernel (κ := R.kernel j)).measurable
    have hub (x) : |u x| ≤ (1+ρ)^js.length * B := by
      simpa [u] using norm_integral_le_of_norm_le_const (μ := R.kernel j x) (f := g)
        (ae_of_all _ hb')
    have ig : Integrable g M.prior := .of_bound hm.aestronglyMeasurable _ (ae_of_all _ hb')
    have iu : Integrable u M.prior := .of_bound hu.aestronglyMeasurable _ (ae_of_all _ hub)
    refine ⟨hm.add (hu.const_mul ρ),fun x => add_nonneg (hp x)
      (mul_nonneg hρ (integral_nonneg hp)),?_,?_⟩
    · intro x
      change |g x + ρ * u x| ≤ _
      refine (abs_add_le ..).trans ?_
      rw [abs_mul,abs_of_nonneg hρ,List.length_cons,pow_succ',mul_assoc,add_mul,one_mul]
      exact add_le_add (hb' _) (mul_le_mul_of_nonneg_left (hub _) hρ)
    · change (∫ x, g x + ρ * u x ∂M.prior) = _
      have huπ : (∫ x, u x ∂M.prior) = ∫ x, g x ∂M.prior :=
        integral_refreshKernel M _ (hR j).invariant ig
      rw [integral_add ig (iu.const_mul _),integral_const_mul,huπ,hi,List.length_cons,pow_succ']
      ring

/-- The proposal comparison is pointwise in the seed, including a boundary
seed. Only the reference schedule needs to be reversible. -/
theorem refreshProduct_le_majorant (R : RefreshSchedule M) (hR : R.Reversible)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (S : RefreshSchedule M)
    (h : ∀ j x, S.kernel j x ≤ ENNReal.ofReal ρ • R.kernel j x)
    (q : ℝ) {f : Point d → ℝ} {B : ℝ} (hf : Measurable f)
    (hn : 0 ≤ f) (hb : ∀ x, |f x| ≤ B) (js : List (Fin M.T)) :
    refreshProduct M (js.map S.kernel) q f ≤ majorant R ρ f js := by
  induction js with
  | nil => exact le_rfl
  | cons j js ih =>
    let := S.markov j
    let := R.markov j
    have hm : ∀ r ∈ js.map S.kernel, IsMarkovKernel r := by
      intro r hr
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
      exact S.markov i
    have hp := (refreshProduct_le_envelope M _ hm q hf hn hb).1
    obtain ⟨hg,hgn,hgb,_⟩ := majorant_properties R hR hρ hf hn hb js
    intro x
    have hi : Integrable (majorant R ρ f js) (R.kernel j x) :=
      .of_bound hg.aestronglyMeasurable _ (ae_of_all _ hgb)
    have he := integral_mono_measure (h j x) (ae_of_all _ hgn)
      (hi.smul_measure ENNReal.ofReal_ne_top)
    rw [integral_smul_measure,ENNReal.toReal_ofReal hρ,smul_eq_mul] at he
    exact (refreshStep_le_envelope M (S.kernel j) q hp ih hg hgb x).trans
      (add_le_add_right he _)

/-- Any adaptive schedule dominated attempt by attempt by the same
reference has a common envelope on every finite horizon. -/
def dominatedEnvelope (R : RefreshSchedule M) (hR : R.Reversible) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (A : AdaptiveRule M)
    (h : ∀ n k X o j x, (A.select n k X o).kernel j x ≤ ENNReal.ofReal ρ • R.kernel j x)
    (H : ℝ) : A.Envelope H where
  L := (1+ρ)^M.T
  one_le := one_le_pow₀ (le_add_of_nonneg_right hρ)
  op f := majorant R ρ f (List.finRange M.T)
  properties := by
    intro f B hf hn hb
    have hp := majorant_properties R hR hρ hf hn hb (List.finRange M.T)
    simp only [List.length_finRange] at hp
    exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.le⟩
  dominates := by
    intro n k _ X o q f B hf hn hb
    rw [RefreshSchedule.moves,List.ofFn_eq_map]
    exact refreshProduct_le_majorant R hR hρ _ (h n k X o) q hf hn hb _

def midpoint : Weight := ⟨1/2,by constructor <;> norm_num⟩

/-- The doubled midpoint proposal is the sum of the two branch measures. -/
theorem kernel_le_midpoint {E : Type*} [MeasurableSpace E] (p : Weight)
    (K : Bool → Kernel E E) (x : E) :
    kernel p K x ≤ ENNReal.ofReal 2 • kernel midpoint K x := by
  have h₁ : ENNReal.ofReal (p : ℝ) ≤ 1 := ENNReal.ofReal_le_one.mpr p.2.2
  have h₀ : ENNReal.ofReal (1-(p:ℝ)) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (sub_le_self _ p.2.1)
  apply Measure.le_iff.mpr
  intro s _
  rw [kernel_apply,kernel_apply,smul_add,smul_smul,smul_smul,
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [midpoint,Measure.add_apply,Measure.smul_apply,smul_eq_mul]
  exact add_le_add (mul_le_of_le_one_left' h₁) (mul_le_of_le_one_left' h₀)

variable (S : Bool → RefreshSchedule M) (R : Weight → RefreshSchedule M)
    (hR : ∀ p, (R p).Reversible)
    (he : ∀ p j, (R p).kernel j = kernel p (fun b => (S b).kernel j))
    (A : AdaptiveRule M) (h : ∀ n k X o, ∃ p, A.select n k X o = R p) (H : ℝ)

/-- The weight may depend on the current cloud and deletion order. The
envelope uses only the two fixed moves at each attempt. -/
def envelope : A.Envelope H :=
  dominatedEnvelope (R midpoint) (hR midpoint) (by norm_num : (0:ℝ) ≤ 2) A (by
    intro n k X o j x
    obtain ⟨p,hp⟩ := h n k X o
    rw [hp,he,he]
    exact kernel_le_midpoint _ _ _) H

@[simp] theorem envelope_L : (envelope S R hR he A h H).L = 3 ^ M.T := by
  change (1+(2:ℝ))^M.T = _
  norm_num

end ParticleReview.Mix
