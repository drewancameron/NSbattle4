module

public import EvidenceWithinRunConsistency
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.Floor.Semifield

/-! # Transferring an initial-cloud estimate to a larger physical row

A deterministic prefix of the original iid initialization has the smaller-row
initial law. The endpoint is nevertheless determined by the whole physical run.
A bound on changes of the terminal grid index allows this dependence. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace NestedSampling
variable {d : ℕ}

/-- Row indices are two less than the corresponding counts of labels. -/
structure AnchorBudget where
  row : ℕ → ℕ
  le_row : ∀ n, row n ≤ n
  grows : Tendsto row atTop atTop

/-- Use min(N, ceil(4 sqrt(N))) anchors. The integer square root formulation
matches the numerical implementation, including at perfect squares. -/
def sqrtAnchorBudget : AnchorBudget where
  row n := min n (Nat.sqrt (16*(n+2)-1) - 1)
  le_row _ := min_le_left ..
  grows := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (max b ((b+1)^2))] with n hn
    have hs : b+1 ≤ Nat.sqrt (16*(n+2)-1) := Nat.le_sqrt'.2 (by omega)
    exact le_min ((le_max_left ..).trans hn) (by omega)

theorem sqrtAnchorBudget_count (n : ℕ) :
    sqrtAnchorBudget.row n + 2 = min (n+2) (Nat.sqrt (16*(n+2)-1) + 1) := by
  have h : 1 ≤ Nat.sqrt (16*(n+2)-1) := Nat.le_sqrt.2 (by omega)
  change min n (Nat.sqrt (16*(n+2)-1) - 1) + 2 = _
  omega

theorem sqrtAnchorBudget_count_eq_ceil (n : ℕ) :
    sqrtAnchorBudget.row n + 2 = min (n+2) ⌈4 * Real.sqrt (population n)⌉₊ := by
  rw [sqrtAnchorBudget_count]
  congr 1
  let a := Nat.sqrt (16*(n+2)-1)
  have h₁ : a^2 < 16*(n+2) := by
    have := Nat.sqrt_le' (16*(n+2)-1)
    dsimp [a]
    omega
  have h₂ : 16*(n+2) ≤ (a+1)^2 := by
    have hsucc := Nat.lt_succ_sqrt' (16*(n+2)-1)
    rw [Nat.succ_eq_add_one] at hsucc
    dsimp [a]
    omega
  have hlo : (a:ℝ)^2 < 16*population n := by unfold population; exact_mod_cast h₁
  have hhi : 16*population n ≤ ((a:ℝ)+1)^2 := by unfold population; exact_mod_cast h₂
  have hs : 0 ≤ population n := by unfold population; positivity
  symm
  apply (Nat.ceil_eq_iff (n := a+1) (by omega)).2
  rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  constructor
  · apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hlo, Real.sq_sqrt hs]
  · apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    nlinarith only [hhi, Real.sq_sqrt hs]

def AnchorBudget.cloud (B : AnchorBudget) (n : ℕ) (X : Label n → Point d) : Label (B.row n) → Point d :=
  fun i => X (Fin.castLE (Nat.add_le_add_right (B.le_row n) 2) i)

theorem AnchorBudget.measurable_cloud (B : AnchorBudget) (n : ℕ) :
    Measurable (B.cloud (d := d) n) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

private theorem AnchorBudget.preserves_initial_law (B : AnchorBudget) (D : SamplerData d) (n : ℕ) :
    MeasurePreserving (fun ω : Noise D n => B.cloud n ω.1) (runLaw D n)
      (Measure.pi fun _ : Label (B.row n) => D.prior) := by
  let μ := fun _ : Label n => D.prior
  let e : Label (B.row n) → Label n := Fin.castLE (Nat.add_le_add_right (B.le_row n) 2)
  have h : iIndepFun (fun (i : Label n) (X : Label n → Point d) => X i) (Measure.pi μ) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have he : Function.Injective e := fun i j eq => Fin.ext (congrArg (fun a : Label n => a.val) eq)
  have hm := (h.precomp he).map_fun_eq_pi_map (fun i => (measurable_pi_apply (e i)).aemeasurable)
  have hp : MeasurePreserving (B.cloud (d := d) n) (Measure.pi μ)
      (Measure.pi fun _ : Label (B.row n) => D.prior) := by
    refine ⟨B.measurable_cloud n, hm.trans ?_⟩
    exact congrArg Measure.pi (funext fun i => (measurePreserving_eval μ (e i)).map_eq)
  exact hp.comp measurePreserving_fst

/-- On the anchor grid the physical event k has index floor(m k/N). -/
theorem anchor_completed_event (b n k : ℕ) :
    completed b ((k:ℝ)/population n) = ((b+2)*k)/(n+2) := by
  unfold completed population
  rw [← mul_div_assoc]
  convert Nat.floor_div_eq_div (K := ℝ) ((b+2)*k) (n+2) using 2
  push_cast
  rfl

/-- Transfer a fit computed from iid anchors to any physical index with a
deterministic limiting clock. No independence of that index is required. -/
theorem anchorVariance_at_random_index (D : SamplerData d) (B : AnchorBudget)
    (V : (b k : ℕ) → (Label b → Point d) → ℝ) (hm : ∀ b k, Measurable (V b k))
    (K : (n : ℕ) → Noise D n → ℕ) {t v : ℝ} (ht : 0 ≤ t)
    (hclock : ∀ e : ℝ, 0 < e → Tendsto (fun n => runLaw D n
      {ω | e ≤ |(K n ω:ℝ)/population n - t|}) atTop (𝓝 0))
    (hfit : ∀ e : ℝ, 0 < e → Tendsto (fun b => runLaw D b
      {ω | e ≤ |V b (completed b t) ω.1 - v|}) atTop (𝓝 0))
    (hchange : ∀ U : ℝ, 0 ≤ U → ∃ C : ℝ, 0 ≤ C ∧ ∀ b (X : Label b → Point d) (k l : ℕ),
      (k:ℝ)/population b ≤ U → (l:ℝ)/population b ≤ U →
      |V b k X - V b l X| ≤ C*|(k:ℝ)/population b - (l:ℝ)/population b|)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw D n {ω | ε ≤
      |V (B.row n) (completed (B.row n) ((K n ω:ℝ)/population n)) (B.cloud n ω.1) - v|})
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hbound⟩ := hchange (t+1) (by linarith)
  let η := min 1 ((ε/8)/(C+1))
  have hη : 0 < η := lt_min zero_lt_one (div_pos (by positivity) (by linarith))
  have hCη : C*η ≤ ε/8 := by
    have h₁ := (le_div_iff₀ (by linarith : 0<C+1)).mp (min_le_right 1 ((ε/8)/(C+1)))
    change C*η ≤ ε/8
    change η*(C+1) ≤ ε/8 at h₁
    nlinarith
  have small := (hfit (ε/2) (half_pos hε)).comp B.grows
  have hfixed : Tendsto (fun n => runLaw D n
      {ω | ε/2 ≤ |V (B.row n) (completed (B.row n) t) (B.cloud n ω.1) - v|}) atTop (𝓝 0) := by
    apply small.congr
    intro n
    let b := B.row n
    let E := {X : Label b → Point d | ε/2 ≤ |V b (completed b t) X-v|}
    have hE : MeasurableSet E := measurableSet_le measurable_const (continuous_abs.measurable.comp ((hm b _).sub_const v))
    have hproj : MeasurePreserving Prod.fst (runLaw D b) (Measure.pi fun _ : Label b => D.prior) :=
      measurePreserving_fst
    exact (hproj.measure_preimage hE.nullMeasurableSet).trans
      ((B.preserves_initial_law D n).measure_preimage hE.nullMeasurableSet).symm
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hmesh := (Tendsto.const_div_atTop (hN.comp B.grows) (1:ℝ)).eventually_lt_const hη
  have hsum := (hclock η hη).add hfixed
  rw [zero_add] at hsum
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [hmesh] with n hn
  apply (measure_mono ?_).trans (measure_union_le _ _)
  intro ω hbad
  by_contra h
  let b := B.row n
  let s := (K n ω:ℝ)/population n
  have hs : 0 ≤ s := by dsimp [s,population]; positivity
  have hnear : |s-t| < η := lt_of_not_ge fun he => h (Or.inl he)
  have hgood : |V b (completed b t) (B.cloud n ω.1)-v| < ε/2 := lt_of_not_ge fun he => h (Or.inr he)
  obtain ⟨h₁,hr₁⟩ := completed_time_rounding b hs
  obtain ⟨h₂,hr₂⟩ := completed_time_rounding b ht
  have ht' : s ≤ t+1 := by linarith [le_abs_self (s-t), hnear.trans_le (min_le_left ..)]
  have hr : |(completed b s : ℝ)/population b - (completed b t : ℝ)/population b| ≤ 3*η := by
    change 1/population b < η at hn
    obtain ⟨hlo,hhi⟩ := abs_lt.mp hnear
    exact abs_le.mpr ⟨by linarith [h₂.2], by linarith [h₁.2]⟩
  let X := B.cloud n ω.1
  have hdiff := (hbound b X _ _ (h₁.2.trans ht') (h₂.2.trans (by linarith))).trans
    (mul_le_mul_of_nonneg_left hr hC)
  have htri := abs_sub_le (V b (completed b s) X) (V b (completed b t) X) v
  change ε ≤ |V b (completed b s) X-v| at hbad
  change |V b (completed b t) X-v| < ε/2 at hgood
  linarith only [hbad,htri,hdiff,hgood,show C*(3*η) ≤ 3*(ε/8) by linarith only [hCη],hε]

end NestedSampling
