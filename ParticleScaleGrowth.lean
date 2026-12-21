module

public import ParticleScaleComparison
public import Mathlib.Topology.Order.LiminfLimsup

/-! # Target B. Growth rates under a late spectral bound

The start of the spectral bounds is fixed as the terminal level varies.
The interval before that start uses only the covariance inequality.
All conclusions concern the deterministic variance. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology
namespace ParticleReview

variable {b t l ρ : ℝ} {v a : ℝ → ℝ}

namespace ScaleEquation

theorem variance_split (h : ScaleEquation b v a) (ht : 0 ≤ t) (htb : t ≤ b) :
    scaleVariance b v = v 0 + (∫ u in (0:ℝ)..t, v u) + ∫ u in t..b, v u := by
  rw [add_assoc,intervalIntegral.integral_add_adjacent_intervals (h.iv_interval le_rfl ht htb)
    (h.iv_interval ht htb le_rfl), intervalIntegral.integral_of_le (ht.trans htb),
    integral_Ioc_eq_integral_Ioo]
  rfl

theorem late_le_variance (h : ScaleEquation b v a) (ht : 0 ≤ t) (htb : t ≤ b) :
    (∫ u in t..b, v u) ≤ scaleVariance b v := by
  rw [h.variance_split ht htb]
  exact le_add_of_nonneg_left (add_nonneg (h.nonneg 0 ⟨le_rfl,ht.trans htb⟩)
    (intervalIntegral.integral_nonneg ht (fun u hu => h.nonneg u ⟨hu.1,hu.2.trans htb⟩)))

private theorem early_le (h : ScaleEquation b v a) (ht : 0 ≤ t) (htb : t ≤ b)
    (K : ℝ) (hK : v t ≤ K) :
    v 0 + (∫ u in (0:ℝ)..t, v u) ≤ (1+t) * (Real.exp t * (K+1)) := by
  let B := Real.exp t * (K+1)
  have hp := h.nonneg t ⟨ht,htb⟩
  have he (s : ℝ) (hs : s ∈ Icc 0 t) : v s ≤ B := by
    have h₁ := h.upper hs.1 hs.2 htb (ρ := 1) (fun u hu => by
      rw [one_mul]
      exact (le_abs_self _).trans (h.abs_le u ⟨hs.1.trans hu.1,hu.2.trans htb⟩))
    rw [scaleProfile_eq (by norm_num : 2*(1:ℝ)-1 ≠ 0)] at h₁
    norm_num at h₁
    have h₂ := Real.exp_le_exp.mpr (sub_le_self t hs.1)
    unfold B
    linarith only [h₁,h₂,mul_le_mul h₂ hK hp (Real.exp_pos _).le]
  have hi := intervalIntegral.integral_mono_on ht (h.iv_interval le_rfl ht htb)
    (intervalIntegrable_const (c := B)) he
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hi
  rw [add_mul,one_mul]
  exact add_le_add (he 0 ⟨le_rfl,ht⟩) hi

/-- An integrated lower bound that loses only the variance at the start
of the late interval. -/
theorem late_lower (h : ScaleEquation b v a) (ht : 0 ≤ t) (htb : t ≤ b)
    (hl : ∀ u ∈ Icc t b, l * v u ≤ a u) :
    b - t - v t ≤ (1 - 2*l) * ∫ u in t..b, v u := by
  have hv := h.iv_interval ht htb le_rfl
  have ha := h.ia_interval ht htb le_rfl
  have hc : IntervalIntegrable (fun _ => (1:ℝ)) volume t b := intervalIntegrable_const
  have hi := intervalIntegral.integral_mono_on htb (hv.const_mul l) ha hl
  rw [intervalIntegral.integral_const_mul] at hi
  have he := h.difference ht htb le_rfl
  rw [h.terminal (ht.trans htb),intervalIntegral.integral_sub (hc.add (ha.const_mul 2)) hv,
    intervalIntegral.integral_add hc (ha.const_mul 2),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,smul_eq_mul] at he
  linarith

/-- Both errors in the linear bounds are independent of the terminal level. -/
theorem linear_bounds (h : ScaleEquation b v a) (ht : 0 ≤ t) (htb : t ≤ b)
    (hlρ : l ≤ ρ) (hρ : ρ < 1/2)
    (hband : ∀ u ∈ Icc t b, a u ∈ Icc (l * v u) (ρ * v u)) :
    scaleVariance b v ∈ Icc
      (b/(1-2*l) - (t+1/(1-2*ρ))/(1-2*l))
      (b/(1-2*ρ) + (1+t) * (Real.exp t * (1/(1-2*ρ)+1))) := by
  have hp : 0 < 1 - 2*ρ := by linarith
  have hv (u : ℝ) (hu : u ∈ Icc t b) : v u ≤ 1/(1-2*ρ) :=
    (h.comparison ht hu hband).2.trans (scaleProfile_le hρ _)
  have hK := hv t ⟨le_rfl,htb⟩
  constructor
  · refine le_trans ?_ (h.late_le_variance ht htb)
    rw [← sub_div,div_le_iff₀ (by linarith : 0 < 1 - 2*l)]
    linarith only [hK,h.late_lower ht htb (l := l) (fun u hu => (hband u hu).1)]
  · rw [h.variance_split ht htb,add_comm]
    apply add_le_add _ (h.early_le ht htb _ hK)
    have hi := intervalIntegral.integral_mono_on htb (h.iv_interval ht htb le_rfl)
      (intervalIntegrable_const (c := 1/(1-2*ρ))) hv
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_one_div] at hi
    exact hi.trans (div_le_div_of_nonneg_right (sub_le_self _ ht) hp.le)

end ScaleEquation

/-- Logarithmic growth in inverse mass. Here b is the log mass and the
covariance band is required only after the fixed time t. -/
theorem scaleGrowth {V : ℝ → ℝ} (ht : 0 ≤ t) (hl : 0 < l)
    (hlρ : l ≤ ρ) (hρ : ρ < 1/2)
    (h : ∀ b : ℝ, t ≤ b → ∃ v a, ScaleEquation b v a ∧ V b = scaleVariance b v ∧
      ∀ s ∈ Icc t b, a s ∈ Icc (l * v s) (ρ * v s)) :
    1 < 1/(1-2*l) ∧
    1/(1-2*l) ≤ liminf (fun b => V b / b) atTop ∧
    liminf (fun b => V b / b) atTop ≤ limsup (fun b => V b / b) atTop ∧
    limsup (fun b => V b / b) atTop ≤ 1/(1-2*ρ) := by
  let L := (t+1/(1-2*ρ))/(1-2*l)
  let U := (1+t) * (Real.exp t * (1/(1-2*ρ)+1))
  let f b := 1/(1-2*l) - L/b
  let g b := 1/(1-2*ρ) + U/b
  have hf : Tendsto f atTop (𝓝 (1/(1-2*l))) := by
    simpa only [sub_zero,f,id_eq] using
      ((tendsto_const_nhds (x := L)).div_atTop tendsto_id).const_sub (1/(1-2*l))
  have hg : Tendsto g atTop (𝓝 (1/(1-2*ρ))) := by
    simpa only [add_zero,g,id_eq] using
      ((tendsto_const_nhds (x := U)).div_atTop tendsto_id).const_add (1/(1-2*ρ))
  have hband : ∀ᶠ b in atTop, V b / b ∈ Icc (f b) (g b) := by
    filter_upwards [eventually_ge_atTop t,eventually_gt_atTop (0:ℝ)] with b hb hb'
    obtain ⟨v,a,he,hV,ha⟩ := h b hb
    obtain ⟨h₁,h₂⟩ := he.linear_bounds ht hb hlρ hρ ha
    have heq (y : ℝ) : b / y / b = 1/y := by
      rw [div_right_comm,div_self hb'.ne']
    rw [hV]
    constructor
    · have hd := div_le_div_of_nonneg_right h₁ hb'.le
      rw [sub_div,heq] at hd
      exact hd
    · have hd := div_le_div_of_nonneg_right h₂ hb'.le
      rw [add_div,heq] at hd
      exact hd
  have h₁ : f ≤ᶠ[atTop] (fun b => V b/b) := hband.mono fun _ hb => hb.1
  have h₂ : (fun b => V b/b) ≤ᶠ[atTop] g := hband.mono fun _ hb => hb.2
  have hb₁ := hf.isBoundedUnder_ge.mono_ge h₁
  have hb₂ := hg.isBoundedUnder_le.mono_le h₂
  refine ⟨?_,hf.liminf_eq.symm.le.trans (liminf_le_liminf h₁ hf.isBoundedUnder_ge
    hb₂.isCobounded_flip),liminf_le_limsup hb₂ hb₁,
    (limsup_le_limsup h₂ hb₁.isCobounded_flip hg.isBoundedUnder_le).trans hg.limsup_eq.le⟩
  rw [lt_div_iff₀ (by linarith : 0 < 1 - 2*l)]
  linarith

end ParticleReview
