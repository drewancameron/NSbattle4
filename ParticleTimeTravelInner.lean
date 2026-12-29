module

public import ParticleTimeTravelSupport
import all ParticleTimeEnergyConvex
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Module

/-! # A ball inside a robustly spanning convex hull

A lower bound on every absolute support function, with the origin
included, puts a ball around zero in the difference set. Average the
midpoints of d coordinate chords to place a smaller ball in the
original set. This avoids a choice of determinant or simplex volume.
-/

@[expose] public section
noncomputable section
open NestedSampling Set Metric
open scoped Pointwise RealInnerProductSpace
namespace ParticleReview.Shrinking
variable {d : ℕ} {K : Set (Point d)} {θ : ℝ}

private theorem travel_inner_diff (hc : Convex ℝ K) (ho : (0 : Point d) ∈ K)
    (hk : IsCompact K) (hs : ∀ v : Point d, ‖v‖ = 1 → ∃ x ∈ K, θ ≤ |⟪v,x⟫|) :
    closedBall (0 : Point d) θ ⊆ K - K := by
  have hK : IsCompact (K-K) := by
    have he : K-K = (fun p : Point d × Point d => p.1-p.2) '' (K ×ˢ K) := by
      ext a
      simp only [mem_sub, Set.mem_image,Prod.exists,Set.mem_prod,and_assoc]
      grind
    rw [he]
    exact (hk.prod hk).image (continuous_fst.sub continuous_snd)
  intro y hy
  by_contra hn
  obtain ⟨z,hz,hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (show (K-K).Nonempty from ⟨_,sub_mem_sub ho ho⟩) hK.isClosed.isComplete (hc.sub hc) y
  have hp : 0 < ‖y-z‖ := norm_sub_pos_iff.mpr (fun h => hn (h.symm ▸ hz))
  let v := ‖y-z‖⁻¹ • (y-z)
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_mul_cancel₀ hp.ne']
  obtain ⟨x,hx,h⟩ := hs v hv
  obtain ⟨p,hp',hpv⟩ : ∃ p ∈ K-K, θ ≤ ⟪v,p⟫ := by
    rcases le_total 0 ⟪v,x⟫ with hspos|hsneg
    · exact ⟨x-0,sub_mem_sub hx ho,by rwa [sub_zero,← abs_of_nonneg hspos]⟩
    · exact ⟨0-x,sub_mem_sub ho hx,by rwa [zero_sub,inner_neg_right,← abs_of_nonpos hsneg]⟩
  have hh : ⟪v,p-z⟫ ≤ 0 := by
    unfold v
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      ((norm_eq_iInf_iff_real_inner_le_zero (hc.sub hc) hz).mp hmin p hp')
  have he : ⟪v,y-z⟫ = ‖y-z‖ := by
    unfold v
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,inv_mul_cancel_left₀ hp.ne']
  have hb : ⟪v,y⟫ ≤ θ := by
    have hh := norm_inner_le_norm (𝕜 := ℝ) v y
    rw [Real.norm_eq_abs,hv,one_mul] at hh
    exact (le_abs_self _).trans (hh.trans (mem_closedBall_zero_iff.mp hy))
  rw [inner_sub_right] at hh he
  linarith only [hh,he,hb,hp,hpv]

theorem time_travel_inner_ball (hd : 0 < d) (hc : Convex ℝ K) (ho : (0 : Point d) ∈ K)
    (hk : IsCompact K) (ht : 0 < θ)
    (hs : ∀ v : Point d, ‖v‖ = 1 → ∃ x ∈ K, θ ≤ |⟪v,x⟫|) :
    ∃ z, closedBall z (θ/(2*d)) ⊆ K := by
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have h (i : Fin d) : ∃ a ∈ K, ∃ b ∈ K, a-b = θ • e i := by
    apply mem_sub.mp
    apply travel_inner_diff hc ho hk hs
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_of_nonneg ht.le,e.orthonormal.1 i,mul_one]
  choose a ha b hb he using h
  let c (i : Fin d) := (1/2:ℝ) • (a i+b i)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  refine ⟨∑ i, (d:ℝ)⁻¹ • c i,fun y hy => ?_⟩
  let z := ∑ i, (d:ℝ)⁻¹ • c i
  let x := y-z
  have hx : ‖x‖ ≤ θ/(2*d) := by simpa only [mem_closedBall,dist_eq_norm] using hy
  have hh (i : Fin d) : c i + (d:ℝ) • (x i • e i) ∈ K := by
    rw [smul_smul]
    apply energy_segment hc (show 0 < θ/2 by positivity)
    · rw [abs_mul,abs_of_pos hd',← Real.norm_eq_abs]
      have hv := (PiLp.norm_apply_le x i).trans hx
      linarith only [(le_div_iff₀ (by positivity : 0 < 2*(d:ℝ))).mp hv]
    · rw [show c i + (θ/2) • e i = a i by
        unfold c; rw [show θ/2 = 1/2*θ by ring,mul_smul,← he i]; module]
      exact ha i
    · rw [show c i + (θ/2) • (-e i) = b i by
        unfold c; rw [smul_neg,show θ/2 = 1/2*θ by ring,mul_smul,← he i]; module]
      exact hb i
  have hsum : ∑ _ : Fin d, (d:ℝ)⁻¹ = 1 := by simp [hd'.ne']
  have hg := hc.sum_mem (t := Finset.univ) (w := fun _ : Fin d => (d:ℝ)⁻¹)
    (fun _ _ => by positivity) hsum (fun i _ => hh i)
  have he' : ∑ i, x i • e i = x := e.sum_repr x
  simp only [smul_add,inv_smul_smul₀ hd'.ne',Finset.sum_add_distrib,he'] at hg
  change z + (y-z) ∈ K at hg
  simpa only [add_sub_cancel] using hg

end ParticleReview.Shrinking
