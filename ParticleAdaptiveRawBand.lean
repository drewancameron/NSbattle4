module

public import ParticleAdaptiveOracle
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Topology.MetricSpace.Thickening

/-! # An inactive clipping interval on a fixed horizon

A compact graph of positive definite covariances has a single open
spectral band, stable under small errors in the unscaled covariance.
No eigenvector choices or separation of repeated eigenvalues are needed. -/

@[expose] public section
noncomputable section
open Set NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ} {c C κ H : ℝ}

/-- Spectral clipping fixes every symmetric matrix in the closed band. -/
theorem spectralClip_eq_self {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.IsHermitian)
    (h : spectrum ℝ B ⊆ Icc c C) : spectralClip c C B = B := by
  refine (cfc_congr (g := id) ?_).trans (cfc_id ℝ B hB.isSelfAdjoint)
  intro x hx
  exact (congrArg (max c) (min_eq_right (h hx).2)).trans (max_eq_right (h hx).1)

/-- One choice of clip bounds and one tolerance for all event times.
The tolerance is measured before multiplication by the scale factor. -/
structure RawBand (M : Model d) (κ H c C : ℝ) : Prop where
  pos : 0 < c
  lt : c < C
  stable : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Icc 0 H, ∀ A : Matrix (Fin d) (Fin d) ℝ,
    ‖A - oracleCov M s‖ ≤ δ →
    spectrum ℝ ((κ * Real.exp (2*s/d)) • A) ⊆ Ioo c C

/-- A countable exhaustion by positive intervals works for every compact
family of positive spectra. -/
theorem compact_spectral_band {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (S : X → Set ℝ) (ho : UpperHemicontinuous S)
    (hk : ∀ u ∈ K, IsCompact (S u)) (hp : ∀ u ∈ K, ∀ x ∈ S u, 0 < x) :
    ∃ n : ℕ, K ⊆ S ⁻¹' Iic (Ioo (1/((n:ℝ)+2)) ((n:ℝ)+2)) := by
  let I (n : ℕ) := Ioo (1/((n:ℝ)+2)) ((n:ℝ)+2)
  have hI : Monotone I := by
    intro m n h
    have hmn : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by gcongr
    exact Ioo_subset_Ioo (one_div_le_one_div_of_le (by positivity) hmn) hmn
  let U (n : ℕ) := S ⁻¹' Iic (I n)
  have hopen (n) : IsOpen (U n) :=
    upperHemicontinuous_iff_isOpen_preimage_Iic.mp ho _ isOpen_Ioo
  have hU : Monotone U := by
    intro m n h u hu
    change S u ⊆ I m at hu
    exact hu.trans (hI h)
  have hcover : K ⊆ ⋃ n, U n := by
    intro u hu
    apply mem_iUnion.mpr
    change ∃ n, S u ⊆ I n
    refine (hk u hu).elim_directed_cover I (fun _ => isOpen_Ioo) ?_ hI.directed_le
    intro x hx
    have hx' := hp u hu x hx
    obtain ⟨n,hn⟩ := exists_nat_gt (max (1/x) x)
    obtain ⟨hl,hu'⟩ := max_lt_iff.mp hn
    refine mem_iUnion.mpr ⟨n,?_⟩
    change 1/((n:ℝ)+2) < x ∧ x < (n:ℝ)+2
    exact ⟨(one_div_lt (by positivity) hx').mpr (by linarith),by linarith⟩
  exact hK.elim_directed_cover U hopen hcover hU.directed_le

/-- Upper hemicontinuity gives an open cover of the entire graph.
Pass to one interval first at a point, then over the compact horizon. -/
theorem rawBand_of_posDef (M : Model d) (hκ : 0 < κ)
    (hp : ∀ s ∈ Icc 0 H, (oracleCov M s).PosDef) :
    ∃ c C : ℝ, RawBand M κ H c C := by
  let G (s : ℝ) := (s, oracleCov M s)
  let B (u : ℝ × Matrix (Fin d) (Fin d) ℝ) := (κ * Real.exp (2*u.1/d)) • u.2
  have hG : IsCompact (G '' Icc 0 H) :=
    isCompact_Icc.image (continuous_id.prodMk (continuous_oracleCov M))
  have hB : Continuous B := by unfold B; fun_prop
  have ho : UpperHemicontinuous (fun u => spectrum ℝ (B u)) :=
    (upperHemicontinuous_spectrum ℝ (Matrix (Fin d) (Fin d) ℝ)).comp hB
  have hpos : ∀ u ∈ G '' Icc 0 H, ∀ x ∈ spectrum ℝ (B u), 0 < x := by
    rintro _ ⟨s,hs,rfl⟩ x hx
    have h : (B (G s)).PosDef := (hp s hs).smul (mul_pos hκ (Real.exp_pos _))
    exact h.isStrictlyPositive.spectrum_pos hx
  obtain ⟨n,hsub⟩ := compact_spectral_band hG _ ho
    (fun _ _ => spectrum.isCompact _) hpos
  obtain ⟨δ,hδ,hδsub⟩ := hG.exists_cthickening_subset_open
    (upperHemicontinuous_iff_isOpen_preimage_Iic.mp ho _ isOpen_Ioo) hsub
  have hlt : (1:ℝ) < n+2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcC := lt_trans ((div_lt_one (by positivity)).mpr hlt) hlt
  refine ⟨1/((n:ℝ)+2),(n:ℝ)+2,by positivity,hcC,δ,hδ,?_⟩
  intro s hs A ha
  change (s,A) ∈ (fun u => spectrum ℝ (B u)) ⁻¹' Iic (Ioo (1/((n:ℝ)+2)) ((n:ℝ)+2))
  apply hδsub
  apply Metric.mem_cthickening_of_dist_le (s,A) (G s) δ (G '' Icc 0 H) ⟨s,hs,rfl⟩
  rw [Prod.dist_eq]
  exact max_le ((dist_self s).le.trans hδ.le) (by rw [dist_eq_norm]; exact ha)

namespace RawBand
variable {M : Model d} (h : RawBand M κ H c C)
include h

theorem fit_eq {s : ℝ} (hs : s ∈ Icc 0 H) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (ha : ‖A - oracleCov M s‖ ≤ h.stable.choose) :
    Real.exp (-2*s/d) • spectralClip c C ((κ * Real.exp (2*s/d)) • A) = κ • A := by
  have hB := hA.smul (show IsSelfAdjoint (κ * Real.exp (2*s/d)) by simp [IsSelfAdjoint])
  rw [spectralClip_eq_self hB ((h.stable.choose_spec.2 s hs A ha).trans Ioo_subset_Icc_self),
    smul_smul, mul_left_comm, ← Real.exp_add]
  rw [show -2*s/(d:ℝ) + 2*s/d = 0 by ring, Real.exp_zero, mul_one]

theorem oracleFit_eq {s : ℝ} (hs : s ∈ Icc 0 H) : oracleFit M c C κ s = κ • oracleCov M s :=
  h.fit_eq hs (oracleCov_isHermitian M s) (by simpa using h.stable.choose_spec.1.le)

end RawBand
end ParticleReview
