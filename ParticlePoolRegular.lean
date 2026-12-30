module

public import ParticlePoolRepresentation
public import ParticlePoolLipschitz

/-! # Conditional sections with uniformly Lipschitz rank distributions

One scalar parameter suffices even when the conditional rank laws range
over infinitely many distributions. A symmetric gate uses the smaller
of the two section weights. Almost surely the two sections agree, so the
attempt uses the required coin for the current seed. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace ParticleReview.Pool

variable {X : Type} [MeasurableSpace X] {R : Kernel X X} [IsMarkovKernel R]
    {z : X → ℝ} {m : ℕ} {B : ℝ}

theorem measurable_section_mass (R : Kernel X X) [IsMarkovKernel R] (hz : Measurable z) :
    Measurable (fun t : ℝ × X => mass (R t.2) z t.1) := by
  have hm : Measurable (fun u : (ℝ × X) × X => if z u.2 < u.1.1 then (1:ℝ) else 0) :=
    Measurable.ite (measurableSet_lt (hz.comp measurable_snd) measurable_fst.fst)
      measurable_const measurable_const
  exact (hm.stronglyMeasurable.integral_kernel_prod_right'
    (κ := R.comap Prod.snd measurable_snd)).measurable

theorem mass_clamp {μ : Measure X} (hr : ∀ᵐ y ∂μ, z y ∈ Ico (0:ℝ) 1) (a : ℝ) :
    mass μ z (clamp a) = mass μ z a := by
  apply integral_congr_ae
  filter_upwards [hr] with y hy
  rcases le_total a 0 with ha | ha
  · simp [clamp,projIcc_of_le_left _ ha,hy.1.not_gt,(ha.trans hy.1).not_gt]
  rcases le_total 1 a with hb | hb
  · simp [clamp,projIcc_of_right_le _ hb,hy.2,hy.2.trans_le hb]
  · rw [clamp,projIcc_of_mem _ (show a ∈ Icc (0:ℝ) 1 from ⟨ha,hb⟩)]

def sectionCoin (R : Kernel X X) (z : X → ℝ) (m : ℕ) (p : Fin 1 → Mix.Weight) (x : X) :=
  weight m (mass (R x) z (p 0))

theorem measurable_sectionCoin (R : Kernel X X) [IsMarkovKernel R]
    (hm : 0 < m) (hz : Measurable z) :
    Measurable (fun t : (Fin 1 → Mix.Weight) × X => sectionCoin R z m t.1 t.2) :=
  (continuous_weight hm).measurable.comp ((measurable_section_mass R hz).comp
    ((measurable_subtype_coe.comp ((measurable_pi_apply 0).comp measurable_fst)).prodMk
      measurable_snd))

def symmetricGate (g : (Fin 1 → Mix.Weight) → X → Mix.Weight)
    (hg : Measurable (Function.uncurry g))
    (hB : 0 < B) (hl : ∀ p q x, |(g p x).val - (g q x).val| ≤ B * dist p q) :
    Gate.FilterFamily X 1 where
  prob p x y := ⟨min (g p x).val (g p y).val, le_min (g p x).2.1 (g p y).2.1,
    (min_le_left _ _).trans (g p x).2.2⟩
  measurable := by
    have hh := measurable_subtype_coe.comp hg
    apply Measurable.subtype_mk
    apply Measurable.min
    · exact hh.comp (measurable_fst.prodMk measurable_snd.fst)
    · exact hh.comp (measurable_fst.prodMk measurable_snd.snd)
  symm _ _ _ := Subtype.ext (min_comm _ _)
  bound := B
  pos := hB
  lip p q x y := (abs_min_sub_min_le_max _ _ _ _).trans (max_le (hl p q x) (hl p q y))

def regularGate (hm : 0 < m) (hz : Measurable z) (hB : 0 < B)
    (hl : ∀ x a b, |mass (R x) z a - mass (R x) z b| ≤ B * |a-b|) : Gate.FilterFamily X 1 :=
  symmetricGate (sectionCoin R z m) (measurable_sectionCoin R hm hz)
    (mul_pos (exists_weight_lip hm).choose_spec.1 hB) (by
      intro p q x
      rw [mul_assoc]
      refine ((exists_weight_lip hm).choose_spec.2 _ _).trans (mul_le_mul_of_nonneg_left
        ((hl x _ _).trans (mul_le_mul_of_nonneg_left ?_ hB.le))
          (exists_weight_lip hm).choose_spec.1.le)
      rw [← Real.dist_eq]
      exact dist_le_pi_dist p q 0)

def regular_of_clamp (hm : 0 < m) (hz : Measurable z)
    (hs : ∀ x, ∀ᵐ y ∂R x, R y = R x)
    (hc : ∀ x a, mass (R x) z (clamp a) = mass (R x) z a)
    (hB : 0 < B) (hl : ∀ x a b, |mass (R x) z a - mass (R x) z b| ≤ B * |a-b|) :
    Representation R m z 1 where
  gate := regularGate hm hz hB hl
  vector a _ := clamp a
  continuous := continuous_pi fun _ => continuous_projIcc
  stable := hs
  match_law a x := by
    refine ⟨weight m (mass (R x) z a),weight_pow_of_mem hm ?_,fun y hy => ?_⟩
    · refine ⟨integral_nonneg (fun y => ite_nonneg zero_le_one le_rfl),?_⟩
      simpa only [mass,Real.norm_eq_abs,probReal_univ,mul_one] using
        (le_abs_self _).trans (norm_integral_le_of_norm_le_const (μ := R x)
          (f := fun y => if z y < a then (1:ℝ) else 0) (C := 1)
          (ae_of_all _ fun y => by split <;> simp))
    · rw [Gate.kernel_apply, ← Fibres.coin_law]
      apply Measure.map_congr
      filter_upwards [measurePreserving_snd.quasiMeasurePreserving.ae (hs y)] with w hw
      simp [regularGate,symmetricGate,sectionCoin,hw,hy,hc]

def regular_representation (hm : 0 < m) (hz : Measurable z)
    (hs : ∀ x, ∀ᵐ y ∂R x, R y = R x)
    (hr : ∀ x, ∀ᵐ y ∂R x, z y ∈ Ico (0:ℝ) 1)
    (hB : 0 < B) (hl : ∀ x a b, |mass (R x) z a - mass (R x) z b| ≤ B * |a-b|) :
    Representation R m z 1 :=
  regular_of_clamp hm hz hs (fun x => mass_clamp (hr x)) hB hl

end ParticleReview.Pool
