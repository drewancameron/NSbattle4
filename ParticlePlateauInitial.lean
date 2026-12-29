module

public import ParticlePlateauRarity
public import ParticlePlateauPayoff

/-! # Sharp initial absence for a sequence of finite priors

The number of states, masses and selected region can vary from row to row.
The bin probabilities determine initial absence independently of the subsequent
schedule. For the whole-particle copying schedule we also identify permanent
failure at a strict rank cut with initial absence. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview

/-- The criterion holds even if the expected initial counts oscillate. -/
theorem absence_power_vanish_iff {a : ℕ → ℝ} (hle : ∀ n, a n ≤ 1) :
    Tendsto (fun n => (1 - a n)^(n+2)) atTop (𝓝 0) ↔
      Tendsto (fun n => population n * a n) atTop atTop := by
  refine ⟨fun h => tendsto_atTop.2 fun B => ?_, absence_power_vanish hle⟩
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n => population n * (B / population n)) atTop (𝓝 B) :=
    tendsto_const_nhds.congr fun n => (mul_div_cancel₀ B (by unfold population; positivity)).symm
  filter_upwards [h.eventually_lt (absence_power_limit ht) (Real.exp_pos _),
    hN.eventually (eventually_ge_atTop B)] with n hlt hB
  have hp : 0 < population n := by unfold population; positivity
  by_contra! hn
  have ha := (lt_div_iff₀ hp).mpr (show a n * population n < B by rwa [mul_comm])
  exact hlt.not_ge (pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hp).mpr hB))
    (sub_le_sub_left ha.le 1) _)

variable {d : ℕ}

/-- The miss probability of the original pure-copy schedule tends to zero
exactly when the expected count inside the cut tends to infinity. -/
theorem pureCopy_miss_vanish_iff (M : Model d) {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | ¬ ∃ j, (pureCopy M).currentMass n ω j < r (b n)}) atTop (𝓝 0) ↔
      Tendsto (fun n => population n * r (b n)) atTop atTop := by
  simp_rw [fun n => pureCopy_miss_exact M n (hb n)]
  exact absence_power_vanish_iff fun n => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hb n))

namespace Plateau.Weights
variable {M : Model d}

theorem region_mass {m : ℕ} (w : Weights m) (A : Finset (Fin m)) :
    w.prior.real {x | x.1 ∈ A} = ∑ i ∈ A, w.p i := by
  have hA : MeasurableSet {x : Fin m × U | x.1 ∈ A} := A.measurableSet.preimage measurable_fst
  rw [← integral_indicator_one hA]
  simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  rw [w.integral_payoff (fun i => if i ∈ A then 1 else 0)]
  simp [mul_ite, Finset.sum_ite_mem]

/-- Probability of no initial label in a region of states, on the full
target law including the auxiliary coordinates and all future blocks. -/
theorem initial_absence_exact {m : ℕ} (w : Weights m) {S : RefreshSchedule M}
    (P : RankPresentation S (Fin m × U)) (hp : P.prior = w.prior)
    (A : Finset (Fin m)) (n : ℕ) :
    (P.targetLaw n).real {ζ | ∀ i, (ζ.1 i).1 ∉ A} = (1 - ∑ i ∈ A, w.p i)^(n+2) := by
  let B := {x : Fin m × U | x.1 ∈ A}
  have hB : MeasurableSet B := A.measurableSet.preimage measurable_fst
  have he : {ζ : RankPresentation.TargetNoise M (Fin m × U) n | ∀ i, (ζ.1 i).1 ∉ A} =
      (univ.pi fun _ : Label n => Bᶜ) ×ˢ univ := by
    ext ζ
    simp [Set.mem_pi,B]
  have hmass : P.prior.real Bᶜ = 1 - ∑ i ∈ A, w.p i := by
    rw [probReal_compl_eq_one_sub hB, hp, w.region_mass]
  rw [he, measureReal_def, RankPresentation.targetLaw, Measure.prod_prod, measure_univ,
    mul_one, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow]
  exact congrArg (· ^ (n+2)) hmass

variable {m : ℕ → ℕ} (w : ∀ n, Weights (m n)) {S : ℕ → RefreshSchedule M}
  (P : ∀ n, RankPresentation (S n) (Fin (m n) × U)) (hp : ∀ n, (P n).prior = (w n).prior)
  (A : ∀ n, Finset (Fin (m n)))
include hp

theorem initial_absence_limit {l : ℝ}
    (hl : Tendsto (fun n => population n * ∑ i ∈ A n, (w n).p i) atTop (𝓝 l)) :
    Tendsto (fun n => ((P n).targetLaw n).real {ζ | ∀ i, (ζ.1 i).1 ∉ A n})
      atTop (𝓝 (Real.exp (-l))) :=
  (absence_power_limit hl).congr fun n => ((w n).initial_absence_exact (P n) (hp n) (A n) n).symm

theorem initial_absence_vanish_iff :
    Tendsto (fun n => ((P n).targetLaw n).real {ζ | ∀ i, (ζ.1 i).1 ∉ A n}) atTop (𝓝 0) ↔
      Tendsto (fun n => population n * ∑ i ∈ A n, (w n).p i) atTop atTop := by
  simp_rw [fun n => (w n).initial_absence_exact (P n) (hp n) (A n) n]
  exact absence_power_vanish_iff fun n => by rw [← (w n).region_mass]; exact measureReal_le_one

end Plateau.Weights
end ParticleReview
