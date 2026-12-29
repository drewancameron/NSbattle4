module

public import ParticleAdaptiveTail
public import ParticleAdaptiveRemainder
import all ParticleAdaptiveTail
import HistoricalHigherMoments

/-! # A simultaneous Bernstein inequality with a random variance budget

G3.12–13 and raw variance II.3. Keep the tilt deterministic. The maximum
over tests and completed events is paid for by a single random variable.
The variance term is left inside the pathwise bound, so no exponential
moment assumption is imposed on it. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

private theorem crossing_maximum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] [Nonempty ι] (J p : ℕ) (hp : 0 < p)
    (Z : ι → ℕ → Ω → ℝ) (hm : ∀ i k, Measurable (Z i k))
    (ht : ∀ i a, 0 ≤ a → a * μ.real {ω | ∃ j ≤ J, a ≤ Z i j ω} ≤ 1) :
    ∃ U : Ω → ℝ, (∀ ω, 0 ≤ U ω) ∧ MemLp U p μ ∧
      lpNorm U p μ ≤ log (Fintype.card ι) + p ∧
      ∀ ω i j, j ≤ J → log (Z i j ω) ≤ U ω ∨ Z i j ω ≤ 0 := by
  classical
  let h := log (Fintype.card ι)
  let G (a : ι × Fin (J+1)) (ω : Ω) := log (max 1 (Z a.1 a.2 ω))
  let U (ω : Ω) := Finset.univ.sup' Finset.univ_nonempty (fun a => G a ω)
  have hh : 0 ≤ h := log_nonneg (by exact_mod_cast Fintype.card_pos (α := ι))
  have hu : Measurable U := by
    convert Finset.measurable_sup' Finset.univ_nonempty
      (fun a _ => (measurable_const.max (hm a.1 a.2)).log : ∀ a ∈ (Finset.univ : Finset
        (ι × Fin (J+1))), Measurable (G a)) using 1
    ext ω
    exact (Finset.sup'_apply Finset.univ_nonempty G ω).symm
  have hl (ω) (i : ι) (j : ℕ) (hj : j ≤ J) : log (max 1 (Z i j ω)) ≤ U ω :=
    Finset.le_sup' (fun a => G a ω) (Finset.mem_univ (i,⟨j,Nat.lt_succ_of_le hj⟩))
  have hn (ω) : 0 ≤ U ω := (log_nonneg (le_max_left _ _)).trans
    (hl ω (Classical.arbitrary ι) 0 (Nat.zero_le _))
  have tail (u : ℝ) (hu : 0 < u) : μ.real {ω | h + 1*u < U ω} ≤ exp (-u) := by
    let A i := {ω | ∃ j ≤ J, exp (h+u) ≤ Z i j ω}
    have hsub : {ω | h + 1*u < U ω} ⊆ ⋃ i, A i := by
      intro ω hω
      obtain ⟨⟨i,j⟩,_,he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun a => G a ω)
      change h + 1*u < U ω at hω
      rw [one_mul,show U ω = _ from he] at hω
      change h+u < log (max 1 (Z i j ω)) at hω
      rw [lt_log_iff_exp_lt (by positivity)] at hω
      exact mem_iUnion.mpr ⟨i,j,Nat.le_of_lt_succ j.isLt,
        (lt_max_iff.mp hω |>.resolve_left (not_lt.mpr (one_le_exp (by linarith)))).le⟩
    have hi (i) : μ.real (A i) ≤ exp (-(h+u)) := by
      rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _),mul_comm]
      exact ht i _ (exp_pos _).le
    calc
      _ ≤ μ.real (⋃ i, A i) := measureReal_mono hsub
      _ ≤ ∑ i, μ.real (A i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : ι, exp (-(h+u)) := Finset.sum_le_sum fun i _ => hi i
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        rw [show -(h+u) = -u-h by ring,exp_sub,exp_log (by positivity : 0 < (Fintype.card ι:ℝ))]
        field_simp
  obtain ⟨hm,hp'⟩ := lpNorm_le_add_mul_nat_of_exp_tail p hp hu hn hh zero_le_one tail
  refine ⟨U,hn,hm,by simpa [h] using hp',fun ω i j hj => ?_⟩
  rcases le_or_gt (Z i j ω) 0 with hz|hz
  · exact .inr hz
  exact .inl ((log_le_log hz (le_max_right _ _)).trans (hl ω i j hj))

/-- Pay for both signs at once. The initial N draws are included in
the same variance budget as the survivor predictions. -/
theorem sourceBernstein_family {ι : Type*} [Fintype ι] [Nonempty ι]
    (n J p : ℕ) (hp : 0 < p) (f : ι → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) {B t : ℝ} (hb : ∀ i x, |f i x| ≤ B)
    (ht : 0 ≤ t) (hs : t*(2*B) < 1) :
    let μ := runLaw M.toSamplerData n
    ∃ U : Noise M.toSamplerData n → ℝ, (∀ ω, 0 ≤ U ω) ∧ MemLp U p μ ∧
      lpNorm U p μ ≤ log (2 * (Fintype.card ι : ℝ)) + p ∧
      ∀ ω i j, j ≤ J → t * |S.sourceNumerator n (f i) j ω| ≤ U ω +
        bernsteinCoeff t B * (population n * S.sourceVarianceProxy n j (f i) ω) := by
  intro μ
  let g (i : Bool × ι) := if i.1 then f i.2 else -f i.2
  have hg (i) : Measurable (g i) := by unfold g; split; exact hf _; exact (hf _).neg
  have bg (i x) : |g i x| ≤ B := by unfold g; split; exact hb _ _; simpa using hb i.2 x
  let Z (i) := S.sourceBernsteinProcess n (g i) t B
  have hm (i k) : Measurable (Z i k) :=
    ((S.sourceBernsteinProcess_supermartingale n (hg i) (bg i) ht hs).stronglyAdapted k).measurable.mono
      ((completedFiltration M.toSamplerData n).le k) le_rfl
  obtain ⟨U,hn,hm,hu,h⟩ := crossing_maximum (μ := μ) J p hp Z hm
    (fun i _ ha => S.sourceBernsteinProcess_crossing n (hg i) (bg i) ht hs J ha)
  refine ⟨U,hn,hm,by simpa [Fintype.card_prod] using hu,?_⟩
  intro ω i j hj
  have he (a) := h ω (a,i) j hj
  simp only [Z,sourceBernsteinProcess_eq,log_exp,not_le.mpr (exp_pos _),or_false] at he
  rcases le_total 0 (S.sourceNumerator n (f i) j ω) with hz|hz
  · rw [abs_of_nonneg hz]
    exact sub_le_iff_le_add.mp (he true)
  · rw [abs_of_nonpos hz]
    have hh := he false
    simp only [g,Bool.false_eq_true,↓reduceIte,sourceNumerator_neg,sourceVarianceProxy_neg] at hh
    exact sub_le_iff_le_add.mp hh

end ParticleReview.AdaptiveRule
