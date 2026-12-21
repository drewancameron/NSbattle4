module

public import RefreshConcentration
public import HistoricalHigherMoments

/-! # Historical maxima on the physical refreshment rows (G4.15)

Use G3.10 at log L + u for each deterministic test before integrating
the union bound. This requires only prior invariance of each move. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem measurable_recordMean (n k : ℕ) {w : Point d → ℝ} (hw : Measurable w) :
    Measurable (fun ω => S.recordMean n ω k w) := by
  simp only [recordMean,liveMean,live]
  exact ((Finset.measurable_fun_sum _ fun j _ =>
    hw.comp ((measurable_pi_apply j).comp measurable_fst)).div_const _).add
      ((Finset.measurable_fun_sum _ fun j _ => hw.comp (S.measurable_birth n _)).div_const _)

/-- First line of G4.15. The historical record includes all initial positions
and all k births, counted with multiplicity under the actual row law. -/
theorem recordMean_family_lpNorm_le (hInv : ∀ R ∈ S.moves, R.Invariant M.prior)
    (n k p : ℕ) (hp : 0 < p)
    {H : ℝ} (hH : 0 ≤ H) (hk : k ≤ ⌈population n*H⌉₊) {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → Point d → ℝ) (hw : ∀ i, Measurable (w i)) (hn : ∀ i, 0 ≤ w i)
    {B : ℝ} (hb : ∀ i x, w i x ≤ B) {a : ℝ} (ha : ∀ i, (∫ x, w i x ∂M.prior) ≤ a) :
    let K := historyConcentrationConstant M H
    let X (ω : Noise M.toSamplerData n) := Finset.univ.sup' Finset.univ_nonempty (fun i => S.recordMean n ω k (w i))
    MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤
      2*K*a + K*B/population n * (log (Fintype.card ι) + p) := by
  classical
  intro K X
  let μ := runLaw M.toSamplerData n
  let N := population n
  let L : ℝ := Fintype.card ι
  let s := K*B/N
  let h := log L
  have hN : 0 < N := by dsimp [N,population]; positivity
  have hK : 0 < K := exp_pos _
  have hB : 0 ≤ B := (hn (Classical.arbitrary ι) 0).trans (hb _ _)
  have hs : 0 ≤ s := div_nonneg (mul_nonneg hK.le hB) hN.le
  have ha' : 0 ≤ a := (integral_nonneg (hn (Classical.arbitrary ι))).trans (ha _)
  have hcard : 1 ≤ L := by dsimp [L]; exact_mod_cast Fintype.card_pos (α := ι)
  have hh : 0 ≤ h := log_nonneg hcard
  have hVm (i : ι) := S.measurable_recordMean n k (hw i)
  have hXm : Measurable X := by
    convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hVm i) using 1
    ext ω
    exact (Finset.sup'_apply Finset.univ_nonempty (fun i ω => S.recordMean n ω k (w i)) ω).symm
  have hXn (ω) : 0 ≤ X ω := Finset.le_sup'_of_le _ (Finset.mem_univ (Classical.arbitrary ι))
    (S.recordMean_nonneg n ω k (hn _))
  have ht (u : ℝ) (hu : 0 < u) : μ.real {ω | (2*K*a+s*h)+s*u < X ω} ≤ exp (-u) := by
    rcases hB.eq_or_lt with he | hbpos
    · have hz (i : ι) : w i = 0 := funext fun x => le_antisymm ((hb i x).trans_eq he.symm) (hn i x)
      have hs₀ : s = 0 := by simp [s,← he]
      have hX₀ (ω) : X ω = 0 := by simp [X,hz,recordMean,liveMean]
      have hmul : 0 ≤ 2*K*a := by positivity
      simpa [hs₀,hX₀,not_lt.mpr hmul] using exp_nonneg (-u)
    let A (i : ι) := {ω | 2*K*a+s*(h+u) < S.recordMean n ω k (w i)}
    have hsub : {ω | (2*K*a+s*h)+s*u < X ω} ⊆ ⋃ i, A i := by
      intro ω hω
      obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => S.recordMean n ω k (w i))
      change X ω = _ at hi
      apply mem_iUnion.mpr
      exact ⟨i,by change _ < S.recordMean n ω k (w i); rw [← hi]; simpa [mul_add,add_assoc] using hω⟩
    have hsingle (i : ι) : μ.real (A i) ≤ exp (-(h+u)) := by
      apply (measureReal_mono (μ := μ) ?_).trans (S.recordMean_exponential_tail hInv n k hH hk
        (hw i) (hn i) hbpos (hb i) (h+u))
      intro ω hω
      change 2*K*(∫ x, w i x ∂M.prior) + K*B*(h+u)/N < S.recordMean n ω k (w i)
      change 2*K*a + s*(h+u) < S.recordMean n ω k (w i) at hω
      dsimp only [s] at hω
      rw [div_mul_eq_mul_div] at hω
      have h' := mul_le_mul_of_nonneg_left (ha i) (show 0 ≤ 2*K by positivity)
      linarith
    calc
      _ ≤ μ.real (⋃ i, A i) := measureReal_mono hsub
      _ ≤ ∑ i, μ.real (A i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _i : ι, exp (-(h+u)) := Finset.sum_le_sum fun i _ => hsingle i
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        change L*exp (-(log L+u)) = _
        rw [show -(log L+u) = -u-log L by ring,exp_sub,exp_log (by linarith : 0 < L)]
        field_simp
  obtain ⟨hm,hp'⟩ := lpNorm_le_add_mul_nat_of_exp_tail p hp hXm hXn
    (show 0 ≤ 2*K*a+s*h by positivity) hs ht
  exact ⟨hm,hp'.trans_eq (by dsimp only [s,N,L,h]; ring)⟩

end NestedSampling.RefreshSchedule
