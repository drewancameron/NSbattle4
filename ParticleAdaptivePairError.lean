module

public import ParticleAdaptiveMoment

/-! # A common error bound for close-walk comparisons

For G3.34–35, separate the unit cut, the entire historical atom, and the
victim and interpolation correction. A small pointwise test envelope can
then multiply this same random bound at every stage of a common prefix.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M) {P : Type} (W : WalkFamily M P)

def pairError (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  2*exp H * (⨆ t : ClockInterval H, S.wordOrbitRecord W (fun _ : Fin 1 => fun _ => 1) 1 n ω t) +
    sqrt (population n)*S.historicalAtomMaximum n ⌈population n*H⌉₊ ω + 3 / sqrt (population n)

theorem pairError_nonneg (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) :
    0 ≤ S.pairError W n H ω := by
  refine add_nonneg (add_nonneg (mul_nonneg (by positivity) ?_)
    (mul_nonneg (sqrt_nonneg _) (S.historicalAtomMaximum_nonneg ..))) (by positivity)
  exact Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _

theorem le_pairError (n : ℕ) (ω : Noise M.toSamplerData n) {H t : ℝ} (ht : t ∈ Icc 0 H) :
    2*exp H*S.strictCutError n ω t + sqrt (population n)*S.historicalAtomMaximum n ⌈population n*H⌉₊ ω +
      3 / sqrt (population n) ≤ S.pairError W n H ω := by
  let F := fun _ : Fin 1 => fun _ : Point d => (1:ℝ)
  have hf : ∀ i, Measurable (F i) := fun _ => measurable_const
  have hb : ∀ i x, |F i x| ≤ 1 := by simp [F]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl) le_rfl
  refine le_trans ?_ (le_ciSup (f := fun s : ClockInterval H => S.wordOrbitRecord W F 1 n ω s)
    ⟨_,forall_mem_range.mpr fun s => (S.wordOrbitRecord_bounds W hf hb 1 n ω s.2).2⟩ ⟨t,ht⟩)
  apply ciSup_le
  intro a
  exact S.le_wordOrbitRecord W hf hb ω ht.1
    (⟨0,[(W.net 0 (fun _ => 0),.cut a)],le_rfl⟩ : WalkOrbitIndex P 1 1)

/-- All positive integer moments of the same majorant on the selected row.
Its constant is independent of the terminal pair, prefix and mass. -/
theorem pairError_moments {H : ℝ} (E : S.Envelope H) (hsel : S.Selects W H)
    (p : ℕ) (hp : 0 < p) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, MemLp (S.pairError W n H) p (runLaw M.toSamplerData n) ∧
      lpNorm (S.pairError W n H) p (runLaw M.toSamplerData n) ≤ C := by
  obtain ⟨B,hB,h⟩ := S.wordOrbitRecord_uniform_order W E hsel (m := 1) p hp hH
  have hn : 0 ≤ E.binMomentBound p :=
    lpNorm_nonneg.trans (S.lpNorm_scaled_historicalAtomMaximum_uniform_bins E 0 p hp hH)
  refine ⟨2*exp H*(B*((1:ℝ)+1)^2) + E.binMomentBound p + 3/sqrt 2, by positivity, fun n => ?_⟩
  let μ := runLaw M.toSamplerData n
  let N := population n
  let F := fun _ : Fin 1 => fun _ : Point d => (1:ℝ)
  let X (ω) := ⨆ t : ClockInterval H, S.wordOrbitRecord W F 1 n ω t
  let Y (ω) := sqrt N * S.historicalAtomMaximum n ⌈N*H⌉₊ ω
  let c := 3/sqrt N
  let Z := fun _ : Noise M.toSamplerData n => c
  have hN : (2:ℝ) ≤ N := by unfold N population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc : 0 ≤ c := by unfold c; positivity
  have hp' : 1 ≤ (p:ENNReal) := by exact_mod_cast hp
  obtain ⟨hx,hx'⟩ := h F (fun _ => measurable_const) (by simp [F]) 0 rfl 1 n
  have hx'' : lpNorm ((2*exp H) • X) p μ ≤ 2*exp H*(B*((1:ℝ)+1)^2) := by
    rw [lpNorm_const_smul,Real.nnnorm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_one] using hx') (by positivity)
  have hy : MemLp Y p μ := (S.lpNorm_scaled_historicalAtomMaximum_le_bins E n p hp hH).1
  have hy' : lpNorm Y p μ ≤ E.binMomentBound p :=
    S.lpNorm_scaled_historicalAtomMaximum_uniform_bins E n p hp hH
  have hz : MemLp Z p μ := memLp_const c
  have hz' : lpNorm Z p μ ≤ 3/sqrt 2 := by
    have he : lpNorm Z p μ = c := by simp [Z,μ,hp.ne',Real.norm_eq_abs,abs_of_nonneg hc]
    rw [he]
    exact div_le_div_of_nonneg_left (by norm_num) (sqrt_pos.mpr (by norm_num)) (sqrt_le_sqrt hN)
  have hm : MemLp ((2*exp H) • X) p μ := hx.const_smul _
  change MemLp ((2*exp H) • X + Y + Z) p μ ∧ lpNorm ((2*exp H) • X + Y + Z) p μ ≤ _
  exact ⟨(hm.add hy).add hz, (lpNorm_add_le (hm.add hy) hp').trans
    (add_le_add ((lpNorm_add_le hm hp').trans (add_le_add hx'' hy')) hz')⟩

end ParticleReview.AdaptiveRule
