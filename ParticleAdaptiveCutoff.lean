module

public import ParticleAdaptiveMoment
public import EvidenceProjection

/-! # Adaptive current-cutoff moments on the grid and on the entire horizon (G4.23) -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

/-- The current live maximum is Borel in the row noise after every completed event. -/
theorem measurable_currentMass (n k : ℕ) :
    Measurable (fun ω => S.currentMass n ω k) := by
  let f (i : Label n) (ω : Noise M.toSamplerData n) := M.mass (S.live n ω k i)
  have hf (i : Label n) : Measurable (f i) :=
    M.measurable_mass.comp ((measurable_pi_apply i).comp (S.measurable_live n k))
  convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hf i) using 1
  ext ω
  exact (Finset.sup'_apply Finset.univ_nonempty f ω).symm

/-- The current cutoff stays at its last completed value on a partial cell,
while the deterministic reference continues to evolve. -/
def scaledCurrentCutoffSup (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ t : ClockInterval H, Real.sqrt (population n) * |S.currentMass n ω (completed n t) - r t|

theorem measurable_scaledCurrentCutoffSup (n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Measurable (S.scaledCurrentCutoffSup n H) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let J := ⌈population n * H⌉₊
  let i (t : ClockInterval H) : Fin (J+1) := ⟨completed n t, Nat.lt_succ_of_le
    ((Nat.floor_le_ceil _).trans (Nat.ceil_mono (mul_le_mul_of_nonneg_left t.2.2 (by unfold population; positivity))))⟩
  let F (v : Fin (J+1) → ℝ) := ⨆ t : ClockInterval H, Real.sqrt (population n) * |v (i t) - r t|
  have hm : LowerSemicontinuous F := by
    apply lowerSemicontinuous_ciSup
    · intro v
      let B := Finset.univ.sup' Finset.univ_nonempty fun k => |v k|
      refine ⟨Real.sqrt (population n) * (B+1), forall_mem_range.mpr fun t => ?_⟩
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply (abs_sub _ _).trans (add_le_add (Finset.le_sup' (fun k => |v k|) (Finset.mem_univ (i t))) ?_)
      rw [r,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
      exact neg_nonpos.mpr t.2.1
    · intro t
      exact Continuous.lowerSemicontinuous (by fun_prop)
  let V (ω : Noise M.toSamplerData n) (k : Fin (J+1)) := S.currentMass n ω k
  have hV : Measurable V := Measurable.of_eval fun (k : Fin (J+1)) => S.measurable_currentMass n k
  exact hm.measurable.comp (f := V) hV

/-- G4.23's Q_N takes the current live mass after each completed replacement,
including the initial cloud and the last grid time at or below H. -/
def scaledCurrentCutoffGrid (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ j : Fin (completed n H + 1),
    Real.sqrt (population n) * |S.currentMass n ω j - r ((j.val:ℝ) / population n)|

theorem measurable_scaledCurrentCutoffGrid (n : ℕ) (H : ℝ) :
    Measurable (S.scaledCurrentCutoffGrid n H) := by
  unfold scaledCurrentCutoffGrid
  simp_rw [← Real.norm_eq_abs]
  exact Measurable.iSup fun j => (((S.measurable_currentMass n j).sub_const _).norm).const_mul _

theorem scaledCurrentCutoffGrid_nonneg (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) :
    0 ≤ S.scaledCurrentCutoffGrid n H ω :=
  Real.iSup_nonneg fun _ => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)

/-- G4.35 at the beginning of the actual completed cell. -/
theorem currentMass_sub_remainingWeight_le_grid (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) :
    |S.currentMass n ω (completed n t) - remainingWeight n (completed n t)| ≤
      S.scaledCurrentCutoffGrid n H ω / Real.sqrt (population n) := by
  have hN : 0 < population n := by unfold population; positivity
  have hj : completed n t ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 hN.le)
  let j : Fin (completed n H + 1) := ⟨_, Nat.lt_succ_of_le hj⟩
  have he : remainingWeight n (completed n t) = r ((completed n t:ℝ) / population n) := by
    simp [remainingWeight, r, population, neg_div]
  rw [he, le_div_iff₀ (Real.sqrt_pos.mpr hN), mul_comm]
  exact le_ciSup (f := fun i : Fin (completed n H + 1) =>
    Real.sqrt (population n) * |S.currentMass n ω i - r ((i.val:ℝ) / population n)|)
    (finite_range _).bddAbove j

/-- The partial cell changes only the reference mass, by at most 1/N. -/
theorem scaledCurrentCutoff_le_grid_add (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) :
    Real.sqrt (population n) * |S.currentMass n ω (completed n t) - r t| ≤
      S.scaledCurrentCutoffGrid n H ω + 1 / Real.sqrt (population n) := by
  have hN : 0 < population n := by unfold population; positivity
  have hgrid := (le_div_iff₀ (Real.sqrt_pos.mpr hN)).mp
    (S.currentMass_sub_remainingWeight_le_grid n ω ht)
  rw [mul_comm] at hgrid
  have hr := remainingWeight_sub_r_bounds n ht.1
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (remainingWeight n (completed n t)) _)
    (Real.sqrt_nonneg _)).trans ?_
  rw [mul_add, abs_of_nonneg hr.1]
  refine add_le_add hgrid ((mul_le_mul_of_nonneg_left hr.2 (Real.sqrt_nonneg _)).trans_eq ?_)
  have hs := Real.sqrt_pos.mpr hN
  field_simp
  exact Real.sq_sqrt hN.le

theorem le_scaledCurrentCutoffSup (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) :
    Real.sqrt (population n) * |S.currentMass n ω (completed n t) - r t| ≤
      S.scaledCurrentCutoffSup n H ω :=
  le_ciSup (f := fun s : ClockInterval H =>
    Real.sqrt (population n) * |S.currentMass n ω (completed n s) - r s|)
    ⟨_,forall_mem_range.mpr fun s => S.scaledCurrentCutoff_le_grid_add n ω s.2⟩ ⟨t,ht⟩

theorem scaledCurrentCutoffGrid_le_sup (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (ω : Noise M.toSamplerData n) :
    S.scaledCurrentCutoffGrid n H ω ≤ S.scaledCurrentCutoffSup n H ω := by
  have hN : 0 < population n := by unfold population; positivity
  apply ciSup_le
  intro j
  have hj : (j.val:ℝ) ≤ population n * H :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ j.2)).trans (Nat.floor_le (mul_nonneg hN.le hH))
  have ht : (j.val:ℝ) / population n ∈ Icc 0 H :=
    ⟨by positivity, (div_le_iff₀ hN).mpr (by rwa [mul_comm])⟩
  simpa only [completed_grid] using S.le_scaledCurrentCutoffSup n ω ht

theorem scaledCurrentCutoffSup_le_grid_add (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (ω : Noise M.toSamplerData n) :
    S.scaledCurrentCutoffSup n H ω ≤
      S.scaledCurrentCutoffGrid n H ω + 1 / Real.sqrt (population n) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  exact ciSup_le fun s : ClockInterval H => S.scaledCurrentCutoff_le_grid_add n ω s.2

variable {P : Type} (W : WalkFamily M P)

/-- The time supremum itself is bounded by the depth-one word maximum,
since the strict-cut rank estimate holds even within a cell. -/
theorem scaledCurrentCutoffSup_le_wordOrbitRecord (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (ω : Noise M.toSamplerData n) :
    S.scaledCurrentCutoffSup n H ω ≤
      ⨆ t : ClockInterval H, S.wordOrbitRecord W (fun _ : Fin 1 => fun _ => 1) 1 n ω t := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let F (_ : Fin 1) (_ : Point d) := (1:ℝ)
  have hf (i) : Measurable (F i) := measurable_const
  have hb (i x) : |F i x| ≤ 1 := le_of_eq abs_one
  let X (ω : Noise M.toSamplerData n) := ⨆ t : ClockInterval H, S.wordOrbitRecord W F 1 n ω t
  have hbdd (ω) : BddAbove (range fun t : ClockInterval H => S.wordOrbitRecord W F 1 n ω t) :=
    ⟨_,forall_mem_range.mpr fun t => (S.wordOrbitRecord_bounds W hf hb 1 n ω t.2).2⟩
  have hle (ω) (t : ClockInterval H) :
      Real.sqrt (population n) * |S.currentMass n ω (completed n t) - r t| ≤ X ω := by
    apply (S.scaled_currentMass_sub_r_le_strictCutError n ω t.2.1).trans
    apply le_trans _ (le_ciSup (hbdd ω) t)
    apply ciSup_le
    intro a
    let z : WalkOrbitIndex P 1 1 := ⟨0,[(W.net 0 (fun _ => 0),.cut a)],le_rfl⟩
    exact S.le_wordOrbitRecord W hf hb ω t.2.1 z
  exact ciSup_le (hle ω)

/-- Transfer one moment estimate to both cutoff maxima on the original row. -/
theorem scaledCurrentCutoff_moments_of_word (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {p : ENNReal} {C : ℝ}
    (hword : let X := fun ω => ⨆ t : ClockInterval H,
        S.wordOrbitRecord W (fun _ : Fin 1 => fun _ => 1) 1 n ω t
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ C) :
    MemLp (S.scaledCurrentCutoffSup n H) p (runLaw M.toSamplerData n) ∧
    lpNorm (S.scaledCurrentCutoffSup n H) p (runLaw M.toSamplerData n) ≤ C ∧
    MemLp (S.scaledCurrentCutoffGrid n H) p (runLaw M.toSamplerData n) ∧
    lpNorm (S.scaledCurrentCutoffGrid n H) p (runLaw M.toSamplerData n) ≤ C := by
  have hgrid (ω) : ‖S.scaledCurrentCutoffGrid n H ω‖ ≤ S.scaledCurrentCutoffSup n H ω := by
    rw [Real.norm_of_nonneg (S.scaledCurrentCutoffGrid_nonneg n H ω)]
    exact S.scaledCurrentCutoffGrid_le_sup n hH ω
  have hsup (ω) : ‖S.scaledCurrentCutoffSup n H ω‖ ≤
      ⨆ t : ClockInterval H, S.wordOrbitRecord W (fun _ : Fin 1 => fun _ => 1) 1 n ω t := by
    rw [Real.norm_of_nonneg ((norm_nonneg _).trans (hgrid ω))]
    exact S.scaledCurrentCutoffSup_le_wordOrbitRecord W n hH ω
  have hm := hword.1.mono' (S.measurable_scaledCurrentCutoffSup n hH).aestronglyMeasurable
    (ae_of_all _ hsup)
  have hb := (lpNorm_mono_real hword.1 hsup).trans hword.2
  exact ⟨hm,hb,hm.mono' (S.measurable_scaledCurrentCutoffGrid n H).aestronglyMeasurable
    (ae_of_all _ hgrid), (lpNorm_mono_real hm hgrid).trans hb⟩

/-- G4.23 at every positive integer order, for both the time supremum
and the completed grid maximum under the original product law. -/
theorem scaledCurrentCutoff_moments_order {H : ℝ} (E : S.Envelope H) (hsel : S.Selects W H)
    (p : ℕ) (hp : 0 < p) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      MemLp (S.scaledCurrentCutoffSup n H) p (runLaw M.toSamplerData n) ∧
      lpNorm (S.scaledCurrentCutoffSup n H) p (runLaw M.toSamplerData n) ≤ C ∧
      MemLp (S.scaledCurrentCutoffGrid n H) p (runLaw M.toSamplerData n) ∧
      lpNorm (S.scaledCurrentCutoffGrid n H) p (runLaw M.toSamplerData n) ≤ C := by
  obtain ⟨C,hC,hword⟩ := S.wordOrbitRecord_uniform_order W E hsel (m := 1) p hp hH
  refine ⟨C*((1:ℝ)+1)^2, by positivity, fun n => S.scaledCurrentCutoff_moments_of_word W n hH ?_⟩
  simpa only [Nat.cast_one] using hword (fun _ => fun _ => 1)
    (fun _ => measurable_const) (fun _ _ => abs_one.le) 0 rfl 1 n

end ParticleReview.AdaptiveRule
