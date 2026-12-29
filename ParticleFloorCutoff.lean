module

public import ParticleFloorOrbitMoment
public import ParticleAdaptiveCutoff
public import EvidenceProjection

/-! # Adaptive current-cutoff moments on the grid and on the entire horizon (G4.23) -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)
variable {P : Type} (W : FloorWalkFamily M P)

/-- The time supremum itself is bounded by the depth-one word maximum,
since the strict-cut rank estimate holds even within a cell. -/
theorem scaledCurrentCutoffSup_le_floorWordOrbitRecord (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (ω : Noise M.toSamplerData n) :
    S.scaledCurrentCutoffSup n H ω ≤
      ⨆ t : ClockInterval H, S.floorWordOrbitRecord W (fun _ : Fin 1 => fun _ => 1) 1 n ω t := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let F (_ : Fin 1) (_ : Point d) := (1:ℝ)
  have hf (i) : Measurable (F i) := measurable_const
  have hb (i x) : |F i x| ≤ 1 := le_of_eq abs_one
  let X (ω : Noise M.toSamplerData n) := ⨆ t : ClockInterval H, S.floorWordOrbitRecord W F 1 n ω t
  have hbdd (ω) : BddAbove (range fun t : ClockInterval H => S.floorWordOrbitRecord W F 1 n ω t) :=
    ⟨_,forall_mem_range.mpr fun t => (S.floorWordOrbitRecord_bounds W hf hb 1 n ω t.2).2⟩
  have hle (ω) (t : ClockInterval H) :
      Real.sqrt (population n) * |S.currentMass n ω (completed n t) - r t| ≤ X ω := by
    apply (S.scaled_currentMass_sub_r_le_strictCutError n ω t.2.1).trans
    apply le_trans _ (le_ciSup (hbdd ω) t)
    apply ciSup_le
    intro a
    let z : WalkOrbitIndex P 1 1 := ⟨0,[(W.net 0 (fun _ => 0),.cut a)],le_rfl⟩
    exact S.le_floorWordOrbitRecord W hf hb ω t.2.1 z
  exact ciSup_le (hle ω)

/-- Transfer one moment estimate to both cutoff maxima on the original row. -/
theorem floorScaledCurrentCutoff_moments_of_word (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {p : ENNReal} {C : ℝ}
    (hword : let X := fun ω => ⨆ t : ClockInterval H,
        S.floorWordOrbitRecord W (fun _ : Fin 1 => fun _ => 1) 1 n ω t
      MemLp X p (runLaw M.toSamplerData n) ∧ lpNorm X p (runLaw M.toSamplerData n) ≤ C) :
    MemLp (S.scaledCurrentCutoffSup n H) p (runLaw M.toSamplerData n) ∧
    lpNorm (S.scaledCurrentCutoffSup n H) p (runLaw M.toSamplerData n) ≤ C ∧
    MemLp (S.scaledCurrentCutoffGrid n H) p (runLaw M.toSamplerData n) ∧
    lpNorm (S.scaledCurrentCutoffGrid n H) p (runLaw M.toSamplerData n) ≤ C := by
  have hgrid (ω) : ‖S.scaledCurrentCutoffGrid n H ω‖ ≤ S.scaledCurrentCutoffSup n H ω := by
    rw [Real.norm_of_nonneg (S.scaledCurrentCutoffGrid_nonneg n H ω)]
    exact S.scaledCurrentCutoffGrid_le_sup n hH ω
  have hsup (ω) : ‖S.scaledCurrentCutoffSup n H ω‖ ≤
      ⨆ t : ClockInterval H, S.floorWordOrbitRecord W (fun _ : Fin 1 => fun _ => 1) 1 n ω t := by
    rw [Real.norm_of_nonneg ((norm_nonneg _).trans (hgrid ω))]
    exact S.scaledCurrentCutoffSup_le_floorWordOrbitRecord W n hH ω
  have hm := hword.1.mono' (S.measurable_scaledCurrentCutoffSup n hH).aestronglyMeasurable
    (ae_of_all _ hsup)
  have hb := (lpNorm_mono_real hword.1 hsup).trans hword.2
  exact ⟨hm,hb,hm.mono' (S.measurable_scaledCurrentCutoffGrid n H).aestronglyMeasurable
    (ae_of_all _ hgrid), (lpNorm_mono_real hm hgrid).trans hb⟩

/-- G4.23 at every positive integer order, for both the time supremum
and the completed grid maximum under the original product law. -/
theorem floorScaledCurrentCutoff_moments_order {H : ℝ} (hsel : S.FloorSelects W H)
    (p : ℕ) (hp : 0 < p) (hH : 0 ≤ H) {D : ℝ}
    (hAtom : ∀ n, let N := population n
                  let A := fun ω => Real.sqrt N * S.historicalAtomMaximum n ⌈N*H⌉₊ ω
                  MemLp A p (runLaw M.toSamplerData n) ∧ lpNorm A p (runLaw M.toSamplerData n) ≤ D) {B : ℝ} (hB : 0 ≤ B)
    (hsrc : ∀ (F : Fin 1 → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ k n,
        MemLp (S.floorWordOrbitSource W F k n H) p (runLaw M.toSamplerData n) ∧
        lpNorm (S.floorWordOrbitSource W F k n H) p (runLaw M.toSamplerData n) ≤ B*((k:ℝ)+1)^2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      MemLp (S.scaledCurrentCutoffSup n H) p (runLaw M.toSamplerData n) ∧
      lpNorm (S.scaledCurrentCutoffSup n H) p (runLaw M.toSamplerData n) ≤ C ∧
      MemLp (S.scaledCurrentCutoffGrid n H) p (runLaw M.toSamplerData n) ∧
      lpNorm (S.scaledCurrentCutoffGrid n H) p (runLaw M.toSamplerData n) ≤ C := by
  obtain ⟨C,hC,hword⟩ := S.floorWordOrbitRecord_uniform_order_of_source W hsel (m := 1) p hp hH hAtom hB hsrc
  refine ⟨C*((1:ℝ)+1)^2, by positivity, fun n => S.floorScaledCurrentCutoff_moments_of_word W n hH ?_⟩
  simpa only [Nat.cast_one] using hword (fun _ => fun _ => 1)
    (fun _ => measurable_const) (fun _ _ => abs_one.le) 0 rfl 1 n

end ParticleReview.AdaptiveRule
