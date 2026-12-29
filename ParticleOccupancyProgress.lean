module

public import ParticleOccupancyReciprocalCount
public import ParticleOccupancyContinue

/-! # Filling a strict cut while avoiding a specified Borel set

The good event records both the number of labels under the cut and
avoidance through the entire history. A birth into the allowed part
advances the count unless the cut is already full. These two disjoint
possibilities give a recursion on deterministic prefix probabilities. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {A B : Set (Point d)} {n t k : ℕ} {a : ℝ}

/-- All counts include multiplicities. Avoidance starts at initialization. -/
def occupancyProgress (M : Model d) (A : Set (Point d)) (a : ℝ) (n t k : ℕ) :
    Set (Noise M.toSamplerData n) :=
  {ω | currentMass M n ω k < r 1 ∧
    (∀ l ≤ k, ∀ i, live M.toSamplerData n ω l i ∉ A) ∧
    (t:ℝ) ≤ strictCount M a n ω k}

theorem measurable_occupancyProgress (hA : MeasurableSet A) (a : ℝ) (n t k : ℕ) :
    MeasurableSet[deletionSigma M.toSamplerData n k] (occupancyProgress M A a n t k) := by
  let D := M.toSamplerData
  let : MeasurableSpace (Noise D n) := deletionSigma D n k
  refine (measurableSet_lt (measurable_currentMass_deletion M n k) measurable_const).inter
    (MeasurableSet.inter ?_ (measurableSet_le measurable_const
      (measurable_strictCount_deletion M a n k)))
  exact measurable_occupancyMissed M hA n k

private theorem progress_extend {ω : Noise M.toSamplerData n}
    (h : ω ∈ occupancyProgress M A a n t k) (hb : birth M.toSamplerData n ω (k+1) ∉ A) :
    ω ∈ occupancyProgress M A a n t (k+1) := by
  refine ⟨(antitone_currentMass M n ω (Nat.le_succ k)).trans_lt h.1,?_,
    h.2.2.trans (strictCount_mono M a n ω (Nat.le_succ k))⟩
  exact occupancyMissed_succ M h.2.1 hb

private theorem progress_incomplete {ω : Noise M.toSamplerData n} (ht : t < n+2)
    (h : ω ∈ occupancyProgress M A a n t k \ occupancyProgress M A a n (t+1) k) :
    a ≤ currentMass M n ω k := by
  by_contra! hlt
  apply h.2
  refine ⟨h.1.1,h.1.2.1,?_⟩
  rw [strictCount_full hlt,population]
  exact_mod_cast (show t+1 ≤ n+2 from ht)

theorem occupancy_recursion (M : Model d) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {A B : Set (Point d)} {a : ℝ} (n : ℕ),
      MeasurableSet A → MeasurableSet B → (∀ x ∈ A, M.mass x < r 1) →
      (∀ x ∈ B, M.mass x < a) → Disjoint A B →
      let x := fun t k => (runLaw M.toSamplerData n).real (occupancyProgress M A a n t k)
      let s := 1 - C * M.prior.real A
      (∀ t k, s * x t k ≤ x t (k+1)) ∧
      (∀ t, t < n+2 → ∀ k, s * x (t+1) k + c * M.prior.real B *
        (x t k - x (t+1) k) ≤ x (t+1) (k+1)) := by
  obtain ⟨C,hC,hupper⟩ := occupancy_birth_upper M
  obtain ⟨c,hc,hlower⟩ := occupancy_birth_lower M
  refine ⟨C,c,hC,hc,?_⟩
  intro A B a n hA hB ha hb hd x s
  let μ := runLaw M.toSamplerData n
  let P := occupancyProgress M A a n
  let F := fun (D : Set (Point d)) (k : ℕ) =>
    {ω : Noise M.toSamplerData n | birth M.toSamplerData n ω (k+1) ∈ D}
  have hp (t k) : MeasurableSet[deletionSigma M.toSamplerData n k] (P t k) :=
    measurable_occupancyProgress hA a n t k
  have hm (t k) : MeasurableSet (P t k) :=
    ((deletionSigma_le_completed_succ M.toSamplerData n k).trans
      ((completedFiltration M.toSamplerData n).le _)) _ (hp t k)
  have hstay (t k) : s * x t k ≤ μ.real (P t k \ F A k) := by
    have hu := hupper n k hA ha (hp t k) (fun _ h => h.2.1 k le_rfl)
    have hf : MeasurableSet (F A k) := measurable_birth M.toSamplerData n _ hA
    change μ.real (P t k ∩ F A k) ≤ C * M.prior.real A * μ.real (P t k) at hu
    change (1 - C * M.prior.real A) * μ.real (P t k) ≤ _
    linarith only [hu,measureReal_inter_add_sdiff (μ := μ) (s := P t k) hf]
  refine ⟨fun t k => (hstay t k).trans (measureReal_mono fun _ h =>
    progress_extend h.1 h.2),?_⟩
  intro t ht k
  let E := P t k \ P (t+1) k
  have he : MeasurableSet[deletionSigma M.toSamplerData n k] E :=
    (hp t k).diff (hp (t+1) k)
  have hsub : P (t+1) k ⊆ P t k := fun _ h => ⟨h.1,h.2.1,
    (Nat.cast_le.mpr (Nat.le_succ t)).trans h.2.2⟩
  have hl := hlower n k hB he fun _ h =>
    ⟨fun y hy => (hb y hy).trans_le (progress_incomplete ht h),h.1.1⟩
  have hx : x t k - x (t+1) k = μ.real E :=
    (measureReal_sdiff hsub (hm _ _)).symm
  rw [hx]
  refine (add_le_add (hstay (t+1) k) hl).trans ?_
  have hdis : Disjoint (P (t+1) k \ F A k) (E ∩ F B k) :=
    Set.disjoint_left.mpr fun _ h h' => h'.1.2 h.1
  rw [← measureReal_union hdis (((hm _ _).diff (hm _ _)).inter
    (measurable_birth M.toSamplerData n _ hB))]
  refine measureReal_mono ?_
  rintro ω (h|h)
  · exact progress_extend h.1 h.2
  have hu := progress_extend h.1.1 (fun ha' => Set.disjoint_left.mp hd ha' h.2)
  refine ⟨hu.1,hu.2.1,?_⟩
  rw [strictCount_succ (progress_incomplete ht h.1),Nat.cast_succ,
    show rankMark M a (birth M.toSamplerData n ω (k+1)) = 1 from ite_eq_left (hb _ h.2)]
  exact add_le_add_left h.1.1.2.2 _

end ParticleReview.Shrinking
