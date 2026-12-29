module

public import RankRecordMoments
public import ParticleSuccess
public import ParticleJointLaw

/-! # A3 and T2 on the target cloud

The fresh permutation and all proposals come from the target event
blocks. At every completed event the maximum is computed from target
masses. Neither a right inverse to the encoding nor a likelihood-value
identity is required. The payoff in the sum is the target mark itself. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling ParticleReview
namespace NestedSampling.RankPresentation
variable {d : ℕ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
  [MeasurableSpace E] (P : RankPresentation S E)

/-- The deletion at event j uses the cloud after j−1 replacements. -/
def targetDeleted (n : ℕ) (ζ : TargetNoise M E n) (j : ℕ) : E :=
  let X := P.targetLive n ζ (j-1)
  X (P.victim X (ζ.2 (j-1)).1)

def targetLiveMean (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) (g : E → ℝ) : ℝ :=
  (∑ i, g (P.targetLive n ζ k i)) / population n

def targetCurrentMass (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => P.mass (P.targetLive n ζ k i))

def targetHit (H b : ℝ) (n : ℕ) (ζ : TargetNoise M E n) : ℕ :=
  ((Finset.range (completed n H)).filter (fun j => r b ≤ P.targetCurrentMass n ζ j)).card

def targetHitSuccess (H b : ℝ) (n : ℕ) (ζ : TargetNoise M E n) : Bool :=
  decide (P.targetCurrentMass n ζ (completed n H) < r b)

def targetHitValue (H b : ℝ) (g : E → ℝ) (i : Fin 4) (n : ℕ) (ζ : TargetNoise M E n) : ℝ :=
  let j := P.targetHit H b n ζ
  let p := (1 - 1 / population n)^j
  let l := P.targetLiveMean n ζ j g
  if i = 0 then j / population n else if i = 1 then p else if i = 2 then l else p * l

/-- The exact completed total at floor(Nt), with its post-replacement mean. -/
def targetTotalAt (t : ℝ) (g : E → ℝ) (n : ℕ) (ζ : TargetNoise M E n) : ℝ :=
  let k := completed n t
  (∑ i ∈ Finset.range k, eventWeight n (i+1) * g (P.targetDeleted n ζ (i+1))) +
    remainingWeight n k * P.targetLiveMean n ζ k g

@[simp] theorem targetDeleted_inputs (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) :
    P.targetDeleted n (P.inputs n ω) j = P.encode (S.deleted n ω j) := by
  simp only [targetDeleted, P.targetLive_inputs, live, P.victim_encode]
  rfl

@[simp] theorem targetLiveMean_inputs (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (g : E → ℝ) :
    P.targetLiveMean n (P.inputs n ω) k g = S.liveMean n ω k (g ∘ P.encode) := by
  simp only [targetLiveMean, P.targetLive_inputs]
  rfl

@[simp] theorem targetCurrentMass_inputs (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    P.targetCurrentMass n (P.inputs n ω) k = S.currentMass n ω k := by
  simp only [targetCurrentMass, P.targetLive_inputs, live, Function.comp_apply, P.mass_encode]
  rfl

@[simp] theorem targetHit_inputs (H b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    P.targetHit H b n (P.inputs n ω) = hit S H b n ω := by
  simp only [targetHit, P.targetCurrentMass_inputs, hit]

@[simp] theorem targetHitSuccess_inputs (H b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    P.targetHitSuccess H b n (P.inputs n ω) = hitSuccess S H b n ω := by
  simp only [targetHitSuccess, P.targetCurrentMass_inputs, hitSuccess]

@[simp] theorem targetHitValue_inputs (H b : ℝ) (g : E → ℝ) (i : Fin 4) (n : ℕ)
    (ω : Noise M.toSamplerData n) :
    P.targetHitValue H b g i n (P.inputs n ω) = hitValue S H b (g ∘ P.encode) i n ω := by
  simp only [targetHitValue, P.targetHit_inputs, P.targetLiveMean_inputs, hitValue]

@[simp] theorem targetTotalAt_inputs (t : ℝ) (g : E → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    P.targetTotalAt t g n (P.inputs n ω) = totalAt S t (g ∘ P.encode) n ω := by
  simp only [targetTotalAt, P.targetDeleted_inputs, P.targetLiveMean_inputs, totalAt,
    Function.comp_apply]

theorem measurable_targetDeleted (n j : ℕ) : Measurable (fun ζ => P.targetDeleted n ζ j) := by
  have hX := P.measurable_targetLive n (j-1)
  have he : Measurable (fun ζ : TargetNoise M E n => ζ.2 (j-1)) := measurable_snd.eval
  have hi := (P.measurable_victim n).comp (hX.prodMk he.fst)
  exact (measurable_from_prod_countable_left (f := fun q : (Label n → E) × Label n =>
    q.1 q.2) measurable_pi_apply).comp (hX.prodMk hi)

theorem measurable_targetLiveMean (n k : ℕ) {g : E → ℝ} (hg : Measurable g) :
    Measurable (fun ζ => P.targetLiveMean n ζ k g) :=
  (Finset.measurable_fun_sum _ fun i _ =>
    hg.comp ((measurable_pi_apply i).comp (P.measurable_targetLive n k))).div_const _

theorem measurable_targetCurrentMass (n k : ℕ) :
    Measurable (fun ζ => P.targetCurrentMass n ζ k) := by
  let f (i : Label n) (ζ : TargetNoise M E n) := P.mass (P.targetLive n ζ k i)
  have hf (i : Label n) : Measurable (f i) :=
    P.measurable_mass.comp ((measurable_pi_apply i).comp (P.measurable_targetLive n k))
  convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hf i) using 1
  ext ζ
  exact (Finset.sup'_apply Finset.univ_nonempty f ζ).symm

theorem measurable_targetHit (H b : ℝ) (n : ℕ) : Measurable (P.targetHit H b n) := by
  have he : P.targetHit H b n = fun ζ => ∑ j ∈ Finset.range (completed n H),
      if r b ≤ P.targetCurrentMass n ζ j then 1 else 0 := by
    funext ζ
    simp [targetHit]
  rw [he]
  exact Finset.measurable_fun_sum _ fun j _ => Measurable.ite
    (measurableSet_le measurable_const (P.measurable_targetCurrentMass n j))
    measurable_const measurable_const

theorem measurable_targetHitSuccess (H b : ℝ) (n : ℕ) :
    Measurable (P.targetHitSuccess H b n) := by
  have he : P.targetHitSuccess H b n = fun ζ =>
      if P.targetCurrentMass n ζ (completed n H) < r b then true else false := by
    funext ζ
    simp [targetHitSuccess]
  rw [he]
  exact Measurable.ite (measurableSet_lt (P.measurable_targetCurrentMass n _) measurable_const)
    measurable_const measurable_const

theorem measurable_targetHitValue (H b : ℝ) {g : E → ℝ} (hg : Measurable g)
    (i : Fin 4) (n : ℕ) : Measurable (P.targetHitValue H b g i n) := by
  have hj := P.measurable_targetHit H b n
  have hp := (measurable_of_countable (fun j : ℕ => (1 - 1 / population n)^j)).comp hj
  have hl := (measurable_from_prod_countable_left
    (f := fun q : TargetNoise M E n × ℕ => P.targetLiveMean n q.1 q.2 g)
    (fun k => P.measurable_targetLiveMean n k hg)).comp (measurable_id.prodMk hj)
  change Measurable (fun ζ => P.targetHitValue H b g i n ζ)
  dsimp only [targetHitValue]
  split_ifs
  · exact ((measurable_of_countable (fun j : ℕ => (j:ℝ))).comp hj).div_const _
  · exact hp
  · exact hl
  · exact hp.mul hl

theorem measurable_targetTotalAt (t : ℝ) {g : E → ℝ} (hg : Measurable g)
    (n : ℕ) : Measurable (P.targetTotalAt t g n) :=
  (Finset.measurable_fun_sum _ fun i _ => (hg.comp
    (P.measurable_targetDeleted n (i+1))).const_mul _).add
      ((P.measurable_targetLiveMean n _ hg).const_mul _)

/-- The one terminal failure event controls all levels on the target row. -/
theorem target_simultaneous_failure_bound (hrev : S.Reversible) {B H : ℝ}
    (hB : 0 ≤ B) (hH : B < H) (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (P.targetLaw n).real {ζ | ∃ b ∈ Icc 0 B, P.targetHitSuccess H b n ζ = false} ≤
        C / Real.sqrt (population n)^p := by
  obtain ⟨C,hC,h⟩ := hit_failure_bound S hrev hB hH p hp
  refine ⟨C,hC,fun n => ?_⟩
  have he : {ζ | ∃ b ∈ Icc 0 B, P.targetHitSuccess H b n ζ = false} =
      {ζ | r B ≤ P.targetCurrentMass n ζ (completed n H)} := by
    ext ζ
    simp only [mem_ofPred_eq, targetHitSuccess, decide_eq_false_iff_not, not_lt]
    exact ⟨fun ⟨_,hb,hq⟩ => (Real.exp_le_exp.mpr (neg_le_neg hb.2)).trans hq,
      fun hq => ⟨B,⟨hB,le_rfl⟩,hq⟩⟩
  rw [he, Measure.real, ← (P.measurePreserving_inputs n).map_eq,
    Measure.map_apply (P.measurePreserving_inputs n).measurable
      (measurableSet_le measurable_const (P.measurable_targetCurrentMass n _))]
  simpa only [preimage_ofPred_eq, P.targetCurrentMass_inputs, Measure.real] using h n

end NestedSampling.RankPresentation
