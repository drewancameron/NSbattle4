module

public import ParticlePoolEndpoint

/-! # A positive probability of missing at every finite population

A binary flag sets the score and is held in each conditional pool.
Both the physical second coordinate and the carried tie coordinate can
change. An initially zero cloud stays at score zero on every stream. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set
namespace ParticleReview.Pool.Binary

abbrev State := (Fin 2 × ℝ) × ℝ
abbrev Noise (m n : ℕ) := DirectNoise State (Block (ℝ × ℝ) m) n
abbrev prior := (uniformFinite (Fin 2)).prod unitDraw

def score (p : Fin 2 × ℝ) : ℝ := if p.1 = 0 then 0 else 1
def rank := RandomRank.rank prior score
def L (p : State) := score p.1

theorem flag_mass (i : Fin 2) : uniformFinite (Fin 2) {i} = ENNReal.ofReal (1/2) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
  norm_num [uniformFinite,Measure.uniformOfFinset_apply]
  rw [show (Finset.univ.filter (fun x : Fin 2 => x = i)).card = 1 by fin_cases i <;> decide]
  norm_num

theorem zero_mass : (prior.prod unitDraw) {p | L p = 0} = ENNReal.ofReal (1/2) := by
  have he : {p | L p = 0} = (({0} : Set (Fin 2)) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ) := by
    ext p
    simp [L,score]
  rw [he,prior,Measure.prod_prod,Measure.prod_prod,measure_univ,mul_one,mul_one,flag_mass]

theorem inference {m : ℕ} (hm : 0 < m) :
    Inference hm (prior.prod unitDraw) rank L (RandomRank.augment (Menu.redrawSnd unitDraw))
      (unitDraw.prod unitDraw) replacePair := by
  have hp : {p | 0 < score p} = (Prod.fst ⁻¹' ({0} : Set (Fin 2)) : Set (Fin 2 × ℝ))ᶜ := by
    ext p
    by_cases h : p.1 = 0 <;> simp [score,h]
  refine product_score (uniformFinite (Fin 2)) unitDraw
    (fun i => by rw [flag_mass]; positivity) hm (L := score)
    (Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
      measurable_const measurable_const) (fun x => by unfold score; split <;> norm_num)
    ⟨1, fun x => by unfold score; split <;> norm_num⟩ ?_
  change 0 < prior.real {p | 0 < score p}
  rw [hp, probReal_compl_eq_one_sub (measurable_fst (measurableSet_singleton _)),
    measureReal_def, measurePreserving_fst.measure_preimage
      (measurableSet_singleton _).nullMeasurableSet, flag_mass, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

variable {m n : ℕ}

theorem sample_score (a : ℝ) (x : State) (w : Block (ℝ × ℝ) m) :
    L (sample m rank replacePair a x w) = L x := by
  unfold sample
  rcases pick_eq rank a x (replacePair x ∘ w.1) w.2 with h | ⟨i,_,h⟩
  · rw [h]
  · rw [h]
    rfl

theorem zero_live (ζ : Noise m n) (h : ∀ i, L (ζ.1 i) = 0) (k : ℕ) (i : Label n) :
    L ((directHistory rank (sample m rank replacePair) n ζ k).1 i) = 0 := by
  change L (Location.pathState (directUpdate rank (sample m rank replacePair)) ζ k i) = 0
  induction k generalizing i with
  | zero => exact h i
  | succ k ih =>
    simp only [Location.pathState, directUpdate, Function.update_apply]
    split
    · rw [sample_score]
      exact ih _
    · exact ih _

theorem zero_gap (δ : ℝ) (ζ : Noise m n) (h : ∀ i, L (ζ.1 i) = 0) (k : ℕ) :
    Location.History.gap rank L δ n k (directHistory rank (sample m rank replacePair) n ζ) = 0 := by
  simp [Location.History.gap, Location.History.deadSum, Location.History.liveMean, zero_live ζ h]

theorem zero_index (δ : ℝ) (ζ : Noise m n) (h : ∀ i, L (ζ.1 i) = 0) :
    directIndex rank (sample m rank replacePair) L δ n ζ = 0 := by
  simp [directIndex, Location.History.index, zero_gap δ ζ h]

theorem zero_probability (m n : ℕ) :
    directLaw (prior.prod unitDraw) (blockLaw (unitDraw.prod unitDraw) m) n
      {ζ | ∀ i, L (ζ.1 i) = 0} = (ENNReal.ofReal (1/2))^(n+2) := by
  have he : {ζ : Noise m n | ∀ i, L (ζ.1 i) = 0} =
      (univ.pi fun _ : Label n => {p | L p = 0}) ×ˢ univ := by
    ext ζ
    simp [Set.mem_pi]
  rw [he, directLaw, Measure.prod_prod, measure_univ, mul_one, Measure.pi_pi]
  simp [zero_mass, Label]

theorem miss_lower (m n : ℕ) (δ : ℝ) :
    (ENNReal.ofReal (1/2))^(n+2) ≤
      directLaw (prior.prod unitDraw) (blockLaw (unitDraw.prod unitDraw) m) n
        {ζ | directIndex rank (sample m rank replacePair) L δ n ζ = 0} := by
  rw [← zero_probability m n]
  exact measure_mono fun ζ h => zero_index δ ζ h

theorem miss_lower_real (m n : ℕ) (δ : ℝ) :
    (1/2 : ℝ)^(n+2) ≤
      (directLaw (prior.prod unitDraw) (blockLaw (unitDraw.prod unitDraw) m) n).real
        {ζ | directIndex rank (sample m rank replacePair) L δ n ζ = 0} := by
  simpa only [measureReal_def, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 1/2)] using
    ENNReal.toReal_mono (measure_ne_top _ _) (miss_lower m n δ)

end ParticleReview.Pool.Binary
