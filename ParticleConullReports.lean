module

public import ParticleConullBase
public import ParticleTargetLaw

/-! # Signed observations on the target input law

Use the actual rank for strict clearance, including the event at the cap.
The observed marks can be independent of the choice of comparator. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Conull.Presentation
variable {d : ℕ} {H : ℝ} {M : Model d} {S : RefreshSchedule M} {E : Type*}
    [MeasurableSpace E] (P : Presentation S E)

/-- An attempted destination is drawn from a probability measure at every
target seed, including seeds outside the image of the encoding. -/
theorem realizes_markov {π : Measure E} {L : E → ℝ} {K : Fin M.T → Kernel E E}
    (h : P.Realizes π L K) (i : Fin M.T) :
    IsMarkovKernel (K i) := by
  constructor
  intro y
  rw [← h.2.2 i y]
  exact (Measure.isProbabilityMeasure_map_iff
    (P.measurable_draw i).of_uncurry_left.aemeasurable).mpr inferInstance

def targetRecordAt (n : ℕ) (ζ : TargetNoise M E n) (t : ℝ) (f : E → ℝ) : ℝ :=
  birthInterpolation n ((∑ i, f (ζ.1 i)) / population n)
    (fun j => f (P.targetBirth n ζ j)) t

theorem measurable_targetRecordAt (n : ℕ) (t : ℝ) {f : E → ℝ} (hf : Measurable f) :
    Measurable (fun ζ => P.targetRecordAt n ζ t f) := by
  have h0 : Measurable (fun ζ : TargetNoise M E n => (∑ i, f (ζ.1 i)) / population n) :=
    (Finset.measurable_fun_sum _ fun i _ =>
      hf.comp ((measurable_pi_apply i).comp measurable_fst)).div_const _
  have hb (j) := hf.comp (P.measurable_targetBirth n j)
  have hs := h0.add ((Finset.measurable_fun_sum (Finset.range (completed n t))
    (fun j _ => hb (j+1))).div_const (population n))
  by_cases h : population n * t - completed n t = 0
  · simp only [targetRecordAt, birthInterpolation, ite_eq_left h]
    exact hs
  · simp only [targetRecordAt, birthInterpolation, ite_eq_right h]
    exact hs.add (((hb _).const_mul _).div_const _)

/-- The deletion at event j uses the cloud after j−1 replacements. -/
def targetDeleted (n : ℕ) (ζ : TargetNoise M E n) (j : ℕ) : E :=
  let X := P.targetLive n ζ (j-1)
  X (P.victim X (ζ.2 (j-1)).1)

def targetLiveMean (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) (g : E → ℝ) : ℝ :=
  (∑ i, g (P.targetLive n ζ k i)) / population n

def targetCurrentMass (n : ℕ) (ζ : TargetNoise M E n) (k : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => P.rank (P.targetLive n ζ k i))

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
  let f (i : Label n) (ζ : TargetNoise M E n) := P.rank (P.targetLive n ζ k i)
  have hf (i : Label n) : Measurable (f i) :=
    P.measurable_rank.comp ((measurable_pi_apply i).comp (P.measurable_targetLive n k))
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

def fluidRecordMean (t : ℝ) (f : E → ℝ) : ℝ :=
  ∫ y, (if 0 < P.rank y then min (Real.exp t) (P.rank y)⁻¹ else Real.exp t) * f y ∂P.prior

theorem fluidRecordMean_eq (t : ℝ) {f : E → ℝ} (hf : Measurable f) :
    P.fluidRecordMean t f = NestedSampling.fluidRecordMean M t (f ∘ P.encode) := by
  unfold fluidRecordMean prior NestedSampling.fluidRecordMean
  rw [integral_map P.measurable_encode.aemeasurable]
  · apply integral_congr_ae
    filter_upwards [P.rank_encode] with x hx
    simp only [hx, Function.comp_apply]
  · exact ((Measurable.ite (measurableSet_lt measurable_const P.measurable_rank)
      (measurable_const.min P.measurable_rank.inv) measurable_const).mul hf).aestronglyMeasurable

def lift (q : TargetReport E H) : Report d H :=
  ⟨q.kind, q.time, q.mark ∘ P.encode, q.measurable.comp P.measurable_encode,
    ⟨q.bounded.choose, fun _ => q.bounded.choose_spec _⟩, q.interior⟩

def targetStatistic (q : TargetReport E H) (n : ℕ)
    (ζ : TargetNoise M E n) : ℝ :=
  match q.kind with
  | .record => P.targetRecordAt n ζ q.time q.mark
  | .threshold i => P.targetHitValue H q.time q.mark i n ζ
  | .total => P.targetTotalAt q.time q.mark n ζ

def targetFluidMean (t : ℝ) (g : E → ℝ) : ℝ :=
  (∫ y, if P.rank y < r t then g y else 0 ∂P.prior) / r t

def targetCentre (q : TargetReport E H) : ℝ :=
  match q.kind with
  | .record => P.fluidRecordMean q.time q.mark
  | .threshold i =>
    let m := targetFluidMean P q.time q.mark
    if i = 0 then q.time else if i = 1 then r q.time else if i = 2 then m else r q.time * m
  | .total => ∫ y, q.mark y ∂P.prior

def targetValue (q : TargetReport E H) (n : ℕ) (ζ : TargetNoise M E n) : ℝ :=
  Real.sqrt (population n) * (targetStatistic P q n ζ - targetCentre P q)

theorem targetFluidMean_eq (t : ℝ) {g : E → ℝ} (hg : Measurable g) :
    targetFluidMean P t g = fluidLiveMean M t (g ∘ P.encode) := by
  rw [targetFluidMean, prior, integral_map P.measurable_encode.aemeasurable
    (Measurable.ite (measurableSet_lt P.measurable_rank measurable_const) hg
      measurable_const).aestronglyMeasurable]
  unfold fluidLiveMean
  congr 1
  apply integral_congr_ae
  filter_upwards [P.rank_encode] with x hx
  simp only [cutTest, hx, Function.comp_apply]

theorem targetCentre_eq (q : TargetReport E H) :
    targetCentre P q = target M (P.lift q) := by
  simp only [targetCentre, target, lift]
  cases q.kind with
  | record => exact P.fluidRecordMean_eq _ q.measurable
  | threshold i => simp only [targetFluidMean_eq P _ q.measurable, hitCentre]
  | total => exact integral_map P.measurable_encode.aemeasurable q.measurable.aestronglyMeasurable

theorem measurable_targetStatistic (q : TargetReport E H) (n : ℕ) :
    Measurable (targetStatistic P q n) := by
  change Measurable (fun ζ => targetStatistic P q n ζ)
  unfold targetStatistic
  cases q.kind with
  | record => exact P.measurable_targetRecordAt n _ q.measurable
  | threshold i => exact P.measurable_targetHitValue _ _ q.measurable i n
  | total => exact P.measurable_targetTotalAt _ q.measurable n

theorem measurable_targetValue (q : TargetReport E H) (n : ℕ) : Measurable (targetValue P q n) :=
  ((measurable_targetStatistic P q n).sub_const _).const_mul _

end ParticleReview.Conull.Presentation
