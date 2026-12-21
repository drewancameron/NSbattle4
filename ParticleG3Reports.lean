module

public import ParticleG3Hit
public import ParticleThresholdMatrix

/-! # G3. Signed scores for mixed reports

Use the observed probability and conditional means at the capped strict
hit. A total has coefficient one on its own completed score. Ordinary
records have no score here and are excluded from the inference theorem.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

def Report.g3Kind (q : Report d H) : G3Kind :=
  match q.kind with
  | .total => .total
  | _ => .cut

def g3Coefficients (q : Report d H) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ × ℝ :=
  match q.kind with
  | .total => (0,1)
  | _ => fittedCoefficients S q n ω

def g3ReadScore (H b : ℝ) (i : G3Kind) (f : Point d → ℝ) (n : ℕ)
    (a : Label n) (ω : Noise M.toSamplerData n) :=
  g3Score S i f n (completed n (g3ReadTime S H i b n ω)) a ω

def g3ReportScore (q : Report d H) (n : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :=
  (g3Coefficients S q n ω).1 * g3ReadScore S H q.time .cut (fun _ => 1) n a ω +
    (g3Coefficients S q n ω).2 * g3ReadScore S H q.time q.g3Kind q.mark n a ω

def g3ReportCov (Q : Fin p → Report d H) (n : ℕ) (ω : Noise M.toSamplerData n) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun i j => (∑ a, g3ReportScore S (Q i) n a ω * g3ReportScore S (Q j) n a ω) / population n

theorem g3ReportScore_total (q : Report d H) (hq : q.kind = .total) (n : ℕ)
    (a : Label n) (ω : Noise M.toSamplerData n) :
    g3ReportScore S q n a ω = totalScore S n (completed n q.time) a ω q.mark := by
  simp [g3ReportScore,g3Coefficients,Report.g3Kind,hq,g3ReadScore,g3ReadTime,g3Score]

theorem g3ReportScore_threshold (q : Report d H) {i : Fin 4} (hq : q.kind = .threshold i)
    (n : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    let k := hit S H q.time n ω
    let c := fittedCoefficients S q n ω
    g3ReportScore S q n a ω = c.1 * cutScore S n k a ω (fun _ => 1) + c.2 * cutScore S n k a ω q.mark := by
  simp [g3ReportScore,g3Coefficients,Report.g3Kind,hq,g3ReadScore,completed_g3ReadTime,g3Score]

theorem g3ReportCov_posSemidef (Q : Fin p → Report d H) (n : ℕ) (ω : Noise M.toSamplerData n) :
    (g3ReportCov S Q n ω).PosSemidef :=
  founderGram_posSemidef (n := n) fun i a => g3ReportScore S (Q i) n a ω

private theorem measurable_read_score (H b : ℝ) (i : G3Kind) {f : Point d → ℝ}
    (hf : Measurable f) (n : ℕ) (a : Label n) :
    Measurable (g3ReadScore S H b i f n a) :=
  measurable_g3Read S H b b i i n (V := fun ω t _ => g3Score S i f n (completed n t) a ω)
    (fun _ _ => measurable_g3Score S i hf n _ a)

theorem measurable_g3ReportScore (q : Report d H) (n : ℕ) (a : Label n) :
    Measurable (g3ReportScore S q n a) := by
  have hc : Measurable (g3Coefficients S q n) := by
    unfold g3Coefficients
    cases q.kind with
    | total => exact measurable_const
    | record | threshold => exact measurable_fittedCoefficients S q n
  exact (hc.fst.mul (measurable_read_score S H q.time .cut measurable_const n a)).add
    (hc.snd.mul (measurable_read_score S H q.time q.g3Kind q.measurable n a))

theorem measurable_g3ReportCov_apply (Q : Fin p → Report d H) (n : ℕ) (i j : Fin p) :
    Measurable (fun ω => g3ReportCov S Q n ω i j) :=
  (Finset.measurable_fun_sum _ fun a _ => (measurable_g3ReportScore S (Q i) n a).mul
    (measurable_g3ReportScore S (Q j) n a)).div_const _

theorem g3Coefficients_limit (hrev : S.Reversible) (q : Report d H) (hq : q.kind ≠ .record) :
    BoundedCoefficient M (fun n ω => (g3Coefficients S q n ω).1) (q.coefficients M).1 ∧
    BoundedCoefficient M (fun n ω => (g3Coefficients S q n ω).2) (q.coefficients M).2 := by
  cases hk : q.kind with
  | record => exact (hq hk).elim
  | threshold i =>
    simpa only [g3Coefficients,hk] using fittedCoefficients_limit S hrev q ⟨i,hk⟩
  | total =>
    simp only [g3Coefficients,Report.coefficients,hk]
    exact ⟨.const _ _,.const _ _⟩

/-- Both time arguments read the same physical row, including the fallback. -/
def g3ReadGram (H b c : ℝ) (i : G3Kind) (f : Point d → ℝ) (j : G3Kind) (g : Point d → ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) :=
  g3Gram (g3Score S i f) (g3Score S j g) n ω
    (g3ReadTime S H i b n ω) (g3ReadTime S H j c n ω)

theorem g3ReportCov_expand (Q : Fin p → Report d H) (n : ℕ) (ω : Noise M.toSamplerData n)
    (i j : Fin p) :
    let q := Q i
    let z := Q j
    let a := g3Coefficients S q n ω
    let b := g3Coefficients S z n ω
    let K := fun l f r g => g3ReadGram S H q.time z.time l f r g n ω
    let e : Point d → ℝ := fun _ => 1
    g3ReportCov S Q n ω i j =
      a.1 * b.1 * K .cut e .cut e + a.1 * b.2 * K .cut e z.g3Kind z.mark +
      a.2 * b.1 * K q.g3Kind q.mark .cut e + a.2 * b.2 * K q.g3Kind q.mark z.g3Kind z.mark := by
  simp only [g3ReportCov,g3ReportScore,g3ReadScore,g3ReadGram,g3Gram,← mul_div_assoc,
    ← add_div,Finset.mul_sum,← Finset.sum_add_distrib]
  apply congrArg (· / _)
  exact Finset.sum_congr rfl fun a _ => by ring

end ParticleReview
