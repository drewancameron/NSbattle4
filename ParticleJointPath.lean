module

public import ParticlePathScale

/-! # Joint paths of records, moving cuts, strict reports and completed totals

A2 and T2 can be used on the same trajectory, with all cross-covariances.
Each argument of the driving covariance carries its own terminal time.
Only the strict reports search ahead to the common cap H. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter NestedSampling
namespace ParticleReview
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M) {B H : ℝ}

inductive PathTest (d : ℕ)
  | record (f : RecordCutTest d)
  | level (f : LevelTest d)
  | total (g : Point d → ℝ) (hg : Measurable g) (bg : ∃ C : ℝ, ∀ x, |g x| ≤ C)

namespace PathTest

def observation (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) : PathTest d → ℝ
  | .record f => S.recordAt n ω t (f.test M t)
  | .level f => hitValue S H t f.mark f.kind n ω
  | .total g _ _ => totalAt S t g n ω

def centre (M : Model d) (t : ℝ) : PathTest d → ℝ
  | .record f => fluidRecordMean M t (f.test M t)
  | .level f => hitCentre M t f.mark f.kind
  | .total g _ _ => ∫ x, g x ∂M.prior

def curve (t : ℝ) : PathTest d → ℝ → Point d → ℝ
  | .record f => fun u => refreshBackward M S.moves u t (f.test M t)
  | .level f => fun u => refreshBackward M S.moves u t (hitTest M t f.mark f.kind)
  | .total g _ _ => totalCurve S t g

def report (M : Model d) (hH : B < H) (t : ClockInterval B) : PathTest d → Report d H
  | .record f => .record ⟨t,t.2.1,t.2.2.trans hH.le⟩ (f.test M t)
      (f.test_measurable M t) (f.test_bounded M t)
  | .level f => .threshold t ⟨t.2.1,t.2.2.trans_lt hH⟩ f.mark f.measurable f.bounded f.kind
  | .total g hg bg => .total ⟨t,t.2.1,t.2.2.trans hH.le⟩ g hg bg

private def records : PathTest d → RecordCutTest d
  | .record f => f
  | _ => ⟨fun _ => 0,measurable_const,⟨0,fun _ => abs_zero.le⟩,false⟩

private def levels : PathTest d → LevelTest d
  | .level f => f
  | _ => ⟨fun _ => 0,measurable_const,⟨0,fun _ => abs_zero.le⟩,2⟩

private def totals : PathTest d → Point d → ℝ
  | .total g _ _ => g
  | _ => fun _ => 0

private theorem totals_measurable (q : PathTest d) : Measurable q.totals := by
  cases q <;> first | exact measurable_const | assumption

private theorem totals_bounded (q : PathTest d) : ∃ C : ℝ, ∀ x, |q.totals x| ≤ C := by
  cases q <;> first | assumption | exact ⟨0,fun _ => abs_zero.le⟩

end PathTest

variable (F : Fin a → PathTest d)

def jointPathValue (H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (i : Fin a) : ℝ :=
  Real.sqrt (population n) * ((F i).observation S H n ω t - (F i).centre M t)

def jointPathCov (s : ℝ) (i : Fin a) (t : ℝ) (j : Fin a) : ℝ :=
  generalDrivingCov M s ((F i).curve S s 0) ((F i).curve S s)
    t ((F j).curve S t 0) ((F j).curve S t)

/-- The jump bound counts every tied label and includes all completed events.
The three summands are padded with zeros in their unused coordinates. -/
theorem jointPathInput (hrev : S.Reversible) (hB : 0 ≤ B) (hH : B < H) :
    PathInput M B (jointPathValue S F H) ∧ CoordinateBounds M B (jointPathValue S F H) := by
  let R := fun i => (F i).records
  let L := fun i => (F i).levels
  let T := fun i => (F i).totals
  have hr := scheduledRecordInput S R hrev hB
  have hl := levelPathInput S L hrev hB hH
  have ht := totalPathInput S T hrev hB (fun i => (F i).totals_measurable)
    (fun i => (F i).totals_bounded)
  have hcoord (i) :
      (fun n ω t => jointPathValue S F H n ω t i) = (fun n ω t => scheduledRecordCut S R n ω t i) ∨
      (fun n ω t => jointPathValue S F H n ω t i) = (fun n ω t => levelValue S L H n ω t i) ∨
      (fun n ω t => jointPathValue S F H n ω t i) = (fun n ω t => totalValue S T n ω t i) := by
    unfold jointPathValue scheduledRecordCut levelValue totalValue R L T
    cases F i
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  refine ⟨⟨hB,?_,?_,?_,?_⟩,?_⟩
  · intro n
    convert ((hr.jumps n).add (hl.jumps n)).add (ht.jumps n) using 1
    funext ω t i
    have hz : S.centeredRecord n ω t (fun _ => 0) = 0 := by
      simp [RefreshSchedule.centeredRecord,RefreshSchedule.recordAt,RefreshSchedule.recordMean,
        RefreshSchedule.liveMean,fluidRecordMean]
    have hu : totalFluctuation S n ω t (fun _ => 0) = 0 := by
      simp [totalFluctuation,totalAt,RefreshSchedule.liveMean]
    have hv : Real.sqrt (population n) * (hitValue S H t (fun _ => 0) 2 n ω -
        hitCentre M t (fun _ => 0) 2) = 0 := by
      simp [hitValue,hitCentre,RefreshSchedule.liveMean,fluidLiveMean,cutTest]
    simp only [Pi.add_apply,jointPathValue,scheduledRecordCut,levelValue,totalValue,R,L,T]
    cases F i <;> simp only [PathTest.records,PathTest.levels,PathTest.totals,
      PathTest.observation,PathTest.centre,hv,hu,add_zero]
    · rfl
    · simp [RecordCutTest.test,hz]
    · simp [RecordCutTest.test,hz,totalFluctuation]
  · intro n ω t hs i
    rcases hcoord i with h|h|h <;> simp only [fun s => congrFun (congrFun (congrFun h n) ω) s]
    · exact hr.right n ω t hs i
    · exact hl.right n ω t hs i
    · exact ht.right n ω t hs i
  · intro n i
    rcases hcoord i with h|h|h <;> simp only [fun ω s => congrFun (congrFun (congrFun h n) ω) s]
    · exact hr.bound n i
    · exact hl.bound n i
    · exact ht.bound n i
  · intro i
    rcases hcoord i with h|h|h <;> simp only [fun n ω s => congrFun (congrFun (congrFun h n) ω) s]
    · exact hr.modulus i
    · exact hl.modulus i
    · exact ht.modulus i
  · intro i
    rcases hcoord i with h|h|h <;> simp only [fun n ω s => congrFun (congrFun (congrFun h n) ω) s]
    · exact scheduledRecordBounds S R hrev hB i
    · exact level_sup_moments S hrev L hB hH.le i
    · exact total_sup_moments S hrev hB (F i).totals_measurable (F i).totals_bounded.choose_spec

/-- One law for all coordinates on [0,B], including the singleton B = 0.
Only level coordinates use H > B. Their polygon interpolates in the
external level b. Use totalPathCLT for totals alone up to a closed horizon. -/
theorem jointPathCLT (hrev : S.Reversible) (hB : 0 ≤ B) (hH : B < H) :
    ∃ Q : ProbabilityMeasure (LimitPaths B (Fin a)),
      ScheduledPathCLT M B (jointPathValue S F H) (jointPathCov S F) Q := by
  obtain ⟨hi,hm⟩ := jointPathInput S F hrev hB hH
  apply hi.of_reports hm S hrev (hB.trans hH.le) (fun t i => (F i).report M hH t)
  · intro t i n ω
    unfold jointPathValue
    cases F i <;> rfl
  · intro p t i
    ext u v
    simp only [pathCovariance,jointPathCov,reportCov,generalDrivingCovMatrix]
    cases F (i u) <;> cases F (i v) <;> rfl

theorem jointPath_bias_covariance (hrev : S.Reversible) (hB : 0 ≤ B) (hH : B < H) :
    let X := fun n ω t i => (F i).observation S H n ω t
    let D := fun t i => (F i).centre M t
    PathScaleLimits M B D (jointPathCov S F) X ∧
    PathScaleLimits M B D (jointPathCov S F) (fun n ω => polygon B (n+2) (X n ω)) := by
  intro X D
  obtain ⟨_,hQ⟩ := jointPathCLT S F hrev hB hH
  apply ScheduledPathCLT.scale X D hQ
  intro i
  unfold D
  cases F i with
  | record f =>
    exact ⟨2*f.bounded.choose,mul_nonneg (by norm_num) ((abs_nonneg _).trans (f.bounded.choose_spec 0)),
      recordCutCentre_dist_le M (fun _ : Fin 1 => f) 0⟩
  | level f =>
    exact ⟨1+3*f.bounded.choose,by have := (abs_nonneg _).trans (f.bounded.choose_spec 0); positivity,
      levelCentre_dist M f⟩
  | total g hg bg => exact ⟨0,le_rfl,fun s t => by simp [PathTest.centre]⟩

end ParticleReview
