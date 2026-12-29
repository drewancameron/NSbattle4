module

public import ParticleAdaptiveHitComparison
public import ParticleAdaptiveHitMoments
public import ParticleAdaptivePhysicalPath

/-! # Strict threshold reports together with physical observations

For each threshold choose a single moving cut. For the live mean its
mark is centred by the deterministic mean at the specified level b.
The external scalar coefficient retains the sign in each covariance slot. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {H c C : ℝ}

/-- Ordinary times may reach H. For a threshold the search cap must be
strictly later. The indices select time, survival, mean and marked mass. -/
inductive AdaptiveReport (d : ℕ) (H : ℝ)
  | physical (t : ClockInterval H) (g : PhysicalTest d)
  | threshold (b : ℝ) (hb : b ∈ Ico 0 H) (f : Point d → ℝ) (hf : Measurable f)
      (bf : ∃ D : ℝ, ∀ x, |f x| ≤ D) (i : Fin 4)

namespace AdaptiveReport

def time : AdaptiveReport d H → ClockInterval H
  | .physical t _ => t
  | .threshold b hb .. => ⟨b,hb.1,hb.2.le⟩

def centre (M : Model d) : AdaptiveReport d H → ℝ
  | .physical t g => g.centre M t
  | .threshold b _ f _ _ i => hitCentre M b f i

def coeff : AdaptiveReport d H → ℝ
  | .physical .. => 1
  | .threshold b _ _ _ _ i => if i = 0 then -1 else if i = 2 then 1 else r b

/-- The conditional mean uses the moving cut of f minus its mean at b.
All times in the auxiliary path use that same fixed mark. -/
def test (M : Model d) : AdaptiveReport d H → PhysicalTest d
  | .physical _ g => g
  | .threshold b _ f hf bf i =>
    if i = 0 ∨ i = 1 then .recordCut (.unitCut d)
    else if i = 2 then
      .recordCut ⟨fun x => f x - fluidLiveMean M b f, hf.sub_const _,
        ⟨bf.choose + |fluidLiveMean M b f|,fun x =>
          (abs_sub ..).trans (add_le_add (bf.choose_spec x) le_rfl)⟩,true⟩
    else .recordCut ⟨f,hf,bf,true⟩

def cov (M : Model d) (c C κ : ℝ) (q q' : AdaptiveReport d H) : ℝ :=
  q.coeff * q'.coeff * physicalCov M c C κ q.time (q.test M) q'.time (q'.test M)

/-- Evaluate the same continuous path at the prescribed times, retaining
the scalar factors outside the tests. -/
def evaluation (F : Fin a → AdaptiveReport d H) (w : LimitPaths H (Fin a)) (i : Fin a) : ℝ :=
  (F i).coeff * w (F i).time i

end AdaptiveReport

namespace AdaptiveRule
variable (S : AdaptiveRule M) (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)

def reportStatistic (q : AdaptiveReport d H) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  match q with
  | .physical t g => S.physicalObservation (fun _ : Fin 1 => g) n ω t 0
  | .threshold b _ f _ _ i => S.hitValue H b f i n ω

def reportValue (q : AdaptiveReport d H) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  Real.sqrt (population n) * (S.reportStatistic q n ω - q.centre M)

theorem measurable_reportValue (q : AdaptiveReport d H) (n : ℕ) :
    Measurable (S.reportValue q n) := by
  cases q with
  | physical t g => exact S.measurable_physicalValue (fun _ : Fin 1 => g) n t 0
  | threshold b hb f hf bf i => exact ((S.measurable_hitValue H b hf i n).sub_const _).const_mul _

/-- The four signed rows of A1 as weighted evaluations of the physical vector. -/
theorem hitError_eq {b : ℝ} (hb : b ∈ Ico 0 H) {f : Point d → ℝ}
    (hf : Measurable f) (bf : ∃ D : ℝ, ∀ x, |f x| ≤ D)
    (i : Fin 4) (n : ℕ) (ω : Noise M.toSamplerData n) :
    let q : AdaptiveReport d H := .threshold b hb f hf bf i
    S.hitError H f i n ω b = S.reportValue q n ω -
      q.coeff * S.physicalValue (fun _ : Fin 1 => q.test M) n ω b 0 := by
  intro q
  let m := fluidLiveMean M b f
  let u := cutTest M (r b) (fun _ => 1)
  obtain ⟨hu,bu⟩ := movingCut_test_bound M measurable_const (fun _ => abs_one.le) (r b)
  obtain ⟨hz,bz⟩ := movingCut_test_bound M hf bf.choose_spec (r b)
  have hmu (x) : |m * u x| ≤ |m| * 1 := (abs_mul ..).trans_le
    (mul_le_mul_of_nonneg_left (bu x) (abs_nonneg _))
  have he : cutTest M (r b) (fun x => f x - m) =
      fun x => cutTest M (r b) f x - m * u x := by
    funext x
    by_cases h : M.mass x < r b <;> simp [cutTest,u,h]
  have hsub : S.centeredRecord n ω b (cutTest M (r b) (fun x => f x - m)) =
      S.centeredRecord n ω b (cutTest M (r b) f) - m * S.centeredRecord n ω b u := by
    rw [he,S.centeredRecord_sub_bounded n ω hb.1 hz (hu.const_mul m) bz hmu,
      S.centeredRecord_mul]
  simp only [m,u,centeredRecord] at hsub
  fin_cases i <;>
    simp [q,hitError,reportValue,reportStatistic,hitValue,hitCentre,AdaptiveReport.centre,
      AdaptiveReport.coeff,AdaptiveReport.test,physicalValue,physicalObservation,
      PhysicalTest.centre,RecordCutTest.unitCut,RecordCutTest.test,centeredRecord,hsub]

include hc hcC hS

theorem hitError_rowL2 {b : ℝ} (hb : b ∈ Ico 0 H) {f : Point d → ℝ}
    (hf : Measurable f) (bf : ∃ D : ℝ, ∀ x, |f x| ≤ D) (i : Fin 4) :
    RowL2 M (fun n ω => S.hitError H f i n ω b) := by
  obtain ⟨hbd,hm,hl⟩ := S.hitComparison κ hc hcC hS hb.1 hb.2 hf bf i
  have hle n ω : |S.hitError H f i n ω b| ≤ supError b (S.hitError H f i n) ω :=
    le_ciSup (hbd n ω) (⟨b,hb.1,le_rfl⟩ : ClockInterval b)
  exact ⟨fun n => (hm n).mono' (S.measurable_hitError H b hf i n).aestronglyMeasurable
    (ae_of_all _ (hle n)), squeeze_zero (fun _ => lpNorm_nonneg)
      (fun n => lpNorm_mono_real (hm n) (hle n)) hl⟩

theorem reportValue_comparison (q : AdaptiveReport d H) :
    RowL2 M (fun n ω => S.reportValue q n ω -
      q.coeff * S.physicalValue (fun _ : Fin 1 => q.test M) n ω q.time 0) := by
  cases q with
  | physical t g =>
    change RowL2 M (fun n ω => S.physicalValue (fun _ : Fin 1 => g) n ω t 0 -
      1 * S.physicalValue (fun _ : Fin 1 => g) n ω t 0)
    simp [RowL2]
  | threshold b hb f hf bf i =>
    exact (S.hitError_rowL2 κ hc hcC hS hb hf bf i).congr (S.hitError_eq hb hf bf i)

theorem reportValue_moments (q : AdaptiveReport d H) (k : ℕ) (hk : 0 < k) :
    ∃ D : ℝ, ∀ n, MemLp (S.reportValue q n) k (runLaw M.toSamplerData n) ∧
      lpNorm (S.reportValue q n) k (runLaw M.toSamplerData n) ≤ D := by
  cases q with
  | threshold b hb f hf bf i =>
    obtain ⟨D,_,hd⟩ := S.hit_moments κ hc hcC hS hb.1 hb.2 hf bf i k hk
    exact ⟨D,hd⟩
  | physical t g =>
    let F := fun _ : Fin 1 => g
    have hH := t.2.1.trans t.2.2
    obtain ⟨D,hd⟩ := S.physical_pathSup_moment_order κ hc hcC hS F hH k hk
    refine ⟨D,fun n => ?_⟩
    have hle (ω) : ‖S.physicalValue F n ω t 0‖ ≤ pathSup H (S.physicalValue F n ω) :=
      (norm_le_pi_norm _ 0).trans (le_ciSup (S.finiteJumpExpansion_physical F hH n |>.bounded ω) t)
    exact ⟨(hd n).1.mono' (S.measurable_physicalValue F n t 0).aestronglyMeasurable
      (ae_of_all _ hle),(lpNorm_mono_real (hd n).1 hle).trans (hd n).2.1⟩

end AdaptiveRule
end ParticleReview
