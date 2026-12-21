module

public import ParticleFamilyRecord
public import ParticleGramTarget

/-! # G1. The marked family Gram matrix on two observation times

Each member contributes to the sum in its own initial family at the completed
event index. Cross products pair these sums by founder, including extinct
families. The deterministic target includes the shared raw mean product.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

def markedGram (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (f : Point d → ℝ)
    (u : ℝ) (g : Point d → ℝ) : ℝ :=
  (∑ a, familyLive S n (completed n t) a ω f * familyLive S n (completed n u) a ω g) / population n

def markedGramTarget (t : ℝ) (f : Point d → ℝ) (u : ℝ) (g : Point d → ℝ) : ℝ :=
  refreshXiCov M S.moves t (cutTest M (r t) f) u (cutTest M (r u) g) +
    (1 + min t u) * (fluidLiveMean M t f * fluidLiveMean M u g)

/-- Fixed-pair input, with both signs and both time orders. -/
def MarkedGramLLN : Prop :=
  ∀ {t u : ℝ} {f g : Point d → ℝ} {C D : ℝ}, 0 ≤ t → 0 ≤ u → Measurable f → Measurable g →
    (∀ x, |f x| ≤ C) → (∀ x, |g x| ≤ D) →
    Tendsto (fun n => ∫ ω, |markedGram S n ω t f u g - markedGramTarget S t f u g|
      ∂runLaw M.toSamplerData n) atTop (𝓝 0)

theorem markedGram_comm (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (f : Point d → ℝ)
    (u : ℝ) (g : Point d → ℝ) :
    markedGram S n ω t f u g = markedGram S n ω u g t f := by
  unfold markedGram
  simp only [mul_comm]

theorem markedGramTarget_comm (t : ℝ) (f : Point d → ℝ) (u : ℝ) (g : Point d → ℝ) :
    markedGramTarget S t f u g = markedGramTarget S u g t f := by
  unfold markedGramTarget
  rw [refreshXiCov_comm S, min_comm t, mul_comm (fluidLiveMean M t f)]

variable {f g : Point d → ℝ} {C D H : ℝ}

theorem measurable_markedGram (n : ℕ) (t u : ℝ) (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω => markedGram S n ω t f u g) :=
  (Finset.measurable_fun_sum _ fun a _ => (measurable_familyLive S n _ a hf).mul
    (measurable_familyLive S n _ a hg)).div_const _

theorem integrable_markedGram (n : ℕ) (t u : ℝ) (hf : Measurable f) (hg : Measurable g)
    (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    Integrable (fun ω => markedGram S n ω t f u g) (runLaw M.toSamplerData n) := by
  have hi (k : ℕ) (a : Label n) {v : Point d → ℝ} {B : ℝ} (hv : Measurable v)
      (bv : ∀ x, |v x| ≤ B) :
      MemLp (fun ω => familyLive S n k a ω v) 2 (runLaw M.toSamplerData n) := by
    refine .of_bound (measurable_familyLive S n k a hv).aestronglyMeasurable
      (B*(1+k:ℝ)) (ae_of_all _ fun ω => (familyLive_bound S n k a ω bv).trans ?_)
    exact mul_le_mul_of_nonneg_left ((familyLiveCount_le_record S n k a ω).trans
      (familyRecordCount_bounds S n k a ω).2) ((abs_nonneg _).trans (bv 0))
  exact (integrable_finsetSum _ fun a _ => (hi (completed n t) a hf bf).integrable_mul
    (hi (completed n u) a hg bg)).div_const _

/-- Absolute supremum on the full square, including both upper boundaries. -/
def pairSup (H : ℝ) {Ω : Type*} (X : Ω → ℝ → ℝ → ℝ) (ω : Ω) : ℝ :=
  ⨆ z : ClockInterval H × ClockInterval H, |X ω z.1 z.2|

/-- Integrability on every row, then convergence of the expected squared supremum. -/
def UniformPairL2 (M : Model d) (H : ℝ) (X : ∀ n, Noise M.toSamplerData n → ℝ → ℝ → ℝ) : Prop :=
  (∀ n ω, BddAbove (range fun z : ClockInterval H × ClockInterval H => |X n ω z.1 z.2|)) ∧
  (∀ n, Measurable (pairSup H (X n))) ∧
  (∀ n, Integrable (fun ω => (pairSup H (X n) ω)^2) (runLaw M.toSamplerData n)) ∧
  Tendsto (fun n => ∫ ω, (pairSup H (X n) ω)^2 ∂runLaw M.toSamplerData n) atTop (𝓝 0)

theorem markedGram_right (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (f : Point d → ℝ)
    (u : ℝ) (g : Point d → ℝ) :
    ContinuousWithinAt (fun s => markedGram S n ω s f u g) (Ici t) t := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_completed_eq_right n t] with s hs
  simp only [markedGram,hs]

private def pairGrid (hH : 0 ≤ H) (q : ℚ) : ClockInterval H :=
  if h : (q:ℝ) ∈ Ico 0 H then ⟨_,h.1,h.2.le⟩ else ⟨H,hH,le_rfl⟩

private theorem pairGrid_bound (hH : 0 ≤ H) {v : ℝ → ℝ} {B : ℝ}
    (hr : ∀ t ∈ Ico 0 H, ContinuousWithinAt v (Ici t) t)
    (hb : ∀ q, |v (pairGrid hH q)| ≤ B) (t : ClockInterval H) : |v t| ≤ B := by
  rcases t.2.2.eq_or_lt with ht | ht
  · obtain ⟨q,hq⟩ := exists_rat_gt H
    have hn : (q:ℝ) ∉ Ico 0 H := fun h => h.2.not_ge hq.le
    simpa only [ht,pairGrid,dite_eq_right hn] using hb q
  · obtain ⟨u,_,hu,htend⟩ := Real.exists_seq_rat_strictAnti_tendsto t
    have hlim : Tendsto (fun n => (u n:ℝ)) atTop (𝓝[≥] t.val) :=
      tendsto_nhdsWithin_iff.mpr ⟨htend,Eventually.of_forall fun n => (hu n).le⟩
    apply le_of_tendsto ((hr t ⟨t.2.1,ht⟩).tendsto.comp hlim).abs
    filter_upwards [htend.eventually_lt_const ht] with n hn
    have hmem : (u n:ℝ) ∈ Ico 0 H := ⟨t.2.1.trans (hu n).le,hn⟩
    simpa only [Function.comp_apply,pairGrid,dite_eq_left hmem] using hb (u n)

/-- Separate right continuity suffices for measurability. The sampled grid
includes the terminal endpoint in each slot, even when H is irrational. -/
theorem measurable_pairSup_of_right {Ω : Type*} [MeasurableSpace Ω]
    (hH : 0 ≤ H) {e : Ω → ℝ → ℝ → ℝ}
    (hm : ∀ t ∈ Icc 0 H, ∀ u ∈ Icc 0 H, Measurable (fun ω => e ω t u))
    (hr : ∀ ω t, t ∈ Ico 0 H → ∀ u ∈ Icc 0 H, ContinuousWithinAt (fun s => e ω s u) (Ici t) t)
    (hu : ∀ ω t, t ∈ Icc 0 H → ∀ u ∈ Ico 0 H, ContinuousWithinAt (fun s => e ω t s) (Ici u) u)
    (hb : ∀ ω, BddAbove (range fun z : ClockInterval H × ClockInterval H => |e ω z.1 z.2|)) :
    Measurable (pairSup H e) := by
  let : Nonempty (ClockInterval H) := ⟨⟨H,hH,le_rfl⟩⟩
  let G (q : ℚ × ℚ) := (pairGrid hH q.1,pairGrid hH q.2)
  let V (ω : Ω) (z : ClockInterval H × ClockInterval H) := |e ω z.1 z.2|
  have he : pairSup H e = fun ω => ⨆ q, V ω (G q) := by
    funext ω
    have hg : BddAbove (range fun q => V ω (G q)) :=
      (hb ω).mono (by rintro _ ⟨q,rfl⟩; exact ⟨G q,rfl⟩)
    apply le_antisymm
    · apply ciSup_le
      rintro ⟨t,u⟩
      apply pairGrid_bound hH (fun s hs => hr ω s hs u u.2) _ t
      intro q
      apply pairGrid_bound hH (hu ω _ (pairGrid hH q).2) _ u
      exact fun p => le_ciSup hg (q,p)
    · exact ciSup_le fun q => le_ciSup (hb ω) (G q)
  rw [he]
  exact Measurable.iSup fun q => continuous_abs.measurable.comp (hm _ (G q).1.2 _ (G q).2.2)

end ParticleReview
