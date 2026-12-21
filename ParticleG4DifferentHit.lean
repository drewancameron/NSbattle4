module
public import ParticleG4DifferentLimit
public import ParticleFamilyHit
public import ParticleGenealogy
public import ParticleCovariance

/-! # G4. Different-founder covariance at deterministic times and strict hits -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {t H C D V : ℝ} {f g : Point d → ℝ}

private theorem mean_entry (hrev : S.Reversible) (ht : t ∈ Ico 0 H)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    reportEntry S (Report.threshold t ht f hf ⟨C,bf⟩ 2) (Report.threshold t ht g hg ⟨D,bg⟩ 2) =
      centeredCutEntry S t f g := by
  let q := Report.threshold t ht f hf ⟨C,bf⟩ 2
  let z := Report.threshold t ht g hg ⟨D,bg⟩ 2
  rw [reportEntry_expand_left S hrev q z,reportEntry_expand_right S hrev (q.unitCut M) z,
    reportEntry_expand_right S hrev (q.markedInput M) z]
  let e : Point d → ℝ := fun _ => 1
  change -fluidLiveMean M t f * (-fluidLiveMean M t g * cutCovariance S t e t e +
    1 * cutCovariance S t e t g) + 1 * (-fluidLiveMean M t g * cutCovariance S t f t e +
    1 * cutCovariance S t f t g) = _
  unfold centeredCutEntry e
  ring

theorem centeredCutEntry_eq (hrev : S.Reversible) (ht : 0 ≤ t)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    centeredCutEntry S t f g = cutCovariance S t (fun x => f x - fluidLiveMean M t f)
      t (fun x => g x - fluidLiveMean M t g) := by
  have ht' : t ∈ Ico 0 (t+1) := ⟨ht,by linarith⟩
  let Q : Fin 2 → Report d (t+1) := ![Report.threshold t ht' f hf ⟨C,bf⟩ 2,
    Report.threshold t ht' g hg ⟨D,bg⟩ 2]
  rw [← mean_entry S hrev ht' hf hg bf bg]
  change reportCov S Q 0 1 = _
  rw [reportCov_record_threshold S Q 0 1 (by intro h; cases h) (by intro h; cases h)]
  have he (F : Point d → ℝ) :
      hitTest M t F 2 = cutTest M (r t) (fun x => F x - fluidLiveMean M t F) := by
    funext x
    simp [hitTest,cutTest]
    split <;> simp
  change refreshXiCov M S.moves t (hitTest M t f 2) t (hitTest M t g 2) = _
  rw [he,he]
  rfl

private theorem fixed_live (hrev : S.Reversible) (ht : 0 ≤ t)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) :
    RowL2 M (fun n ω => pairLive S (fun _ _ => t) f n ω - fluidLiveMean M t f) := by
  have hu := liveMean_uniform S hrev ht hf bf
  exact hu.2.of_dom
    (fun n => ((measurable_scheduled_liveMean S hf n _).sub measurable_const).aestronglyMeasurable)
    (fun n ω => le_ciSup (hu.1 n ω) (⟨t,ht,le_rfl⟩ : ClockInterval t))

private theorem fixed_gram (hrev : S.Reversible) (ht : 0 ≤ t)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    RowL2 M (fun n ω => pairGram S (fun _ _ => t) f g n ω - markedGramTarget S t f t g) := by
  have hu := (genealogicalCovariance_pair S hrev ht hf hg bf bg).1
  let u : ClockInterval t := ⟨t,ht,le_rfl⟩
  exact hu.rowL2.of_dom
    (fun n => ((measurable_markedGram S n t t hf hg).sub measurable_const).aestronglyMeasurable)
    (fun n ω => le_ciSup (hu.1 n ω) (u,u))

/-- The only extra input at deterministic time is the scaled live covariance. -/
theorem differentCov_fixed (hrev : S.Reversible) (ht : 0 ≤ t)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D)
    (hv : Tendsto (fun n => population n *
      covariance (fun ω => S.liveMean n ω (completed n t) f)
        (fun ω => S.liveMean n ω (completed n t) g) (runLaw M.toSamplerData n)) atTop (𝓝 V)) :
    Tendsto (fun n => population n * differentCov S (fun _ _ => t) f g n) atTop
      (𝓝 (V - cutCovariance S t (fun x => f x - fluidLiveMean M t f)
        t (fun x => g x - fluidLiveMean M t g))) := by
  rw [← centeredCutEntry_eq S hrev ht hf hg bf bg]
  have b1 (_ : Point d) : |(1:ℝ)| ≤ 1 := by norm_num
  exact differentCov_limit S (fun _ _ => t) ht
    (fixed_live S hrev ht hf bf) (fixed_live S hrev ht hg bg)
    (fixed_gram S hrev ht hf hg bf bg) (fixed_gram S hrev ht hf measurable_const bf b1)
    (fixed_gram S hrev ht measurable_const hg b1 bg)
    (fixed_gram S hrev ht measurable_const measurable_const b1 b1) hv

private theorem hit_live (hrev : S.Reversible) (ht : t ∈ Icc 0 H)
    (hf : Measurable f) (bf : ∀ x, |f x| ≤ C) :
    RowL2 M (fun n ω => pairLive S (hitTime S H t) f n ω - fluidLiveMean M t f) := by
  simpa [pairLive,hitTime,completed_grid,hitValue,hitCentre] using
    hitValue_limit S hrev ht hf ⟨C,bf⟩ 2

/-- At capped strict clearance with the level below the cap, conditioning
on distinct founders removes the entire first-order covariance. -/
theorem differentCov_hit (hrev : S.Reversible) (ht : t ∈ Ico 0 H)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    Tendsto (fun n => population n * differentCov S (hitTime S H t) f g n) atTop (𝓝 0) := by
  have ht' : t ∈ Icc 0 H := ⟨ht.1,ht.2.le⟩
  have b1 (_ : Point d) : |(1:ℝ)| ≤ 1 := by norm_num
  have h : MarkedGramLLN S := markedGramLLN S hrev
  let q := Report.threshold t ht f hf ⟨C,bf⟩ 2
  let z := Report.threshold t ht g hg ⟨D,bg⟩ 2
  have hv : Tendsto (fun n => population n *
      covariance (pairLive S (hitTime S H t) f n) (pairLive S (hitTime S H t) g n)
        (runLaw M.toSamplerData n)) atTop (𝓝 (centeredCutEntry S t f g)) := by
    rw [← mean_entry S hrev ht hf hg bf bg]
    apply (statistic_covariance S hrev q z).congr
    intro n
    simp only [show ∀ F, pairLive S (hitTime S H t) F n =
      fun ω => S.liveMean n ω (hit S H t n ω) F by
        intro F; funext ω; simp [pairLive,hitTime,completed_grid]]
    rfl
  simpa only [sub_self] using differentCov_limit S (hitTime S H t) ht.1
    (hit_live S hrev ht' hf bf) (hit_live S hrev ht' hg bg)
    (markedGram_hit S hrev h ht' ht' hf hg bf bg)
    (markedGram_hit S hrev h ht' ht' hf measurable_const bf b1)
    (markedGram_hit S hrev h ht' ht' measurable_const hg b1 bg)
    (markedGram_hit S hrev h ht' ht' measurable_const measurable_const b1 b1) hv

theorem differentMass_fixed (hrev : S.Reversible) (ht : 0 ≤ t) :
    Tendsto (differentMass S (fun _ _ => t)) atTop (𝓝 1) := by
  have b1 (_ : Point d) : |(1:ℝ)| ≤ 1 := by norm_num
  exact differentMass_limit S _ (fixed_gram S hrev ht measurable_const measurable_const b1 b1)

theorem differentMass_hit (hrev : S.Reversible) (ht : t ∈ Icc 0 H) :
    Tendsto (differentMass S (hitTime S H t)) atTop (𝓝 1) := by
  have b1 (_ : Point d) : |(1:ℝ)| ≤ 1 := by norm_num
  exact differentMass_limit S _ (markedGram_hit S hrev (markedGramLLN S hrev)
    ht ht measurable_const measurable_const b1 b1)

end ParticleReview
