module

public import ParticlePlateauBinLaw
public import ParticlePlateauKernel

/-! # Ordering the augmented states

Use the inverse rank as the quantile map. This keeps both coordinates
visible on the target row and makes the original score a separate mark. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Plateau.Weights
variable {m d : ℕ} (w : Weights m) (M : Model d)

/-- Likelihood for deletion and the strict proposal test only. -/
def comparison (x : Fin m × U) : ℝ := 1 - w.rank x

theorem measurable_comparison : Measurable w.comparison :=
  measurable_const.sub w.measurable_rank

theorem comparison_nonneg (x : Fin m × U) : 0 ≤ w.comparison x :=
  sub_nonneg.mpr (w.rank_mem x).2.le

theorem comparison_decode : StrictAntiOn (w.comparison ∘ w.decode) (Ico (0:ℝ) 1) := by
  intro a ha b hb hab
  simpa only [Function.comp_apply, comparison, w.rank_decode ha, w.rank_decode hb] using
    (sub_lt_sub_left hab (1 : ℝ))

theorem rank_encode (x : Point d) : w.rank (w.decode (M.mass x)) = M.mass x :=
  w.rank_decode ⟨ENNReal.toReal_nonneg, M.mass_lt_one x⟩

theorem encode_surjective : Function.Surjective (w.decode ∘ M.mass) := by
  obtain ⟨s, _, hs⟩ := exists_massSection M
  exact fun y => ⟨s (w.rank y), by rw [Function.comp_apply, hs _ (w.rank_mem y), w.decode_rank]⟩

/-- A reversible realization for every ordered list of balanced matrices.
The attempted kernel law holds at every seed. The same realization
gives the record limit from iid initialization at every fixed horizon. -/
theorem exists_presentation (T : Fin M.T → w.Transition) :
    ∃ (S : RefreshSchedule M) (P : RankPresentation S (Fin m × U)),
      P.encode = w.decode ∘ M.mass ∧
      P.Realizes w.prior w.comparison (fun i => (T i).kernel) ∧ S.Reversible ∧
      ∀ {H : ℝ} (hH : 0 ≤ H), P.TargetRecordCLT hH := by
  have : StandardBorelSpace U := measurableSet_Ico.standardBorel
  have hsurj : SurjOn w.decode (Ico (0:ℝ) 1) univ :=
    fun y _ => ⟨w.rank y, w.rank_mem y, w.decode_rank y⟩
  have h := RankPresentation.quantile_record_clt M w.decode w.measurable_decode hsurj
    w.comparison w.measurable_comparison w.comparison_nonneg w.comparison_decode
    (fun i => (T i).kernel) (fun _ => inferInstance)
    (fun i => by rw [w.map_decode]; exact (T i).reversible)
  rwa [w.map_decode] at h

variable {M} {S : RefreshSchedule M} {P : RankPresentation S (Fin m × U)}

theorem mass_eq_rank (he : P.encode = w.decode ∘ M.mass) : P.mass = w.rank := by
  funext y
  obtain ⟨x, rfl⟩ := (show Function.Surjective P.encode by rw [he]; exact w.encode_surjective M) y
  rw [P.mass_encode, he, Function.comp_apply, w.rank_encode]

end ParticleReview.Plateau.Weights
