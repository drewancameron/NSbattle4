module

public import ParticleG4Diagonal
public import ParticleFamilyScore
public import ParticleFamilyLive
import all ParticleFamilyProduct

/-! # G4. Live diagonal at reset and subsequent common births

The live cloud is tested on a deterministic triangular array of bounded
Borel marks. The birth sum is the difference of two G1 prefixes using the
same terminal responses, so no independence at reset is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {l t C D : ℝ} {f g : Point d → ℝ}

private theorem live_grid_small (hrev : S.Reversible) (hl : 0 ≤ l)
    {W : ℝ → Point d → ℝ} (hW : RegularCurve l W) :
    FamilySmall M (fun n ω => S.liveMean n ω (completed n l) (W (familyGrid n (completed n l))) -
      fluidLiveMean M l (W l)) := by
  let v n := familyGrid n (completed n l)
  have hv n : v n ∈ Icc 0 l := familyGrid_mem hl le_rfl
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hlim : Tendsto v atTop (𝓝 l) := by
    have he : Tendsto (fun n => l - v n) atTop (𝓝 0) := by
      apply squeeze_zero (fun n => sub_nonneg.mpr (hv n).2) _ (hN.const_div_atTop 1)
      intro n
      have hn : 0 < population n := by unfold population; positivity
      rw [show v n = (completed n l : ℝ) / population n from rfl,sub_div' hn.ne',
        div_le_div_iff_of_pos_right hn,mul_comm l]
      exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
    simpa using (tendsto_const_nhds (x := l)).sub he
  let a s := fluidLiveMean M s (W s)
  have ha : Tendsto (fun n => |a (v n) - a l|) atTop (𝓝 0) := by
    have h : Tendsto (fun n => a (v n)) atTop (𝓝 (a l)) :=
      ((hW.continuousOn_mean M) l ⟨hl,le_rfl⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hlim,Eventually.of_forall hv⟩)
    simpa using (h.sub_const (a l)).abs
  obtain ⟨B,hB⟩ := hW.2.1
  obtain ⟨K,hK⟩ := live_sup_moment_order_borel S hrev hl 1 (by decide) B
  let q n := Real.sqrt (population n)
  let X n := supError l (fun ω s => q n *
    (S.liveMean n ω (completed n s) (W (v n)) - fluidLiveMean M s (W (v n))))
  have hx n : MemLp (X n) 1 (runLaw M.toSamplerData n) ∧
      lpNorm (X n) 1 (runLaw M.toSamplerData n) ≤ K := by
    simpa only [Nat.cast_one] using hK (hW.1 _ (hv n)) (hB _ (hv n)) n
  have hi n := (hx n).1.integrable le_rfl
  refine ⟨fun n ω => ‖X n ω‖ / q n + |a (v n) - a l|,
    fun n => ((hi n).norm.div_const _).add (integrable_const _),?_,?_⟩
  · simp_rw [integral_add ((hi _).norm.div_const _) (integrable_const _),integral_div,
      integral_const,probReal_univ,one_smul,← lpNorm_one_eq_integral_norm (hx _).1.aestronglyMeasurable]
    have hh : Tendsto (fun n => lpNorm (X n) 1 (runLaw M.toSamplerData n) / q n) atTop (𝓝 0) :=
      squeeze_zero (fun _ => div_nonneg lpNorm_nonneg (Real.sqrt_nonneg _))
        (fun n => div_le_div_of_nonneg_right (hx n).2 (Real.sqrt_nonneg _))
        ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop K)
    simpa using hh.add ha
  intro n ω
  have hq : 0 < q n := by unfold q population; positivity
  have hb : BddAbove (range fun s : ClockInterval l => |q n *
      (S.liveMean n ω (completed n s) (W (v n)) - fluidLiveMean M s (W (v n)))|) := by
    refine ⟨q n * (B+B), forall_mem_range.mpr fun s => ?_⟩
    rw [abs_mul,abs_of_pos hq]
    exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add
      (abs_liveMean S (hB _ (hv n)) n ω _) (abs_fluidLiveMean M s.2.1 (hB _ (hv n))))) hq.le
  apply (abs_sub_le _ (a (v n)) _).trans
  apply add_le_add _ le_rfl
  apply (le_div_iff₀' hq).mpr
  have hc : completed n (v n) = completed n l := by
    have hn : 0 < population n := by unfold population; positivity
    simp [v,familyGrid,completed,mul_div_cancel₀ _ hn.ne']
  have h' := le_ciSup hb (⟨v n,hv n⟩ : ClockInterval l)
  change |q n * (S.liveMean n ω (completed n (v n)) (W (v n)) - a (v n))| ≤ X n ω at h'
  rw [abs_mul,abs_of_pos hq,hc] at h'
  exact h'.trans (le_abs_self _)

private theorem prefix_small (hrev : S.Reversible) (hl : 0 ≤ l)
    {W : ℝ → Point d → ℝ} (hW : RegularCurve l W) :
    FamilySmall M (fun n ω => rowRaw S W l n ω - ((∫ x, W 0 x ∂M.prior) +
      ∫ s in Ioo 0 l, fluidLiveMean M s (W s))) :=
  FamilySmall.of_limit (fun n => (integrable_rowRaw S hl hW n).sub (integrable_const _))
    (rowRaw_limit S hrev hl hW)

theorem splitProductRow_small (hrev : S.Reversible) (hl : 0 ≤ l) (hlt : l ≤ t)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D) :
    let U s := refreshBackward M S.moves s t (cutTest M (r t) f)
    let V s := refreshBackward M S.moves s t (cutTest M (r t) g)
    FamilySmall M (fun n ω => splitProductRow S n ω l t U V -
      (fluidLiveMean M t (fun x => f x * g x) + splitIntegral S l t f g)) := by
  intro U V
  let W s x := U s x * V s x
  have ht := hl.trans hlt
  have hw {v} (hv : v ≤ t) : RegularCurve v W :=
    (response_curve S ht hv hf bf).mul (response_curve S ht hv hg bg)
  apply ((live_grid_small S hrev hl (hw hlt)).add
    ((prefix_small S hrev ht (hw le_rfl)).sub (prefix_small S hrev hl (hw hlt)))).congr
  intro n ω
  have hnt : completed n l ≤ completed n t :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left hlt (by unfold population; positivity))
  have he := split_target_raw S hrev hl hlt hf hg bf bg
  dsimp only at he
  rw [← he,splitProductRow,Finset.sum_Ico_eq_sub _ hnt]
  simp only [rowRaw,RefreshSchedule.liveMean,W,U,V,endpoint,familyGrid,population]
  ring

end ParticleReview
