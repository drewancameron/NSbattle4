module
public import ParticleG4Zero
import ParticleReportMatrix
import MovingCutMeasurability

/-! # G4. Uniformity in the reset time

A finite set of brackets controls an antitone random path with a continuous
deterministic limit. Apply this both to the shifted statistic and to its
unit-mark correction. No martingale estimate uniform in reset time is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {t C D : ℝ} {f g : Point d → ℝ}

private theorem antitone_brackets (ht : 0 ≤ t)
    {X : ∀ n, Noise M.toSamplerData n → ℝ → ℝ} {F : ℝ → ℝ}
    (ha : ∀ n ω, AntitoneOn (X n ω) (Icc 0 t)) (hc : ContinuousOn F (Icc 0 t))
    (hp : ∀ l ∈ Icc 0 t, RowL2 M (fun n ω => X n ω l - F l))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Y, RowL2 M Y ∧ ∀ n ω l, l ∈ Icc 0 t → |X n ω l - F l| ≤ Y n ω + ε := by
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) ε hε
  obtain ⟨A,_,hfin,hcov⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) t)).finite_cover_balls
    (show 0 < δ/3 by positivity)
  let G := hfin.toFinset
  let L (s : ℝ) := min t (max 0 (s-δ/3))
  let R (s : ℝ) := min t (max 0 (s+δ/3))
  have hL s : L s ∈ Icc 0 t := ⟨le_min ht (le_max_left ..), min_le_left ..⟩
  have hR s : R s ∈ Icc 0 t := ⟨le_min ht (le_max_left ..), min_le_left ..⟩
  let E (s : ℝ) n ω := |X n ω (L s) - F (L s)| + |X n ω (R s) - F (R s)|
  have he (s) : RowL2 M (E s) := (hp _ (hL s)).abs.add (hp _ (hR s)).abs
  refine ⟨_, RowL2.sum G he, ?_⟩
  intro n ω l hl
  obtain ⟨s,hs,hls⟩ := mem_iUnion₂.mp (hcov hl)
  have hdist := Metric.mem_ball.mp hls
  rw [Real.dist_eq, abs_lt] at hdist
  have h₁ : L s ≤ l := min_le_of_right_le (max_le hl.1 (by linarith))
  have h₂ : l ≤ R s := le_min hl.2 (le_max_of_le_right (by linarith))
  have h₃ : l - δ < L s := lt_min (by linarith [hl.2]) (lt_max_of_lt_right (by linarith))
  have h₄ : R s < l + δ := min_lt_of_right_lt (max_lt (by linarith [hl.1]) (by linarith))
  have h₅ := hd _ (hL s) _ hl (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  have h₆ := hd _ (hR s) _ hl (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq,abs_lt] at h₅ h₆
  have hs' : E s n ω ≤ ∑ x ∈ G, E x n ω :=
    Finset.single_le_sum (f := fun x => E x n ω) (fun x _ => add_nonneg (abs_nonneg _)
      (abs_nonneg _)) (hfin.mem_toFinset.mpr hs)
  refine le_trans ?_ (add_le_add_left hs' ε)
  unfold E
  rw [abs_le]
  constructor
  · linarith [ha n ω hl (hR s) h₂, neg_le_abs (X n ω (R s) - F (R s)),
      abs_nonneg (X n ω (L s) - F (L s))]
  · linarith [ha n ω (hL s) hl h₁, le_abs_self (X n ω (L s) - F (L s)),
      abs_nonneg (X n ω (R s) - F (R s))]

private theorem uniform_of_brackets (ht : 0 ≤ t)
    {E : ∀ n, Noise M.toSamplerData n → ℝ → ℝ}
    (hm : ∀ n l, Measurable (fun ω => E n ω l))
    (hr : ∀ n ω l, l ∈ Ico 0 t → ContinuousWithinAt (E n ω) (Ici l) l)
    (hb : ∀ ε : ℝ, 0 < ε → ∃ Y, RowL2 M Y ∧ ∀ n ω l, l ∈ Icc 0 t →
      |E n ω l| ≤ Y n ω + ε) :
    UniformRowL2 M t E := by
  let : Nonempty (ClockInterval t) := ⟨⟨0,le_rfl,ht⟩⟩
  obtain ⟨Z,hZ,hz⟩ := hb 1 one_pos
  have hs n : Measurable (supError t (E n)) :=
    measurable_supError_of_right ht (fun l _ => hm n l) (hr n) (fun ω => ⟨_,hz n ω⟩)
  have hd {n} {Y : Noise M.toSamplerData n → ℝ} {ε : ℝ}
      (h : ∀ ω l, l ∈ Icc 0 t → |E n ω l| ≤ Y ω + ε) (ω) :
      |supError t (E n) ω| ≤ Y ω + ε := by
    rw [abs_of_nonneg (show 0 ≤ supError t (E n) ω from Real.iSup_nonneg fun _ => abs_nonneg _)]
    exact ciSup_le fun l : ClockInterval t => h ω _ l.2
  refine ⟨fun n ω => ⟨_,forall_mem_range.mpr fun l => hz n ω _ l.2⟩,
    fun n => ((hZ.1 n).add (memLp_const (1:ℝ))).mono' (hs n).aestronglyMeasurable
      (ae_of_all _ (hd (hz n))), ?_⟩
  apply tendsto_order.mpr
  refine ⟨fun a ha => Eventually.of_forall fun _ => ha.trans_le lpNorm_nonneg, ?_⟩
  intro ε hε
  obtain ⟨Y,hY,hy⟩ := hb (ε/2) (half_pos hε)
  filter_upwards [hY.2.eventually_lt_const (half_pos hε)] with n hn
  let c : Noise M.toSamplerData n → ℝ := fun _ => ε/2
  have hc : lpNorm c 2 (runLaw M.toSamplerData n) = ε/2 := by
    simp [c, lpNorm_const', Measure.real, abs_of_pos hε]
  apply lt_of_le_of_lt (lpNorm_mono_real ((hY.1 n).add (memLp_const (ε/2))) (hd (hy n)))
  exact lt_of_le_of_lt (lpNorm_add_le (g := c) (hY.1 n) (by norm_num)) (by rw [hc]; linarith)

/-- Supremum over reset times for signed marks, including both endpoints. -/
theorem splitPairs_uniform (hrev : S.Reversible) (ht : 0 ≤ t)
    (hf : Measurable f) (hg : Measurable g) (bf : ∀ x, |f x| ≤ C) (bg : ∀ x, |g x| ≤ D)
    (hfixed : ∀ l ∈ Icc 0 t, RowL2 M (fun n ω => splitPairs S n ω l t f g -
      splitIntegral S l t f g))
    (hunit : ∀ l ∈ Icc 0 t, RowL2 M (fun n ω =>
      splitPairs S n ω l t (fun _ => 1) (fun _ => 1) -
      splitIntegral S l t (fun _ => 1) (fun _ => 1))) :
    UniformRowL2 M t (fun n ω l => splitPairs S n ω l t f g - splitIntegral S l t f g) := by
  have hc := continuousOn_splitIntegral S hrev ht hf hg bf bg
  apply uniform_of_brackets ht (fun n l => (measurable_splitPairs S n l t hf hg).sub_const _)
  · intro n ω l hl
    have hr : ContinuousWithinAt (fun u => splitPairs S n ω u t f g) (Ici l) l := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_completed_eq_right n l] with s hs
      simp only [splitPairs,hs]
    exact hr.sub ((hc l ⟨hl.1,hl.2.le⟩).mono_of_mem_nhdsWithin
      (mem_of_superset (Icc_mem_nhdsGE hl.2) (Icc_subset_Icc_left hl.1)))
  intro ε hε
  let u : Point d → ℝ := fun _ => 1
  let B n ω l := C*D * splitPairs S n ω l t u u
  let b l := C*D * splitIntegral S l t u u
  have hB : 0 ≤ C*D := mul_nonneg ((abs_nonneg _).trans (bf 0)) ((abs_nonneg _).trans (bg 0))
  have hp x y : 0 ≤ f x * g y + C*D := by
    have h : |f x * g y| ≤ C*D := by
      rw [abs_mul]
      exact mul_le_mul (bf x) (bg y) (abs_nonneg _) ((abs_nonneg _).trans (bf x))
    linarith [neg_le_abs (f x * g y)]
  have hbc : ContinuousOn b (Icc 0 t) := continuousOn_const.mul
    (continuousOn_splitIntegral S hrev ht (f := u) (g := u) measurable_const measurable_const
      (fun _ => abs_one.le) (fun _ => abs_one.le))
  have hbp l (hl : l ∈ Icc 0 t) : RowL2 M (fun n ω => B n ω l - b l) :=
    ((hunit l hl).const_mul (C*D)).congr fun _ _ => mul_sub ..
  have hba n ω : AntitoneOn (B n ω) (Icc 0 t) := fun _ ha _ hb hab =>
    mul_le_mul_of_nonneg_left (splitPairs_antitone S n ω t (f := u) (g := u)
      (fun _ => zero_le_one) (fun _ => zero_le_one) ha hb hab) hB
  obtain ⟨Y,hY,hy⟩ := antitone_brackets ht hba hbc hbp (half_pos hε)
  obtain ⟨Z,hZ,hz⟩ := antitone_brackets (M := M) ht
    (fun n ω => splitPairs_shift_antitone S n ω t (C*D) hp)
    (hc.add hbc) (fun l hl => (hfixed l hl).add_approx (hbp l hl)) (half_pos hε)
  refine ⟨_, hZ.add hY, ?_⟩
  intro n ω l hl
  have hz' : |splitPairs S n ω l t f g + B n ω l - (splitIntegral S l t f g + b l)| ≤
      Z n ω + ε/2 := hz n ω l hl
  rw [add_sub_add_comm] at hz'
  exact (abs_sub_le_iff.mpr (by constructor <;> linarith [(abs_le.mp hz').1,
    (abs_le.mp hz').2, (abs_le.mp (hy n ω l hl)).1, (abs_le.mp (hy n ω l hl)).2]))

end ParticleReview
