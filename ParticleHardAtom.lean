module

public import ParticleHardGate

/-! # A boundary atom defeats pointwise continuity of the hard filter

Both fits are ordinary survivor covariances with the same strictly
positive ridge. The cloud lies inside the unit square. At a fixed
displacement the limiting filter rejects on equality, but arbitrarily
close fits accept. Concentrating proposal mass at that displacement
preserves the jump under integration. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set Filter Topology
namespace ParticleReview.Hard
open Gate Menu Mix.Covariance


namespace Atom

abbrev Point2 := ℝ × ℝ

def start : Point2 := (1/8,1/2)
def second (a : ℝ) : Point2 := (1/8 + 3*a/4,1/2)
def jump : Point2 := (3/4,0)

theorem jump_eq : jump = second 1 - start := by
  ext <;> norm_num [jump,second,start]

def cloud (a : ℝ) : Label 1 → Point2 := ![(1/2,3/4),start,second a]

theorem cloud_inside {a : ℝ} (ha : a ∈ Ioc (0:ℝ) 1) (i : Label 1) :
    cloud a i ∈ Ioo (0:ℝ) 1 ×ˢ Ioo (0:ℝ) 1 := by
  change Fin 3 at i
  fin_cases i <;> norm_num [cloud,start,second]
  constructor <;> linarith only [ha.1,ha.2]

def moments (a : ℝ) (i : Fin 5) : ℝ :=
  (features Prod.fst Prod.snd i start + features Prod.fst Prod.snd i (second a)) / 2

/-- Rank by the second coordinate and take the identity order. The
removed label has rank 3/4 and the two survivors are tied at rank 1/2. -/
theorem realized (a : ℝ) :
    (fun i => physicalMean Prod.snd (features Prod.fst Prod.snd i) (cloud a)
      ((decodeOrder 1).symm 1)) = moments a := by
  have hz (i : Label 1) : (cloud a i).2 ≤ (cloud a 0).2 := by
    change Fin 3 at i
    fin_cases i <;> norm_num [cloud,start,second]
  have h0 : victimRank Prod.snd (cloud a) ((decodeOrder 1).symm 1) = 0 := by
    unfold victimRank
    simp only [Equiv.apply_symm_apply,Equiv.Perm.one_apply]
    refine le_antisymm (Finset.min'_le _ _ ?_) (Fin.zero_le _)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    exact le_antisymm (Finset.le_inf' _ _ fun i _ => sub_le_sub_left (hz i) _)
      (Finset.inf'_le _ (Finset.mem_univ _))
  funext i
  unfold physicalMean
  simp only [h0,Fin.succAbove_zero,Nat.cast_one]
  change (∑ j : Fin 2, features Prod.fst Prod.snd i (cloud a j.succ)) / ((1 : ℝ) + 1) = _
  rw [Fin.sum_univ_two,one_add_one_eq_two]
  rfl

theorem valid (a : ℝ) : Valid (moments a) := by
  rw [← realized]
  exact valid_physical _ _ _ _ _

theorem covariance (a : ℝ) :
    diagX (moments a) = 9 * a ^ 2 / 64 ∧ diagY (moments a) = 0 ∧ cross (moments a) = 0 := by
  refine ⟨?_,?_,?_⟩ <;> norm_num [diagX,diagY,cross,moments,features,start,second] <;> ring

theorem ridge_pos : (0:ℝ) < 99/448 := by norm_num

def fitted (a : ℝ) : Shape := shape ridge_pos (moments a)

theorem continuous_fitted : Continuous fitted := by
  refine (continuous_shape ridge_pos).comp (show Continuous moments from ?_)
  apply continuous_pi
  intro i
  have hi : Continuous (features (Prod.fst : Point2 → ℝ) Prod.snd i) := by
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_fst.pow 2
    · exact continuous_snd.pow 2
    · exact continuous_fst.mul continuous_snd
  exact (continuous_const.add (hi.comp (show Continuous second by unfold second; fun_prop))).div_const 2

theorem diagonal (a : ℝ) :
    (fitted a 0 : ℝ) = (9 * a ^ 2 / 64) / (99/448 + 9 * a ^ 2 / 64) := by
  obtain ⟨hx,hy,_⟩ := covariance a
  have ht : trace (moments a) = 9 * a ^ 2 / 64 := by
    change diagX (moments a) + diagY (moments a) = _
    rw [hx,hy,add_zero]
  rw [fitted,((valid a).entries ridge_pos).1,hx,ht]

theorem boundary : level (fitted 1) jump = 1 := by
  norm_num [level,form,jump,diagonal]

theorem pass_iff (a : ℝ) : pass (fitted a) jump ↔ a ^ 2 < 1 := by
  have hj : jump ∈ box := by
    change (-1 ≤ (3/4:ℝ) ∧ -1 ≤ (0:ℝ)) ∧ ((3/4:ℝ) ≤ 1 ∧ (0:ℝ) ≤ 1)
    norm_num
  rw [pass,and_iff_right hj,level,form,diagonal]
  simp only [jump,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero]
  have hd : 0 < (99/448:ℝ) + 9 * a ^ 2 / 64 := by positivity
  field_simp
  constructor <;> intro h <;> linarith only [h]

/-- The test for a deterministic proposed displacement. -/
def indicator (p : Shape) : Point2 → ℝ := {x | pass p x}.indicator 1

theorem rejected : indicator (fitted 1) jump = 0 := by
  apply indicator_of_notMem
  exact fun h => (pass_iff 1).mp h |>.not_ge (by norm_num)

theorem accepted {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) : indicator (fitted a) jump = 1 := by
  apply indicator_of_mem
  exact (pass_iff a).mpr (by nlinarith only [ha.1,ha.2])

/-- Arbitrarily close realized shapes have maximal indicator discrepancy. -/
theorem jump_near {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ Ioo (0:ℝ) 1, dist (fitted a) (fitted 1) < ε ∧
      |indicator (fitted a) jump - indicator (fitted 1) jump| = 1 := by
  have h : ∀ᶠ a in 𝓝[<] (1:ℝ), dist (fitted a) (fitted 1) < ε :=
    mem_nhdsWithin_of_mem_nhds (Metric.tendsto_nhds.mp (continuous_fitted.tendsto 1) ε hε)
  have hp : ∀ᶠ a in 𝓝[<] (1:ℝ), 0 < a :=
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one)
  obtain ⟨a,ha,hd⟩ := ((hp.and self_mem_nhdsWithin).and h).exists
  refine ⟨a,ha,hd,?_⟩
  rw [accepted ha,rejected,sub_zero,abs_one]

theorem no_lipschitz (C : ℝ) :
    ∃ a ∈ Ioo (0:ℝ) 1, C * dist (fitted a) (fitted 1) <
      |indicator (fitted a) jump - indicator (fitted 1) jump| := by
  obtain ⟨a,ha,hd,he⟩ := jump_near (show 0 < 1 / (|C| + 1) by positivity)
  refine ⟨a,ha,?_⟩
  rw [he]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) dist_nonneg)
    ((lt_div_iff₀' (by positivity : 0 < |C| + 1)).mp hd)

/-- An atomic displacement law keeps the same discrepancy after integration. -/
theorem no_lipschitz_dirac (C : ℝ) :
    ∃ a ∈ Ioo (0:ℝ) 1, C * dist (fitted a) (fitted 1) <
      ∫ x, |indicator (fitted a) x - indicator (fitted 1) x| ∂Measure.dirac jump := by
  simpa only [integral_dirac] using no_lipschitz C

/-- Positive mass at the boundary displacement suffices. The remaining
proposal distribution can have arbitrary support. -/
theorem no_lipschitz_of_atom (μ : Measure Point2) [IsFiniteMeasure μ]
    (hμ : 0 < μ.real {jump}) (C : ℝ) :
    ∃ a ∈ Ioo (0:ℝ) 1, C * dist (fitted a) (fitted 1) <
      ∫ x, |indicator (fitted a) x - indicator (fitted 1) x| ∂μ := by
  obtain ⟨a,ha,hd⟩ := no_lipschitz (C / μ.real {jump})
  rw [accepted ha,rejected,sub_zero,abs_one,div_mul_eq_mul_div,div_lt_iff₀ hμ,one_mul] at hd
  refine ⟨a,ha,hd.trans_le ?_⟩
  have hi (p : Shape) : Integrable (indicator p) μ :=
    (integrable_const (1:ℝ)).indicator (measurableSet_Icc.inter
      (measurableSet_lt (continuous_level p).measurable measurable_const))
  have hm : MeasurableSet ({jump} : Set Point2) := measurableSet_singleton _
  rw [← integral_indicator_one hm]
  refine integral_mono ((integrable_const (1:ℝ)).indicator hm)
    (((hi (fitted a)).sub (hi (fitted 1))).abs) ?_
  intro x
  by_cases h : x = jump
  · subst x
    simp only [indicator_of_mem (mem_singleton jump),accepted ha,rejected,sub_zero,abs_one,Pi.one_apply,le_refl]
  rw [indicator_of_notMem (show x ∉ ({jump} : Set Point2) from h)]
  exact abs_nonneg _

end Atom
end ParticleReview.Hard
