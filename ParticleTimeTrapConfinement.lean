module

public import ParticleTimeTrapFamily
public import ParticleTimeTrapScale
import all ParticleTimeTrapRare
import RankSection

/-! # Confinement on a fixed sampler row

Move the auxiliary box index j to infinity. The lower bound valid for
the j+2 initial labels also holds on each smaller row n. In the event
used here, all times from zero through the first m−1 replacements keep
every label in the outer box. The later inward jump can be forgotten.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {k : ℕ} (hk : 0 < k)

/-- Beyond a fixed box index, the full outer box is above the prescribed
rank cut. The cut may be arbitrarily close to one. -/
theorem trapFamily_above_cut {b : ℝ} (hb : 0 < b) :
    ∀ᶠ j in atTop, ∀ x ∈ trapBox (population j), r b < (trapFamily hk).mass x := by
  let M := trapFamily hk
  obtain ⟨g,_,hg⟩ := exists_massSection M
  have hy := hg (r b) ⟨(exp_pos _).le,exp_lt_one_iff.mpr (neg_neg_of_pos hb)⟩
  have h4 := (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp trap_population_atTop
  have h := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_exp_atTop.comp h4))
  filter_upwards [trap_population_atTop.eventually_ge_atTop 17,
    h.eventually_lt_const (M.likelihood_pos (g (r b)))] with j hj hj'
  intro x hx
  exact hy.symm.trans_lt ((M.likelihood_lt_iff_mass_lt _ _).mp
    ((trapFamily_outer hk hj x hx).trans_lt hj'))

/-- The box and delay threshold use j, while the random stream has row
index n. One lower bound holds simultaneously for all n ≤ j. -/
theorem trapFamily_confinement :
    ∀ᶠ j in atTop, ∀ n ≤ j, exp (-(population j)^3 * 50) ≤
      (runLaw (trapFamily hk).toSamplerData n).real {ω |
        ∀ l < trapWait (population j), ∀ i,
          live (trapFamily hk).toSamplerData n ω l i ∈ trapBox (population j)} := by
  let M := trapFamily hk
  obtain ⟨C,c,hC,hc,hwalk⟩ := time_trap_kernel M rfl (mul_pos trapNorm_pos (exp_pos (-1)))
    (mul_pos trapNorm_pos (exp_pos 1))
  have hB : Tendsto (fun j => population j-1) atTop atTop := by
    simpa only [sub_eq_add_neg] using
      tendsto_atTop_add_const_right atTop (-1 : ℝ) trap_population_atTop
  filter_upwards [trap_population_atTop.eventually_ge_atTop 17,
    trap_population_atTop.eventually (trapFamily_mass hk),hB.eventually (trapFamily_mass hk),
    trap_cost hC hc] with j hs ha hb hcost
  intro n hn
  let s := population j
  let A := trapBox s
  let B := trapBox (s-1)
  have hA := measurableSet_trapBox s
  have hB' := measurableSet_trapBox (s-1)
  obtain ⟨hstay,hjump⟩ := hwalk (trapHeight s) A B (trapHeight_pos _) hA hB'
    (trap_density_outer hk (by linarith : 16 ≤ population j))
    (trap_density_inner hk hs) (trap_separation hk hs)
  have hd : Disjoint A B :=
    disjoint_left.mpr fun x hx hy => (trap_separation hk hs x hx x hy).2.false
  have hp := div_nonneg (mul_nonneg hc.le (measureReal_nonneg (μ := M.prior) (s := B)))
    (trapHeight_pos s).le
  have hinit : M.prior.real A ^ (j+2) ≤ M.prior.real A ^ (n+2) :=
    pow_le_pow_of_le_one measureReal_nonneg measureReal_le_one (Nat.add_le_add_right hn 2)
  have hfixed := time_trap_event M n (trapWait s) hA hB' hd hcost.1 hp hstay hjump
  refine (hcost.2 _ _ ha hb).trans (le_trans ?_
    (hfixed.trans (measureReal_mono fun _ h => h.1)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hinit (Nat.cast_nonneg _)) (pow_nonneg hcost.1.1 _)) hp

end ParticleReview.Shrinking
