module

public import RefreshRegularity
public import RefreshGaussian

/-! # The predictive mean after deletion for an ordered refreshment product -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace NestedSampling
variable {d : ℕ}

/-- Remove exactly the victim selected by the fresh permutation. Every other
label can seed the walk, including labels tied at the deleted mass. -/
def survivorRefreshMean (M : Model d) (Rs : List (Kernel (Point d) (Point d)))
    {n : ℕ} (X : Label n → Point d) (o : OrderCode n) (f : Point d → ℝ) : ℝ :=
  let i := victim M.toSamplerData X o
  (∑ j : Fin (n+1), refreshProduct M Rs (M.mass (X i)) f (X (i.succAbove j))) / (n+1 : ℝ)

theorem measurable_refreshProduct_eval {A : Type*} [MeasurableSpace A]
    (M : Model d) (Rs : List (Kernel (Point d) (Point d))) (hRs : ∀ R ∈ Rs, IsMarkovKernel R)
    {c : A → ℝ} (hc : Measurable c) {x : A → Point d} (hx : Measurable x)
    {f : A → Point d → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun a => refreshProduct M Rs (c a) (f a) (x a)) :=
  (measurable_refreshProduct_param M Rs hRs hc hf).comp (measurable_id.prodMk hx)

/-- Joint measurability allows a random cloud and cut, with the test and
deletion order known before the independent seed and transition draws. -/
theorem measurable_survivorRefreshMean_param {A : Type*} [MeasurableSpace A]
    (M : Model d) (Rs : List (Kernel (Point d) (Point d))) (hRs : ∀ R ∈ Rs, IsMarkovKernel R)
    {n : ℕ} {X : A → Label n → Point d} (hX : Measurable X)
    {o : A → OrderCode n} (ho : Measurable o) {f : A → Point d → ℝ}
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun a => survivorRefreshMean M Rs (n := n) (X a) (o a) (f a)) := by
  let v (a : A) := victim (n := n) M.toSamplerData (X a) (o a)
  have hv : Measurable v := (measurable_victim M.toSamplerData n).comp (hX.prodMk ho)
  have hselect {i : A → Label n} (hi : Measurable i) : Measurable fun a => X a (i a) :=
    (measurable_from_prod_countable_left (f := fun p : (Label n → Point d) × Label n =>
      p.1 p.2) measurable_pi_apply).comp (hX.prodMk hi)
  let cut := fun a => M.mass (X a (v a))
  let seed := fun (j : Fin (n+1)) a => X a ((v a).succAbove j)
  have hc : Measurable cut := M.measurable_mass.comp (hselect (i := v) hv)
  have hseed (j : Fin (n+1)) : Measurable (seed j) :=
    hselect (i := fun a => (v a).succAbove j) ((measurable_of_countable (fun i : Label n => i.succAbove j)).comp hv)
  have hu (j : Fin (n+1)) : Measurable (fun a => refreshProduct M Rs (cut a) (f a) (seed j a)) :=
    measurable_refreshProduct_eval M Rs hRs hc (hseed j) hf
  exact (Finset.measurable_fun_sum Finset.univ (fun j _ => hu j)).div_const (n+1 : ℝ)

/-- G2T.3 on the actual Gaussian rows in the product notation. The input
cloud is observed after k completed events and the next order is known. -/
theorem condExp_birth_gaussian_refresh (M : Model d) (n k : ℕ)
    (f : Point d → ℝ) (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    let D := M.toSamplerData
    (runLaw D n)[fun ω => f (birth D n ω (k+1)) |
      MeasurableSpace.comap (ProofPlan.deletionHistory D n k) inferInstance] =ᵐ[runLaw D n]
      fun ω => survivorRefreshMean M (List.replicate M.T (metropolisKernel D 0))
        (live D n ω k) (ω.2 k).1 f := by
  intro D
  filter_upwards [condExp_birth D n k f hf ⟨B,hb⟩] with ω hω
  rw [hω]
  simp only [survivorBirthMean,survivorRefreshMean]
  congr 1
  exact Finset.sum_congr rfl fun j _ =>
    walkTest_eq_refreshProduct_gaussian M _ f hf hb _

end NestedSampling
