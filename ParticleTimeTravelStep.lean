module

public import ParticleTimeTravelSupport

/-! # Following a terminal label through a sequence of epochs

The geometric input is simultaneous over terminal labels. It may be
proved using the actual midpoint ancestor of each label. This file
requires only its location, the starting label, and a local separation
estimate when the epoch is good.
-/

@[expose] public section
noncomputable section
open NestedSampling Set
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {n : ℕ} (ω : Noise M.toSamplerData n)

def TimeTravelPoint (l i : ℕ) (R u G D : ℝ) (a b : Label n) (y : Point d) : Prop :=
  y ∈ timeTravelCut M n ω (l*i) ∧
  ‖y - live M.toSamplerData n ω (l*i) a‖ ≤ D + 2*R ∧
  ‖live M.toSamplerData n ω (l*(i+1)) b - y‖ ≤ D + 2*R ∧
  (0 < G → ∀ x ∈ timeTravelCut M n ω (l*(i+1)), u*G ≤ ‖y-x‖)

/-- A local condition on each pair of populations one epoch apart. -/
def TimeTravelStep (l i : ℕ) (R u G D : ℝ) : Prop :=
  ∀ b : Label n, ∃ a : Label n, ∃ y : Point d, TimeTravelPoint M ω l i R u G D a b y

/-- A witness near the midpoint suffices. The midpoint index can be
any time after or at the starting event. -/
theorem time_travel_step_of_midpoint {l i k : ℕ} {R u G D : ℝ}
    (hk : l*i ≤ k) (hR : 0 ≤ R)
    (h : ∀ b : Label n, ∃ a c : Label n,
      let p := live M.toSamplerData n ω k c
      ‖p - live M.toSamplerData n ω (l*i) a‖ ≤ D ∧
      ‖live M.toSamplerData n ω (l*(i+1)) b - p‖ ≤ D ∧
      (0 < G → ∃ y ∈ timeTravelCut M n ω k, ‖y-p‖ ≤ 2*R ∧
        ∀ x ∈ timeTravelCut M n ω (l*(i+1)), u*G ≤ ‖y-x‖)) :
    TimeTravelStep M ω l i R u G D := by
  intro b
  obtain ⟨a,c,ha,hb,hg⟩ := h b
  let p := live M.toSamplerData n ω k c
  have hp : ∃ y ∈ timeTravelCut M n ω k, ‖y-p‖ ≤ 2*R ∧
      (0 < G → ∀ x ∈ timeTravelCut M n ω (l*(i+1)), u*G ≤ ‖y-x‖) := by
    by_cases ht : 0 < G
    · obtain ⟨y,hy,hd,hu⟩ := hg ht
      exact ⟨y,hy,hd,fun _ => hu⟩
    exact ⟨p,time_travel_mem M n ω k c,by rw [sub_self,norm_zero]; positivity,
      fun h' => (ht h').elim⟩
  obtain ⟨y,hy,hd,hu⟩ := hp
  refine ⟨a,y,time_travel_nested M n ω hk hy,?_,?_,hu⟩
  · exact (norm_sub_le_norm_sub_add_norm_sub y p _).trans
      ((add_le_add hd ha).trans_eq (add_comm _ _))
  · rw [norm_sub_rev] at hd
    exact (norm_sub_le_norm_sub_add_norm_sub _ p y).trans (add_le_add hb hd)

private theorem travel_backtrack {A : Type*} (P : ℕ → A → A → Prop) (m : ℕ)
    (h : ∀ i < m, ∀ b, ∃ a, P i a b) (b : A) :
    ∃ f : ℕ → A, f m = b ∧ ∀ i < m, P i (f i) (f (i+1)) := by
  induction m generalizing b with
  | zero => exact ⟨fun _ => b,rfl,by simp⟩
  | succ m ih =>
    obtain ⟨a,ha⟩ := h m m.lt_succ_self b
    obtain ⟨f,hf,hs⟩ := ih (fun i hi => h i (by omega)) a
    refine ⟨Function.update f (m+1) b, Function.update_self ..,fun i hi => ?_⟩
    rw [Function.update_of_ne hi.ne]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt|rfl
    · rw [Function.update_of_ne (by omega : i+1 ≠ m+1)]
      exact hs i hlt
    · rw [Function.update_self,hf]
      exact ha

/-- The terminal choice is arbitrary, so it may be made after inspecting the row. -/
theorem time_travel_trace {l m : ℕ} {R u : ℝ} {G D : ℕ → ℝ}
    (hs : ∀ i < m, TimeTravelStep M ω l i R u (G i) (D i)) (b : Label n) :
    ∃ (a : ℕ → Label n) (y : ℕ → Point d), a m = b ∧
      ∀ i < m, TimeTravelPoint M ω l i R u (G i) (D i) (a i) (a (i+1)) (y i) := by
  obtain ⟨a,ha,hp⟩ := travel_backtrack
    (fun i j k => ∃ y, TimeTravelPoint M ω l i R u (G i) (D i) j k y) m hs b
  classical
  exact ⟨a,fun i => if hi : i < m then (hp i hi).choose else 0,ha,
    fun i hi => by dsimp only; rw [dite_eq_left hi]; exact (hp i hi).choose_spec⟩

end ParticleReview.Shrinking
