module

public import ParticleTimeFreeDefs
import CutoffDynamics

/-! # Growth of both groups of eligible survivors

Until preparation succeeds the victim lies outside the ball and
likelihood band considered together. After preparation the same
argument applies to exact copies until the cloud ties. Each phase
starts with the tracked label itself.
-/

@[expose] public section
noncomputable section
open Real NestedSampling
open scoped Classical
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {ε : ℝ} (n : ℕ) (i : Label n)
  (ω : Noise M.toSamplerData n)

private def groupLabels (B : Point d → Set (Point d)) (l : ℕ) : Finset (Label n) :=
  Finset.univ.filter fun a => live M.toSamplerData n ω l a ∈ B (live M.toSamplerData n ω l i)

private theorem group_mem {B : Point d → Set (Point d)} {l : ℕ} {a : Label n}
    (h : a ∈ groupLabels M n i ω B l) :
    live M.toSamplerData n ω l a ∈ B (live M.toSamplerData n ω l i) :=
  (Finset.mem_filter.mp h).2

private theorem group_start (B : Point d → Set (Point d)) (h : ∀ x, x ∈ B x) (l : ℕ) :
    1 ≤ (groupLabels M n i ω B l).card :=
  Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,h _⟩⟩

private theorem group_grow (B : Point d → Set (Point d)) (h : ∀ x, x ∈ B x) (l : ℕ)
    (hv : deleted M.toSamplerData n ω (l+1) ∉ B (live M.toSamplerData n ω l i))
    (hb : birth M.toSamplerData n ω (l+1) ∈ B (live M.toSamplerData n ω l i)) :
    (groupLabels M n i ω B l).card + 1 ≤ (groupLabels M n i ω B (l+1)).card := by
  let D := M.toSamplerData
  let X := live D n ω
  let v := victim D (X l) (ω.2 l).1
  change X l v ∉ B (X l i) at hv
  have hi : i ≠ v := by rintro rfl; exact hv (h _)
  have hu (a : Label n) (ha : a ≠ v) : X (l+1) a = X l a := by
    unfold X
    rw [live,Function.update_of_ne ha]
  have hnot : v ∉ groupLabels M n i ω B l := fun ha => hv (Finset.mem_filter.mp ha).2
  rw [← Finset.card_insert_of_notMem hnot]
  apply Finset.card_le_card
  intro a ha
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  change X (l+1) a ∈ B (X (l+1) i)
  rw [hu i hi]
  rcases Finset.mem_insert.mp ha with rfl|ha
  · unfold X
    rw [live, Function.update_self]
    exact hb
  rw [hu a (by rintro rfl; exact hnot ha)]
  exact (Finset.mem_filter.mp ha).2

private theorem free_success (hε : ε ≤ 1/2) (j k : ℕ)
    (hi : wideBest M n i ω (j+k)) (hb : freeBirth M ε n i ω j k) :
    wideBest M n i ω (j+k+1) ∧
    (wideReady M ε n i ω (j+k) → wideReady M ε n i ω (j+k+1)) ∧
    (freeTied M n i ω (j+k) → freeTied M n i ω (j+k+1)) := by
  let l := j+k
  let D := M.toSamplerData
  let X := live D n ω
  let v := victim D (X l) (ω.2 l).1
  let Y a := M.likelihood (X l a)
  let Z a := M.likelihood (X (l+1) a)
  have hupper : M.likelihood (birth D n ω (l+1)) ≤ Y i := by
    unfold freeBirth freeTarget at hb
    dsimp only at hb
    split at hb
    · split at hb
      · exact hb
      · exact hb.2.1
    · split at hb
      · exact Eq.le hb
      · exact (congrArg M.likelihood (show birth D n ω (l+1) = X l i from hb)).le
  have hnew : Z v = M.likelihood (birth D n ω (l+1)) := by
    unfold Z X v
    rw [live, Function.update_self]
    rfl
  have hu (a : Label n) (ha : a ≠ v) : X (l+1) a = X l a := by
    unfold X
    rw [live,Function.update_of_ne ha]
  have hlo (a) : Y v ≤ Z a := by
    by_cases ha : a = v
    · rw [ha,hnew]
      exact likelihood_deleted_le_birth D n ω l
    exact (ProofPlan.victim_min D (X l) (ω.2 l).1 a).trans_eq
      (congrArg M.likelihood (hu a ha)).symm
  have hhi (a) : Z a ≤ Y i := by
    by_cases ha : a = v
    · rw [ha,hnew]
      exact hupper
    exact (congrArg M.likelihood (hu a ha)).le.trans
      ((Finset.le_sup' Y (Finset.mem_univ a)).trans_eq (Eq.symm hi))
  have he : Z i = Y i := by
    by_cases hv : i = v
    · exact le_antisymm (hhi i) (by rw [hv]; exact hlo _)
    exact congrArg M.likelihood (hu i hv)
  refine ⟨le_antisymm (Finset.le_sup' Z (Finset.mem_univ i))
    (Finset.sup'_le _ _ fun a _ => (hhi a).trans_eq he.symm),?_,?_⟩
  · intro hr a
    change ε ≤ holdCDF M (X (l+1) i) (Z a)
    by_cases hv : i = v
    · refine (hε.trans (holdCDF_half M _)).trans (holdCDF_mono M _ ?_)
      change Z i ≤ Z a
      rw [he,hv]
      exact hlo a
    rw [hu i hv]
    exact (hr v).trans (holdCDF_mono M _ (hlo a))
  · intro ht a
    exact (le_antisymm (hhi a) ((ht v).symm.le.trans (hlo a))).trans he.symm

private theorem zone_self (hε : ε ≤ 1/2) (x : Point d) : x ∈ freeZone M ε x :=
  ⟨by simp,le_rfl,hε.trans (holdCDF_half M x)⟩

private theorem zone_out (l : ℕ) (hr : ¬wideReady M ε n i ω l) :
    deleted M.toSamplerData n ω (l+1) ∉ freeZone M ε (live M.toSamplerData n ω l i) :=
  fun h => hr (fun a => h.2.2.trans (holdCDF_mono M _
    (ProofPlan.victim_min M.toSamplerData _ (ω.2 l).1 a)))

private theorem copy_out (l : ℕ) (hi : wideBest M n i ω l) (ht : ¬freeTied M n i ω l) :
    deleted M.toSamplerData n ω (l+1) ∉ ({live M.toSamplerData n ω l i} : Set (Point d)) := by
  intro he
  apply ht
  intro a
  let X := live M.toSamplerData n ω l
  have h : X (victim M.toSamplerData X (ω.2 l).1) = X i := he
  exact le_antisymm ((Finset.le_sup' (fun a => M.likelihood (X a)) (Finset.mem_univ a)).trans_eq
    (Eq.symm hi)) ((congrArg M.likelihood h.symm).le.trans
      (ProofPlan.victim_min M.toSamplerData X (ω.2 l).1 a))

private theorem free_progress (hε : ε ≤ 1/2) (j k : ℕ) (hi : wideBest M n i ω j)
    (hb : ∀ t < k, freeBirth M ε n i ω j t) :
    wideBest M n i ω (j+k) ∧
    (wideReady M ε n i ω (j+k) ∨
      k+1 ≤ (groupLabels M n i ω (freeZone M ε) (j+k)).card) ∧
    (freeTied M n i ω (j+k) ∨
      k-(n+2)+1 ≤ (groupLabels M n i ω (fun x => {x}) (j+k)).card) := by
  have hcopy (x : Point d) : x ∈ ({x} : Set (Point d)) := rfl
  induction k with
  | zero =>
    exact ⟨hi,Or.inr (group_start M n i ω _ (zone_self M hε) j),
      Or.inr (by simpa using group_start M n i ω _ hcopy j)⟩
  | succ k ih =>
    obtain ⟨hi',hr,ht⟩ := ih (fun t h => hb t (Nat.lt_succ_of_lt h))
    have h := hb k k.lt_succ_self
    obtain ⟨hi'',hr',ht'⟩ := free_success M n i ω hε j k hi' h
    refine ⟨hi'',?_,?_⟩
    · rcases hr with hr|hr
      · exact Or.inl (hr' hr)
      by_cases hx : wideReady M ε n i ω (j+k)
      · exact Or.inl (hr' hx)
      have hu : (groupLabels M n i ω (freeZone M ε) (j+k)).card ≤ n+2 := by
        simpa [Label] using (groupLabels M n i ω (freeZone M ε) (j+k)).card_le_univ
      have hk : k < n+2 := by omega
      apply Or.inr
      refine (Nat.succ_le_succ hr).trans
        (group_grow M n i ω _ (zone_self M hε) _ (zone_out M n i ω _ hx) ?_)
      simpa only [freeBirth,freeTarget,ite_eq_left hk,ite_eq_right hx] using h
    · by_cases hk : k < n+2
      · right
        rw [Nat.sub_eq_zero_of_le (show k+1 ≤ n+2 from hk)]
        exact group_start M n i ω _ hcopy _
      rcases ht with ht|ht
      · exact Or.inl (ht' ht)
      by_cases hx : freeTied M n i ω (j+k)
      · exact Or.inl (ht' hx)
      apply Or.inr
      rw [show k+1-(n+2)+1 = k-(n+2)+1+1 by omega]
      refine (Nat.succ_le_succ ht).trans
        (group_grow M n i ω _ hcopy _ (copy_out M n i ω _ hi' hx) ?_)
      simpa only [freeBirth,freeTarget,ite_eq_right hk,ite_eq_right hx] using h

/-- The tracked label stays highest through all phases. Each phase
completes within one population of successful births. -/
theorem free_path (hε : ε ≤ 1/2) (n : ℕ) (i : Label n) (ω : Noise M.toSamplerData n)
    (j k : ℕ) (hi : wideBest M n i ω j) (hb : ∀ t < k, freeBirth M ε n i ω j t) :
    wideBest M n i ω (j+k) ∧ (n+2 ≤ k → wideReady M ε n i ω (j+k)) ∧
      (n+2+(n+2) ≤ k → freeTied M n i ω (j+k)) := by
  obtain ⟨h,hr,ht⟩ := free_progress M n i ω hε j k hi hb
  have hu (B : Point d → Set (Point d)) : (groupLabels M n i ω B (j+k)).card ≤ n+2 := by
    simpa [Label] using (groupLabels M n i ω B (j+k)).card_le_univ
  refine ⟨h,fun hk => hr.resolve_right ?_,fun hk => ht.resolve_right ?_⟩
  · exact (not_le_of_gt (lt_of_le_of_lt (hu _) (Nat.lt_succ_of_le hk)))
  · exact (not_le_of_gt (lt_of_le_of_lt (hu _) (by omega)))

private theorem group_survivors (l : ℕ) (B : Point d → Set (Point d)) (P : Label n → Prop)
    (hp : ∀ a ∈ groupLabels M n i ω B l, P a)
    (hv : deleted M.toSamplerData n ω (l+1) ∉ B (live M.toSamplerData n ω l i)) :
    let v := victim M.toSamplerData (live M.toSamplerData n ω l) (ω.2 l).1
    (groupLabels M n i ω B l).card ≤
      (Finset.univ.filter fun a : Fin (n+1) => P (v.succAbove a)).card := by
  intro v
  let G := Finset.univ.filter fun a : Fin (n+1) => P (v.succAbove a)
  refine le_trans (b := (G.image v.succAbove).card) (Finset.card_le_card ?_)
    Finset.card_image_le
  intro a ha
  have hne : a ≠ v := by
    rintro rfl
    exact hv (Finset.mem_filter.mp ha).2
  obtain ⟨b,hb⟩ := Fin.exists_succAbove_eq hne
  exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb.symm ▸ hp a ha⟩,hb⟩

/-- At least half as many eligible survivors as the phase step number.
When the phase has already succeeded, all survivors are eligible. -/
theorem free_path_eligible (hε : ε ≤ 1/2) (n : ℕ) (i : Label n) (ω : Noise M.toSamplerData n)
    (j k : ℕ) (hi : wideBest M n i ω j) (hb : ∀ t < k, freeBirth M ε n i ω j t)
    (hk : k < n+2+(n+2)) :
    let v := victim M.toSamplerData (live M.toSamplerData n ω (j+k)) (ω.2 (j+k)).1
    (if k < n+2 then k else k-(n+2)) + 1 ≤ 2 *
      (Finset.univ.filter fun a : Fin (n+1) =>
        freeEligible M ε n i ω (j+k) k (v.succAbove a)).card := by
  intro v
  obtain ⟨h,hr,ht⟩ := free_progress M n i ω hε j k hi hb
  let P := freeEligible M ε n i ω (j+k) k
  have hall (hp : ∀ a, P a) :
      (Finset.univ.filter fun a : Fin (n+1) => P (v.succAbove a)).card = n+1 := by
    simp [hp]
  split
  · rename_i hs
    by_cases hx : wideReady M ε n i ω (j+k)
    · rw [hall (fun a => by simp [P,freeEligible,hs,hx])]
      omega
    have hs' : ∀ a ∈ groupLabels M n i ω (freeZone M ε) (j+k), P a := by
      intro a ha
      simp only [P,freeEligible,ite_eq_left hs]
      exact Or.inr (group_mem M n i ω ha)
    exact ((hr.resolve_left hx).trans (group_survivors M n i ω (j+k) _ P hs'
      (zone_out M n i ω _ hx))).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))
  · rename_i hs
    by_cases hx : freeTied M n i ω (j+k)
    · rw [hall (fun a => by simp [P,freeEligible,hs,hx])]
      omega
    have hs' : ∀ a ∈ groupLabels M n i ω (fun x => {x}) (j+k), P a := by
      intro a ha
      simp only [P,freeEligible,ite_eq_right hs]
      exact Or.inr (group_mem M n i ω ha)
    exact ((ht.resolve_left hx).trans (group_survivors M n i ω (j+k) _ P hs'
      (copy_out M n i ω _ h hx))).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))

/-- The second phase and the tied tail each give births at the
highest likelihood, so their deletion weights force the strict hit. -/
theorem free_stop_path (hε : ε ≤ 1/2) (n : ℕ) (i : Label n) (ω : Noise M.toSamplerData n)
    (j m : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (hm : exp (-(m:ℝ) / population n) < δ/(1+δ)) (hi : wideBest M n i ω j)
    (hb : ∀ k < n+2+(n+2)+m, freeBirth M ε n i ω j k) :
    stopIndex M.toSamplerData n ω δ ≤ j + (n+2+(n+2)+m) := by
  rw [← Nat.add_assoc,← Nat.add_assoc]
  apply time_hold_path M n (j+(n+2)) m ω hδ hm
  intro k hk
  rw [Nat.add_assoc j (n+2) k]
  have hk' : n+2+k < n+2+(n+2)+m := by omega
  have hh := (free_path M hε n i ω j (n+2+k) hi (fun t ht => hb t (ht.trans hk'))).1
  have hu := hb (n+2+k) hk'
  unfold freeBirth freeTarget at hu
  dsimp only at hu
  rw [ite_eq_right (by omega : ¬ n+2+k < n+2)] at hu
  split at hu
  · exact Eq.trans hu hh
  · exact (congrArg M.likelihood (show birth M.toSamplerData n ω (j+(n+2+k)+1) =
      live M.toSamplerData n ω (j+(n+2+k)) i from hu)).trans hh

end ParticleReview.Shrinking
