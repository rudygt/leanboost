module

public import Mathlib.Topology.UnitInterval

import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Discrete Crooked Walks and Crooked Interval Maps

This module develops the discrete crooked walk construction on `ℕ` and piecewise-linear
`ε`-crooked maps on the unit interval `unitInterval = [0, 1]`, which form the combinatorial
and metric building blocks for Henderson–Bing–Lewis crooked interval surjections and inverse-limit
constructions of the pseudo-arc.

## Main declarations

- `TopologicalSpace.crookedWalk`, `TopologicalSpace.crookedWalk_palindrome`,
  `TopologicalSpace.IsCrookedWalk`, `TopologicalSpace.discrete_ivt`,
  `TopologicalSpace.crookedWalk_isCrooked`:
  the inductive discrete crooked walk on `ℕ`, palindrome symmetry, discrete intermediate value
  lemma, and `1`-crookedness theorem.
- `Metric.IsCrooked`, `Metric.IsCrooked.mono`, `Metric.IsCrooked.comp_of_uniform`,
  `Metric.exists_delta_isCrooked_comp`: `ε`-crooked maps on `unitInterval` (`|f c - f b| < ε`,
  `|f d - f a| < ε`) and uniform-continuity composition stability.
- `Metric.plInterp`, `Metric.plWalkMap`, `Metric.crookedMap`, `Metric.exists_crookedMap`:
  piecewise-linear hat-sum interpolation of discrete walks, explicit crooked surjections
  fixing `0` and `1`, and arbitrarily small `ε`-crooked interval surjections.
- `Metric.isCrooked_id_two`, `Metric.not_isCrooked_id_one_half`,
  `Metric.not_isCrooked_id_one_third`, `Metric.not_isCrooked_id_of_le_half`:
  crookedness witnesses and threshold sharpness for the identity map on `unitInterval`.
-/

@[expose] public section

namespace TopologicalSpace

section DiscreteCrookedWalk

/-- The inductive discrete crooked walk on `ℕ`, mapping `n` to a finite walk from `0` to `n`
taking values in `{0, …, n}` with unit steps and `(3, 1)`-crookedness. -/
def crookedWalk : ℕ → List ℕ
  | 0 => [0]
  | 1 => [0, 1]
  | 2 => [0, 1, 2]
  | n + 3 =>
    crookedWalk (n + 2) ++
      (crookedWalk (n + 1)).reverse.map (· + 1) ++
      (crookedWalk (n + 2)).map (· + 1)

@[simp]
lemma crookedWalk_zero : crookedWalk 0 = [0] := rfl

@[simp]
lemma crookedWalk_one : crookedWalk 1 = [0, 1] := rfl

@[simp]
lemma crookedWalk_two : crookedWalk 2 = [0, 1, 2] := rfl

lemma crookedWalk_succ_three (n : ℕ) :
    crookedWalk (n + 3) =
      crookedWalk (n + 2) ++
        (crookedWalk (n + 1)).reverse.map (· + 1) ++
        (crookedWalk (n + 2)).map (· + 1) := rfl

/-- Every discrete crooked walk `crookedWalk n` is nonempty. -/
lemma crookedWalk_nonempty : ∀ n : ℕ, crookedWalk n ≠ []
  | 0 => by simp
  | 1 => by simp
  | 2 => by simp
  | n + 3 => by
    rw [crookedWalk_succ_three]
    simp [crookedWalk_nonempty (n + 2)]

/-- Every discrete crooked walk has length at least `1`. -/
lemma one_le_length_crookedWalk (n : ℕ) : 1 ≤ (crookedWalk n).length :=
  Nat.succ_le_of_lt (List.length_pos_of_ne_nil (crookedWalk_nonempty n))

/-- For `1 ≤ n`, `crookedWalk n` has length at least `2`. -/
lemma two_le_length_crookedWalk : ∀ {n : ℕ}, 1 ≤ n → 2 ≤ (crookedWalk n).length
  | 0, hn => by omega
  | 1, _ => by simp
  | 2, _ => by simp
  | n + 3, _ => by
    rw [crookedWalk_succ_three]
    have h1 := one_le_length_crookedWalk (n + 2)
    have h2 := one_le_length_crookedWalk (n + 1)
    simp only [List.length_append, List.length_map, List.length_reverse]
    omega

private lemma head_append_left {α : Type*} {l₁ l₂ : List α} (h₁ : l₁ ≠ []) :
    (l₁ ++ l₂).head (List.append_ne_nil_of_left_ne_nil h₁ l₂) = l₁.head h₁ := by
  cases l₁ with
  | nil => exact absurd rfl h₁
  | cons a t => rfl

private lemma getLast_append_right {α : Type*} {l₁ l₂ : List α} (h₂ : l₂ ≠ []) :
    (l₁ ++ l₂).getLast (List.append_ne_nil_of_right_ne_nil l₁ h₂) = l₂.getLast h₂ := by
  induction l₁ with
  | nil => rfl
  | cons a t ih =>
    simpa only [List.cons_append, List.getLast_cons (List.append_ne_nil_of_right_ne_nil t h₂)]
      using ih

private lemma natAbs_sub_comm (a b : ℤ) : Int.natAbs (a - b) = Int.natAbs (b - a) := by
  rw [← Int.natAbs_neg, neg_sub]

/-- Every discrete crooked walk starts at `0`. -/
lemma crookedWalk_head : ∀ n : ℕ, (crookedWalk n).head (crookedWalk_nonempty n) = 0
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => by
    have hne : crookedWalk (n + 2) ++ (crookedWalk (n + 1)).reverse.map (· + 1) ≠ [] :=
      List.append_ne_nil_of_left_ne_nil (crookedWalk_nonempty (n + 2)) _
    have h1 := head_append_left (l₁ := crookedWalk (n + 2) ++
      (crookedWalk (n + 1)).reverse.map (· + 1))
      (l₂ := (crookedWalk (n + 2)).map (· + 1)) hne
    have h2 := head_append_left (l₁ := crookedWalk (n + 2))
      (l₂ := (crookedWalk (n + 1)).reverse.map (· + 1)) (crookedWalk_nonempty (n + 2))
    simpa only [crookedWalk_succ_three, h1, h2] using crookedWalk_head (n + 2)

/-- The index-`0` entry of `crookedWalk n` is `0`. -/
lemma crookedWalk_getElem_zero (n : ℕ) :
    (crookedWalk n)[0]'(one_le_length_crookedWalk n) = 0 := by
  rw [← List.head_eq_getElem_zero (crookedWalk_nonempty n), crookedWalk_head n]

/-- Every discrete crooked walk `crookedWalk n` ends at `n`. -/
lemma crookedWalk_getLast : ∀ n : ℕ, (crookedWalk n).getLast (crookedWalk_nonempty n) = n
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => by
    have hne : ((crookedWalk (n + 2)).map (· + 1)) ≠ [] := by
      simp [List.map_eq_nil_iff, crookedWalk_nonempty (n + 2)]
    simp only [crookedWalk_succ_three]
    rw [getLast_append_right hne, List.getLast_map, crookedWalk_getLast (n + 2)]

/-- The final entry of `crookedWalk n` equals `n`. -/
lemma crookedWalk_getElem_last (n : ℕ) :
    (crookedWalk n)[(crookedWalk n).length - 1]'
      (Nat.sub_lt (one_le_length_crookedWalk n) Nat.one_pos) = n := by
  rw [← List.getLast_eq_getElem (crookedWalk_nonempty n), crookedWalk_getLast n]

/-- Every entry of `crookedWalk n` is bounded above by `n`. -/
lemma crookedWalk_mem_le : ∀ n : ℕ, ∀ x ∈ crookedWalk n, x ≤ n
  | 0, x, hx => by simp_all
  | 1, x, hx => by simp_all; omega
  | 2, x, hx => by simp_all; omega
  | n + 3, x, hx => by
    rw [crookedWalk_succ_three] at hx
    simp only [List.mem_append, List.mem_map, List.mem_reverse] at hx
    rcases hx with (hx | ⟨y, hy, rfl⟩) | ⟨y, hy, rfl⟩
    · exact (crookedWalk_mem_le (n + 2) x hx).trans (by omega)
    · have := crookedWalk_mem_le (n + 1) y hy
      omega
    · have := crookedWalk_mem_le (n + 2) y hy
      omega

/-- List-level palindrome symmetry: `(crookedWalk n).reverse.map (n - ·) = crookedWalk n`. -/
lemma crookedWalk_palindrome_list : ∀ n : ℕ, (crookedWalk n).reverse.map (n - ·) = crookedWalk n
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | n + 3 => by
    have ih1 := crookedWalk_palindrome_list (n + 1)
    have ih2 := crookedWalk_palindrome_list (n + 2)
    have ih1_rev : (crookedWalk (n + 1)).map (n + 1 - ·) = (crookedWalk (n + 1)).reverse := by
      have h := congrArg List.reverse ih1
      simpa only [List.map_reverse, List.reverse_reverse] using h
    have hA : (crookedWalk (n + 2)).reverse.map (n + 3 - ·) =
        (crookedWalk (n + 2)).map (· + 1) := by
      have hsub : (crookedWalk (n + 2)).reverse.map (n + 3 - ·) =
          ((crookedWalk (n + 2)).reverse.map (n + 2 - ·)).map (· + 1) := by
        simp only [List.map_map, Function.comp_def]
        refine List.map_congr_left fun x hx => ?_
        have := crookedWalk_mem_le (n + 2) x (List.mem_reverse.mp hx); omega
      rw [hsub, ih2]
    have hB : ((crookedWalk (n + 1)).reverse.map (· + 1)).reverse.map (n + 3 - ·) =
        (crookedWalk (n + 1)).reverse.map (· + 1) := by
      have hsub : ((crookedWalk (n + 1)).reverse.map (· + 1)).reverse.map (n + 3 - ·) =
          ((crookedWalk (n + 1)).map (n + 1 - ·)).map (· + 1) := by
        simp only [← List.map_reverse, List.reverse_reverse, List.map_map, Function.comp_def]
        refine List.map_congr_left fun x hx => ?_
        have := crookedWalk_mem_le (n + 1) x hx; omega
      rw [hsub, ih1_rev]
    have hC : ((crookedWalk (n + 2)).map (· + 1)).reverse.map (n + 3 - ·) =
        crookedWalk (n + 2) := by
      have hsub : ((crookedWalk (n + 2)).map (· + 1)).reverse.map (n + 3 - ·) =
          (crookedWalk (n + 2)).reverse.map (n + 2 - ·) := by
        simp only [← List.map_reverse, List.map_map, Function.comp_def]
        exact List.map_congr_left fun x _ => by omega
      rw [hsub, ih2]
    rw [crookedWalk_succ_three]
    simp only [List.reverse_append, List.map_append, List.append_assoc, hA, hB, hC]

/-- Palindrome symmetry of `crookedWalk n`: `n - (crookedWalk n)[L - k] = (crookedWalk n)[k]`. -/
lemma crookedWalk_palindrome (n : ℕ) {k : ℕ} (hk : k < (crookedWalk n).length) :
    n - (crookedWalk n)[(crookedWalk n).length - 1 - k]'(by omega) = (crookedWalk n)[k]'hk := by
  have hk' : k < ((crookedWalk n).reverse.map (n - ·)).length := by
    simpa [List.length_map, List.length_reverse] using hk
  have h := congrArg (fun l : List ℕ => l[k]?.getD 0) (crookedWalk_palindrome_list n)
  rw [List.getElem?_eq_getElem hk', Option.getD_some, List.getElem?_eq_getElem hk,
    Option.getD_some, List.getElem_map, List.getElem_reverse] at h
  exact h

private lemma step_le_one_reverse {w : List ℕ}
    (hw : ∀ ⦃k : ℕ⦄ (hk : k + 1 < w.length),
      Int.natAbs ((w[k]'(by omega) : ℤ) - (w[k + 1]'hk : ℤ)) ≤ 1) :
    ∀ ⦃k : ℕ⦄ (hk : k + 1 < w.reverse.length),
      Int.natAbs ((w.reverse[k]'(by omega) : ℤ) - (w.reverse[k + 1]'hk : ℤ)) ≤ 1 := by
  intro k hk
  have hlen : k + 1 < w.length := by simpa only [List.length_reverse] using hk
  rw [List.getElem_reverse (by omega), List.getElem_reverse (by omega)]
  have hsub : w.length - 1 - k = (w.length - 1 - (k + 1)) + 1 := by omega
  have h := hw (k := w.length - 1 - (k + 1)) (by omega)
  rw [natAbs_sub_comm] at h
  simpa only [hsub] using h

private lemma step_le_one_map_succ {w : List ℕ}
    (hw : ∀ ⦃k : ℕ⦄ (hk : k + 1 < w.length),
      Int.natAbs ((w[k]'(by omega) : ℤ) - (w[k + 1]'hk : ℤ)) ≤ 1) :
    ∀ ⦃k : ℕ⦄ (hk : k + 1 < (w.map (· + 1)).length),
      Int.natAbs ((Nat.cast ((w.map (· + 1))[k]'(by omega)) : ℤ) -
        (Nat.cast ((w.map (· + 1))[k + 1]'hk) : ℤ)) ≤ 1 := by
  intro k hk
  have hlen : k + 1 < w.length := by simpa only [List.length_map] using hk
  rw [List.getElem_map, List.getElem_map]
  push_cast
  have h := hw hlen
  have hdiff : ((w[k]'(by omega) : ℤ) + 1) - ((w[k + 1]'hlen : ℤ) + 1) =
      (w[k]'(by omega) : ℤ) - (w[k + 1]'hlen : ℤ) := by ring
  rwa [hdiff]

private lemma step_le_one_append {w₁ w₂ : List ℕ} (h₁ne : w₁ ≠ []) (h₂ne : w₂ ≠ [])
    (h₁ : ∀ ⦃k : ℕ⦄ (hk : k + 1 < w₁.length),
      Int.natAbs ((w₁[k]'(by omega) : ℤ) - (w₁[k + 1]'hk : ℤ)) ≤ 1)
    (h₂ : ∀ ⦃k : ℕ⦄ (hk : k + 1 < w₂.length),
      Int.natAbs ((w₂[k]'(by omega) : ℤ) - (w₂[k + 1]'hk : ℤ)) ≤ 1)
    (hseam : Int.natAbs ((w₁.getLast h₁ne : ℤ) - w₂.head h₂ne) ≤ 1) :
    ∀ ⦃k : ℕ⦄ (hk : k + 1 < (w₁ ++ w₂).length),
      Int.natAbs (((w₁ ++ w₂)[k]'(by omega) : ℤ) - ((w₁ ++ w₂)[k + 1]'hk : ℤ)) ≤ 1 := by
  intro k hk
  have hlen : k + 1 < w₁.length + w₂.length := by simpa only [List.length_append] using hk
  by_cases hk1 : k + 1 < w₁.length
  · rw [List.getElem_append_left (by omega), List.getElem_append_left hk1]
    exact h₁ hk1
  · by_cases hk2 : k < w₁.length
    · have hkeq : k = w₁.length - 1 := by omega
      rw [List.getElem_append_left hk2, List.getElem_append_right (by omega)]
      have hzero : k + 1 - w₁.length = 0 := by omega
      have hlast : w₁[k]'hk2 = w₁.getLast h₁ne := by
        simp only [hkeq, List.getLast_eq_getElem h₁ne]
      have hhead : w₂[k + 1 - w₁.length]'(by omega) = w₂.head h₂ne := by
        simp only [hzero, List.head_eq_getElem_zero h₂ne]
      rw [hlast, hhead]
      exact hseam
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      have hidx : k + 1 - w₁.length = (k - w₁.length) + 1 := by omega
      have h := h₂ (k := k - w₁.length) (by omega)
      simpa only [hidx] using h

private lemma getElem_of_eq {l₁ l₂ : List ℕ} (heq : l₁ = l₂) {k : ℕ} (hk : k < l₁.length) :
    l₁[k]'hk = l₂[k]'(heq ▸ hk) := by
  subst heq; rfl

/-- Consecutive entries of `crookedWalk n` differ by at most `1`. -/
lemma crookedWalk_step_le_one : ∀ (n : ℕ) ⦃k : ℕ⦄ (hk : k + 1 < (crookedWalk n).length),
    Int.natAbs (((crookedWalk n)[k]'(by omega) : ℤ) - ((crookedWalk n)[k + 1]'hk : ℤ)) ≤ 1
  | 0, k, hk => by simp at hk
  | 1, k, hk => by
    simp only [crookedWalk_one, List.length_cons, List.length_nil] at hk
    have hk0 : k = 0 := by omega
    simp [hk0]
  | 2, k, hk => by
    simp only [crookedWalk_two, List.length_cons, List.length_nil] at hk
    rcases k with _ | _ | k
    · simp only [crookedWalk_two, List.getElem_cons_zero, List.getElem_cons_succ]; decide
    · simp only [crookedWalk_two, List.getElem_cons_succ, List.getElem_cons_zero]; decide
    · omega
  | n + 3, k, hk => by
    have heq := crookedWalk_succ_three n
    set A := crookedWalk (n + 2)
    set B := (crookedWalk (n + 1)).reverse.map (· + 1)
    set C := (crookedWalk (n + 2)).map (· + 1)
    have hAne : A ≠ [] := crookedWalk_nonempty (n + 2)
    have hBne : B ≠ [] := by
      simp [B, List.map_eq_nil_iff, crookedWalk_nonempty (n + 1)]
    have hCne : C ≠ [] := by
      simp [C, List.map_eq_nil_iff, crookedWalk_nonempty (n + 2)]
    have hA : ∀ ⦃j : ℕ⦄ (hj : j + 1 < A.length),
        Int.natAbs ((A[j]'(by omega) : ℤ) - (A[j + 1]'hj : ℤ)) ≤ 1 :=
      crookedWalk_step_le_one (n + 2)
    have hB : ∀ ⦃j : ℕ⦄ (hj : j + 1 < B.length),
        Int.natAbs ((B[j]'(by omega) : ℤ) - (B[j + 1]'hj : ℤ)) ≤ 1 :=
      step_le_one_map_succ (step_le_one_reverse (crookedWalk_step_le_one (n + 1)))
    have hC : ∀ ⦃j : ℕ⦄ (hj : j + 1 < C.length),
        Int.natAbs ((C[j]'(by omega) : ℤ) - (C[j + 1]'hj : ℤ)) ≤ 1 :=
      step_le_one_map_succ (crookedWalk_step_le_one (n + 2))
    have hAlast : A.getLast hAne = n + 2 := crookedWalk_getLast (n + 2)
    have hBhead : B.head hBne = n + 2 := by
      simp only [B, List.head_map, List.head_reverse]
      rw [crookedWalk_getLast (n + 1)]
    have hBlast : B.getLast hBne = 1 := by
      simp only [B, List.getLast_map, List.getLast_reverse]
      rw [crookedWalk_head (n + 1)]
    have hChead : C.head hCne = 1 := by
      simp only [C, List.head_map]
      rw [crookedWalk_head (n + 2)]
    have hseamAB : Int.natAbs ((A.getLast hAne : ℤ) - B.head hBne) ≤ 1 := by
      rw [hAlast, hBhead, sub_self]; decide
    have hAB := step_le_one_append hAne hBne hA hB hseamAB
    have hABne : A ++ B ≠ [] := List.append_ne_nil_of_left_ne_nil hAne B
    have hseamABC : Int.natAbs (((A ++ B).getLast hABne : ℤ) - C.head hCne) ≤ 1 := by
      rw [getLast_append_right hBne, hBlast, hChead, sub_self]; decide
    have hk' : k + 1 < (A ++ B ++ C).length := heq ▸ hk
    rw [getElem_of_eq heq (by omega), getElem_of_eq heq hk]
    exact step_le_one_append hABne hCne hAB hC hseamABC hk'

/-- Discrete Intermediate Value Lemma: a function `f : ℕ → ℤ` whose consecutive steps have
absolute difference at most `1` attains every integer value `v` between `f i` and `f j` at some
index `m` with `i ≤ m ≤ j`. -/
theorem discrete_ivt (f : ℕ → ℤ) (hf : ∀ k, Int.natAbs (f (k + 1) - f k) ≤ 1)
    {i j : ℕ} (hij : i ≤ j) {v : ℤ}
    (hv : (f i ≤ v ∧ v ≤ f j) ∨ (f j ≤ v ∧ v ≤ f i)) :
    ∃ m, i ≤ m ∧ m ≤ j ∧ f m = v := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij
  subst hd
  induction d with
  | zero =>
    simp only [add_zero] at hv ⊢
    refine ⟨i, le_rfl, le_rfl, ?_⟩
    omega
  | succ d ih =>
    have hstep := hf (i + d)
    have hdiff : -1 ≤ f (i + d + 1) - f (i + d) ∧ f (i + d + 1) - f (i + d) ≤ 1 := by omega
    rw [← add_assoc] at hv ⊢
    rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hv' : v ≤ f (i + d)
      · obtain ⟨m, hm1, hm2, hmv⟩ := ih (Nat.le_add_right i d) (Or.inl ⟨h1, hv'⟩)
        exact ⟨m, hm1, hm2.trans (Nat.le_succ _), hmv⟩
      · refine ⟨i + d + 1, Nat.le_add_right i (d + 1), by omega, ?_⟩
        omega
    · by_cases hv' : f (i + d) ≤ v
      · obtain ⟨m, hm1, hm2, hmv⟩ := ih (Nat.le_add_right i d) (Or.inr ⟨hv', h2⟩)
        exact ⟨m, hm1, hm2.trans (Nat.le_succ _), hmv⟩
      · refine ⟨i + d + 1, Nat.le_add_right i (d + 1), by omega, ?_⟩
        omega

private lemma list_discrete_ivt {w : List ℕ} (hw : w ≠ [])
    (hstep : ∀ ⦃k : ℕ⦄ (hk : k + 1 < w.length),
      Int.natAbs ((w[k]'(by omega) : ℤ) - (w[k + 1]'hk : ℤ)) ≤ 1)
    {i j : ℕ} (hij : i ≤ j) (hj : j < w.length) {v : ℕ}
    (hv : (w[i]'(by omega) ≤ v ∧ v ≤ w[j]'hj) ∨ (w[j]'hj ≤ v ∧ v ≤ w[i]'(by omega))) :
    ∃ m, ∃ hm : m < w.length, i ≤ m ∧ m ≤ j ∧ w[m]'hm = v := by
  let f : ℕ → ℤ := fun k => if hk : k < w.length then (w[k]'hk : ℤ) else (w.getLast hw : ℤ)
  have hf : ∀ k, Int.natAbs (f (k + 1) - f k) ≤ 1 := by
    intro k
    dsimp only [f]
    split_ifs with hk1 hk hk
    · have hs := hstep hk1; rwa [natAbs_sub_comm]
    · omega
    · have hkeq : k = w.length - 1 := by omega
      have hlast : w[k]'hk = w.getLast hw := by simp only [hkeq, List.getLast_eq_getElem hw]
      rw [hlast, sub_self]; decide
    · rw [sub_self]; decide
  have hi : i < w.length := by omega
  have hfv : (f i ≤ v ∧ (v : ℤ) ≤ f j) ∨ (f j ≤ v ∧ (v : ℤ) ≤ f i) := by
    dsimp only [f]
    split_ifs
    omega
  obtain ⟨m, hm1, hm2, hmv⟩ := discrete_ivt f hf hij hfv
  have hm : m < w.length := by omega
  dsimp only [f] at hmv
  split_ifs at hmv
  exact ⟨m, hm, hm1, hm2, by omega⟩

private def IsCrookedWalk3 (w : List ℕ) : Prop :=
  ∀ ⦃i j : Fin w.length⦄, i ≤ j →
    3 ≤ Int.natAbs ((w[i] : ℤ) - (w[j] : ℤ)) →
    ∃ r s : Fin w.length, i ≤ r ∧ r ≤ s ∧ s ≤ j ∧
      Int.natAbs ((w[r] : ℤ) - (w[j] : ℤ)) ≤ 1 ∧
      Int.natAbs ((w[s] : ℤ) - (w[i] : ℤ)) ≤ 1

private lemma isCrookedWalk3_reverse {w : List ℕ} (hw : IsCrookedWalk3 w) :
    IsCrookedWalk3 w.reverse := by
  intro i j hij h3
  have hi_rev : i.1 < w.length := by simpa only [List.length_reverse] using i.isLt
  have hj_rev : j.1 < w.length := by simpa only [List.length_reverse] using j.isLt
  have hi_lt : w.length - 1 - j.1 < w.length := by omega
  have hj_lt : w.length - 1 - i.1 < w.length := by omega
  let i' : Fin w.length := ⟨w.length - 1 - j.1, hi_lt⟩
  let j' : Fin w.length := ⟨w.length - 1 - i.1, hj_lt⟩
  have hij' : i' ≤ j' := by change i'.1 ≤ j'.1; exact Nat.sub_le_sub_left hij _
  have hwi : w.reverse[i] = w[j'] := by
    simp only [Fin.getElem_fin, j']
    rw [List.getElem_reverse]
  have hwj : w.reverse[j] = w[i'] := by
    simp only [Fin.getElem_fin, i']
    rw [List.getElem_reverse]
  rw [hwi, hwj, natAbs_sub_comm] at h3
  obtain ⟨r, s, hir, hrs, hsj, hr, hs⟩ := hw hij' h3
  have hr_rev : w.length - 1 - s.1 < w.reverse.length := by rw [List.length_reverse]; omega
  have hs_rev : w.length - 1 - r.1 < w.reverse.length := by rw [List.length_reverse]; omega
  let r' : Fin w.reverse.length := ⟨w.length - 1 - s.1, hr_rev⟩
  let s' : Fin w.reverse.length := ⟨w.length - 1 - r.1, hs_rev⟩
  refine ⟨r', s', ?_, ?_, ?_, ?_, ?_⟩
  · change i.1 ≤ w.length - 1 - s.1
    have hs1 := s.isLt
    change s.1 ≤ j'.1 at hsj
    dsimp only [j'] at hsj
    omega
  · change w.length - 1 - s.1 ≤ w.length - 1 - r.1
    exact Nat.sub_le_sub_left hrs _
  · change w.length - 1 - r.1 ≤ j.1
    have hr1 := r.isLt
    change i'.1 ≤ r.1 at hir
    dsimp only [i'] at hir
    omega
  · rw [hwj]
    have hwr : w.reverse[r'] = w[s] := by
      simp only [Fin.getElem_fin, r']
      rw [List.getElem_reverse]
      have : w.length - 1 - (w.length - 1 - s.1) = s.1 := by have := s.isLt; omega
      simp only [this]
    rw [hwr]; exact hs
  · rw [hwi]
    have hws : w.reverse[s'] = w[r] := by
      simp only [Fin.getElem_fin, s']
      rw [List.getElem_reverse]
      have : w.length - 1 - (w.length - 1 - r.1) = r.1 := by have := r.isLt; omega
      simp only [this]
    rw [hws]; exact hr

private lemma isCrookedWalk3_map_add {w : List ℕ} (hw : IsCrookedWalk3 w) (c : ℕ) :
    IsCrookedWalk3 (w.map (· + c)) := by
  intro i j hij h3
  let i' : Fin w.length := ⟨i.1, by simpa [List.length_map] using i.isLt⟩
  let j' : Fin w.length := ⟨j.1, by simpa [List.length_map] using j.isLt⟩
  have hmap_i : (w.map (· + c))[i] = w[i'] + c := by simp [Fin.getElem_fin, i']
  have hmap_j : (w.map (· + c))[j] = w[j'] + c := by simp [Fin.getElem_fin, j']
  rw [hmap_i, hmap_j] at h3
  have h3' : 3 ≤ Int.natAbs ((w[i'] : ℤ) - (w[j'] : ℤ)) := by
    have : ((w[i'] + c : ℕ) : ℤ) - ((w[j'] + c : ℕ) : ℤ) = (w[i'] : ℤ) - (w[j'] : ℤ) := by
      push_cast; ring
    rwa [this] at h3
  obtain ⟨r, s, hir, hrs, hsj, hr, hs⟩ := hw (i := i') (j := j') hij h3'
  let r' : Fin (w.map (· + c)).length := ⟨r.1, by simp [List.length_map, r.isLt]⟩
  let s' : Fin (w.map (· + c)).length := ⟨s.1, by simp [List.length_map, s.isLt]⟩
  refine ⟨r', s', hir, hrs, hsj, ?_, ?_⟩
  · have hmap_r : (w.map (· + c))[r'] = w[r] + c := by simp [Fin.getElem_fin, r']
    rw [hmap_r, hmap_j]
    have : ((w[r] + c : ℕ) : ℤ) - ((w[j'] + c : ℕ) : ℤ) = (w[r] : ℤ) - (w[j'] : ℤ) := by
      push_cast; ring
    rwa [this]
  · have hmap_s : (w.map (· + c))[s'] = w[s] + c := by simp [Fin.getElem_fin, s']
    rw [hmap_s, hmap_i]
    have : ((w[s] + c : ℕ) : ℤ) - ((w[i'] + c : ℕ) : ℤ) = (w[s] : ℤ) - (w[i'] : ℤ) := by
      push_cast; ring
    rwa [this]

private lemma crookedWalk_isCrooked_aux : ∀ n : ℕ, IsCrookedWalk3 (crookedWalk n)
  | 0 => by
    intro i j hij h3
    have hi : i.1 = 0 := by have := i.isLt; simp at this; omega
    have hj : j.1 = 0 := by have := j.isLt; simp at this; omega
    simp only [Fin.getElem_fin, hi, hj, sub_self] at h3
    omega
  | 1 => by
    intro i j hij h3
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    simp only [crookedWalk_one, List.length_cons, List.length_nil] at hi hj
    change 3 ≤ Int.natAbs (((crookedWalk 1)[i]'hi : ℤ) - ((crookedWalk 1)[j]'hj : ℤ)) at h3
    have h1i : (crookedWalk 1)[i]'hi ≤ 1 := crookedWalk_mem_le 1 _ (List.getElem_mem hi)
    have h1j : (crookedWalk 1)[j]'hj ≤ 1 := crookedWalk_mem_le 1 _ (List.getElem_mem hj)
    omega
  | 2 => by
    intro i j hij h3
    rcases i with ⟨i, hi⟩
    rcases j with ⟨j, hj⟩
    simp only [crookedWalk_two, List.length_cons, List.length_nil] at hi hj
    change 3 ≤ Int.natAbs (((crookedWalk 2)[i]'hi : ℤ) - ((crookedWalk 2)[j]'hj : ℤ)) at h3
    have h2i : (crookedWalk 2)[i]'hi ≤ 2 := crookedWalk_mem_le 2 _ (List.getElem_mem hi)
    have h2j : (crookedWalk 2)[j]'hj ≤ 2 := crookedWalk_mem_le 2 _ (List.getElem_mem hj)
    omega
  | n + 3 => by
    intro i j hij h3
    let w := crookedWalk (n + 3)
    have hw_eq : w = crookedWalk (n + 2) ++
        (crookedWalk (n + 1)).reverse.map (· + 1) ++
        (crookedWalk (n + 2)).map (· + 1) := crookedWalk_succ_three n
    set A := crookedWalk (n + 2)
    set B := (crookedWalk (n + 1)).reverse.map (· + 1)
    set C := (crookedWalk (n + 2)).map (· + 1)
    have hAne : A ≠ [] := crookedWalk_nonempty (n + 2)
    have hBne : B ≠ [] := by simp [B, List.map_eq_nil_iff, crookedWalk_nonempty (n + 1)]
    have hCne : C ≠ [] := by simp [C, List.map_eq_nil_iff, crookedWalk_nonempty (n + 2)]
    have hAlen : 1 ≤ A.length := one_le_length_crookedWalk (n + 2)
    have hBlen : 1 ≤ B.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hBne)
    have hClen : 1 ≤ C.length := Nat.succ_le_of_lt (List.length_pos_of_ne_nil hCne)
    have hAcrook : IsCrookedWalk3 A := crookedWalk_isCrooked_aux (n + 2)
    have hBcrook : IsCrookedWalk3 B :=
      isCrookedWalk3_map_add (isCrookedWalk3_reverse (crookedWalk_isCrooked_aux (n + 1))) 1
    have hCcrook : IsCrookedWalk3 C :=
      isCrookedWalk3_map_add (crookedWalk_isCrooked_aux (n + 2)) 1
    have hw_ne : w ≠ [] := crookedWalk_nonempty (n + 3)
    have hw_step : ∀ ⦃k : ℕ⦄ (hk : k + 1 < w.length),
        Int.natAbs ((w[k]'(by omega) : ℤ) - (w[k + 1]'hk : ℤ)) ≤ 1 :=
      crookedWalk_step_le_one (n + 3)
    have hw_len : w.length = A.length + B.length + C.length := by
      simp only [w, hw_eq, List.length_append]
    have h_inA : ∀ {k} (hk : k < A.length), w[k]'(by rw [hw_len]; omega) = A[k] := by
      intro k hk
      simp only [w, hw_eq]
      rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_left hk]
    have h_inB : ∀ {k} (hk1 : A.length ≤ k) (hk2 : k < A.length + B.length),
        w[k]'(by rw [hw_len]; omega) = B[k - A.length]'(by omega) := by
      intro k hk1 hk2
      simp only [w, hw_eq]
      rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right hk1]
    have h_inB_add : ∀ {k} (hk : k < B.length),
        w[A.length + k]'(by rw [hw_len]; omega) = B[k] := by
      intro k hk
      rw [h_inB (Nat.le_add_right _ _) (by omega)]
      simp only [Nat.add_sub_cancel_left]
    have h_inC : ∀ {k} (hk1 : A.length + B.length ≤ k) (hk2 : k < w.length),
        w[k] = C[k - (A.length + B.length)]'(by rw [hw_len] at hk2; omega) := by
      intro k hk1 hk2
      simp only [w, hw_eq]
      rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
      simp only [List.length_append]
    have h_inC_add : ∀ {k} (hk : k < C.length),
        w[A.length + B.length + k]'(by rw [hw_len]; omega) = C[k] := by
      intro k hk
      rw [h_inC (Nat.le_add_right _ _) (by rw [hw_len]; omega)]
      simp only [Nat.add_sub_cancel_left]
    have hA_le : ∀ {k} (hk : k < A.length), A[k] ≤ n + 2 :=
      fun hk => crookedWalk_mem_le (n + 2) _ (List.getElem_mem hk)
    have hB_ge : ∀ {k} (hk : k < B.length), 1 ≤ B[k] := by
      intro k hk
      have hmem := List.getElem_mem hk
      simp only [B, List.mem_map] at hmem
      rcases hmem with ⟨y, _, hy_eq⟩
      rw [← hy_eq]; omega
    have hB_le : ∀ {k} (hk : k < B.length), B[k] ≤ n + 2 := by
      intro k hk
      have hmem := List.getElem_mem hk
      simp only [B, List.mem_map, List.mem_reverse] at hmem
      rcases hmem with ⟨y, hy, hy_eq⟩
      have := crookedWalk_mem_le (n + 1) y hy
      rw [← hy_eq]; omega
    have hC_ge : ∀ {k} (hk : k < C.length), 1 ≤ C[k] := by
      intro k hk
      have hmem := List.getElem_mem hk
      simp only [C, List.mem_map] at hmem
      rcases hmem with ⟨y, _, hy_eq⟩
      rw [← hy_eq]; omega
    have hC_le : ∀ {k} (hk : k < C.length), C[k] ≤ n + 3 := by
      intro k hk
      have hmem := List.getElem_mem hk
      simp only [C, List.mem_map] at hmem
      rcases hmem with ⟨y, hy, hy_eq⟩
      have := crookedWalk_mem_le (n + 2) y hy
      rw [← hy_eq]; omega
    have hA_last : w[A.length - 1]'(by rw [hw_len]; omega) = n + 2 := by
      rw [h_inA (by omega), ← List.getLast_eq_getElem hAne, crookedWalk_getLast (n + 2)]
    have hB_first : w[A.length]'(by rw [hw_len]; omega) = n + 2 := by
      have h0 : w[A.length]'(by rw [hw_len]; omega) = B[0]'(by omega) := by
        simpa only [add_zero] using h_inB_add (k := 0) (by omega)
      rw [h0]
      simp only [B, List.getElem_map, List.getElem_reverse]
      have hidx : (crookedWalk (n + 1)).length - 1 - 0 = (crookedWalk (n + 1)).length - 1 := by
        omega
      simp only [hidx, crookedWalk_getElem_last (n + 1)]
    have hB_last : w[A.length + B.length - 1]'(by rw [hw_len]; omega) = 1 := by
      rw [h_inB (by omega) (by omega)]
      simp only [B, List.length_map, List.length_reverse, List.getElem_map, List.getElem_reverse]
      have h0 : (crookedWalk (n + 1)).length - 1 -
          (A.length + (crookedWalk (n + 1)).length - 1 - A.length) = 0 := by omega
      simp only [h0, crookedWalk_getElem_zero (n + 1)]
    have hC_first : w[A.length + B.length]'(by rw [hw_len]; omega) = 1 := by
      have h0 : w[A.length + B.length]'(by rw [hw_len]; omega) = C[0]'(by omega) := by
        simpa only [add_zero] using h_inC_add (k := 0) (by omega)
      rw [h0]
      simp only [C, List.getElem_map, crookedWalk_getElem_zero (n + 2)]
    change 3 ≤ Int.natAbs ((w[i.1]'i.isLt : ℤ) - (w[j.1]'j.isLt : ℤ)) at h3
    have hi_le_j : i.1 ≤ j.1 := hij
    have hj_lt : j.1 < w.length := j.isLt
    have hi_lt : i.1 < w.length := i.isLt
    have hi_sum : i.1 < A.length + B.length + C.length := Nat.lt_of_lt_of_eq hi_lt hw_len
    have hj_sum : j.1 < A.length + B.length + C.length := Nat.lt_of_lt_of_eq hj_lt hw_len
    have liftFin : ∀ {r s : ℕ} (hr : r < w.length) (hs : s < w.length),
        i.1 ≤ r → r ≤ s → s ≤ j.1 →
        Int.natAbs ((w[r]'hr : ℤ) - (w[j.1]'hj_lt : ℤ)) ≤ 1 →
        Int.natAbs ((w[s]'hs : ℤ) - (w[i.1]'hi_lt : ℤ)) ≤ 1 →
        ∃ r' s' : Fin w.length, i ≤ r' ∧ r' ≤ s' ∧ s' ≤ j ∧
          Int.natAbs ((w[r'] : ℤ) - (w[j] : ℤ)) ≤ 1 ∧
          Int.natAbs ((w[s'] : ℤ) - (w[i] : ℤ)) ≤ 1 := by
      intro r s hr hs hir hrs hsj hr_bd hs_bd
      exact ⟨⟨r, hr⟩, ⟨s, hs⟩, hir, hrs, hsj, hr_bd, hs_bd⟩
    by_cases hjA : j.1 < A.length
    · -- Case (A, A)
      have hiA : i.1 < A.length := by omega
      rw [h_inA hiA, h_inA hjA] at h3
      let iA : Fin A.length := ⟨i.1, hiA⟩
      let jA : Fin A.length := ⟨j.1, hjA⟩
      obtain ⟨r, s, hir, hrs, hsj, hr, hs⟩ := hAcrook (i := iA) (j := jA) hi_le_j h3
      have hrw : r.1 < w.length := by rw [hw_len]; omega
      have hsw : s.1 < w.length := by rw [hw_len]; omega
      refine liftFin hrw hsw hir hrs hsj ?_ ?_
      · rw [h_inA r.isLt, h_inA hjA]; exact hr
      · rw [h_inA s.isLt, h_inA hiA]; exact hs
    · by_cases hiAB : A.length ≤ i.1
      · by_cases hjB : j.1 < A.length + B.length
        · -- Case (B, B)
          have hiB : i.1 < A.length + B.length := by omega
          rw [h_inB hiAB hiB, h_inB (by omega) hjB] at h3
          let iB : Fin B.length := ⟨i.1 - A.length, by omega⟩
          let jB : Fin B.length := ⟨j.1 - A.length, by omega⟩
          obtain ⟨r, s, hir, hrs, hsj, hr, hs⟩ :=
            hBcrook (i := iB) (j := jB) (by change i.1 - A.length ≤ j.1 - A.length; omega) h3
          change i.1 - A.length ≤ r.1 at hir
          change s.1 ≤ j.1 - A.length at hsj
          have hrw : A.length + r.1 < w.length := by rw [hw_len]; omega
          have hsw : A.length + s.1 < w.length := by rw [hw_len]; omega
          refine liftFin hrw hsw (by omega) (by omega) (by omega) ?_ ?_
          · rw [h_inB_add r.isLt, h_inB (by omega) hjB]; exact hr
          · rw [h_inB_add s.isLt, h_inB hiAB hiB]; exact hs
        · by_cases hiC : A.length + B.length ≤ i.1
          · -- Case (C, C)
            rw [h_inC hiC hi_lt, h_inC (by omega) hj_lt] at h3
            let iC : Fin C.length := ⟨i.1 - (A.length + B.length), by omega⟩
            let jC : Fin C.length := ⟨j.1 - (A.length + B.length), by omega⟩
            obtain ⟨r, s, hir, hrs, hsj, hr, hs⟩ :=
              hCcrook (i := iC) (j := jC)
                (by change i.1 - (A.length + B.length) ≤ j.1 - (A.length + B.length); omega) h3
            change i.1 - (A.length + B.length) ≤ r.1 at hir
            change s.1 ≤ j.1 - (A.length + B.length) at hsj
            have hrw : A.length + B.length + r.1 < w.length := by rw [hw_len]; omega
            have hsw : A.length + B.length + s.1 < w.length := by rw [hw_len]; omega
            refine liftFin hrw hsw (by omega) (by omega) (by omega) ?_ ?_
            · rw [h_inC_add r.isLt, h_inC (by omega) hj_lt]; exact hr
            · rw [h_inC_add s.isLt, h_inC hiC hi_lt]; exact hs
          · -- Case (B, C)
            have hiB : i.1 < A.length + B.length := by omega
            have hjC : A.length + B.length ≤ j.1 := by omega
            have hwi_ge : 1 ≤ w[i.1]'hi_lt := by rw [h_inB hiAB hiB]; exact hB_ge (by omega)
            have hwj_ge : 1 ≤ w[j.1]'hj_lt := by rw [h_inC hjC hj_lt]; exact hC_ge (by omega)
            rcases le_total (w[i.1]'hi_lt) (w[j.1]'hj_lt) with hle | hle
            · obtain ⟨k, hk, hqk, hkj, hwk⟩ := list_discrete_ivt hw_ne hw_step hjC hj_lt
                (v := w[i.1]'hi_lt) (Or.inl ⟨by rw [hC_first]; exact hwi_ge, hle⟩)
              have hk_sum : k < A.length + B.length + C.length := Nat.lt_of_lt_of_eq hk hw_len
              have hkC : k - (A.length + B.length) < C.length := by omega
              have hjC' : j.1 - (A.length + B.length) < C.length := by omega
              let kC : Fin C.length := ⟨k - (A.length + B.length), hkC⟩
              let jC : Fin C.length := ⟨j.1 - (A.length + B.length), hjC'⟩
              have h3' : 3 ≤ Int.natAbs ((C[kC] : ℤ) - (C[jC] : ℤ)) := by
                change 3 ≤ Int.natAbs ((C[k - (A.length + B.length)]'hkC : ℤ) -
                  (C[j.1 - (A.length + B.length)]'hjC' : ℤ))
                rw [← h_inC hqk hk, ← h_inC hjC hj_lt, hwk]; exact h3
              obtain ⟨r, s, hkr, hrs, hsj, hr, hs⟩ :=
                hCcrook (i := kC) (j := jC)
                  (by change k - (A.length + B.length) ≤ j.1 - (A.length + B.length); omega) h3'
              change k - (A.length + B.length) ≤ r.1 at hkr
              change s.1 ≤ j.1 - (A.length + B.length) at hsj
              have hrw : A.length + B.length + r.1 < w.length := by rw [hw_len]; omega
              have hsw : A.length + B.length + s.1 < w.length := by rw [hw_len]; omega
              refine liftFin hrw hsw (by omega) (by omega) (by omega) ?_ ?_
              · rw [h_inC_add r.isLt, h_inC hjC hj_lt]; exact hr
              · rw [h_inC_add s.isLt, ← hwk, h_inC hqk hk]; exact hs
            · have hip : i.1 ≤ A.length + B.length - 1 := by omega
              have hplast : A.length + B.length - 1 < w.length := by rw [hw_len]; omega
              obtain ⟨k, hk, hik, hkp, hwk⟩ := list_discrete_ivt hw_ne hw_step hip hplast
                (v := w[j.1]'hj_lt) (Or.inr ⟨by rw [hB_last]; exact hwj_ge, hle⟩)
              have hiB' : i.1 - A.length < B.length := by omega
              have hkB' : k - A.length < B.length := by omega
              let iB : Fin B.length := ⟨i.1 - A.length, hiB'⟩
              let kB : Fin B.length := ⟨k - A.length, hkB'⟩
              have h3' : 3 ≤ Int.natAbs ((B[iB] : ℤ) - (B[kB] : ℤ)) := by
                change 3 ≤ Int.natAbs ((B[i.1 - A.length]'hiB' : ℤ) -
                  (B[k - A.length]'hkB' : ℤ))
                rw [← h_inB hiAB hiB, ← h_inB (by omega) (by omega), hwk]; exact h3
              obtain ⟨r, s, hir, hrs, hsk, hr, hs⟩ :=
                hBcrook (i := iB) (j := kB) (by change i.1 - A.length ≤ k - A.length; omega) h3'
              change i.1 - A.length ≤ r.1 at hir
              change s.1 ≤ k - A.length at hsk
              have hrw : A.length + r.1 < w.length := by rw [hw_len]; omega
              have hsw : A.length + s.1 < w.length := by rw [hw_len]; omega
              refine liftFin hrw hsw (by omega) (by omega) (by omega) ?_ ?_
              · rw [h_inB_add r.isLt, ← hwk, h_inB (by omega) (by omega)]; exact hr
              · rw [h_inB_add s.isLt, h_inB hiAB hiB]; exact hs
      · -- Now i < A.length and A.length ≤ j
        have hiA : i.1 < A.length := by omega
        have hjgeA : A.length ≤ j.1 := by omega
        by_cases hjB : j.1 < A.length + B.length
        · -- Case (A, B)
          have hwi_le : w[i.1]'hi_lt ≤ n + 2 := by rw [h_inA hiA]; exact hA_le hiA
          have hwj_le : w[j.1]'hj_lt ≤ n + 2 := by rw [h_inB hjgeA hjB]; exact hB_le (by omega)
          rcases le_total (w[i.1]'hi_lt) (w[j.1]'hj_lt) with hle | hle
          · have hip : i.1 ≤ A.length - 1 := by omega
            have hAlast_lt : A.length - 1 < w.length := by rw [hw_len]; omega
            obtain ⟨k, hk, hik, hkp, hwk⟩ := list_discrete_ivt hw_ne hw_step hip hAlast_lt
              (v := w[j.1]'hj_lt) (Or.inl ⟨hle, by rw [hA_last]; exact hwj_le⟩)
            have hkA : k < A.length := by omega
            let iA : Fin A.length := ⟨i.1, hiA⟩
            let kA : Fin A.length := ⟨k, hkA⟩
            have h3' : 3 ≤ Int.natAbs ((A[iA] : ℤ) - (A[kA] : ℤ)) := by
              change 3 ≤ Int.natAbs ((A[i.1]'hiA : ℤ) - (A[k]'hkA : ℤ))
              rw [← h_inA hiA, ← h_inA hkA, hwk]; exact h3
            obtain ⟨r, s, hir, hrs, hsk, hr, hs⟩ := hAcrook (i := iA) (j := kA) hik h3'
            have hrw : r.1 < w.length := by rw [hw_len]; omega
            have hsw : s.1 < w.length := by rw [hw_len]; omega
            refine liftFin hrw hsw hir hrs (by omega) ?_ ?_
            · rw [h_inA r.isLt, ← hwk, h_inA hkA]; exact hr
            · rw [h_inA s.isLt, h_inA hiA]; exact hs
          · have hjB_w : j.1 < w.length := hj_lt
            obtain ⟨k, hk, hAk, hkj, hwk⟩ := list_discrete_ivt hw_ne hw_step hjgeA hjB_w
              (v := w[i.1]'hi_lt) (Or.inr ⟨hle, by rw [hB_first]; exact hwi_le⟩)
            have hkB : k - A.length < B.length := by omega
            have hjB' : j.1 - A.length < B.length := by omega
            let kB : Fin B.length := ⟨k - A.length, hkB⟩
            let jB : Fin B.length := ⟨j.1 - A.length, hjB'⟩
            have h3' : 3 ≤ Int.natAbs ((B[kB] : ℤ) - (B[jB] : ℤ)) := by
              change 3 ≤ Int.natAbs ((B[k - A.length]'hkB : ℤ) -
                (B[j.1 - A.length]'hjB' : ℤ))
              rw [← h_inB hAk (by omega), ← h_inB hjgeA hjB, hwk]; exact h3
            obtain ⟨r, s, hkr, hrs, hsj, hr, hs⟩ :=
              hBcrook (i := kB) (j := jB) (by change k - A.length ≤ j.1 - A.length; omega) h3'
            change k - A.length ≤ r.1 at hkr
            change s.1 ≤ j.1 - A.length at hsj
            have hrw : A.length + r.1 < w.length := by rw [hw_len]; omega
            have hsw : A.length + s.1 < w.length := by rw [hw_len]; omega
            refine liftFin hrw hsw (by omega) (by omega) (by omega) ?_ ?_
            · rw [h_inB_add r.isLt, h_inB hjgeA hjB]; exact hr
            · rw [h_inB_add s.isLt, ← hwk, h_inB hAk (by omega)]; exact hs
        · -- Case (A, C)
          have hjC : A.length + B.length ≤ j.1 := by omega
          have hwi_le : w[i.1]'hi_lt ≤ n + 2 := by rw [h_inA hiA]; exact hA_le hiA
          have hwj_ge : 1 ≤ w[j.1]'hj_lt := by rw [h_inC hjC hj_lt]; exact hC_ge (by omega)
          have hwj_le : w[j.1]'hj_lt ≤ n + 3 := by rw [h_inC hjC hj_lt]; exact hC_le (by omega)
          rcases le_total (w[i.1]'hi_lt) (w[j.1]'hj_lt) with hle | hle
          · have hwij : w[i.1]'hi_lt + 3 ≤ w[j.1]'hj_lt := by omega
            let vj := min (w[j.1]'hj_lt) (n + 2)
            let vi := max (w[i.1]'hi_lt) 1
            have hip : i.1 ≤ A.length - 1 := by omega
            have hAlast_lt : A.length - 1 < w.length := by rw [hw_len]; omega
            obtain ⟨r, hr_len, hir, hrp, hwr⟩ := list_discrete_ivt hw_ne hw_step hip hAlast_lt
              (v := vj) (Or.inl ⟨by omega, by rw [hA_last]; omega⟩)
            have hp1p2 : A.length ≤ A.length + B.length - 1 := by omega
            have hplast : A.length + B.length - 1 < w.length := by rw [hw_len]; omega
            obtain ⟨s, hs_len, hp1s, hsp2, hws⟩ := list_discrete_ivt hw_ne hw_step hp1p2
              hplast (v := vi) (Or.inr ⟨by rw [hB_last]; omega, by rw [hB_first]; omega⟩)
            refine liftFin hr_len hs_len hir (by omega) (by omega) ?_ ?_
            · rw [hwr]; dsimp [vj]; omega
            · rw [hws]; dsimp [vi]; omega
          · have hwij : w[j.1]'hj_lt + 3 ≤ w[i.1]'hi_lt := by omega
            have hp1p2 : A.length ≤ A.length + B.length - 1 := by omega
            have hplast : A.length + B.length - 1 < w.length := by rw [hw_len]; omega
            obtain ⟨k₂, hk₂, hp1k₂, hk₂p₂, hwk₂⟩ := list_discrete_ivt hw_ne hw_step hp1p2
              hplast (v := w[j.1]'hj_lt)
              (Or.inr ⟨by rw [hB_last]; exact hwj_ge, by rw [hB_first]; omega⟩)
            obtain ⟨k₁, hk₁, hp1k₁, hk₁k₂, hwk₁⟩ := list_discrete_ivt hw_ne hw_step hp1k₂
              hk₂ (v := w[i.1]'hi_lt)
              (Or.inr ⟨by rw [hwk₂]; exact hle, by rw [hB_first]; exact hwi_le⟩)
            have hk1B : k₁ - A.length < B.length := by omega
            have hk2B : k₂ - A.length < B.length := by omega
            let k₁B : Fin B.length := ⟨k₁ - A.length, hk1B⟩
            let k₂B : Fin B.length := ⟨k₂ - A.length, hk2B⟩
            have h3' : 3 ≤ Int.natAbs ((B[k₁B] : ℤ) - (B[k₂B] : ℤ)) := by
              change 3 ≤ Int.natAbs ((B[k₁ - A.length]'hk1B : ℤ) -
                (B[k₂ - A.length]'hk2B : ℤ))
              rw [← h_inB hp1k₁ (by omega), ← h_inB (by omega) (by omega), hwk₁, hwk₂]; exact h3
            obtain ⟨r, s, hk₁r, hrs, hsk₂, hr, hs⟩ :=
              hBcrook (i := k₁B) (j := k₂B) (by change k₁ - A.length ≤ k₂ - A.length; omega) h3'
            change k₁ - A.length ≤ r.1 at hk₁r
            change s.1 ≤ k₂ - A.length at hsk₂
            have hrw : A.length + r.1 < w.length := by rw [hw_len]; omega
            have hsw : A.length + s.1 < w.length := by rw [hw_len]; omega
            refine liftFin hrw hsw (by omega) (by omega) (by omega) ?_ ?_
            · rw [h_inB_add r.isLt, ← hwk₂, h_inB (by omega) (by omega)]; exact hr
            · rw [h_inB_add s.isLt, ← hwk₁, h_inB hp1k₁ (by omega)]; exact hs

/-- A finite walk `w : List ℕ` is *`1`-crooked* if for all `i ≤ j` in `Fin w.length`, there exist
`i ≤ r ≤ s ≤ j` with `|w[r] - w[j]| ≤ 1` and `|w[s] - w[i]| ≤ 1`. -/
def IsCrookedWalk (w : List ℕ) : Prop :=
  ∀ ⦃i j : Fin w.length⦄, i ≤ j →
    ∃ r s : Fin w.length, i ≤ r ∧ r ≤ s ∧ s ≤ j ∧
      Int.natAbs ((w[r] : ℤ) - (w[j] : ℤ)) ≤ 1 ∧
      Int.natAbs ((w[s] : ℤ) - (w[i] : ℤ)) ≤ 1

lemma isCrookedWalk_def (w : List ℕ) :
    IsCrookedWalk w =
      (∀ ⦃i j : Fin w.length⦄, i ≤ j →
        ∃ r s : Fin w.length, i ≤ r ∧ r ≤ s ∧ s ≤ j ∧
          Int.natAbs ((w[r] : ℤ) - (w[j] : ℤ)) ≤ 1 ∧
          Int.natAbs ((w[s] : ℤ) - (w[i] : ℤ)) ≤ 1) := rfl

@[simp, grind =]
lemma isCrookedWalk_iff {w : List ℕ} :
    IsCrookedWalk w ↔
      (∀ ⦃i j : Fin w.length⦄, i ≤ j →
        ∃ r s : Fin w.length, i ≤ r ∧ r ≤ s ∧ s ≤ j ∧
          Int.natAbs ((w[r] : ℤ) - (w[j] : ℤ)) ≤ 1 ∧
          Int.natAbs ((w[s] : ℤ) - (w[i] : ℤ)) ≤ 1) := Iff.rfl

private lemma isCrookedWalk_of_three {w : List ℕ} (hw_ne : w ≠ [])
    (hstep : ∀ ⦃k : ℕ⦄ (hk : k + 1 < w.length),
      Int.natAbs ((w[k]'(by omega) : ℤ) - (w[k + 1]'hk : ℤ)) ≤ 1)
    (h3 : IsCrookedWalk3 w) : IsCrookedWalk w := by
  intro i j hij
  by_cases hd : 3 ≤ Int.natAbs ((w[i] : ℤ) - (w[j] : ℤ))
  · exact h3 hij hd
  · have hlt : Int.natAbs ((w[i] : ℤ) - (w[j] : ℤ)) ≤ 2 := by omega
    by_cases hd1 : Int.natAbs ((w[i] : ℤ) - (w[j] : ℤ)) ≤ 1
    · refine ⟨i, i, le_rfl, le_rfl, hij, hd1, ?_⟩
      simp only [sub_self, Int.natAbs_zero]
      decide
    · let a := w[i.1]'i.isLt
      let b := w[j.1]'j.isLt
      have hd2 : Int.natAbs ((a : ℤ) - (b : ℤ)) = 2 := by
        change Int.natAbs ((w[i] : ℤ) - (w[j] : ℤ)) = 2; omega
      let v : ℕ := min a b + 1
      have hv : (a ≤ v ∧ v ≤ b) ∨ (b ≤ v ∧ v ≤ a) := by dsimp only [v]; omega
      obtain ⟨m, hm, him, hmj, hwm⟩ :=
        list_discrete_ivt hw_ne hstep (i := i.1) (j := j.1) hij j.isLt hv
      refine ⟨⟨m, hm⟩, ⟨m, hm⟩, him, le_rfl, hmj, ?_, ?_⟩
      · change Int.natAbs ((w[m]'hm : ℤ) - (b : ℤ)) ≤ 1; rw [hwm]; dsimp only [v]; omega
      · change Int.natAbs ((w[m]'hm : ℤ) - (a : ℤ)) ≤ 1; rw [hwm]; dsimp only [v]; omega

/-- Every discrete crooked walk `crookedWalk n` is `1`-crooked. -/
theorem isCrookedWalk_crookedWalk (n : ℕ) : IsCrookedWalk (crookedWalk n) :=
  isCrookedWalk_of_three (crookedWalk_nonempty n) (crookedWalk_step_le_one n)
    (crookedWalk_isCrooked_aux n)

/-- Index-based form of `1`-crookedness for `crookedWalk n`. -/
theorem crookedWalk_isCrooked {n i j : ℕ} (hij : i ≤ j) (hj : j < (crookedWalk n).length) :
    ∃ r s, ∃ (hr : r < (crookedWalk n).length) (hs : s < (crookedWalk n).length),
      i ≤ r ∧ r ≤ s ∧ s ≤ j ∧
      Int.natAbs (((crookedWalk n)[r]'hr : ℤ) - ((crookedWalk n)[j]'hj : ℤ)) ≤ 1 ∧
      Int.natAbs (((crookedWalk n)[s]'hs : ℤ) -
        ((crookedWalk n)[i]'(by omega) : ℤ)) ≤ 1 := by
  obtain ⟨r, s, hir, hrs, hsj, hr, hs⟩ :=
    isCrookedWalk_crookedWalk n (i := ⟨i, by omega⟩) (j := ⟨j, hj⟩) hij
  exact ⟨r.1, s.1, r.isLt, s.isLt, hir, hrs, hsj, hr, hs⟩

/-- Negative witness: the monotone walk `[0, 1, 2, 3]` is not `1`-crooked. -/
theorem not_isCrookedWalk_zero_to_three : ¬ IsCrookedWalk [0, 1, 2, 3] := by
  intro h
  obtain ⟨⟨r, hr_lt⟩, ⟨s, hs_lt⟩, hir, hrs, hsj, hr, hs⟩ :=
    h (i := ⟨0, by decide⟩) (j := ⟨3, by decide⟩) (by decide)
  change r ≤ s at hrs
  change s ≤ 3 at hsj
  rcases r with _ | _ | _ | _ | _ <;> rcases s with _ | _ | _ | _ | _ <;>
    simp only [Fin.getElem_fin, List.getElem_cons_zero, List.getElem_cons_succ] at hr hs <;>
    omega

end DiscreteCrookedWalk

end TopologicalSpace

namespace Metric

section CrookedMaps

open scoped unitInterval

/-- A map `f : unitInterval → unitInterval` is *`ε`-crooked* (`ε > 0`) if for all `a ≤ b`
in `unitInterval`, there exist `a ≤ c ≤ d ≤ b` such that `|(f c : ℝ) - (f b : ℝ)| < ε` and
`|(f d : ℝ) - (f a : ℝ)| < ε`. -/
def IsCrooked (f : unitInterval → unitInterval) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ ⦃a b : unitInterval⦄, a ≤ b →
    ∃ c d : unitInterval, a ≤ c ∧ c ≤ d ∧ d ≤ b ∧
      |(f c : ℝ) - (f b : ℝ)| < ε ∧ |(f d : ℝ) - (f a : ℝ)| < ε

lemma isCrooked_def (f : unitInterval → unitInterval) (ε : ℝ) :
    IsCrooked f ε =
      (0 < ε ∧ ∀ ⦃a b : unitInterval⦄, a ≤ b →
        ∃ c d : unitInterval, a ≤ c ∧ c ≤ d ∧ d ≤ b ∧
          |(f c : ℝ) - (f b : ℝ)| < ε ∧ |(f d : ℝ) - (f a : ℝ)| < ε) := rfl

@[simp, grind =]
lemma isCrooked_iff {f : unitInterval → unitInterval} {ε : ℝ} :
    IsCrooked f ε ↔
      (0 < ε ∧ ∀ ⦃a b : unitInterval⦄, a ≤ b →
        ∃ c d : unitInterval, a ≤ c ∧ c ≤ d ∧ d ≤ b ∧
          |(f c : ℝ) - (f b : ℝ)| < ε ∧ |(f d : ℝ) - (f a : ℝ)| < ε) := Iff.rfl

/-- An `ε`-crooked map has strictly positive threshold `0 < ε`. -/
lemma IsCrooked.pos {f : unitInterval → unitInterval} {ε : ℝ} (hf : IsCrooked f ε) :
    0 < ε := hf.1

/-- Monotonicity of `ε`-crookedness in `ε`: if `ε ≤ ε'` and `f` is `ε`-crooked, then `f` is
`ε'`-crooked. -/
lemma IsCrooked.mono {f : unitInterval → unitInterval} {ε ε' : ℝ}
    (hf : IsCrooked f ε) (hε : ε ≤ ε') : IsCrooked f ε' := by
  refine ⟨lt_of_lt_of_le hf.1 hε, fun a b hab => ?_⟩
  obtain ⟨c, d, hac, hcd, hdb, hcb, hda⟩ := hf.2 hab
  exact ⟨c, d, hac, hcd, hdb, lt_of_lt_of_le hcb hε, lt_of_lt_of_le hda hε⟩

/-- Composition stability of crookedness: if `h : unitInterval → unitInterval` maps `δ`-close
points strictly within `ε` (`dist x y < δ → dist (h x) (h y) < ε`) and `f` is `δ`-crooked, then
`h ∘ f` is `ε`-crooked. -/
theorem IsCrooked.comp_of_uniform {h f : unitInterval → unitInterval} {ε δ : ℝ}
    (hε : 0 < ε)
    (huc : ∀ x y : unitInterval, dist x y < δ → dist (h x) (h y) < ε)
    (hf : IsCrooked f δ) : IsCrooked (h ∘ f) ε := by
  refine ⟨hε, fun a b hab => ?_⟩
  obtain ⟨c, d, hac, hcd, hdb, hcb, hda⟩ := hf.2 hab
  refine ⟨c, d, hac, hcd, hdb, ?_, ?_⟩
  · have hlt2 := huc (f c) (f b) (by rwa [Subtype.dist_eq, Real.dist_eq])
    rwa [Subtype.dist_eq, Real.dist_eq] at hlt2
  · have hlt2 := huc (f d) (f a) (by rwa [Subtype.dist_eq, Real.dist_eq])
    rwa [Subtype.dist_eq, Real.dist_eq] at hlt2

private lemma exists_delta_uniform_prefix (h : ℕ → unitInterval → unitInterval) :
    ∀ n : ℕ, (∀ k ≤ n, Continuous (h k)) → ∀ {ε : ℝ}, 0 < ε →
      ∃ δ > 0, ∀ k ≤ n, ∀ x y : unitInterval, dist x y < δ → dist (h k x) (h k y) < ε
  | 0, hh, ε, hε => by
    obtain ⟨δ₀, hδ₀, hmap⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (hh 0 le_rfl)) ε hε
    refine ⟨δ₀, hδ₀, fun k hk x y hxy => ?_⟩
    rw [Nat.eq_zero_of_le_zero hk]
    exact hmap hxy
  | n + 1, hh, ε, hε => by
    obtain ⟨δ₁, hδ₁, hmap₁⟩ :=
      exists_delta_uniform_prefix h n (fun k hk => hh k (hk.trans (Nat.le_succ n))) hε
    obtain ⟨δ₂, hδ₂, hmap₂⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (hh (n + 1) le_rfl)) ε hε
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun k hk x y hxy => ?_⟩
    by_cases hkn : k ≤ n
    · exact hmap₁ k hkn x y (lt_of_lt_of_le hxy (min_le_left _ _))
    · have hkeq : k = n + 1 := by omega
      subst hkeq
      exact hmap₂ (lt_of_lt_of_le hxy (min_le_right _ _))

/-- For any finite family `h 0, …, h n` of continuous maps `unitInterval → unitInterval` and any
`ε > 0`, there exists `δ > 0` such that postcomposing any `δ`-crooked map `f` with any `h k`
(`k ≤ n`) yields an `ε`-crooked map `h k ∘ f`. -/
theorem exists_delta_isCrooked_comp (h : ℕ → unitInterval → unitInterval) (n : ℕ)
    (hh : ∀ k ≤ n, Continuous (h k)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ f : unitInterval → unitInterval, IsCrooked f δ →
      ∀ k ≤ n, IsCrooked (h k ∘ f) ε := by
  obtain ⟨δ, hδ, huc⟩ := exists_delta_uniform_prefix h n hh hε
  exact ⟨δ, hδ, fun f hf k hk => IsCrooked.comp_of_uniform hε (huc k hk) hf⟩

/-- Piecewise-linear hat-sum interpolation of a finite walk `w : List ℕ` scaled by `1 / N`
over the unit interval `[0, 1]`. -/
noncomputable def plInterp (w : List ℕ) (N : ℕ) (t : ℝ) : ℝ :=
  if hw : w = [] then (0 : ℝ)
  else
    (w[0]'(List.length_pos_of_ne_nil hw) : ℝ) / N +
      ∑ k : Fin (w.length - 1),
        (((w[k.1 + 1]'(by have := k.isLt; omega) : ℝ) -
          (w[k.1]'(by have := k.isLt; omega) : ℝ)) / N) *
          max 0 (min 1 (((w.length - 1 : ℕ) : ℝ) * t - k.1))

lemma plInterp_def (w : List ℕ) (N : ℕ) (t : ℝ) :
    plInterp w N t =
      (if hw : w = [] then (0 : ℝ)
      else
        (w[0]'(List.length_pos_of_ne_nil hw) : ℝ) / N +
          ∑ k : Fin (w.length - 1),
            (((w[k.1 + 1]'(by have := k.isLt; omega) : ℝ) -
              (w[k.1]'(by have := k.isLt; omega) : ℝ)) / N) *
              max 0 (min 1 (((w.length - 1 : ℕ) : ℝ) * t - k.1))) := rfl

private lemma continuous_sum_fin {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ k ∈ s, Continuous (g k)) : Continuous (fun t => ∑ k ∈ s, g k t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hg k (Finset.mem_insert_of_mem hk))

/-- The piecewise-linear hat-sum interpolation `plInterp w N` is continuous on `ℝ`. -/
@[continuity, fun_prop]
lemma continuous_plInterp (w : List ℕ) (N : ℕ) : Continuous (plInterp w N) := by
  unfold plInterp
  split_ifs with hw
  · exact continuous_const
  · refine continuous_const.add (continuous_sum_fin Finset.univ _ fun k _ => ?_)
    fun_prop

private lemma sum_fin_lt_telescope (L : ℕ) (f : ℕ → ℝ) :
    ∀ m : ℕ, m ≤ L →
      (∑ k : Fin L, (if k.1 < m then f (k.1 + 1) - f k.1 else 0)) = f m - f 0
  | 0, _ => by simp
  | m + 1, hm => by
    have ih := sum_fin_lt_telescope L f m (Nat.le_of_succ_le hm)
    have hsplit : ∀ k : Fin L,
        (if k.1 < m + 1 then f (k.1 + 1) - f k.1 else 0) =
          (if k.1 < m then f (k.1 + 1) - f k.1 else 0) +
            (if k = ⟨m, hm⟩ then f (m + 1) - f m else 0) := by
      intro k
      by_cases hkm : k.1 < m
      · have hkne : k ≠ ⟨m, hm⟩ := fun h => by subst h; exact (lt_irrefl m) hkm
        have hkm1 : k.1 < m + 1 := Nat.lt_succ_of_lt hkm
        simp [hkm, hkm1, hkne]
      · by_cases hkeq : k = ⟨m, hm⟩
        · subst hkeq; simp
        · have hkm1 : ¬ k.1 < m + 1 := fun hlt => hkeq (Fin.ext (by dsimp; omega))
          simp [hkm, hkm1, hkeq]
    simp_rw [hsplit, Finset.sum_add_distrib, ih, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

private lemma plInterp_segment {w : List ℕ} (hw_ne : w ≠ []) (hL : 2 ≤ w.length) (N : ℕ)
    {j : ℕ} (hj : j < w.length - 1) {t : ℝ}
    (ht1 : (j : ℝ) / ((w.length - 1 : ℕ) : ℝ) ≤ t)
    (ht2 : t ≤ ((j + 1 : ℕ) : ℝ) / ((w.length - 1 : ℕ) : ℝ)) :
    let u := ((w.length - 1 : ℕ) : ℝ) * t - j
    0 ≤ u ∧ u ≤ 1 ∧
      plInterp w N t =
        (1 - u) * ((w[j]'(by omega) : ℝ) / N) + u * ((w[j + 1]'(by omega) : ℝ) / N) := by
  set L := w.length - 1
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu1 : 0 ≤ (L : ℝ) * t - j := by have := (div_le_iff₀ hLpos).mp ht1; linarith
  have hu2 : (L : ℝ) * t - j ≤ 1 := by
    have := (le_div_iff₀ hLpos).mp ht2; push_cast at this; linarith
  refine ⟨hu1, hu2, ?_⟩
  let f : ℕ → ℝ := fun k => (w[k]?.getD 0 : ℝ) / N
  have hf_eq : ∀ {k} (hk : k < w.length), f k = (w[k]'hk : ℝ) / N := fun hk => by
    dsimp only [f]; rw [List.getElem?_eq_getElem hk, Option.getD_some]
  have hfk : ∀ k : Fin L,
      ((w[k.1 + 1]'(by have := k.isLt; omega) : ℝ) -
        (w[k.1]'(by have := k.isLt; omega) : ℝ)) / N = f (k.1 + 1) - f k.1 := by
    intro k
    have hk1 : k.1 < w.length := by have := k.isLt; omega
    have hk2 : k.1 + 1 < w.length := by have := k.isLt; omega
    rw [hf_eq hk1, hf_eq hk2, sub_div]
  have hterm : ∀ k : Fin L,
      (((w[k.1 + 1]'(by have := k.isLt; omega) : ℝ) -
        (w[k.1]'(by have := k.isLt; omega) : ℝ)) / N) *
          max 0 (min 1 ((L : ℝ) * t - k.1)) =
        (if k.1 < j then f (k.1 + 1) - f k.1 else 0) +
          (if k = ⟨j, hj⟩ then ((L : ℝ) * t - j) * (f (j + 1) - f j) else 0) := by
    intro k
    rw [hfk k]
    by_cases hkj : k.1 < j
    · have hkne : k ≠ ⟨j, hj⟩ := fun h => by subst h; exact (lt_irrefl j) hkj
      have hge1 : 1 ≤ (L : ℝ) * t - k.1 := by
        have hkj' : (k.1 : ℝ) + 1 ≤ j := by exact_mod_cast hkj
        linarith
      rw [min_eq_left hge1, max_eq_right zero_le_one]
      simp [hkj, hkne]
    · by_cases hkeq : k = ⟨j, hj⟩
      · subst hkeq
        rw [min_eq_right hu2, max_eq_right hu1]
        simp
        ring
      · have hjk : j + 1 ≤ k.1 := by
          have hkval : k.1 ≠ j := fun h => hkeq (Fin.ext h)
          omega
        have hle0 : (L : ℝ) * t - k.1 ≤ 0 := by
          have hjk' : (j : ℝ) + 1 ≤ k.1 := by exact_mod_cast hjk
          linarith
        rw [min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
        simp [hkj, hkeq]
  have hf0 := hf_eq (List.length_pos_of_ne_nil hw_ne)
  have hfj := hf_eq (k := j) (by omega)
  have hfj1 := hf_eq (k := j + 1) (by omega)
  dsimp only [plInterp]
  rw [dite_eq_right_of_eq_false (eq_false hw_ne)]
  change (w[0]'(List.length_pos_of_ne_nil hw_ne) : ℝ) / N +
      ∑ k : Fin L,
        (((w[k.1 + 1]'(by have := k.isLt; omega) : ℝ) -
          (w[k.1]'(by have := k.isLt; omega) : ℝ)) / N) *
          max 0 (min 1 ((L : ℝ) * t - k.1)) =
    (1 - ((L : ℝ) * t - j)) * ((w[j]'(by omega) : ℝ) / N) +
      ((L : ℝ) * t - j) * ((w[j + 1]'(by omega) : ℝ) / N)
  simp_rw [hterm, Finset.sum_add_distrib, sum_fin_lt_telescope L f j hj.le,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← hf0, ← hfj, ← hfj1]
  ring

private lemma exists_grid_interval (L : ℕ) (hL : 1 ≤ L) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let j := min (Nat.floor ((L : ℝ) * t)) (L - 1)
    j < L ∧ (j : ℝ) / (L : ℝ) ≤ t ∧ t ≤ ((j + 1 : ℕ) : ℝ) / (L : ℝ) := by
  intro j
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hj_lt : j < L := Nat.lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hL Nat.one_pos)
  have hj_le_floor : (j : ℝ) ≤ (Nat.floor ((L : ℝ) * t) : ℝ) := by
    exact_mod_cast min_le_left (Nat.floor ((L : ℝ) * t)) (L - 1)
  have hfloor_le : (Nat.floor ((L : ℝ) * t) : ℝ) ≤ t * (L : ℝ) :=
    (Nat.floor_le (mul_nonneg hLpos.le ht0)).trans_eq (mul_comm _ _)
  have hjt1 : (j : ℝ) / (L : ℝ) ≤ t := (div_le_iff₀ hLpos).mpr (hj_le_floor.trans hfloor_le)
  have hjt2 : t ≤ ((j + 1 : ℕ) : ℝ) / (L : ℝ) := by
    rw [le_div_iff₀ hLpos]
    dsimp only [j]
    by_cases hfl : Nat.floor ((L : ℝ) * t) ≤ L - 1
    · rw [min_eq_left hfl, mul_comm]; push_cast; exact (Nat.lt_floor_add_one ((L : ℝ) * t)).le
    · rw [min_eq_right (by omega), show L - 1 + 1 = L by omega]
      exact mul_le_of_le_one_left hLpos.le ht1
  exact ⟨hj_lt, hjt1, hjt2⟩

/-- At every grid node `j / (w.length - 1)`, `plInterp w N` equals `w[j] / N`. -/
lemma plInterp_grid {w : List ℕ} (hw_ne : w ≠ []) (hL : 2 ≤ w.length) (N : ℕ)
    {j : ℕ} (hj : j ≤ w.length - 1) :
    plInterp w N ((j : ℝ) / ((w.length - 1 : ℕ) : ℝ)) = (w[j]'(by omega) : ℝ) / N := by
  have hLpos : (0 : ℝ) < ((w.length - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  by_cases hjlt : j < w.length - 1
  · have hseg := plInterp_segment hw_ne hL N hjlt (t := (j : ℝ) / ((w.length - 1 : ℕ) : ℝ))
      le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hLpos.le)
    have hu0 : ((w.length - 1 : ℕ) : ℝ) * ((j : ℝ) / ((w.length - 1 : ℕ) : ℝ)) - j = 0 := by
      field_simp [hLpos.ne']; ring
    rcases hseg with ⟨_, _, heq⟩; rw [hu0] at heq; simpa using heq
  · have hjeq : j = w.length - 1 := by omega
    subst hjeq
    have hjm1 : w.length - 2 < w.length - 1 := by omega
    have hjm1_succ : w.length - 2 + 1 = w.length - 1 := by omega
    have ht1 : ((w.length - 2 : ℕ) : ℝ) / ((w.length - 1 : ℕ) : ℝ) ≤
        ((w.length - 1 : ℕ) : ℝ) / ((w.length - 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (by omega : w.length - 2 ≤ w.length - 1))
        hLpos.le
    have ht2 : ((w.length - 1 : ℕ) : ℝ) / ((w.length - 1 : ℕ) : ℝ) ≤
        ((w.length - 2 + 1 : ℕ) : ℝ) / ((w.length - 1 : ℕ) : ℝ) := by rw [hjm1_succ]
    have hseg := plInterp_segment hw_ne hL N hjm1 ht1 ht2
    have hu1 : ((w.length - 1 : ℕ) : ℝ) *
        (((w.length - 1 : ℕ) : ℝ) / ((w.length - 1 : ℕ) : ℝ)) - ((w.length - 2 : ℕ) : ℝ) = 1 := by
      have hcast : ((w.length - 1 : ℕ) : ℝ) - ((w.length - 2 : ℕ) : ℝ) = 1 := by
        rw [show w.length - 1 = (w.length - 2) + 1 by omega]; push_cast; ring
      field_simp [hLpos.ne']; linarith
    rcases hseg with ⟨_, _, heq⟩; rw [hu1] at heq; simpa [hjm1_succ] using heq

/-- If all entries of `w` lie in `[0, N]` (`1 ≤ N`), then `plInterp w N` maps `[0, 1]` into
`[0, 1]`. -/
lemma plInterp_mem_unitInterval {w : List ℕ} (hw_ne : w ≠ []) (hL : 2 ≤ w.length)
    {N : ℕ} (hN : 1 ≤ N) (hbd : ∀ x ∈ w, x ≤ N) {t : ℝ} (ht : t ∈ unitInterval) :
    plInterp w N t ∈ unitInterval := by
  obtain ⟨hj_lt, hjt1, hjt2⟩ := exists_grid_interval (w.length - 1) (by omega) ht.1 ht.2
  set j := min (Nat.floor (((w.length - 1 : ℕ) : ℝ) * t)) (w.length - 1 - 1)
  obtain ⟨hu1, hu2, heq⟩ := plInterp_segment hw_ne hL N hj_lt hjt1 hjt2
  rw [heq]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : (w[j]'(by omega) : ℝ) / N ∈ unitInterval :=
    ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le,
      (div_le_one hNpos).mpr (by exact_mod_cast hbd _ (List.getElem_mem (by omega)))⟩
  have h2 : (w[j + 1]'(by omega) : ℝ) / N ∈ unitInterval :=
    ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le,
      (div_le_one hNpos).mpr (by exact_mod_cast hbd _ (List.getElem_mem (by omega)))⟩
  exact ⟨by nlinarith [h1.1, h2.1], by nlinarith [h1.2, h2.2]⟩

/-- The piecewise-linear interval map `unitInterval → unitInterval` induced by a finite walk `w`
with values in `{0, …, N}`. -/
noncomputable def plWalkMap (w : List ℕ) (N : ℕ) (hw_ne : w ≠ []) (hL : 2 ≤ w.length)
    (hN : 1 ≤ N) (hbd : ∀ x ∈ w, x ≤ N) : unitInterval → unitInterval :=
  fun t => ⟨plInterp w N t, plInterp_mem_unitInterval hw_ne hL hN hbd t.2⟩

@[simp]
lemma coe_plWalkMap (w : List ℕ) (N : ℕ) (hw_ne : w ≠ []) (hL : 2 ≤ w.length)
    (hN : 1 ≤ N) (hbd : ∀ x ∈ w, x ≤ N) (t : unitInterval) :
    (plWalkMap w N hw_ne hL hN hbd t : ℝ) = plInterp w N t := rfl

/-- `plWalkMap` is continuous on `unitInterval`. -/
@[continuity, fun_prop]
lemma continuous_plWalkMap (w : List ℕ) (N : ℕ) (hw_ne : w ≠ []) (hL : 2 ≤ w.length)
    (hN : 1 ≤ N) (hbd : ∀ x ∈ w, x ≤ N) :
    Continuous (plWalkMap w N hw_ne hL hN hbd) :=
  Continuous.subtype_mk ((continuous_plInterp w N).comp continuous_subtype_val) _

/-- Value of `plWalkMap` at `0` when `w[0] = 0`. -/
lemma plWalkMap_zero {w : List ℕ} {N : ℕ} (hw_ne : w ≠ []) (hL : 2 ≤ w.length)
    (hN : 1 ≤ N) (hbd : ∀ x ∈ w, x ≤ N)
    (hw0 : w[0]'(List.length_pos_of_ne_nil hw_ne) = 0) :
    plWalkMap w N hw_ne hL hN hbd 0 = 0 := by
  ext
  have h0 : ((0 : unitInterval) : ℝ) = ((0 : ℕ) : ℝ) / ((w.length - 1 : ℕ) : ℝ) := by simp
  rw [coe_plWalkMap, h0, plInterp_grid hw_ne hL N (Nat.zero_le _), hw0]
  simp

/-- Value of `plWalkMap` at `1` when `w[w.length - 1] = N`. -/
lemma plWalkMap_one {w : List ℕ} {N : ℕ} (hw_ne : w ≠ []) (hL : 2 ≤ w.length)
    (hN : 1 ≤ N) (hbd : ∀ x ∈ w, x ≤ N)
    (hwlast : w[w.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hw_ne) Nat.one_pos) = N) :
    plWalkMap w N hw_ne hL hN hbd 1 = 1 := by
  ext
  have hLpos : ((w.length - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ((1 : unitInterval) : ℝ) =
      ((w.length - 1 : ℕ) : ℝ) / ((w.length - 1 : ℕ) : ℝ) := by
    change (1 : ℝ) = _; exact (div_self hLpos).symm
  have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc (plWalkMap w N hw_ne hL hN hbd 1 : ℝ)
      = plInterp w N (((w.length - 1 : ℕ) : ℝ) / ((w.length - 1 : ℕ) : ℝ)) := by
          rw [coe_plWalkMap, h1]
    _ = (w[w.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hw_ne) Nat.one_pos) : ℝ) / N :=
          plInterp_grid hw_ne hL N le_rfl
    _ = (N : ℝ) / N := by rw [hwlast]
    _ = ((1 : unitInterval) : ℝ) := by change (N : ℝ) / N = 1; exact div_self hNpos

/-- `plWalkMap` is surjective onto `unitInterval` whenever `w[0] = 0` and `w[w.length - 1] = N`. -/
theorem surjective_plWalkMap {w : List ℕ} {N : ℕ} (hw_ne : w ≠ []) (hL : 2 ≤ w.length)
    (hN : 1 ≤ N) (hbd : ∀ x ∈ w, x ≤ N)
    (hw0 : w[0]'(List.length_pos_of_ne_nil hw_ne) = 0)
    (hwlast : w[w.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hw_ne) Nat.one_pos) = N) :
    Function.Surjective (plWalkMap w N hw_ne hL hN hbd) := by
  intro y
  have h0 : plInterp w N 0 = 0 := by
    simpa [coe_plWalkMap] using congrArg Subtype.val (plWalkMap_zero hw_ne hL hN hbd hw0)
  have h1 : plInterp w N 1 = 1 := by
    simpa [coe_plWalkMap] using congrArg Subtype.val (plWalkMap_one hw_ne hL hN hbd hwlast)
  have hy : (y : ℝ) ∈ Set.Icc (plInterp w N 0) (plInterp w N 1) := by rw [h0, h1]; exact y.2
  obtain ⟨t, ht, hft⟩ :=
    intermediate_value_Icc zero_le_one (continuous_plInterp w N).continuousOn hy
  exact ⟨⟨t, ht⟩, Subtype.ext hft⟩

private lemma plInterp_segment_dist_le {w : List ℕ} (hw_ne : w ≠ []) (hL : 2 ≤ w.length)
    {N : ℕ} (hN : 1 ≤ N)
    (hstep : ∀ ⦃k : ℕ⦄ (hk : k + 1 < w.length),
      Int.natAbs ((w[k]'(by omega) : ℤ) - (w[k + 1]'hk : ℤ)) ≤ 1)
    {j : ℕ} (hj : j < w.length - 1) {t : ℝ}
    (ht1 : (j : ℝ) / ((w.length - 1 : ℕ) : ℝ) ≤ t)
    (ht2 : t ≤ ((j + 1 : ℕ) : ℝ) / ((w.length - 1 : ℕ) : ℝ)) :
    |plInterp w N t - (w[j]'(by omega) : ℝ) / N| ≤ 1 / (N : ℝ) ∧
      |plInterp w N t - (w[j + 1]'(by omega) : ℝ) / N| ≤ 1 / (N : ℝ) := by
  obtain ⟨hu1, hu2, heq⟩ := plInterp_segment hw_ne hL N hj ht1 ht2
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hs := hstep (k := j) (by omega)
  have hstep_r : |(w[j + 1]'(by omega) : ℝ) - (w[j]'(by omega) : ℝ)| ≤ 1 := by
    have h1z : |(w[j + 1]'(by omega) : ℤ) - (w[j]'(by omega) : ℤ)| ≤ 1 := by
      have hs' : (Int.natAbs ((w[j]'(by omega) : ℤ) - (w[j + 1]'(by omega) : ℤ)) : ℤ) ≤ 1 :=
        Int.ofNat_le.mpr hs
      rw [← Int.abs_eq_natAbs, abs_sub_comm] at hs'
      exact hs'
    exact_mod_cast h1z
  have hdiv : |((w[j + 1]'(by omega) : ℝ) - (w[j]'(by omega) : ℝ)) / N| ≤ 1 / (N : ℝ) := by
    rw [abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right hstep_r hNpos.le
  set u := ((w.length - 1 : ℕ) : ℝ) * t - j
  have hdiff1 : plInterp w N t - (w[j]'(by omega) : ℝ) / N =
      u * (((w[j + 1]'(by omega) : ℝ) - (w[j]'(by omega) : ℝ)) / N) := by rw [heq]; ring
  have hdiff2 : plInterp w N t - (w[j + 1]'(by omega) : ℝ) / N =
      -(1 - u) * (((w[j + 1]'(by omega) : ℝ) - (w[j]'(by omega) : ℝ)) / N) := by rw [heq]; ring
  constructor
  · rw [hdiff1, abs_mul, abs_of_nonneg hu1]
    calc u * |((w[j + 1]'(by omega) : ℝ) - (w[j]'(by omega) : ℝ)) / N|
        ≤ 1 * (1 / (N : ℝ)) := mul_le_mul hu2 hdiv (abs_nonneg _) zero_le_one
      _ = 1 / (N : ℝ) := one_mul _
  · rw [hdiff2, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr hu2)]
    calc (1 - u) * |((w[j + 1]'(by omega) : ℝ) - (w[j]'(by omega) : ℝ)) / N|
        ≤ 1 * (1 / (N : ℝ)) := mul_le_mul (by linarith) hdiv (abs_nonneg _) zero_le_one
      _ = 1 / (N : ℝ) := one_mul _

/-- If `w` has unit steps and is `1`-crooked, then `plWalkMap w N` is `ε`-crooked for every
`ε > 2 / N`. -/
theorem isCrooked_plWalkMap {w : List ℕ} (hw_ne : w ≠ []) (hL : 2 ≤ w.length)
    {N : ℕ} (hN : 1 ≤ N) (hbd : ∀ x ∈ w, x ≤ N)
    (hstep : ∀ ⦃k : ℕ⦄ (hk : k + 1 < w.length),
      Int.natAbs ((w[k]'(by omega) : ℤ) - (w[k + 1]'hk : ℤ)) ≤ 1)
    (hcrook : TopologicalSpace.IsCrookedWalk w) {ε : ℝ} (hε : 2 / (N : ℝ) < ε) :
    IsCrooked (plWalkMap w N hw_ne hL hN hbd) ε := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨lt_trans (div_pos (by norm_num) hNpos) hε, fun a b hab => ?_⟩
  set L := w.length - 1
  have hL1 : 1 ≤ L := by omega
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL1
  let i := min (Nat.floor ((L : ℝ) * a)) (L - 1)
  let j := min (Nat.floor ((L : ℝ) * b)) (L - 1)
  obtain ⟨hi_lt, hia1, hia2⟩ := exists_grid_interval L hL1 a.2.1 a.2.2
  obtain ⟨hj_lt, hjb1, hjb2⟩ := exists_grid_interval L hL1 b.2.1 b.2.2
  change i < L at hi_lt
  change (i : ℝ) / (L : ℝ) ≤ (a : ℝ) at hia1
  change (a : ℝ) ≤ ((i + 1 : ℕ) : ℝ) / (L : ℝ) at hia2
  change j < L at hj_lt
  change (j : ℝ) / (L : ℝ) ≤ (b : ℝ) at hjb1
  change (b : ℝ) ≤ ((j + 1 : ℕ) : ℝ) / (L : ℝ) at hjb2
  have hij : i ≤ j :=
    min_le_min_right (L - 1) (Nat.floor_mono (mul_le_mul_of_nonneg_left hab hLpos.le))
  obtain ⟨hfa1, hfa2⟩ := plInterp_segment_dist_le hw_ne hL hN hstep hi_lt hia1 hia2
  obtain ⟨hfb1, _⟩ := plInterp_segment_dist_le hw_ne hL hN hstep hj_lt hjb1 hjb2
  have h2lt : 1 / (N : ℝ) + 1 / (N : ℝ) < ε := by
    rwa [show 1 / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) by ring]
  rcases Nat.eq_or_lt_of_le hij with heq | hij_lt
  · have hfb1' : |plInterp w N b - (w[i]'(by omega) : ℝ) / N| ≤ 1 / (N : ℝ) := by
      simpa only [heq] using hfb1
    have htri : |plInterp w N a - plInterp w N b| ≤
        |plInterp w N a - (w[i]'(by omega) : ℝ) / N| +
          |plInterp w N b - (w[i]'(by omega) : ℝ) / N| := by
      rw [abs_sub_comm (plInterp w N b) ((w[i]'(by omega) : ℝ) / N)]
      simpa only [sub_add_sub_cancel] using
        abs_add_le (plInterp w N a - (w[i]'(by omega) : ℝ) / N)
          ((w[i]'(by omega) : ℝ) / N - plInterp w N b)
    refine ⟨a, a, le_rfl, le_rfl, hab, ?_, ?_⟩
    · simp only [coe_plWalkMap]
      exact (htri.trans (add_le_add hfa1 hfb1')).trans_lt h2lt
    · simp only [coe_plWalkMap, sub_self, abs_zero]
      exact lt_trans (div_pos (by norm_num) hNpos) hε
  · let i₀ : Fin w.length := ⟨i + 1, by omega⟩
    let j₀ : Fin w.length := ⟨j, by omega⟩
    have hbd1 : |plInterp w N a - (w[i₀] : ℝ) / N| ≤ 1 / (N : ℝ) := hfa2
    have hbd2 : |plInterp w N b - (w[j₀] : ℝ) / N| ≤ 1 / (N : ℝ) := hfb1
    obtain ⟨r, s, hir, hrs, hsj, hr, hs⟩ :=
      hcrook (i := i₀) (j := j₀) (by change i + 1 ≤ j; omega)
    change i + 1 ≤ r.1 at hir
    change s.1 ≤ j at hsj
    have hr_le : r.1 ≤ L := by have := r.isLt; omega
    have hs_le : s.1 ≤ L := by have := s.isLt; omega
    let c : unitInterval := ⟨(r.1 : ℝ) / (L : ℝ),
      div_nonneg (Nat.cast_nonneg _) hLpos.le, (div_le_one hLpos).mpr (by exact_mod_cast hr_le)⟩
    let d : unitInterval := ⟨(s.1 : ℝ) / (L : ℝ),
      div_nonneg (Nat.cast_nonneg _) hLpos.le, (div_le_one hLpos).mpr (by exact_mod_cast hs_le)⟩
    refine ⟨c, d, hia2.trans (div_le_div_of_nonneg_right (by exact_mod_cast hir) hLpos.le),
      div_le_div_of_nonneg_right (by exact_mod_cast (hrs : r.1 ≤ s.1)) hLpos.le,
      (div_le_div_of_nonneg_right (by exact_mod_cast hsj) hLpos.le).trans hjb1, ?_, ?_⟩
    · simp only [coe_plWalkMap]
      rw [plInterp_grid hw_ne hL N hr_le]
      have hr_z : |(w[r] : ℤ) - (w[j₀] : ℤ)| ≤ 1 := by
        have : (Int.natAbs ((w[r] : ℤ) - (w[j₀] : ℤ)) : ℤ) ≤ 1 := Int.ofNat_le.mpr hr
        rwa [← Int.abs_eq_natAbs] at this
      have hwrj : |(w[r] : ℝ) / N - (w[j₀] : ℝ) / N| ≤ 1 / (N : ℝ) := by
        rw [← sub_div, abs_div, abs_of_pos hNpos]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hr_z) hNpos.le
      have htri' : |(w[r] : ℝ) / N - plInterp w N b| ≤
          |(w[r] : ℝ) / N - (w[j₀] : ℝ) / N| + |(w[j₀] : ℝ) / N - plInterp w N b| := by
        simpa only [sub_add_sub_cancel] using
          abs_add_le ((w[r] : ℝ) / N - (w[j₀] : ℝ) / N) ((w[j₀] : ℝ) / N - plInterp w N b)
      rw [abs_sub_comm ((w[j₀] : ℝ) / N) (plInterp w N b)] at htri'
      exact (htri'.trans (add_le_add hwrj hbd2)).trans_lt h2lt
    · simp only [coe_plWalkMap]
      rw [plInterp_grid hw_ne hL N hs_le]
      have hs_z : |(w[s] : ℤ) - (w[i₀] : ℤ)| ≤ 1 := by
        have : (Int.natAbs ((w[s] : ℤ) - (w[i₀] : ℤ)) : ℤ) ≤ 1 := Int.ofNat_le.mpr hs
        rwa [← Int.abs_eq_natAbs] at this
      have hwsi : |(w[s] : ℝ) / N - (w[i₀] : ℝ) / N| ≤ 1 / (N : ℝ) := by
        rw [← sub_div, abs_div, abs_of_pos hNpos]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hs_z) hNpos.le
      have htri' : |(w[s] : ℝ) / N - plInterp w N a| ≤
          |(w[s] : ℝ) / N - (w[i₀] : ℝ) / N| + |(w[i₀] : ℝ) / N - plInterp w N a| := by
        simpa only [sub_add_sub_cancel] using
          abs_add_le ((w[s] : ℝ) / N - (w[i₀] : ℝ) / N) ((w[i₀] : ℝ) / N - plInterp w N a)
      rw [abs_sub_comm ((w[i₀] : ℝ) / N) (plInterp w N a)] at htri'
      exact (htri'.trans (add_le_add hwsi hbd1)).trans_lt h2lt

/-- Explicit piecewise-linear crooked surjection on `unitInterval`, mapping `0 ↦ id` and
`N + 1 ↦ plWalkMap (crookedWalk (N + 1)) (N + 1)`. -/
noncomputable def crookedMap : ℕ → unitInterval → unitInterval
  | 0 => id
  | N + 1 =>
    plWalkMap (TopologicalSpace.crookedWalk (N + 1)) (N + 1)
      (TopologicalSpace.crookedWalk_nonempty (N + 1))
      (TopologicalSpace.two_le_length_crookedWalk (Nat.succ_le_succ (Nat.zero_le N)))
      (Nat.succ_pos N)
      (TopologicalSpace.crookedWalk_mem_le (N + 1))

/-- `crookedMap N` fixes `0`. -/
lemma crookedMap_zero : ∀ N : ℕ, crookedMap N 0 = 0
  | 0 => rfl
  | N + 1 => plWalkMap_zero
      (TopologicalSpace.crookedWalk_nonempty (N + 1))
      (TopologicalSpace.two_le_length_crookedWalk (Nat.succ_le_succ (Nat.zero_le N)))
      (Nat.succ_pos N)
      (TopologicalSpace.crookedWalk_mem_le (N + 1))
      (TopologicalSpace.crookedWalk_getElem_zero (N + 1))

/-- `crookedMap N` fixes `1`. -/
lemma crookedMap_one : ∀ N : ℕ, crookedMap N 1 = 1
  | 0 => rfl
  | N + 1 => plWalkMap_one
      (TopologicalSpace.crookedWalk_nonempty (N + 1))
      (TopologicalSpace.two_le_length_crookedWalk (Nat.succ_le_succ (Nat.zero_le N)))
      (Nat.succ_pos N)
      (TopologicalSpace.crookedWalk_mem_le (N + 1))
      (TopologicalSpace.crookedWalk_getElem_last (N + 1))

/-- `crookedMap N` is continuous on `unitInterval`. -/
@[continuity, fun_prop]
lemma continuous_crookedMap : ∀ N : ℕ, Continuous (crookedMap N)
  | 0 => continuous_id
  | N + 1 => continuous_plWalkMap (TopologicalSpace.crookedWalk (N + 1)) (N + 1)
      (TopologicalSpace.crookedWalk_nonempty (N + 1))
      (TopologicalSpace.two_le_length_crookedWalk (Nat.succ_le_succ (Nat.zero_le N)))
      (Nat.succ_pos N)
      (TopologicalSpace.crookedWalk_mem_le (N + 1))

/-- `crookedMap N` is surjective onto `unitInterval`. -/
theorem surjective_crookedMap : ∀ N : ℕ, Function.Surjective (crookedMap N)
  | 0 => Function.surjective_id
  | N + 1 => surjective_plWalkMap
      (TopologicalSpace.crookedWalk_nonempty (N + 1))
      (TopologicalSpace.two_le_length_crookedWalk (Nat.succ_le_succ (Nat.zero_le N)))
      (Nat.succ_pos N)
      (TopologicalSpace.crookedWalk_mem_le (N + 1))
      (TopologicalSpace.crookedWalk_getElem_zero (N + 1))
      (TopologicalSpace.crookedWalk_getElem_last (N + 1))

/-- `crookedMap (N + 1)` is `(3 / (N + 1))`-crooked. -/
theorem isCrooked_crookedMap (N : ℕ) :
    IsCrooked (crookedMap (N + 1)) (3 / ((N + 1 : ℕ) : ℝ)) := by
  have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
  simpa only [crookedMap] using isCrooked_plWalkMap
    (TopologicalSpace.crookedWalk_nonempty (N + 1))
    (TopologicalSpace.two_le_length_crookedWalk (Nat.succ_le_succ (Nat.zero_le N)))
    (Nat.succ_pos N)
    (TopologicalSpace.crookedWalk_mem_le (N + 1))
    (TopologicalSpace.crookedWalk_step_le_one (N + 1))
    (TopologicalSpace.isCrookedWalk_crookedWalk (N + 1))
    (div_lt_div_of_pos_right (by norm_num) hNpos)

/-- For every `ε > 0`, there exists a continuous surjection `f : unitInterval → unitInterval`
fixing `0` and `1` that is `ε`-crooked. -/
theorem exists_crookedMap (ε : ℝ) (hε : 0 < ε) :
    ∃ f : unitInterval → unitInterval,
      Continuous f ∧ Function.Surjective f ∧ f 0 = 0 ∧ f 1 = 1 ∧ IsCrooked f ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (3 / ε)
  have hNpos : 0 < N := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero] at hN
    exact absurd hN (not_lt.mpr (div_pos (by norm_num) hε).le)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hNpos.ne'
  refine ⟨crookedMap (m + 1), continuous_crookedMap (m + 1), surjective_crookedMap (m + 1),
    crookedMap_zero (m + 1), crookedMap_one (m + 1), ?_⟩
  have hm_gt : 3 / ε < ((m + 1 : ℕ) : ℝ) := by
    rw [← Nat.succ_eq_add_one, ← hm]; exact hN
  have h3le : 3 ≤ ε * ((m + 1 : ℕ) : ℝ) := by
    rw [mul_comm]; exact ((div_lt_iff₀ hε).mp hm_gt).le
  have hle : 3 / ((m + 1 : ℕ) : ℝ) ≤ ε :=
    (div_le_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos m))).mpr h3le
  exact (isCrooked_crookedMap m).mono hle

/-- Positive witness: `id : unitInterval → unitInterval` is `2`-crooked. -/
theorem isCrooked_id_two : IsCrooked id 2 := by
  refine ⟨by norm_num, fun a b hab => ?_⟩
  refine ⟨a, a, le_rfl, le_rfl, hab, ?_, ?_⟩
  · simp only [id_eq]
    have hab' : (a : ℝ) ≤ (b : ℝ) := hab
    have hbd : |(a : ℝ) - (b : ℝ)| ≤ 1 := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab')]
      linarith [a.2.1, b.2.2]
    linarith
  · simp only [id_eq, sub_self, abs_zero]; norm_num

/-- Sharp negative witness: `id : unitInterval → unitInterval` is not `ε`-crooked for any
`ε ≤ 1 / 2`. -/
theorem not_isCrooked_id_of_le_half {ε : ℝ} (hε : ε ≤ 1 / 2) :
    ¬ IsCrooked id ε := by
  intro h
  obtain ⟨c, d, _, hcd, _, hc, hd⟩ := h.2 (zero_le_one : (0 : unitInterval) ≤ 1)
  change |(c : ℝ) - 1| < ε at hc
  change |(d : ℝ) - 0| < ε at hd
  have hc' : 1 - ε < (c : ℝ) := by linarith [(abs_lt.mp hc).1]
  have hd' : (d : ℝ) < ε := by linarith [(abs_lt.mp hd).2]
  have hcd' : (c : ℝ) ≤ (d : ℝ) := hcd
  linarith

/-- Negative witness: `id : unitInterval → unitInterval` is not `(1 / 2)`-crooked. -/
theorem not_isCrooked_id_one_half : ¬ IsCrooked id (1 / 2) :=
  not_isCrooked_id_of_le_half le_rfl

/-- Negative witness: `id : unitInterval → unitInterval` is not `(1 / 3)`-crooked. -/
theorem not_isCrooked_id_one_third : ¬ IsCrooked id (1 / 3) :=
  not_isCrooked_id_of_le_half (by norm_num)

end CrookedMaps

end Metric
