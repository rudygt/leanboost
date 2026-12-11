module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Adapted

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Uniform Moment Bounds for Adapted Processes with Negative Drift

We prove the theorem of Pemantle and Rosenthal (1999) establishing uniform `L^r` moment bounds
(`0 < r < p - 1`) for nonnegative discrete-time adapted processes `(X n)` that experience uniformly
negative conditional drift `P[X (n + 1) - X n | ℱ n] ≤ -α` above a threshold `β > 0` and have
uniformly bounded conditional `p`-th increment moments `P[|X (n + 1) - X n| ^ p | ℱ n] ≤ θ`
(`2 < p`).

The proof proceeds in three stages under standard Lean axioms:
1. A deterministic Taylor and large-jump inequality bounding `(x + d) ^ s - x ^ s` (`1 < s < p`)
   by `s * x ^ (s - 1) * d + C₁ * x ^ (s - 2) * d ^ 2 + C₂ * x ^ (s - p) * |d| ^ p`.
2. An excursion supermartingale inequality for `Z a d = X (a + d) + (α / 2) * d` stopped upon
   exiting `(B, ∞)` (`B` large), combined with a last-exit decomposition across `[0, n]` and
   summability of `(1 + (α / 2) * d) ^ (-(s - r))` for `s = (r + 1 + p) / 2` (`1 < s - r`).
3. Non-vacuity and sharpness witnesses demonstrating genuine stochastic excursions above and below
   `β` as well as necessity of controlling the initial state `X 0`.

## Main declarations

* `ProbabilityTheory.rpow_add_sub_le_linear_add_sq_add_abs_rpow`
* `ProbabilityTheory.integrable_sub_of_integrable_abs_sub_rpow`,
  `ProbabilityTheory.integrable_rpow_of_integrable_rpow_zero_and_inc`
* `ProbabilityTheory.exists_uniform_rpow_moment_bound_of_neg_drift_of_integral_le`,
  `ProbabilityTheory.exists_uniform_rpow_moment_bound_of_neg_drift`,
  `ProbabilityTheory.exists_uniform_rpow_moment_bound_of_neg_drift_of_ae_le`,
  `ProbabilityTheory.exists_uniform_rpow_moment_bound_of_neg_drift_zero`
* `ProbabilityTheory.exists_nontrivial_neg_drift_rpow_moment_witness`,
  `ProbabilityTheory.exists_initial_moment_gt_of_neg_drift`

## Source notes

None.
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Deterministic power increment inequality -/

section PowerIncrement

private lemma rpow_neg_le_two_rpow_mul_of_half_lt {x y q : ℝ} (hx : 0 < x) (hxy : x / 2 < y)
    (hq : 0 < q) : y ^ (-q) ≤ (2 : ℝ) ^ q * x ^ (-q) := by
  have hy : 0 < y := by linarith
  have hpow : x ^ q / (2 : ℝ) ^ q ≤ y ^ q :=
    Real.div_rpow hx.le (by norm_num : (0 : ℝ) ≤ 2) q ▸
      Real.rpow_le_rpow (by positivity) hxy.le hq.le
  rw [Real.rpow_neg hy.le, Real.rpow_neg hx.le, ← div_eq_mul_inv, ← inv_div]
  exact inv_anti₀ (by positivity) hpow

private lemma rpow_add_sub_le_of_abs_le_half {s x d : ℝ} (hs : 1 < s) (hx : 0 < x)
    (hd : |d| ≤ x / 2) :
    (x + d) ^ s - x ^ s - s * x ^ (s - 1) * d ≤
      ((1 / 2) * s * (s - 1) * max ((3 / 2 : ℝ) ^ (s - 2)) ((1 / 2 : ℝ) ^ (s - 2))) *
        x ^ (s - 2) * d ^ 2 := by
  let M : ℝ := max ((3 / 2 : ℝ) ^ (s - 2)) ((1 / 2 : ℝ) ^ (s - 2))
  let K : ℝ := s * (s - 1) * M * x ^ (s - 2) * d ^ 2
  let Φ : ℝ → ℝ := fun t ↦
    (x + t * d) ^ s - x ^ s - t * (s * x ^ (s - 1) * d) - (1 / 2) * K * t ^ 2
  let Φ' : ℝ → ℝ := fun t ↦ s * (x + t * d) ^ (s - 1) * d - s * x ^ (s - 1) * d - K * t
  let Φ'' : ℝ → ℝ := fun t ↦ s * (s - 1) * (x + t * d) ^ (s - 2) * d ^ 2 - K
  have hbounds : ∀ t ∈ Icc (0 : ℝ) 1, x / 2 ≤ x + t * d ∧ x + t * d ≤ 3 * x / 2 := by
    intro t ht
    have htd : |t * d| ≤ x / 2 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (abs_nonneg d)).trans (by linarith)
    rcases abs_le.mp htd with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩
  have hΦ_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Φ (Φ' t) t := by
    intro t ht
    have hpos : 0 < x + t * d := by linarith [(hbounds t ht).1]
    have hlin : HasDerivAt (fun u : ℝ ↦ x + u * d) d t := by
      simpa using ((hasDerivAt_id t).mul_const d).const_add x
    have h1 : HasDerivAt (fun u : ℝ ↦ (x + u * d) ^ s) (s * (x + t * d) ^ (s - 1) * d) t :=
      (hlin.rpow_const (p := s) (Or.inl hpos.ne')).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ u * (s * x ^ (s - 1) * d)) (s * x ^ (s - 1) * d) t := by
      simpa using (hasDerivAt_id t).mul_const (s * x ^ (s - 1) * d)
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * t) t := by
      simpa [sq] using ((hasDerivAt_id' t).fun_mul (hasDerivAt_id' t)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun u : ℝ ↦ (1 / 2) * K * u ^ 2) (K * t) t :=
      (hsq.const_mul ((1 / 2) * K)).congr_deriv (by ring)
    exact ((h1.sub_const (x ^ s)).sub h2).sub h3
  have hΦ'_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt Φ' (Φ'' t) t := by
    intro t ht
    have hpos : 0 < x + t * d := by linarith [(hbounds t ht).1]
    have hlin : HasDerivAt (fun u : ℝ ↦ x + u * d) d t := by
      simpa using ((hasDerivAt_id t).mul_const d).const_add x
    have h1 : HasDerivAt (fun u : ℝ ↦ s * (x + u * d) ^ (s - 1) * d)
        (s * (s - 1) * (x + t * d) ^ (s - 2) * d ^ 2) t :=
      (((hlin.rpow_const (p := s - 1) (Or.inl hpos.ne')).const_mul s).mul_const d).congr_deriv
        (by rw [show s - 1 - 1 = s - 2 by ring]; ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ K * u) K t := by
      simpa using (hasDerivAt_id t).const_mul K
    exact (h1.sub_const (s * x ^ (s - 1) * d)).sub h2
  have hΦ''_nonpos : ∀ t ∈ Icc (0 : ℝ) 1, Φ'' t ≤ 0 := by
    intro t ht
    rcases hbounds t ht with ⟨hlo, hhi⟩
    let rt : ℝ := (x + t * d) / x
    have hrt_lo : 1 / 2 ≤ rt := (le_div_iff₀ hx).mpr (by linarith)
    have hrt_hi : rt ≤ 3 / 2 := (div_le_iff₀ hx).mpr (by linarith)
    have hrt_pos : 0 < rt := by linarith
    have hdecomp : (x + t * d) ^ (s - 2) = rt ^ (s - 2) * x ^ (s - 2) := by
      rw [show x + t * d = rt * x from (div_mul_cancel₀ _ hx.ne').symm,
        Real.mul_rpow hrt_pos.le hx.le]
    have hrt_le : rt ^ (s - 2) ≤ M := by
      rcases le_or_gt 2 s with hs2 | hs2
      · exact (Real.rpow_le_rpow hrt_pos.le hrt_hi (by linarith)).trans (le_max_left _ _)
      · have hneg : s - 2 = -(2 - s) := by ring
        have hinv := inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) (2 - s))
          (Real.rpow_le_rpow (by norm_num) hrt_lo (by linarith))
        have hle : rt ^ (s - 2) ≤ (1 / 2 : ℝ) ^ (s - 2) := by
          rw [hneg, Real.rpow_neg hrt_pos.le, Real.rpow_neg (by norm_num)]
          exact hinv
        exact hle.trans (le_max_right _ _)
    have hfac : 0 ≤ s * (s - 1) * x ^ (s - 2) * d ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (Real.rpow_nonneg hx.le _)) (sq_nonneg d)
    dsimp only [Φ'', K]
    rw [hdecomp]
    nlinarith
  obtain ⟨c₁, hc₁, hslope₁⟩ := exists_deriv_eq_slope Φ zero_lt_one
    (fun t ht ↦ (hΦ_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hΦ_deriv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  have hc₁_sub : Icc 0 c₁ ⊆ Icc 0 1 := fun u hu ↦ ⟨hu.1, hu.2.trans hc₁.2.le⟩
  obtain ⟨c₂, hc₂, hslope₂⟩ := exists_deriv_eq_slope Φ' hc₁.1
    (fun t ht ↦ (hΦ'_deriv t (hc₁_sub ht)).continuousAt.continuousWithinAt)
    (fun t ht ↦
      (hΦ'_deriv t (hc₁_sub (Ioo_subset_Icc_self ht))).differentiableAt.differentiableWithinAt)
  rw [(hΦ_deriv c₁ (Ioo_subset_Icc_self hc₁)).deriv, show Φ 0 = 0 by simp [Φ],
    sub_zero, sub_zero, div_one] at hslope₁
  rw [(hΦ'_deriv c₂ (hc₁_sub (Ioo_subset_Icc_self hc₂))).deriv, show Φ' 0 = 0 by simp [Φ'],
    sub_zero, sub_zero] at hslope₂
  have heq : Φ'' c₂ * c₁ = Φ' c₁ := (eq_div_iff hc₁.1.ne').mp hslope₂
  have hΦ''_c₂ : Φ'' c₂ ≤ 0 := hΦ''_nonpos c₂ (hc₁_sub (Ioo_subset_Icc_self hc₂))
  have hΦ1 : Φ 1 ≤ 0 := by nlinarith [hc₁.1]
  simp only [Φ, K, M, one_mul, mul_one, one_pow] at hΦ1
  linarith

private lemma rpow_add_sub_le_of_half_lt_abs {s p x d : ℝ} (hs : 1 < s) (hsp : s < p)
    (hx : 0 < x) (hxd : 0 ≤ x + d) (hd : x / 2 < |d|) :
    (x + d) ^ s - x ^ s - s * x ^ (s - 1) * d ≤
      ((3 : ℝ) ^ s * (2 : ℝ) ^ (p - s) + s * (2 : ℝ) ^ (p - 1)) * x ^ (s - p) * |d| ^ p := by
  have hd_pos : 0 < |d| := by linarith
  have hterm1 : (x + d) ^ s ≤ (3 : ℝ) ^ s * (2 : ℝ) ^ (p - s) * x ^ (s - p) * |d| ^ p := by
    have h4 : |d| ^ (s - p) ≤ (2 : ℝ) ^ (p - s) * x ^ (s - p) := by
      simpa [neg_sub] using rpow_neg_le_two_rpow_mul_of_half_lt hx hd (by linarith : 0 < p - s)
    calc
      (x + d) ^ s ≤ (3 * |d|) ^ s :=
        Real.rpow_le_rpow hxd (by linarith [le_abs_self d]) (by linarith)
      _ = (3 : ℝ) ^ s * (|d| ^ (s - p) * |d| ^ p) := by
        rw [Real.mul_rpow (by norm_num) hd_pos.le, ← Real.rpow_add hd_pos]
        ring_nf
      _ ≤ (3 : ℝ) ^ s * (((2 : ℝ) ^ (p - s) * x ^ (s - p)) * |d| ^ p) := by gcongr
      _ = (3 : ℝ) ^ s * (2 : ℝ) ^ (p - s) * x ^ (s - p) * |d| ^ p := by ring
  have hterm2 : -s * x ^ (s - 1) * d ≤ s * (2 : ℝ) ^ (p - 1) * x ^ (s - p) * |d| ^ p := by
    have hxs1_pos : 0 < s * x ^ (s - 1) := mul_pos (by linarith) (Real.rpow_pos_of_pos hx _)
    have h2 : |d| = |d| ^ (1 - p) * |d| ^ p := by
      rw [← Real.rpow_add hd_pos, show (1 - p) + p = (1 : ℝ) by ring, Real.rpow_one]
    have h3 : |d| ^ (1 - p) ≤ (2 : ℝ) ^ (p - 1) * x ^ (1 - p) := by
      simpa [neg_sub] using rpow_neg_le_two_rpow_mul_of_half_lt hx hd (by linarith : 0 < p - 1)
    calc
      -s * x ^ (s - 1) * d ≤ s * x ^ (s - 1) * |d| := by nlinarith [neg_le_abs d]
      _ = s * x ^ (s - 1) * (|d| ^ (1 - p) * |d| ^ p) := by conv_lhs => rw [h2]
      _ ≤ s * x ^ (s - 1) * (((2 : ℝ) ^ (p - 1) * x ^ (1 - p)) * |d| ^ p) := by gcongr
      _ = s * (2 : ℝ) ^ (p - 1) * (x ^ (s - 1) * x ^ (1 - p)) * |d| ^ p := by ring
      _ = s * (2 : ℝ) ^ (p - 1) * x ^ (s - p) * |d| ^ p := by
        rw [← Real.rpow_add hx, show (s - 1) + (1 - p) = s - p by ring]
  linarith [Real.rpow_pos_of_pos hx s]

/-- Deterministic power increment inequality for `1 < s < p`: there exist constants `C₁ > 0` and
`C₂ > 0` depending only on `s` and `p` such that for every `x > 0` and `d : ℝ` with `0 ≤ x + d`,
`(x + d) ^ s - x ^ s ≤ s * x ^ (s - 1) * d + C₁ * x ^ (s - 2) * d ^ 2 + C₂ * x ^ (s - p) * |d| ^ p`.
-/
theorem rpow_add_sub_le_linear_add_sq_add_abs_rpow {s p : ℝ} (hs : 1 < s) (hsp : s < p) :
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ {x : ℝ} (d : ℝ), 0 < x → 0 ≤ x + d →
      (x + d) ^ s - x ^ s ≤
        s * x ^ (s - 1) * d + C₁ * x ^ (s - 2) * d ^ 2 + C₂ * x ^ (s - p) * |d| ^ p := by
  let C₁ : ℝ :=
    (1 / 2) * s * (s - 1) * max ((3 / 2 : ℝ) ^ (s - 2)) ((1 / 2 : ℝ) ^ (s - 2))
  let C₂ : ℝ := (3 : ℝ) ^ s * (2 : ℝ) ^ (p - s) + s * (2 : ℝ) ^ (p - 1)
  have hC₁ : 0 < C₁ := mul_pos (mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
    (lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) (le_max_left _ _))
  have hC₂ : 0 < C₂ := add_pos
    (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _))
    (mul_pos (by linarith) (Real.rpow_pos_of_pos (by norm_num) _))
  refine ⟨C₁, hC₁, C₂, hC₂, fun {x} d hx hxd ↦ ?_⟩
  rcases le_or_gt |d| (x / 2) with hd | hd
  · have hA := rpow_add_sub_le_of_abs_le_half hs hx hd
    have hnn : 0 ≤ C₂ * x ^ (s - p) * |d| ^ p :=
      mul_nonneg (mul_nonneg hC₂.le (Real.rpow_nonneg hx.le _)) (Real.rpow_nonneg (abs_nonneg d) _)
    dsimp only [C₁]
    linarith
  · have hB := rpow_add_sub_le_of_half_lt_abs hs hsp hx hxd hd
    have hnn : 0 ≤ C₁ * x ^ (s - 2) * d ^ 2 :=
      mul_nonneg (mul_nonneg hC₁.le (Real.rpow_nonneg hx.le _)) (sq_nonneg d)
    dsimp only [C₂]
    linarith

end PowerIncrement

/-! ### Moment integrability propagation -/

section Integrability

private lemma rpow_le_one_add_rpow_of_le {x q p : ℝ} (hx : 0 ≤ x) (hq : 0 ≤ q) (hqp : q ≤ p) :
    x ^ q ≤ 1 + x ^ p := by
  have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx p
  rcases le_or_gt x 1 with hx1 | hx1
  · rcases hq.eq_or_lt with rfl | _
    · simp [hxp]
    · linarith [Real.one_rpow q ▸ Real.rpow_le_rpow hx hx1 hq]
  · linarith [Real.rpow_le_rpow_of_exponent_le hx1.le hqp]

private lemma add_rpow_le_two_rpow_mul_add {a b q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hq : 0 ≤ q) :
    (a + b) ^ q ≤ (2 : ℝ) ^ q * (a ^ q + b ^ q) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h1 : (a + b) ^ q ≤ (2 : ℝ) ^ q * (max a b) ^ q :=
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (ha.trans (le_max_left a b)) ▸
      Real.rpow_le_rpow (by positivity) hmax hq
  have h3 : (max a b) ^ q ≤ a ^ q + b ^ q := by
    have haq : 0 ≤ a ^ q := Real.rpow_nonneg ha q
    have hbq : 0 ≤ b ^ q := Real.rpow_nonneg hb q
    rcases max_choice a b with h | h <;> rw [h] <;> linarith
  exact h1.trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg (by norm_num) q))

/-- On a finite measure space, if an adapted process `X` has `p`-integrable step increments
(`1 ≤ p`), then each step increment `X (n + 1) - X n` is `L^1`-integrable. -/
theorem integrable_sub_of_integrable_abs_sub_rpow {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {p : ℝ}
    (hp : 1 ≤ p) (hX_adapt : StronglyAdapted ℱ X)
    (hInc_int : ∀ n, Integrable (fun ω ↦ |X (n + 1) ω - X n ω| ^ p) P) (n : ℕ) :
    Integrable (fun ω ↦ X (n + 1) ω - X n ω) P := by
  have hsm : StronglyMeasurable (fun ω ↦ X (n + 1) ω - X n ω) :=
    ((hX_adapt (n + 1)).mono (ℱ.le (n + 1))).sub ((hX_adapt n).mono (ℱ.le n))
  refine ((integrable_const 1).add (hInc_int n)).mono' hsm.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  simpa using rpow_le_one_add_rpow_of_le (abs_nonneg _) zero_le_one hp

/-- On a finite measure space, if a nonnegative adapted process `X` satisfies `X 0 ∈ L^p` and
`|X (n + 1) - X n| ∈ L^p` (`0 ≤ p`), then `(X n) ^ q` is integrable for every `0 ≤ q ≤ p` and
every `n : ℕ`. -/
theorem integrable_rpow_of_integrable_rpow_zero_and_inc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {p q : ℝ}
    (hq0 : 0 ≤ q) (hqp : q ≤ p) (hX_adapt : StronglyAdapted ℱ X)
    (hX_nonneg : ∀ n ω, 0 ≤ X n ω)
    (hX0_int : Integrable (fun ω ↦ (X 0 ω) ^ p) P)
    (hInc_int : ∀ n, Integrable (fun ω ↦ |X (n + 1) ω - X n ω| ^ p) P) (n : ℕ) :
    Integrable (fun ω ↦ (X n ω) ^ q) P := by
  have hp0 : 0 ≤ p := hq0.trans hqp
  have hXp : ∀ m, Integrable (fun ω ↦ (X m ω) ^ p) P := by
    intro m
    induction m with
    | zero => exact hX0_int
    | succ m ih =>
      have hsm : StronglyMeasurable (fun ω ↦ (X (m + 1) ω) ^ p) :=
        (Real.continuous_rpow_const hp0).comp_stronglyMeasurable
          ((hX_adapt (m + 1)).mono (ℱ.le (m + 1)))
      refine ((ih.add (hInc_int m)).const_mul ((2 : ℝ) ^ p)).mono' hsm.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hX_nonneg (m + 1) ω) p)]
      have hle : X (m + 1) ω ≤ X m ω + |X (m + 1) ω - X m ω| := by
        linarith [le_abs_self (X (m + 1) ω - X m ω)]
      exact (Real.rpow_le_rpow (hX_nonneg (m + 1) ω) hle hp0).trans
        (add_rpow_le_two_rpow_mul_add (hX_nonneg m ω) (abs_nonneg _) hp0)
  have hsm_q : StronglyMeasurable (fun ω ↦ (X n ω) ^ q) :=
    (Real.continuous_rpow_const hq0).comp_stronglyMeasurable ((hX_adapt n).mono (ℱ.le n))
  refine ((integrable_const 1).add (hXp n)).mono' hsm_q.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hX_nonneg n ω) q), Pi.add_apply]
  exact rpow_le_one_add_rpow_of_le (hX_nonneg n ω) hq0 hqp

end Integrability

/-! ### Excursion supermartingale and last-exit decomposition -/

section ExcursionSupermartingale

private def stayAboveEvent {Ω : Type*} (B : ℝ) (X : ℕ → Ω → ℝ) (a : ℕ) : ℕ → Set Ω
  | 0 => univ
  | d + 1 => stayAboveEvent B X a d ∩ {ω | B < X (a + d) ω}

private noncomputable def excursionProc {Ω : Type*} (B γ : ℝ) (X : ℕ → Ω → ℝ) (a : ℕ) :
    ℕ → Ω → ℝ
  | 0, ω => X a ω
  | d + 1, ω => by
      classical
      exact if ω ∈ stayAboveEvent B X a (d + 1) then X (a + d + 1) ω + γ * ((d + 1 : ℕ) : ℝ)
        else excursionProc B γ X a d ω

private lemma measurableSet_stayAboveEvent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX_adapt : StronglyAdapted ℱ X) (B : ℝ) (a d m : ℕ)
    (hm : a + d ≤ m + 1) :
    MeasurableSet[ℱ m] (stayAboveEvent B X a d) := by
  induction d with
  | zero => exact MeasurableSet.univ
  | succ d ih =>
    have hX_meas : Measurable[ℱ m] (X (a + d)) :=
      ((hX_adapt (a + d)).mono (ℱ.mono (by omega))).measurable
    exact (ih (by omega)).inter (measurableSet_Ioi.preimage hX_meas)

private lemma stronglyMeasurable_excursionProc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} (hX_adapt : StronglyAdapted ℱ X) (B γ : ℝ)
    (a d : ℕ) :
    StronglyMeasurable[ℱ (a + d)] (excursionProc B γ X a d) := by
  classical
  induction d with
  | zero => simpa [excursionProc] using hX_adapt a
  | succ d ih =>
    have hE : MeasurableSet[ℱ (a + (d + 1))] (stayAboveEvent B X a (d + 1)) :=
      ℱ.mono (by omega) _ (measurableSet_stayAboveEvent hX_adapt B a (d + 1) (a + d) le_rfl)
    have h1 : StronglyMeasurable[ℱ (a + (d + 1))]
        (fun ω ↦ X (a + d + 1) ω + γ * ((d + 1 : ℕ) : ℝ)) := by
      have hX1 : StronglyMeasurable[ℱ (a + (d + 1))] (X (a + d + 1)) := by
        simpa [Nat.add_assoc] using hX_adapt (a + (d + 1))
      exact hX1.add stronglyMeasurable_const
    have heq : excursionProc B γ X a (d + 1) =
        (stayAboveEvent B X a (d + 1)).piecewise
          (fun ω ↦ X (a + d + 1) ω + γ * ((d + 1 : ℕ) : ℝ)) (excursionProc B γ X a d) := by
      ext ω; simp [excursionProc, Set.piecewise]
    rw [heq]
    exact StronglyMeasurable.piecewise hE h1 (ih.mono (ℱ.mono (by omega)))

private lemma excursionProc_nonneg {Ω : Type*} {X : ℕ → Ω → ℝ} (hX_nonneg : ∀ n ω, 0 ≤ X n ω)
    (B : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (a d : ℕ) (ω : Ω) :
    0 ≤ excursionProc B γ X a d ω := by
  classical
  induction d with
  | zero => exact hX_nonneg a ω
  | succ d ih =>
    simp only [excursionProc]
    split_ifs
    · have := hX_nonneg (a + d + 1) ω; positivity
    · exact ih

private lemma excursionProc_eq_of_mem_stayAboveEvent {Ω : Type*} (B γ : ℝ) (X : ℕ → Ω → ℝ)
    (a d : ℕ) {ω : Ω} (hω : ω ∈ stayAboveEvent B X a d) :
    excursionProc B γ X a d ω = X (a + d) ω + γ * (d : ℝ) := by
  classical
  cases d with
  | zero => simp [excursionProc]
  | succ d => simp only [excursionProc, hω, ↓reduceIte, Nat.add_assoc]

private lemma integrable_rpow_excursionProc {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ} {p q γ : ℝ} (B : ℝ)
    (hq0 : 0 ≤ q) (hqp : q ≤ p) (hγ : 0 ≤ γ) (hX_adapt : StronglyAdapted ℱ X)
    (hX_nonneg : ∀ n ω, 0 ≤ X n ω)
    (hX0_int : Integrable (fun ω ↦ (X 0 ω) ^ p) P)
    (hInc_int : ∀ n, Integrable (fun ω ↦ |X (n + 1) ω - X n ω| ^ p) P) (a d : ℕ) :
    Integrable (fun ω ↦ (excursionProc B γ X a d ω) ^ q) P := by
  classical
  have hp0 : 0 ≤ p := hq0.trans hqp
  have hZp : Integrable (fun ω ↦ (excursionProc B γ X a d ω) ^ p) P := by
    induction d with
    | zero =>
      exact integrable_rpow_of_integrable_rpow_zero_and_inc hp0 le_rfl hX_adapt hX_nonneg
        hX0_int hInc_int a
    | succ d ih =>
      have hsm : StronglyMeasurable (fun ω ↦ (excursionProc B γ X a (d + 1) ω) ^ p) :=
        (Real.continuous_rpow_const hp0).comp_stronglyMeasurable
          ((stronglyMeasurable_excursionProc hX_adapt B γ a (d + 1)).mono (ℱ.le _))
      have hX_int := integrable_rpow_of_integrable_rpow_zero_and_inc hp0 le_rfl hX_adapt
        hX_nonneg hX0_int hInc_int (a + d + 1)
      refine (ih.add ((hX_int.add (integrable_const ((γ * ((d + 1 : ℕ) : ℝ)) ^ p))).const_mul
        ((2 : ℝ) ^ p))).mono' hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
      have hnn := excursionProc_nonneg hX_nonneg B hγ a (d + 1) ω
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn p), Pi.add_apply, Pi.add_apply]
      have hZd_p : 0 ≤ (excursionProc B γ X a d ω) ^ p :=
        Real.rpow_nonneg (excursionProc_nonneg hX_nonneg B hγ a d ω) p
      have hrhs_nn : 0 ≤ (2 : ℝ) ^ p * ((X (a + d + 1) ω) ^ p + (γ * ((d + 1 : ℕ) : ℝ)) ^ p) :=
        mul_nonneg (Real.rpow_nonneg (by norm_num) p)
          (add_nonneg (Real.rpow_nonneg (hX_nonneg _ ω) p)
            (Real.rpow_nonneg (by positivity) p))
      simp only [excursionProc]
      split_ifs
      · linarith [add_rpow_le_two_rpow_mul_add (hX_nonneg (a + d + 1) ω)
          (by positivity : 0 ≤ γ * ((d + 1 : ℕ) : ℝ)) hp0]
      · linarith
  have hsm_q : StronglyMeasurable (fun ω ↦ (excursionProc B γ X a d ω) ^ q) :=
    (Real.continuous_rpow_const hq0).comp_stronglyMeasurable
      ((stronglyMeasurable_excursionProc hX_adapt B γ a d).mono (ℱ.le _))
  refine ((integrable_const 1).add hZp).mono' hsm_q.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  have hnn := excursionProc_nonneg hX_nonneg B hγ a d ω
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn q), Pi.add_apply]
  exact rpow_le_one_add_rpow_of_le hnn hq0 hqp

private lemma young_rpow_mul_le {u v b p : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hb0 : 0 < b)
    (hbp : b < p) (a : ℝ) :
    u ^ a * v ^ b ≤ ((p - b) / p) * u ^ (a * p / (p - b)) + (b / p) * v ^ p := by
  have hp_pos : 0 < p := by linarith
  have hpb_pos : 0 < p - b := by linarith
  have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := (p - b) / p) (w₂ := b / p)
    (p₁ := u ^ (a * p / (p - b))) (p₂ := v ^ p) (by positivity) (by positivity)
    (Real.rpow_nonneg hu _) (Real.rpow_nonneg hv _) (by field_simp; ring)
  have h1 : (u ^ (a * p / (p - b))) ^ ((p - b) / p) = u ^ a := by
    rw [← Real.rpow_mul hu]; congr 1; field_simp
  have h2 : (v ^ p) ^ (b / p) = v ^ b := by
    rw [← Real.rpow_mul hv]; congr 1; field_simp
  rwa [h1, h2] at hgm

private lemma stronglyMeasurable_clamped_rpow {Ω : Type*} {m : MeasurableSpace Ω} {Z : Ω → ℝ}
    {B : ℝ} (hB : 0 < B) (hZ : StronglyMeasurable[m] Z) (q : ℝ) :
    StronglyMeasurable[m] (fun ω ↦ (max B (Z ω)) ^ q) := by
  have hmax : StronglyMeasurable[m] (fun ω ↦ max B (Z ω)) := stronglyMeasurable_const.sup hZ
  rcases le_or_gt 0 q with hq | hq
  · exact (Real.continuous_rpow_const hq).comp_stronglyMeasurable hmax
  · have hpos : ∀ ω, 0 ≤ max B (Z ω) := fun ω ↦ hB.le.trans (le_max_left B (Z ω))
    have heq : (fun ω ↦ (max B (Z ω)) ^ q) = (fun ω ↦ ((max B (Z ω)) ^ (-q))⁻¹) := by
      ext ω; conv_lhs => rw [show q = -(-q) by ring, Real.rpow_neg (hpos ω)]
    rw [heq]
    exact (((Real.continuous_rpow_const (by linarith : 0 ≤ -q)).comp_stronglyMeasurable
      hmax).measurable.inv).stronglyMeasurable

private lemma drift_polynomial_nonpos_of_le {s p α C₁ C₂ θ_tilde B u : ℝ}
    (hs : 1 < s) (hp : 2 < p) (hα : 0 < α) (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hθ : 0 < θ_tilde)
    (hB1 : 1 ≤ B) (hB_large : 2 * (C₁ * (1 + θ_tilde) + C₂ * θ_tilde) / (s * α) ≤ B)
    (hu : B ≤ u) :
    -s * (α / 2) * u ^ (s - 1) + C₁ * (1 + θ_tilde) * u ^ (s - 2) +
      C₂ * θ_tilde * u ^ (s - p) ≤ 0 := by
  have hu1 : 1 ≤ u := hB1.trans hu
  have hu_pos : 0 < u := by linarith
  have hB_pos : 0 < B := by linarith
  have hus2 : u ^ (s - 2) = u ^ (s - 1) * u⁻¹ := by
    rw [show s - 2 = (s - 1) + (-1) by ring, Real.rpow_add hu_pos, Real.rpow_neg_one]
  have husp : u ^ (s - p) = u ^ (s - 1) * u ^ (1 - p) := by
    rw [show s - p = (s - 1) + (1 - p) by ring, Real.rpow_add hu_pos]
  have hu_inv : u⁻¹ ≤ B⁻¹ := inv_anti₀ hB_pos hu
  have hu_1p : u ^ (1 - p) ≤ B⁻¹ := by
    have hle : u ^ (1 - p) ≤ u ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    rw [Real.rpow_neg_one] at hle
    exact hle.trans hu_inv
  have hus1_pos : 0 < u ^ (s - 1) := Real.rpow_pos_of_pos hu_pos (s - 1)
  have hK_le : (C₁ * (1 + θ_tilde) + C₂ * θ_tilde) * B⁻¹ ≤ s * (α / 2) := by
    have hmul : 2 * (C₁ * (1 + θ_tilde) + C₂ * θ_tilde) ≤ B * (s * α) :=
      (div_le_iff₀ (by positivity : 0 < s * α)).mp hB_large
    rw [← div_eq_mul_inv, div_le_iff₀ hB_pos]
    linarith
  have h1 : C₁ * (1 + θ_tilde) * u⁻¹ ≤ C₁ * (1 + θ_tilde) * B⁻¹ :=
    mul_le_mul_of_nonneg_left hu_inv (by positivity)
  have h2 : C₂ * θ_tilde * u ^ (1 - p) ≤ C₂ * θ_tilde * B⁻¹ :=
    mul_le_mul_of_nonneg_left hu_1p (by positivity)
  rw [hus2, husp]
  nlinarith

private lemma setIntegral_excursionProc_succ_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    {α β θ p s C₁ C₂ B : ℝ}
    (hα : 0 < α) (hp : 2 < p) (hθ : 0 < θ) (hs1 : 1 < s) (hsp : s < p)
    (hC₁_pos : 0 < C₁) (hC₂_pos : 0 < C₂)
    (hTaylor : ∀ {x : ℝ} (d : ℝ), 0 < x → 0 ≤ x + d →
      (x + d) ^ s - x ^ s ≤
        s * x ^ (s - 1) * d + C₁ * x ^ (s - 2) * d ^ 2 + C₂ * x ^ (s - p) * |d| ^ p)
    (hB_β : β < B) (hB1 : 1 ≤ B)
    (hB_large :
      2 * (C₁ * (1 + (2 : ℝ) ^ p * (θ + (α / 2) ^ p)) +
        C₂ * ((2 : ℝ) ^ p * (θ + (α / 2) ^ p))) / (s * α) ≤ B)
    (hX_adapt : StronglyAdapted ℱ X) (hX_nonneg : ∀ n ω, 0 ≤ X n ω)
    (hX0_int : Integrable (fun ω ↦ (X 0 ω) ^ p) P)
    (hInc_int : ∀ n, Integrable (fun ω ↦ |X (n + 1) ω - X n ω| ^ p) P)
    (hdrift : ∀ n, ∀ᵐ ω ∂P,
      β < X n ω → (P[fun ω' ↦ X (n + 1) ω' - X n ω' | ℱ n]) ω ≤ -α)
    (hmom : ∀ n, ∀ᵐ ω ∂P, (P[fun ω' ↦ |X (n + 1) ω' - X n ω'| ^ p | ℱ n]) ω ≤ θ)
    (a d : ℕ) {initEvent : Set Ω} (hInit : MeasurableSet[ℱ a] initEvent) :
    ∫ ω in initEvent, (excursionProc B (α / 2) X a (d + 1) ω) ^ s ∂P ≤
      ∫ ω in initEvent, (excursionProc B (α / 2) X a d ω) ^ s ∂P := by
  classical
  let γ : ℝ := α / 2
  have hγ : 0 < γ := by positivity
  let θ_tilde : ℝ := (2 : ℝ) ^ p * (θ + γ ^ p)
  have hθ_tilde : 0 < θ_tilde :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) p) (add_pos hθ (Real.rpow_pos_of_pos hγ p))
  let m := a + d
  have hm_le : ℱ m ≤ mΩ := ℱ.le m
  let E : Set Ω := initEvent ∩ stayAboveEvent B X a (d + 1)
  have hInit_m : MeasurableSet[ℱ m] initEvent := ℱ.mono (Nat.le_add_right a d) _ hInit
  have hE_m : MeasurableSet[ℱ m] E :=
    hInit_m.inter (measurableSet_stayAboveEvent hX_adapt B a (d + 1) m le_rfl)
  have hE_meas : MeasurableSet E := hm_le _ hE_m
  have hInit_meas : MeasurableSet initEvent := hm_le _ hInit_m
  have hZs_d := integrable_rpow_excursionProc B (by linarith : 0 ≤ s) hsp.le hγ.le hX_adapt
    hX_nonneg hX0_int hInc_int a d
  have hZs_succ := integrable_rpow_excursionProc B (by linarith : 0 ≤ s) hsp.le hγ.le hX_adapt
    hX_nonneg hX0_int hInc_int a (d + 1)
  suffices hdiff :
      ∫ ω in E, ((excursionProc B γ X a (d + 1) ω) ^ s - (excursionProc B γ X a d ω) ^ s) ∂P ≤
        0 by
    have hind_eq :
        initEvent.indicator (fun ω ↦
          (excursionProc B γ X a (d + 1) ω) ^ s - (excursionProc B γ X a d ω) ^ s) =
        E.indicator (fun ω ↦
          (excursionProc B γ X a (d + 1) ω) ^ s - (excursionProc B γ X a d ω) ^ s) := by
      ext ω
      by_cases h1 : ω ∈ initEvent
      · by_cases h2 : ω ∈ stayAboveEvent B X a (d + 1)
        · have hmem : ω ∈ E := ⟨h1, h2⟩; simp [h1, hmem]
        · have hnmem : ω ∉ E := fun h ↦ h2 h.2; simp [h1, hnmem, excursionProc, h2]
      · have hnmem : ω ∉ E := fun h ↦ h1 h.1; simp [h1, hnmem]
    have hset_eq :
        ∫ ω in initEvent,
          ((excursionProc B γ X a (d + 1) ω) ^ s - (excursionProc B γ X a d ω) ^ s) ∂P =
        ∫ ω in E,
          ((excursionProc B γ X a (d + 1) ω) ^ s - (excursionProc B γ X a d ω) ^ s) ∂P := by
      rw [← integral_indicator hInit_meas, ← integral_indicator hE_meas, hind_eq]
    rw [integral_sub hZs_succ.integrableOn hZs_d.integrableOn] at hset_eq
    linarith
  let U : Ω → ℝ := fun ω ↦ max B (excursionProc B γ X a d ω)
  let d_tilde : Ω → ℝ := fun ω ↦ X (m + 1) ω - X m ω + γ
  have hB_pos : 0 < B := by linarith
  have hU_ge : ∀ ω : Ω, B ≤ U ω := fun ω ↦ le_max_left B _
  have hU_nn : ∀ ω : Ω, 0 ≤ U ω := fun ω ↦ hB_pos.le.trans (hU_ge ω)
  have hZd_sm : StronglyMeasurable[ℱ m] (excursionProc B γ X a d) :=
    stronglyMeasurable_excursionProc hX_adapt B γ a d
  have hΔ_int := integrable_sub_of_integrable_abs_sub_rpow (by linarith) hX_adapt hInc_int m
  have hd_tilde_int : Integrable d_tilde P := hΔ_int.add (integrable_const γ)
  have hd_tilde_sm : StronglyMeasurable d_tilde :=
    (((hX_adapt (m + 1)).mono (ℱ.le (m + 1))).sub ((hX_adapt m).mono (ℱ.le m))).add
      stronglyMeasurable_const
  have hdt_le : ∀ ω : Ω, |d_tilde ω| ^ p ≤ (2 : ℝ) ^ p * (|X (m + 1) ω - X m ω| ^ p + γ ^ p) := by
    intro ω
    have htri : |d_tilde ω| ≤ |X (m + 1) ω - X m ω| + γ := by
      simpa [d_tilde, abs_of_pos hγ] using abs_add_le (X (m + 1) ω - X m ω) γ
    exact (Real.rpow_le_rpow (abs_nonneg _) htri (by linarith)).trans
      (add_rpow_le_two_rpow_mul_add (abs_nonneg _) hγ.le (by linarith))
  have hd_tilde_p_int : Integrable (fun ω ↦ |d_tilde ω| ^ p) P := by
    have hsm : StronglyMeasurable (fun ω ↦ |d_tilde ω| ^ p) :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp_stronglyMeasurable hd_tilde_sm.norm
    refine (((hInc_int m).add (integrable_const (γ ^ p))).const_mul ((2 : ℝ) ^ p)).mono'
      hsm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact hdt_le ω
  have hd_tilde_sq_int : Integrable (fun ω ↦ (d_tilde ω) ^ 2) P := by
    refine ((integrable_const 1).add hd_tilde_p_int).mono'
      (hd_tilde_sm.pow 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply, ← sq_abs, ← Real.rpow_two]
    exact rpow_le_one_add_rpow_of_le (abs_nonneg _) (by norm_num) hp.le
  have hU_rpow_int : ∀ q : ℝ, 0 ≤ q → q ≤ p → Integrable (fun ω ↦ (U ω) ^ q) P := by
    intro q hq0 hqp
    have hsm := (stronglyMeasurable_clamped_rpow hB_pos hZd_sm q).mono hm_le
    have hZ_q := integrable_rpow_excursionProc B hq0 hqp hγ.le hX_adapt hX_nonneg hX0_int
      hInc_int a d
    refine ((integrable_const (B ^ q)).add hZ_q).mono' hsm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    have hBq : 0 ≤ B ^ q := Real.rpow_nonneg hB_pos.le q
    have hZq : 0 ≤ (excursionProc B γ X a d ω) ^ q :=
      Real.rpow_nonneg (excursionProc_nonneg hX_nonneg B hγ.le a d ω) q
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hU_nn ω) q), Pi.add_apply]
    rcases max_choice B (excursionProc B γ X a d ω) with h | h <;> dsimp only [U] <;> rw [h] <;>
      linarith
  let f₁ : Ω → ℝ := fun ω ↦ s * (U ω) ^ (s - 1) * d_tilde ω
  let f₂ : Ω → ℝ := fun ω ↦ C₁ * (U ω) ^ (s - 2) * (d_tilde ω) ^ 2
  let f₃ : Ω → ℝ := fun ω ↦ C₂ * (U ω) ^ (s - p) * |d_tilde ω| ^ p
  have hf₁_int : Integrable f₁ P := by
    have hsm : StronglyMeasurable f₁ := ((stronglyMeasurable_const.mul
      ((stronglyMeasurable_clamped_rpow hB_pos hZd_sm (s - 1)).mono hm_le)).mul hd_tilde_sm)
    let q₁ : ℝ := (s - 1) * p / (p - 1)
    have hq₁_0 : 0 ≤ q₁ := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have hq₁_p : q₁ ≤ p := (div_le_iff₀ (by linarith : 0 < p - 1)).mpr
      (by linarith [mul_le_mul_of_nonneg_left (by linarith : s - 1 ≤ p - 1)
        (by linarith : (0 : ℝ) ≤ p)])
    refine ((((hU_rpow_int q₁ hq₁_0 hq₁_p).const_mul ((p - 1) / p)).add
      (hd_tilde_p_int.const_mul (1 / p))).const_mul s).mono' hsm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    have hy := young_rpow_mul_le (hU_nn ω) (abs_nonneg (d_tilde ω)) zero_lt_one
      (by linarith : (1 : ℝ) < p) (s - 1)
    rw [Real.rpow_one] at hy
    dsimp only [f₁, q₁]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < s),
      abs_of_nonneg (Real.rpow_nonneg (hU_nn ω) _), mul_assoc, Pi.add_apply]
    exact mul_le_mul_of_nonneg_left hy (by linarith)
  have hf₂_int : Integrable f₂ P := by
    have hsm : StronglyMeasurable f₂ := ((stronglyMeasurable_const.mul
      ((stronglyMeasurable_clamped_rpow hB_pos hZd_sm (s - 2)).mono hm_le)).mul
      (hd_tilde_sm.pow 2))
    rcases le_or_gt s 2 with hs2 | hs2
    · refine (hd_tilde_sq_int.const_mul (C₁ * B ^ (s - 2))).mono' hsm.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      have hUs2_le : (U ω) ^ (s - 2) ≤ B ^ (s - 2) := by
        have hneg : s - 2 = -(2 - s) := by ring
        rw [hneg, Real.rpow_neg (hU_nn ω), Real.rpow_neg hB_pos.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hB_pos (2 - s))
          (Real.rpow_le_rpow hB_pos.le (hU_ge ω) (by linarith))
      dsimp only [f₂]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (mul_nonneg hC₁_pos.le (Real.rpow_nonneg (hU_nn ω) _)) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUs2_le hC₁_pos.le)
        (sq_nonneg _)
    · let q₂ : ℝ := (s - 2) * p / (p - 2)
      have hq₂_0 : 0 ≤ q₂ := div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      have hq₂_p : q₂ ≤ p := (div_le_iff₀ (by linarith : 0 < p - 2)).mpr
        (by linarith [mul_le_mul_of_nonneg_left (by linarith : s - 2 ≤ p - 2)
          (by linarith : (0 : ℝ) ≤ p)])
      refine ((((hU_rpow_int q₂ hq₂_0 hq₂_p).const_mul ((p - 2) / p)).add
        (hd_tilde_p_int.const_mul (2 / p))).const_mul C₁).mono' hsm.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ ?_)
      have hy := young_rpow_mul_le (hU_nn ω) (abs_nonneg (d_tilde ω))
        (by norm_num : (0 : ℝ) < 2) hp (s - 2)
      rw [Real.rpow_two, sq_abs] at hy
      dsimp only [f₂, q₂]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
        (mul_nonneg hC₁_pos.le (Real.rpow_nonneg (hU_nn ω) _)) (sq_nonneg _)), mul_assoc,
        Pi.add_apply]
      exact mul_le_mul_of_nonneg_left hy hC₁_pos.le
  have hf₃_int : Integrable f₃ P := by
    have hsm : StronglyMeasurable f₃ := ((stronglyMeasurable_const.mul
      ((stronglyMeasurable_clamped_rpow hB_pos hZd_sm (s - p)).mono hm_le)).mul
      ((Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp_stronglyMeasurable
        hd_tilde_sm.norm))
    refine (hd_tilde_p_int.const_mul (C₂ * B ^ (s - p))).mono' hsm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    have hUsp_le : (U ω) ^ (s - p) ≤ B ^ (s - p) := by
      have hneg : s - p = -(p - s) := by ring
      rw [hneg, Real.rpow_neg (hU_nn ω), Real.rpow_neg hB_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hB_pos (p - s))
        (Real.rpow_le_rpow hB_pos.le (hU_ge ω) (by linarith))
    dsimp only [f₃]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (mul_nonneg hC₂_pos.le (Real.rpow_nonneg (hU_nn ω) _))
      (Real.rpow_nonneg (abs_nonneg _) p))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUsp_le hC₂_pos.le)
      (Real.rpow_nonneg (abs_nonneg _) p)
  have hptw : ∀ ω ∈ E,
      (excursionProc B γ X a (d + 1) ω) ^ s - (excursionProc B γ X a d ω) ^ s ≤
        f₁ ω + f₂ ω + f₃ ω := by
    intro ω hω
    have hZd_eq := excursionProc_eq_of_mem_stayAboveEvent B γ X a d hω.2.1
    have hZsucc_eq : excursionProc B γ X a (d + 1) ω = X (m + 1) ω + γ * ((d + 1 : ℕ) : ℝ) := by
      simp [excursionProc, hω.2, m, Nat.add_assoc]
    have hX_gt_B : B < X (a + d) ω := hω.2.2
    have hZd_gt_B : B < excursionProc B γ X a d ω := by
      rw [hZd_eq]; linarith [show 0 ≤ γ * (d : ℝ) by positivity]
    have hU_eq : U ω = excursionProc B γ X a d ω := max_eq_right hZd_gt_B.le
    have hstep_eq : excursionProc B γ X a (d + 1) ω = U ω + d_tilde ω := by
      rw [hU_eq, hZd_eq, hZsucc_eq]; dsimp only [d_tilde]; push_cast; ring
    have hsum_nn : 0 ≤ U ω + d_tilde ω :=
      hstep_eq ▸ excursionProc_nonneg hX_nonneg B hγ.le a (d + 1) ω
    dsimp only [f₁, f₂, f₃]
    rw [hstep_eq, ← hU_eq]
    exact hTaylor (d_tilde ω) (hB_pos.trans (hU_eq ▸ hZd_gt_B)) hsum_nn
  have hle_rhs :
      ∫ ω in E, ((excursionProc B γ X a (d + 1) ω) ^ s - (excursionProc B γ X a d ω) ^ s) ∂P ≤
        ∫ ω in E, (P[f₁ | ℱ m] ω + P[f₂ | ℱ m] ω + P[f₃ | ℱ m] ω) ∂P := by
    calc
      ∫ ω in E, ((excursionProc B γ X a (d + 1) ω) ^ s - (excursionProc B γ X a d ω) ^ s) ∂P ≤
          ∫ ω in E, (f₁ ω + f₂ ω + f₃ ω) ∂P :=
        setIntegral_mono_on (hZs_succ.sub hZs_d).integrableOn
          ((hf₁_int.fun_add hf₂_int).fun_add hf₃_int).integrableOn hE_meas hptw
      _ = ∫ ω in E, (P[f₁ | ℱ m] ω + P[f₂ | ℱ m] ω + P[f₃ | ℱ m] ω) ∂P := by
        rw [integral_add (hf₁_int.fun_add hf₂_int).integrableOn hf₃_int.integrableOn,
          integral_add hf₁_int.integrableOn hf₂_int.integrableOn,
          ← setIntegral_condExp hm_le hf₁_int hE_m,
          ← setIntegral_condExp hm_le hf₂_int hE_m,
          ← setIntegral_condExp hm_le hf₃_int hE_m,
          ← integral_add integrable_condExp.integrableOn integrable_condExp.integrableOn,
          ← integral_add (integrable_condExp.fun_add integrable_condExp).integrableOn
            integrable_condExp.integrableOn]
  have hpull1 : P[f₁ | ℱ m] =ᵐ[P] fun ω ↦ (s * (U ω) ^ (s - 1)) * P[d_tilde | ℱ m] ω :=
    condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_const.mul (stronglyMeasurable_clamped_rpow hB_pos hZd_sm (s - 1)))
      hf₁_int hd_tilde_int
  have hpull2 : P[f₂ | ℱ m] =ᵐ[P]
      fun ω ↦ (C₁ * (U ω) ^ (s - 2)) * P[fun ω' ↦ (d_tilde ω') ^ 2 | ℱ m] ω :=
    condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_const.mul (stronglyMeasurable_clamped_rpow hB_pos hZd_sm (s - 2)))
      hf₂_int hd_tilde_sq_int
  have hpull3 : P[f₃ | ℱ m] =ᵐ[P]
      fun ω ↦ (C₂ * (U ω) ^ (s - p)) * P[fun ω' ↦ |d_tilde ω'| ^ p | ℱ m] ω :=
    condExp_mul_of_stronglyMeasurable_left
      (stronglyMeasurable_const.mul (stronglyMeasurable_clamped_rpow hB_pos hZd_sm (s - p)))
      hf₃_int hd_tilde_p_int
  have hce_d : P[d_tilde | ℱ m] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ X (m + 1) ω' - X m ω' | ℱ m] ω + γ := by
    have hadd := condExp_add hΔ_int (integrable_const γ) (ℱ m)
    filter_upwards [hadd] with ω hω
    have hd_eq : d_tilde = (fun ω' ↦ X (m + 1) ω' - X m ω') + fun _ ↦ γ := rfl
    rw [hd_eq, hω, Pi.add_apply, condExp_const hm_le γ]
  have hce_p : P[fun ω' ↦ |d_tilde ω'| ^ p | ℱ m] ≤ᵐ[P] fun _ ↦ θ_tilde := by
    let g_dom : Ω → ℝ := (fun ω' ↦ |X (m + 1) ω' - X m ω'| ^ p) + fun _ ↦ γ ^ p
    have hpt : (fun ω' ↦ |d_tilde ω'| ^ p) ≤ᵐ[P] ((2 : ℝ) ^ p) • g_dom :=
      ae_of_all _ fun ω' ↦ by
        simp only [g_dom, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
        exact hdt_le ω'
    have hmono := condExp_mono (m := ℱ m) hd_tilde_p_int
      (((hInc_int m).add (integrable_const (γ ^ p))).smul ((2 : ℝ) ^ p)) hpt
    have hlin1 := condExp_smul (μ := P) ((2 : ℝ) ^ p) g_dom (ℱ m)
    have hlin2 := condExp_add (hInc_int m) (integrable_const (γ ^ p)) (ℱ m)
    filter_upwards [hmono, hlin1, hlin2, hmom m] with ω h1 h2 h3 h4
    rw [h2, Pi.smul_apply, smul_eq_mul, show g_dom = _ from rfl, h3, Pi.add_apply,
      condExp_const hm_le] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by norm_num) p))
  have hce_sq : P[fun ω' ↦ (d_tilde ω') ^ 2 | ℱ m] ≤ᵐ[P] fun _ ↦ 1 + θ_tilde := by
    have hpt : (fun ω' ↦ (d_tilde ω') ^ 2) ≤ᵐ[P] fun ω' ↦ 1 + |d_tilde ω'| ^ p :=
      ae_of_all _ fun ω' ↦ by
        dsimp only
        rw [← sq_abs, ← Real.rpow_two]
        exact rpow_le_one_add_rpow_of_le (abs_nonneg _) (by norm_num) hp.le
    filter_upwards [condExp_mono (m := ℱ m) hd_tilde_sq_int
      ((integrable_const 1).add hd_tilde_p_int) hpt,
      condExp_add (integrable_const (1 : ℝ)) hd_tilde_p_int (ℱ m), hce_p] with ω h1 h2 h3
    rw [h2, Pi.add_apply, condExp_const hm_le] at h1
    linarith
  have hae_nonpos : ∀ᵐ ω ∂P.restrict E,
      P[f₁ | ℱ m] ω + P[f₂ | ℱ m] ω + P[f₃ | ℱ m] ω ≤ 0 := by
    rw [ae_restrict_iff' hE_meas]
    filter_upwards [hpull1, hpull2, hpull3, hce_d, hce_sq, hce_p, hdrift m] with ω
      hp1 hp2 hp3 hd1 hsq1 hp_bd hdr hωE
    have hdr_ω : (P[fun ω' ↦ X (m + 1) ω' - X m ω' | ℱ m]) ω ≤ -α :=
      hdr (hB_β.trans hωE.2.2)
    have hd_ω : (P[d_tilde | ℱ m]) ω ≤ -(α / 2) := by
      dsimp only [γ] at hd1
      linarith
    have hsq' : (P[fun ω' ↦ (d_tilde ω') ^ 2 | ℱ m]) ω ≤ 1 + θ_tilde := hsq1
    have hp' : (P[fun ω' ↦ |d_tilde ω'| ^ p | ℱ m]) ω ≤ θ_tilde := hp_bd
    have hU_pos : 0 < U ω := hB_pos.trans_le (hU_ge ω)
    have hw1 : 0 ≤ s * (U ω) ^ (s - 1) :=
      (mul_pos (by linarith : (0 : ℝ) < s) (Real.rpow_pos_of_pos hU_pos (s - 1))).le
    have hw2 : 0 ≤ C₁ * (U ω) ^ (s - 2) :=
      (mul_pos hC₁_pos (Real.rpow_pos_of_pos hU_pos (s - 2))).le
    have hw3 : 0 ≤ C₂ * (U ω) ^ (s - p) :=
      (mul_pos hC₂_pos (Real.rpow_pos_of_pos hU_pos (s - p))).le
    have h1_le :
        (s * (U ω) ^ (s - 1)) * (P[d_tilde | ℱ m]) ω ≤ -s * (α / 2) * (U ω) ^ (s - 1) := by
      linarith [mul_le_mul_of_nonneg_left hd_ω hw1]
    have h2_le : (C₁ * (U ω) ^ (s - 2)) * (P[fun ω' ↦ (d_tilde ω') ^ 2 | ℱ m]) ω ≤
        C₁ * (1 + θ_tilde) * (U ω) ^ (s - 2) := by
      linarith [mul_le_mul_of_nonneg_left hsq' hw2]
    have h3_le : (C₂ * (U ω) ^ (s - p)) * (P[fun ω' ↦ |d_tilde ω'| ^ p | ℱ m]) ω ≤
        C₂ * θ_tilde * (U ω) ^ (s - p) := by
      linarith [mul_le_mul_of_nonneg_left hp' hw3]
    have hpoly := drift_polynomial_nonpos_of_le hs1 hp hα hC₁_pos hC₂_pos hθ_tilde hB1
      hB_large (hU_ge ω)
    linarith
  have hint_ce_nonpos : ∫ ω in E, (P[f₁ | ℱ m] ω + P[f₂ | ℱ m] ω + P[f₃ | ℱ m] ω) ∂P ≤ 0 := by
    simpa using integral_mono_ae
      ((integrable_condExp.fun_add integrable_condExp).fun_add integrable_condExp).integrableOn
      (integrable_zero _ _ _) hae_nonpos
  linarith

private lemma mem_stayAboveEvent_of_forall_gt {Ω : Type*} {B : ℝ} {X : ℕ → Ω → ℝ} {a d : ℕ}
    {ω : Ω} (h : ∀ j < d, B < X (a + j) ω) :
    ω ∈ stayAboveEvent B X a d := by
  induction d with
  | zero => trivial
  | succ d ih =>
    exact ⟨ih (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)), h d (Nat.lt_succ_self d)⟩

private lemma integrable_sum_range {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (n : ℕ) (hf : ∀ k < n, Integrable (f k) P) :
    Integrable (fun ω ↦ ∑ k ∈ Finset.range n, f k ω) P := by
  induction n with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add (hf m (Nat.lt_succ_self m))

private lemma integral_sum_range {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : ℕ → Ω → ℝ} (n : ℕ) (hf : ∀ k < n, Integrable (f k) P) :
    ∫ ω, (∑ k ∈ Finset.range n, f k ω) ∂P = ∑ k ∈ Finset.range n, ∫ ω, f k ω ∂P := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm_int : Integrable (fun ω ↦ ∑ k ∈ Finset.range m, f k ω) P :=
      integrable_sum_range m fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
    simp_rw [Finset.sum_range_succ]
    rw [integral_add hm_int (hf m (Nat.lt_succ_self m)),
      ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)]

universe u

/-- **Pemantle–Rosenthal Negative-Drift Moment Theorem (uniform over initial `L^p` budget)**:
given parameters `α > 0`, `β > 0`, `2 < p`, `θ > 0`, `0 < r < p - 1`, and `0 ≤ M₀`, there exists a
constant `M > 0` depending only on `(α, β, θ, p, r, M₀)` such that for every probability space
`(Ω, mΩ, P)`, filtration `ℱ`, and nonnegative adapted process `X : ℕ → Ω → ℝ` satisfying
`∫ ω, (X 0 ω) ^ p ∂P ≤ M₀`, `P[X (n + 1) - X n | ℱ n] ≤ -α` a.e. on `{β < X n}`, and
`P[|X (n + 1) - X n| ^ p | ℱ n] ≤ θ` a.e., every `(X n) ^ r` is integrable and satisfies
`∫ ω, (X n ω) ^ r ∂P ≤ M` for all `n : ℕ`. -/
theorem exists_uniform_rpow_moment_bound_of_neg_drift_of_integral_le
    {α β θ p r M₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 2 < p) (hθ : 0 < θ)
    (hr0 : 0 < r) (hrp : r < p - 1) (hM₀ : 0 ≤ M₀) :
    ∃ M > 0, ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ},
      StronglyAdapted ℱ X →
      (∀ n ω, 0 ≤ X n ω) →
      Integrable (fun ω ↦ (X 0 ω) ^ p) P →
      ∫ ω, (X 0 ω) ^ p ∂P ≤ M₀ →
      (∀ n, Integrable (fun ω ↦ |X (n + 1) ω - X n ω| ^ p) P) →
      (∀ n, ∀ᵐ ω ∂P, β < X n ω → (P[fun ω' ↦ X (n + 1) ω' - X n ω' | ℱ n]) ω ≤ -α) →
      (∀ n, ∀ᵐ ω ∂P, (P[fun ω' ↦ |X (n + 1) ω' - X n ω'| ^ p | ℱ n]) ω ≤ θ) →
      (∀ n, Integrable (fun ω ↦ (X n ω) ^ r) P) ∧ ∀ n, ∫ ω, (X n ω) ^ r ∂P ≤ M := by
  let s : ℝ := (r + 1 + p) / 2
  have hs1 : 1 < s := by dsimp only [s]; linarith
  have hsp : s < p := by dsimp only [s]; linarith
  have hrs : r < s := by dsimp only [s]; linarith
  have hsr1 : 1 < s - r := by dsimp only [s]; linarith
  obtain ⟨C₁, hC₁, C₂, hC₂, hTaylor⟩ := rpow_add_sub_le_linear_add_sq_add_abs_rpow hs1 hsp
  let γ : ℝ := α / 2
  have hγ : 0 < γ := by positivity
  let θ_tilde : ℝ := (2 : ℝ) ^ p * (θ + γ ^ p)
  let B : ℝ := max (β + 1) (1 + 2 * (C₁ * (1 + θ_tilde) + C₂ * θ_tilde) / (s * α))
  have hB_β : β < B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hB1 : 1 ≤ B := le_trans (by linarith) (le_max_left _ _)
  have hB_pos : 0 < B := by linarith
  have hB_large : 2 * (C₁ * (1 + θ_tilde) + C₂ * θ_tilde) / (s * α) ≤ B :=
    le_trans (by linarith) (le_max_right _ _)
  let C_star : ℝ := (2 : ℝ) ^ s * (B ^ s + 1 + θ)
  have hC_star_pos : 0 < C_star := mul_pos (Real.rpow_pos_of_pos (by norm_num) s)
    (by have := Real.rpow_pos_of_pos hB_pos s; positivity)
  let c : ℝ := min 1 γ
  have hc_pos : 0 < c := lt_min zero_lt_one hγ
  have hsum_p : Summable (fun m : ℕ ↦ 1 / (m : ℝ) ^ (s - r)) :=
    Real.summable_one_div_nat_rpow.mpr hsr1
  let S_tail : ℝ := ∑' m : ℕ, 1 / (m : ℝ) ^ (s - r)
  have hS_tail_nn : 0 ≤ S_tail :=
    tsum_nonneg fun m ↦ div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  let M : ℝ := B ^ r + (1 + M₀) + (C_star / c ^ (s - r)) * S_tail
  have hM_pos : 0 < M := by
    have := Real.rpow_pos_of_pos hB_pos r
    have := Real.rpow_pos_of_pos hc_pos (s - r)
    positivity
  refine ⟨M, hM_pos, ?_⟩
  intro Ω mΩ P _ ℱ X hX_adapt hX_nonneg hX0_int hX0_le hInc_int hdrift hmom
  classical
  have hX_r_int : ∀ n, Integrable (fun ω ↦ (X n ω) ^ r) P := fun n ↦
    integrable_rpow_of_integrable_rpow_zero_and_inc hr0.le (by linarith) hX_adapt hX_nonneg
      hX0_int hInc_int n
  refine ⟨hX_r_int, fun n ↦ ?_⟩
  have hexcur_le : ∀ (a d : ℕ) {initEvent : Set Ω}, MeasurableSet[ℱ a] initEvent →
      ∫ ω in initEvent, (excursionProc B γ X a d ω) ^ s ∂P ≤
        ∫ ω in initEvent, (X a ω) ^ s ∂P := by
    intro a d initEvent hInit
    induction d with
    | zero => rfl
    | succ d ih =>
      exact (setIntegral_excursionProc_succ_le hα hp hθ hs1 hsp hC₁ hC₂ hTaylor hB_β hB1
        hB_large hX_adapt hX_nonneg hX0_int hInc_int hdrift hmom a d hInit).trans ih
  have hEntry_le : ∀ k : ℕ, ∫ ω in {ω | X k ω ≤ B}, (X (k + 1) ω) ^ s ∂P ≤ C_star := by
    intro k
    have hInit_k : MeasurableSet {ω | X k ω ≤ B} :=
      (ℱ.le k) _ (measurableSet_Iic.preimage ((hX_adapt k).measurable))
    have hXs_int := integrable_rpow_of_integrable_rpow_zero_and_inc (by linarith : 0 ≤ s) hsp.le
      hX_adapt hX_nonneg hX0_int hInc_int (k + 1)
    have hdom_int : Integrable (fun ω ↦
        (2 : ℝ) ^ s * (B ^ s + 1 + |X (k + 1) ω - X k ω| ^ p)) P :=
      ((integrable_const (B ^ s + 1)).add (hInc_int k)).const_mul ((2 : ℝ) ^ s)
    have h1 : ∫ ω in {ω | X k ω ≤ B}, (X (k + 1) ω) ^ s ∂P ≤
        ∫ ω in {ω | X k ω ≤ B},
          (2 : ℝ) ^ s * (B ^ s + 1 + |X (k + 1) ω - X k ω| ^ p) ∂P := by
      refine setIntegral_mono_on hXs_int.integrableOn hdom_int.integrableOn hInit_k fun ω hω ↦ ?_
      have hle : X (k + 1) ω ≤ B + |X (k + 1) ω - X k ω| := by
        have hkB : X k ω ≤ B := hω
        linarith [le_abs_self (X (k + 1) ω - X k ω)]
      have hr1 := (Real.rpow_le_rpow (hX_nonneg (k + 1) ω) hle (by linarith : 0 ≤ s)).trans
        (add_rpow_le_two_rpow_mul_add hB_pos.le (abs_nonneg _) (by linarith))
      have hr2 := rpow_le_one_add_rpow_of_le (abs_nonneg (X (k + 1) ω - X k ω))
        (by linarith : 0 ≤ s) hsp.le
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s]
    have h2 : ∫ ω in {ω | X k ω ≤ B},
          (2 : ℝ) ^ s * (B ^ s + 1 + |X (k + 1) ω - X k ω| ^ p) ∂P ≤
        ∫ ω, (2 : ℝ) ^ s * (B ^ s + 1 + |X (k + 1) ω - X k ω| ^ p) ∂P :=
      setIntegral_le_integral hdom_int (ae_of_all _ fun ω ↦ mul_nonneg
        (Real.rpow_nonneg (by norm_num) s)
        (add_nonneg (add_nonneg (Real.rpow_nonneg hB_pos.le s) zero_le_one)
          (Real.rpow_nonneg (abs_nonneg _) p)))
    have h3 : ∫ ω, |X (k + 1) ω - X k ω| ^ p ∂P ≤ θ := by
      rw [← integral_condExp (ℱ.le k)]
      simpa using integral_mono_ae integrable_condExp (integrable_const θ) (hmom k)
    have h4 : ∫ ω, (2 : ℝ) ^ s * (B ^ s + 1 + |X (k + 1) ω - X k ω| ^ p) ∂P ≤ C_star := by
      rw [integral_const_mul, integral_add (integrable_const _) (hInc_int k), integral_const]
      simp only [probReal_univ, one_smul]
      dsimp only [C_star]
      nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s]
    linarith
  let initSet : ℕ → Set Ω := fun k ↦ {ω | X k ω ≤ B}
  let term : ℕ → Ω → ℝ := fun k ω ↦
    ((initSet k).indicator
      (fun ω' ↦ (excursionProc B γ X (k + 1) (n - (k + 1)) ω') ^ s) ω) /
      (1 + γ * ((n - (k + 1) : ℕ) : ℝ)) ^ (s - r)
  have hterm_nn : ∀ k ω, 0 ≤ term k ω := fun k ω ↦
    div_nonneg (Set.indicator_nonneg
      (fun ω' _ ↦ Real.rpow_nonneg (excursionProc_nonneg hX_nonneg B hγ.le _ _ ω') s) ω)
      (Real.rpow_nonneg (by positivity) (s - r))
  have hterm_int : ∀ k, Integrable (term k) P := fun k ↦
    ((integrable_rpow_excursionProc B (by linarith : 0 ≤ s) hsp.le hγ.le hX_adapt hX_nonneg
      hX0_int hInc_int (k + 1) (n - (k + 1))).indicator
      ((ℱ.le k) _ (measurableSet_Iic.preimage ((hX_adapt k).measurable)))).div_const _
  have hptw_decomp : ∀ ω, (X n ω) ^ r ≤
      B ^ r + (excursionProc B γ X 0 n ω) ^ s + ∑ k ∈ Finset.range n, term k ω := by
    intro ω
    have hZ0_nn : 0 ≤ (excursionProc B γ X 0 n ω) ^ s :=
      Real.rpow_nonneg (excursionProc_nonneg hX_nonneg B hγ.le 0 n ω) s
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.range n, term k ω :=
      Finset.sum_nonneg fun k _ ↦ hterm_nn k ω
    have hBr_nn : 0 ≤ B ^ r := Real.rpow_nonneg hB_pos.le r
    rcases le_or_gt (X n ω) B with hXn_le | hXn_gt
    · linarith [Real.rpow_le_rpow (hX_nonneg n ω) hXn_le hr0.le]
    · let S := (Finset.range n).filter fun k ↦ X k ω ≤ B
      by_cases hS : S.Nonempty
      · let k₀ := S.max' hS
        have hk₀_mem : k₀ ∈ S := Finset.max'_mem S hS
        have hk₀_lt : k₀ < n := Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1
        have hk₀_le_B : X k₀ ω ≤ B := (Finset.mem_filter.mp hk₀_mem).2
        let d₀ := n - (k₀ + 1)
        have hstay : ω ∈ stayAboveEvent B X (k₀ + 1) d₀ := by
          refine mem_stayAboveEvent_of_forall_gt fun j hj ↦ ?_
          have hjn : k₀ + 1 + j ≤ n := by omega
          rcases hjn.eq_or_lt with heq | hlt
          · simpa [heq] using hXn_gt
          · by_contra hnot
            push Not at hnot
            have hle_max := Finset.le_max' S _ (Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr hlt, hnot⟩)
            omega
        have hZ_eq : excursionProc B γ X (k₀ + 1) d₀ ω = X n ω + γ * (d₀ : ℝ) := by
          have := excursionProc_eq_of_mem_stayAboveEvent B γ X (k₀ + 1) d₀ hstay
          simpa [show k₀ + 1 + d₀ = n by omega] using this
        have hZ_ge1 : 1 + γ * (d₀ : ℝ) ≤ excursionProc B γ X (k₀ + 1) d₀ ω := by
          rw [hZ_eq]; linarith [lt_of_le_of_lt hB1 hXn_gt]
        have hZ_geX : X n ω ≤ excursionProc B γ X (k₀ + 1) d₀ ω := by
          rw [hZ_eq]; linarith [show 0 ≤ γ * (d₀ : ℝ) by positivity]
        have hZ_pos : 0 < excursionProc B γ X (k₀ + 1) d₀ ω := by
          linarith [show 0 ≤ γ * (d₀ : ℝ) by positivity]
        have hprod :
            (X n ω) ^ r * (1 + γ * (d₀ : ℝ)) ^ (s - r) ≤
              (excursionProc B γ X (k₀ + 1) d₀ ω) ^ s := by
          calc
            (X n ω) ^ r * (1 + γ * (d₀ : ℝ)) ^ (s - r) ≤
                (excursionProc B γ X (k₀ + 1) d₀ ω) ^ r *
                  (excursionProc B γ X (k₀ + 1) d₀ ω) ^ (s - r) :=
              mul_le_mul (Real.rpow_le_rpow (hX_nonneg n ω) hZ_geX hr0.le)
                (Real.rpow_le_rpow (by positivity) hZ_ge1 (by linarith))
                (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hZ_pos.le _)
            _ = (excursionProc B γ X (k₀ + 1) d₀ ω) ^ s := by
              rw [← Real.rpow_add hZ_pos]; ring_nf
        have hle_term : (X n ω) ^ r ≤ term k₀ ω := by
          have hmem_init : ω ∈ initSet k₀ := hk₀_le_B
          have hdenom_pos : 0 < (1 + γ * (d₀ : ℝ)) ^ (s - r) :=
            Real.rpow_pos_of_pos (by positivity) (s - r)
          dsimp only [term, d₀] at hprod hdenom_pos ⊢
          rw [Set.indicator_of_mem hmem_init, le_div_iff₀ hdenom_pos]
          exact hprod
        linarith [Finset.single_le_sum (fun k _ ↦ hterm_nn k ω) (Finset.mem_range.mpr hk₀_lt)]
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        have hstay0 : ω ∈ stayAboveEvent B X 0 n := by
          refine mem_stayAboveEvent_of_forall_gt fun j hj ↦ ?_
          by_contra hnot
          push Not at hnot
          have hmem : j ∈ S :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, by simpa using hnot⟩
          rw [hS] at hmem
          exact Finset.notMem_empty j hmem
        have hZ0_eq : excursionProc B γ X 0 n ω = X n ω + γ * (n : ℝ) := by
          simpa using excursionProc_eq_of_mem_stayAboveEvent B γ X 0 n hstay0
        have hZ0_geX : X n ω ≤ excursionProc B γ X 0 n ω := by
          rw [hZ0_eq]; linarith [show 0 ≤ γ * (n : ℝ) by positivity]
        have h1 : (X n ω) ^ r ≤ (excursionProc B γ X 0 n ω) ^ s :=
          (Real.rpow_le_rpow (hX_nonneg n ω) hZ0_geX hr0.le).trans
            (Real.rpow_le_rpow_of_exponent_le (hB1.trans (hXn_gt.le.trans hZ0_geX)) hrs.le)
        linarith
  have hZ0_int := integrable_rpow_excursionProc B (by linarith : 0 ≤ s) hsp.le hγ.le hX_adapt
    hX_nonneg hX0_int hInc_int 0 n
  have hsum_int := integrable_sum_range n fun k _ ↦ hterm_int k
  have hint_le : ∫ ω, (X n ω) ^ r ∂P ≤
      B ^ r + ∫ ω, (excursionProc B γ X 0 n ω) ^ s ∂P +
        ∑ k ∈ Finset.range n, ∫ ω, term k ω ∂P := by
    calc
      ∫ ω, (X n ω) ^ r ∂P ≤
          ∫ ω, (B ^ r + (excursionProc B γ X 0 n ω) ^ s +
            ∑ k ∈ Finset.range n, term k ω) ∂P :=
        integral_mono (hX_r_int n) (((integrable_const (B ^ r)).fun_add hZ0_int).fun_add hsum_int)
          hptw_decomp
      _ = B ^ r + ∫ ω, (excursionProc B γ X 0 n ω) ^ s ∂P +
            ∑ k ∈ Finset.range n, ∫ ω, term k ω ∂P := by
        rw [integral_add ((integrable_const (B ^ r)).fun_add hZ0_int) hsum_int,
          integral_add (integrable_const (B ^ r)) hZ0_int, integral_const,
          integral_sum_range n fun k _ ↦ hterm_int k]
        simp [probReal_univ]
  have hZ0_bound : ∫ ω, (excursionProc B γ X 0 n ω) ^ s ∂P ≤ 1 + M₀ := by
    have h1 : ∫ ω, (excursionProc B γ X 0 n ω) ^ s ∂P ≤ ∫ ω, (X 0 ω) ^ s ∂P := by
      simpa using hexcur_le 0 n MeasurableSet.univ
    have hX0s_int := integrable_rpow_of_integrable_rpow_zero_and_inc (by linarith : 0 ≤ s) hsp.le
      hX_adapt hX_nonneg hX0_int hInc_int 0
    have h2 : ∫ ω, (X 0 ω) ^ s ∂P ≤ 1 + ∫ ω, (X 0 ω) ^ p ∂P := by
      calc
        ∫ ω, (X 0 ω) ^ s ∂P ≤ ∫ ω, (1 + (X 0 ω) ^ p) ∂P :=
          integral_mono hX0s_int ((integrable_const 1).add hX0_int) fun ω ↦
            rpow_le_one_add_rpow_of_le (hX_nonneg 0 ω) (by linarith) hsp.le
        _ = 1 + ∫ ω, (X 0 ω) ^ p ∂P := by
          rw [integral_add (integrable_const 1) hX0_int, integral_const]; simp [probReal_univ]
    linarith
  have hsum_bound :
      ∑ k ∈ Finset.range n, ∫ ω, term k ω ∂P ≤ (C_star / c ^ (s - r)) * S_tail := by
    have hterm_k_le : ∀ k ∈ Finset.range n,
        ∫ ω, term k ω ∂P ≤ C_star / (1 + γ * ((n - 1 - k : ℕ) : ℝ)) ^ (s - r) := by
      intro k hk
      have hsub_eq : n - (k + 1) = n - 1 - k := by omega
      have hInit_k1 : MeasurableSet[ℱ (k + 1)] (initSet k) :=
        ℱ.mono (Nat.le_succ k) _ (measurableSet_Iic.preimage ((hX_adapt k).measurable))
      have hInit_meas : MeasurableSet (initSet k) := (ℱ.le (k + 1)) _ hInit_k1
      have hnum_le :
          ∫ ω in initSet k, (excursionProc B γ X (k + 1) (n - (k + 1)) ω) ^ s ∂P ≤ C_star :=
        (hexcur_le (k + 1) (n - (k + 1)) hInit_k1).trans (hEntry_le k)
      dsimp only [term]
      rw [integral_div, integral_indicator hInit_meas, ← hsub_eq]
      exact div_le_div_of_nonneg_right hnum_le (Real.rpow_nonneg (by positivity) _)
    calc
      ∑ k ∈ Finset.range n, ∫ ω, term k ω ∂P ≤
          ∑ k ∈ Finset.range n, C_star / (1 + γ * ((n - 1 - k : ℕ) : ℝ)) ^ (s - r) :=
        Finset.sum_le_sum hterm_k_le
      _ = ∑ d ∈ Finset.range n, C_star / (1 + γ * (d : ℝ)) ^ (s - r) :=
        Finset.sum_range_reflect (fun d ↦ C_star / (1 + γ * (d : ℝ)) ^ (s - r)) n
      _ ≤ ∑ d ∈ Finset.range n,
            (C_star / c ^ (s - r)) * (1 / ((d + 1 : ℕ) : ℝ) ^ (s - r)) := by
        refine Finset.sum_le_sum fun d _ ↦ ?_
        have hcd : c * ((d + 1 : ℕ) : ℝ) ≤ 1 + γ * (d : ℝ) := by
          have hc1 : c ≤ 1 := min_le_left 1 γ
          have hcγ : c ≤ γ := min_le_right 1 γ
          have hd_nn : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
          push_cast; nlinarith
        have hpow_le :
            c ^ (s - r) * ((d + 1 : ℕ) : ℝ) ^ (s - r) ≤ (1 + γ * (d : ℝ)) ^ (s - r) :=
          Real.mul_rpow hc_pos.le (Nat.cast_nonneg (d + 1)) ▸
            Real.rpow_le_rpow (by positivity) hcd (by linarith)
        have hpos_lhs : 0 < c ^ (s - r) * ((d + 1 : ℕ) : ℝ) ^ (s - r) :=
          mul_pos (Real.rpow_pos_of_pos hc_pos _)
            (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (d + 1 : ℕ)) _)
        calc
          C_star / (1 + γ * (d : ℝ)) ^ (s - r) ≤
              C_star / (c ^ (s - r) * ((d + 1 : ℕ) : ℝ) ^ (s - r)) :=
            div_le_div_of_nonneg_left hC_star_pos.le hpos_lhs hpow_le
          _ = (C_star / c ^ (s - r)) * (1 / ((d + 1 : ℕ) : ℝ) ^ (s - r)) := by ring
      _ = (C_star / c ^ (s - r)) *
            ∑ d ∈ Finset.range n, 1 / ((d + 1 : ℕ) : ℝ) ^ (s - r) := by
        rw [← Finset.mul_sum]
      _ ≤ (C_star / c ^ (s - r)) * S_tail := by
        refine mul_le_mul_of_nonneg_left ?_
          (div_nonneg hC_star_pos.le (Real.rpow_nonneg hc_pos.le _))
        rw [show ∑ d ∈ Finset.range n, 1 / ((d + 1 : ℕ) : ℝ) ^ (s - r) =
          ∑ m ∈ (Finset.range n).map ⟨Nat.succ, Nat.succ_injective⟩, 1 / (m : ℝ) ^ (s - r) by simp]
        exact hsum_p.sum_le_tsum _ fun m _ ↦
          div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg m) _)
  dsimp only [M]
  linarith

/-- **Pemantle–Rosenthal Negative-Drift Moment Theorem**: for a nonnegative discrete-time adapted
process `X` on a probability space with `X 0 ∈ L^p`, step increments in `L^p` (`2 < p`),
conditional drift `P[X (n + 1) - X n | ℱ n] ≤ -α` (`α > 0`) above `β > 0`, and conditional `p`-th
increment moment `P[|X (n + 1) - X n| ^ p | ℱ n] ≤ θ` (`θ > 0`), every `r`-th moment
(`0 < r < p - 1`) is integrable and uniformly bounded in `n`. -/
theorem exists_uniform_rpow_moment_bound_of_neg_drift {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    {α β θ p r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 2 < p) (hθ : 0 < θ)
    (hr0 : 0 < r) (hrp : r < p - 1)
    (hX_adapt : StronglyAdapted ℱ X)
    (hX_nonneg : ∀ n ω, 0 ≤ X n ω)
    (hX0_int : Integrable (fun ω ↦ (X 0 ω) ^ p) P)
    (hInc_int : ∀ n, Integrable (fun ω ↦ |X (n + 1) ω - X n ω| ^ p) P)
    (hdrift : ∀ n, ∀ᵐ ω ∂P, β < X n ω → (P[fun ω' ↦ X (n + 1) ω' - X n ω' | ℱ n]) ω ≤ -α)
    (hmom : ∀ n, ∀ᵐ ω ∂P, (P[fun ω' ↦ |X (n + 1) ω' - X n ω'| ^ p | ℱ n]) ω ≤ θ) :
    (∀ n, Integrable (fun ω ↦ (X n ω) ^ r) P) ∧ ∃ M > 0, ∀ n, ∫ ω, (X n ω) ^ r ∂P ≤ M := by
  have hM₀_nn : 0 ≤ ∫ ω, (X 0 ω) ^ p ∂P :=
    integral_nonneg fun ω ↦ Real.rpow_nonneg (hX_nonneg 0 ω) p
  obtain ⟨M, hM_pos, hM⟩ :=
    exists_uniform_rpow_moment_bound_of_neg_drift_of_integral_le hα hβ hp hθ hr0 hrp hM₀_nn
  obtain ⟨hint, hbd⟩ := hM hX_adapt hX_nonneg hX0_int le_rfl hInc_int hdrift hmom
  exact ⟨hint, M, hM_pos, hbd⟩

/-- Uniform negative-drift `L^r` moment bound for processes with a.e. bounded initial state
`X 0 ≤ᵐ[P] B₀` (`0 ≤ B₀`), with `M > 0` depending only on `(α, β, θ, p, r, B₀)`. -/
theorem exists_uniform_rpow_moment_bound_of_neg_drift_of_ae_le
    {α β θ p r B₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 2 < p) (hθ : 0 < θ)
    (hr0 : 0 < r) (hrp : r < p - 1) (hB₀ : 0 ≤ B₀) :
    ∃ M > 0, ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ},
      StronglyAdapted ℱ X →
      (∀ n ω, 0 ≤ X n ω) →
      (∀ᵐ ω ∂P, X 0 ω ≤ B₀) →
      (∀ n, Integrable (fun ω ↦ |X (n + 1) ω - X n ω| ^ p) P) →
      (∀ n, ∀ᵐ ω ∂P, β < X n ω → (P[fun ω' ↦ X (n + 1) ω' - X n ω' | ℱ n]) ω ≤ -α) →
      (∀ n, ∀ᵐ ω ∂P, (P[fun ω' ↦ |X (n + 1) ω' - X n ω'| ^ p | ℱ n]) ω ≤ θ) →
      (∀ n, Integrable (fun ω ↦ (X n ω) ^ r) P) ∧ ∀ n, ∫ ω, (X n ω) ^ r ∂P ≤ M := by
  obtain ⟨M, hM_pos, hM⟩ := exists_uniform_rpow_moment_bound_of_neg_drift_of_integral_le.{u}
    hα hβ hp hθ hr0 hrp (Real.rpow_nonneg hB₀ p)
  refine ⟨M, hM_pos, ?_⟩
  intro Ω mΩ P _ ℱ X hX_adapt hX_nonneg hX0_ae hInc_int hdrift hmom
  have hsm0 : StronglyMeasurable (fun ω ↦ (X 0 ω) ^ p) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ p)).comp_stronglyMeasurable
      ((hX_adapt 0).mono (ℱ.le 0))
  have hle_ae : ∀ᵐ ω ∂P, (X 0 ω) ^ p ≤ B₀ ^ p :=
    hX0_ae.mono fun ω hω ↦ Real.rpow_le_rpow (hX_nonneg 0 ω) hω (by linarith)
  have hX0_int : Integrable (fun ω ↦ (X 0 ω) ^ p) P :=
    (integrable_const (B₀ ^ p)).mono' hsm0.aestronglyMeasurable (hle_ae.mono fun ω hω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hX_nonneg 0 ω) p)]; exact hω)
  have hX0_le : ∫ ω, (X 0 ω) ^ p ∂P ≤ B₀ ^ p := by
    simpa [probReal_univ] using integral_mono_ae hX0_int (integrable_const (B₀ ^ p)) hle_ae
  exact hM hX_adapt hX_nonneg hX0_int hX0_le hInc_int hdrift hmom

/-- Uniform negative-drift `L^r` moment bound for processes initialized at `X 0 =ᵐ[P] 0`, with
`M > 0` depending only on `(α, β, θ, p, r)`. -/
theorem exists_uniform_rpow_moment_bound_of_neg_drift_zero
    {α β θ p r : ℝ} (hα : 0 < α) (hβ : 0 < β) (hp : 2 < p) (hθ : 0 < θ)
    (hr0 : 0 < r) (hrp : r < p - 1) :
    ∃ M > 0, ∀ {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
      {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ},
      StronglyAdapted ℱ X →
      (∀ n ω, 0 ≤ X n ω) →
      X 0 =ᵐ[P] 0 →
      (∀ n, Integrable (fun ω ↦ |X (n + 1) ω - X n ω| ^ p) P) →
      (∀ n, ∀ᵐ ω ∂P, β < X n ω → (P[fun ω' ↦ X (n + 1) ω' - X n ω' | ℱ n]) ω ≤ -α) →
      (∀ n, ∀ᵐ ω ∂P, (P[fun ω' ↦ |X (n + 1) ω' - X n ω'| ^ p | ℱ n]) ω ≤ θ) →
      (∀ n, Integrable (fun ω ↦ (X n ω) ^ r) P) ∧ ∀ n, ∫ ω, (X n ω) ^ r ∂P ≤ M := by
  obtain ⟨M, hM_pos, hM⟩ :=
    exists_uniform_rpow_moment_bound_of_neg_drift_of_ae_le.{u} hα hβ hp hθ hr0 hrp le_rfl
  refine ⟨M, hM_pos, fun hX_adapt hX_nonneg hX0 hInc_int hdrift hmom ↦
    hM hX_adapt hX_nonneg (hX0.mono fun ω hω ↦ by simp [hω]) hInc_int hdrift hmom⟩

end ExcursionSupermartingale

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private def boolStepFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq := fun n ↦ if n = 0 then ⊥ else ⊤
  mono' := fun i j hij ↦ by
    dsimp only; split_ifs <;> first | exact le_rfl | exact bot_le | omega
  le' := fun _ _ _ ↦ trivial

private noncomputable def fairCoinBool : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

private instance instIsProbabilityMeasureFairCoinBool : IsProbabilityMeasure fairCoinBool where
  measure_univ := by
    simp only [fairCoinBool, smul_apply, add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private lemma integral_fairCoinBool (f : Bool → ℝ) :
    ∫ b, f b ∂fairCoinBool = (f true + f false) / 2 := by
  rw [fairCoinBool, integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

/-- Non-vacuity witness on `Bool`: exhibits a probability measure `P`, filtration `ℱ`, and
nonnegative adapted process `X` with non-constant `X 1` (`X 1 true ≠ X 1 false`), nontrivial
excursion event (`0 < P.real {ω | 1 < X 1 ω}` and `P.real {ω | 1 < X 1 ω} < 1`), negative drift
`-1` strictly above `β = 1` (while drift vanishes on `{X 1 ≤ 1}`), bounded conditional `p`-th
increment moments, and uniform `L^r` moment bounds for every `2 < p` and `0 < r < p - 1`. -/
theorem exists_nontrivial_neg_drift_rpow_moment_witness {p r : ℝ} (hp : 2 < p) (hr0 : 0 < r)
    (hrp : r < p - 1) :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧
      StronglyAdapted ℱ X ∧
      (∀ n ω, 0 ≤ X n ω) ∧
      X 1 true ≠ X 1 false ∧
      0 < P.real {ω | 1 < X 1 ω} ∧ P.real {ω | 1 < X 1 ω} < 1 ∧
      (∀ n, Integrable (fun ω ↦ |X (n + 1) ω - X n ω| ^ p) P) ∧
      (∀ n, ∀ᵐ ω ∂P, 1 < X n ω → (P[fun ω' ↦ X (n + 1) ω' - X n ω' | ℱ n]) ω ≤ -1) ∧
      (∀ n, ∀ᵐ ω ∂P, (P[fun ω' ↦ |X (n + 1) ω' - X n ω'| ^ p | ℱ n]) ω ≤ (2 : ℝ) ^ p) ∧
      ∃ M > 0, ∀ n, ∫ ω, (X n ω) ^ r ∂P ≤ M := by
  let X : ℕ → Bool → ℝ
    | 0, _ => 3
    | 1, b => if b then 3 else 1
    | _ + 2, _ => 1
  have hadp : StronglyAdapted boolStepFiltration X := fun n ↦ by
    cases n with
    | zero => exact stronglyMeasurable_const
    | succ m =>
      change StronglyMeasurable[⊤] (X (m + 1))
      let : MeasurableSpace Bool := ⊤
      exact Measurable.stronglyMeasurable fun _ _ ↦ trivial
  have hnn : ∀ n ω, 0 ≤ X n ω := fun n b ↦ by
    match n, b with
    | 0, _ | 1, true | 1, false | _ + 2, _ => norm_num [X]
  have hBool_int : ∀ g : Bool → ℝ, Integrable g fairCoinBool := fun _ ↦ Integrable.of_finite
  have hdrift : ∀ n, ∀ᵐ ω ∂fairCoinBool, 1 < X n ω →
      (fairCoinBool[fun ω' ↦ X (n + 1) ω' - X n ω' | boolStepFiltration n]) ω ≤ -1 := by
    intro n
    match n with
    | 0 =>
      change ∀ᵐ ω ∂fairCoinBool,
        1 < X 0 ω → (fairCoinBool[fun ω' ↦ X 1 ω' - X 0 ω' | ⊥]) ω ≤ -1
      rw [condExp_bot' (fun ω' ↦ X 1 ω' - X 0 ω'), probReal_univ, inv_one, one_smul,
        integral_fairCoinBool]
      exact ae_of_all _ fun _ _ ↦ by norm_num [X]
    | 1 =>
      have hm_eq : boolStepFiltration 1 = (inferInstance : MeasurableSpace Bool) := rfl
      have hsm : StronglyMeasurable (fun ω' : Bool ↦ X 2 ω' - X 1 ω') :=
        Measurable.stronglyMeasurable (by fun_prop)
      rw [hm_eq, condExp_of_stronglyMeasurable le_rfl hsm (hBool_int _)]
      exact ae_of_all _ fun b hb ↦ by cases b <;> [norm_num [X] at hb; norm_num [X]]
    | _ + 2 => exact ae_of_all _ fun _ hb ↦ by norm_num [X] at hb
  have hmom : ∀ n, ∀ᵐ ω ∂fairCoinBool,
      (fairCoinBool[fun ω' ↦ |X (n + 1) ω' - X n ω'| ^ p | boolStepFiltration n]) ω ≤
        (2 : ℝ) ^ p := by
    intro n
    have hpt : (fun ω' : Bool ↦ |X (n + 1) ω' - X n ω'| ^ p) ≤ᵐ[fairCoinBool]
        fun _ ↦ (2 : ℝ) ^ p := ae_of_all _ fun b ↦ by
      have habs : |X (n + 1) b - X n b| ≤ 2 := by
        match n, b with
        | 0, true | 0, false | 1, true | 1, false | _ + 2, _ => norm_num [X]
      exact Real.rpow_le_rpow (abs_nonneg _) habs (by linarith)
    filter_upwards [condExp_mono (m := boolStepFiltration n) (hBool_int _)
      (integrable_const ((2 : ℝ) ^ p)) hpt] with b hb
    simpa [condExp_const (boolStepFiltration.le n)] using hb
  have hprob : fairCoinBool.real {ω | 1 < X 1 ω} = 1 / 2 := by
    have hset : {ω : Bool | 1 < X 1 ω} = {true} := by ext b; cases b <;> simp [X]
    rw [hset, measureReal_def, fairCoinBool]
    simp [ENNReal.toReal_inv]
  obtain ⟨_, M, hM_pos, hM_bd⟩ :=
    exists_uniform_rpow_moment_bound_of_neg_drift (P := fairCoinBool) (ℱ := boolStepFiltration)
      (X := X) zero_lt_one zero_lt_one hp (Real.rpow_pos_of_pos (by norm_num) p) hr0 hrp
      hadp hnn (hBool_int _) (fun _ ↦ hBool_int _) hdrift hmom
  exact ⟨fairCoinBool, boolStepFiltration, X, inferInstance, hadp, hnn, by simp [X],
    by linarith, by linarith, fun _ ↦ hBool_int _, hdrift, hmom, M, hM_pos, hM_bd⟩

/-- Initial-state sharpness: without a bound on the initial state `X 0`, no constant `M` depending
only on `(α, β, θ, p, r)` can bound `∫ ω, (X n ω) ^ r ∂P` for all `n`. Specifically, for any
`M > 0`, `α > 0`, `β > 0`, `2 < p`, and `r > 0`, there exists a nonnegative adapted process `X` on
a probability space satisfying conditional drift `≤ -α` above `β` and conditional `p`-th increment
moment `≤ α ^ p`, yet `M < ∫ ω, (X 0 ω) ^ r ∂P`. -/
theorem exists_initial_moment_gt_of_neg_drift {M α β p r : ℝ} (hM : 0 < M) (hα : 0 < α)
    (hβ : 0 < β) (hp : 2 < p) (hr : 0 < r) :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : ℕ → Bool → ℝ),
      IsProbabilityMeasure P ∧
      StronglyAdapted ℱ X ∧
      (∀ n ω, 0 ≤ X n ω) ∧
      Integrable (fun ω ↦ (X 0 ω) ^ p) P ∧
      (∀ n, Integrable (fun ω ↦ |X (n + 1) ω - X n ω| ^ p) P) ∧
      (∀ n, ∀ᵐ ω ∂P, β < X n ω → (P[fun ω' ↦ X (n + 1) ω' - X n ω' | ℱ n]) ω ≤ -α) ∧
      (∀ n, ∀ᵐ ω ∂P, (P[fun ω' ↦ |X (n + 1) ω' - X n ω'| ^ p | ℱ n]) ω ≤ α ^ p) ∧
      M < ∫ ω, (X 0 ω) ^ r ∂P := by
  obtain ⟨k, hk⟩ := exists_nat_gt (max β ((M + 1) ^ (1 / r)) / α + 1)
  have hk_α_gt : max β ((M + 1) ^ (1 / r)) < (k : ℝ) * α :=
    (div_lt_iff₀ hα).mp (by linarith)
  let X : ℕ → Bool → ℝ := fun n _ ↦ ((k - n : ℕ) : ℝ) * α
  have hadp : StronglyAdapted boolStepFiltration X := fun _ ↦ stronglyMeasurable_const
  have hnn : ∀ n ω, 0 ≤ X n ω := fun n _ ↦ by dsimp only [X]; positivity
  have hdrift : ∀ n, ∀ᵐ ω ∂fairCoinBool, β < X n ω →
      (fairCoinBool[fun ω' ↦ X (n + 1) ω' - X n ω' | boolStepFiltration n]) ω ≤ -α := by
    intro n
    have hconst_fn : (fun ω' : Bool ↦ X (n + 1) ω' - X n ω') =
        fun _ ↦ (((k - (n + 1) : ℕ) : ℝ) * α - ((k - n : ℕ) : ℝ) * α) := rfl
    rw [hconst_fn, condExp_const (boolStepFiltration.le n)]
    refine ae_of_all _ fun _ hXn ↦ ?_
    have hpos : 0 < ((k - n : ℕ) : ℝ) * α := hβ.trans hXn
    have hkn_pos : 0 < k - n := by
      by_contra hzero; simp [show k - n = 0 by omega] at hpos
    have hcast : ((k - n : ℕ) : ℝ) = ((k - (n + 1) : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show k - (n + 1) + 1 = k - n by omega).symm
    rw [hcast]; linarith
  have hmom : ∀ n, ∀ᵐ ω ∂fairCoinBool,
      (fairCoinBool[fun ω' ↦ |X (n + 1) ω' - X n ω'| ^ p | boolStepFiltration n]) ω ≤ α ^ p := by
    intro n
    have hconst_fn : (fun ω' : Bool ↦ |X (n + 1) ω' - X n ω'| ^ p) =
        fun _ ↦ |((k - (n + 1) : ℕ) : ℝ) * α - ((k - n : ℕ) : ℝ) * α| ^ p := rfl
    rw [hconst_fn, condExp_const (boolStepFiltration.le n)]
    refine ae_of_all _ fun _ ↦ ?_
    have habs : |((k - (n + 1) : ℕ) : ℝ) * α - ((k - n : ℕ) : ℝ) * α| ≤ α := by
      rcases lt_or_ge n k with hlt | hge
      · have hcast : ((k - n : ℕ) : ℝ) = ((k - (n + 1) : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show k - (n + 1) + 1 = k - n by omega).symm
        rw [hcast, show ((k - (n + 1) : ℕ) : ℝ) * α - (((k - (n + 1) : ℕ) : ℝ) + 1) * α = -α by
          ring, abs_neg, abs_of_pos hα]
      · simp [show k - (n + 1) = 0 by omega, show k - n = 0 by omega, hα.le]
    exact Real.rpow_le_rpow (abs_nonneg _) habs (by linarith)
  have hM_lt : M < ∫ ω, (X 0 ω) ^ r ∂fairCoinBool := by
    rw [show (fun ω : Bool ↦ (X 0 ω) ^ r) = fun _ ↦ ((k : ℝ) * α) ^ r by ext _; simp [X],
      integral_const]
    simp only [probReal_univ, one_smul]
    have hgt : (M + 1) ^ (1 / r) < (k : ℝ) * α := lt_of_le_of_lt (le_max_right _ _) hk_α_gt
    have hrpow : ((M + 1) ^ (1 / r)) ^ r = M + 1 := by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one]
    linarith [hrpow ▸ Real.rpow_le_rpow (by positivity) hgt.le hr.le]
  exact ⟨fairCoinBool, boolStepFiltration, X, inferInstance, hadp, hnn, Integrable.of_finite,
    fun _ ↦ Integrable.of_finite, hdrift, hmom, hM_lt⟩

end Witnesses

end ProbabilityTheory
