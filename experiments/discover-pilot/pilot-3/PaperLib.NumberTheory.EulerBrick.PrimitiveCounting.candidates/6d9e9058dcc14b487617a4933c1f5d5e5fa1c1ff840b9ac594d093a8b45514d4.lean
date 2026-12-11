module

public import PaperLib.NumberTheory.EulerBrick.PythagoreanProduct
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Countable.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.ZetaValues

/-!
# Counting Primitive Pythagorean Triples and Convergent Hypotenuse Series

Asymptotic enumeration of positive primitive Pythagorean triples ordered by hypotenuse following
D. N. Lehmer, *Asymptotic evaluation of certain totient sums*, Amer. J. Math. 22(4) (1900),
293–335, together with sharp two-sided bounds on the convergent inverse-square hypotenuse series:

1. **Finite sets and Euclid bijection**: `PythagoreanTriple.posPrimitiveBelow` and
   `PythagoreanTriple.euclidPairBelow` satisfy
   `(posPrimitiveBelow K).card = 2 * (euclidPairBelow K).card` and agree with the symmetric
   opposite-parity coprime lattice count on `Ico 1 K ×ˢ Ico 1 K`.
2. **Lehmer's asymptotic formula**: Möbius inversion on coprime versus odd-odd coprime lattice
   points in the quarter-disk of radius `√K`, antitone sum-integral comparisons, and the Dirichlet
   series `∑ μ(d) / d ^ 2 = 6 / π ^ 2` and `∑_{d odd} μ(d) / d ^ 2 = 8 / π ^ 2` yield
   `(posPrimitiveBelow K).card = K / π + o(K)` as `K → ∞`.
3. **Convergent inverse-square hypotenuse series**: on `PythagoreanTriple.PosPrimitiveTriple`,
   the series `∑' t, 1 / r(t) ^ 2` and `∑' t, 1 / (2 * r(t) ^ 2)` converge, with explicit
   two-sided bounds `0.0537 < ∑' t, 1 / (2 * r(t) ^ 2) < 0.06`.

## Main declarations

* `PythagoreanTriple.instDecidableIsPosPrimitive`, `PythagoreanTriple.posPrimitiveBelow`,
  `PythagoreanTriple.posPrimitiveBelow_def`, `PythagoreanTriple.mem_posPrimitiveBelow`,
  `PythagoreanTriple.posPrimitiveBelow_mono`,
  `PythagoreanTriple.posPrimitiveBelow_eq_empty_of_le_five`.
* `PythagoreanTriple.euclidPairBelow`, `PythagoreanTriple.euclidPairBelow_def`,
  `PythagoreanTriple.mem_euclidPairBelow`, `PythagoreanTriple.card_posPrimitiveBelow_eq_two_mul`,
  `PythagoreanTriple.card_posPrimitiveBelow_eq_card_coprime_odd_sum`,
  `PythagoreanTriple.card_posPrimitiveBelow_six`.
* `PythagoreanTriple.tendsto_card_posPrimitiveBelow_div`,
  `PythagoreanTriple.card_posPrimitiveBelow_sub_div_pi_isLittleO`.
* `PythagoreanTriple.PosPrimitiveTriple`, `PythagoreanTriple.posPrimitiveTriple_def`,
  `PythagoreanTriple.instCountablePosPrimitiveTriple`,
  `PythagoreanTriple.summable_inv_two_mul_hyp_sq`,
  `PythagoreanTriple.summable_inv_hyp_sq`,
  `PythagoreanTriple.tsum_inv_hyp_sq_eq_two_mul`,
  `PythagoreanTriple.sum_posPrimitiveBelow_inv_two_mul_hyp_sq_le_tsum`,
  `PythagoreanTriple.tsum_inv_two_mul_hyp_sq_gt`,
  `PythagoreanTriple.tsum_inv_two_mul_hyp_sq_lt_six_hundredths`,
  `PythagoreanTriple.tsum_inv_two_mul_hyp_sq_lt`,
  `PythagoreanTriple.sum_posPrimitiveBelow_inv_two_mul_hyp_sq_lt`.
-/

public section

open Asymptotics Filter Set
open scoped ArithmeticFunction.Moebius Topology

namespace PythagoreanTriple

/-! ### Section 1: Finite Sets of Positive Primitive Triples and Euclid Bijection -/

/-- Decidability of `PythagoreanTriple.IsPosPrimitive` on integer triples. -/
instance instDecidableIsPosPrimitive (x y z : ℤ) : Decidable (IsPosPrimitive x y z) :=
  decidable_of_iff ((x * x + y * y = z * z) ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ Int.gcd x y = 1)
    isPosPrimitive_iff.symm

/-- The finite set of positive primitive Pythagorean triples `(p, q, r)` with `r < K`. -/
def posPrimitiveBelow (K : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  (Finset.Ioo (0 : ℤ) K ×ˢ Finset.Ioo (0 : ℤ) K ×ˢ Finset.Ioo (0 : ℤ) K).filter fun t ↦
    IsPosPrimitive t.1 t.2.1 t.2.2

/-- Defining formula for `PythagoreanTriple.posPrimitiveBelow`. -/
theorem posPrimitiveBelow_def (K : ℕ) :
    posPrimitiveBelow K =
      (Finset.Ioo (0 : ℤ) K ×ˢ Finset.Ioo (0 : ℤ) K ×ˢ Finset.Ioo (0 : ℤ) K).filter fun t ↦
        IsPosPrimitive t.1 t.2.1 t.2.2 := by
  rfl

/-- Membership in `PythagoreanTriple.posPrimitiveBelow`: a triple lies below `K` iff it is
positive primitive and its hypotenuse is strictly less than `K`. -/
@[simp]
theorem mem_posPrimitiveBelow {K : ℕ} {t : ℤ × ℤ × ℤ} :
    t ∈ posPrimitiveBelow K ↔ IsPosPrimitive t.1 t.2.1 t.2.2 ∧ t.2.2 < (K : ℤ) := by
  rw [posPrimitiveBelow_def, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
    Finset.mem_Ioo, Finset.mem_Ioo, Finset.mem_Ioo]
  exact ⟨fun h ↦ ⟨h.2, h.1.2.2.2⟩, fun ⟨hp, hK⟩ ↦
    ⟨⟨⟨hp.pos_left, hp.lt_hypotenuse_left.trans hK⟩,
      ⟨hp.pos_right, hp.lt_hypotenuse_right.trans hK⟩, ⟨hp.pos_hyp, hK⟩⟩, hp⟩⟩

/-- Monotonicity of `PythagoreanTriple.posPrimitiveBelow` in the hypotenuse cutoff `K`. -/
theorem posPrimitiveBelow_mono {K₁ K₂ : ℕ} (h : K₁ ≤ K₂) :
    posPrimitiveBelow K₁ ⊆ posPrimitiveBelow K₂ := fun _ ht ↦
  mem_posPrimitiveBelow.mpr ⟨(mem_posPrimitiveBelow.mp ht).1,
    (mem_posPrimitiveBelow.mp ht).2.trans_le (by exact_mod_cast h)⟩

/-- No positive primitive Pythagorean triple has hypotenuse strictly below `5`. -/
theorem posPrimitiveBelow_eq_empty_of_le_five {K : ℕ} (hK : K ≤ 5) :
    posPrimitiveBelow K = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro t ht
  obtain ⟨hp, htK⟩ := mem_posPrimitiveBelow.mp ht
  obtain ⟨m, n, _, _, _, _, _, hz⟩ := hp.exists_euclid
  have : (5 : ℤ) ≤ t.2.2 := by rw [hz]; nlinarith
  omega

/-- The finite set of Euclid parameter pairs `(m, n) : ℕ × ℕ` with `0 < n < m`,
`Nat.Coprime m n`, `(m + n) % 2 = 1`, and `m ^ 2 + n ^ 2 < K`. -/
def euclidPairBelow (K : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range K ×ˢ Finset.range K).filter fun p ↦
    0 < p.2 ∧ p.2 < p.1 ∧ Nat.Coprime p.1 p.2 ∧ (p.1 + p.2) % 2 = 1 ∧ p.1 ^ 2 + p.2 ^ 2 < K

/-- Defining formula for `PythagoreanTriple.euclidPairBelow`. -/
theorem euclidPairBelow_def (K : ℕ) :
    euclidPairBelow K =
      (Finset.range K ×ˢ Finset.range K).filter fun p ↦
        0 < p.2 ∧ p.2 < p.1 ∧ Nat.Coprime p.1 p.2 ∧ (p.1 + p.2) % 2 = 1 ∧
          p.1 ^ 2 + p.2 ^ 2 < K := by
  rfl

/-- Membership in `PythagoreanTriple.euclidPairBelow`. -/
@[simp]
theorem mem_euclidPairBelow {K : ℕ} {p : ℕ × ℕ} :
    p ∈ euclidPairBelow K ↔
      0 < p.2 ∧ p.2 < p.1 ∧ Nat.Coprime p.1 p.2 ∧ (p.1 + p.2) % 2 = 1 ∧
        p.1 ^ 2 + p.2 ^ 2 < K := by
  rw [euclidPairBelow_def, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Finset.mem_range]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨?_, ?_⟩, h⟩⟩ <;> nlinarith [h.1, h.2.1, h.2.2.2.2]

private def euclidOddTriple (p : ℕ × ℕ) : ℤ × ℤ × ℤ :=
  ((p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2, 2 * (p.1 : ℤ) * (p.2 : ℤ), (p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2)

private def euclidEvenTriple (p : ℕ × ℕ) : ℤ × ℤ × ℤ :=
  (2 * (p.1 : ℤ) * (p.2 : ℤ), (p.1 : ℤ) ^ 2 - (p.2 : ℤ) ^ 2, (p.1 : ℤ) ^ 2 + (p.2 : ℤ) ^ 2)

private lemma euclidOddTriple_injective : Function.Injective euclidOddTriple := by
  rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h
  simp only [euclidOddTriple, Prod.mk.injEq] at h
  exact congrArg₂ Prod.mk
    (Nat.cast_injective (R := ℤ)
      ((sq_eq_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp (by linarith)))
    (Nat.cast_injective (R := ℤ)
      ((sq_eq_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp (by linarith)))

private lemma euclidEvenTriple_injective : Function.Injective euclidEvenTriple := by
  rintro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h
  simp only [euclidEvenTriple, Prod.mk.injEq] at h
  exact congrArg₂ Prod.mk
    (Nat.cast_injective (R := ℤ)
      ((sq_eq_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp (by linarith)))
    (Nat.cast_injective (R := ℤ)
      ((sq_eq_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mp (by linarith)))

private lemma euclidOddTriple_ne_euclidEvenTriple {p₁ p₂ : ℕ × ℕ}
    (hp₁ : (p₁.1 + p₁.2) % 2 = 1) : euclidOddTriple p₁ ≠ euclidEvenTriple p₂ := by
  intro heq
  have hm : ((p₁.1 : ℤ) ^ 2) % 2 = (p₁.1 : ℤ) % 2 := by
    rw [sq, Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one (p₁.1 : ℤ) with h | h <;> rw [h] <;> decide
  have hn : ((p₁.2 : ℤ) ^ 2) % 2 = (p₁.2 : ℤ) % 2 := by
    rw [sq, Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one (p₁.2 : ℤ) with h | h <;> rw [h] <;> decide
  have heq1 : (p₁.1 : ℤ) ^ 2 - (p₁.2 : ℤ) ^ 2 = 2 * ((p₂.1 : ℤ) * (p₂.2 : ℤ)) := by
    simpa [euclidOddTriple, euclidEvenTriple, mul_assoc] using congrArg Prod.fst heq
  omega

/-- Each Euclid parameter pair `(m, n) ∈ euclidPairBelow K` produces two distinct triples in
`posPrimitiveBelow K` by swapping legs, giving the exact `2`-to-`1` count. -/
theorem card_posPrimitiveBelow_eq_two_mul (K : ℕ) :
    (posPrimitiveBelow K).card = 2 * (euclidPairBelow K).card := by
  have hsub : (euclidPairBelow K).image euclidOddTriple ∪
      (euclidPairBelow K).image euclidEvenTriple = posPrimitiveBelow K := by
    ext ⟨x, y, z⟩
    simp only [Finset.mem_union, Finset.mem_image, mem_posPrimitiveBelow]
    constructor
    · rintro (⟨⟨m, n⟩, hp, hmn⟩ | ⟨⟨m, n⟩, hp, hmn⟩) <;>
      · rw [mem_euclidPairBelow] at hp
        simp only [euclidOddTriple, euclidEvenTriple, Prod.mk.injEq] at hmn
        rcases hmn with ⟨rfl, rfl, rfl⟩
        have hpar : ((m : ℤ) + (n : ℤ)) % 2 = 1 := by exact_mod_cast hp.2.2.2.1
        first
        | exact ⟨isPosPrimitive_euclid_odd_left (by exact_mod_cast hp.1)
            (by exact_mod_cast hp.2.1) hp.2.2.1 hpar, by exact_mod_cast hp.2.2.2.2⟩
        | exact ⟨isPosPrimitive_euclid_even_left (by exact_mod_cast hp.1)
            (by exact_mod_cast hp.2.1) hp.2.2.1 hpar, by exact_mod_cast hp.2.2.2.2⟩
    · rintro ⟨hp, hzK⟩
      obtain ⟨m, n, hn, hnm, hcop, hpar, hxy, rfl⟩ := isPosPrimitive_iff_euclid.mp hp
      lift m to ℕ using (by omega : 0 ≤ m)
      lift n to ℕ using (by omega : 0 ≤ n)
      have hmem : (m, n) ∈ euclidPairBelow K := mem_euclidPairBelow.mpr
        ⟨by omega, by omega, by rwa [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast],
          by omega, by exact_mod_cast hzK⟩
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨(m, n), hmem, rfl⟩
      · exact Or.inr ⟨(m, n), hmem, rfl⟩
  have hdisj : Disjoint ((euclidPairBelow K).image euclidOddTriple)
      ((euclidPairBelow K).image euclidEvenTriple) := by
    rw [Finset.disjoint_left]
    intro _ ht₁ ht₂
    obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp ht₁
    obtain ⟨p₂, _, heq⟩ := Finset.mem_image.mp ht₂
    exact euclidOddTriple_ne_euclidEvenTriple (mem_euclidPairBelow.mp hp₁).2.2.2.1 heq.symm
  rw [← hsub, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ euclidOddTriple_injective,
    Finset.card_image_of_injective _ euclidEvenTriple_injective, two_mul]

/-- Symmetric `(m, n) ↔ (n, m)` form of the positive primitive triple count over coprime
opposite-parity pairs in `Ico 1 K ×ˢ Ico 1 K`. -/
theorem card_posPrimitiveBelow_eq_card_coprime_odd_sum (K : ℕ) :
    (posPrimitiveBelow K).card =
      ((Finset.Ico 1 K ×ˢ Finset.Ico 1 K).filter fun p ↦
        Nat.Coprime p.1 p.2 ∧ (p.1 + p.2) % 2 = 1 ∧ p.1 ^ 2 + p.2 ^ 2 < K).card := by
  let S := (Finset.Ico 1 K ×ˢ Finset.Ico 1 K).filter fun p ↦
    Nat.Coprime p.1 p.2 ∧ (p.1 + p.2) % 2 = 1 ∧ p.1 ^ 2 + p.2 ^ 2 < K
  have hunion : S = euclidPairBelow K ∪ (euclidPairBelow K).image Prod.swap := by
    ext ⟨m, n⟩
    simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_union,
      Finset.mem_image, mem_euclidPairBelow, Prod.swap]
    refine ⟨fun ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, hcop, hpar, hsq⟩ ↦ ?_, ?_⟩
    · rcases lt_trichotomy n m with hlt | rfl | hgt
      · exact Or.inl ⟨by omega, hlt, hcop, hpar, hsq⟩
      · omega
      · exact Or.inr ⟨(n, m), ⟨by omega, hgt, hcop.symm, by omega, by linarith⟩, rfl⟩
    · rintro (⟨hn, hnm, hcop, hpar, hsq⟩ | ⟨⟨a, b⟩, ⟨hb, hba, hcop, hpar, hsq⟩, heq⟩)
      · exact ⟨⟨⟨by omega, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩, hcop, hpar, hsq⟩
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact ⟨⟨⟨by omega, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩, hcop.symm,
          by omega, by linarith⟩
  have hdisj : Disjoint (euclidPairBelow K) ((euclidPairBelow K).image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨m, n⟩ h₁ h₂
    obtain ⟨⟨a, b⟩, ha, heq⟩ := Finset.mem_image.mp h₂
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rw [mem_euclidPairBelow] at h₁ ha; omega
  change (posPrimitiveBelow K).card = S.card
  rw [card_posPrimitiveBelow_eq_two_mul, hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Prod.swap_injective, two_mul]

/-- Concrete check at `K = 6`: the triples with hypotenuse `< 6` are `(3, 4, 5)` and
`(4, 3, 5)`. -/
theorem card_posPrimitiveBelow_six : (posPrimitiveBelow 6).card = 2 := by
  rw [card_posPrimitiveBelow_eq_two_mul]; decide

/-! ### Section 2: Quarter-Disk Lattice Counts, Möbius Series, and Lehmer's Asymptotic Formula -/

private lemma cont_intervalIntegrable {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    IntervalIntegrable f MeasureTheory.volume a b :=
  hf.intervalIntegrable a b

private lemma integral_sqrt_sub_sq {R B : ℝ} (hR : 0 ≤ R) (hB : Real.sqrt R ≤ B) :
    ∫ x in (0 : ℝ)..B, Real.sqrt (R - x ^ 2) = (Real.pi / 4) * R := by
  have h01 : ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) = Real.pi / 4 := by
    have hcont : Continuous fun x : ℝ ↦ Real.sqrt (1 - x ^ 2) := by fun_prop
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (cont_intervalIntegrable hcont (-1) 0) (cont_intervalIntegrable hcont 0 1)
    have hneg := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := (0 : ℝ))
      (fun x ↦ Real.sqrt (1 - x ^ 2))
    simp_rw [neg_sq] at hneg
    have hsymm : (∫ x in (-1 : ℝ)..0, Real.sqrt (1 - x ^ 2)) =
        ∫ x in (0 : ℝ)..1, Real.sqrt (1 - x ^ 2) := by simpa using hneg
    rw [hsymm, integral_sqrt_one_sub_sq] at hadd; linarith
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · have hz : ∀ x ∈ uIoc (0 : ℝ) B, Real.sqrt (0 - x ^ 2) = 0 := fun x _ ↦
      Real.sqrt_eq_zero_of_nonpos (by nlinarith [sq_nonneg x])
    rw [intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ hz)]; simp
  · set s := Real.sqrt R
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hR_pos
    have hs_sq : s ^ 2 = R := Real.sq_sqrt hR
    have hcont : Continuous fun x : ℝ ↦ Real.sqrt (R - x ^ 2) := by fun_prop
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (cont_intervalIntegrable hcont 0 s) (cont_intervalIntegrable hcont s B)
    have htail : ∫ x in s..B, Real.sqrt (R - x ^ 2) = 0 := by
      have hz : ∀ x ∈ uIoc s B, Real.sqrt (R - x ^ 2) = 0 := fun x hx ↦ by
        rw [uIoc_of_le hB, mem_Ioc] at hx
        exact Real.sqrt_eq_zero_of_nonpos (by nlinarith [hx.1, hs_pos])
      rw [intervalIntegral.integral_congr_ae (MeasureTheory.ae_of_all _ hz),
        intervalIntegral.integral_zero]
    have hmain : ∫ x in (0 : ℝ)..s, Real.sqrt (R - x ^ 2) = (Real.pi / 4) * R := by
      have hcongr : ∀ x : ℝ, Real.sqrt (R - x ^ 2) = s * Real.sqrt (1 - (x / s) ^ 2) := fun x ↦ by
        have hrew : R - x ^ 2 = s ^ 2 * (1 - (x / s) ^ 2) := by
          rw [← hs_sq]; field_simp [hs_pos.ne']
        rw [hrew, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le]
      simp_rw [hcongr]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_div (fun t ↦ Real.sqrt (1 - t ^ 2)) hs_pos.ne']
      simp only [zero_div, div_self hs_pos.ne', smul_eq_mul, h01, ← hs_sq]; ring
    linarith

private noncomputable def stepDiskCount (k : ℕ) (R : ℝ) : ℕ :=
  ((Finset.range (⌊Real.sqrt R⌋₊ + 1) ×ˢ Finset.range (⌊Real.sqrt R⌋₊ + 1)).filter
    fun p : ℕ × ℕ ↦ ((k * p.1 + 1 : ℕ) : ℝ) ^ 2 + ((k * p.2 + 1 : ℕ) : ℝ) ^ 2 < R).card

private lemma abs_stepDiskCount_sub_le {k : ℕ} (hk : 0 < k) {R : ℝ} (hR : 0 ≤ R) :
    |(stepDiskCount k R : ℝ) - (Real.pi / (4 * (k : ℝ) ^ 2)) * R| ≤ 3 * Real.sqrt R + 1 := by
  set m := ⌊Real.sqrt R⌋₊
  set N := m + 1
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkb : ∀ b : ℕ, (0 : ℝ) ≤ (k : ℝ) * b := fun b ↦ by positivity
  have hN_gt : Real.sqrt R < (N : ℝ) := by push_cast [N]; exact Nat.lt_floor_add_one _
  have hkN : (N : ℝ) ≤ (k : ℝ) * (N : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right hkR (Nat.cast_nonneg N)]
  let h : ℝ → ℝ := fun t ↦ Real.sqrt (R - ((k : ℝ) * t + 1) ^ 2) / (k : ℝ)
  have hf_eq : (stepDiskCount k R : ℝ) = ∑ a ∈ Finset.range N,
      (((Finset.range N).filter fun b : ℕ ↦
        ((k * a + 1 : ℕ) : ℝ) ^ 2 + ((k * b + 1 : ℕ) : ℝ) ^ 2 < R).card : ℝ) := by
    rw [stepDiskCount, Finset.card_filter, Finset.sum_product]; push_cast
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.card_filter]; push_cast; rfl
  have hfib : ∀ a ∈ Finset.range N,
      |(((Finset.range N).filter fun b : ℕ ↦
          ((k * a + 1 : ℕ) : ℝ) ^ 2 + ((k * b + 1 : ℕ) : ℝ) ^ 2 < R).card : ℝ) - h a| ≤ 1 := by
    intro a _
    set S := R - ((k : ℝ) * (a : ℝ) + 1) ^ 2
    set v := (Real.sqrt S - 1) / (k : ℝ)
    have hv_eq : v = h a - 1 / (k : ℝ) := by dsimp [v, h]; ring
    have hset : ((Finset.range N).filter fun b : ℕ ↦
        ((k * a + 1 : ℕ) : ℝ) ^ 2 + ((k * b + 1 : ℕ) : ℝ) ^ 2 < R) = Finset.range ⌈v⌉₊ := by
      ext b; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
      constructor
      · rintro ⟨_, hbR⟩
        push_cast at hbR
        have hS_pos : 0 < S := by nlinarith [hkb b]
        have hbsq : ((k : ℝ) * (b : ℝ) + 1) ^ 2 < (Real.sqrt S) ^ 2 := by
          rw [Real.sq_sqrt hS_pos.le]; linarith
        have hblt : (k : ℝ) * (b : ℝ) + 1 < Real.sqrt S := by
          nlinarith [Real.sqrt_nonneg S, hkb b]
        dsimp [v]; rw [lt_div_iff₀ hk_pos]; linarith
      · intro hbv
        have hblt : (k : ℝ) * (b : ℝ) + 1 < Real.sqrt S := by
          dsimp [v] at hbv; rw [lt_div_iff₀ hk_pos] at hbv; linarith
        have h1lt : 1 < Real.sqrt S := by linarith [hkb b]
        have hS_pos : 0 < S := Real.sqrt_pos.mp (by linarith)
        have hbsq : ((k : ℝ) * (b : ℝ) + 1) ^ 2 < S := by
          have := sq_lt_sq' (by linarith [hkb b]) hblt
          rwa [Real.sq_sqrt hS_pos.le] at this
        have huR : Real.sqrt S ≤ Real.sqrt R :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ((k : ℝ) * a + 1)])
        have hbN : b < N := by
          have : (b : ℝ) < (k : ℝ) * (b : ℝ) + 1 := by
            nlinarith [(show (0 : ℝ) ≤ b by positivity), hkR]
          exact_mod_cast (this.trans hblt).trans (huR.trans_lt hN_gt)
        exact ⟨hbN, by push_cast; linarith⟩
    rw [hset, Finset.card_range, abs_le]
    have hinv_pos : 0 < 1 / (k : ℝ) := by positivity
    have hinv_le : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hkR hk_pos.le
    rcases le_or_gt v 0 with hv | hv
    · rw [Nat.ceil_eq_zero.mpr hv, Nat.cast_zero]
      have hh0 : 0 ≤ h a := div_nonneg (Real.sqrt_nonneg _) hk_pos.le
      constructor <;> linarith
    · have hle := Nat.le_ceil v
      have hlt := (Nat.ceil_lt_add_one hv.le).le
      constructor <;> linarith
  have hh_anti : AntitoneOn h (Icc (0 : ℝ) ((0 : ℝ) + N)) := fun a ha b _ hab ↦ by
    have h1 : 0 ≤ (k : ℝ) * a + 1 := by linarith [mul_nonneg hk_pos.le ha.1]
    have h2 : (k : ℝ) * a + 1 ≤ (k : ℝ) * b + 1 := by
      linarith [mul_le_mul_of_nonneg_left hab hk_pos.le]
    exact div_le_div_of_nonneg_right
      (Real.sqrt_le_sqrt (by linarith [pow_le_pow_left₀ h1 h2 2])) hk_pos.le
  have hsum_le := hh_anti.sum_le_integral
  have hint_le := hh_anti.integral_le_sum
  simp only [zero_add] at hsum_le hint_le
  have hhN : h N = 0 := by
    dsimp [h]
    have hgt : Real.sqrt R < (k : ℝ) * (N : ℝ) + 1 := by linarith
    have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg R]) hgt
    rw [Real.sq_sqrt hR] at hsq
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith), zero_div]
  have hsum_eq : ∑ i ∈ Finset.range N, h i = h 0 + ∑ i ∈ Finset.range N, h (i + 1 : ℕ) := by
    have h1 := Finset.sum_range_succ' (fun i : ℕ ↦ h i) m
    have h2 := Finset.sum_range_succ (fun i : ℕ ↦ h (i + 1 : ℕ)) m
    simp only [Nat.cast_zero] at h1; linarith [hhN]
  have hh0_le : h 0 ≤ Real.sqrt R :=
    (div_le_self (Real.sqrt_nonneg _) hkR).trans (Real.sqrt_le_sqrt (by linarith))
  have hint_val :
      |(∫ t in (0 : ℝ)..N, h t) - (Real.pi / (4 * (k : ℝ) ^ 2)) * R| ≤ Real.sqrt R := by
    have hsub : ∫ t in (0 : ℝ)..N, h t =
        (1 / (k : ℝ) ^ 2) * ∫ u in (1 : ℝ)..((k : ℝ) * (N : ℝ) + 1), Real.sqrt (R - u ^ 2) := by
      dsimp [h]; simp_rw [div_eq_mul_inv, mul_comm _ (k : ℝ)⁻¹]
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_mul_add (fun u ↦ Real.sqrt (R - u ^ 2)) hk_pos.ne']
      simp only [mul_zero, zero_add, smul_eq_mul]; ring
    have hcont : Continuous fun u : ℝ ↦ Real.sqrt (R - u ^ 2) := by fun_prop
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (cont_intervalIntegrable hcont 0 1)
      (cont_intervalIntegrable hcont 1 ((k : ℝ) * (N : ℝ) + 1))
    have hfull : ∫ u in (0 : ℝ)..((k : ℝ) * (N : ℝ) + 1), Real.sqrt (R - u ^ 2) =
        (Real.pi / 4) * R :=
      integral_sqrt_sub_sq hR (by linarith)
    have h01_nn : 0 ≤ ∫ u in (0 : ℝ)..1, Real.sqrt (R - u ^ 2) :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ Real.sqrt_nonneg _
    have h01_le : ∫ u in (0 : ℝ)..1, Real.sqrt (R - u ^ 2) ≤ Real.sqrt R :=
      (intervalIntegral.integral_mono_on (g := fun _ ↦ Real.sqrt R) zero_le_one
        (cont_intervalIntegrable hcont 0 1) intervalIntegrable_const fun u _ ↦
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])).trans_eq (by simp)
    have hinv_le : (1 / (k : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith [hkR]) (by positivity)
    have hprod_le :
        (1 / (k : ℝ) ^ 2) * (∫ u in (0 : ℝ)..1, Real.sqrt (R - u ^ 2)) ≤ Real.sqrt R :=
      (mul_le_of_le_one_left h01_nn hinv_le).trans h01_le
    have hprod_nn : 0 ≤ (1 / (k : ℝ) ^ 2) * ∫ u in (0 : ℝ)..1, Real.sqrt (R - u ^ 2) :=
      mul_nonneg (by positivity) h01_nn
    have hrew : (1 / (k : ℝ) ^ 2) * ((Real.pi / 4) * R) = (Real.pi / (4 * (k : ℝ) ^ 2)) * R := by
      ring
    have hK' : (∫ u in (1 : ℝ)..((k : ℝ) * (N : ℝ) + 1), Real.sqrt (R - u ^ 2)) =
        (Real.pi / 4) * R - (∫ u in (0 : ℝ)..1, Real.sqrt (R - u ^ 2)) := by linarith
    rw [hsub, hK', abs_le]; constructor <;> linarith
  have hdiff1 : |(stepDiskCount k R : ℝ) - ∑ a ∈ Finset.range N, h a| ≤ Real.sqrt R + 1 := by
    rw [hf_eq, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum hfib).trans (by simp [N]; linarith [Nat.floor_le (Real.sqrt_nonneg R)]))
  have hdiff2 :
      |∑ a ∈ Finset.range N, h a - (Real.pi / (4 * (k : ℝ) ^ 2)) * R| ≤ 2 * Real.sqrt R := by
    rw [abs_le] at hint_val ⊢
    constructor <;> linarith [Real.sqrt_nonneg R]
  exact (abs_sub_le _ _ _).trans ((add_le_add hdiff1 hdiff2).trans_eq (by ring))

private def stepCoprimeBelow (k K : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico 1 K ×ˢ Finset.Ico 1 K).filter fun p : ℕ × ℕ ↦
    p.1 % k = 1 % k ∧ p.2 % k = 1 % k ∧ Nat.Coprime p.1 p.2 ∧ p.1 ^ 2 + p.2 ^ 2 < K

private lemma card_posPrimitiveBelow_eq_stepCoprime_sub (K : ℕ) :
    ((posPrimitiveBelow K).card : ℝ) =
      (stepCoprimeBelow 1 K).card - (stepCoprimeBelow 2 K).card := by
  have hsub : stepCoprimeBelow 2 K ⊆ stepCoprimeBelow 1 K := fun p hp ↦ by
    simp only [stepCoprimeBelow, Finset.mem_filter, Nat.mod_one, true_and] at hp ⊢
    exact ⟨hp.1, hp.2.2.2⟩
  have hsdiff : stepCoprimeBelow 1 K \ stepCoprimeBelow 2 K =
      (Finset.Ico 1 K ×ˢ Finset.Ico 1 K).filter fun p ↦
        Nat.Coprime p.1 p.2 ∧ (p.1 + p.2) % 2 = 1 ∧ p.1 ^ 2 + p.2 ^ 2 < K := by
    ext ⟨m, n⟩
    simp only [stepCoprimeBelow, Finset.mem_sdiff, Finset.mem_filter, Nat.mod_one, true_and]
    refine ⟨fun ⟨⟨hmn, hcop, hsq⟩, hnot⟩ ↦ ⟨hmn, hcop, ?_, hsq⟩,
      fun ⟨hmn, hcop, hpar, hsq⟩ ↦ ⟨⟨hmn, hcop, hsq⟩, fun ⟨_, hm, hn, _, _⟩ ↦ by omega⟩⟩
    by_contra hpar
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · have hdvd : 2 ∣ Nat.gcd m n :=
        Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hm) (Nat.dvd_of_mod_eq_zero (by omega))
      rw [hcop.gcd_eq_one] at hdvd; omega
    · exact hnot ⟨hmn, hm, by omega, hcop, hsq⟩
  rw [card_posPrimitiveBelow_eq_card_coprime_odd_sum, ← hsdiff, Finset.card_sdiff_of_subset hsub,
    Nat.cast_sub (Finset.card_le_card hsub)]

private lemma sum_divisors_moebius_real (n : ℕ) :
    (∑ d ∈ n.divisors, (μ d : ℝ)) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  exact_mod_cast h

private lemma card_stepCoprimeBelow_eq_moebius_sum {k : ℕ} (hk : k = 1 ∨ k = 2) (K : ℕ) :
    ((stepCoprimeBelow k K).card : ℝ) =
      ∑ d ∈ (Finset.Icc 1 K.sqrt).filter (fun d ↦ d % k = 1 % k),
        (μ d : ℝ) * (stepDiskCount k ((K : ℝ) / (d : ℝ) ^ 2) : ℝ) := by
  let U := (Finset.Ico 1 K ×ˢ Finset.Ico 1 K).filter fun p : ℕ × ℕ ↦
    p.1 % k = 1 % k ∧ p.2 % k = 1 % k ∧ p.1 ^ 2 + p.2 ^ 2 < K
  let D := (Finset.Icc 1 K.sqrt).filter fun d ↦ d % k = 1 % k
  have h1 : ((stepCoprimeBelow k K).card : ℝ) =
      ∑ p ∈ U, ∑ d ∈ (Nat.gcd p.1 p.2).divisors, (μ d : ℝ) := by
    have hfilt : stepCoprimeBelow k K = U.filter fun p ↦ Nat.Coprime p.1 p.2 := by
      ext p; simp only [stepCoprimeBelow, U, Finset.mem_filter]; tauto
    rw [hfilt, Finset.card_filter]; push_cast
    exact Finset.sum_congr rfl fun _ _ ↦ (sum_divisors_moebius_real _).symm
  have hdiv_eq : ∀ p ∈ U, (Nat.gcd p.1 p.2).divisors = D.filter fun d ↦ d ∣ p.1 ∧ d ∣ p.2 := by
    intro p hp
    simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hp
    ext d; simp only [D, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors, Nat.dvd_gcd_iff]
    refine ⟨fun ⟨⟨hd1, hd2⟩, _⟩ ↦ ⟨⟨⟨Nat.pos_of_dvd_of_pos hd1 hp.1.1.1,
      Nat.le_sqrt.mpr (by have := Nat.le_of_dvd hp.1.1.1 hd1; nlinarith [hp.2.2.2])⟩, ?_⟩,
      hd1, hd2⟩, fun ⟨_, hd1, hd2⟩ ↦ ⟨⟨hd1, hd2⟩, (Nat.gcd_pos_of_pos_left _ hp.1.1.1).ne'⟩⟩
    rcases hk with rfl | rfl
    · exact Nat.mod_one d
    · obtain ⟨q, hq⟩ := hd1
      have hp_mod := hp.2.1; rw [hq, Nat.mul_mod] at hp_mod
      rcases Nat.mod_two_eq_zero_or_one d with hd0 | hd1
      · rw [hd0] at hp_mod; simp at hp_mod
      · exact hd1
  have h2 : ∑ p ∈ U, ∑ d ∈ (Nat.gcd p.1 p.2).divisors, (μ d : ℝ) =
      ∑ d ∈ D, ∑ p ∈ U.filter (fun p ↦ d ∣ p.1 ∧ d ∣ p.2), (μ d : ℝ) := by
    calc ∑ p ∈ U, ∑ d ∈ (Nat.gcd p.1 p.2).divisors, (μ d : ℝ)
      _ = ∑ p ∈ U, ∑ d ∈ D, if d ∣ p.1 ∧ d ∣ p.2 then (μ d : ℝ) else 0 :=
          Finset.sum_congr rfl fun p hp ↦ by rw [hdiv_eq p hp, Finset.sum_filter]
      _ = ∑ d ∈ D, ∑ p ∈ U.filter (fun p ↦ d ∣ p.1 ∧ d ∣ p.2), (μ d : ℝ) :=
          Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm)
  rw [h1, h2]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_Icc] at hd
  have hd_pos : 0 < d := hd.1.1
  have hk_pos : 0 < k := by rcases hk with rfl | rfl <;> omega
  have hdR_pos : (0 : ℝ) < (d : ℝ) ^ 2 := by positivity
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]; congr 1; apply Nat.cast_inj.mpr
  set N := ⌊Real.sqrt ((K : ℝ) / (d : ℝ) ^ 2)⌋₊ + 1
  have hN_gt : Real.sqrt ((K : ℝ) / (d : ℝ) ^ 2) < (N : ℝ) := by
    push_cast [N]; exact Nat.lt_floor_add_one _
  let B := (Finset.range N ×ˢ Finset.range N).filter fun p : ℕ × ℕ ↦
    ((k * p.1 + 1 : ℕ) : ℝ) ^ 2 + ((k * p.2 + 1 : ℕ) : ℝ) ^ 2 < (K : ℝ) / (d : ℝ) ^ 2
  let φ : ℕ × ℕ → ℕ × ℕ := fun p ↦ (d * (k * p.1 + 1), d * (k * p.2 + 1))
  have hφ_inj : Function.Injective φ := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    simp only [φ, Prod.mk.injEq] at h
    exact congrArg₂ Prod.mk
      (Nat.mul_left_cancel hk_pos (Nat.add_right_cancel (Nat.mul_left_cancel hd_pos h.1)))
      (Nat.mul_left_cancel hk_pos (Nat.add_right_cancel (Nat.mul_left_cancel hd_pos h.2)))
  have himg : U.filter (fun p ↦ d ∣ p.1 ∧ d ∣ p.2) = B.image φ := by
    ext ⟨m, n⟩
    simp only [U, B, φ, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_image,
      Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨⟨hm1, _⟩, ⟨hn1, _⟩⟩, hmk, hnk, hsq⟩, ⟨u, rfl⟩, ⟨v, rfl⟩⟩
      have hu1 : 1 ≤ u := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm1
      have hv1 : 1 ≤ v := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn1
      have hu_eq : k * ((u - 1) / k) + 1 = u := by
        rcases hk with rfl | rfl <;> [omega; (rw [Nat.mul_mod, hd.2] at hmk; omega)]
      have hv_eq : k * ((v - 1) / k) + 1 = v := by
        rcases hk with rfl | rfl <;> [omega; (rw [Nat.mul_mod, hd.2] at hnk; omega)]
      have hsqR : (u : ℝ) ^ 2 + (v : ℝ) ^ 2 < (K : ℝ) / (d : ℝ) ^ 2 := by
        rw [lt_div_iff₀ hdR_pos]
        have : ((d * u) ^ 2 + (d * v) ^ 2 : ℝ) < (K : ℝ) := by exact_mod_cast hsq
        nlinarith
      have huN : (u - 1) / k < N := by
        have hu_lt := Real.lt_sqrt_of_sq_lt (x := (u : ℝ)) (by linarith [sq_nonneg (v : ℝ)])
        exact_mod_cast (Nat.cast_le.mpr ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))).trans_lt
          (hu_lt.trans hN_gt)
      have hvN : (v - 1) / k < N := by
        have hv_lt := Real.lt_sqrt_of_sq_lt (x := (v : ℝ)) (by linarith [sq_nonneg (u : ℝ)])
        exact_mod_cast (Nat.cast_le.mpr ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))).trans_lt
          (hv_lt.trans hN_gt)
      refine ⟨((u - 1) / k, (v - 1) / k), ?_, Prod.ext (by rw [hu_eq]) (by rw [hv_eq])⟩
      rw [hu_eq, hv_eq]; exact ⟨⟨huN, hvN⟩, hsqR⟩
    · rintro ⟨⟨a, b⟩, ⟨_, hsqR⟩, heq⟩
      dsimp only at hsqR heq ⊢
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rw [lt_div_iff₀ hdR_pos] at hsqR
      have hsq : (d * (k * a + 1)) ^ 2 + (d * (k * b + 1)) ^ 2 < K := by
        have : ((d * (k * a + 1) : ℕ) : ℝ) ^ 2 + ((d * (k * b + 1) : ℕ) : ℝ) ^ 2 < (K : ℝ) := by
          push_cast at hsqR ⊢; nlinarith [hsqR]
        exact_mod_cast this
      have hma : (d * (k * a + 1)) % k = 1 % k := by
        rcases hk with rfl | rfl <;> [exact Nat.mod_one _; (rw [Nat.mul_mod, hd.2]; omega)]
      have hmb : (d * (k * b + 1)) % k = 1 % k := by
        rcases hk with rfl | rfl <;> [exact Nat.mod_one _; (rw [Nat.mul_mod, hd.2]; omega)]
      exact ⟨⟨⟨⟨Nat.mul_pos hd_pos (Nat.succ_pos _), by nlinarith⟩,
        ⟨Nat.mul_pos hd_pos (Nat.succ_pos _), by nlinarith⟩⟩, hma, hmb, hsq⟩,
        dvd_mul_right d _, dvd_mul_right d _⟩
  rw [himg, Finset.card_image_of_injective _ hφ_inj, stepDiskCount]

private noncomputable def moebiusSqTerm (n : ℕ) : ℝ := (μ n : ℝ) / (n : ℝ) ^ 2

private lemma summable_norm_moebiusSqTerm : Summable fun n : ℕ ↦ ‖moebiusSqTerm n‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ by
      simp only [moebiusSqTerm, Real.norm_eq_abs, abs_div, abs_pow, sq_abs]
      exact div_le_div_of_nonneg_right
        (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)) (by positivity))
    hasSum_zeta_two.summable

private lemma hasSum_moebiusSqTerm : HasSum moebiusSqTerm (6 / Real.pi ^ 2) := by
  let g : ℕ → ℝ := fun n ↦ (1 : ℝ) / (n : ℝ) ^ 2
  have hf_norm := summable_norm_moebiusSqTerm
  have hg_norm : Summable fun n ↦ ‖g n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]) hasSum_zeta_two.summable
  have hprod : HasSum (fun z : ℕ × ℕ ↦ moebiusSqTerm z.1 * g z.2)
      ((∑' d, moebiusSqTerm d) * (∑' m, g m)) :=
    hf_norm.of_norm.hasSum.mul hg_norm.of_norm.hasSum
      (summable_mul_of_summable_norm hf_norm hg_norm)
  have hfib_val : ∀ n : ℕ,
      (∑' z : (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {n}, moebiusSqTerm z.1.1 * g z.1.2) =
        if n = 1 then 1 else 0 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · have hz : ∀ z : (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {0}, moebiusSqTerm z.1.1 * g z.1.2 = 0 := by
        rintro ⟨⟨a, b⟩, hab⟩
        rcases mul_eq_zero.mp (mem_singleton_iff.mp hab) with rfl | rfl <;>
          simp [moebiusSqTerm, g]
      simp [tsum_congr hz]
    · have hbij : (n.divisorsAntidiagonal : Set (ℕ × ℕ)) =
          (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {n} := by
        ext p; simp [Nat.mem_divisorsAntidiagonal, hn0]
      let e : (n.divisorsAntidiagonal : Set (ℕ × ℕ)) ≃ ((fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {n}) :=
        ⟨fun z ↦ ⟨z.1, hbij ▸ z.2⟩, fun z ↦ ⟨z.1, hbij.symm ▸ z.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have htsum : (∑' z : (fun p : ℕ × ℕ ↦ p.1 * p.2) ⁻¹' {n}, moebiusSqTerm z.1.1 * g z.1.2) =
          ∑ p ∈ n.divisorsAntidiagonal, moebiusSqTerm p.1 * g p.2 := by
        rw [← Finset.tsum_subtype' n.divisorsAntidiagonal
          (fun p : ℕ × ℕ ↦ moebiusSqTerm p.1 * g p.2)]
        exact (Equiv.tsum_eq e _).symm
      rw [htsum]
      have hterm : ∑ p ∈ n.divisorsAntidiagonal, moebiusSqTerm p.1 * g p.2 =
          (∑ p ∈ n.divisorsAntidiagonal, (μ p.1 : ℝ)) / (n : ℝ) ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        dsimp [moebiusSqTerm, g]
        rw [← (Nat.mem_divisorsAntidiagonal.mp hp).1, Nat.cast_mul, mul_pow]; ring
      rw [hterm, Nat.sum_divisorsAntidiagonal (f := fun d _ ↦ (μ d : ℝ)),
        sum_divisors_moebius_real]
      split_ifs with hn1 <;> [(subst hn1; norm_num); simp]
  have hfib := (hprod.tsum_fiberwise (fun p : ℕ × ℕ ↦ p.1 * p.2)).congr_fun
    fun n ↦ (hfib_val n).symm
  have hmul_one : (∑' d, moebiusSqTerm d) * (∑' m, g m) = 1 := hfib.unique (hasSum_ite_eq 1 1)
  rw [hasSum_zeta_two.tsum_eq] at hmul_one
  have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have htsum : ∑' d, moebiusSqTerm d = 6 / Real.pi ^ 2 := by field_simp [hpi2]; linarith
  exact htsum ▸ hf_norm.of_norm.hasSum

private noncomputable def oddMoebiusSqTerm (n : ℕ) : ℝ :=
  if n % 2 = 1 then moebiusSqTerm n else 0

private lemma hasSum_oddMoebiusSqTerm : HasSum oddMoebiusSqTerm (8 / Real.pi ^ 2) := by
  have hf_sum : Summable moebiusSqTerm := summable_norm_moebiusSqTerm.of_norm
  have hfOdd_sum : Summable oddMoebiusSqTerm := Summable.of_norm
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun _ ↦ by dsimp [oddMoebiusSqTerm]; split_ifs <;> simp) summable_norm_moebiusSqTerm)
  have hf_even : Summable fun k ↦ moebiusSqTerm (2 * k) :=
    hf_sum.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
  have hf_odd : Summable fun k ↦ moebiusSqTerm (2 * k + 1) :=
    hf_sum.comp_injective fun _ _ h ↦ by omega
  have hsplit1 := tsum_even_add_odd hf_even hf_odd
  have hsplit2 := tsum_even_add_odd (f := fun k ↦ moebiusSqTerm (2 * k))
    (hf_even.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ)))
    (hf_even.comp_injective fun _ _ h ↦ by omega)
  have hzero_4 : ∀ m : ℕ, moebiusSqTerm (2 * (2 * m)) = 0 := fun m ↦ by
    have hnsq : ¬ Squarefree (2 * (2 * m)) := fun hsq ↦ by
      have := Nat.isUnit_iff.mp (hsq 2 ⟨m, by omega⟩); omega
    simp [moebiusSqTerm, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
  have h2odd : ∀ m : ℕ, moebiusSqTerm (2 * (2 * m + 1)) =
      -(1 / 4 : ℝ) * moebiusSqTerm (2 * m + 1) := fun m ↦ by
    have hcop : Nat.Coprime 2 (2 * m + 1) :=
      (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
    have hmu : μ (2 * (2 * m + 1)) = -μ (2 * m + 1) := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime Nat.prime_two]; ring
    have hden : ((2 * (2 * m + 1) : ℕ) : ℝ) ^ 2 = 4 * ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
      push_cast; ring
    rw [moebiusSqTerm, moebiusSqTerm, hmu, hden, Int.cast_neg]; ring
  rw [tsum_congr hzero_4, tsum_zero, zero_add, tsum_congr h2odd, tsum_mul_left] at hsplit2
  have hfOdd_eq : ∑' n, oddMoebiusSqTerm n = ∑' k, moebiusSqTerm (2 * k + 1) := by
    rw [← tsum_even_add_odd (f := oddMoebiusSqTerm)
      (hfOdd_sum.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ)))
      (hfOdd_sum.comp_injective fun _ _ h ↦ by omega)]
    have ho : ∀ k, oddMoebiusSqTerm (2 * k + 1) = moebiusSqTerm (2 * k + 1) :=
      fun k ↦ by simp [oddMoebiusSqTerm]
    rw [tsum_congr (fun k ↦ by simp [oddMoebiusSqTerm] : ∀ k, oddMoebiusSqTerm (2 * k) = 0),
      tsum_zero, zero_add, tsum_congr ho]
  have hpi2 : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hval : ∑' k, moebiusSqTerm (2 * k + 1) = 8 / Real.pi ^ 2 := by
    have hlin : (3 / 4 : ℝ) * (∑' k, moebiusSqTerm (2 * k + 1)) = 6 / Real.pi ^ 2 := by
      linarith [hsplit1, hsplit2, hasSum_moebiusSqTerm.tsum_eq]
    field_simp [hpi2] at hlin ⊢; linarith
  exact (hfOdd_eq.trans hval) ▸ hfOdd_sum.hasSum

private lemma sum_Icc_inv_le_two_sqrt (M : ℕ) :
    ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) ≤ 2 * Real.sqrt M := by
  have hshift : ∑ d ∈ Finset.Icc 1 M, (1 : ℝ) / (d : ℝ) =
      ∑ k ∈ Finset.range M, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    induction M with
    | zero => simp
    | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]
  rw [hshift]
  have hterm : ∀ k ∈ Finset.range M,
      (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 2 * (Real.sqrt (k + 1 : ℕ) - Real.sqrt k) := fun k _ ↦ by
    set u := Real.sqrt k; set v := Real.sqrt (k + 1 : ℕ)
    have hu2 : u ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
    have hv2 : v ^ 2 = ((k + 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have huv : u ≤ v := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
    have hv1 : 1 ≤ v ^ 2 := by rw [hv2]; exact_mod_cast Nat.succ_pos k
    have hv_le : v ≤ ((k + 1 : ℕ) : ℝ) := by
      nlinarith [Real.sqrt_pos.mpr (by positivity : 0 < v ^ 2)]
    have hdiff : (v - u) * (v + u) = 1 := by
      calc (v - u) * (v + u) = v ^ 2 - u ^ 2 := by ring
        _ = ((k + 1 : ℕ) : ℝ) - k := by rw [hv2, hu2]
        _ = 1 := by push_cast; ring
    have h2 : (v - u) * v ≤ (v - u) * ((k + 1 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left hv_le (sub_nonneg.mpr huv)
    rw [div_le_iff₀ (by positivity)]; nlinarith [hdiff, huv, h2]
  exact (Finset.sum_le_sum hterm).trans_eq (by
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ Real.sqrt (k : ℝ))]; simp)

private lemma tendsto_stepCoprimeBelow_div {k : ℕ} (hk : k = 1 ∨ k = 2) {L : ℝ}
    (hL : HasSum (fun d : ℕ ↦ if d % k = 1 % k then moebiusSqTerm d else 0) L) :
    Tendsto (fun K : ℕ ↦ ((stepCoprimeBelow k K).card : ℝ) / (K : ℝ))
      atTop (nhds ((Real.pi / (4 * (k : ℝ) ^ 2)) * L)) := by
  have hk_pos : 0 < k := by rcases hk with rfl | rfl <;> omega
  have hsqrt_top : Tendsto (fun K : ℕ ↦ K.sqrt + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b * b, fun _ hK ↦ by
      have := Nat.sqrt_le_sqrt hK; rw [Nat.sqrt_eq] at this; omega⟩
  have hsum_lim : Tendsto
      (fun K : ℕ ↦ ∑ d ∈ (Finset.Icc 1 K.sqrt).filter (fun d ↦ d % k = 1 % k), moebiusSqTerm d)
      atTop (nhds L) := by
    refine (hL.tendsto_sum_nat.comp hsqrt_top).congr fun K ↦ ?_
    have hreq : Finset.range (K.sqrt + 1) = insert 0 (Finset.Icc 1 K.sqrt) := by
      ext d; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [Function.comp_apply, hreq, Finset.sum_insert (by simp), Finset.sum_filter]
    simp [moebiusSqTerm]
  have herr_bound : Tendsto
      (fun K : ℕ ↦ (6 * Real.sqrt K * Real.sqrt (Real.sqrt K) + Real.sqrt K) / (K : ℝ))
      atTop (nhds 0) := by
    have hsq := Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have h0 : Tendsto (fun K : ℕ ↦ (6 : ℝ) * (Real.sqrt (Real.sqrt (K : ℝ)))⁻¹ +
        (Real.sqrt (K : ℝ))⁻¹) atTop (nhds 0) := by
      simpa using ((tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hsq)).const_mul
        6).add (tendsto_inv_atTop_zero.comp hsq)
    refine h0.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hs_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hK_pos
    have hf_pos : 0 < Real.sqrt (Real.sqrt (K : ℝ)) := Real.sqrt_pos.mpr hs_pos
    field_simp [hK_pos.ne', hs_pos.ne', hf_pos.ne']
    nlinarith [Real.mul_self_sqrt hK_pos.le, Real.mul_self_sqrt hs_pos.le]
  set c := Real.pi / (4 * (k : ℝ) ^ 2)
  have herr : Tendsto
      (fun K : ℕ ↦ ((stepCoprimeBelow k K).card : ℝ) / (K : ℝ) -
        c * ∑ d ∈ (Finset.Icc 1 K.sqrt).filter (fun d ↦ d % k = 1 % k), moebiusSqTerm d)
      atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ herr_bound
    filter_upwards [eventually_gt_atTop 0] with K hK
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    rw [Real.norm_eq_abs, card_stepCoprimeBelow_eq_moebius_sum hk]
    let D := (Finset.Icc 1 K.sqrt).filter fun d ↦ d % k = 1 % k
    have hrew : (∑ d ∈ D, (μ d : ℝ) * (stepDiskCount k ((K : ℝ) / (d : ℝ) ^ 2) : ℝ)) / (K : ℝ) -
          c * ∑ d ∈ D, moebiusSqTerm d =
        (∑ d ∈ D, (μ d : ℝ) * ((stepDiskCount k ((K : ℝ) / (d : ℝ) ^ 2) : ℝ) -
          c * ((K : ℝ) / (d : ℝ) ^ 2))) / (K : ℝ) := by
      rw [eq_div_iff hK_pos.ne', sub_mul, div_mul_cancel₀ _ hK_pos.ne',
        Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [moebiusSqTerm]; ring
    rw [hrew, abs_div, abs_of_pos hK_pos]
    refine div_le_div_of_nonneg_right ?_ hK_pos.le
    calc |∑ d ∈ D, (μ d : ℝ) * ((stepDiskCount k ((K : ℝ) / (d : ℝ) ^ 2) : ℝ) -
            c * ((K : ℝ) / (d : ℝ) ^ 2))|
      _ ≤ ∑ d ∈ D, (3 * Real.sqrt K * ((1 : ℝ) / (d : ℝ)) + 1) :=
          (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun d hd ↦ by
            simp only [D, Finset.mem_filter, Finset.mem_Icc] at hd
            have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd.1.1
            rw [abs_mul]
            have hmu : |(μ d : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
            have hqd := abs_stepDiskCount_sub_le hk_pos
              (R := (K : ℝ) / (d : ℝ) ^ 2) (by positivity)
            rw [Real.sqrt_div hK_pos.le, Real.sqrt_sq hd_pos.le] at hqd
            exact (mul_le_mul hmu hqd (abs_nonneg _) zero_le_one).trans_eq (by ring)
      _ ≤ ∑ d ∈ Finset.Icc 1 K.sqrt, (3 * Real.sqrt K * ((1 : ℝ) / (d : ℝ)) + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ by positivity
      _ = 3 * Real.sqrt K * (∑ d ∈ Finset.Icc 1 K.sqrt, (1 : ℝ) / (d : ℝ)) + (K.sqrt : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc]; simp
      _ ≤ 6 * Real.sqrt K * Real.sqrt (Real.sqrt K) + Real.sqrt K := by
          have hM : (K.sqrt : ℝ) ≤ Real.sqrt K :=
            Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' K)
          have hsqM := Real.sqrt_le_sqrt hM
          have hinv := sum_Icc_inv_le_two_sqrt K.sqrt
          nlinarith [Real.sqrt_nonneg K]
  have hsum := herr.add (hsum_lim.const_mul c)
  rw [zero_add] at hsum
  exact hsum.congr fun _ ↦ sub_add_cancel _ _

/-- **Lehmer's Theorem (ratio limit, 1900)**: the proportion `(posPrimitiveBelow K).card / K` of
positive primitive Pythagorean triples with hypotenuse below `K` converges to `1 / π` as
`K → ∞`. -/
theorem tendsto_card_posPrimitiveBelow_div :
    Tendsto (fun K : ℕ ↦ ((posPrimitiveBelow K).card : ℝ) / (K : ℝ))
      atTop (nhds (1 / Real.pi)) := by
  have ht1 := tendsto_stepCoprimeBelow_div (k := 1) (Or.inl rfl)
    (hasSum_moebiusSqTerm.congr_fun fun _ ↦ by simp [Nat.mod_one])
  have ht2 := tendsto_stepCoprimeBelow_div (k := 2) (Or.inr rfl) hasSum_oddMoebiusSqTerm
  have hcomb : (Real.pi / (4 * (1 : ℕ) ^ 2 : ℝ)) * (6 / Real.pi ^ 2) -
      (Real.pi / (4 * (2 : ℕ) ^ 2 : ℝ)) * (8 / Real.pi ^ 2) = 1 / Real.pi := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    push_cast; field_simp [hpi]; ring
  rw [← hcomb]
  exact (ht1.sub ht2).congr fun K ↦ by rw [← sub_div, ← card_posPrimitiveBelow_eq_stepCoprime_sub]

/-- **Lehmer's Asymptotic Theorem (1900)**: the count of positive primitive Pythagorean triples
with hypotenuse strictly below `K` satisfies `(posPrimitiveBelow K).card = K / π + o(K)` as
`K → ∞`. -/
theorem card_posPrimitiveBelow_sub_div_pi_isLittleO :
    (fun K : ℕ ↦ ((posPrimitiveBelow K).card : ℝ) - (K : ℝ) / Real.pi) =o[atTop]
      (fun K : ℕ ↦ (K : ℝ)) := by
  rw [isLittleO_iff_tendsto']
  · have h := tendsto_card_posPrimitiveBelow_div.sub_const (1 / Real.pi)
    rw [sub_self] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have hK_ne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    field_simp [hK_ne]
  · filter_upwards [eventually_gt_atTop 0] with K hK h0
    exact absurd h0 (Nat.cast_ne_zero.mpr hK.ne')

/-! ### Section 3: Convergent Inverse-Square Hypotenuse Series and Quantitative Bounds -/

/-- The subtype of all positive primitive Pythagorean triples `(p, q, r) : ℤ × ℤ × ℤ`. -/
@[expose] def PosPrimitiveTriple : Type :=
  {t : ℤ × ℤ × ℤ // IsPosPrimitive t.1 t.2.1 t.2.2}

/-- Defining equation for `PythagoreanTriple.PosPrimitiveTriple`. -/
theorem posPrimitiveTriple_def :
    PosPrimitiveTriple = {t : ℤ × ℤ × ℤ // IsPosPrimitive t.1 t.2.1 t.2.2} :=
  rfl

/-- `PythagoreanTriple.PosPrimitiveTriple` is countable as a subtype of `ℤ × ℤ × ℤ`. -/
instance instCountablePosPrimitiveTriple : Countable PosPrimitiveTriple :=
  Subtype.countable

private def IsEuclidPair (p : ℕ × ℕ) : Prop :=
  0 < p.2 ∧ p.2 < p.1 ∧ Nat.Coprime p.1 p.2 ∧ (p.1 + p.2) % 2 = 1

private instance instDecidablePredIsEuclidPair : DecidablePred IsEuclidPair :=
  fun p ↦ by unfold IsEuclidPair; infer_instance

private abbrev EuclidPair : Type := {p : ℕ × ℕ // IsEuclidPair p}

private noncomputable def euclidSumEquiv : EuclidPair ⊕ EuclidPair ≃ PosPrimitiveTriple := by
  refine Equiv.ofBijective (Sum.elim
    (fun p ↦ ⟨euclidOddTriple p.1, isPosPrimitive_euclid_odd_left (by exact_mod_cast p.2.1)
      (by exact_mod_cast p.2.2.1) p.2.2.2.1 (by exact_mod_cast p.2.2.2.2)⟩)
    (fun p ↦ ⟨euclidEvenTriple p.1, isPosPrimitive_euclid_even_left (by exact_mod_cast p.2.1)
      (by exact_mod_cast p.2.2.1) p.2.2.2.1 (by exact_mod_cast p.2.2.2.2)⟩)) ⟨?_, ?_⟩
  · rintro (p₁ | p₁) (p₂ | p₂) h
    · exact congrArg Sum.inl (Subtype.ext (euclidOddTriple_injective (congrArg Subtype.val h)))
    · exact False.elim (euclidOddTriple_ne_euclidEvenTriple p₁.2.2.2.2 (congrArg Subtype.val h))
    · exact False.elim
        (euclidOddTriple_ne_euclidEvenTriple p₂.2.2.2.2 (congrArg Subtype.val h).symm)
    · exact congrArg Sum.inr (Subtype.ext (euclidEvenTriple_injective (congrArg Subtype.val h)))
  · rintro ⟨⟨x, y, z⟩, hp⟩
    obtain ⟨m, n, hn, hnm, hcop, hpar, hxy, rfl⟩ := isPosPrimitive_iff_euclid.mp hp
    lift m to ℕ using (by omega : 0 ≤ m)
    lift n to ℕ using (by omega : 0 ≤ n)
    have he : IsEuclidPair (m, n) := ⟨by omega, by omega,
      by rwa [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast], by omega⟩
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨Sum.inl ⟨(m, n), he⟩, rfl⟩
    · exact ⟨Sum.inr ⟨(m, n), he⟩, rfl⟩

private noncomputable def euclidWeight (p : ℕ × ℕ) : ℝ :=
  if IsEuclidPair p then 1 / ((p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) ^ 2 else 0

private lemma summable_euclidWeight : Summable euclidWeight := by
  have hzeta : Summable fun n : ℕ ↦ ‖(1 : ℝ) / (n : ℝ) ^ 2‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun _ ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]) hasSum_zeta_two.summable
  refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp [euclidWeight]; split_ifs <;> positivity)
    (fun ⟨m, n⟩ ↦ ?_) (summable_mul_of_summable_norm hzeta hzeta)
  dsimp [euclidWeight]; split_ifs with hp
  · have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (hp.1.trans hp.2.1)
    have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hp.1
    rw [one_div_mul_one_div]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · positivity

private lemma hasSum_rowSum :
    HasSum (fun m : ℕ ↦ ∑ n ∈ Finset.range m, euclidWeight (m, n))
      (∑' p : ℕ × ℕ, euclidWeight p) :=
  summable_euclidWeight.hasSum.prod_fiberwise fun m ↦
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      have hnot : ¬ IsEuclidPair (m, n) := fun h ↦ by have := h.2.1; omega
      simp [euclidWeight, hnot]

private lemma euclidSumEquiv_hyp_inl (p : EuclidPair) :
    (euclidSumEquiv (Sum.inl p)).1.2.2 = (p.1.1 : ℤ) ^ 2 + (p.1.2 : ℤ) ^ 2 :=
  rfl

private lemma euclidSumEquiv_hyp_inr (p : EuclidPair) :
    (euclidSumEquiv (Sum.inr p)).1.2.2 = (p.1.1 : ℤ) ^ 2 + (p.1.2 : ℤ) ^ 2 :=
  rfl

private lemma hasSum_inv_two_mul_hyp_sq :
    HasSum (fun t : PosPrimitiveTriple ↦ (1 : ℝ) / (2 * (t.1.2.2 : ℝ) ^ 2))
      (∑' m : ℕ, ∑ n ∈ Finset.range m, euclidWeight (m, n)) := by
  rw [← euclidSumEquiv.hasSum_iff]
  have hsub : HasSum (fun p : EuclidPair ↦ euclidWeight p.1)
      (∑' p : ℕ × ℕ, euclidWeight p) := by
    refine (hasSum_subtype_iff_indicator (s := {p : ℕ × ℕ | IsEuclidPair p})
      (f := euclidWeight)).mpr ?_
    exact summable_euclidWeight.hasSum.congr_fun fun p ↦ by
      dsimp [Set.indicator, euclidWeight]; split_ifs <;> rfl
  have hhalf := hsub.mul_left (1 / 2 : ℝ)
  have hsum := HasSum.sum (f := Sum.elim (fun p : EuclidPair ↦ (1 / 2 : ℝ) * euclidWeight p.1)
    (fun p : EuclidPair ↦ (1 / 2 : ℝ) * euclidWeight p.1)) hhalf hhalf
  have htot : (1 / 2 : ℝ) * (∑' p : ℕ × ℕ, euclidWeight p) +
      (1 / 2 : ℝ) * (∑' p : ℕ × ℕ, euclidWeight p) =
      ∑' m : ℕ, ∑ n ∈ Finset.range m, euclidWeight (m, n) := by
    rw [← hasSum_rowSum.tsum_eq]; ring
  rw [htot] at hsum
  refine hsum.congr_fun ?_
  rintro (p | p)
  · dsimp only [Function.comp_apply, Sum.elim_inl, euclidWeight]
    rw [euclidSumEquiv_hyp_inl, ite_eq_left p.2, one_div_mul_one_div]
    push_cast; rfl
  · dsimp only [Function.comp_apply, Sum.elim_inr, euclidWeight]
    rw [euclidSumEquiv_hyp_inr, ite_eq_left p.2, one_div_mul_one_div]
    push_cast; rfl

/-- The inverse-square hypotenuse series `∑' t, 1 / (2 * r(t) ^ 2)` over all positive primitive
Pythagorean triples is summable. -/
theorem summable_inv_two_mul_hyp_sq :
    Summable (fun t : PosPrimitiveTriple ↦ (1 : ℝ) / (2 * (t.1.2.2 : ℝ) ^ 2)) :=
  hasSum_inv_two_mul_hyp_sq.summable

/-- The inverse-square hypotenuse series `∑' t, 1 / r(t) ^ 2` over all positive primitive
Pythagorean triples is summable. -/
theorem summable_inv_hyp_sq :
    Summable (fun t : PosPrimitiveTriple ↦ (1 : ℝ) / (t.1.2.2 : ℝ) ^ 2) :=
  ((hasSum_inv_two_mul_hyp_sq.mul_left (2 : ℝ)).congr_fun fun _ ↦ by
    rw [← one_div_mul_one_div]; ring).summable

/-- The inverse-square hypotenuse sum equals twice the normalized series
`∑' t, 1 / (2 * r(t) ^ 2)`. -/
theorem tsum_inv_hyp_sq_eq_two_mul :
    (∑' t : PosPrimitiveTriple, (1 : ℝ) / (t.1.2.2 : ℝ) ^ 2) =
      2 * ∑' t : PosPrimitiveTriple, (1 : ℝ) / (2 * (t.1.2.2 : ℝ) ^ 2) := by
  rw [← tsum_mul_left]
  exact tsum_congr fun _ ↦ by rw [← one_div_mul_one_div]; ring

/-- Every finite partial sum of `1 / (2 * r ^ 2)` over `posPrimitiveBelow K` is bounded above by
the full series over `PosPrimitiveTriple`. -/
theorem sum_posPrimitiveBelow_inv_two_mul_hyp_sq_le_tsum (K : ℕ) :
    (∑ t ∈ posPrimitiveBelow K, (1 : ℝ) / (2 * (t.2.2 : ℝ) ^ 2)) ≤
      ∑' t : PosPrimitiveTriple, (1 : ℝ) / (2 * (t.1.2.2 : ℝ) ^ 2) := by
  let emb : {t // t ∈ posPrimitiveBelow K} ↪ PosPrimitiveTriple :=
    ⟨fun x ↦ ⟨x.1, (mem_posPrimitiveBelow.mp x.2).1⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  rw [← Finset.sum_attach (posPrimitiveBelow K)]
  have hmap : ∑ x ∈ (posPrimitiveBelow K).attach, (1 : ℝ) / (2 * (x.1.2.2 : ℝ) ^ 2) =
      ∑ t ∈ (posPrimitiveBelow K).attach.map emb, (1 : ℝ) / (2 * (t.1.2.2 : ℝ) ^ 2) := by
    rw [Finset.sum_map]; rfl
  rw [hmap]
  exact summable_inv_two_mul_hyp_sq.sum_le_tsum _ fun _ _ ↦ by positivity

private lemma sum_range_seven_rowSum_bounds :
    (0.0537 : ℝ) < (∑ m ∈ Finset.range 7, ∑ n ∈ Finset.range m, euclidWeight (m, n)) ∧
      (∑ m ∈ Finset.range 7, ∑ n ∈ Finset.range m, euclidWeight (m, n)) < 0.0538 := by
  have heq : (∑ m ∈ Finset.range 7, ∑ n ∈ Finset.range m, euclidWeight (m, n)) =
      1 / 25 + 1 / 169 + 1 / 289 + 1 / 625 + 1 / 841 + 1 / 1681 + 1 / 1369 + 1 / 3721 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, euclidWeight, IsEuclidPair,
      Nat.coprime_iff_gcd_eq_one]
    norm_num [Nat.gcd_rec]
  rw [heq]; norm_num

/-- Lower bound on the inverse-square hypotenuse series over positive primitive Pythagorean
triples: summing the eight Euclid pairs with `m ≤ 6` already exceeds `0.0537`. -/
theorem tsum_inv_two_mul_hyp_sq_gt :
    (0.0537 : ℝ) < ∑' t : PosPrimitiveTriple, (1 : ℝ) / (2 * (t.1.2.2 : ℝ) ^ 2) := by
  rw [hasSum_inv_two_mul_hyp_sq.tsum_eq]
  exact sum_range_seven_rowSum_bounds.1.trans_le
    (hasSum_rowSum.summable.sum_le_tsum (Finset.range 7) fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ by dsimp [euclidWeight]; split_ifs <;> positivity)

private lemma rowSum_le_telescope {m : ℕ} (hm : 7 ≤ m) :
    (∑ n ∈ Finset.range m, euclidWeight (m, n)) ≤
      (1 / 4 : ℝ) * (1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) - 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))) := by
  let S := (Finset.Ico 1 m).filter fun n ↦ (m + n) % 2 = 1
  have hcard : S.card ≤ m / 2 := by
    have hinj := Finset.card_le_card_of_injOn (s := S) (t := Finset.range (m / 2))
      (fun n ↦ (n - 1) / 2)
      (fun n hn ↦ by
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hn
        rw [Finset.mem_coe, Finset.mem_range]; dsimp only; omega)
      (fun n₁ hn₁ n₂ hn₂ heq ↦ by
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hn₁ hn₂
        dsimp only at heq; omega)
    rwa [Finset.card_range] at hinj
  have hsub_sum : ∑ n ∈ Finset.range m, euclidWeight (m, n) ≤
      ∑ _n ∈ S, (1 : ℝ) / ((m : ℝ) ^ 2 + 1) ^ 2 := by
    have heq : ∑ n ∈ Finset.range m, euclidWeight (m, n) = ∑ n ∈ S, euclidWeight (m, n) :=
      (Finset.sum_subset
        (fun n hn ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range] at hn ⊢
          exact hn.1.2)
        (fun n _ hnot ↦ by
          have hne : ¬ IsEuclidPair (m, n) := fun hp ↦
            hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp.1, hp.2.1⟩, hp.2.2.2⟩)
          simp [euclidWeight, hne])).symm
    rw [heq]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    simp only [S, Finset.mem_filter, Finset.mem_Ico] at hn
    dsimp [euclidWeight]; split_ifs
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1.1
      have hbase : (m : ℝ) ^ 2 + 1 ≤ (m : ℝ) ^ 2 + (n : ℝ) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hbase 2)
    · positivity
  have hmR : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  have hcardR : (S.card : ℝ) ≤ (m : ℝ) / 2 := by
    have : (2 : ℝ) * (S.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * S.card ≤ m)
    linarith
  have hpoly : ((m : ℝ) - 1) * (m : ℝ) ^ 2 * ((m : ℝ) + 1) ≤ ((m : ℝ) ^ 2 + 1) ^ 2 := by
    nlinarith [sq_nonneg (m : ℝ)]
  calc ∑ n ∈ Finset.range m, euclidWeight (m, n)
    _ ≤ (S.card : ℝ) * ((1 : ℝ) / ((m : ℝ) ^ 2 + 1) ^ 2) := by
        simpa [Finset.sum_const, nsmul_eq_mul] using hsub_sum
    _ ≤ ((m : ℝ) / 2) * ((1 : ℝ) / (((m : ℝ) - 1) * (m : ℝ) ^ 2 * ((m : ℝ) + 1))) :=
        mul_le_mul hcardR (one_div_le_one_div_of_le (by positivity) hpoly)
          (by positivity) (by positivity)
    _ = (1 / 4 : ℝ) *
          (1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) - 1 / ((m : ℝ) * ((m + 1 : ℕ) : ℝ))) := by
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one, Nat.cast_add, Nat.cast_one]
        have hne2 : (m : ℝ) ≠ 0 := by linarith
        have hne3 : (m : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hm1_pos.ne', hne2, hne3]; ring

/-- Sharp upper bound `< 0.06` on the inverse-square hypotenuse series over positive primitive
Pythagorean triples. -/
theorem tsum_inv_two_mul_hyp_sq_lt_six_hundredths :
    (∑' t : PosPrimitiveTriple, (1 : ℝ) / (2 * (t.1.2.2 : ℝ) ^ 2)) < 0.06 := by
  rw [hasSum_inv_two_mul_hyp_sq.tsum_eq, ← hasSum_rowSum.summable.sum_add_tsum_nat_add 7]
  let tele : ℕ → ℝ := fun k ↦
    (1 / 4 : ℝ) * (1 / (((k + 6 : ℕ) : ℝ) * ((k + 7 : ℕ) : ℝ)) -
      1 / (((k + 7 : ℕ) : ℝ) * ((k + 8 : ℕ) : ℝ)))
  have htele_hasSum : HasSum tele (1 / 168 : ℝ) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have htel_eq : ∀ N : ℕ, ∑ k ∈ Finset.range N, tele k =
          (1 / 4 : ℝ) * (1 / 42 - (((N + 6 : ℕ) : ℝ) * ((N + 7 : ℕ) : ℝ))⁻¹) := fun N ↦ by
        dsimp [tele]; rw [← Finset.mul_sum]
        have hcongr : (∑ k ∈ Finset.range N,
              (1 / (((k + 6 : ℕ) : ℝ) * ((k + 7 : ℕ) : ℝ)) -
                1 / (((k + 7 : ℕ) : ℝ) * ((k + 8 : ℕ) : ℝ)))) =
            ∑ k ∈ Finset.range N,
              (1 / (((k + 6 : ℕ) : ℝ) * ((k + 7 : ℕ) : ℝ)) -
                1 / (((k + 1 + 6 : ℕ) : ℝ) * ((k + 1 + 7 : ℕ) : ℝ))) :=
          Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
        rw [hcongr, Finset.sum_range_sub'
          (fun k : ℕ ↦ (1 : ℝ) / (((k + 6 : ℕ) : ℝ) * ((k + 7 : ℕ) : ℝ))) N]; norm_num
      simp_rw [htel_eq]
      have h6 : Tendsto (fun N : ℕ ↦ ((N + 6 : ℕ) : ℝ)) atTop atTop := by
        simpa only [Nat.cast_add, Nat.cast_ofNat] using
          tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (6 : ℝ)))
      have h7 : Tendsto (fun N : ℕ ↦ ((N + 7 : ℕ) : ℝ)) atTop atTop := by
        simpa only [Nat.cast_add, Nat.cast_ofNat] using
          tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (7 : ℝ)))
      have hlim := ((tendsto_const_nhds (x := (1 / 42 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp (h6.atTop_mul_atTop₀ h7))).const_mul (1 / 4 : ℝ)
      have heq168 : (1 / 4 : ℝ) * (1 / 42 - 0) = 1 / 168 := by norm_num
      rwa [heq168] at hlim
    · intro k; dsimp [tele]; refine mul_nonneg (by norm_num) (sub_nonneg.mpr ?_)
      have hle : ((k + 6 : ℕ) : ℝ) ≤ ((k + 8 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      exact one_div_le_one_div_of_le (by positivity)
        (by nlinarith [hle, (show (0 : ℝ) ≤ ((k + 7 : ℕ) : ℝ) by positivity)])
  have htail_sum : Summable fun k : ℕ ↦ ∑ n ∈ Finset.range (k + 7), euclidWeight (k + 7, n) :=
    (summable_nat_add_iff (f := fun m : ℕ ↦ ∑ n ∈ Finset.range m, euclidWeight (m, n)) 7).mpr
      hasSum_rowSum.summable
  have htail_le : (∑' k : ℕ, ∑ n ∈ Finset.range (k + 7), euclidWeight (k + 7, n)) ≤ 1 / 168 := by
    rw [← htele_hasSum.tsum_eq]
    exact htail_sum.tsum_le_tsum (fun k ↦ rowSum_le_telescope (m := k + 7) (by omega))
      htele_hasSum.summable
  linarith [sum_range_seven_rowSum_bounds.2, htail_le]

/-- Bound `< 0.0633` on the inverse-square hypotenuse series over positive primitive Pythagorean
triples. -/
theorem tsum_inv_two_mul_hyp_sq_lt :
    (∑' t : PosPrimitiveTriple, (1 : ℝ) / (2 * (t.1.2.2 : ℝ) ^ 2)) < 0.0633 :=
  tsum_inv_two_mul_hyp_sq_lt_six_hundredths.trans (by norm_num)

/-- Uniform `< 0.0633` upper bound on every finite partial sum over `posPrimitiveBelow K`. -/
theorem sum_posPrimitiveBelow_inv_two_mul_hyp_sq_lt (K : ℕ) :
    (∑ t ∈ posPrimitiveBelow K, (1 : ℝ) / (2 * (t.2.2 : ℝ) ^ 2)) < 0.0633 :=
  (sum_posPrimitiveBelow_inv_two_mul_hyp_sq_le_tsum K).trans_lt tsum_inv_two_mul_hyp_sq_lt

end PythagoreanTriple
