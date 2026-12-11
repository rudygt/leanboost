module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Odd-Shift $2$-Power Lebesgue–Nagell Equations $x^2 + 2^{2 a + 1} = y^n$

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that for every prime $p \ge 5$, odd $x \in \mathbb{N}$, and $a, y \in \mathbb{N}$,
the odd-shift $2$-power Lebesgue–Nagell equation has no solutions:
$$x^2 + 2^{2 a + 1} \ne y^p.$$

The proof splits into two completely elementary parts:
1. For $a \ge 1$, unique factorization in $\mathbb{Z}[\sqrt{-2}]$ yields
   $x + 2^a \sqrt{-2} = (u + \varepsilon 2^a \sqrt{-2})^p$ ($\varepsilon \in \{\pm 1\}$, $u$ odd).
   Evaluating the two ring homomorphisms $\mathbb{Z}[\sqrt{-2}] \to \mathbb{F}_3$
   ($r + s\sqrt{-2} \mapsto r \pm s \bmod 3$) forces $\varepsilon = +1$; reduction modulo $8$ then
   gives $p \equiv 1 \pmod 8$, contradicting a $2$-adic lifting-the-exponent comparison at
   $s = v_2(p - 1) \ge 3$.
2. For $a = 0$ ($x^2 + 2 = y^p$), unique factorization in $\mathbb{Z}[\sqrt{-2}]$ gives
   $y = U^2 + 2$ ($U \ge 1$ odd), turning $x^2 + 2 = y z^2$ ($z = y^{(p - 1)/2} \ge y^2$) into a
   real norm-$(-2)$ equation in $\mathbb{Z}[\sqrt{y}]$. Descent via the fundamental unit
   $\eta = (U^2 + 1) + U\sqrt{y} = (U + \sqrt{y})^2 / 2$ yields
   $2^k (x + z\sqrt{y}) = (U + \sqrt{y})^{2 k + 1}$ ($k \ge 1$). Comparing binomial lower bounds
   $z \ge (U^2 + 1)^k$ against $q$-adic and $3$-adic divisibility bounds on $z$ versus
   $m = 2 k + 1$ rules out every case.

Combining this with the elementary $2 \mid n$ and $n = 3$ classifications yields the full
classification of $x^2 + 2^{2 a + 1} = y^n$ ($x$ odd, $n \ge 3$) over $\mathbb{N}$ and
$\mathbb{Z}$ under standard Lean axioms, together with sharpness witnesses at $n = 3$ and even $x$.

## Main declarations

- `Nat.sq_add_two_ne_pow_of_five_le`: $x^2 + 2 \ne y^p$ for prime $p \ge 5$ and odd $x$.
- `Nat.sq_add_two_pow_odd_ne_pow_of_one_le_of_five_le`: $x^2 + 2^{2 a + 1} \ne y^p$ for prime
  $p \ge 5$, odd $x$, and $1 \le a$.
- `Nat.sq_add_two_pow_odd_ne_pow_of_five_le`: $x^2 + 2^{2 a + 1} \ne y^p$ for all
  $a \in \mathbb{N}$, prime $p \ge 5$, and odd $x$.
- `Nat.sq_add_two_pow_odd_eq_pow_iff`, `Int.sq_add_two_pow_odd_eq_pow_iff`: complete $n \ge 3$
  iff classifications over $\mathbb{N}$ and $\mathbb{Z}$.
- `Nat.exists_sq_add_two_pow_odd_eq_pow_three_witness`,
  `Nat.exists_sq_add_two_pow_odd_eq_pow_even_x_witness`: sharpness witnesses at $p = 3$ and
  even $x$.
-/

public section

section Helpers

open scoped QuadraticAlgebra

private abbrev NegTwoInt := QuadraticAlgebra ℤ (-2) 0

private lemma natAbs_sq_eq (z : ℤ) : ((z.natAbs ^ 2 : ℕ) : ℤ) = z ^ 2 := by
  rcases Int.natAbs_eq z with h | h <;> (have h2 := congrArg (· ^ 2) h; push_cast at h2 ⊢; linarith)

private lemma abs_eq_of_natAbs_eq {x : ℤ} {n : ℕ} (h : x.natAbs = n) : |x| = (n : ℤ) := by
  rcases Int.natAbs_eq_iff.mp h with rfl | rfl <;> simp

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n : ℕ, ∑ k ∈ Finset.range (2 * n), f k = ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1))
  | 0 => by simp
  | n + 1 => by
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      sum_range_two_mul f n, Finset.sum_range_succ, add_assoc]

private lemma negTwo_im_sum {ι : Type*} (s : Finset ι) (f : ι → NegTwoInt) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert _ _ hni ih =>
    rw [Finset.sum_insert hni, Finset.sum_insert hni, QuadraticAlgebra.im_add, ih]

private lemma negTwo_natCast (n : ℕ) : (n : NegTwoInt) = ⟨(n : ℤ), 0⟩ := by
  ext <;> simp

private lemma negTwo_pure_re_pow (a : ℤ) :
    ∀ k : ℕ, (⟨a, 0⟩ : NegTwoInt) ^ k = ⟨a ^ k, 0⟩
  | 0 => by ext <;> simp
  | k + 1 => by
    rw [pow_succ, negTwo_pure_re_pow a k, pow_succ]
    ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring

private lemma negTwo_pure_im_pow_two_mul (b : ℤ) :
    ∀ j : ℕ, (⟨0, b⟩ : NegTwoInt) ^ (2 * j) = ⟨(-2) ^ j * b ^ (2 * j), 0⟩
  | 0 => by ext <;> simp
  | j + 1 => by
    have hb : b ^ (2 * j + 2) = b ^ (2 * j) * (b * b) := by rw [pow_add, pow_two]
    have h2 : (-2 : ℤ) ^ (j + 1) = (-2) ^ j * (-2) := pow_succ _ _
    rw [Nat.mul_succ, pow_add, negTwo_pure_im_pow_two_mul b j, pow_two, h2, hb]
    ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring

private lemma negTwo_pure_im_pow_two_mul_add_one (b : ℤ) (j : ℕ) :
    (⟨0, b⟩ : NegTwoInt) ^ (2 * j + 1) = ⟨0, (-2) ^ j * b ^ (2 * j + 1)⟩ := by
  rw [pow_succ, negTwo_pure_im_pow_two_mul, pow_succ]
  ext <;> simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring

private lemma negTwo_pow_odd_im (u v : ℤ) (m : ℕ) :
    ((⟨u, v⟩ : NegTwoInt) ^ (2 * m + 1)).im = ∑ j ∈ Finset.range (m + 1),
      (-2) ^ j * (((2 * m + 1).choose (2 * j + 1) : ℕ) : ℤ) *
        u ^ (2 * (m - j)) * v ^ (2 * j + 1) := by
  rw [show (⟨u, v⟩ : NegTwoInt) = ⟨0, v⟩ + ⟨u, 0⟩ by ext <;> simp, add_pow,
    show 2 * m + 1 + 1 = 2 * (m + 1) by ring, sum_range_two_mul, negTwo_im_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [QuadraticAlgebra.im_add, negTwo_pure_im_pow_two_mul, negTwo_pure_im_pow_two_mul_add_one,
    negTwo_pure_re_pow, negTwo_pure_re_pow,
    show 2 * m + 1 - (2 * j + 1) = 2 * (m - j) by omega, negTwo_natCast, negTwo_natCast]
  simp only [QuadraticAlgebra.im_mul, QuadraticAlgebra.re_mul, mul_zero, zero_mul, add_zero,
    zero_add]
  ring

private lemma zsqrtd_im_sum {d : ℤ} {ι : Type*} (s : Finset ι) (f : ι → Zsqrtd d) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
  classical
  induction s using Finset.induction with
  | empty => rfl
  | insert _ _ hni ih => rw [Finset.sum_insert hni, Finset.sum_insert hni, Zsqrtd.im_add, ih]

private lemma zsqrtd_pure_im_one_pow_two_mul (d : ℤ) :
    ∀ j : ℕ, (⟨0, 1⟩ : Zsqrtd d) ^ (2 * j) = ⟨d ^ j, 0⟩
  | 0 => by ext <;> simp
  | j + 1 => by
    rw [Nat.mul_succ, pow_add, zsqrtd_pure_im_one_pow_two_mul d j]
    ext <;> simp [pow_succ]

private lemma zsqrtd_pure_re_pow (d u : ℤ) :
    ∀ k : ℕ, (⟨u, 0⟩ : Zsqrtd d) ^ k = ⟨u ^ k, 0⟩
  | 0 => by ext <;> simp
  | k + 1 => by rw [pow_succ, zsqrtd_pure_re_pow d u k, pow_succ]; ext <;> simp

private lemma zsqrtd_u_one_pow_odd_im (d u : ℤ) (m : ℕ) :
    ((⟨u, 1⟩ : Zsqrtd d) ^ (2 * m + 1)).im = ∑ j ∈ Finset.range (m + 1),
      (((2 * m + 1).choose (2 * j + 1) : ℕ) : ℤ) * u ^ (2 * (m - j)) * d ^ j := by
  rw [show (⟨u, 1⟩ : Zsqrtd d) = ⟨0, 1⟩ + ⟨u, 0⟩ by ext <;> simp, add_pow,
    show 2 * m + 1 + 1 = 2 * (m + 1) by ring, sum_range_two_mul, zsqrtd_im_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have him1 : (⟨0, 1⟩ : Zsqrtd d) ^ (2 * j + 1) = ⟨0, d ^ j⟩ := by
    rw [pow_succ, zsqrtd_pure_im_one_pow_two_mul d j]; ext <;> simp
  rw [Zsqrtd.im_add, zsqrtd_pure_im_one_pow_two_mul, him1, zsqrtd_pure_re_pow,
    zsqrtd_pure_re_pow, show 2 * m + 1 - (2 * j + 1) = 2 * (m - j) by omega,
    Zsqrtd.natCast_val, Zsqrtd.natCast_val]
  simp only [Zsqrtd.im_mul, Zsqrtd.re_mul, mul_zero, zero_mul, add_zero, zero_add]; ring

private lemma isPrincipalIdealRing_negTwo : IsPrincipalIdealRing NegTwoInt := by
  refine ⟨fun I ↦ ?_⟩
  by_cases hI : ∃ z ∈ I, z ≠ 0
  · let P : ℕ → Prop := fun n ↦ ∃ z ∈ I, z ≠ 0 ∧ (QuadraticAlgebra.norm z).natAbs = n
    have hP : ∃ n, P n := by
      rcases hI with ⟨z, hzI, hz0⟩; exact ⟨_, z, hzI, hz0, rfl⟩
    classical
    obtain ⟨b, hbI, hb0, hbn⟩ := Nat.find_spec hP
    have hmin : ∀ z ∈ I, z ≠ 0 →
        (QuadraticAlgebra.norm b).natAbs ≤ (QuadraticAlgebra.norm z).natAbs :=
      fun z hzI hz0 ↦ hbn ▸ Nat.find_min' hP ⟨z, hzI, hz0, rfl⟩
    have hb_pos : 0 < QuadraticAlgebra.norm b := by
      rw [QuadraticAlgebra.norm_def]
      have hne : b.re ≠ 0 ∨ b.im ≠ 0 := by
        by_contra h; push Not at h; exact hb0 (by ext <;> simp [h])
      rcases hne with h | h <;> nlinarith [mul_self_pos.mpr h, mul_self_nonneg b.re,
        mul_self_nonneg b.im]
    refine ⟨b, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hbI))⟩
    intro a haI
    rw [Ideal.mem_span_singleton]
    set d : ℤ := QuadraticAlgebra.norm b
    set p : ℤ := a.re * b.re + 2 * a.im * b.im
    set q : ℤ := a.im * b.re - a.re * b.im
    set k₀ : ℤ := (2 * p + d) / (2 * d)
    set k₁ : ℤ := (2 * q + d) / (2 * d)
    set c : NegTwoInt := ⟨k₀, k₁⟩
    set r : NegTwoInt := a - c * b
    have hrI : r ∈ I := I.sub_mem haI (I.mul_mem_left c hbI)
    have hnorm_prod : QuadraticAlgebra.norm (r * star b) =
        (p - d * k₀) ^ 2 + 2 * (q - d * k₁) ^ 2 := by
      have hr_star : r * star b = ⟨p - d * k₀, q - d * k₁⟩ := by
        ext <;> simp [r, c, p, q, d, QuadraticAlgebra.norm_def] <;> ring
      rw [hr_star, QuadraticAlgebra.norm_def]; ring
    have hmod₀ : 0 ≤ (2 * p + d) % (2 * d) ∧ (2 * p + d) % (2 * d) < 2 * d :=
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have hmod₁ : 0 ≤ (2 * q + d) % (2 * d) ∧ (2 * q + d) % (2 * d) < 2 * d :=
      ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
    have hdiv₀ : 2 * d * k₀ + (2 * p + d) % (2 * d) = 2 * p + d := Int.mul_ediv_add_emod _ _
    have hdiv₁ : 2 * d * k₁ + (2 * q + d) % (2 * d) = 2 * q + d := Int.mul_ediv_add_emod _ _
    have hsq₀ : (2 * (p - d * k₀)) ^ 2 ≤ d ^ 2 := by nlinarith
    have hsq₁ : (2 * (q - d * k₁)) ^ 2 ≤ d ^ 2 := by nlinarith
    have hlt_prod : QuadraticAlgebra.norm r * d < d * d := by
      have h1 : QuadraticAlgebra.norm (r * star b) = QuadraticAlgebra.norm r * d := by
        rw [map_mul, QuadraticAlgebra.norm_star]
      nlinarith [hnorm_prod, h1, hsq₀, hsq₁, hb_pos]
    have hr_lt : QuadraticAlgebra.norm r < d := by nlinarith
    have hr_nn : 0 ≤ QuadraticAlgebra.norm r := by
      rw [QuadraticAlgebra.norm_def]; nlinarith [mul_self_nonneg r.re, mul_self_nonneg r.im]
    have hr0 : r = 0 := by
      by_contra hr_ne
      have := hmin r hrI hr_ne
      omega
    exact ⟨c, by rw [mul_comm]; exact sub_eq_zero.mp hr0⟩
  · push Not at hI
    exact ⟨0, le_antisymm (fun x hx ↦ by simp [hI x hx]) (by simp)⟩

private lemma isDomain_negTwo : IsDomain NegTwoInt := by
  have hnz : NoZeroDivisors NegTwoInt := ⟨fun {a b} hab ↦ by
    have hn : QuadraticAlgebra.norm a * QuadraticAlgebra.norm b = 0 := by
      rw [← map_mul, hab, QuadraticAlgebra.norm_zero]
    rcases mul_eq_zero.mp hn with ha | hb
    · left; rw [QuadraticAlgebra.norm_def] at ha
      ext <;> simp <;> nlinarith [mul_self_nonneg a.re, mul_self_nonneg a.im]
    · right; rw [QuadraticAlgebra.norm_def] at hb
      ext <;> simp <;> nlinarith [mul_self_nonneg b.re, mul_self_nonneg b.im]⟩
  exact NoZeroDivisors.to_isDomain _

private lemma odd_and_coprime_of_sq_add_two_pow_eq_pow {x k y n : ℕ}
    (hx : Odd x) (hk : 1 ≤ k) (hn : 1 ≤ n) (h : x ^ 2 + 2 ^ k = y ^ n) :
    Odd (y : ℤ) ∧ IsCoprime (x : ℤ) (y : ℤ) := by
  have hyn_odd : Odd (y ^ n) := by
    rw [← h]; rcases hx with ⟨qx, rfl⟩
    exact ⟨2 * qx ^ 2 + 2 * qx + 2 ^ (k - 1), by
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
      rw [h2k]; ring⟩
  have hy_odd : Odd (y : ℤ) := by
    rcases Nat.even_or_odd y with hev | ⟨qy, rfl⟩
    · exact absurd (hev.pow_of_ne_zero (by omega)) (Nat.not_even_iff_odd.mpr hyn_odd)
    · exact ⟨qy, by push_cast; ring⟩
  refine ⟨hy_odd, Int.isCoprime_iff_nat_coprime.mpr (Nat.coprime_of_dvd fun q hq hqx hqy ↦ ?_)⟩
  have hq_pow : q ∣ 2 ^ k := (h ▸ Nat.add_sub_cancel_left (x ^ 2) (2 ^ k)) ▸
    Nat.dvd_sub (dvd_pow hqy (by omega)) (dvd_pow hqx (by decide))
  have hq2 := ((Nat.dvd_prime Nat.prime_two).mp (hq.dvd_of_dvd_pow hq_pow)).resolve_left hq.ne_one
  exact (Nat.not_even_iff_odd.mpr hx) (even_iff_two_dvd.mpr (hq2 ▸ hqx))

private lemma negTwo_odd_shift_pow_eq {p x a y : ℕ} (hp_odd : Odd p)
    (hx : Odd x) (h : x ^ 2 + 2 ^ (2 * a + 1) = y ^ p) :
    ∃ (u : ℤ) (ε : ℤ), (ε = 1 ∨ ε = -1) ∧ Odd u ∧
      (⟨u, ε * (2 : ℤ) ^ a⟩ : NegTwoInt) ^ p = ⟨(x : ℤ), (2 : ℤ) ^ a⟩ ∧
      u ^ 2 + 2 ^ (2 * a + 1) = (y : ℤ) ∧
      ∑ j ∈ Finset.range (p / 2 + 1),
        (-2) ^ j * ((p.choose (2 * j + 1) : ℕ) : ℤ) *
          u ^ (2 * (p / 2 - j)) * ((2 : ℤ) ^ (2 * a)) ^ j = ε := by
  obtain ⟨hy_odd, hcop_xy⟩ := odd_and_coprime_of_sq_add_two_pow_eq_pow hx (by omega) hp_odd.pos h
  have : IsDomain NegTwoInt := isDomain_negTwo
  have : IsPrincipalIdealRing NegTwoInt := isPrincipalIdealRing_negTwo
  have h2pow : (2 : ℤ) ^ (2 * a + 1) = 2 * ((2 : ℤ) ^ a) ^ 2 := by
    rw [pow_succ, mul_comm 2 a, pow_mul]; ring
  have hZ : (x : ℤ) ^ 2 + 2 * ((2 : ℤ) ^ a) ^ 2 = (y : ℤ) ^ p := by
    have h1 : (x : ℤ) ^ 2 + (2 : ℤ) ^ (2 * a + 1) = (y : ℤ) ^ p := by exact_mod_cast h
    linarith
  set α : NegTwoInt := ⟨(x : ℤ), (2 : ℤ) ^ a⟩ with hα
  have hprod : α * star α = ((y : ℤ) : NegTwoInt) ^ p := by
    rw [← Int.cast_pow, ← hZ]; ext <;> simp [hα, -Int.cast_pow, -Int.cast_add] <;> ring
  obtain ⟨r, s, hrs⟩ := ((Int.isCoprime_two_left.mpr hy_odd).mul_left hcop_xy).pow_right (n := p)
  have hcop_α : IsCoprime α (star α) := by
    refine ⟨(r : NegTwoInt) + (s : NegTwoInt) * star α, (r : NegTwoInt), ?_⟩
    ext <;> simp [hα]; · linear_combination hrs + s * hZ
    · ring
  obtain ⟨δ, u_unit, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop_α hprod
  have hnorm_u : QuadraticAlgebra.norm (u_unit : NegTwoInt) = 1 := by
    have hn := Int.isUnit_iff.mp (u_unit.isUnit.map QuadraticAlgebra.norm)
    have hnn : 0 ≤ QuadraticAlgebra.norm (u_unit : NegTwoInt) := by
      rw [QuadraticAlgebra.norm_def]
      nlinarith [mul_self_nonneg (u_unit : NegTwoInt).re,
        mul_self_nonneg (u_unit : NegTwoInt).im]
    omega
  rw [QuadraticAlgebra.norm_def] at hnorm_u
  have him_u : (u_unit : NegTwoInt).im = 0 := by
    nlinarith [mul_self_nonneg (u_unit : NegTwoInt).re,
      mul_self_nonneg (u_unit : NegTwoInt).im]
  have hu2 : (u_unit : NegTwoInt) ^ 2 = 1 := by
    simp only [him_u, mul_zero, sub_zero, add_zero] at hnorm_u
    ext <;> simp [sq, him_u, hnorm_u]
  obtain ⟨m, hm_eq⟩ := hp_odd
  have hm_div : p / 2 = m := by omega
  have hpow_u : (u_unit : NegTwoInt) ^ p = (u_unit : NegTwoInt) := by
    rw [hm_eq, pow_add, pow_mul, hu2, one_pow, one_mul, pow_one]
  have hpow : (δ * (u_unit : NegTwoInt)) ^ p = α := by rw [mul_pow, hpow_u, hu]
  generalize δ * (u_unit : NegTwoInt) = w₀ at hpow
  obtain ⟨u, v⟩ := w₀
  have hnorm_eq : u ^ 2 + 2 * v ^ 2 = (y : ℤ) := by
    have hn_z := congrArg QuadraticAlgebra.norm hpow
    rw [map_pow, QuadraticAlgebra.norm_def, QuadraticAlgebra.norm_def] at hn_z
    have hpow_eq : (u ^ 2 + 2 * v ^ 2) ^ p = (y : ℤ) ^ p := by linear_combination hn_z + hZ
    have hnn : 0 ≤ u ^ 2 + 2 * v ^ 2 := by positivity
    have hnat_pow : (u ^ 2 + 2 * v ^ 2).toNat ^ p = y ^ p := by
      exact_mod_cast (by simpa only [Int.toNat_of_nonneg hnn] using hpow_eq :
        (((u ^ 2 + 2 * v ^ 2).toNat : ℤ) ^ p) = (y : ℤ) ^ p)
    have hp_ne0 : p ≠ 0 := by omega
    have hnat_eq := Nat.pow_left_injective hp_ne0 hnat_pow
    exact_mod_cast (by rw [← Int.toNat_of_nonneg hnn]; exact congrArg Int.ofNat hnat_eq)
  have hu_odd : Odd u := by
    rw [← Int.not_even_iff_odd]; intro hu_ev
    exact (Int.not_even_iff_odd.mpr hy_odd)
      (hnorm_eq ▸ (hu_ev.pow_of_ne_zero (by decide)).add ⟨v ^ 2, by ring⟩)
  set S : ℤ := ∑ j ∈ Finset.range (m + 1),
    (-2) ^ j * ((p.choose (2 * j + 1) : ℕ) : ℤ) * u ^ (2 * (m - j)) * v ^ (2 * j)
  have him_eq : v * S = (2 : ℤ) ^ a := by
    have him := congrArg QuadraticAlgebra.im hpow
    rw [hα] at him
    dsimp only at him
    rw [hm_eq, negTwo_pow_odd_im, ← hm_eq] at him
    rw [← him, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]; ring
  have hS_odd : Odd S := by
    have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hS_split : S = (p : ℤ) * u ^ (2 * m) + ∑ j ∈ Finset.Icc 1 m,
        (-2) ^ j * ((p.choose (2 * j + 1) : ℕ) : ℤ) * u ^ (2 * (m - j)) * v ^ (2 * j) := by
      dsimp only [S]; rw [hrange, Finset.sum_insert (by simp)]; simp
    have h2_tail : (2 : ℤ) ∣ ∑ j ∈ Finset.Icc 1 m,
        (-2) ^ j * ((p.choose (2 * j + 1) : ℕ) : ℤ) * u ^ (2 * (m - j)) * v ^ (2 * j) := by
      refine Finset.dvd_sum fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        ⟨(-1) ^ j * 2 ^ (j - 1), by
          rw [show (-2 : ℤ) ^ j = (-1) ^ j * (2 : ℤ) ^ j by
            rw [← mul_pow]; ring]
          have h2j : (2 : ℤ) ^ j = 2 * 2 ^ (j - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ']
          rw [h2j]; ring⟩ _) _) _
    obtain ⟨qt, hqt⟩ := h2_tail
    obtain ⟨qp, hqp⟩ := Odd.mul (⟨m, by omega⟩ : Odd (p : ℤ)) hu_odd.pow
    exact ⟨qp + qt, by linarith [hS_split]⟩
  have hdvd_nat : S.natAbs ∣ 2 ^ a := by
    simpa using Int.natAbs_dvd_natAbs.mpr (⟨v, by linarith⟩ : S ∣ (2 : ℤ) ^ a)
  have hS_abs : S.natAbs = 1 := Nat.eq_one_of_dvd_one
    (((Int.natAbs_odd.mpr hS_odd).coprime_two_right.pow_right a).gcd_eq_one ▸
      Nat.dvd_gcd dvd_rfl hdvd_nat)
  rcases Int.natAbs_eq_iff.mp hS_abs with hS1 | hSm1
  · simp only [Nat.cast_one] at hS1
    have hv_eq : v = 1 * (2 : ℤ) ^ a := by rw [hS1, mul_one] at him_eq; linarith
    have hv2 : v ^ 2 = (2 : ℤ) ^ (2 * a) := by rw [hv_eq]; ring
    refine ⟨u, 1, Or.inl rfl, hu_odd, by rwa [hv_eq] at hpow, ?_, ?_⟩
    · rw [hv_eq, one_mul] at hnorm_eq; linarith
    · rw [hm_div]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hS1
      rw [pow_mul (a := v), hv2]
  · simp only [Nat.cast_one] at hSm1
    have hv_eq : v = (-1) * (2 : ℤ) ^ a := by rw [hSm1] at him_eq; linear_combination -him_eq
    have hv2 : v ^ 2 = (2 : ℤ) ^ (2 * a) := by rw [hv_eq]; ring
    refine ⟨u, -1, Or.inr rfl, hu_odd, by rwa [hv_eq] at hpow, ?_, ?_⟩
    · rw [hv_eq, neg_one_mul, neg_sq] at hnorm_eq; linarith
    · rw [hm_div]
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hSm1
      rw [pow_mul (a := v), hv2]

/-! ### 1. Positive-Shift Impossibility ($a \ge 1$) via $\mathbb{F}_3$ and $2$-Adic Valuation -/

private def negTwoToZMod3Pos : NegTwoInt →+* ZMod 3 where
  toFun z := (z.re + z.im : ℤ)
  map_one' := by simp
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
    have h3 : ((-2 : ℤ) : ZMod 3) = (1 : ZMod 3) := by decide
    simp only [Int.cast_add, Int.cast_mul, h3, one_mul]
    ring
  map_zero' := by simp
  map_add' z w := by simp; ring

private def negTwoToZMod3Neg : NegTwoInt →+* ZMod 3 where
  toFun z := (z.re - z.im : ℤ)
  map_one' := by simp
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
    have h3 : ((-2 : ℤ) : ZMod 3) = (1 : ZMod 3) := by decide
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, h3, one_mul]
    ring
  map_zero' := by simp
  map_add' z w := by simp; ring

private lemma zmod3_pow_odd (z : ZMod 3) : ∀ m : ℕ, z ^ (2 * m + 1) = z
  | 0 => pow_one z
  | m + 1 => by
    have ih := zmod3_pow_odd z m
    have hcube : ∀ w : ZMod 3, w ^ 3 = w := by decide
    have hmul : z * z ^ 2 = z ^ 3 := by ring
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, pow_add, ih, hmul, hcube z]

private lemma zmod3_two_pow_cases : ∀ k : ℕ, (2 : ZMod 3) ^ k = 1 ∨ (2 : ZMod 3) ^ k = 2
  | 0 => Or.inl (by decide)
  | k + 1 => by
    rcases zmod3_two_pow_cases k with hk | hk
    · right; rw [pow_succ, hk]; decide
    · left; rw [pow_succ, hk]; decide

private lemma negTwo_odd_shift_eps_eq_one {u ε : ℤ} {x a p : ℕ} (hp : Odd p)
    (hε : ε = 1 ∨ ε = -1)
    (hpow : (⟨u, ε * (2 : ℤ) ^ a⟩ : NegTwoInt) ^ p = ⟨(x : ℤ), (2 : ℤ) ^ a⟩) :
    ε = 1 := by
  obtain ⟨m, hm⟩ := hp
  have hpos := congrArg negTwoToZMod3Pos hpow
  have hneg := congrArg negTwoToZMod3Neg hpow
  rw [map_pow, hm, zmod3_pow_odd] at hpos hneg
  change ((u + ε * (2 : ℤ) ^ a : ℤ) : ZMod 3) = (((x : ℤ) + (2 : ℤ) ^ a : ℤ) : ZMod 3) at hpos
  change ((u - ε * (2 : ℤ) ^ a : ℤ) : ZMod 3) = (((x : ℤ) - (2 : ℤ) ^ a : ℤ) : ZMod 3) at hneg
  push_cast at hpos hneg
  have hsub : ((2 : ZMod 3) * (2 : ZMod 3) ^ a) * (1 - (ε : ZMod 3)) = 0 := by
    linear_combination hneg - hpos
  rcases hε with rfl | rfl
  · rfl
  · exfalso
    have h4 : (2 : ZMod 3) * (1 - (-1 : ZMod 3)) = 1 := by decide
    have hmul : (2 : ZMod 3) ^ a = 0 := by
      calc (2 : ZMod 3) ^ a = (2 : ZMod 3) ^ a * 1 := (mul_one _).symm
        _ = (2 : ZMod 3) ^ a * ((2 : ZMod 3) * (1 - (-1 : ZMod 3))) := by rw [h4]
        _ = ((2 : ZMod 3) * (2 : ZMod 3) ^ a) * (1 - ((-1 : ℤ) : ZMod 3)) := by push_cast; ring
        _ = 0 := hsub
    rcases zmod3_two_pow_cases a with ha | ha <;> (rw [ha] at hmul; revert hmul; decide)

private lemma mul_mul_choose_add_two (p k : ℕ) :
    (k + 2) * (k + 1) * p.choose (k + 2) = p * (p - 1) * (p - 2).choose k := by
  rcases p with _ | _ | n
  · simp
  · simp [Nat.choose_eq_zero_of_lt (by omega : 1 < k + 2)]
  · have h1 := Nat.add_one_mul_choose_eq (n + 1) (k + 1)
    have h2 := Nat.add_one_mul_choose_eq n k
    calc (k + 2) * (k + 1) * (n + 2).choose (k + 2)
        = ((n + 2).choose (k + 2) * (k + 2)) * (k + 1) := by ring
      _ = (n + 2) * ((n + 1).choose (k + 1) * (k + 1)) := by rw [← h1]; ring
      _ = (n + 2) * (n + 1) * n.choose k := by rw [← h2]; ring

private lemma two_mul_add_two_le_two_pow : ∀ m : ℕ, 2 * (m + 1) ≤ 2 ^ (2 * m + 1)
  | 0 => by decide
  | m + 1 => by
    have ih := two_mul_add_two_le_two_pow m
    rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by ring, pow_add]; omega

private lemma two_pow_dvd_choose_of_even_factor {p s c k j e E : ℕ}
    (hp_sub : p - 1 = 2 ^ s * c) (hk : 2 ≤ k) (hj : 1 ≤ j)
    (hprod : ∃ q : ℕ, Odd q ∧ k * (k - 1) = 2 * j * q) (hje : 2 * j ≤ 2 ^ e) (heE : e ≤ E) :
    2 ^ (s + (E - e)) ∣ p.choose k * 2 ^ E := by
  obtain ⟨q, hq_odd, hk_eq⟩ := hprod
  obtain ⟨t, d, hd_odd, htd⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : 2 * j ≠ 0)
  have ht_le : t ≤ e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_mul_of_pos_right _ hd_odd.pos).trans (htd.symm ▸ hje))
  have habs := mul_mul_choose_add_two p (k - 2)
  rw [show k - 2 + 2 = k by omega, show k - 2 + 1 = k - 1 by omega, hk_eq, htd, hp_sub] at habs
  have hexp : 2 ^ t * 2 ^ (s + (E - e)) * 2 ^ (e - t) = 2 ^ s * 2 ^ E := by
    rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
  have hmul : 2 ^ t * ((d * q) * (p.choose k * 2 ^ E)) =
      2 ^ t * (2 ^ (s + (E - e)) * (2 ^ (e - t) * p * c * (p - 2).choose (k - 2))) := by
    calc 2 ^ t * ((d * q) * (p.choose k * 2 ^ E))
        = (2 ^ t * d * q * p.choose k) * 2 ^ E := by ring
      _ = (p * (2 ^ s * c) * (p - 2).choose (k - 2)) * 2 ^ E := by rw [habs]
      _ = (2 ^ s * 2 ^ E) * (p * c * (p - 2).choose (k - 2)) := by ring
      _ = 2 ^ t * (2 ^ (s + (E - e)) * (2 ^ (e - t) * p * c * (p - 2).choose (k - 2))) := by
          rw [← hexp]; ring
  have hdvd : 2 ^ (s + (E - e)) ∣ (d * q) * (p.choose k * 2 ^ E) :=
    ⟨_, Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos t) hmul⟩
  exact ((Odd.mul hd_odd hq_odd).coprime_two_left.pow_left _).dvd_of_dvd_mul_left hdvd

private lemma two_pow_dvd_choose_two_mul_add_one_mul_two_pow {p s c a j : ℕ}
    (hp_sub : p - 1 = 2 ^ s * c) (ha : 1 ≤ a) (hj : 1 ≤ j) :
    2 ^ (s + 1) ∣ p.choose (2 * j + 1) * 2 ^ (2 * a * j) := by
  have haj : 2 * j ≤ 2 * a * j := by nlinarith
  have hje : 2 * j ≤ 2 ^ (2 * a * j - 1) := by
    calc 2 * j = 2 * ((j - 1) + 1) := by omega
      _ ≤ 2 ^ (2 * (j - 1) + 1) := two_mul_add_two_le_two_pow (j - 1)
      _ ≤ 2 ^ (2 * a * j - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hd := two_pow_dvd_choose_of_even_factor hp_sub (k := 2 * j + 1) (j := j)
    (e := 2 * a * j - 1) (E := 2 * a * j) (by omega) hj
    ⟨2 * j + 1, ⟨j, rfl⟩, by rw [Nat.add_sub_cancel]; ring⟩ hje (by omega)
  rwa [show 2 * a * j - (2 * a * j - 1) = 1 by omega] at hd

private lemma two_pow_add_two_dvd_pow_two_pow_sub_one {u : ℤ} (hu : Odd u) :
    ∀ k : ℕ, 1 ≤ k → (2 : ℤ) ^ (k + 2) ∣ u ^ (2 ^ k) - 1
  | 0, hk => absurd hk (by decide)
  | 1, _ => by simpa using Int.eight_dvd_sq_sub_one_of_odd hu
  | k + 2, _ => by
    have ih := two_pow_add_two_dvd_pow_two_pow_sub_one hu (k + 1) (by omega)
    obtain ⟨q, hq⟩ := hu.pow (n := 2 ^ (k + 1))
    rw [show u ^ (2 ^ (k + 2)) - 1 = (u ^ (2 ^ (k + 1)) - 1) * (u ^ (2 ^ (k + 1)) + 1) by
      rw [pow_succ, pow_mul]; ring, show k + 2 + 2 = (k + 1 + 2) + 1 by ring, pow_succ]
    exact mul_dvd_mul ih ⟨q + 1, by linarith⟩

end Helpers

namespace Nat

/-- **Positive odd-shift $2$-power Lebesgue–Nagell impossibility**: for every prime $p \ge 5$,
odd $x \in \mathbb{N}$, $1 \le a$, and $y \in \mathbb{N}$, one has $x^2 + 2^{2 a + 1} \ne y^p$. -/
theorem sq_add_two_pow_odd_ne_pow_of_one_le_of_five_le {p x a y : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hx : Odd x) (ha : 1 ≤ a) :
    x ^ 2 + 2 ^ (2 * a + 1) ≠ y ^ p := by
  intro heq
  have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  obtain ⟨u, ε, hε, hu_odd, hpow, _, hsum⟩ := negTwo_odd_shift_pow_eq hp_odd hx heq
  obtain rfl := negTwo_odd_shift_eps_eq_one hp_odd hε hpow
  set m : ℕ := p / 2
  have hm_eq : p = 2 * m + 1 := by rcases hp_odd with ⟨t, ht⟩; dsimp [m]; omega
  have hrange : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  set T : ℤ := ∑ j ∈ Finset.Icc 1 m,
    (-2) ^ j * ((p.choose (2 * j + 1) : ℕ) : ℤ) * u ^ (2 * (m - j)) * ((2 : ℤ) ^ (2 * a)) ^ j
  have hS_one : (p : ℤ) * u ^ (2 * m) + T = 1 := by
    rw [hrange, Finset.sum_insert (by simp)] at hsum
    simpa [T] using hsum
  have h8_tail : (8 : ℤ) ∣ T := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have h8_fac : (8 : ℤ) ∣ (-2 : ℤ) ^ j * ((2 : ℤ) ^ (2 * a)) ^ j := by
      have hexp : (-2 : ℤ) ^ j * ((2 : ℤ) ^ (2 * a)) ^ j =
        (-1) ^ j * (2 : ℤ) ^ (j + 2 * a * j) := by
        rw [← _root_.pow_mul, show (-2 : ℤ) ^ j = (-1) ^ j * (2 : ℤ) ^ j by rw [← mul_pow]; ring,
          pow_add]
        ring
      rw [hexp]
      exact dvd_mul_of_dvd_right
        (dvd_trans (by norm_num : (8 : ℤ) ∣ 2 ^ 3) (pow_dvd_pow (2 : ℤ) (by nlinarith))) _
    convert dvd_mul_of_dvd_right h8_fac
      (((p.choose (2 * j + 1) : ℕ) : ℤ) * u ^ (2 * (m - j))) using 1
    ring
  have h8_u2m : (8 : ℤ) ∣ u ^ (2 * m) - 1 := by
    rw [_root_.pow_mul]
    exact dvd_trans (Int.eight_dvd_sq_sub_one_of_odd hu_odd)
      (by simpa using sub_dvd_pow_sub_pow (u ^ 2) 1 m)
  have hp_mod8 : (8 : ℤ) ∣ (p : ℤ) - 1 := by
    rw [show (p : ℤ) - 1 =
      ((p : ℤ) * u ^ (2 * m) + T - 1) - ((p : ℤ) * (u ^ (2 * m) - 1) + T) by ring,
      hS_one, sub_self, zero_sub]
    exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right h8_u2m (p : ℤ)) h8_tail)
  have hp4 : 4 ∣ p - 1 := by
    have : (4 : ℤ) ∣ (p : ℤ) - 1 := dvd_trans (by norm_num : (4 : ℤ) ∣ 8) hp_mod8
    exact_mod_cast (by rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] :
      ((4 : ℕ) : ℤ) ∣ ((p - 1 : ℕ) : ℤ))
  obtain ⟨s, c, hc_odd, hp_sub⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p - 1 ≠ 0)
  have hs2 : 2 ≤ s := by
    rcases eq_or_ne s 0 with rfl | hs0
    · exfalso; rw [pow_zero, one_mul] at hp_sub; rcases hp4 with ⟨q, hq⟩
      rcases hc_odd with ⟨qc, hqc⟩; omega
    · rcases eq_or_ne s 1 with rfl | hs1
      · exfalso; rw [pow_one] at hp_sub; rcases hp4 with ⟨q, hq⟩
        rcases hc_odd with ⟨qc, hqc⟩; omega
      · omega
  have hrhs_dvd : ((2 ^ (s + 1) : ℕ) : ℤ) ∣ T := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hint_dvd : ((2 ^ (s + 1) : ℕ) : ℤ) ∣
        ((p.choose (2 * j + 1) : ℕ) : ℤ) * ((2 ^ (2 * a * j) : ℕ) : ℤ) := by
      exact_mod_cast two_pow_dvd_choose_two_mul_add_one_mul_two_pow hp_sub ha hj1
    have hpow2 : ((2 : ℤ) ^ (2 * a)) ^ j = ((2 ^ (2 * a * j) : ℕ) : ℤ) := by
      rw [← _root_.pow_mul]; push_cast; rfl
    rw [hpow2]
    convert dvd_mul_of_dvd_right hint_dvd ((-2 : ℤ) ^ j * u ^ (2 * (m - j))) using 1; ring
  have hlhs_dvd : ((2 ^ (s + 1) : ℕ) : ℤ) ∣ (p : ℤ) * u ^ (2 * m) - 1 := by
    rw [show (p : ℤ) * u ^ (2 * m) - 1 = -T by linarith [hS_one]]; exact dvd_neg.mpr hrhs_dvd
  have hu_pow_dvd : ((2 ^ (s + 1) : ℕ) : ℤ) ∣ u ^ (2 * m) - 1 := by
    rw [show 2 * m = 2 ^ s * c by omega, _root_.pow_mul]
    have hstep : ((2 ^ (s + 1) : ℕ) : ℤ) ∣ (2 : ℤ) ^ (s + 2) := by
      push_cast; exact pow_dvd_pow (2 : ℤ) (by omega)
    exact dvd_trans hstep (dvd_trans (two_pow_add_two_dvd_pow_two_pow_sub_one hu_odd s (by omega))
      (by simpa using sub_dvd_pow_sub_pow (u ^ (2 ^ s)) 1 c))
  have hp_sub_dvd : ((2 ^ (s + 1) : ℕ) : ℤ) ∣ (p : ℤ) - 1 := by
    rw [show (p : ℤ) - 1 = ((p : ℤ) * u ^ (2 * m) - 1) - (p : ℤ) * (u ^ (2 * m) - 1) by ring]
    exact _root_.dvd_sub hlhs_dvd (dvd_mul_of_dvd_right hu_pow_dvd (p : ℤ))
  have hp_sub_nat : 2 ^ (s + 1) ∣ p - 1 := by
    exact_mod_cast (by rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] :
      ((2 ^ (s + 1) : ℕ) : ℤ) ∣ ((p - 1 : ℕ) : ℤ))
  rw [hp_sub, pow_succ] at hp_sub_nat
  have h2_c : 2 ∣ c :=
    (mul_dvd_mul_iff_left (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos s))).mp hp_sub_nat
  exact (Nat.not_even_iff_odd.mpr hc_odd) (even_iff_two_dvd.mpr h2_c)

end Nat

/-! ### 2. Base Case $a = 0$ ($x^2 + 2 = y^p$) via Real Quadratic Norm-$(-2)$ Descent -/

section BaseCaseDescent

private lemma no_norm_neg_two_sol_in_mid_range {U x z : ℕ} (hy : x ^ 2 + 2 = (U ^ 2 + 2) * z ^ 2)
    (hz2 : 2 ≤ z) : U + 1 ≤ z := by
  by_contra! hle
  have hzU : z ≤ U := by omega
  have hx_gt : U * z < x := by
    rw [← Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)]
    nlinarith
  have hx_lt : x < U * z + 1 := by
    rw [← Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)]
    nlinarith
  omega

private lemma zsqrtd_norm_neg_two_descent {U : ℕ} (hU : 1 ≤ U) :
    ∀ z : ℕ, ∀ x : ℕ, 1 ≤ x → 1 ≤ z → x ^ 2 + 2 = (U ^ 2 + 2) * z ^ 2 →
      ∃ k : ℕ, (⟨(2 : ℤ) ^ k, 0⟩ : Zsqrtd ((U ^ 2 + 2 : ℕ) : ℤ)) * ⟨(x : ℤ), (z : ℤ)⟩ =
        (⟨(U : ℤ), 1⟩ : Zsqrtd ((U ^ 2 + 2 : ℕ) : ℤ)) ^ (2 * k + 1) := by
  intro z
  induction z using Nat.strongRecOn with
  | ind z ih =>
    intro x hx1 hz1 heq
    set y : ℕ := U ^ 2 + 2
    rcases eq_or_ne z 1 with rfl | hz_ne1
    · have hxU : x = U := Nat.pow_left_injective (by decide : 2 ≠ 0)
        (show x ^ 2 = U ^ 2 by dsimp [y] at heq; omega)
      subst hxU
      refine ⟨0, ?_⟩
      ext <;> simp only [pow_zero, pow_one, mul_zero, zero_add,
        Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
    have hz2 : 2 ≤ z := by omega
    have hUz_le : U + 1 ≤ z := no_norm_neg_two_sol_in_mid_range heq hz2
    have hx_gt_Uz : U * z < x := by
      have hyz : x ^ 2 + 2 = (U ^ 2 + 2) * z ^ 2 := heq
      rw [← Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)]
      nlinarith [hyz, show 4 ≤ z ^ 2 by nlinarith]
    set xZ' : ℤ := ((U ^ 2 + 1 : ℕ) : ℤ) * (x : ℤ) - (U : ℤ) * (y : ℤ) * (z : ℤ)
    set zZ' : ℤ := ((U ^ 2 + 1 : ℕ) : ℤ) * (z : ℤ) - (U : ℤ) * (x : ℤ)
    have hyZ : (y : ℤ) = (U : ℤ) ^ 2 + 2 := by push_cast [y]; rfl
    have heqZ : (x : ℤ) ^ 2 + 2 = (y : ℤ) * (z : ℤ) ^ 2 := by exact_mod_cast heq
    have heqZ_U : (x : ℤ) ^ 2 + 2 = ((U : ℤ) ^ 2 + 2) * (z : ℤ) ^ 2 := by rw [← hyZ]; exact heqZ
    have heqZ' : xZ' ^ 2 + 2 = (y : ℤ) * zZ' ^ 2 := by
      dsimp only [xZ', zZ']; push_cast; rw [hyZ]
      linear_combination ((U : ℤ) ^ 2 + 1) ^ 2 * heqZ_U -
        (U : ℤ) ^ 2 * ((U : ℤ) ^ 2 + 2) * heqZ_U
    have hzZ'_pos : 0 < zZ' := by
      have hsq : ((U : ℤ) * (x : ℤ)) ^ 2 < (((U ^ 2 + 1 : ℕ) : ℤ) * (z : ℤ)) ^ 2 := by
        push_cast
        nlinarith [heqZ_U, sq_nonneg (z : ℤ), show (1 : ℤ) ≤ (z : ℤ) by omega]
      have hnn : 0 ≤ (((U ^ 2 + 1 : ℕ) : ℤ) * (z : ℤ)) + (U : ℤ) * (x : ℤ) := by positivity
      have hprod : 0 < ((((U ^ 2 + 1 : ℕ) : ℤ) * (z : ℤ)) - (U : ℤ) * (x : ℤ)) *
          ((((U ^ 2 + 1 : ℕ) : ℤ) * (z : ℤ)) + (U : ℤ) * (x : ℤ)) := by nlinarith
      nlinarith
    have hzZ'_lt : zZ' < (z : ℤ) := by
      have h1 : (U : ℤ) * (z : ℤ) < (x : ℤ) := by exact_mod_cast hx_gt_Uz
      dsimp only [zZ']; push_cast; nlinarith [show (1 : ℤ) ≤ (U : ℤ) by omega]
    have hx_inv : (x : ℤ) = ((U ^ 2 + 1 : ℕ) : ℤ) * xZ' + (U : ℤ) * (y : ℤ) * zZ' := by
      dsimp only [xZ', zZ']; push_cast; rw [hyZ]; ring
    have hz_inv : (z : ℤ) = (U : ℤ) * xZ' + ((U ^ 2 + 1 : ℕ) : ℤ) * zZ' := by
      dsimp only [xZ', zZ']; push_cast; rw [hyZ]; ring
    have hxZ'_pos : 0 < xZ' := by
      by_contra! hx_le
      set w : ℤ := -xZ'
      have hw_nn : 0 ≤ w := by omega
      have hweq : w ^ 2 + 2 = (y : ℤ) * zZ' ^ 2 := by rw [show w = -xZ' by rfl, neg_sq]; exact heqZ'
      have hz_w : (z : ℤ) = ((U ^ 2 + 1 : ℕ) : ℤ) * zZ' - (U : ℤ) * w := by
        rw [hz_inv]; dsimp only [w]; ring
      rcases eq_or_ne zZ' 1 with hz'1 | hz'_ne1
      · rw [hz'1, one_pow, mul_one, hyZ] at hweq
        have hwU : w = (U : ℤ) := by nlinarith
        rw [hz'1, hwU] at hz_w
        have hz_eq1 : (z : ℤ) = 1 := by push_cast at hz_w; linear_combination hz_w
        omega
      · have hz'2 : 2 ≤ zZ' := by omega
        have hw_gt : (U : ℤ) * zZ' < w := by
          have : ((U : ℤ) * zZ') ^ 2 < w ^ 2 := by rw [hyZ] at hweq; nlinarith
          nlinarith
        have hzz' : (z : ℤ) < zZ' := by
          rw [hz_w]; push_cast; nlinarith [show (1 : ℤ) ≤ (U : ℤ) by omega]
        omega
    set x' : ℕ := xZ'.toNat
    set z' : ℕ := zZ'.toNat
    have hx'Z : (x' : ℤ) = xZ' := Int.toNat_of_nonneg hxZ'_pos.le
    have hz'Z : (z' : ℤ) = zZ' := Int.toNat_of_nonneg hzZ'_pos.le
    have hx'1 : 1 ≤ x' := by omega
    have hz'1 : 1 ≤ z' := by omega
    have hz'lt : z' < z := by omega
    have heq' : x' ^ 2 + 2 = y * z' ^ 2 := by exact_mod_cast (hx'Z ▸ hz'Z ▸ heqZ')
    obtain ⟨k, hk⟩ := ih z' hz'lt x' hx'1 hz'1 heq'
    refine ⟨k + 1, ?_⟩
    have hη_sq : (⟨(U : ℤ), 1⟩ : Zsqrtd (y : ℤ)) ^ 2 =
        (⟨2, 0⟩ : Zsqrtd (y : ℤ)) * ⟨((U ^ 2 + 1 : ℕ) : ℤ), (U : ℤ)⟩ := by
      rw [pow_two]
      ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> push_cast [hyZ] <;> ring
    have hstep : (⟨(x : ℤ), (z : ℤ)⟩ : Zsqrtd (y : ℤ)) =
        ⟨((U ^ 2 + 1 : ℕ) : ℤ), (U : ℤ)⟩ * ⟨(x' : ℤ), (z' : ℤ)⟩ := by
      rw [hx'Z, hz'Z, hx_inv, hz_inv]
      ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
    have h2pow : (⟨(2 : ℤ) ^ (k + 1), 0⟩ : Zsqrtd (y : ℤ)) =
        (⟨2, 0⟩ : Zsqrtd (y : ℤ)) * ⟨(2 : ℤ) ^ k, 0⟩ := by
      rw [pow_succ']
      ext <;> simp only [Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring
    calc (⟨(2 : ℤ) ^ (k + 1), 0⟩ : Zsqrtd (y : ℤ)) * ⟨(x : ℤ), (z : ℤ)⟩
        = ((⟨2, 0⟩ : Zsqrtd (y : ℤ)) * ⟨((U ^ 2 + 1 : ℕ) : ℤ), (U : ℤ)⟩) *
            (⟨(2 : ℤ) ^ k, 0⟩ * ⟨(x' : ℤ), (z' : ℤ)⟩) := by
          rw [h2pow, hstep]; ring
      _ = (⟨(U : ℤ), 1⟩ : Zsqrtd (y : ℤ)) ^ 2 *
            (⟨(U : ℤ), 1⟩ : Zsqrtd (y : ℤ)) ^ (2 * k + 1) := by
          rw [← hη_sq, hk]
      _ = (⟨(U : ℤ), 1⟩ : Zsqrtd (y : ℤ)) ^ (2 * (k + 1) + 1) := by
          rw [← pow_add]; congr 1; omega

private lemma choose_le_two_mul_choose : ∀ k j : ℕ, k.choose j ≤ (2 * k).choose (2 * j)
  | 0, 0 => by simp
  | 0, j + 1 => by simp
  | k + 1, 0 => by simp
  | k + 1, j + 1 => by
    have ih1 := choose_le_two_mul_choose k j
    have ih2 := choose_le_two_mul_choose k (j + 1)
    rw [Nat.choose_succ_succ k j, show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      show 2 * (j + 1) = (2 * j + 1) + 1 by omega, Nat.choose_succ_succ,
      Nat.choose_succ_succ (2 * k) (2 * j), Nat.choose_succ_succ (2 * k) (2 * j + 1)]
    simp only [Nat.succ_eq_add_one, show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
    omega

private lemma choose_le_two_mul_add_one_choose (k j : ℕ) :
    k.choose j ≤ (2 * k + 1).choose (2 * j + 1) := by
  rw [Nat.choose_succ_succ]
  exact le_trans (choose_le_two_mul_choose k j) (Nat.le_add_right _ _)

private lemma lower_bound_of_zsqrtd_im_eq {U y z k : ℕ} (hy : y = U ^ 2 + 2)
    (hsum : 2 ^ k * z = ∑ j ∈ Finset.range (k + 1),
      (2 * k + 1).choose (2 * j + 1) * U ^ (2 * (k - j)) * y ^ j) :
    (U ^ 2 + 1) ^ k ≤ z := by
  have hbinom : (2 * (U ^ 2 + 1)) ^ k ≤ 2 ^ k * z := by
    rw [hsum, show 2 * (U ^ 2 + 1) = y + U ^ 2 by omega, add_pow]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [show (U ^ 2) ^ (k - j) = U ^ (2 * (k - j)) by rw [← pow_mul, mul_comm]]
    calc y ^ j * U ^ (2 * (k - j)) * k.choose j
        = k.choose j * U ^ (2 * (k - j)) * y ^ j := by ring
      _ ≤ (2 * k + 1).choose (2 * j + 1) * U ^ (2 * (k - j)) * y ^ j := by
          exact Nat.mul_le_mul_right _
            (Nat.mul_le_mul_right _ (choose_le_two_mul_add_one_choose k j))
  rw [mul_pow] at hbinom
  exact Nat.le_of_mul_le_mul_left hbinom (Nat.two_pow_pos k)

private lemma two_mul_add_one_lt_five_pow : ∀ {j : ℕ}, 1 ≤ j → 2 * j + 1 < 5 ^ j
  | 0, hj => absurd hj (by decide)
  | 1, _ => by decide
  | j + 2, _ => by
    have ih := two_mul_add_one_lt_five_pow (by omega : 1 ≤ j + 1)
    have h5 : 5 ≤ 5 ^ (j + 1) := Nat.le_self_pow (by omega) 5
    rw [pow_succ']; omega

private lemma two_mul_add_one_lt_three_pow : ∀ {j : ℕ}, 2 ≤ j → 2 * j + 1 < 3 ^ j
  | 0, hj => absurd hj (by decide)
  | 1, hj => absurd hj (by decide)
  | 2, _ => by decide
  | j + 3, _ => by
    have ih := two_mul_add_one_lt_three_pow (by omega : 2 ≤ j + 2)
    rw [pow_succ']; omega

private lemma three_mul_choose_three : ∀ m : ℕ, 3 * m.choose 3 = m * ((m - 1) * (m - 2) / 2)
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | n + 3 => by
    have h1 := Nat.add_one_mul_choose_eq (n + 2) 2
    have h2 := Nat.add_one_mul_choose_eq (n + 1) 1
    have h3 : (n + 1).choose 1 = n + 1 := Nat.choose_one_right _
    have hdiv : 2 ∣ (n + 2) * (n + 1) := by
      rcases Nat.even_or_odd (n + 1) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨(n + 2) * t, by rw [ht]; ring⟩
      · exact ⟨(t + 1) * (n + 1), by rw [show n + 2 = 2 * (t + 1) by omega]; ring⟩
    have heq2 : 2 * ((n + 2) * (n + 1) / 2) = (n + 2) * (n + 1) := Nat.mul_div_cancel' hdiv
    rw [show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega]
    rw [show n + 2 + 1 = n + 3 by omega, show (2 : ℕ) + 1 = 3 by rfl] at h1
    rw [show n + 1 + 1 = n + 2 by omega, show (1 : ℕ) + 1 = 2 by rfl, h3] at h2
    have hmul : 2 * (3 * (n + 3).choose 3) = 2 * ((n + 3) * ((n + 2) * (n + 1) / 2)) := by
      calc 2 * (3 * (n + 3).choose 3)
          = 2 * ((n + 3).choose 3 * 3) := by ring
        _ = 2 * ((n + 3) * (n + 2).choose 2) := by rw [← h1]
        _ = (n + 3) * ((n + 2).choose 2 * 2) := by ring
        _ = (n + 3) * ((n + 2) * (n + 1)) := by rw [← h2]
        _ = (n + 3) * (2 * ((n + 2) * (n + 1) / 2)) := congrArg ((n + 3) * ·) heq2.symm
        _ = 2 * ((n + 3) * ((n + 2) * (n + 1) / 2)) := by ring
    omega

private lemma prime_ge_five_factorization_le {U y z k q : ℕ} (hy : y = U ^ 2 + 2)
    (hsum : 2 ^ k * z = ∑ j ∈ Finset.range (k + 1),
      (2 * k + 1).choose (2 * j + 1) * U ^ (2 * (k - j)) * y ^ j)
    (hq : q.Prime) (hq5 : 5 ≤ q) (hqy : q ∣ y) :
    z.factorization q ≤ (2 * k + 1).factorization q := by
  set m : ℕ := 2 * k + 1
  set r : ℕ := m.factorization q
  by_contra! hlt
  have hq_ndvd_2 : ¬ q ∣ 2 := fun hd ↦ by
    have := ((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hq.ne_one
    omega
  have hq_ndvd_U : ¬ q ∣ U := fun hqU ↦ by
    have hqU2 : q ∣ U ^ 2 := dvd_trans hqU (by rw [sq]; exact dvd_mul_right U U)
    rw [hy] at hqy
    exact hq_ndvd_2 ((Nat.dvd_add_right hqU2).mp hqy)
  have hz_pos : z ≠ 0 := by
    intro hz0; rw [hz0, mul_zero] at hsum
    have hU0 : 0 < U := Nat.pos_of_ne_zero fun h0 ↦
      hq_ndvd_2 (by rw [hy, h0] at hqy; norm_num at hqy; exact hqy)
    have h0 : 0 < (2 * k + 1) * U ^ (2 * k) := by positivity
    have hle : (2 * k + 1).choose (2 * 0 + 1) * U ^ (2 * (k - 0)) * y ^ 0 ≤
        ∑ j ∈ Finset.range (k + 1),
          (2 * k + 1).choose (2 * j + 1) * U ^ (2 * (k - j)) * y ^ j :=
      Finset.single_le_sum
        (f := fun j ↦ (2 * k + 1).choose (2 * j + 1) * U ^ (2 * (k - j)) * y ^ j)
        (s := Finset.range (k + 1)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    simp only [mul_zero, zero_add, Nat.choose_one_right, Nat.sub_zero, pow_zero, mul_one] at hle
    rw [← hsum] at hle
    omega
  have hq_pow_z : q ^ (r + 1) ∣ z := (hq.pow_dvd_iff_le_factorization hz_pos).mpr hlt
  have hq_pow_lhs : q ^ (r + 1) ∣ 2 ^ k * z := dvd_mul_of_dvd_right hq_pow_z (2 ^ k)
  have hrange : Finset.range (k + 1) = insert 0 (Finset.Icc 1 k) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hsplit : 2 ^ k * z = m * U ^ (2 * k) + ∑ j ∈ Finset.Icc 1 k,
      m.choose (2 * j + 1) * U ^ (2 * (k - j)) * y ^ j := by
    rw [hsum, hrange, Finset.sum_insert (by simp)]
    simp only [mul_zero, zero_add, Nat.choose_one_right, Nat.sub_zero, pow_zero, mul_one]
  have hterm_dvd : ∀ j ∈ Finset.Icc 1 k,
      q ^ (r + 1) ∣ m.choose (2 * j + 1) * U ^ (2 * (k - j)) * y ^ j := fun j hj ↦ by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    set T := m.choose (2 * j + 1) * U ^ (2 * (k - j)) * y ^ j
    have hch_eq : (2 * j + 1) * m.choose (2 * j + 1) = m * (m - 1).choose (2 * j) := by
      have hch := Nat.add_one_mul_choose_eq (m - 1) (2 * j)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hch; linarith
    have hmul_T : (2 * j + 1) * T = m * (m - 1).choose (2 * j) * U ^ (2 * (k - j)) * y ^ j := by
      dsimp only [T]
      calc (2 * j + 1) * (m.choose (2 * j + 1) * U ^ (2 * (k - j)) * y ^ j)
          = ((2 * j + 1) * m.choose (2 * j + 1)) * (U ^ (2 * (k - j)) * y ^ j) := by ring
        _ = m * (m - 1).choose (2 * j) * U ^ (2 * (k - j)) * y ^ j := by rw [hch_eq]; ring
    have hqr_m : q ^ r ∣ m := Nat.ordProj_dvd m q
    have hqj_y : q ^ j ∣ y ^ j := pow_dvd_pow_of_dvd hqy j
    have hqrj_dvd : q ^ (r + j) ∣ (2 * j + 1) * T := by
      rw [hmul_T, pow_add]
      exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hqr_m _) _) hqj_y
    set t := (2 * j + 1).factorization q
    set c := (2 * j + 1) / q ^ t
    have htc : q ^ t * c = 2 * j + 1 := Nat.ordProj_mul_ordCompl_eq_self (2 * j + 1) q
    have ht_lt_j : t < j := by
      rw [← Nat.pow_lt_pow_iff_right hq.one_lt]
      calc q ^ t ≤ 2 * j + 1 := Nat.le_of_dvd (by omega) ⟨c, htc.symm⟩
        _ < 5 ^ j := two_mul_add_one_lt_five_pow hj1
        _ ≤ q ^ j := Nat.pow_le_pow_left hq5 j
    have hcT_dvd : q ^ (r + 1) ∣ c * T :=
      (mul_dvd_mul_iff_left (pow_pos hq.pos t).ne').mp (by
        rw [← mul_assoc, htc]
        exact dvd_trans (by rw [← pow_add]; exact Nat.pow_dvd_pow q (by omega)) hqrj_dvd)
    exact ((hq.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_ordCompl hq (by omega))).pow_left (r + 1)).dvd_of_dvd_mul_left hcT_dvd
  have hhead_dvd : q ^ (r + 1) ∣ m * U ^ (2 * k) := by
    rw [hsplit] at hq_pow_lhs; exact (Nat.dvd_add_left (Finset.dvd_sum hterm_dvd)).mp hq_pow_lhs
  have hr1_le : r + 1 ≤ m.factorization q :=
    (hq.pow_dvd_iff_le_factorization (by omega)).mp
      (((hq.coprime_iff_not_dvd.mpr hq_ndvd_U).pow_right (2 * k)).pow_left (r + 1)
        |>.dvd_of_dvd_mul_right hhead_dvd)
  omega

private lemma three_factorization_le_of_not_case_four {U y z k : ℕ} (hk : 1 ≤ k)
    (hy : y = U ^ 2 + 2) (h3y : 3 ∣ y)
    (hnot : ¬ (¬ 9 ∣ y ∧ (y / 3) % 3 = 2))
    (hsum : 2 ^ k * z = ∑ j ∈ Finset.range (k + 1),
      (2 * k + 1).choose (2 * j + 1) * U ^ (2 * (k - j)) * y ^ j) :
    z.factorization 3 ≤ (2 * k + 1).factorization 3 := by
  set m : ℕ := 2 * k + 1
  set r : ℕ := m.factorization 3
  by_contra! hlt
  have h3_prime : Nat.Prime 3 := by decide
  have h3_ndvd_U : ¬ 3 ∣ U := fun h3U ↦ by
    have h3U2 : 3 ∣ U ^ 2 := dvd_trans h3U (by rw [sq]; exact dvd_mul_right U U)
    rw [hy] at h3y
    have h32 : 3 ∣ 2 := (Nat.dvd_add_right h3U2).mp h3y
    omega
  have hz_pos : z ≠ 0 := by
    intro hz0; rw [hz0, mul_zero] at hsum
    have hU0 : 0 < U := Nat.pos_of_ne_zero fun h0 ↦ h3_ndvd_U (h0 ▸ dvd_zero 3)
    have h0 : 0 < m * U ^ (2 * k) := by dsimp [m]; positivity
    have hle : m.choose (2 * 0 + 1) * U ^ (2 * (k - 0)) * y ^ 0 ≤ ∑ j ∈ Finset.range (k + 1),
        m.choose (2 * j + 1) * U ^ (2 * (k - j)) * y ^ j :=
      Finset.single_le_sum
        (f := fun j ↦ m.choose (2 * j + 1) * U ^ (2 * (k - j)) * y ^ j)
        (s := Finset.range (k + 1)) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_range.mpr (by omega))
    simp only [mul_zero, zero_add, Nat.choose_one_right, Nat.sub_zero, pow_zero, mul_one] at hle
    rw [← hsum] at hle
    omega
  have h3_pow_lhs : 3 ^ (r + 1) ∣ 2 ^ k * z :=
    dvd_mul_of_dvd_right ((h3_prime.pow_dvd_iff_le_factorization hz_pos).mpr hlt) (2 ^ k)
  have hrange : Finset.range (k + 1) = insert 0 (insert 1 (Finset.Icc 2 k)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hsplit : 2 ^ k * z =
      (m * U ^ (2 * k) + m.choose 3 * U ^ (2 * (k - 1)) * y) +
        ∑ j ∈ Finset.Icc 2 k, m.choose (2 * j + 1) * U ^ (2 * (k - j)) * y ^ j := by
    rw [hsum, hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [mul_zero, zero_add, Nat.choose_one_right, Nat.sub_zero, pow_zero, mul_one,
      mul_one, pow_one, show 2 * 1 + 1 = 3 by decide]
    ring
  have htail_dvd : ∀ j ∈ Finset.Icc 2 k,
      3 ^ (r + 1) ∣ m.choose (2 * j + 1) * U ^ (2 * (k - j)) * y ^ j := fun j hj ↦ by
    have hj2 : 2 ≤ j := (Finset.mem_Icc.mp hj).1
    set T := m.choose (2 * j + 1) * U ^ (2 * (k - j)) * y ^ j
    have hch_eq : (2 * j + 1) * m.choose (2 * j + 1) = m * (m - 1).choose (2 * j) := by
      have hch := Nat.add_one_mul_choose_eq (m - 1) (2 * j)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ m)] at hch; linarith
    have hmul_T : (2 * j + 1) * T = m * (m - 1).choose (2 * j) * U ^ (2 * (k - j)) * y ^ j := by
      dsimp only [T]
      calc (2 * j + 1) * (m.choose (2 * j + 1) * U ^ (2 * (k - j)) * y ^ j)
          = ((2 * j + 1) * m.choose (2 * j + 1)) * (U ^ (2 * (k - j)) * y ^ j) := by ring
        _ = m * (m - 1).choose (2 * j) * U ^ (2 * (k - j)) * y ^ j := by rw [hch_eq]; ring
    have h3r_m : 3 ^ r ∣ m := Nat.ordProj_dvd m 3
    have h3j_y : 3 ^ j ∣ y ^ j := pow_dvd_pow_of_dvd h3y j
    have h3rj_dvd : 3 ^ (r + j) ∣ (2 * j + 1) * T := by
      rw [hmul_T, pow_add]
      exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3r_m _) _) h3j_y
    set t := (2 * j + 1).factorization 3
    set c := (2 * j + 1) / 3 ^ t
    have htc : 3 ^ t * c = 2 * j + 1 := Nat.ordProj_mul_ordCompl_eq_self (2 * j + 1) 3
    have ht_lt_j : t < j := by
      rw [← Nat.pow_lt_pow_iff_right (by decide : 1 < 3)]
      calc 3 ^ t ≤ 2 * j + 1 := Nat.le_of_dvd (by omega) ⟨c, htc.symm⟩
        _ < 3 ^ j := two_mul_add_one_lt_three_pow hj2
    have hcT_dvd : 3 ^ (r + 1) ∣ c * T :=
      (mul_dvd_mul_iff_left (pow_pos (by decide : 0 < 3) t).ne').mp (by
        rw [← mul_assoc, htc]
        exact dvd_trans (by rw [← pow_add]; exact Nat.pow_dvd_pow 3 (by omega)) h3rj_dvd)
    exact ((h3_prime.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_ordCompl h3_prime (by omega))).pow_left (r + 1)).dvd_of_dvd_mul_left hcT_dvd
  have hhead_dvd : 3 ^ (r + 1) ∣ m * U ^ (2 * k) + m.choose 3 * U ^ (2 * (k - 1)) * y := by
    rw [hsplit] at h3_pow_lhs; exact (Nat.dvd_add_left (Finset.dvd_sum htail_dvd)).mp h3_pow_lhs
  by_cases h9 : 9 ∣ y
  · have h3_t1 : 3 ^ (r + 1) ∣ m.choose 3 * U ^ (2 * (k - 1)) * y := by
      have hmul3 : 3 * (m.choose 3 * y) = m * ((m - 1) * (m - 2) / 2) * y := by
        rw [← mul_assoc, three_mul_choose_three]
      have h3r2 : 3 ^ (r + 2) ∣ 3 * (m.choose 3 * y) := by
        rw [hmul3, show r + 2 = r + 2 by rfl, pow_add]
        exact mul_dvd_mul (dvd_mul_of_dvd_left (Nat.ordProj_dvd m 3) _) (by simpa using h9)
      have h3r1 : 3 ^ (r + 1) ∣ m.choose 3 * y :=
        (mul_dvd_mul_iff_left (by decide : 3 ≠ 0)).mp (by
          rw [show r + 2 = 1 + (r + 1) by omega, pow_add, pow_one] at h3r2; exact h3r2)
      rw [mul_right_comm]
      exact dvd_mul_of_dvd_left h3r1 (U ^ (2 * (k - 1)))
    have h0_dvd : 3 ^ (r + 1) ∣ m * U ^ (2 * k) := (Nat.dvd_add_left h3_t1).mp hhead_dvd
    have hr1_le : r + 1 ≤ m.factorization 3 :=
      (h3_prime.pow_dvd_iff_le_factorization (by omega)).mp
        (((h3_prime.coprime_iff_not_dvd.mpr h3_ndvd_U).pow_right (2 * k)).pow_left (r + 1)
          |>.dvd_of_dvd_mul_right h0_dvd)
    omega
  · set Y₀ : ℕ := y / 3
    have hy3_eq : y = 3 * Y₀ := (Nat.mul_div_cancel' h3y).symm
    have hY0_mod : Y₀ % 3 = 1 := by
      have hY0_ne0 : Y₀ % 3 ≠ 0 := fun h0 ↦ h9 ⟨Y₀ / 3, by omega⟩
      have hY0_ne2 : Y₀ % 3 ≠ 2 := fun h2 ↦ hnot ⟨h9, h2⟩
      have := Nat.mod_lt Y₀ (by decide : 0 < 3)
      omega
    have hhead_fac : m * U ^ (2 * k) + m.choose 3 * U ^ (2 * (k - 1)) * y =
        m * U ^ (2 * (k - 1)) * (U ^ 2 + ((m - 1) * (m - 2) / 2) * Y₀) := by
      have hk1 : 2 * k = 2 * (k - 1) + 2 := by omega
      rw [hy3_eq, show m.choose 3 * U ^ (2 * (k - 1)) * (3 * Y₀) =
        (3 * m.choose 3) * U ^ (2 * (k - 1)) * Y₀ by ring, three_mul_choose_three, hk1, pow_add]
      ring
    rw [hhead_fac] at hhead_dvd
    have hcop_U : Nat.Coprime (3 ^ (r + 1)) (U ^ (2 * (k - 1))) :=
      (h3_prime.coprime_iff_not_dvd.mpr h3_ndvd_U).pow_right (2 * (k - 1)) |>.pow_left (r + 1)
    have hhead2 : 3 ^ (r + 1) ∣ m * (U ^ 2 + ((m - 1) * (m - 2) / 2) * Y₀) := by
      have h1 : 3 ^ (r + 1) ∣ U ^ (2 * (k - 1)) * (m * (U ^ 2 + ((m - 1) * (m - 2) / 2) * Y₀)) := by
        convert hhead_dvd using 1; ring
      exact hcop_U.dvd_of_dvd_mul_left h1
    have h3_factor : 3 ∣ U ^ 2 + ((m - 1) * (m - 2) / 2) * Y₀ := by
      by_contra h3_nf
      have hcop_f : Nat.Coprime (3 ^ (r + 1)) (U ^ 2 + ((m - 1) * (m - 2) / 2) * Y₀) :=
        (h3_prime.coprime_iff_not_dvd.mpr h3_nf).pow_left (r + 1)
      have hm_dvd : 3 ^ (r + 1) ∣ m := hcop_f.dvd_of_dvd_mul_right hhead2
      have hr1_le : r + 1 ≤ m.factorization 3 :=
        (h3_prime.pow_dvd_iff_le_factorization (by omega)).mp hm_dvd
      omega
    have hU2_mod : U ^ 2 % 3 = 1 := by
      have hU_ne0 : U % 3 ≠ 0 := fun h0 ↦ h3_ndvd_U (Nat.dvd_of_mod_eq_zero h0)
      rw [Nat.pow_mod]; have := Nat.mod_lt U (by decide : 0 < 3)
      interval_cases (U % 3) <;> simp at hU_ne0 ⊢
    have hmod_sum : (U ^ 2 + ((m - 1) * (m - 2) / 2) * Y₀) % 3 = 0 :=
      Nat.mod_eq_zero_of_dvd h3_factor
    have hm_sub_even : 2 ∣ (m - 1) * (m - 2) :=
      ⟨k * (m - 2), by rw [show m - 1 = 2 * k by dsimp [m]]; ring⟩
    have hm_lt : m % 3 < 3 := Nat.mod_lt m (by decide)
    rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with hm0 | hm1 | hm2
    · have hmod_q : (m - 1) * (m - 2) / 2 % 3 = 1 := by
        have hm3 : m ≥ 3 := by omega
        have heq := Nat.mul_div_cancel' hm_sub_even
        have hm_sub : (m - 1) * (m - 2) % 3 = 2 := by
          rw [Nat.mul_mod, show (m - 1) % 3 = 2 by omega, show (m - 2) % 3 = 1 by omega]
        have heq_mod := congrArg (· % 3) heq
        rw [Nat.mul_mod, hm_sub] at heq_mod
        have := Nat.mod_lt ((m - 1) * (m - 2) / 2) (by decide : 0 < 3)
        interval_cases ((m - 1) * (m - 2) / 2 % 3) <;> simp at heq_mod ⊢
      rw [Nat.add_mod, hU2_mod, Nat.mul_mod, hmod_q, hY0_mod] at hmod_sum
      omega
    · have h3_half : 3 ∣ (m - 1) * (m - 2) / 2 := by
        have h3_m1 : 3 ∣ m - 1 := Nat.dvd_of_mod_eq_zero (by omega)
        have h3_prod : 3 ∣ 2 * ((m - 1) * (m - 2) / 2) := by
          rw [Nat.mul_div_cancel' hm_sub_even]; exact dvd_mul_of_dvd_left h3_m1 _
        exact (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3_prod
      rw [Nat.add_mod, hU2_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd h3_half] at hmod_sum
      omega
    · have h3_half : 3 ∣ (m - 1) * (m - 2) / 2 := by
        have h3_m2 : 3 ∣ m - 2 := Nat.dvd_of_mod_eq_zero (by omega)
        have h3_prod : 3 ∣ 2 * ((m - 1) * (m - 2) / 2) := by
          rw [Nat.mul_div_cancel' hm_sub_even]; exact dvd_mul_of_dvd_right h3_m2 _
        exact (by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left h3_prod
      rw [Nat.add_mod, hU2_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd h3_half] at hmod_sum
      omega

private lemma two_mul_add_one_lt_two_pow : ∀ {k : ℕ}, 3 ≤ k → 2 * k + 1 < 2 ^ k
  | 0, hk => absurd hk (by decide)
  | 1, hk => absurd hk (by decide)
  | 2, hk => absurd hk (by decide)
  | 3, _ => by decide
  | k + 4, _ => by
    have ih := two_mul_add_one_lt_two_pow (by omega : 3 ≤ k + 3)
    rw [pow_succ']; omega

private lemma four_mul_add_two_lt_five_pow : ∀ {e : ℕ}, 2 ≤ e → 4 * e + 2 < 5 ^ e
  | 0, he => absurd he (by decide)
  | 1, he => absurd he (by decide)
  | 2, _ => by decide
  | e + 3, _ => by
    have ih := four_mul_add_two_lt_five_pow (by omega : 2 ≤ e + 2)
    rw [pow_succ']; omega

end BaseCaseDescent

namespace Nat

/-- **Cohn's $x^2 + 2 = y^p$ impossibility theorem** ($a = 0$): for every prime $p \ge 5$,
odd $x \in \mathbb{N}$, and $y \in \mathbb{N}$, one has $x^2 + 2 \ne y^p$. -/
theorem sq_add_two_ne_pow_of_five_le {p x y : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hx : Odd x) :
    x ^ 2 + 2 ≠ y ^ p := by
  intro heq
  have hp_odd : Odd p := hp.eq_two_or_odd'.resolve_left (by omega)
  obtain ⟨u, _, _, hu_odd, _, huv_norm, _⟩ :=
    negTwo_odd_shift_pow_eq (a := 0) hp_odd hx (by simpa using heq)
  set U : ℕ := u.natAbs
  have hU_odd : Odd U := Int.natAbs_odd.mpr hu_odd
  have hU1 : 1 ≤ U := hU_odd.pos
  set y₀ : ℕ := U ^ 2 + 2
  have hy_eq : y = y₀ := by
    exact_mod_cast (show (y : ℤ) = (y₀ : ℤ) by
      dsimp only [y₀, U]; push_cast; rw [sq_abs]; norm_num at huv_norm; linarith [huv_norm])
  subst hy_eq
  set e : ℕ := (p - 1) / 2
  have he2 : 2 ≤ e := by dsimp [e]; omega
  have hpe : 2 * e + 1 = p := by rcases hp_odd with ⟨t, ht⟩; dsimp [e]; omega
  set z : ℕ := y₀ ^ e
  have hy₀_ge3 : 3 ≤ y₀ := by dsimp [y₀]; nlinarith
  have hz9 : 9 ≤ z :=
    calc 9 = 3 ^ 2 := by decide
      _ ≤ y₀ ^ 2 := Nat.pow_le_pow_left hy₀_ge3 2
      _ ≤ y₀ ^ e := Nat.pow_le_pow_right (by omega) he2
  have hx1 : 1 ≤ x := hx.pos
  have heq_z : x ^ 2 + 2 = y₀ * z ^ 2 := by
    rw [heq]; dsimp only [z]
    rw [← pow_mul, mul_comm e 2, ← pow_succ', Nat.succ_eq_add_one, hpe]
  obtain ⟨k, hk⟩ := zsqrtd_norm_neg_two_descent hU1 z x hx1 (by omega) heq_z
  have him := congrArg Zsqrtd.im hk
  rw [Zsqrtd.im_mul, zsqrtd_u_one_pow_odd_im] at him
  dsimp only at him
  simp only [zero_mul, add_zero] at him
  have hz_sum : 2 ^ k * z = ∑ j ∈ Finset.range (k + 1),
      (2 * k + 1).choose (2 * j + 1) * U ^ (2 * (k - j)) * y₀ ^ j := by
    exact_mod_cast (by
      simpa only [Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using him :
        ((2 ^ k * z : ℕ) : ℤ) =
          ∑ j ∈ Finset.range (k + 1),
            ((2 * k + 1).choose (2 * j + 1) : ℤ) * (U : ℤ) ^ (2 * (k - j)) * (y₀ : ℤ) ^ j)
  have hk1 : 1 ≤ k := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp at hz_sum; omega
    · omega
  have hz_lo : (U ^ 2 + 1) ^ k ≤ z := lower_bound_of_zsqrtd_im_eq rfl hz_sum
  have hy₀_odd : Odd y₀ := by
    rcases hU_odd with ⟨q, hq⟩
    exact ⟨2 * q ^ 2 + 2 * q + 1, by dsimp only [y₀]; rw [hq]; ring⟩
  by_cases hcase4 : 3 ∣ y₀ ∧ ¬ 9 ∣ y₀ ∧ (y₀ / 3) % 3 = 2
  · obtain ⟨h3y, _, hY0_mod⟩ := hcase4
    set Y₀ : ℕ := y₀ / 3
    have hy3_eq : y₀ = 3 * Y₀ := (Nat.mul_div_cancel' h3y).symm
    have hY0_odd : Odd Y₀ := by
      rw [hy3_eq] at hy₀_odd
      rw [← Nat.not_even_iff_odd]; intro hYev
      exact (Nat.not_even_iff_odd.mpr hy₀_odd) (hYev.mul_left 3)
    have hY0_ge5 : 5 ≤ Y₀ := by
      rcases hY0_odd with ⟨t, ht⟩; omega
    have hY0e_dvd : Y₀ ^ e ∣ 2 * k + 1 := by
      rw [← Nat.factorization_prime_le_iff_dvd (pow_pos (by omega) e).ne' (by omega)]
      intro q hq
      by_cases hq_dvd : q ∣ Y₀ ^ e
      · have hqY0 : q ∣ Y₀ := hq.dvd_of_dvd_pow hq_dvd
        have hqy : q ∣ y₀ := dvd_trans hqY0 ⟨3, by rw [hy3_eq]; ring⟩
        have hq_ne2 : q ≠ 2 := fun h2 ↦
          (Nat.not_even_iff_odd.mpr hy₀_odd) (even_iff_two_dvd.mpr (h2 ▸ hqy))
        have hq_ne3 : q ≠ 3 := fun h3 ↦ by
          have : Y₀ % 3 = 0 := Nat.mod_eq_zero_of_dvd (h3 ▸ hqY0)
          omega
        have hq5 : 5 ≤ q := by
          have hq2 := hq.two_le; by_contra! hq_lt
          interval_cases q <;>
            first | exact hq_ne2 rfl | exact hq_ne3 rfl | exact absurd hq (by decide)
        calc (Y₀ ^ e).factorization q ≤ z.factorization q :=
              (Nat.factorization_le_iff_dvd (pow_pos (by omega) e).ne'
                (by omega)).mpr (pow_dvd_pow_of_dvd ⟨3, by rw [hy3_eq]; ring⟩ e) q
          _ ≤ (2 * k + 1).factorization q :=
              prime_ge_five_factorization_le rfl hz_sum hq hq5 hqy
      · rw [Nat.factorization_eq_zero_of_not_dvd hq_dvd]; exact Nat.zero_le _
    have h5e_le : 5 ^ e ≤ 2 * k + 1 :=
      calc 5 ^ e ≤ Y₀ ^ e := Nat.pow_le_pow_left hY0_ge5 e
        _ ≤ 2 * k + 1 := Nat.le_of_dvd (by omega) hY0e_dvd
    have h2e_lt_k : 2 * e < k := by
      have := four_mul_add_two_lt_five_pow he2; omega
    have h3Y0_lt : 3 * Y₀ < (3 * Y₀ - 1) ^ 2 := by
      zify [show 1 ≤ 3 * Y₀ by omega]; nlinarith
    have hz_lt : z < (3 * Y₀ - 1) ^ k :=
      calc z = (3 * Y₀) ^ e := by dsimp only [z]; rw [hy3_eq]
        _ < ((3 * Y₀ - 1) ^ 2) ^ e := Nat.pow_lt_pow_left h3Y0_lt (by omega)
        _ = (3 * Y₀ - 1) ^ (2 * e) := by rw [← pow_mul]
        _ ≤ (3 * Y₀ - 1) ^ k := Nat.pow_le_pow_right (by omega) h2e_lt_k.le
    have hU2_eq : U ^ 2 + 1 = 3 * Y₀ - 1 := by omega
    rw [hU2_eq] at hz_lo
    omega
  · have hz_dvd : z ∣ 2 * k + 1 := by
      rw [← Nat.factorization_prime_le_iff_dvd (by omega) (by omega)]
      intro q hq
      by_cases hqz : q ∣ z
      · have hqy : q ∣ y₀ := hq.dvd_of_dvd_pow (hqz : q ∣ y₀ ^ e)
        have hq_ne2 : q ≠ 2 := fun h2 ↦
          (Nat.not_even_iff_odd.mpr hy₀_odd) (even_iff_two_dvd.mpr (h2 ▸ hqy))
        rcases eq_or_ne q 3 with rfl | hq_ne3
        · exact three_factorization_le_of_not_case_four hk1 rfl hqy
            (fun h ↦ hcase4 ⟨hqy, h⟩) hz_sum
        · have hq5 : 5 ≤ q := by
            have hq2 := hq.two_le; by_contra! hq_lt
            interval_cases q <;>
              first | exact hq_ne2 rfl | exact hq_ne3 rfl | exact absurd hq (by decide)
          exact prime_ge_five_factorization_le rfl hz_sum hq hq5 hqy
      · rw [Nat.factorization_eq_zero_of_not_dvd hqz]; exact Nat.zero_le _
    have hz_le : z ≤ 2 * k + 1 := Nat.le_of_dvd (by omega) hz_dvd
    have hk4 : 4 ≤ k := by by_contra! hlt; interval_cases k <;> omega
    have h2k_le : 2 ^ k ≤ (U ^ 2 + 1) ^ k := Nat.pow_le_pow_left (by nlinarith) k
    have h2k_gt := two_mul_add_one_lt_two_pow (by omega : 3 ≤ k)
    omega

/-- **Complete prime-exponent impossibility for odd $2$-power Lebesgue–Nagell equations**:
for every prime $p \ge 5$, odd $x \in \mathbb{N}$, and $a, y \in \mathbb{N}$,
$x^2 + 2^{2 a + 1} \ne y^p$. -/
theorem sq_add_two_pow_odd_ne_pow_of_five_le {p x a y : ℕ} (hp : p.Prime)
    (hp5 : 5 ≤ p) (hx : Odd x) :
    x ^ 2 + 2 ^ (2 * a + 1) ≠ y ^ p := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact sq_add_two_ne_pow_of_five_le hp hp5 (by simpa using hx)
  · exact sq_add_two_pow_odd_ne_pow_of_one_le_of_five_le hp hp5 hx (by omega)

/-! ### 3. Complete $n \ge 3$ Classifications and Sharpness Witnesses -/

private lemma pow_sub_one_eq_two_pow_cases {y m r : ℕ} (hy : 2 ≤ y) (hm : 2 ≤ m) (hr : 1 ≤ r)
    (h : y ^ m - 1 = 2 ^ r) : y = 3 ∧ m = 2 ∧ r = 3 := by
  have hym1 : 1 ≤ y ^ m := Nat.one_le_pow m y (by omega)
  have hpow_eq : y ^ m = 2 ^ r + 1 := by omega
  have hy_odd : Odd y := by
    rw [← Nat.not_even_iff_odd]; intro hy_ev
    have h2y : 2 ∣ y ^ m := (even_iff_two_dvd.mp hy_ev).pow (by omega)
    have h2r : 2 ∣ 2 ^ r := dvd_pow_self 2 (by omega)
    have : 2 ∣ 1 := (Nat.dvd_add_right h2r).mp (hpow_eq ▸ h2y)
    omega
  rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hm_odd
  · have hyk_ge1 : 1 ≤ y ^ k := Nat.one_le_pow k y (by omega)
    have hfac' : (y ^ k - 1) * (y ^ k + 1) = 2 ^ r := by
      zify [hyk_ge1]
      have h2 : (y : ℤ) ^ (k + k) = 2 ^ r + 1 := by exact_mod_cast hpow_eq
      rw [pow_add] at h2; ring_nf at h2 ⊢; linarith
    obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨y ^ k + 1, hfac'.symm⟩
    obtain ⟨v, _, hv⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp ⟨y ^ k - 1, by rw [mul_comm, hfac']⟩
    have hu1 : u = 1 := by
      rcases u with _ | _ | u'
      · exfalso; rcases hy_odd.pow (n := k) with ⟨t, ht⟩; omega
      · rfl
      · exfalso
        have hv2 : 2 ≤ v := by
          have hlt_uv : 2 ^ (u' + 2) < 2 ^ v := by rw [← hu, ← hv]; omega
          have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt_uv
          omega
        have hsub : (y ^ k + 1) - (y ^ k - 1) = 2 := by omega
        have h4_2 : 4 ∣ 2 := hsub ▸ Nat.dvd_sub
          (hv ▸ (show 2 ^ 2 ∣ 2 ^ v from Nat.pow_dvd_pow 2 hv2))
          (hu ▸ (show 2 ^ 2 ∣ 2 ^ (u' + 2) from Nat.pow_dvd_pow 2 (by omega)))
        omega
    subst hu1
    have hyk3 : y ^ k = 3 := by omega
    have hk1 : k = 1 := by
      by_contra hk_ne
      have hk2 : 2 ≤ k := by omega
      have : 4 ≤ y ^ k := le_trans (by norm_num : 4 ≤ 2 ^ 2)
        (le_trans (Nat.pow_le_pow_left hy 2) (Nat.pow_le_pow_right (by omega) hk2))
      omega
    subst hk1
    have hv2 : v = 2 := Nat.pow_right_injective (by decide : 2 ≤ 2) (by omega : 2 ^ v = 2 ^ 2)
    subst hv2
    have hbr : r = 3 := Nat.pow_right_injective (by decide : 2 ≤ 2)
      (by rw [← hfac', hu, hv]; norm_num : 2 ^ r = 2 ^ 3)
    exact ⟨by simpa using hyk3, by omega, hbr⟩
  · exfalso
    have hgeom : (y - 1) * ∑ j ∈ Finset.range m, y ^ j = 2 ^ r := by
      have h1 : (∑ j ∈ Finset.range m, y ^ j) * (y - 1) = y ^ m - 1 := by
        zify [show 1 ≤ y by omega, hym1]
        exact geom_sum_mul (y : ℤ) m
      rw [mul_comm, h1, h]
    obtain ⟨s, _, hs⟩ :=
      (Nat.dvd_prime_pow Nat.prime_two).mp ⟨y - 1, by rw [mul_comm, hgeom]⟩
    have hsum_odd : Odd (∑ j ∈ Finset.range m, y ^ j) := by
      have hmod : (∑ j ∈ Finset.range m, y ^ j) % 2 = m % 2 := by
        rw [Finset.sum_nat_mod]
        have h1 : ∀ j ∈ Finset.range m, y ^ j % 2 = 1 := fun j _ ↦
          Nat.odd_iff.mp (hy_odd.pow (n := j))
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      rw [Nat.odd_iff, hmod, ← Nat.odd_iff]; exact hm_odd
    have hs0 : s = 0 := by
      rcases s with _ | s'
      · rfl
      · exfalso; rw [pow_succ'] at hs; rcases hsum_odd with ⟨t, ht⟩; omega
    subst hs0
    have hge3 : 3 ≤ ∑ j ∈ Finset.range m, y ^ j := by
      have h01 : ({0, 1} : Finset ℕ) ⊆ Finset.range m := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rw [Finset.mem_range]; omega
      calc 3 ≤ y ^ 0 + y ^ 1 := by simp only [pow_zero, pow_one]; omega
        _ = ∑ j ∈ ({0, 1} : Finset ℕ), y ^ j := by simp
        _ ≤ ∑ j ∈ Finset.range m, y ^ j := Finset.sum_le_sum_of_subset h01
    omega

private lemma odd_shift_pow_two_mul_cases {x a y m : ℕ} (hx : Odd x) (hm : 2 ≤ m)
    (h : x ^ 2 + 2 ^ (2 * a + 1) = y ^ (2 * m)) :
    x = 7 ∧ a = 2 ∧ y = 3 ∧ m = 2 := by
  have hx1 : 1 ≤ x := hx.pos
  obtain ⟨hy_odd_z, _⟩ := odd_and_coprime_of_sq_add_two_pow_eq_pow hx (by omega) (by omega) h
  have hym_odd : Odd (y ^ m) := (Int.natAbs_odd.mpr hy_odd_z).pow
  rw [mul_comm 2 m, pow_mul] at h
  have hlt : x < y ^ m := by
    by_contra! hle; have := Nat.pow_le_pow_left hle 2
    have : 1 ≤ 2 ^ (2 * a + 1) := Nat.one_le_two_pow; omega
  have hfac : (y ^ m - x) * (y ^ m + x) = 2 ^ (2 * a + 1) := by
    zify [hlt.le]
    linear_combination -((by exact_mod_cast h : (x : ℤ) ^ 2 + 2 ^ (2 * a + 1) = (y ^ m : ℤ) ^ 2))
  obtain ⟨u, _, hu_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp ⟨y ^ m + x, hfac.symm⟩
  obtain ⟨v, _, hv_eq⟩ :=
    (Nat.dvd_prime_pow Nat.prime_two).mp ⟨y ^ m - x, by rw [mul_comm, hfac]⟩
  have hu1 : u = 1 := by
    rcases eq_or_ne u 0 with rfl | hu0
    · exfalso; rcases hx with ⟨qx, hqx⟩; rcases hym_odd with ⟨qy, hqy⟩; omega
    · by_contra hu_ne1
      have hu2 : 2 ≤ u := by omega
      have hv2 : 2 ≤ v := by
        have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega : 2 ^ u < 2 ^ v)
        omega
      have h4_2x : 4 ∣ 2 * x := (show (y ^ m + x) - (y ^ m - x) = 2 * x by omega) ▸
        Nat.dvd_sub (hv_eq ▸ Nat.pow_dvd_pow 2 hv2) (hu_eq ▸ Nat.pow_dvd_pow 2 hu2)
      rcases h4_2x with ⟨q, hq⟩; rcases hx with ⟨r, hr⟩; omega
  subst hu1
  have huv_eq : 1 + v = 2 * a + 1 := Nat.pow_right_injective (by decide : 2 ≤ 2)
    (show 2 ^ (1 + v) = 2 ^ (2 * a + 1) by rw [pow_add, ← hu_eq, ← hv_eq, hfac])
  have hv2 : 2 ≤ v := by by_contra! hv1; interval_cases v <;> omega
  have hym_sub : y ^ m - 1 = 2 ^ (v - 1) := by
    have h2v : 2 ^ v = 2 * 2 ^ (v - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ v), pow_succ']
    omega
  have hy2 : 2 ≤ y := by
    rcases y with _ | _ | y'
    · rw [zero_pow (by omega)] at hu_eq; omega
    · simp at hu_eq; omega
    · omega
  obtain ⟨rfl, rfl, hv_val⟩ := pow_sub_one_eq_two_pow_cases hy2 hm (by omega) hym_sub
  exact ⟨by omega, by omega, rfl, rfl⟩

private lemma odd_shift_pow_three_cases {x a y : ℕ} (hx : Odd x)
    (h : x ^ 2 + 2 ^ (2 * a + 1) = y ^ 3) :
    x = 5 ∧ a = 0 ∧ y = 3 := by
  obtain ⟨u, ε, hε, hu_odd, _, huv_norm, hsum⟩ :=
    negTwo_odd_shift_pow_eq (by decide : Odd 3) hx h
  have hsum' : 3 * u ^ 2 - 2 * (2 : ℤ) ^ (2 * a) = ε := by
    have hr : Finset.range (3 / 2 + 1) = {0, 1} := by decide
    rw [hr, Finset.sum_pair (by decide)] at hsum
    simp only [show 3 / 2 = 1 by decide] at hsum
    norm_num at hsum
    linarith
  have hsum'' : 3 * u ^ 2 - (2 : ℤ) ^ (2 * a + 1) = ε := by
    rw [← hsum', show (2 : ℤ) ^ (2 * a + 1) = 2 * (2 : ℤ) ^ (2 * a) by
      rw [pow_add, pow_one, mul_comm]]
  rcases eq_or_ne a 0 with rfl | ha0
  · rcases hε with rfl | rfl
    · have hu2 : u ^ 2 = 1 := by norm_num at hsum'; linarith
      have hy3 : y = 3 := by
        exact_mod_cast (show (y : ℤ) = 3 by rw [← huv_norm, hu2]; norm_num)
      subst hy3
      exact ⟨Nat.pow_left_injective (by decide : 2 ≠ 0) (by omega : x ^ 2 = 5 ^ 2), rfl, rfl⟩
    · exfalso; norm_num at hsum'; omega
  · exfalso
    have h8_pow : (8 : ℤ) ∣ (2 : ℤ) ^ (2 * a + 1) :=
      dvd_trans (by norm_num : (8 : ℤ) ∣ 2 ^ 3) (pow_dvd_pow (2 : ℤ) (by omega))
    obtain ⟨q1, hq1⟩ := h8_pow
    obtain ⟨q2, hq2⟩ := Int.eight_dvd_sq_sub_one_of_odd hu_odd
    rcases hε with rfl | rfl <;> omega

private lemma eq_and_eq_one_of_pow_eq_three {y q : ℕ} (h : y ^ q = 3) :
    y = 3 ∧ q = 1 := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp at h
  · rcases eq_or_ne q 1 with rfl | hq1
    · exact ⟨by simpa using h, rfl⟩
    · exfalso
      rcases y with _ | _ | y'
      · rw [zero_pow hq0] at h; omega
      · simp at h
      · have hy3 : y' + 2 = 3 :=
          (Nat.prime_three.eq_one_or_self_of_dvd (y' + 2) (h ▸ dvd_pow_self _ hq0)).resolve_left
            (by omega)
        have hlt : (y' + 2) ^ 1 < (y' + 2) ^ q := Nat.pow_lt_pow_right (by omega) (by omega)
        rw [pow_one, h, hy3] at hlt; omega

/-- Complete iff classification of odd-shift $2$-power Lebesgue–Nagell equations
$x^2 + 2^{2 a + 1} = y^n$ over $\mathbb{N}$ for odd $x$ and $3 \le n$, proved under standard Lean
axioms. -/
theorem sq_add_two_pow_odd_eq_pow_iff {x a y n : ℕ} (hx : Odd x) (hn : 3 ≤ n) :
    x ^ 2 + 2 ^ (2 * a + 1) = y ^ n ↔
      (x = 5 ∧ a = 0 ∧ y = 3 ∧ n = 3) ∨ (x = 7 ∧ a = 2 ∧ y = 3 ∧ n = 4) := by
  refine ⟨fun h ↦ ?_, by rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> norm_num⟩
  by_cases h2 : 2 ∣ n
  · obtain ⟨m, rfl⟩ := h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := odd_shift_pow_two_mul_cases hx (by omega) h
    exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
  · by_cases h3 : 3 ∣ n
    · obtain ⟨q, rfl⟩ := h3
      rw [mul_comm 3 q, _root_.pow_mul y q 3] at h
      obtain ⟨rfl, rfl, hyq⟩ := odd_shift_pow_three_cases hx h
      obtain ⟨rfl, rfl⟩ := eq_and_eq_one_of_pow_eq_three hyq
      exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hp_ne2 : p ≠ 2 := fun hp2 ↦ h2 (hp2 ▸ hp_dvd)
      have hp_ne3 : p ≠ 3 := fun hp3 ↦ h3 (hp3 ▸ hp_dvd)
      have hp5 : 5 ≤ p := by
        have hp2 := hp.two_le; by_contra! hlt
        interval_cases p; exacts [hp_ne2 rfl, hp_ne3 rfl, absurd hp (by decide)]
      obtain ⟨q, hnq⟩ := hp_dvd
      rw [hnq, mul_comm p q, _root_.pow_mul y q p] at h
      exact absurd h (sq_add_two_pow_odd_ne_pow_of_five_le hp hp5 hx)

/-- Sharpness witness for `5 ≤ p` in `Nat.sq_add_two_pow_odd_ne_pow_of_five_le`: at $p = 3$,
$(x, a, y) = (5, 0, 3)$ satisfies $p$ prime, `Odd x`, and $5^2 + 2^1 = 3^3$. -/
theorem exists_sq_add_two_pow_odd_eq_pow_three_witness :
    ∃ p x a y : ℕ, p.Prime ∧ Odd x ∧ x ^ 2 + 2 ^ (2 * a + 1) = y ^ p :=
  ⟨3, 5, 0, 3, by decide, by decide, by decide⟩

/-- Sharpness witness for `Odd x` in `Nat.sq_add_two_pow_odd_ne_pow_of_five_le`: at $x = 88$
(even), $(p, a, y) = (5, 2, 6)$ satisfies $p$ prime, $5 \le p$, and $88^2 + 2^5 = 6^5$. -/
theorem exists_sq_add_two_pow_odd_eq_pow_even_x_witness :
    ∃ p x a y : ℕ, p.Prime ∧ 5 ≤ p ∧ 1 ≤ x ∧ x ^ 2 + 2 ^ (2 * a + 1) = y ^ p :=
  ⟨5, 88, 2, 6, by decide, by decide, by decide, by decide⟩

end Nat

namespace Int

/-- Complete iff classification of odd-shift $2$-power Lebesgue–Nagell equations
$x^2 + 2^{2 a + 1} = y^n$ over $\mathbb{Z}$ for odd $x$, $0 \le y$, and $3 \le n$, proved under
standard Lean axioms. -/
theorem sq_add_two_pow_odd_eq_pow_iff {x y : ℤ} {a n : ℕ} (hx : Odd x) (hy : 0 ≤ y) (hn : 3 ≤ n) :
    x ^ 2 + (2 : ℤ) ^ (2 * a + 1) = y ^ n ↔
      (|x| = 5 ∧ a = 0 ∧ y = 3 ∧ n = 3) ∨ (|x| = 7 ∧ a = 2 ∧ y = 3 ∧ n = 4) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hx_odd_nat : Odd x.natAbs := Int.natAbs_odd.mpr hx
    have hnat : x.natAbs ^ 2 + 2 ^ (2 * a + 1) = y.natAbs ^ n := by
      exact_mod_cast (show ((x.natAbs ^ 2 + 2 ^ (2 * a + 1) : ℕ) : ℤ) =
          ((y.natAbs ^ n : ℕ) : ℤ) by
        rw [Nat.cast_add, natAbs_sq_eq, Nat.cast_pow, Nat.cast_pow, Int.natAbs_of_nonneg hy]
        simpa using h)
    rcases (Nat.sq_add_two_pow_odd_eq_pow_iff hx_odd_nat hn).mp hnat with
      ⟨hx5, rfl, hy3, rfl⟩ | ⟨hx7, rfl, hy3, rfl⟩
    · exact Or.inl ⟨abs_eq_of_natAbs_eq hx5, rfl,
        by rw [← Int.natAbs_of_nonneg hy, hy3]; rfl, rfl⟩
    · exact Or.inr ⟨abs_eq_of_natAbs_eq hx7, rfl,
        by rw [← Int.natAbs_of_nonneg hy, hy3]; rfl, rfl⟩
  · rintro (⟨hx, rfl, rfl, rfl⟩ | ⟨hx, rfl, rfl, rfl⟩) <;> (rw [← sq_abs, hx]; norm_num)

end Int
