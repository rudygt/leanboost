module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Exponential Approximation of Almost-Multiplicative Exit-Time Survival Functions

This module develops quantitative exponential approximation bounds for calibrated survival
functions satisfying approximate sub- and super-multiplicativity inequalities with time lag and
multiplicative error, together with integrated survival (`meanSurvival`), layer-cake identities
for extended-nonnegative random variables, intermediate-value scale calibration, uniform rescaled
exponential exit-time and mean-ratio bounds for basin-sandwiched survival families, and benchmark
and sharpness witnesses under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.meanSurvival`, `ProbabilityTheory.meanSurvival_def`,
  `ProbabilityTheory.meanSurvival_apply`: integrated survival $\int_{[0,\infty)} G(t)\,dt$.
- `ProbabilityTheory.integrableOn_of_geometric_step_decay`,
  `ProbabilityTheory.setIntegral_Ici_le_of_geometric_step_decay`,
  `ProbabilityTheory.meanSurvival_le_of_geometric_step_decay`: Bochner integrability and
  explicit tail bounds on $[0,\infty)$ from geometric decay along an arithmetic grid.
- `ProbabilityTheory.antitoneOn_meas_real_ofReal_lt`,
  `ProbabilityTheory.integral_toReal_eq_setIntegral_Ici_tail`,
  `ProbabilityTheory.integral_toReal_eq_meanSurvival_tail`,
  `ProbabilityTheory.integrable_toReal_of_integrableOn_tail`,
  `ProbabilityTheory.integral_toReal_eq_setIntegral_Ici_tail_of_integrableOn`: layer-cake
  identities and integrability transfer for a.e.-finite `ℝ≥0∞`-valued random times.
- `ProbabilityTheory.approx_exp_of_almost_multiplicative`,
  `ProbabilityTheory.approx_meanSurvival_of_almost_multiplicative`: quantitative uniform
  exponential and mean-survival approximation for calibrated almost-multiplicative survival
  functions.
- `ProbabilityTheory.exists_calibrated_scale`,
  `ProbabilityTheory.exists_calibrated_scale_of_tendsto_zero`,
  `ProbabilityTheory.existsUnique_calibrated_scale`,
  `ProbabilityTheory.le_calibrated_scale_of_short_survival`: existence, uniqueness, and
  short-time survival lower bounds for the calibrated scale $g(c) = e^{-1}$.
- `ProbabilityTheory.approx_exp_and_mean_ratio_of_basin_sandwich`: uniform rescaled exponential
  exit-time law and pairwise mean-survival ratio bounds across a metastable basin.
- `ProbabilityTheory.expSurvival`, `ProbabilityTheory.expSurvival_def`,
  `ProbabilityTheory.expSurvival_apply`, `ProbabilityTheory.meanSurvival_expSurvival`,
  `ProbabilityTheory.expSurvival_calibrated_multiplicative`,
  `ProbabilityTheory.exists_lagged_almost_multiplicative_not_approx_exp`: exact exponential
  benchmark and non-vanishing-lag sharpness counterexample.
-/

public section

namespace ProbabilityTheory

open MeasureTheory Set
open scoped ENNReal

/-! ### Mean survival and geometric step decay -/

/-- The integrated survival $\int_{[0,\infty)} G(t)\,dt$ of a real-valued function $G$ on the
nonnegative half-line. -/
noncomputable def meanSurvival (G : ℝ → ℝ) : ℝ :=
  ∫ t in Set.Ici (0 : ℝ), G t

/-- Unapplied unfolding formula for `ProbabilityTheory.meanSurvival`. -/
theorem meanSurvival_def :
    meanSurvival = fun G : ℝ → ℝ ↦ ∫ t in Set.Ici (0 : ℝ), G t := by
  unfold meanSurvival; rfl

/-- Evaluation formula for `ProbabilityTheory.meanSurvival`. -/
@[simp, grind =]
theorem meanSurvival_apply (G : ℝ → ℝ) :
    meanSurvival G = ∫ t in Set.Ici (0 : ℝ), G t := by
  unfold meanSurvival; rfl

private lemma lintegral_Ici_le_of_geometric_step_decay {G : ℝ → ℝ} {L q : ℝ}
    (hL : 0 < L) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hG_anti : AntitoneOn G (Set.Ici 0))
    (hG_geom : ∀ m : ℕ, G ((m : ℝ) * L) ≤ q ^ m) (M : ℕ) :
    ∫⁻ t in Set.Ici ((M : ℝ) * L), ENNReal.ofReal (G t) ≤
      ENNReal.ofReal (L * q ^ M / (1 - q)) := by
  have hcov : Set.Ici ((M : ℝ) * L) ⊆
      ⋃ k : ℕ, Set.Icc (((M + k : ℕ) : ℝ) * L) (((M + k + 1 : ℕ) : ℝ) * L) := by
    intro t ht
    simp only [Set.mem_Ici] at ht
    have hsub : 0 ≤ (t - (M : ℝ) * L) / L := div_nonneg (sub_nonneg.mpr ht) hL.le
    refine Set.mem_iUnion.mpr ⟨⌊(t - (M : ℝ) * L) / L⌋₊, ?_⟩
    have hfl := Nat.floor_le hsub
    have hlt := (Nat.lt_floor_add_one ((t - (M : ℝ) * L) / L)).le
    have h1 : (⌊(t - (M : ℝ) * L) / L⌋₊ : ℝ) * L ≤ t - (M : ℝ) * L :=
      (le_div_iff₀ hL).mp hfl
    have h2 : t - (M : ℝ) * L ≤ ((⌊(t - (M : ℝ) * L) / L⌋₊ : ℝ) + 1) * L :=
      (div_le_iff₀ hL).mp hlt
    simp only [Set.mem_Icc, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith
  have hstep : ∀ k : ℕ,
      ∫⁻ t in Set.Icc (((M + k : ℕ) : ℝ) * L) (((M + k + 1 : ℕ) : ℝ) * L),
          ENNReal.ofReal (G t) ≤
        ENNReal.ofReal (L * q ^ M * q ^ k) := by
    intro k
    let a : ℝ := ((M + k : ℕ) : ℝ) * L
    let b : ℝ := ((M + k + 1 : ℕ) : ℝ) * L
    have ha0 : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) hL.le
    have hmono : ∫⁻ t in Set.Icc a b, ENNReal.ofReal (G t) ≤
        ∫⁻ _ in Set.Icc a b, ENNReal.ofReal (q ^ (M + k)) := by
      refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
      refine ENNReal.ofReal_le_ofReal ?_
      exact (hG_anti ha0 (le_trans ha0 ht.1) ht.1).trans (hG_geom (M + k))
    have hvol : volume (Set.Icc a b) = ENNReal.ofReal L := by
      rw [Real.volume_Icc]
      congr 1
      simp only [a, b, Nat.cast_add, Nat.cast_one]
      ring
    calc
      ∫⁻ t in Set.Icc a b, ENNReal.ofReal (G t)
          ≤ ∫⁻ _ in Set.Icc a b, ENNReal.ofReal (q ^ (M + k)) := hmono
      _ = ENNReal.ofReal (q ^ (M + k)) * volume (Set.Icc a b) := by
          rw [setLIntegral_const, mul_comm]
      _ = ENNReal.ofReal (q ^ (M + k)) * ENNReal.ofReal L := by rw [hvol]
      _ = ENNReal.ofReal (L * q ^ M * q ^ k) := by
          rw [← ENNReal.ofReal_mul (pow_nonneg hq0 _)]
          congr 1
          rw [pow_add]
          ring
  have hsum_nn : ∀ k : ℕ, 0 ≤ L * q ^ M * q ^ k := fun k ↦
    mul_nonneg (mul_nonneg hL.le (pow_nonneg hq0 M)) (pow_nonneg hq0 k)
  have hsummable : Summable (fun k : ℕ ↦ L * q ^ M * q ^ k) :=
    (summable_geometric_of_lt_one hq0 hq1).mul_left (L * q ^ M)
  calc
    ∫⁻ t in Set.Ici ((M : ℝ) * L), ENNReal.ofReal (G t)
        ≤ ∫⁻ t in ⋃ k : ℕ, Set.Icc (((M + k : ℕ) : ℝ) * L) (((M + k + 1 : ℕ) : ℝ) * L),
            ENNReal.ofReal (G t) := lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ,
          ∫⁻ t in Set.Icc (((M + k : ℕ) : ℝ) * L) (((M + k + 1 : ℕ) : ℝ) * L),
            ENNReal.ofReal (G t) := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (L * q ^ M * q ^ k) := tsum_le_tsum hstep
    _ = ENNReal.ofReal (∑' k : ℕ, L * q ^ M * q ^ k) :=
        (ENNReal.ofReal_tsum_of_nonneg hsum_nn hsummable).symm
    _ = ENNReal.ofReal (L * q ^ M / (1 - q)) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

/-- Any nonnegative function $G$ that is antitone on $[0,\infty)$ and decays geometrically along
an arithmetic grid $m L$ with ratio $q \in [0,1)$ is Bochner integrable on $[0,\infty)$. -/
theorem integrableOn_of_geometric_step_decay {G : ℝ → ℝ} {L q : ℝ}
    (hL : 0 < L) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hG_nonneg : ∀ t ≥ 0, 0 ≤ G t) (hG_anti : AntitoneOn G (Set.Ici 0))
    (hG_geom : ∀ m : ℕ, G ((m : ℝ) * L) ≤ q ^ m) :
    IntegrableOn G (Set.Ici 0) := by
  refine ⟨(aemeasurable_restrict_of_antitoneOn measurableSet_Ici hG_anti).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : ∫⁻ t in Set.Ici (0 : ℝ), ‖G t‖ₑ = ∫⁻ t in Set.Ici (0 : ℝ), ENNReal.ofReal (G t) := by
    refine setLIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_
    exact Real.eNorm_eq_ofReal (hG_nonneg t ht)
  rw [heq]
  have h0 := lintegral_Ici_le_of_geometric_step_decay hL hq0 hq1 hG_anti hG_geom 0
  simp only [Nat.cast_zero, zero_mul, pow_zero, mul_one] at h0
  exact lt_of_le_of_lt h0 ENNReal.ofReal_lt_top

/-- Quantitative tail integral bound $\int_{[M L, \infty)} G(t)\,dt \le L q^M / (1 - q)$ for a
nonnegative antitone function decaying geometrically along multiples of $L$. -/
theorem setIntegral_Ici_le_of_geometric_step_decay {G : ℝ → ℝ} {L q : ℝ}
    (hL : 0 < L) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hG_nonneg : ∀ t ≥ 0, 0 ≤ G t) (hG_anti : AntitoneOn G (Set.Ici 0))
    (hG_geom : ∀ m : ℕ, G ((m : ℝ) * L) ≤ q ^ m) (M : ℕ) :
    ∫ t in Set.Ici ((M : ℝ) * L), G t ≤ L * q ^ M / (1 - q) := by
  have hae_nn : 0 ≤ᵐ[volume.restrict (Set.Ici ((M : ℝ) * L))] G :=
    ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦
      hG_nonneg t (le_trans (mul_nonneg (Nat.cast_nonneg M) hL.le) ht)
  rw [integral_eq_lintegral_of_nonneg_ae hae_nn
    ((aemeasurable_restrict_of_antitoneOn measurableSet_Ici
      (hG_anti.mono (Set.Ici_subset_Ici.mpr
        (mul_nonneg (Nat.cast_nonneg M) hL.le)))).aestronglyMeasurable)]
  have hle := lintegral_Ici_le_of_geometric_step_decay hL hq0 hq1 hG_anti hG_geom M
  have hrhs_nn : 0 ≤ L * q ^ M / (1 - q) :=
    div_nonneg (mul_nonneg hL.le (pow_nonneg hq0 M)) (sub_nonneg.mpr hq1.le)
  calc
    (∫⁻ t in Set.Ici ((M : ℝ) * L), ENNReal.ofReal (G t)).toReal
        ≤ (ENNReal.ofReal (L * q ^ M / (1 - q))).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    _ = L * q ^ M / (1 - q) := ENNReal.toReal_ofReal hrhs_nn

/-- Global upper bound $\mathrm{meanSurvival}(G) \le L / (1 - q)$ from geometric decay along
multiples of $L$. -/
theorem meanSurvival_le_of_geometric_step_decay {G : ℝ → ℝ} {L q : ℝ}
    (hL : 0 < L) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hG_nonneg : ∀ t ≥ 0, 0 ≤ G t) (hG_anti : AntitoneOn G (Set.Ici 0))
    (hG_geom : ∀ m : ℕ, G ((m : ℝ) * L) ≤ q ^ m) :
    meanSurvival G ≤ L / (1 - q) := by
  have h0 := setIntegral_Ici_le_of_geometric_step_decay hL hq0 hq1 hG_nonneg hG_anti hG_geom 0
  simpa [meanSurvival_apply] using h0

/-! ### Layer-cake identities for extended-nonnegative random times -/

/-- Under any finite measure $P$, the tail function $t \mapsto P(\{R > t\})$ of an
extended-nonnegative random variable $R : \Omega \to [0,\infty]$ is antitone on $[0,\infty)$. -/
theorem antitoneOn_meas_real_ofReal_lt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (R : Ω → ℝ≥0∞) :
    AntitoneOn (fun t : ℝ ↦ P.real {ω | ENNReal.ofReal t < R ω}) (Set.Ici 0) := by
  intro s _ t _ hst
  simp only [Measure.real]
  refine ENNReal.toReal_mono (measure_ne_top P _) (measure_mono fun ω hω ↦ ?_)
  exact lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hst) hω

private lemma meas_lt_toReal_eq_meas_ofReal_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {R : Ω → ℝ≥0∞} (hR_top : P {ω | R ω = ⊤} = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    P {ω | t < (R ω).toReal} = P {ω | ENNReal.ofReal t < R ω} := by
  have hae : ∀ᵐ ω ∂P, R ω ≠ ⊤ := by
    rw [ae_iff]
    convert hR_top using 2
    ext ω
    simp
  apply measure_congr
  filter_upwards [hae] with ω hω
  rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht, ENNReal.ofReal_toReal hω]

/-- Layer-cake identity expressing $\int (R(\omega)).\mathrm{toReal}\,dP(\omega)$ as the tail
integral $\int_{[0,\infty)} P.\mathrm{real}\{\omega \mid \mathrm{ofReal}(t) < R(\omega)\}\,dt$
whenever $R < \infty$ $P$-almost everywhere and $(R(\cdot)).\mathrm{toReal}$ is integrable. -/
theorem integral_toReal_eq_setIntegral_Ici_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {R : Ω → ℝ≥0∞}
    (hR_top : P {ω | R ω = ⊤} = 0)
    (hInt : Integrable (fun ω ↦ (R ω).toReal) P) :
    ∫ ω, (R ω).toReal ∂P = ∫ t in Set.Ici (0 : ℝ), P.real {ω | ENNReal.ofReal t < R ω} := by
  rw [hInt.integral_eq_integral_meas_lt (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg),
    ← integral_Ici_eq_integral_Ioi]
  refine setIntegral_congr_fun measurableSet_Ici fun t ht ↦ ?_
  simp only [Measure.real, meas_lt_toReal_eq_meas_ofReal_lt hR_top ht]

/-- Layer-cake identity in terms of `ProbabilityTheory.meanSurvival`. -/
theorem integral_toReal_eq_meanSurvival_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {R : Ω → ℝ≥0∞}
    (hR_top : P {ω | R ω = ⊤} = 0)
    (hInt : Integrable (fun ω ↦ (R ω).toReal) P) :
    ∫ ω, (R ω).toReal ∂P = meanSurvival (fun t ↦ P.real {ω | ENNReal.ofReal t < R ω}) := by
  rw [meanSurvival_apply, integral_toReal_eq_setIntegral_Ici_tail hR_top hInt]

/-- Under a finite measure $P$, Bochner integrability of the tail survival function
$t \mapsto P.\mathrm{real}\{\omega \mid \mathrm{ofReal}(t) < R(\omega)\}$ on $[0,\infty)$ together
with $P(\{R = \infty\}) = 0$ implies Bochner integrability of
$\omega \mapsto (R(\omega)).\mathrm{toReal}$. -/
theorem integrable_toReal_of_integrableOn_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {R : Ω → ℝ≥0∞}
    (hR_meas : AEMeasurable R P) (hR_top : P {ω | R ω = ⊤} = 0)
    (hTail : IntegrableOn (fun t : ℝ ↦ P.real {ω | ENNReal.ofReal t < R ω}) (Set.Ici 0)) :
    Integrable (fun ω ↦ (R ω).toReal) P := by
  refine ⟨hR_meas.ennreal_toReal.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq1 : ∫⁻ ω, ‖(R ω).toReal‖ₑ ∂P = ∫⁻ ω, ENNReal.ofReal (R ω).toReal ∂P :=
    lintegral_congr fun _ ↦ Real.eNorm_eq_ofReal ENNReal.toReal_nonneg
  rw [heq1, lintegral_eq_lintegral_meas_lt P
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hR_meas.ennreal_toReal]
  have heq2 : ∫⁻ t in Set.Ioi (0 : ℝ), P {ω | t < (R ω).toReal} =
      ∫⁻ t in Set.Ioi (0 : ℝ), ‖P.real {ω | ENNReal.ofReal t < R ω}‖ₑ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [meas_lt_toReal_eq_meas_ofReal_lt hR_top (Set.mem_Ioi.mp ht).le,
      Real.eNorm_eq_ofReal measureReal_nonneg]
    simp only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
  rw [heq2]
  exact lt_of_le_of_lt (lintegral_mono_set Set.Ioi_subset_Ici_self) hTail.hasFiniteIntegral

/-- Combined layer-cake identity under a finite measure $P$ requiring only a.e.-finiteness of $R$
and integrability of the tail survival function on $[0,\infty)$. -/
theorem integral_toReal_eq_setIntegral_Ici_tail_of_integrableOn {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {R : Ω → ℝ≥0∞}
    (hR_meas : AEMeasurable R P) (hR_top : P {ω | R ω = ⊤} = 0)
    (hTail : IntegrableOn (fun t : ℝ ↦ P.real {ω | ENNReal.ofReal t < R ω}) (Set.Ici 0)) :
    ∫ ω, (R ω).toReal ∂P = ∫ t in Set.Ici (0 : ℝ), P.real {ω | ENNReal.ofReal t < R ω} :=
  integral_toReal_eq_setIntegral_Ici_tail hR_top
    (integrable_toReal_of_integrableOn_tail hR_meas hR_top hTail)

/-! ### Quantitative exponential approximation for almost-multiplicative survival functions -/

private lemma exp_neg_one_le_four_ninths : Real.exp (-1) ≤ 4 / 9 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have h2 : (9 / 4 : ℝ) ≤ Real.exp 1 := by
    have hmul := mul_le_mul h1 h1 (by norm_num) (Real.exp_nonneg _)
    rw [← Real.exp_add] at hmul; norm_num at hmul ⊢; exact hmul
  rw [Real.exp_neg]
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 4) h2
  norm_num at hinv ⊢; exact hinv

private lemma nine_sixteenths_le_exp_neg_half : (9 / 16 : ℝ) ≤ Real.exp (-(1 / 2)) := by
  have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4)) := by linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
  have hmul := mul_le_mul h1 h1 (by norm_num) (Real.exp_nonneg _)
  rw [← Real.exp_add] at hmul; norm_num at hmul ⊢; exact hmul

private lemma exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2)) := by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) h1
  rw [Real.exp_neg, inv_inv] at hinv; norm_num at hinv ⊢; exact hinv

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))),
    abs_of_nonpos (sub_nonpos.mpr hab), neg_sub,
    show Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) by
      rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
  have h1 : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith [Real.add_one_le_exp (-(b - a))]
  have h1_nn : 0 ≤ 1 - Real.exp (-(b - a)) := by
    have : Real.exp (-(b - a)) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith)
    linarith [Real.exp_zero]
  have ha_le : Real.exp (-a) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
  exact (mul_le_mul ha_le h1 h1_nn zero_le_one).trans_eq (one_mul _)

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg x)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
  have hexp_le : Real.exp x ≤ 2 := by
    have := mul_le_mul_of_nonneg_right (by linarith : (1 / 2 : ℝ) ≤ 1 - x) (Real.exp_nonneg x)
    linarith
  nlinarith

private lemma mul_exp_neg_le_inv_sixty_four {A α β : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hβ : Real.log (64 * A) / α ≤ β) : A * Real.exp (-α * β) ≤ 1 / 64 := by
  have hlog : Real.log (64 * A) ≤ α * β := mul_comm β α ▸ (div_le_iff₀ hα).mp hβ
  have hexp : Real.exp (-α * β) ≤ (64 * A)⁻¹ := by
    rw [← Real.exp_log (by positivity : 0 < 64 * A), ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith only [hlog])
  exact (mul_le_mul_of_nonneg_left hexp hA.le).trans_eq (by field_simp [hA.ne'])

private lemma rescaled_iter_upper {g : ℝ → ℝ} {η : ℝ}
    (hg_bounds : ∀ t ≥ 0, 0 ≤ g t ∧ g t ≤ 1)
    (hg_upper : ∀ a ≥ 0, ∀ b ≥ 0, g (a + b + η) ≤ g a * (g b + η))
    (hη : 0 ≤ η) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    g ((n : ℝ) * (h + η)) ≤ (g h + η) ^ n := by
  induction n with
  | zero => simp [(hg_bounds 0 le_rfl).2]
  | succ n ih =>
    have hn_nn : 0 ≤ (n : ℝ) * (h + η) := mul_nonneg (Nat.cast_nonneg n) (add_nonneg hh hη)
    rw [show ((n + 1 : ℕ) : ℝ) * (h + η) = (n : ℝ) * (h + η) + h + η by push_cast; ring, pow_succ]
    exact (hg_upper _ hn_nn h hh).trans
      (mul_le_mul_of_nonneg_right ih (add_nonneg (hg_bounds h hh).1 hη))

private lemma rescaled_iter_lower {g : ℝ → ℝ} {η : ℝ}
    (hg_bounds : ∀ t ≥ 0, 0 ≤ g t ∧ g t ≤ 1) (hg_anti : AntitoneOn g (Set.Ici 0))
    (hg_lower : ∀ a ≥ 0, ∀ b ≥ 0, (g (a + η) - η) * g b ≤ g (a + b))
    (hη : 0 ≤ η) {h : ℝ} (hh : 0 ≤ h) {n : ℕ} (hn : 1 ≤ n) :
    max 0 (g (h + η) - η) ^ n ≤ g ((n : ℝ) * h) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero =>
    simp only [zero_add, Nat.cast_one, one_mul, pow_one, max_le_iff]
    exact ⟨(hg_bounds h hh).1,
      by linarith [hg_anti hh (add_nonneg hh hη) (le_add_of_nonneg_right hη)]⟩
  | succ k ih =>
    have ih' := ih (Nat.succ_pos k)
    rcases le_total (g (h + η) - η) 0 with hneg | hpos
    · rw [max_eq_left hneg, zero_pow (Nat.succ_ne_zero _)]
      exact (hg_bounds _ (mul_nonneg (Nat.cast_nonneg _) hh)).1
    · rw [max_eq_right hpos] at ih' ⊢
      rw [show ((k + 1 + 1 : ℕ) : ℝ) * h = h + ((k + 1 : ℕ) : ℝ) * h by push_cast; ring, pow_succ']
      exact (mul_le_mul_of_nonneg_left ih' hpos).trans
        (hg_lower h hh _ (mul_nonneg (Nat.cast_nonneg _) hh))

private lemma rescaled_geom_decay {g : ℝ → ℝ} {η : ℝ}
    (hg_bounds : ∀ t ≥ 0, 0 ≤ g t ∧ g t ≤ 1) (hg_anti : AntitoneOn g (Set.Ici 0))
    (hg_one : g 1 = Real.exp (-1))
    (hg_upper : ∀ a ≥ 0, ∀ b ≥ 0, g (a + b + η) ≤ g a * (g b + η))
    (hη0 : 0 ≤ η) (hη : η ≤ 1 / 64) (k : ℕ) :
    g (2 * (k : ℝ)) ≤ Real.exp (-(k : ℝ) / 2) := by
  induction k with
  | zero => simp [(hg_bounds 0 le_rfl).2]
  | succ k ih =>
    have harg_nn : 0 ≤ 2 * (k : ℝ) + 1 + η := by positivity
    have harg_le : 2 * (k : ℝ) + 1 + η ≤ 2 * ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hanti := hg_anti harg_nn (harg_nn.trans harg_le) harg_le
    have hup := hg_one ▸ hg_upper (2 * (k : ℝ)) (by positivity) 1 zero_le_one
    have hfactor : Real.exp (-1) + η ≤ Real.exp (-(1 / 2)) := by
      linarith [exp_neg_one_le_four_ninths, nine_sixteenths_le_exp_neg_half]
    exact (hanti.trans hup).trans ((mul_le_mul ih hfactor (by positivity)
      (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add]; congr 1; push_cast; ring))

private lemma rescaled_approx_exp_finite {g : ℝ → ℝ} {η t : ℝ}
    (hg_bounds : ∀ t ≥ 0, 0 ≤ g t ∧ g t ≤ 1) (hg_anti : AntitoneOn g (Set.Ici 0))
    (hg_one : g 1 = Real.exp (-1))
    (hg_upper : ∀ a ≥ 0, ∀ b ≥ 0, g (a + b + η) ≤ g a * (g b + η))
    (hg_lower : ∀ a ≥ 0, ∀ b ≥ 0, (g (a + η) - η) * g b ≤ g (a + b))
    (hη0 : 0 < η) (hη64 : η ≤ 1 / 64) (ht0 : 0 ≤ t)
    (hsmall : (6 * t + 3) * η ^ ((1 : ℝ) / 3) ≤ 1 / 2) :
    |g t - Real.exp (-t)| ≤ (20 * t + 12) * η ^ ((1 : ℝ) / 3) := by
  let s : ℝ := η ^ ((1 : ℝ) / 3)
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hη0 _
  have hs_cubed : s ^ 3 = η := by
    rw [← Real.rpow_natCast s 3, ← Real.rpow_mul hη0.le]; norm_num
  have hs_le : s ≤ 1 / 4 := le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) (by norm_num)
    (by rw [hs_cubed]; norm_num; exact hη64)
  have hfour_le_inv : 4 ≤ s⁻¹ := by
    rw [le_inv_comm₀ (by norm_num : (0 : ℝ) < 4) hs_pos]; norm_num; exact hs_le
  let m : ℕ := ⌊s⁻¹⌋₊
  have hm4 : 4 ≤ m := Nat.le_floor hfour_le_inv
  have hm1 : 1 ≤ m := by omega
  have hm_ne : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hm4_real : (4 : ℝ) ≤ m := by exact_mod_cast hm4
  have hm_le_inv : (m : ℝ) ≤ s⁻¹ := Nat.floor_le (inv_pos.mpr hs_pos).le
  have hinv_lt : s⁻¹ ≤ 2 * (m : ℝ) := by
    linarith only [(Nat.lt_floor_add_one s⁻¹).le, hm4_real]
  have hinv_m_le : 1 / (m : ℝ) ≤ 2 * s := by
    rw [div_le_iff₀ hm_pos]
    have hmul := mul_le_mul_of_nonneg_left hinv_lt hs_pos.le
    rw [mul_inv_cancel₀ hs_pos.ne'] at hmul
    linarith only [hmul]
  have hm_eta : (m : ℝ) * η ≤ s ^ 2 := by
    rw [← hs_cubed]
    exact (mul_le_mul_of_nonneg_right hm_le_inv (by positivity)).trans_eq
      (by field_simp [hs_pos.ne'])
  have hs2_le_s : s ^ 2 ≤ s := by nlinarith only [hs_le, hs_pos]
  have hs2_le_sixteenth : s ^ 2 ≤ 1 / 16 := by nlinarith only [hs_le, hs_pos]
  have h2eta_s : 2 * η ≤ s := by
    rw [← hs_cubed]; nlinarith only [hs2_le_sixteenth, hs_pos]
  have h2eta_le : 2 * η ≤ 1 / (2 * (m : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]; linarith only [hm_eta, hs2_le_sixteenth]
  have heta_le_inv_m : η ≤ 1 / (m : ℝ) := by
    have h2m : (m : ℝ) ≤ 2 * (m : ℝ) := by linarith only [hm_pos]
    linarith only [h2eta_le, hη0, one_div_le_one_div_of_le hm_pos h2m]
  have hexp_pow : (Real.exp (-1 / (m : ℝ))) ^ m = Real.exp (-1) := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp [hm_pos.ne']
  have hstep_low : Real.exp (-1 / (m : ℝ)) - η ≤ g (1 / (m : ℝ) - η) := by
    have hiter := rescaled_iter_upper hg_bounds hg_upper hη0.le (sub_nonneg.mpr heta_le_inv_m) m
    rw [sub_add_cancel, mul_one_div_cancel hm_pos.ne', hg_one, ← hexp_pow] at hiter
    linarith only [le_of_pow_le_pow_left₀ hm_ne
      (add_nonneg (hg_bounds _ (sub_nonneg.mpr heta_le_inv_m)).1 hη0.le) hiter]
  have hstep_high : g (1 / (m : ℝ) + η) ≤ Real.exp (-1 / (m : ℝ)) + η := by
    have hiter := rescaled_iter_lower hg_bounds hg_anti hg_lower hη0.le
      (one_div_nonneg.mpr hm_pos.le) hm1
    rw [mul_one_div_cancel hm_pos.ne', hg_one, ← hexp_pow] at hiter
    linarith only [(le_max_right 0 (g (1 / (m : ℝ) + η) - η)).trans
      (le_of_pow_le_pow_left₀ hm_ne (Real.exp_nonneg _) hiter)]
  have hexp_inv_m_le_two : Real.exp (1 / (m : ℝ)) ≤ 2 := by
    have h : 1 / (m : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [hm4_real])
    exact (Real.exp_le_exp.mpr h).trans exp_half_le_two
  have h2eta_exp : 2 * η * Real.exp (1 / (m : ℝ)) ≤ 4 * η := by
    have h := mul_le_mul_of_nonneg_left hexp_inv_m_le_two
      (by linarith only [hη0] : (0 : ℝ) ≤ 2 * η)
    linarith only [h]
  have hupper_diff : g t - Real.exp (-t) ≤ (20 * t + 12) * s := by
    let u_step : ℝ := 1 / (m : ℝ) + 2 * η
    have hu_pos : 0 < u_step := by positivity
    let n : ℕ := ⌊t / u_step⌋₊
    have hn_le : (n : ℝ) * u_step ≤ t :=
      (le_div_iff₀ hu_pos).mp (Nat.floor_le (div_nonneg ht0 hu_pos.le))
    have ht_lt : t ≤ ((n : ℝ) + 1) * u_step :=
      (div_le_iff₀ hu_pos).mp (Nat.lt_floor_add_one _).le
    have hn_bound : (n : ℝ) ≤ t * (m : ℝ) := by
      have h1 : (n : ℝ) * (1 / (m : ℝ)) ≤ (n : ℝ) * u_step :=
        mul_le_mul_of_nonneg_left (by simp [u_step]; linarith only [hη0]) (Nat.cast_nonneg n)
      exact (div_le_iff₀ hm_pos).mp (by simpa [div_eq_mul_inv] using h1.trans hn_le)
    have hg_n : g t ≤ (Real.exp (-1 / (m : ℝ)) + 2 * η) ^ n := by
      have hanti := hg_anti (mul_nonneg (Nat.cast_nonneg n) hu_pos.le) ht0 hn_le
      have hiter := rescaled_iter_upper hg_bounds hg_upper hη0.le
        (add_nonneg (one_div_nonneg.mpr hm_pos.le) hη0.le) n
      rw [show 1 / (m : ℝ) + η + η = u_step by simp [u_step]; ring] at hiter
      exact hanti.trans (hiter.trans (pow_le_pow_left₀
        (add_nonneg (hg_bounds _ (by positivity)).1 hη0.le) (by linarith only [hstep_high]) n))
    have hbase_exp : Real.exp (-1 / (m : ℝ)) + 2 * η ≤ Real.exp (-1 / (m : ℝ) + 4 * η) := by
      rw [show Real.exp (-1 / (m : ℝ)) + 2 * η =
        Real.exp (-1 / (m : ℝ)) * (1 + 2 * η * Real.exp (1 / (m : ℝ))) by
          rw [mul_add, mul_one, mul_left_comm, ← Real.exp_add]; simp [neg_div], Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp (4 * η), h2eta_exp])
        (Real.exp_nonneg _)
    have hg_exp : g t ≤ Real.exp (-(n : ℝ) / (m : ℝ) + 4 * (n : ℝ) * η) :=
      hg_n.trans ((pow_le_pow_left₀ (by positivity) hbase_exp n).trans
        (by rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (le_of_eq (by ring))))
    let Δ : ℝ := 6 * (n : ℝ) * η + 1 / (m : ℝ) + 2 * η
    have hΔ_nn : 0 ≤ Δ := by positivity
    have hexp_le : -(n : ℝ) / (m : ℝ) + 4 * (n : ℝ) * η ≤ -t + Δ := by
      have hexpand : ((n : ℝ) + 1) * u_step =
          (n : ℝ) / (m : ℝ) + 2 * (n : ℝ) * η + 1 / (m : ℝ) + 2 * η := by
        dsimp [u_step]; ring
      linarith only [ht_lt, hexpand, show -(n : ℝ) / (m : ℝ) = -((n : ℝ) / (m : ℝ)) by ring,
        show Δ = 6 * (n : ℝ) * η + 1 / (m : ℝ) + 2 * η from rfl]
    have hneta : (n : ℝ) * η ≤ t * s :=
      ((mul_le_mul_of_nonneg_right hn_bound hη0.le).trans_eq (mul_assoc _ _ _)).trans
        (mul_le_mul_of_nonneg_left (hm_eta.trans hs2_le_s) ht0)
    have hΔ_bound : Δ ≤ (6 * t + 3) * s := by
      dsimp [Δ]; linarith only [hneta, hinv_m_le, h2eta_s]
    have hexp_diff : Real.exp (-t + Δ) - Real.exp (-t) ≤ 2 * Δ := by
      rw [show Real.exp (-t + Δ) - Real.exp (-t) = Real.exp (-t) * (Real.exp Δ - 1) by
        rw [Real.exp_add, mul_sub, mul_one]]
      have hexp_t : Real.exp (-t) ≤ 1 := by
        rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith only [ht0])
      exact (mul_le_mul hexp_t (exp_sub_one_le_two_mul hΔ_nn (hΔ_bound.trans hsmall))
        (by linarith only [Real.add_one_le_exp Δ, hΔ_nn]) zero_le_one).trans_eq (one_mul _)
    linarith only [hg_exp.trans (Real.exp_le_exp.mpr hexp_le), hexp_diff, hΔ_bound,
      mul_nonneg ht0 hs_pos.le, hs_pos]
  have hlower_diff : Real.exp (-t) - g t ≤ (20 * t + 12) * s := by
    let l_step : ℝ := 1 / (m : ℝ) - 2 * η
    have hl_ge : 1 / (2 * (m : ℝ)) ≤ l_step := by
      dsimp [l_step]
      linarith only [h2eta_le, show 1 / (m : ℝ) - 1 / (2 * (m : ℝ)) = 1 / (2 * (m : ℝ)) by ring]
    have hl_pos : 0 < l_step := lt_of_lt_of_le (by positivity) hl_ge
    let n : ℕ := ⌊t / l_step⌋₊ + 1
    have ht_le : t ≤ (n : ℝ) * l_step := by
      have hlt := (Nat.lt_floor_add_one (t / l_step)).le
      rw [show ((⌊t / l_step⌋₊ : ℝ) + 1) = (n : ℝ) by simp [n]] at hlt
      exact (div_le_iff₀ hl_pos).mp hlt
    have hn_upper : (n : ℝ) * l_step ≤ t + l_step := by
      have hmul := (le_div_iff₀ hl_pos).mp (Nat.floor_le (div_nonneg ht0 hl_pos.le))
      rw [show (n : ℝ) = (⌊t / l_step⌋₊ : ℝ) + 1 by simp [n], add_one_mul]
      linarith only [hmul]
    have hn_bound : (n : ℝ) ≤ 2 * t * (m : ℝ) + 1 := by
      have h1 : (⌊t / l_step⌋₊ : ℝ) ≤ t / l_step := Nat.floor_le (div_nonneg ht0 hl_pos.le)
      have h2 := (div_le_div_of_nonneg_left ht0 (by positivity) hl_ge).trans_eq
        (by field_simp [hm_pos.ne'] : t / (1 / (2 * (m : ℝ))) = 2 * t * (m : ℝ))
      rw [show (n : ℝ) = (⌊t / l_step⌋₊ : ℝ) + 1 by simp [n]]
      linarith only [h1, h2]
    have hbase_pos : 0 ≤ Real.exp (-1 / (m : ℝ)) - 2 * η := by
      have h := Real.add_one_le_exp (-(1 / (m : ℝ)))
      rw [show Real.exp (-(1 / (m : ℝ))) = Real.exp (-1 / (m : ℝ)) by ring_nf] at h
      linarith only [h, one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) hm4_real, hη64]
    have hg_n : (Real.exp (-1 / (m : ℝ)) - 2 * η) ^ n ≤ g t := by
      have hiter := rescaled_iter_lower hg_bounds hg_anti hg_lower hη0.le hl_pos.le
        (show 1 ≤ n by omega)
      rw [show l_step + η = 1 / (m : ℝ) - η by simp [l_step]; ring] at hiter
      exact (pow_le_pow_left₀ hbase_pos (le_trans (by linarith only [hstep_low])
        (le_max_right _ _)) n).trans (hiter.trans (hg_anti ht0 (ht0.trans ht_le) ht_le))
    have hbase_exp : Real.exp (-1 / (m : ℝ) - 8 * η) ≤ Real.exp (-1 / (m : ℝ)) - 2 * η := by
      have hprod : 1 ≤ (1 - 4 * η) * Real.exp (8 * η) := by
        have hsq : η * η ≤ (1 / 64) * η := mul_le_mul_of_nonneg_right hη64 hη0.le
        have hquad : 1 ≤ (1 - 4 * η) * (1 + 8 * η) := by
          have hid : (1 - 4 * η) * (1 + 8 * η) = 1 + 4 * η - 32 * (η * η) := by ring
          linarith only [hsq, hη0, hid]
        exact hquad.trans (mul_le_mul_of_nonneg_left
          (by linarith only [Real.add_one_le_exp (8 * η)]) (by linarith only [hη64]))
      have hexp_neg8 : Real.exp (-(8 * η)) ≤ 1 - 4 * η := by
        have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_nonneg (-(8 * η)))
        rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul] at hmul
      rw [show Real.exp (-1 / (m : ℝ)) - 2 * η =
        Real.exp (-1 / (m : ℝ)) * (1 - 2 * η * Real.exp (1 / (m : ℝ))) by
          rw [mul_sub, mul_one, mul_left_comm, ← Real.exp_add]; simp [neg_div],
        sub_eq_add_neg, Real.exp_add]
      exact mul_le_mul_of_nonneg_left (by linarith only [hexp_neg8, h2eta_exp])
        (Real.exp_nonneg _)
    have hg_exp : Real.exp (-(n : ℝ) / (m : ℝ) - 8 * (n : ℝ) * η) ≤ g t := by
      refine (?_ : _ ≤ (Real.exp (-1 / (m : ℝ) - 8 * η)) ^ n).trans
        ((pow_le_pow_left₀ (Real.exp_nonneg _) hbase_exp n).trans hg_n)
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (le_of_eq (by ring))
    let Δ' : ℝ := 10 * (n : ℝ) * η + 1 / (m : ℝ)
    have hΔ'_nn : 0 ≤ Δ' := by positivity
    have hexp_ge : -t - Δ' ≤ -(n : ℝ) / (m : ℝ) - 8 * (n : ℝ) * η := by
      have hexpand : (n : ℝ) * l_step = (n : ℝ) / (m : ℝ) - 2 * (n : ℝ) * η := by
        dsimp [l_step]; ring
      have hl_le : l_step ≤ 1 / (m : ℝ) := by dsimp [l_step]; linarith only [hη0]
      linarith only [hn_upper, hexpand, hl_le,
        show -(n : ℝ) / (m : ℝ) = -((n : ℝ) / (m : ℝ)) by ring,
        show Δ' = 10 * (n : ℝ) * η + 1 / (m : ℝ) from rfl]
    have hneta2 : (n : ℝ) * η ≤ 2 * t * s + s := by
      have h1 := (mul_le_mul_of_nonneg_right hn_bound hη0.le).trans_eq
        (by ring : (2 * t * (m : ℝ) + 1) * η = 2 * t * ((m : ℝ) * η) + η)
      have h2 := mul_le_mul_of_nonneg_left (hm_eta.trans hs2_le_s) (by positivity : 0 ≤ 2 * t)
      linarith only [h1, h2, h2eta_s, hη0]
    have hΔ'_bound : Δ' ≤ (20 * t + 12) * s := by
      dsimp [Δ']; linarith only [hneta2, hinv_m_le]
    have hexp_diff : Real.exp (-t) - Real.exp (-t - Δ') ≤ Δ' := by
      have hab := abs_exp_neg_sub_exp_neg_le ht0 (add_nonneg ht0 hΔ'_nn)
      rw [show -(t + Δ') = -t - Δ' by ring, show t - (t + Δ') = -Δ' by ring, abs_neg,
        abs_of_nonneg hΔ'_nn] at hab
      exact (le_abs_self _).trans hab
    linarith only [(Real.exp_le_exp.mpr hexp_ge).trans hg_exp, hexp_diff, hΔ'_bound]
  exact abs_sub_le_iff.mpr ⟨hupper_diff, hlower_diff⟩

/-- Quantitative uniform exponential approximation for a calibrated almost-multiplicative survival
function $g : \mathbb{R} \to \mathbb{R}$: for any $C, \delta > 0$, there exist $\beta_0 \ge 1$ and
$C_0 > 0$ depending only on $(C, \delta)$ such that whenever $\beta \ge \beta_0$ and
$\max(s_2 / c, \varepsilon_2) \le C e^{-\delta \beta}$, one has
$|g(ct) - e^{-t}| \le C_0 \beta e^{-\min(\delta/3, 1/2)\beta}$ for all $t \ge 0$. -/
theorem approx_exp_of_almost_multiplicative {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {β : ℝ}, β₀ ≤ β →
      ∀ {g : ℝ → ℝ} {c s₂ ε₂ : ℝ},
        0 < c → 0 ≤ s₂ → 0 ≤ ε₂ →
        (∀ t ≥ 0, 0 ≤ g t ∧ g t ≤ 1) →
        AntitoneOn g (Set.Ici 0) →
        g c = Real.exp (-1) →
        (∀ t₁ ≥ 0, ∀ t₂ ≥ 0, g (t₁ + t₂ + s₂) ≤ g t₁ * (g t₂ + ε₂)) →
        (∀ t₁ ≥ 0, ∀ t₂ ≥ 0, (g (t₁ + s₂) - ε₂ * g t₁) * g t₂ ≤ g (t₁ + t₂)) →
        max (s₂ / c) ε₂ ≤ C * Real.exp (-δ * β) →
        ∀ t ≥ 0, |g (c * t) - Real.exp (-t)| ≤ C₀ * β * Real.exp (-min (δ / 3) (1 / 2) * β) := by
  let C₁ : ℝ := C ^ ((1 : ℝ) / 3)
  have hC₁ : 0 < C₁ := Real.rpow_pos_of_pos hC _
  let M₁ : ℝ := max 1 (324 * C₁ / δ)
  have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let β₀ : ℝ := max 1 (max (Real.log (64 * C) / δ) (6 * Real.log M₁ / δ))
  let C₀ : ℝ := max 1 (92 * C₁)
  refine ⟨β₀, le_max_left _ _, C₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro β hβ g c s₂ ε₂ hc hs₂ hε₂ hg_bounds hg_anti hg_cal hg_upper hg_lower herr t ht
  have hβ1 : 1 ≤ β := (le_max_left 1 _).trans hβ
  have hβ_log2 : 6 * Real.log M₁ / δ ≤ β := ((le_max_right _ _).trans (le_max_right 1 _)).trans hβ
  let η : ℝ := C * Real.exp (-δ * β)
  have hη_pos : 0 < η := mul_pos hC (Real.exp_pos _)
  have hη64 : η ≤ 1 / 64 := mul_exp_neg_le_inv_sixty_four hC hδ
    (((le_max_left _ _).trans (le_max_right 1 _)).trans hβ)
  have hs₂_le : s₂ ≤ c * η := mul_comm η c ▸ (div_le_iff₀ hc).mp ((le_max_left _ _).trans herr)
  have hε₂_le : ε₂ ≤ η := (le_max_right _ _).trans herr
  let gTil : ℝ → ℝ := fun u ↦ g (c * u)
  have hgTil_bounds : ∀ u ≥ 0, 0 ≤ gTil u ∧ gTil u ≤ 1 := fun u hu ↦
    hg_bounds (c * u) (mul_nonneg hc.le hu)
  have hgTil_anti : AntitoneOn gTil (Set.Ici 0) := fun u hu v hv huv ↦
    hg_anti (mul_nonneg hc.le hu) (mul_nonneg hc.le hv) (mul_le_mul_of_nonneg_left huv hc.le)
  have hgTil_one : gTil 1 = Real.exp (-1) := by simp [gTil, hg_cal]
  have hgTil_upper : ∀ a ≥ 0, ∀ b ≥ 0, gTil (a + b + η) ≤ gTil a * (gTil b + η) := by
    intro a ha b hb
    have harg1 : 0 ≤ c * a + c * b + s₂ := by positivity
    have harg2 : c * a + c * b + s₂ ≤ c * (a + b + η) := by
      linarith [hs₂_le, show c * (a + b + η) = c * a + c * b + c * η by ring]
    exact (hg_anti harg1 (harg1.trans harg2) harg2).trans
      ((hg_upper (c * a) (mul_nonneg hc.le ha) (c * b) (mul_nonneg hc.le hb)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (hg_bounds _ (mul_nonneg hc.le ha)).1))
  have hgTil_lower : ∀ a ≥ 0, ∀ b ≥ 0, (gTil (a + η) - η) * gTil b ≤ gTil (a + b) := by
    intro a ha b hb; dsimp only [gTil]
    have hanti := hg_anti (show 0 ≤ c * a + s₂ by positivity) (show 0 ≤ c * (a + η) by positivity)
      (by linarith [hs₂_le, show c * (a + η) = c * a + c * η by ring])
    have hga_le : ε₂ * g (c * a) ≤ η :=
      (mul_le_mul_of_nonneg_left (hg_bounds (c * a) (mul_nonneg hc.le ha)).2 hε₂).trans
        (by linarith)
    rw [show c * (a + b) = c * a + c * b by ring]
    exact (mul_le_mul_of_nonneg_right (by linarith) (hg_bounds _ (mul_nonneg hc.le hb)).1).trans
      (hg_lower (c * a) (mul_nonneg hc.le ha) (c * b) (mul_nonneg hc.le hb))
  have hs_eq : η ^ ((1 : ℝ) / 3) = C₁ * Real.exp (-(δ / 3) * β) := by
    simp only [η, C₁]; rw [Real.mul_rpow hC.le (Real.exp_nonneg _), ← Real.exp_mul]; congr 2; ring
  rcases le_or_gt t (4 * β) with ht_small | ht_large
  · have hsmall : (6 * t + 3) * η ^ ((1 : ℝ) / 3) ≤ 1 / 2 := by
      rw [hs_eq]
      have hlin : (δ / 6) * β ≤ Real.exp ((δ / 6) * β) := by
        linarith [Real.add_one_le_exp ((δ / 6) * β)]
      have hβ_exp : β * Real.exp (-(δ / 6) * β) ≤ 6 / δ := by
        have hmul := mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg (-(δ / 6) * β))
        rw [← Real.exp_add, show (δ / 6) * β + -(δ / 6) * β = 0 by ring, Real.exp_zero] at hmul
        rw [le_div_iff₀ hδ]
        linarith [hmul, show β * Real.exp (-(δ / 6) * β) * δ =
          6 * ((δ / 6) * β * Real.exp (-(δ / 6) * β)) by ring]
      have hexp6 : Real.exp (-(δ / 6) * β) ≤ δ / (324 * C₁) := by
        have h1 : Real.exp (-(δ / 6) * β) ≤ M₁⁻¹ := by
          rw [← Real.exp_log hM₁, ← Real.exp_neg]
          exact Real.exp_le_exp.mpr (by linarith [(div_le_iff₀ hδ).mp hβ_log2])
        have h2 := inv_anti₀ (by positivity : 0 < 324 * C₁ / δ) (le_max_right 1 (324 * C₁ / δ))
        exact h1.trans (by simpa [inv_div] using h2)
      calc
        (6 * t + 3) * (C₁ * Real.exp (-(δ / 3) * β))
            ≤ (27 * β) * (C₁ * (Real.exp (-(δ / 6) * β) * Real.exp (-(δ / 6) * β))) := by
              rw [← Real.exp_add, show -(δ / 6) * β + -(δ / 6) * β = -(δ / 3) * β by ring]
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 27 * C₁ * (β * Real.exp (-(δ / 6) * β)) * Real.exp (-(δ / 6) * β) := by ring
        _ ≤ 27 * C₁ * (6 / δ) * (δ / (324 * C₁)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hβ_exp (by positivity)) hexp6
                (Real.exp_nonneg _) (by positivity)
        _ = 1 / 2 := by field_simp [hδ.ne', hC₁.ne']; norm_num
    have hfin := rescaled_approx_exp_finite hgTil_bounds hgTil_anti hgTil_one
      hgTil_upper hgTil_lower hη_pos hη64 ht hsmall
    rw [hs_eq] at hfin
    have hexp_mono : Real.exp (-(δ / 3) * β) ≤ Real.exp (-min (δ / 3) (1 / 2) * β) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left (δ / 3) (1 / 2), hβ1])
    calc
      |g (c * t) - Real.exp (-t)| ≤ (20 * t + 12) * (C₁ * Real.exp (-(δ / 3) * β)) := hfin
      _ ≤ (92 * β) * (C₁ * Real.exp (-min (δ / 3) (1 / 2) * β)) :=
          mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hexp_mono hC₁.le)
            (by positivity) (by positivity)
      _ = (92 * C₁) * β * Real.exp (-min (δ / 3) (1 / 2) * β) := by ring
      _ ≤ C₀ * β * Real.exp (-min (δ / 3) (1 / 2) * β) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right 1 _) (by positivity)) (Real.exp_nonneg _)
  · let k : ℕ := ⌊2 * β⌋₊
    have hk_le : 2 * (k : ℝ) ≤ t := by linarith [Nat.floor_le (by positivity : 0 ≤ 2 * β), ht_large]
    have hk_gt : 2 * β - 1 ≤ (k : ℝ) := by linarith [(Nat.lt_floor_add_one (2 * β)).le]
    have hg_tail : g (c * t) ≤ Real.exp (-(1 / 2) * β) :=
      (hgTil_anti (show 0 ≤ 2 * (k : ℝ) by positivity) ht hk_le).trans
        ((rescaled_geom_decay hgTil_bounds hgTil_anti hgTil_one hgTil_upper hη_pos.le hη64 k).trans
          (Real.exp_le_exp.mpr (by linarith)))
    have hexp_tail : Real.exp (-t) ≤ Real.exp (-(1 / 2) * β) :=
      Real.exp_le_exp.mpr (by linarith)
    have habs : |g (c * t) - Real.exp (-t)| ≤ Real.exp (-(1 / 2) * β) :=
      abs_sub_le_iff.mpr ⟨by linarith [Real.exp_nonneg (-t)],
        by linarith [(hg_bounds (c * t) (mul_nonneg hc.le ht)).1]⟩
    have hexp_mono : Real.exp (-(1 / 2) * β) ≤ Real.exp (-min (δ / 3) (1 / 2) * β) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right (δ / 3) (1 / 2), hβ1])
    have h1_le : 1 ≤ C₀ * β := by nlinarith [le_max_left 1 (92 * C₁), hβ1]
    exact (habs.trans hexp_mono).trans
      ((one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right h1_le (Real.exp_nonneg _)))

/-! ### Calibration existence and short-time survival scale bounds -/

/-- Intermediate-value calibration: any survival function $g : \mathbb{R} \to \mathbb{R}$ with
$g(0) = 1$ that is continuous on $[0,\infty)$ and reaches at or below $e^{-1}$ at some
$T \ge 0$ admits a strictly positive calibrated time scale $c > 0$ with $g(c) = e^{-1}$. -/
theorem exists_calibrated_scale {g : ℝ → ℝ}
    (hg0 : g 0 = 1) (hcont : ContinuousOn g (Set.Ici 0))
    (hT : ∃ T ≥ 0, g T ≤ Real.exp (-1)) :
    ∃ c > 0, g c = Real.exp (-1) := by
  obtain ⟨T, hT0, hTle⟩ := hT
  have hexp_lt : Real.exp (-1) < 1 := by linarith [exp_neg_one_le_four_ninths]
  have hmem : Real.exp (-1) ∈ Set.Icc (g T) (g 0) := ⟨hTle, hg0 ▸ hexp_lt.le⟩
  obtain ⟨c, hcIcc, hgc⟩ :=
    intermediate_value_Icc' hT0 (hcont.mono Set.Icc_subset_Ici_self) hmem
  refine ⟨c, lt_of_le_of_ne hcIcc.1 ?_, hgc⟩
  intro hc0
  rw [← hc0, hg0] at hgc
  linarith

/-- Any survival function $g : \mathbb{R} \to \mathbb{R}$ with $g(0) = 1$ that is continuous on
$[0,\infty)$ and vanishes at infinity admits a calibrated scale $c > 0$ with $g(c) = e^{-1}$. -/
theorem exists_calibrated_scale_of_tendsto_zero {g : ℝ → ℝ}
    (hg0 : g 0 = 1) (hcont : ContinuousOn g (Set.Ici 0))
    (hlim : Filter.Tendsto g Filter.atTop (nhds 0)) :
    ∃ c > 0, g c = Real.exp (-1) := by
  have hev := hlim.eventually (gt_mem_nhds (Real.exp_pos (-1)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  exact exists_calibrated_scale hg0 hcont
    ⟨max 0 M, le_max_left 0 M, (hM (max 0 M) (le_max_right 0 M)).le⟩

/-- When $g$ is strictly decreasing on its positivity locus $\{t \ge 0 \mid g(t) > 0\}$, the
calibrated scale $c > 0$ satisfying $g(c) = e^{-1}$ is unique. -/
theorem existsUnique_calibrated_scale {g : ℝ → ℝ}
    (hg0 : g 0 = 1) (hcont : ContinuousOn g (Set.Ici 0))
    (hstrict : StrictAntiOn g {t ∈ Set.Ici 0 | 0 < g t})
    (hT : ∃ T ≥ 0, g T ≤ Real.exp (-1)) :
    ∃! c : ℝ, 0 < c ∧ g c = Real.exp (-1) := by
  obtain ⟨c, hc_pos, hgc⟩ := exists_calibrated_scale hg0 hcont hT
  refine ⟨c, ⟨hc_pos, hgc⟩, fun c' ⟨hc'_pos, hgc'⟩ ↦ ?_⟩
  have hc_mem : c ∈ {t ∈ Set.Ici 0 | 0 < g t} := ⟨hc_pos.le, hgc ▸ Real.exp_pos (-1)⟩
  have hc'_mem : c' ∈ {t ∈ Set.Ici 0 | 0 < g t} := ⟨hc'_pos.le, hgc' ▸ Real.exp_pos (-1)⟩
  rcases lt_trichotomy c' c with hlt | rfl | hgt
  · linarith [hstrict hc'_mem hc_mem hlt]
  · rfl
  · linarith [hstrict hc_mem hc'_mem hgt]

/-- Short-time survival lower bound on the calibrated scale: if $g$ is antitone on $[0,\infty)$
with $g(c) = e^{-1}$ for $c \ge 0$ and $g(s_1) \ge 1 - \varepsilon_1$ with
$\varepsilon_1 \le 1/2$, then $s_1 \le c$. -/
theorem le_calibrated_scale_of_short_survival {g : ℝ → ℝ} {c s₁ ε₁ : ℝ}
    (hg_anti : AntitoneOn g (Set.Ici 0)) (hc : 0 ≤ c) (hg_cal : g c = Real.exp (-1))
    (hε₁ : ε₁ ≤ 1 / 2) (hshort : 1 - ε₁ ≤ g s₁) :
    s₁ ≤ c := by
  by_contra! hlt
  have hle : g s₁ ≤ g c := hg_anti hc (hc.trans hlt.le) hlt.le
  rw [hg_cal] at hle
  linarith [hle, exp_neg_one_le_four_ninths, hε₁, hshort]

/-! ### Mean survival approximation and basin-sandwiched metastability -/

private lemma exp_neg_half_le_two_thirds : Real.exp (-(1 / 2)) ≤ 2 / 3 := by
  have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 2) h1
  rw [Real.exp_neg]; norm_num at hinv ⊢; exact hinv

private lemma integral_Ico_exp_neg_div {c a b : ℝ} (hc : 0 < c) (hab : a ≤ b) :
    ∫ t in Set.Ico a b, Real.exp (-t / c) = c * (Real.exp (-a / c) - Real.exp (-b / c)) := by
  rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  let F : ℝ → ℝ := fun t ↦ -c * Real.exp ((-1 / c) * t)
  have hderiv : ∀ x ∈ Set.uIcc a b, HasDerivAt F (Real.exp (-x / c)) x := fun x _ ↦ by
    refine (((hasDerivAt_id x).const_mul (-1 / c)).exp.const_mul (-c)).congr_deriv ?_
    rw [id_eq, mul_one, show (-1 / c) * x = -x / c by ring]; field_simp [hc.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous (fun x : ℝ ↦ Real.exp (-x / c))).intervalIntegrable a b)]
  simp only [F]; rw [show (-1 / c) * b = -b / c by ring, show (-1 / c) * a = -a / c by ring]; ring

private lemma setIntegral_Ico_le_add_const {f h : ℝ → ℝ} {a b E : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Set.Ico a b)) (hh : IntegrableOn h (Set.Ico a b))
    (hle : ∀ t ∈ Set.Ico a b, f t ≤ h t + E) :
    ∫ t in Set.Ico a b, f t ≤ (∫ t in Set.Ico a b, h t) + (b - a) * E := by
  have hc : IntegrableOn (fun _ : ℝ ↦ E) (Set.Ico a b) :=
    (continuous_const.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  refine (setIntegral_mono_on hf (hh.add hc) measurableSet_Ico hle :
    _ ≤ ∫ t in Set.Ico a b, (h t + E)).trans_eq ?_
  rw [integral_add hh hc, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma setIntegral_Ico_ge_sub_const {f h : ℝ → ℝ} {a b E : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Set.Ico a b)) (hh : IntegrableOn h (Set.Ico a b))
    (hge : ∀ t ∈ Set.Ico a b, h t - E ≤ f t) :
    (∫ t in Set.Ico a b, h t) - (b - a) * E ≤ ∫ t in Set.Ico a b, f t := by
  have hc : IntegrableOn (fun _ : ℝ ↦ E) (Set.Ico a b) :=
    (continuous_const.integrableOn_Icc).mono_set Set.Ico_subset_Icc_self
  refine (?_ : _ = ∫ t in Set.Ico a b, (h t - E)).trans_le
    (setIntegral_mono_on (hh.sub hc) hf measurableSet_Ico hge)
  rw [integral_sub hh hc, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma setIntegral_Ici_split_Ico {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : IntegrableOn f (Set.Ici a)) :
    ∫ t in Set.Ici a, f t = (∫ t in Set.Ico a b, f t) + ∫ t in Set.Ici b, f t := by
  rw [← Set.Ico_union_Ici_eq_Ici hab]
  exact setIntegral_union (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_le_of_gt hx₁.2 hx₂)
    measurableSet_Ici (hf.mono_set fun _ ht ↦ ht.1) (hf.mono_set (Set.Ici_subset_Ici.mpr hab))

private lemma mono_pow_exp {a b β : ℝ} {j k : ℕ} (hβ : 1 ≤ β) (hab : b ≤ a) (hjk : j ≤ k) :
    β ^ j * Real.exp (-a * β) ≤ β ^ k * Real.exp (-b * β) :=
  mul_le_mul (pow_le_pow_right₀ hβ hjk) (Real.exp_le_exp.mpr (by nlinarith only [hβ, hab]))
    (Real.exp_nonneg _) (pow_nonneg (zero_le_one.trans hβ) k)

private lemma mono_exp {a b β : ℝ} {k : ℕ} (hβ : 1 ≤ β) (hab : b ≤ a) :
    Real.exp (-a * β) ≤ β ^ k * Real.exp (-b * β) := by
  simpa only [pow_zero, one_mul] using mono_pow_exp (j := 0) (k := k) hβ hab (Nat.zero_le k)

private lemma step_geom_decay {f : ℝ → ℝ} {c s₂ ε₂ : ℝ}
    (hc : 0 < c) (hs₂0 : 0 ≤ s₂) (hs₂ : s₂ ≤ c) (hε₂0 : 0 ≤ ε₂) (hε₂ : ε₂ ≤ 1 / 64)
    (hf_bounds : ∀ t ≥ 0, 0 ≤ f t ∧ f t ≤ 1) (hf_anti : AntitoneOn f (Set.Ici 0))
    (hf_step : ∀ t ≥ 0, f (t + c + s₂) ≤ f t * (Real.exp (-1) + ε₂)) (m : ℕ) :
    f ((m : ℝ) * (2 * c)) ≤ Real.exp (-(1 / 2)) ^ m := by
  induction m with
  | zero => simp [(hf_bounds 0 le_rfl).2]
  | succ m ih =>
    have harg1 : 0 ≤ (m : ℝ) * (2 * c) + c + s₂ := by positivity
    have harg2 : (m : ℝ) * (2 * c) + c + s₂ ≤ ((m + 1 : ℕ) : ℝ) * (2 * c) := by
      push_cast; linarith
    have hfac : Real.exp (-1) + ε₂ ≤ Real.exp (-(1 / 2)) := by
      linarith [exp_neg_one_le_four_ninths, nine_sixteenths_le_exp_neg_half]
    rw [pow_succ]
    exact ((hf_anti harg1 (harg1.trans harg2) harg2).trans (hf_step _ (by positivity))).trans
      (mul_le_mul ih hfac (by positivity) (pow_nonneg (Real.exp_nonneg _) m))

private lemma tail_integral_le_six_mul {f : ℝ → ℝ} {c s₂ ε₂ : ℝ} (β : ℝ)
    (hc : 0 < c) (hs₂0 : 0 ≤ s₂) (hs₂ : s₂ ≤ c) (hε₂0 : 0 ≤ ε₂) (hε₂ : ε₂ ≤ 1 / 64)
    (hf_bounds : ∀ t ≥ 0, 0 ≤ f t ∧ f t ≤ 1) (hf_anti : AntitoneOn f (Set.Ici 0))
    (hf_step : ∀ t ≥ 0, f (t + c + s₂) ≤ f t * (Real.exp (-1) + ε₂)) :
    IntegrableOn f (Set.Ici 0) ∧
      ∫ t in Set.Ici ((⌈2 * β⌉₊ : ℝ) * (2 * c)), f t ≤ 6 * c * Real.exp (-(1 / 2) * β) := by
  let q : ℝ := Real.exp (-(1 / 2))
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq_le : q ≤ 2 / 3 := exp_neg_half_le_two_thirds
  have hq1 : q < 1 := by linarith
  have hgeom := step_geom_decay hc hs₂0 hs₂ hε₂0 hε₂ hf_bounds hf_anti hf_step
  refine ⟨integrableOn_of_geometric_step_decay (by positivity : 0 < 2 * c) hq0 hq1
    (fun t ht ↦ (hf_bounds t ht).1) hf_anti hgeom, ?_⟩
  let M : ℕ := ⌈2 * β⌉₊
  have htail := setIntegral_Ici_le_of_geometric_step_decay (by positivity : 0 < 2 * c) hq0 hq1
    (fun t ht ↦ (hf_bounds t ht).1) hf_anti hgeom M
  have hM_ge : 2 * β ≤ (M : ℝ) := Nat.le_ceil (2 * β)
  have hpow : q ^ M ≤ Real.exp (-(1 / 2) * β) := by
    rw [show q ^ M = Real.exp (-(M : ℝ) / 2) by simp [q, ← Real.exp_nat_mul]; ring_nf]
    exact Real.exp_le_exp.mpr (by linarith)
  have hdiv : (2 * c) * q ^ M / (1 - q) ≤ (2 * c) * Real.exp (-(1 / 2) * β) / (1 / 3) :=
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by norm_num))
  exact htail.trans (by linarith)

/-- Quantitative approximation of `ProbabilityTheory.meanSurvival` by the calibrated scale $c$:
for any $C, \delta > 0$, there exist $\beta_0 \ge 1$ and $C_1 > 0$ depending only on
$(C, \delta)$ such that whenever $\beta \ge \beta_0$ and
$\max(s_2 / c, \varepsilon_2) \le C e^{-\delta \beta}$, $g$ is Bochner integrable on $[0,\infty)$
and $|\mathrm{meanSurvival}(g) / c - 1| \le C_1 \beta^2 e^{-\min(\delta/3, 1/2)\beta}$. -/
theorem approx_meanSurvival_of_almost_multiplicative {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {β : ℝ}, β₀ ≤ β →
      ∀ {g : ℝ → ℝ} {c s₂ ε₂ : ℝ},
        0 < c → 0 ≤ s₂ → 0 ≤ ε₂ →
        (∀ t ≥ 0, 0 ≤ g t ∧ g t ≤ 1) →
        AntitoneOn g (Set.Ici 0) →
        g c = Real.exp (-1) →
        (∀ t₁ ≥ 0, ∀ t₂ ≥ 0, g (t₁ + t₂ + s₂) ≤ g t₁ * (g t₂ + ε₂)) →
        (∀ t₁ ≥ 0, ∀ t₂ ≥ 0, (g (t₁ + s₂) - ε₂ * g t₁) * g t₂ ≤ g (t₁ + t₂)) →
        max (s₂ / c) ε₂ ≤ C * Real.exp (-δ * β) →
        IntegrableOn g (Set.Ici 0) ∧
          |meanSurvival g / c - 1| ≤ C₁ * β ^ 2 * Real.exp (-min (δ / 3) (1 / 2) * β) := by
  obtain ⟨β₁, hβ₁, C₀, hC₀, hexp_approx⟩ := approx_exp_of_almost_multiplicative hC hδ
  refine ⟨max β₁ (Real.log (64 * C) / δ), hβ₁.trans (le_max_left _ _),
    6 * C₀ + 6, by positivity, ?_⟩
  intro β hβ g c s₂ ε₂ hc hs₂ hε₂ hg_bounds hg_anti hg_cal hg_upper hg_lower herr
  have hβ1 : 1 ≤ β := hβ₁.trans ((le_max_left _ _).trans hβ)
  let η : ℝ := C * Real.exp (-δ * β)
  have hη64 : η ≤ 1 / 64 := mul_exp_neg_le_inv_sixty_four hC hδ ((le_max_right _ _).trans hβ)
  have hs₂_η : s₂ ≤ c * η := mul_comm η c ▸ (div_le_iff₀ hc).mp ((le_max_left _ _).trans herr)
  have hs₂_c : s₂ ≤ c := by nlinarith only [hc, hs₂_η, hη64]
  have hε₂_64 : ε₂ ≤ 1 / 64 := ((le_max_right _ _).trans herr).trans hη64
  obtain ⟨hg_int, htail_up⟩ := tail_integral_le_six_mul β hc hs₂ hs₂_c hε₂ hε₂_64
    hg_bounds hg_anti (fun t ht ↦ hg_cal ▸ hg_upper t ht c hc.le)
  refine ⟨hg_int, ?_⟩
  let ρ₀ : ℝ := min (δ / 3) (1 / 2)
  let E₀ : ℝ := C₀ * β * Real.exp (-ρ₀ * β)
  have hpt : ∀ t ≥ 0, |g t - Real.exp (-t / c)| ≤ E₀ := fun t ht ↦ by
    have h := hexp_approx ((le_max_left _ _).trans hβ) hc hs₂ hε₂ hg_bounds hg_anti hg_cal
      hg_upper hg_lower herr (t / c) (div_nonneg ht hc.le)
    rwa [mul_div_cancel₀ t hc.ne', show -(t / c) = -t / c by ring] at h
  let M : ℕ := ⌈2 * β⌉₊
  let T : ℝ := (M : ℝ) * (2 * c)
  have hM_ge : 2 * β ≤ (M : ℝ) := Nat.le_ceil (2 * β)
  have hM_le : (M : ℝ) ≤ 3 * β := by
    linarith only [(Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * β)).le, hβ1]
  have hT0 : 0 ≤ T := by positivity
  have hT_le : T ≤ 6 * β * c := by dsimp [T]; nlinarith only [hc, hM_le]
  have hsplit := setIntegral_Ici_split_Ico hT0 hg_int
  have hh_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t / c)) (Set.Ico 0 T) :=
    ((by fun_prop : Continuous (fun t : ℝ ↦ Real.exp (-t / c))).integrableOn_Icc).mono_set
      Set.Ico_subset_Icc_self
  have hg_Ico : IntegrableOn g (Set.Ico 0 T) := hg_int.mono_set fun _ ht ↦ ht.1
  have hIco_up := setIntegral_Ico_le_add_const (E := E₀) hT0 hg_Ico hh_int fun t ht ↦
    by linarith only [(abs_sub_le_iff.mp (hpt t ht.1)).1]
  have hIco_low := setIntegral_Ico_ge_sub_const (E := E₀) hT0 hg_Ico hh_int fun t ht ↦
    by linarith only [(abs_sub_le_iff.mp (hpt t ht.1)).2]
  rw [integral_Ico_exp_neg_div hc hT0, neg_zero, zero_div, Real.exp_zero, sub_zero]
    at hIco_up hIco_low
  have htail_nn : 0 ≤ ∫ t in Set.Ici T, g t :=
    setIntegral_nonneg measurableSet_Ici fun t ht ↦ (hg_bounds t (hT0.trans ht)).1
  have hexp_T : Real.exp (-T / c) ≤ Real.exp (-(1 / 2) * β) := by
    rw [neg_div, show T / c = 2 * (M : ℝ) by dsimp [T]; field_simp [hc.ne']]
    exact Real.exp_le_exp.mpr (by linarith only [hM_ge, hβ1])
  have hTE₀ : T * E₀ ≤ 6 * C₀ * c * (β ^ 2 * Real.exp (-ρ₀ * β)) :=
    (mul_le_mul_of_nonneg_right hT_le (by positivity : 0 ≤ E₀)).trans_eq (by dsimp [E₀]; ring)
  have htail_ρ : 6 * c * Real.exp (-(1 / 2) * β) ≤ 6 * c * (β ^ 2 * Real.exp (-ρ₀ * β)) :=
    mul_le_mul_of_nonneg_left (mono_exp (k := 2) hβ1 (min_le_right (δ / 3) (1 / 2)))
      (by positivity)
  have hexp_c_ρ : c * Real.exp (-T / c) ≤ 6 * c * (β ^ 2 * Real.exp (-ρ₀ * β)) :=
    ((mul_le_mul_of_nonneg_left hexp_T hc.le).trans
      (by linarith [mul_pos hc (Real.exp_pos (-(1 / 2) * β))])).trans htail_ρ
  rw [meanSurvival_apply, show (6 * C₀ + 6) * β ^ 2 * Real.exp (-ρ₀ * β) =
    (6 * C₀ + 6) * (β ^ 2 * Real.exp (-ρ₀ * β)) by ring]
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · rw [div_sub_one hc.ne', div_le_iff₀ hc, hsplit]
    have hnn : 0 ≤ c * Real.exp (-T / c) := by positivity
    linarith only [hIco_up, htail_up, hTE₀, htail_ρ, hnn]
  · rw [one_sub_div hc.ne', div_le_iff₀ hc, hsplit]
    linarith only [hIco_low, htail_nn, hTE₀, hexp_c_ρ]

private lemma abs_exp_neg_mul_sub_exp_neg_le {r t : ℝ} (hr : 1 / 2 ≤ r) (ht : 0 ≤ t) :
    |Real.exp (-(r * t)) - Real.exp (-t)| ≤ 2 * |r - 1| := by
  have ht_exp : t * Real.exp (-(t / 2)) ≤ 2 := by
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (t / 2)] : t / 2 ≤ Real.exp (t / 2))
      (Real.exp_nonneg (-(t / 2)))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith only [hmul]
  let a : ℝ := min (r * t) t
  let b : ℝ := max (r * t) t
  have ha_ge : t / 2 ≤ a := le_min (by nlinarith only [hr, ht]) (by linarith only [ht])
  have hab : a ≤ b := min_le_max
  have habs_eq : |Real.exp (-(r * t)) - Real.exp (-t)| = Real.exp (-a) - Real.exp (-b) := by
    rcases le_total (r * t) t with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h)))]
      simp [a, b, min_eq_left h, max_eq_right h]
    · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg h))), neg_sub]
      simp [a, b, min_eq_right h, max_eq_left h]
  have hba : b - a = |r - 1| * t := by
    rcases le_total r 1 with h | h
    · have hrt : r * t ≤ t := by nlinarith only [h, ht]
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      simp only [a, b, min_eq_left hrt, max_eq_right hrt]; ring
    · have hrt : t ≤ r * t := by nlinarith only [h, ht]
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      simp only [a, b, min_eq_right hrt, max_eq_left hrt]; ring
  have hexp_a : Real.exp (-a) ≤ Real.exp (-(t / 2)) := Real.exp_le_exp.mpr (by linarith)
  have h1_le : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith [Real.add_one_le_exp (-(b - a))]
  have h1_nn : 0 ≤ 1 - Real.exp (-(b - a)) := by
    linarith [Real.exp_zero, Real.exp_le_exp.mpr (by linarith only [hab] : -(b - a) ≤ 0)]
  rw [habs_eq, show Real.exp (-a) - Real.exp (-b) =
    Real.exp (-a) * (1 - Real.exp (-(b - a))) by rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
  exact ((mul_le_mul hexp_a h1_le h1_nn (Real.exp_nonneg _)).trans_eq
    (by rw [hba]; ring : Real.exp (-(t / 2)) * (b - a) = (t * Real.exp (-(t / 2))) * |r - 1|)).trans
    (mul_le_mul_of_nonneg_right ht_exp (abs_nonneg _))

private lemma sq_mul_exp_neg_le {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 ≤ β) :
    β ^ 2 * Real.exp (-(ρ / 2) * β) ≤ 16 / ρ ^ 2 := by
  have h1 : (ρ / 4) * β ≤ Real.exp ((ρ / 4) * β) :=
    by linarith [Real.add_one_le_exp ((ρ / 4) * β)]
  have hsq : ((ρ / 4) * β) ^ 2 ≤ Real.exp ((ρ / 2) * β) := by
    have hpow := pow_le_pow_left₀ (by positivity) h1 2
    rwa [← Real.exp_nat_mul, show (2 : ℕ) * ((ρ / 4) * β) = (ρ / 2) * β by push_cast; ring] at hpow
  have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg (-(ρ / 2) * β))
  rw [← Real.exp_add, show (ρ / 2) * β + -(ρ / 2) * β = 0 by ring, Real.exp_zero] at hmul
  rw [le_div_iff₀ (by positivity : 0 < ρ ^ 2)]; nlinarith only [hmul]

private lemma basin_single_mean_bounds {g Gu : ℝ → ℝ} {c s₂ ε₂ η κ β E₀ E_g : ℝ}
    (hc : 0 < c) (hs₂ : 0 ≤ s₂) (hε₂ : 0 ≤ ε₂) (hη0 : 0 ≤ η) (hη64 : η ≤ 1 / 64)
    (hs₂_η : s₂ ≤ c * η) (hε₂_η : ε₂ ≤ η) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hβ1 : 1 ≤ β) (hE₀ : 0 ≤ E₀) (hEg0 : 0 ≤ E_g)
    (hg_int : IntegrableOn g (Set.Ici 0))
    (hg_pt : ∀ z ≥ 0, |g (c * z) - Real.exp (-z)| ≤ E₀)
    (hg_mean : |meanSurvival g / c - 1| ≤ E_g)
    (hGu_bounds : ∀ t ≥ 0, 0 ≤ Gu t ∧ Gu t ≤ 1)
    (hGu_anti : AntitoneOn Gu (Set.Ici 0))
    (hGu_upper : ∀ t ≥ 0, Gu (s₂ + t) ≤ ε₂ + g t)
    (hGu_step : ∀ t ≥ 0, Gu (t + c + s₂) ≤ Gu t * (Real.exp (-1) + ε₂))
    (hGu_lower : ∀ t ≥ 0, (1 - κ) * g t ≤ Gu t) :
    IntegrableOn Gu (Set.Ici 0) ∧
      meanSurvival Gu / c - 1 ≤ 19 * (β * η) + 6 * (β * E₀) + 6 * Real.exp (-(1 / 2) * β) ∧
      1 - meanSurvival Gu / c ≤ κ + E_g := by
  have hs₂_c : s₂ ≤ c := by nlinarith only [hc, hs₂_η, hη64]
  obtain ⟨hGu_int, htail_up⟩ := tail_integral_le_six_mul β hc hs₂ hs₂_c hε₂ (hε₂_η.trans hη64)
    hGu_bounds hGu_anti hGu_step
  refine ⟨hGu_int, ?_, ?_⟩
  · let M : ℕ := ⌈2 * β⌉₊
    let T : ℝ := (M : ℝ) * (2 * c)
    have hM_ge : 2 * β ≤ (M : ℝ) := Nat.le_ceil (2 * β)
    have hM_le : (M : ℝ) ≤ 3 * β := by
      linarith only [(Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * β)).le, hβ1]
    have hs₂_T : s₂ ≤ T := by dsimp [T]; nlinarith only [hc, hs₂_c, hM_ge, hβ1]
    have hT0 : 0 ≤ T := hs₂.trans hs₂_T
    have hT_le : T ≤ 6 * β * c := by dsimp [T]; nlinarith only [hc, hM_le]
    have hsplit1 := setIntegral_Ici_split_Ico hT0 hGu_int
    have hsplit2 : ∫ t in Set.Ico 0 T, Gu t =
        (∫ t in Set.Ico 0 s₂, Gu t) + ∫ t in Set.Ico s₂ T, Gu t := by
      rw [← Set.Ico_union_Ico_eq_Ico hs₂ hs₂_T]
      exact setIntegral_union (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_le_of_gt hx₁.2 hx₂.1)
        measurableSet_Ico (hGu_int.mono_set fun _ ht ↦ ht.1)
        (hGu_int.mono_set fun _ ht ↦ hs₂.trans ht.1)
    have hIco1 : ∫ t in Set.Ico 0 s₂, Gu t ≤ c * (β * η) := by
      have h0 := setIntegral_Ico_le_add_const (E := 1) hs₂ (hGu_int.mono_set fun _ ht ↦ ht.1)
        integrableOn_zero fun t ht ↦ by simpa using (hGu_bounds t ht.1).2
      simp only [integral_zero, zero_add, sub_zero, mul_one] at h0
      exact h0.trans (hs₂_η.trans (mul_le_mul_of_nonneg_left (by nlinarith only [hβ1, hη0]) hc.le))
    have hh_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t / c)) (Set.Ico s₂ T) :=
      ((by fun_prop : Continuous (fun t : ℝ ↦ Real.exp (-t / c))).integrableOn_Icc).mono_set
        Set.Ico_subset_Icc_self
    have hpt_mid : ∀ t ∈ Set.Ico s₂ T, Gu t ≤ Real.exp (-t / c) + (3 * η + E₀) := by
      intro t ht
      have hts : 0 ≤ t - s₂ := sub_nonneg.mpr ht.1
      have h1 : Gu t ≤ ε₂ + g (t - s₂) := by simpa [add_sub_cancel] using hGu_upper (t - s₂) hts
      have h2 : g (t - s₂) ≤ Real.exp (-((t - s₂) / c)) + E₀ := by
        have hp := (abs_sub_le_iff.mp (hg_pt ((t - s₂) / c) (div_nonneg hts hc.le))).1
        rw [mul_div_cancel₀ _ hc.ne'] at hp; linarith only [hp]
      have h3 : Real.exp (-((t - s₂) / c)) - Real.exp (-t / c) ≤ 2 * η := by
        rw [show Real.exp (-((t - s₂) / c)) - Real.exp (-t / c) =
          Real.exp (-t / c) * (Real.exp (s₂ / c) - 1) by
            rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf]
        have hexp_t : Real.exp (-t / c) ≤ 1 := by
          rw [← Real.exp_zero]
          exact Real.exp_le_exp.mpr (by
            have : 0 ≤ t / c := div_nonneg (hs₂.trans ht.1) hc.le
            linarith [show -t / c = -(t / c) by ring])
        have hsc0 : 0 ≤ s₂ / c := div_nonneg hs₂ hc.le
        have hsc_η : s₂ / c ≤ η := (div_le_iff₀ hc).mpr (by linarith only [hs₂_η])
        have hexp_s : Real.exp (s₂ / c) - 1 ≤ 2 * η :=
          (exp_sub_one_le_two_mul hsc0 (hsc_η.trans (by linarith only [hη64]))).trans
            (by linarith only [hsc_η])
        exact (mul_le_mul hexp_t hexp_s (by linarith [Real.add_one_le_exp (s₂ / c)])
          zero_le_one).trans (by linarith)
      linarith only [h1, h2, h3, hε₂_η]
    have hIco2 := setIntegral_Ico_le_add_const (E := 3 * η + E₀) hs₂_T
      (hGu_int.mono_set fun _ ht ↦ hs₂.trans ht.1) hh_int hpt_mid
    rw [integral_Ico_exp_neg_div hc hs₂_T] at hIco2
    have hexp_s₂ : Real.exp (-s₂ / c) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by
        have : 0 ≤ s₂ / c := div_nonneg hs₂ hc.le
        linarith [show -s₂ / c = -(s₂ / c) by ring])
    have hc_part : c * (Real.exp (-s₂ / c) - Real.exp (-T / c)) ≤ c := by
      nlinarith only [hc, hexp_s₂, Real.exp_nonneg (-T / c)]
    have herr_part : (T - s₂) * (3 * η + E₀) ≤ 6 * c * (3 * (β * η) + β * E₀) :=
      (mul_le_mul_of_nonneg_right (by linarith only [hT_le, hs₂] : T - s₂ ≤ 6 * β * c)
        (by positivity)).trans_eq (by ring)
    rw [meanSurvival_apply, div_sub_one hc.ne', div_le_iff₀ hc, hsplit1, hsplit2]
    linarith only [hIco1, hIco2, hc_part, herr_part, htail_up]
  · have hmono : (1 - κ) * meanSurvival g ≤ meanSurvival Gu := by
      rw [meanSurvival_apply, meanSurvival_apply, ← integral_const_mul]
      exact setIntegral_mono_on (hg_int.const_mul (1 - κ)) hGu_int measurableSet_Ici hGu_lower
    have hg_low : c * (1 - E_g) ≤ meanSurvival g := by
      have h := (abs_sub_le_iff.mp hg_mean).2
      rw [one_sub_div hc.ne', div_le_iff₀ hc] at h; linarith only [h]
    have hprod : c * (1 - κ - E_g) ≤ (1 - κ) * (c * (1 - E_g)) := by
      have hnn : 0 ≤ c * (κ * E_g) := by positivity
      linarith [show (1 - κ) * (c * (1 - E_g)) = c * (1 - κ - E_g) + c * (κ * E_g) by ring]
    have hGu_low : c * (1 - κ - E_g) ≤ meanSurvival Gu :=
      hprod.trans ((mul_le_mul_of_nonneg_left hg_low (sub_nonneg.mpr hκ1)).trans hmono)
    rw [one_sub_div hc.ne', div_le_iff₀ hc]; linarith only [hGu_low]

/-- Quantitative metastability survival and mean-ratio theorem for a basin-indexed family of
survival functions $G : B \to \mathbb{R} \to \mathbb{R}$ sandwiched against a calibrated
almost-multiplicative reference survival function $g : \mathbb{R} \to \mathbb{R}$. For any
$C, \delta, K, \theta > 0$, there exist $\beta_0 \ge 1$ and $K' > 0$ depending only on
$(C, \delta, K, \theta)$ such that for all $\beta \ge \beta_0$, both $g$ and every $G(u)$ are
integrable on $[0,\infty)$ with strictly positive mean survival close to $c$, each rescaled
survival profile $t \mapsto G(u)(\mathrm{meanSurvival}(G(u))\,t)$ is uniformly close to $e^{-t}$,
and all pairwise mean-survival ratios across $B$ are close to $1$. -/
theorem approx_exp_and_mean_ratio_of_basin_sandwich {C δ K θ : ℝ}
    (hC : 0 < C) (hδ : 0 < δ) (hK : 0 < K) (hθ : 0 < θ) :
    ∃ β₀ : ℝ, 1 ≤ β₀ ∧ ∃ K' : ℝ, 0 < K' ∧
      ∀ {β : ℝ}, β₀ ≤ β →
      ∀ {B : Type*} {g : ℝ → ℝ} {G : B → ℝ → ℝ} {c s₂ ε₂ : ℝ},
        0 < c → 0 ≤ s₂ → 0 ≤ ε₂ →
        (∀ t ≥ 0, 0 ≤ g t ∧ g t ≤ 1) →
        AntitoneOn g (Set.Ici 0) →
        g c = Real.exp (-1) →
        (∀ t₁ ≥ 0, ∀ t₂ ≥ 0, g (t₁ + t₂ + s₂) ≤ g t₁ * (g t₂ + ε₂)) →
        (∀ t₁ ≥ 0, ∀ t₂ ≥ 0, (g (t₁ + s₂) - ε₂ * g t₁) * g t₂ ≤ g (t₁ + t₂)) →
        max (s₂ / c) ε₂ ≤ C * Real.exp (-δ * β) →
        (∀ u : B, ∀ t ≥ 0, 0 ≤ G u t ∧ G u t ≤ 1) →
        (∀ u : B, AntitoneOn (G u) (Set.Ici 0)) →
        (∀ u : B, ∀ t ≥ 0, G u (s₂ + t) ≤ ε₂ + g t) →
        (∀ u : B, ∀ t ≥ 0, G u (t + c + s₂) ≤ G u t * (Real.exp (-1) + ε₂)) →
        (∀ u : B, ∀ t ≥ 0, (1 - ε₂ - K * Real.exp (-θ * β)) * g t ≤ G u t) →
        IntegrableOn g (Set.Ici 0) ∧
          (∀ u : B, IntegrableOn (G u) (Set.Ici 0) ∧ 0 < meanSurvival (G u)) ∧
          (∀ u : B,
            |meanSurvival (G u) / c - 1| ≤
              K' * β ^ 3 * Real.exp (-min (min (δ / 3) (1 / 2)) θ * β)) ∧
          (∀ u : B, ∀ t ≥ 0,
            |G u (meanSurvival (G u) * t) - Real.exp (-t)| ≤
              K' * β ^ 3 * Real.exp (-min (min (δ / 3) (1 / 2)) θ * β)) ∧
          (∀ u v : B,
            |meanSurvival (G u) / meanSurvival (G v) - 1| ≤
              K' * β ^ 3 * Real.exp (-min (min (δ / 3) (1 / 2)) θ * β)) := by
  obtain ⟨β₁, hβ₁, C₀, hC₀, hexp_g⟩ := approx_exp_of_almost_multiplicative hC hδ
  obtain ⟨β₂, hβ₂, C_g, hC_g, hmean_g⟩ := approx_meanSurvival_of_almost_multiplicative hC hδ
  let ρ₀ : ℝ := min (δ / 3) (1 / 2)
  let ρ : ℝ := min ρ₀ θ
  have hρ : 0 < ρ := lt_min (lt_min (by positivity) (by norm_num)) hθ
  let C_m : ℝ := 19 * C + K + 6 * C₀ + 6 + C_g
  have hC_m : 0 < C_m := by positivity
  let M₂ : ℝ := max 1 (32 * C_m / ρ ^ 2)
  have hM₂ : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let β_logs : ℝ := max (max (Real.log (64 * C) / δ) (Real.log (64 * K) / θ))
    (2 * Real.log M₂ / ρ)
  let β₀ : ℝ := max (max β₁ β₂) β_logs
  let K' : ℝ := 3 * C + K + C₀ + 4 * C_m
  refine ⟨β₀, hβ₁.trans ((le_max_left _ _).trans (le_max_left _ _)), K', by positivity, ?_⟩
  intro β hβ B g G c s₂ ε₂ hc hs₂ hε₂ hg_bounds hg_anti hg_cal hg_upper hg_lower herr
    hG_bounds hG_anti hG_upper hG_step hG_lower
  have hβ_12 : max β₁ β₂ ≤ β := (le_max_left _ _).trans hβ
  have hβ_logs : β_logs ≤ β := (le_max_right _ _).trans hβ
  have hβ1 : 1 ≤ β := hβ₁.trans ((le_max_left _ _).trans hβ_12)
  have hρ_δ : ρ ≤ δ := (min_le_left _ _).trans ((min_le_left _ _).trans (by linarith))
  have hρ_half : ρ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  let η : ℝ := C * Real.exp (-δ * β)
  have hη0 : 0 ≤ η := by positivity
  have hη64 : η ≤ 1 / 64 := mul_exp_neg_le_inv_sixty_four hC hδ
    (((le_max_left _ _).trans (le_max_left _ _)).trans hβ_logs)
  have hK64 : K * Real.exp (-θ * β) ≤ 1 / 64 := mul_exp_neg_le_inv_sixty_four hK hθ
    (((le_max_right _ _).trans (le_max_left _ _)).trans hβ_logs)
  have hs₂_η : s₂ ≤ c * η := mul_comm η c ▸ (div_le_iff₀ hc).mp ((le_max_left _ _).trans herr)
  have hε₂_η : ε₂ ≤ η := (le_max_right _ _).trans herr
  let κ : ℝ := ε₂ + K * Real.exp (-θ * β)
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := by linarith only [hε₂_η, hη64, hK64]
  let E₀ : ℝ := C₀ * β * Real.exp (-ρ₀ * β)
  let E_g : ℝ := C_g * β ^ 2 * Real.exp (-ρ₀ * β)
  obtain ⟨hg_int, hg_mean⟩ := hmean_g ((le_max_right _ _).trans hβ_12) hc hs₂ hε₂ hg_bounds
    hg_anti hg_cal hg_upper hg_lower herr
  have hg_pt : ∀ z ≥ 0, |g (c * z) - Real.exp (-z)| ≤ E₀ :=
    hexp_g ((le_max_left _ _).trans hβ_12) hc hs₂ hε₂ hg_bounds hg_anti hg_cal
      hg_upper hg_lower herr
  let P₂ : ℝ := β ^ 2 * Real.exp (-ρ * β)
  let P₃ : ℝ := β ^ 3 * Real.exp (-ρ * β)
  have hP₂_nn : 0 ≤ P₂ := by positivity
  let E_m : ℝ := C_m * P₂
  have hEm_half : E_m ≤ 1 / 2 := by
    have hsq := sq_mul_exp_neg_le hρ (zero_le_one.trans hβ1)
    have hlog : Real.log M₂ ≤ (ρ / 2) * β := by
      linarith only [(div_le_iff₀ hρ).mp ((le_max_right _ _).trans hβ_logs)]
    have hexp2 : Real.exp (-(ρ / 2) * β) ≤ ρ ^ 2 / (32 * C_m) := by
      have h1 : Real.exp (-(ρ / 2) * β) ≤ M₂⁻¹ := by
        rw [← Real.exp_log hM₂, ← Real.exp_neg]
        exact Real.exp_le_exp.mpr (by linarith only [hlog])
      have h2 := inv_anti₀ (by positivity : 0 < 32 * C_m / ρ ^ 2)
        (le_max_right 1 (32 * C_m / ρ ^ 2))
      exact h1.trans (by simpa [inv_div] using h2)
    calc
      E_m = C_m * (β ^ 2 * Real.exp (-(ρ / 2) * β)) * Real.exp (-(ρ / 2) * β) := by
        dsimp [E_m, P₂]
        rw [show -ρ * β = -(ρ / 2) * β + -(ρ / 2) * β by ring, Real.exp_add]; ring
      _ ≤ C_m * (16 / ρ ^ 2) * (ρ ^ 2 / (32 * C_m)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq hC_m.le) hexp2 (Real.exp_nonneg _) (by positivity)
      _ = 1 / 2 := by field_simp [hρ.ne', hC_m.ne']; norm_num
  have hGu_all : ∀ u : B, IntegrableOn (G u) (Set.Ici 0) ∧
      |meanSurvival (G u) / c - 1| ≤ E_m ∧ 1 / 2 ≤ meanSurvival (G u) / c ∧
      0 < meanSurvival (G u) := by
    intro u
    have hlow' : ∀ t ≥ 0, (1 - κ) * g t ≤ G u t := fun t ht ↦ by
      linarith [hG_lower u t ht, show 1 - ε₂ - K * Real.exp (-θ * β) = 1 - κ by dsimp [κ]; ring]
    obtain ⟨hu_int, hu_up, hu_low⟩ := basin_single_mean_bounds hc hs₂ hε₂ hη0 hη64 hs₂_η hε₂_η
      hκ0 hκ1 hβ1 (by positivity) (by positivity) hg_int hg_pt hg_mean
      (hG_bounds u) (hG_anti u) (hG_upper u) (hG_step u) hlow'
    have h1 : β * η ≤ C * P₂ := by
      rw [show β * η = C * (β ^ 1 * Real.exp (-δ * β)) by dsimp [η]; ring]
      exact mul_le_mul_of_nonneg_left (mono_pow_exp hβ1 hρ_δ (by omega)) hC.le
    have h2 : β * E₀ ≤ C₀ * P₂ := by
      rw [show β * E₀ = C₀ * (β ^ 2 * Real.exp (-ρ₀ * β)) by dsimp [E₀]; ring]
      exact mul_le_mul_of_nonneg_left (mono_pow_exp hβ1 (min_le_left ρ₀ θ) le_rfl) hC₀.le
    have h3 : Real.exp (-(1 / 2) * β) ≤ P₂ := mono_exp (k := 2) hβ1 hρ_half
    have h4 : κ ≤ (C + K) * P₂ := by
      have ha : ε₂ ≤ C * P₂ := hε₂_η.trans
        (mul_le_mul_of_nonneg_left (mono_exp (k := 2) hβ1 hρ_δ) hC.le)
      have hb : K * Real.exp (-θ * β) ≤ K * P₂ :=
        mul_le_mul_of_nonneg_left (mono_exp (k := 2) hβ1 (min_le_right ρ₀ θ)) hK.le
      dsimp [κ]; linarith only [ha, hb]
    have h5 : E_g ≤ C_g * P₂ := by
      rw [show E_g = C_g * (β ^ 2 * Real.exp (-ρ₀ * β)) by dsimp [E_g]; ring]
      exact mul_le_mul_of_nonneg_left (mono_pow_exp (j := 2) (k := 2) hβ1 (min_le_left ρ₀ θ) le_rfl)
        hC_g.le
    have habs_u : |meanSurvival (G u) / c - 1| ≤ E_m := by
      refine abs_sub_le_iff.mpr ⟨?_, ?_⟩ <;>
        (dsimp [E_m, C_m]; linarith only [hu_up, hu_low, h1, h2, h3, h4, h5,
          mul_nonneg hC.le hP₂_nn, mul_nonneg hK.le hP₂_nn, mul_nonneg hC₀.le hP₂_nn,
          mul_nonneg hC_g.le hP₂_nn, hP₂_nn])
    have hge_half : 1 / 2 ≤ meanSurvival (G u) / c :=
      by linarith only [(abs_sub_le_iff.mp habs_u).2, hEm_half]
    exact ⟨hu_int, habs_u, hge_half, by linarith only [(le_div_iff₀ hc).mp hge_half, hc]⟩
  have hR_bound : 2 * η + κ + E₀ + 4 * E_m ≤ K' * P₃ := by
    have hη_3 : η ≤ C * P₃ := mul_le_mul_of_nonneg_left (mono_exp (k := 3) hβ1 hρ_δ) hC.le
    have hκ_3 : κ ≤ (C + K) * P₃ := by
      have hb : K * Real.exp (-θ * β) ≤ K * P₃ :=
        mul_le_mul_of_nonneg_left (mono_exp (k := 3) hβ1 (min_le_right ρ₀ θ)) hK.le
      dsimp [κ]; linarith only [hε₂_η, hη_3, hb]
    have hE₀_3 : E₀ ≤ C₀ * P₃ := by
      rw [show E₀ = C₀ * (β ^ 1 * Real.exp (-ρ₀ * β)) by dsimp [E₀]; ring]
      exact mul_le_mul_of_nonneg_left (mono_pow_exp hβ1 (min_le_left ρ₀ θ) (by omega)) hC₀.le
    have hEm_3 : E_m ≤ C_m * P₃ :=
      mul_le_mul_of_nonneg_left (mono_pow_exp (j := 2) (k := 3) hβ1 le_rfl (by omega)) hC_m.le
    dsimp [K']; linarith only [hη_3, hκ_3, hE₀_3, hEm_3]
  have hRHS_eq : K' * P₃ = K' * β ^ 3 * Real.exp (-ρ * β) := by dsimp [P₃]; ring
  refine ⟨hg_int, fun u ↦ ⟨(hGu_all u).1, (hGu_all u).2.2.2⟩, fun u ↦ ?_, fun u t ht ↦ ?_,
    fun u v ↦ ?_⟩
  · exact ((hGu_all u).2.1.trans (by
      linarith only [hR_bound, hη0, hκ0, show 0 ≤ E₀ by positivity,
        show 0 ≤ E_m by positivity])).trans_eq hRHS_eq
  · obtain ⟨_, hu_abs, hu_half, hu_pos⟩ := hGu_all u
    let m_u : ℝ := meanSurvival (G u)
    let r : ℝ := m_u / c
    have hmu_eq : m_u * t = c * (r * t) := by dsimp [r]; field_simp [hc.ne']
    have hrt0 : 0 ≤ r * t := mul_nonneg (by linarith only [hu_half]) ht
    have hexp_rt := abs_exp_neg_mul_sub_exp_neg_le hu_half ht
    have hlow_diff : Real.exp (-t) - G u (m_u * t) ≤ κ + E₀ + 2 * E_m := by
      have h1 : (1 - κ) * g (m_u * t) ≤ G u (m_u * t) := by
        linarith [hG_lower u (m_u * t) (mul_nonneg hu_pos.le ht),
          show 1 - ε₂ - K * Real.exp (-θ * β) = 1 - κ by dsimp [κ]; ring]
      have h2 : Real.exp (-(r * t)) - E₀ ≤ g (m_u * t) := by
        rw [hmu_eq]; linarith only [(abs_sub_le_iff.mp (hg_pt (r * t) hrt0)).2]
      have h3 : Real.exp (-(r * t)) - κ - E₀ ≤ (1 - κ) * (Real.exp (-(r * t)) - E₀) := by
        have hexp_le1 : Real.exp (-(r * t)) ≤ 1 := by
          rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith only [hrt0])
        nlinarith only [hκ0, hκ1, hexp_le1, show 0 ≤ E₀ by positivity]
      have hGu_ge := h3.trans ((mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hκ1)).trans h1)
      linarith only [hGu_ge, (abs_sub_le_iff.mp hexp_rt).2, hu_abs]
    have hup_diff : G u (m_u * t) - Real.exp (-t) ≤ 2 * η + E₀ + 2 * E_m := by
      rcases lt_or_ge (m_u * t) s₂ with hlt | hge
      · have hcu : (c / 2) * t ≤ m_u * t :=
          mul_le_mul_of_nonneg_right (by linarith [(le_div_iff₀ hc).mp hu_half]) ht
        have ht_2η : t ≤ 2 * η := by nlinarith only [hc, hcu, hlt, hs₂_η]
        have hGu_1 : G u (m_u * t) ≤ 1 := (hG_bounds u _ (mul_nonneg hu_pos.le ht)).2
        linarith only [ht_2η, hGu_1, Real.add_one_le_exp (-t),
          show 0 ≤ E₀ by positivity, show 0 ≤ E_m by positivity]
      · let x : ℝ := m_u * t - s₂
        have hx0 : 0 ≤ x := sub_nonneg.mpr hge
        have h1 : G u (m_u * t) ≤ ε₂ + g (c * (x / c)) := by
          rw [mul_div_cancel₀ x hc.ne']; simpa [x, add_sub_cancel] using hG_upper u x hx0
        have h2 : g (c * (x / c)) ≤ Real.exp (-(x / c)) + E₀ := by
          linarith only [(abs_sub_le_iff.mp (hg_pt (x / c) (div_nonneg hx0 hc.le))).1]
        have h3 : |Real.exp (-(x / c)) - Real.exp (-(r * t))| ≤ η := by
          refine (abs_exp_neg_sub_exp_neg_le (div_nonneg hx0 hc.le) hrt0).trans ?_
          rw [show x / c - r * t = -(s₂ / c) by dsimp [x, r]; field_simp [hc.ne']; ring,
            abs_neg, abs_of_nonneg (div_nonneg hs₂ hc.le)]
          exact (div_le_iff₀ hc).mpr (by linarith only [hs₂_η])
        linarith only [h1, h2, (abs_sub_le_iff.mp h3).1, (abs_sub_le_iff.mp hexp_rt).1,
          hu_abs, hε₂_η]
    have habs : |G u (m_u * t) - Real.exp (-t)| ≤ 2 * η + κ + E₀ + 4 * E_m :=
      abs_sub_le_iff.mpr ⟨by linarith only [hup_diff, hκ0, show 0 ≤ E_m by positivity],
        by linarith only [hlow_diff, hη0, show 0 ≤ E_m by positivity]⟩
    exact (habs.trans hR_bound).trans_eq hRHS_eq
  · have hu_abs := (hGu_all u).2.1
    obtain ⟨_, hv_abs, hv_half, hv_pos⟩ := hGu_all v
    rw [show meanSurvival (G u) / meanSurvival (G v) - 1 =
      ((meanSurvival (G u) / c - 1) - (meanSurvival (G v) / c - 1)) /
        (meanSurvival (G v) / c) by field_simp [hc.ne', hv_pos.ne']; ring,
      abs_div, abs_of_pos (by linarith only [hv_half] : 0 < meanSurvival (G v) / c)]
    have hnum : |(meanSurvival (G u) / c - 1) - (meanSurvival (G v) / c - 1)| ≤ 2 * E_m :=
      ((abs_sub _ _).trans (add_le_add hu_abs hv_abs)).trans_eq (by ring)
    have hdiv : |(meanSurvival (G u) / c - 1) - (meanSurvival (G v) / c - 1)| /
        (meanSurvival (G v) / c) ≤ (2 * E_m) / (1 / 2) :=
      (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) hv_half).trans
        (div_le_div_of_nonneg_right hnum (by norm_num))
    exact ((hdiv.trans_eq (by ring : (2 * E_m) / (1 / 2) = 4 * E_m)).trans
      (by linarith only [hR_bound, hη0, hκ0, show 0 ≤ E₀ by positivity])).trans_eq hRHS_eq

/-! ### Benchmark exponential profile and sharpness counterexample -/

/-- Canonical unit-rate exponential survival function equal to $e^{-t}$ on $[0,\infty)$ and $1$
on $(-\infty, 0)$. -/
noncomputable def expSurvival (t : ℝ) : ℝ :=
  if 0 ≤ t then Real.exp (-t) else 1

/-- Unapplied unfolding formula for `ProbabilityTheory.expSurvival`. -/
theorem expSurvival_def :
    expSurvival = fun t : ℝ ↦ if 0 ≤ t then Real.exp (-t) else 1 := by
  unfold expSurvival; rfl

/-- Evaluation formula for `ProbabilityTheory.expSurvival`. -/
@[simp, grind =]
theorem expSurvival_apply (t : ℝ) :
    expSurvival t = if 0 ≤ t then Real.exp (-t) else 1 := by
  unfold expSurvival; rfl

private lemma antitoneOn_expSurvival : AntitoneOn expSurvival (Set.Ici 0) :=
  fun a ha b hb hab ↦ by
    simp only [expSurvival_apply, Set.mem_Ici] at ha hb ⊢
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h, ite_eq_left_iff.mpr fun h ↦ absurd hb h]
    exact Real.exp_le_exp.mpr (neg_le_neg hab)

private lemma geom_expSurvival (m : ℕ) : expSurvival ((m : ℝ) * 1) ≤ Real.exp (-1) ^ m := by
  rw [mul_one, expSurvival_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Nat.cast_nonneg m) h,
    ← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr (by linarith)

private lemma integrableOn_expSurvival : IntegrableOn expSurvival (Set.Ici 0) :=
  integrableOn_of_geometric_step_decay zero_lt_one (Real.exp_nonneg (-1))
    (by linarith [exp_neg_one_le_four_ninths])
    (fun t ht ↦ by rw [expSurvival_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]; positivity)
    antitoneOn_expSurvival geom_expSurvival

/-- The canonical exponential survival function `ProbabilityTheory.expSurvival` has unit
`ProbabilityTheory.meanSurvival`. -/
theorem meanSurvival_expSurvival : meanSurvival expSurvival = 1 := by
  have hbd : ∀ M : ℕ, |meanSurvival expSurvival - 1| ≤ 2 * Real.exp (-(M : ℝ)) := fun M ↦ by
    have hsplit := setIntegral_Ici_split_Ico (Nat.cast_nonneg M) integrableOn_expSurvival
    have hIco : ∫ t in Set.Ico (0 : ℝ) (M : ℝ), expSurvival t = 1 - Real.exp (-(M : ℝ)) := by
      rw [setIntegral_congr_fun (g := fun t : ℝ ↦ Real.exp (-t / 1)) measurableSet_Ico fun t ht ↦
        by dsimp only; rw [expSurvival_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht.1 h, div_one],
        integral_Ico_exp_neg_div zero_lt_one (Nat.cast_nonneg M)]
      simp
    have htail_nn : 0 ≤ ∫ t in Set.Ici (M : ℝ), expSurvival t :=
      setIntegral_nonneg measurableSet_Ici fun t ht ↦ by
        rw [expSurvival_apply, ite_eq_left_iff.mpr fun h ↦ absurd ((Nat.cast_nonneg M).trans ht) h]
        positivity
    have htail_up := setIntegral_Ici_le_of_geometric_step_decay (G := expSurvival) zero_lt_one
      (Real.exp_nonneg (-1)) (by linarith [exp_neg_one_le_four_ninths])
      (fun t ht ↦ by rw [expSurvival_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]; positivity)
      antitoneOn_expSurvival geom_expSurvival M
    rw [mul_one] at htail_up
    have hpow : Real.exp (-1) ^ M = Real.exp (-(M : ℝ)) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have h2 : 1 * Real.exp (-1) ^ M / (1 - Real.exp (-1)) ≤ 2 * Real.exp (-(M : ℝ)) := by
      rw [one_mul, hpow, div_le_iff₀ (by linarith [exp_neg_one_le_four_ninths])]
      nlinarith [exp_neg_one_le_four_ninths, Real.exp_nonneg (-(M : ℝ))]
    rw [meanSurvival_apply, hsplit, hIco]
    exact abs_sub_le_iff.mpr ⟨by linarith [htail_up.trans h2, Real.exp_nonneg (-(M : ℝ))],
      by linarith [htail_nn, Real.exp_nonneg (-(M : ℝ))]⟩
  by_contra hne
  have hpos : 0 < |meanSurvival expSurvival - 1| := abs_pos.mpr (sub_ne_zero.mpr hne)
  let M : ℕ := ⌊2 / |meanSurvival expSurvival - 1|⌋₊ + 1
  have hgt : 2 < (M : ℝ) * |meanSurvival expSurvival - 1| := by
    have hlt := Nat.lt_floor_add_one (2 / |meanSurvival expSurvival - 1|)
    rw [← (show (M : ℝ) = (⌊2 / |meanSurvival expSurvival - 1|⌋₊ : ℝ) + 1 by simp [M])] at hlt
    exact (div_lt_iff₀ hpos).mp hlt
  have hM_exp : (M : ℝ) * Real.exp (-(M : ℝ)) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right
      (by linarith [Real.add_one_le_exp (M : ℝ)] : (M : ℝ) ≤ Real.exp (M : ℝ))
      (Real.exp_nonneg (-(M : ℝ)))
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  nlinarith only [hgt, hM_exp, mul_le_mul_of_nonneg_left (hbd M) (Nat.cast_nonneg M)]

/-- Exact calibration and multiplicativity benchmark for `ProbabilityTheory.expSurvival`: it
satisfies all hypotheses of the calibrated survival framework with $c = 1$, $s_2 = 0$, and
$\varepsilon_2 = 0$, and has unit `ProbabilityTheory.meanSurvival`. -/
theorem expSurvival_calibrated_multiplicative :
    expSurvival 0 = 1 ∧
      (∀ t ≥ 0, 0 ≤ expSurvival t ∧ expSurvival t ≤ 1) ∧
      AntitoneOn expSurvival (Set.Ici 0) ∧
      expSurvival 1 = Real.exp (-1) ∧
      (∀ t₁ ≥ 0, ∀ t₂ ≥ 0, expSurvival (t₁ + t₂) = expSurvival t₁ * expSurvival t₂) ∧
      IntegrableOn expSurvival (Set.Ici 0) ∧
      meanSurvival expSurvival = 1 := by
  refine ⟨by simp, fun t ht ↦ ?_, antitoneOn_expSurvival, by simp, fun t₁ ht₁ t₂ ht₂ ↦ ?_,
    integrableOn_expSurvival, meanSurvival_expSurvival⟩
  · rw [expSurvival_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    exact ⟨Real.exp_nonneg _, by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)⟩
  · simp only [expSurvival_apply, ite_eq_left_iff.mpr fun h ↦ absurd (add_nonneg ht₁ ht₂) h,
      ite_eq_left_iff.mpr fun h ↦ absurd ht₁ h, ite_eq_left_iff.mpr fun h ↦ absurd ht₂ h]
    rw [← Real.exp_add]; ring_nf

/-- Sharpness of the vanishing-lag and vanishing-error regime: there exists a step-constant
calibrated survival function $g : \mathbb{R} \to \mathbb{R}$ satisfying all structural hypotheses
of `ProbabilityTheory.approx_exp_of_almost_multiplicative` with $c = 1$, non-vanishing lag
$s_2 = 1$, and error $\varepsilon_2 = 1/2$, yet deviating from $e^{-t}$ by at least $1/3$ on
$[0,\infty)$ and having $|\mathrm{meanSurvival}(g) - 1| \ge 1/4$. -/
theorem exists_lagged_almost_multiplicative_not_approx_exp :
    ∃ g : ℝ → ℝ,
      g 0 = 1 ∧
        (∀ t ≥ 0, 0 ≤ g t ∧ g t ≤ 1) ∧
        AntitoneOn g (Set.Ici 0) ∧
        g 1 = Real.exp (-1) ∧
        (∀ t₁ ≥ 0, ∀ t₂ ≥ 0, g (t₁ + t₂ + 1) ≤ g t₁ * (g t₂ + 1 / 2)) ∧
        (∀ t₁ ≥ 0, ∀ t₂ ≥ 0, (g (t₁ + 1) - (1 / 2) * g t₁) * g t₂ ≤ g (t₁ + t₂)) ∧
        IntegrableOn g (Set.Ici 0) ∧
        (∃ t ≥ 0, 1 / 3 ≤ |g t - Real.exp (-t)|) ∧
        1 / 4 ≤ |meanSurvival g - 1| := by
  let g : ℝ → ℝ := fun t ↦ if t < 1 then 1 else if t < 2 then Real.exp (-1) else 0
  have hexp_ge_quarter : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
    have h4 : Real.exp 1 ≤ 4 := by
      have hmul := mul_le_mul exp_half_le_two exp_half_le_two (Real.exp_nonneg _) (by norm_num)
      rw [← Real.exp_add] at hmul; norm_num at hmul ⊢; exact hmul
    have hinv := inv_anti₀ (Real.exp_pos 1) h4
    rw [Real.exp_neg]; norm_num at hinv ⊢; exact hinv
  have hg_bounds : ∀ t : ℝ, 0 ≤ g t ∧ g t ≤ 1 := fun t ↦ by
    dsimp [g]; split_ifs <;> exact ⟨by positivity, by linarith [exp_neg_one_le_four_ninths]⟩
  have hg_anti : AntitoneOn g (Set.Ici 0) := fun a _ b _ hab ↦ by
    dsimp [g]; split_ifs <;> linarith [exp_neg_one_le_four_ninths, Real.exp_nonneg (-1)]
  have hg_geom : ∀ m : ℕ, g ((m : ℝ) * 1) ≤ (1 / 2 : ℝ) ^ m := fun m ↦ by
    rcases m with _ | _ | m
    · norm_num [g]
    · norm_num [g]; linarith [exp_neg_one_le_four_ninths]
    · have h2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * 1 := by push_cast; linarith
      dsimp [g]; rw [ite_eq_right_iff.mpr fun h ↦ by linarith,
        ite_eq_right_iff.mpr fun h ↦ by linarith]
      positivity
  have hg_int : IntegrableOn g (Set.Ici 0) :=
    integrableOn_of_geometric_step_decay zero_lt_one (by norm_num) (by norm_num)
      (fun t _ ↦ (hg_bounds t).1) hg_anti hg_geom
  refine ⟨g, by norm_num [g], fun t _ ↦ hg_bounds t, hg_anti, by norm_num [g], ?_, ?_,
    hg_int, ⟨1 / 2, by norm_num, ?_⟩, ?_⟩
  · intro t₁ ht₁ t₂ ht₂
    rcases lt_or_ge (t₁ + t₂) 1 with hlt | hge
    · have h_lhs : g (t₁ + t₂ + 1) = Real.exp (-1) := by
        dsimp [g]; rw [ite_eq_right_iff.mpr fun h ↦ by linarith,
          ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h]
      have h_t1 : g t₁ = 1 := by dsimp [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h
      have h_t2 : g t₂ = 1 := by dsimp [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd (by linarith) h
      rw [h_lhs, h_t1, h_t2]; linarith [exp_neg_one_le_four_ninths]
    · have h_lhs : g (t₁ + t₂ + 1) = 0 := by
        dsimp [g]; rw [ite_eq_right_iff.mpr fun h ↦ by linarith,
          ite_eq_right_iff.mpr fun h ↦ by linarith]
      rw [h_lhs]; exact mul_nonneg (hg_bounds t₁).1 (by linarith [(hg_bounds t₂).1])
  · intro t₁ _ t₂ _
    have hstep : g (t₁ + 1) - (1 / 2) * g t₁ ≤ 0 := by
      dsimp [g]; split_ifs <;> linarith [exp_neg_one_le_four_ninths, Real.exp_nonneg (-1)]
    exact (mul_nonpos_of_nonpos_of_nonneg hstep (hg_bounds t₂).1).trans (hg_bounds (t₁ + t₂)).1
  · rw [show g (1 / 2) = 1 by norm_num [g]]
    exact (by linarith [exp_neg_half_le_two_thirds] : (1 / 3 : ℝ) ≤ 1 - Real.exp (-(1 / 2))).trans
      (le_abs_self _)
  · have hs1 := setIntegral_Ici_split_Ico (by norm_num : (0 : ℝ) ≤ 2) hg_int
    have hs2 : ∫ t in Set.Ico (0 : ℝ) 2, g t =
        (∫ t in Set.Ico (0 : ℝ) 1, g t) + ∫ t in Set.Ico (1 : ℝ) 2, g t := by
      rw [← Set.Ico_union_Ico_eq_Ico (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 2)]
      exact setIntegral_union (Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_le_of_gt hx₁.2 hx₂.1)
        measurableSet_Ico (hg_int.mono_set fun _ ht ↦ ht.1)
        (hg_int.mono_set fun _ ht ↦ Set.mem_Ici.mpr (by linarith [ht.1]))
    have hi1 : ∫ t in Set.Ico (0 : ℝ) 1, g t = 1 := by
      rw [setIntegral_congr_fun (g := fun _ : ℝ ↦ (1 : ℝ)) measurableSet_Ico fun t ht ↦ by
        dsimp [g]; exact ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico]; norm_num
    have hi2 : ∫ t in Set.Ico (1 : ℝ) 2, g t = Real.exp (-1) := by
      rw [setIntegral_congr_fun (g := fun _ : ℝ ↦ Real.exp (-1)) measurableSet_Ico fun t ht ↦ by
        dsimp [g]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.1),
          ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]]
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico]; norm_num
    have hi3 : ∫ t in Set.Ici (2 : ℝ), g t = 0 := by
      rw [setIntegral_congr_fun (g := fun _ : ℝ ↦ (0 : ℝ)) measurableSet_Ici fun t ht ↦ by
        dsimp [g]; simp only [Set.mem_Ici] at ht
        rw [ite_eq_right_iff.mpr fun h ↦ by linarith, ite_eq_right_iff.mpr fun h ↦ by linarith]]
      simp
    rw [meanSurvival_apply, hs1, hs2, hi1, hi2, hi3, add_zero, add_sub_cancel_left,
      abs_of_nonneg (Real.exp_nonneg (-1))]
    exact hexp_ge_quarter

end ProbabilityTheory
