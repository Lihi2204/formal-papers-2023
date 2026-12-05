module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Vander Woude, Peter Dixon, A. Pavan,
   Jamie Radcliffe, N. V. Vinodchandran, "Neighborhood Variants of the KKM Lemma, Lebesgue
   Covering Theorem, and Sperner's Lemma on the Cube", arXiv:2306.12593v1,
   https://arxiv.org/abs/2306.12593v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.HaarBrunnMinkowski
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Brunn–Minkowski and Minkowski-Sum Lemmas for the Neighborhood KKM Theorem

This module formalizes Section 2's auxiliary lemmas (`2_proof.tex:6-18`) and Appendix A.2
(`99_appendix.tex:174-353`) from Vander Woude et al., *Neighborhood Variants of the KKM Lemma,
Lebesgue Covering Theorem, and Sperner's Lemma on the Cube* (`arXiv:2306.12593`), together with
the open orthant ball `orthantBall` (`B_v` in `2_proof.tex:80-121`).

## Main declarations

- `exists_lt_ceil_eq`, `exists_lt_natCeil_eq` (`\label{smaller-ceiling}`, `2_proof.tex:6-8`,
  `99_appendix.tex:180-183`): strict left-approximation preserving `Int.ceil` and `Nat.ceil`.
- `rpow_add_le_mul_one_add_pow`, `rpow_inv_natCast_add_le_mul_one_add_pow`,
  `ennreal_rpow_inv_natCast_add_le`, `ennreal_mul_one_add_div_pow_le`
  (`\label{brunn-minkowski-bound-lemma}`, `2_proof.tex:11-13`, `99_appendix.tex:187-210`):
  the power-sum inequality `x * (1 + α) ^ d ≤ (x ^ d⁻¹ + α) ^ d` and its `ℝ≥0∞` forms.
- `add_ball_zero_eq_iUnion_ball`, `add_closedBall_zero_eq_iUnion_closedBall`
  (`\label{minkowski-bubble-union}`, `99_appendix.tex:218-224`): Minkowski sums with centered
  open and closed balls as unions of translates.
- `ball_zero_add_ball_zero` (`\label{sum-of-balls}`, `99_appendix.tex:237-239`):
  additivity `Metric.ball 0 α + Metric.ball 0 β = Metric.ball 0 (α + β)` for `α, β > 0`.
- `closedBall_inter_nonempty_iff_mem_add`, `ball_inter_nonempty_iff_mem_add`
  (`\label{antisymmetry-containment-pre-claim-minkowski-sum}`, `99_appendix.tex:250-257`):
  duality between ball intersection `(ball p ε ∩ X).Nonempty` and Minkowski membership
  `p ∈ X + ball 0 ε`.
- `generalized_brunn_minkowski_inequality` (`\label{generalized-brunn-minkowski-inequality}`,
  `99_appendix.tex:270-275`): additive Brunn–Minkowski inequality on `Fin d → ℝ`.
- `outer_measure_brunn_minkowski_bound_repaired` (`\label{outer-measure-brunn-minkowsi-bound}`,
  `99_appendix.tex:283-285`): repaired arbitrary-norm open-ball enlargement bound requiring
  `Y.Nonempty` and `Module.finrank ℝ E ≠ 0`.
- `ball_zero_fin_pi_eq_pi_Ioo`, `volume_ball_zero_fin_pi_of_pos`, `volume_ball_zero_fin_pi`,
  `volume_unitBall_zero_fin_pi` (`99_appendix.tex:351`): product-box presentation and volume
  formulas `ENNReal.ofReal (2 * r) ^ d` and `2 ^ d` for `ℓ_∞` balls on `Fin d → ℝ`.
- `outer_measure_brunn_minkowski_bound_linfty_repaired`
  (`\label{outer-measure-brunn-minkowsi-bound-l-infty}`, `2_proof.tex:16-18`,
  `99_appendix.tex:349-352`): repaired `ℓ_∞` open-ball enlargement bound requiring `Y.Nonempty`
  and `1 ≤ d`.
- `orthantBall`, `orthantBall_def`, `mem_orthantBall_iff_of_pos`, `mem_orthantBall_iff`,
  `orthantBall_eq_pi`, `orthantBall_eq_pi_smul`, `orthantBall_subset_ball`, `isOpen_orthantBall`,
  `isOpen_add_orthantBall`, `volume_add_orthantBall_eq`, `volume_add_orthantBall_ge`
  (`2_proof.tex:80-121`, `143`): open orthant ball `B_v`, coordinatewise characterizations, and
  measure lower bound `(volume Y ^ d⁻¹ + ENNReal.ofReal ε) ^ d ≤ volume (Y + orthantBall v ε)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2306_12593

open MeasureTheory Set
open scoped ENNReal Pointwise

/-! ### Ceiling Strict-Approximation Fact (`smaller-ceiling`) -/

/-- **Fact (`smaller-ceiling`, `2_proof.tex:6-8`, `99_appendix.tex:180-183`)**:
for any `α : ℝ`, there exists `γ : ℝ` such that `γ < α` and `⌈γ⌉ = ⌈α⌉`. -/
theorem exists_lt_ceil_eq (α : ℝ) : ∃ γ : ℝ, γ < α ∧ ⌈γ⌉ = ⌈α⌉ := by
  have hlt : (⌈α⌉ : ℝ) - 1 < α := by
    by_contra! h
    have hle : ⌈α⌉ ≤ ⌈α⌉ - 1 := Int.ceil_le.mpr (by exact_mod_cast h)
    omega
  obtain ⟨γ, hγ₁, hγ₂⟩ := exists_between hlt
  refine ⟨γ, hγ₂, le_antisymm (Int.ceil_mono hγ₂.le) ?_⟩
  have hlt' : ((⌈α⌉ - 1 : ℤ) : ℝ) < (⌈γ⌉ : ℝ) := by
    push_cast
    exact hγ₁.trans_le (Int.le_ceil γ)
  have hlt'' : ⌈α⌉ - 1 < ⌈γ⌉ := Int.cast_lt.mp hlt'
  omega

/-- `Nat.ceil` variant of `exists_lt_ceil_eq`: for any `α : ℝ`, there exists `γ : ℝ` such that
`γ < α` and `⌈γ⌉₊ = ⌈α⌉₊`. -/
theorem exists_lt_natCeil_eq (α : ℝ) : ∃ γ : ℝ, γ < α ∧ ⌈γ⌉₊ = ⌈α⌉₊ := by
  by_cases hα : 0 < α
  · have hpos : 0 < ⌈α⌉₊ := Nat.ceil_pos.mpr hα
    have hlt : (⌈α⌉₊ : ℝ) - 1 < α := by
      by_contra! h
      have hle : ⌈α⌉₊ ≤ ⌈α⌉₊ - 1 := Nat.ceil_le.mpr (by
        have : α ≤ ((⌈α⌉₊ - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hpos, Nat.cast_one]
          exact h
        exact this)
      omega
    obtain ⟨γ, hγ₁, hγ₂⟩ := exists_between hlt
    refine ⟨γ, hγ₂, le_antisymm (Nat.ceil_mono hγ₂.le) ?_⟩
    have hlt' : ((⌈α⌉₊ - 1 : ℕ) : ℝ) < (⌈γ⌉₊ : ℝ) := by
      rw [Nat.cast_sub hpos, Nat.cast_one]
      exact hγ₁.trans_le (Nat.le_ceil γ)
    have hlt'' : ⌈α⌉₊ - 1 < ⌈γ⌉₊ := Nat.cast_lt.mp hlt'
    omega
  · push Not at hα
    refine ⟨α - 1, by linarith, ?_⟩
    rw [Nat.ceil_eq_zero.mpr (by linarith), Nat.ceil_eq_zero.mpr hα]

/-! ### Power-Sum Inequality (`brunn-minkowski-bound-lemma`) -/

/-- **Lemma (`brunn-minkowski-bound-lemma`, `2_proof.tex:11-13`, `99_appendix.tex:187-210`)**:
for `1 ≤ d`, `0 ≤ x ≤ 1`, and `0 ≤ α`, `x * (1 + α) ^ d ≤ (x ^ d⁻¹ + α) ^ d`.
(Note: the source appendix proof writes "convex" instead of "concave" on lines 191 and 209 for
`f(x) = (x^{1/d} + α)^d - x(1 + α)^d` with `f'' ≤ 0`; here we give a direct algebraic proof
via `t = x ^ d⁻¹ ∈ [0, 1]` and `t * (1 + α) ≤ t + α`.) -/
theorem rpow_add_le_mul_one_add_pow {d x α : ℝ} (hd : 1 ≤ d)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hα : 0 ≤ α) :
    x * (1 + α) ^ d ≤ (x ^ d⁻¹ + α) ^ d := by
  have hd₀ : 0 < d := zero_lt_one.trans_le hd
  set t := x ^ d⁻¹
  have ht₀ : 0 ≤ t := Real.rpow_nonneg hx₀ _
  have ht₁ : t ≤ 1 := Real.rpow_le_one hx₀ hx₁ (inv_nonneg.mpr hd₀.le)
  have htd : t ^ d = x := Real.rpow_inv_rpow hx₀ hd₀.ne'
  calc
    x * (1 + α) ^ d = t ^ d * (1 + α) ^ d := by rw [htd]
    _ = (t * (1 + α)) ^ d := (Real.mul_rpow ht₀ (by positivity)).symm
    _ = (t + t * α) ^ d := by rw [mul_add, mul_one]
    _ ≤ (t + α) ^ d :=
        Real.rpow_le_rpow (by positivity) (by linarith [mul_le_of_le_one_left hα ht₁]) hd₀.le

/-- Natural-number exponent version of `rpow_add_le_mul_one_add_pow`:
for `1 ≤ d`, `0 ≤ x ≤ 1`, and `0 ≤ α`, `x * (1 + α) ^ d ≤ (x ^ ((d : ℝ)⁻¹) + α) ^ d`. -/
theorem rpow_inv_natCast_add_le_mul_one_add_pow {d : ℕ} (hd : 1 ≤ d)
    {x α : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) (hα : 0 ≤ α) :
    x * (1 + α) ^ d ≤ (x ^ ((d : ℝ)⁻¹) + α) ^ d := by
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  simpa only [Real.rpow_natCast] using rpow_add_le_mul_one_add_pow hd_real hx₀ hx₁ hα

/-- Extended nonnegative real (`ℝ≥0∞`) version of `rpow_add_le_mul_one_add_pow`:
for `1 ≤ d`, `x ≤ 1`, and `0 ≤ α`,
`x * (ENNReal.ofReal (1 + α)) ^ d ≤ (x ^ ((d : ℝ)⁻¹) + ENNReal.ofReal α) ^ d`. -/
theorem ennreal_rpow_inv_natCast_add_le {d : ℕ} (hd : 1 ≤ d)
    {x : ℝ≥0∞} (hx : x ≤ 1) {α : ℝ} (hα : 0 ≤ α) :
    x * (ENNReal.ofReal (1 + α)) ^ d ≤ (x ^ ((d : ℝ)⁻¹) + ENNReal.ofReal α) ^ d := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set t := x ^ ((d : ℝ)⁻¹)
  have ht₁ : t ≤ 1 := by
    simpa using ENNReal.rpow_le_rpow hx (by positivity : (0 : ℝ) ≤ (d : ℝ)⁻¹)
  have htd : t ^ d = x := by
    rw [← ENNReal.rpow_natCast, ENNReal.rpow_inv_rpow hd_ne]
  calc
    x * (ENNReal.ofReal (1 + α)) ^ d
      = (t * ENNReal.ofReal (1 + α)) ^ d := by rw [← htd, mul_pow]
    _ = (t * (1 + ENNReal.ofReal α)) ^ d := by
        rw [ENNReal.ofReal_add zero_le_one hα, ENNReal.ofReal_one]
    _ = (t + t * ENNReal.ofReal α) ^ d := by rw [mul_add, mul_one]
    _ ≤ (t + ENNReal.ofReal α) ^ d := by
        gcongr
        exact mul_le_of_le_one_left' ht₁

/-- Scaled `ℝ≥0∞` form of `rpow_add_le_mul_one_add_pow` (`2_proof.tex:112-120`):
if `1 ≤ d`, `0 < r`, `y ≤ ENNReal.ofReal (r ^ d)`, and `0 ≤ ε`, then
`y * (ENNReal.ofReal (1 + ε / r)) ^ d ≤ (y ^ ((d : ℝ)⁻¹) + ENNReal.ofReal ε) ^ d`. -/
theorem ennreal_mul_one_add_div_pow_le {d : ℕ} (hd : 1 ≤ d) {r ε : ℝ} (hr : 0 < r)
    {y : ℝ≥0∞} (hy : y ≤ ENNReal.ofReal (r ^ d)) (hε : 0 ≤ ε) :
    y * (ENNReal.ofReal (1 + ε / r)) ^ d ≤ (y ^ ((d : ℝ)⁻¹) + ENNReal.ofReal ε) ^ d := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set R := ENNReal.ofReal r
  have hR₀ : R ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hR_top : R ≠ ⊤ := ENNReal.ofReal_ne_top
  have hRd_eq : ENNReal.ofReal (r ^ d) = R ^ d := ENNReal.ofReal_pow hr.le d
  set x := y / R ^ d
  have hx₁ : x ≤ 1 := ENNReal.div_le_of_le_mul (by simpa [hRd_eq] using hy)
  have hRx : R ^ d * x = y :=
    ENNReal.mul_div_cancel' (fun h ↦ absurd h (pow_ne_zero d hR₀))
      (fun h ↦ absurd h (ENNReal.pow_ne_top hR_top))
  have hR_root : (R ^ d) ^ ((d : ℝ)⁻¹) = R := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_inv_cancel₀ hd_ne, ENNReal.rpow_one]
  have hR_x : R * x ^ ((d : ℝ)⁻¹) = y ^ ((d : ℝ)⁻¹) := by
    calc
      R * x ^ ((d : ℝ)⁻¹) = (R ^ d) ^ ((d : ℝ)⁻¹) * x ^ ((d : ℝ)⁻¹) := by rw [hR_root]
      _ = (R ^ d * x) ^ ((d : ℝ)⁻¹) :=
          (ENNReal.mul_rpow_of_nonneg _ _ (by positivity)).symm
      _ = y ^ ((d : ℝ)⁻¹) := by rw [hRx]
  have hR_div : R * ENNReal.ofReal (ε / r) = ENNReal.ofReal ε := by
    rw [ENNReal.ofReal_div_of_pos hr,
      ENNReal.mul_div_cancel' (fun h ↦ absurd h hR₀) (fun h ↦ absurd h hR_top)]
  have hstep : R ^ d * (x * (ENNReal.ofReal (1 + ε / r)) ^ d) ≤
      R ^ d * (x ^ ((d : ℝ)⁻¹) + ENNReal.ofReal (ε / r)) ^ d := by
    gcongr
    exact ennreal_rpow_inv_natCast_add_le hd hx₁ (div_nonneg hε hr.le)
  calc
    y * (ENNReal.ofReal (1 + ε / r)) ^ d
      = R ^ d * (x * (ENNReal.ofReal (1 + ε / r)) ^ d) := by rw [← mul_assoc, hRx]
    _ ≤ R ^ d * (x ^ ((d : ℝ)⁻¹) + ENNReal.ofReal (ε / r)) ^ d := hstep
    _ = (R * (x ^ ((d : ℝ)⁻¹) + ENNReal.ofReal (ε / r))) ^ d := (mul_pow _ _ _).symm
    _ = (y ^ ((d : ℝ)⁻¹) + ENNReal.ofReal ε) ^ d := by rw [mul_add, hR_x, hR_div]

/-! ### Minkowski Ball Identities (`minkowski-bubble-union`, `sum-of-balls`, `antisymmetry-...`) -/

/-- **Fact (`minkowski-bubble-union`, `99_appendix.tex:218-224`)**, open-ball case:
`X + Metric.ball (0 : E) ε = ⋃ x ∈ X, Metric.ball x ε`. -/
theorem add_ball_zero_eq_iUnion_ball {E : Type*} [SeminormedAddCommGroup E]
    (X : Set E) (ε : ℝ) :
    X + Metric.ball (0 : E) ε = ⋃ x ∈ X, Metric.ball x ε :=
  MeasureTheory.Measure.add_ball_zero_eq_iUnion_ball X ε

private theorem isOpen_add_ball_zero {E : Type*} [SeminormedAddCommGroup E]
    (X : Set E) (ε : ℝ) :
    IsOpen (X + Metric.ball (0 : E) ε) :=
  MeasureTheory.Measure.isOpen_add_ball_zero X ε

/-- **Fact (`minkowski-bubble-union`, `99_appendix.tex:218-224`)**, closed-ball case:
`X + Metric.closedBall (0 : E) ε = ⋃ x ∈ X, Metric.closedBall x ε`. -/
theorem add_closedBall_zero_eq_iUnion_closedBall {E : Type*} [SeminormedAddCommGroup E]
    (X : Set E) (ε : ℝ) :
    X + Metric.closedBall (0 : E) ε = ⋃ x ∈ X, Metric.closedBall x ε :=
  MeasureTheory.Measure.add_closedBall_zero_eq_iUnion_closedBall X ε

/-- **Fact (`sum-of-balls`, `99_appendix.tex:237-239`)**:
for any real normed space `E` and `α, β > 0`,
`Metric.ball (0 : E) α + Metric.ball (0 : E) β = Metric.ball (0 : E) (α + β)`. -/
theorem ball_zero_add_ball_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Metric.ball (0 : E) α + Metric.ball (0 : E) β = Metric.ball (0 : E) (α + β) := by
  simpa using ball_add_ball hα hβ (0 : E) (0 : E)

/-- **Fact (`antisymmetry-containment-pre-claim-minkowski-sum`, `99_appendix.tex:250-257`)**,
closed-ball case: `(Metric.closedBall p ε ∩ X).Nonempty ↔ p ∈ X + Metric.closedBall (0 : E) ε`. -/
theorem closedBall_inter_nonempty_iff_mem_add {E : Type*} [SeminormedAddCommGroup E]
    (X : Set E) (p : E) (ε : ℝ) :
    (Metric.closedBall p ε ∩ X).Nonempty ↔ p ∈ X + Metric.closedBall (0 : E) ε := by
  constructor
  · rintro ⟨y, hy_ball, hy_X⟩
    refine ⟨y, hy_X, p - y, ?_, add_sub_cancel y p⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm, dist_comm]
    exact Metric.mem_closedBall.mp hy_ball
  · rintro ⟨x, hx_X, b, hb_ball, rfl⟩
    refine ⟨x, ?_, hx_X⟩
    rw [Metric.mem_closedBall]
    simpa [dist_comm] using Metric.mem_closedBall.mp hb_ball

/-- **Fact (`antisymmetry-containment-pre-claim-minkowski-sum`, `99_appendix.tex:250-257`)**,
open-ball case: `(Metric.ball p ε ∩ X).Nonempty ↔ p ∈ X + Metric.ball (0 : E) ε`. -/
theorem ball_inter_nonempty_iff_mem_add {E : Type*} [SeminormedAddCommGroup E]
    (X : Set E) (p : E) (ε : ℝ) :
    (Metric.ball p ε ∩ X).Nonempty ↔ p ∈ X + Metric.ball (0 : E) ε := by
  constructor
  · rintro ⟨y, hy_ball, hy_X⟩
    refine ⟨y, hy_X, p - y, ?_, add_sub_cancel y p⟩
    rw [Metric.mem_ball, dist_zero_right, ← dist_eq_norm, dist_comm]
    exact Metric.mem_ball.mp hy_ball
  · rintro ⟨x, hx_X, b, hb_ball, rfl⟩
    refine ⟨x, ?_, hx_X⟩
    rw [Metric.mem_ball]
    simpa [dist_comm] using Metric.mem_ball.mp hb_ball

/-! ### Brunn–Minkowski and Ball Enlargement Bounds -/

/-- **Theorem (`generalized-brunn-minkowski-inequality`, `99_appendix.tex:270-275`)**:
for `1 ≤ d` and nonempty Lebesgue null-measurable sets `A, B ⊆ (Fin d → ℝ)`,
`volume A ^ ((d : ℝ)⁻¹) + volume B ^ ((d : ℝ)⁻¹) ≤ volume (A + B) ^ ((d : ℝ)⁻¹)`.
(Since `MeasureTheory.Measure` is an outer measure on all subsets, measurability of `A + B` is not
required in the conclusion.) -/
theorem generalized_brunn_minkowski_inequality {d : ℕ} (hd : 1 ≤ d)
    {A B : Set (Fin d → ℝ)} (hAn : A.Nonempty) (hAm : NullMeasurableSet A volume)
    (hBn : B.Nonempty) (hBm : NullMeasurableSet B volume) :
    volume A ^ ((d : ℝ)⁻¹) + volume B ^ ((d : ℝ)⁻¹) ≤ volume (A + B) ^ ((d : ℝ)⁻¹) := by
  have hn : Module.finrank ℝ (Fin d → ℝ) ≠ 0 := by
    rw [Module.finrank_fin_fun]
    omega
  simpa only [Module.finrank_fin_fun] using
    MeasureTheory.Measure.addHaar_rpow_add_rpow_le volume hn hAn hAm hBn hBm

/-- **Lemma (`outer-measure-brunn-minkowsi-bound`, `99_appendix.tex:283-285`, repaired)**:
for any finite-dimensional real normed space `E` of positive dimension (`Module.finrank ℝ E ≠ 0`),
any additive Haar measure `μ` (in particular Lebesgue measure on `ℝ^d` with an arbitrary norm),
any **nonempty** set `Y : Set E`, and any `ε > 0`, `Y + Metric.ball (0 : E) ε` is open and
`(μ Y ^ d⁻¹ + ENNReal.ofReal ε * μ (Metric.ball 0 1) ^ d⁻¹) ^ d ≤ μ (Y + Metric.ball 0 ε)`
where `d = Module.finrank ℝ E`.
(The source statement omits `Y.Nonempty`, which fails for `Y = ∅`.) -/
theorem outer_measure_brunn_minkowski_bound_repaired
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (hn : Module.finrank ℝ E ≠ 0) {Y : Set E} (hY : Y.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    IsOpen (Y + Metric.ball (0 : E) ε) ∧
      (μ Y ^ ((Module.finrank ℝ E : ℝ)⁻¹) +
        ENNReal.ofReal ε *
          μ (Metric.ball (0 : E) 1) ^ ((Module.finrank ℝ E : ℝ)⁻¹)) ^
          Module.finrank ℝ E ≤
        μ (Y + Metric.ball (0 : E) ε) :=
  ⟨MeasureTheory.Measure.isOpen_add_ball_zero Y ε,
    MeasureTheory.Measure.addHaar_add_ball_ge μ hn hY hε⟩

/-- For `0 < r`, the open `ℓ_∞` ball `Metric.ball (0 : Fin d → ℝ) r` is the open cube
`Set.pi Set.univ fun _ ↦ Set.Ioo (-r) r`. -/
theorem ball_zero_fin_pi_eq_pi_Ioo {d : ℕ} {r : ℝ} (hr : 0 < r) :
    Metric.ball (0 : Fin d → ℝ) r = Set.pi Set.univ fun _ ↦ Set.Ioo (-r) r := by
  ext x
  simp [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr, Real.norm_eq_abs, abs_lt]

/-- Volume of an open `ℓ_∞` ball of positive radius `r > 0` in `Fin d → ℝ`:
`volume (Metric.ball (0 : Fin d → ℝ) r) = ENNReal.ofReal (2 * r) ^ d`. -/
theorem volume_ball_zero_fin_pi_of_pos {d : ℕ} {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0 : Fin d → ℝ) r) = ENNReal.ofReal (2 * r) ^ d := by
  rw [ball_zero_fin_pi_eq_pi_Ioo hr, Real.volume_pi_Ioo]
  simp [two_mul]

/-- Volume of an open `ℓ_∞` ball of radius `r ≥ 0` in `Fin d → ℝ` (`1 ≤ d`):
`volume (Metric.ball (0 : Fin d → ℝ) r) = ENNReal.ofReal (2 * r) ^ d`. -/
theorem volume_ball_zero_fin_pi {d : ℕ} (hd : 1 ≤ d) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball (0 : Fin d → ℝ) r) = ENNReal.ofReal (2 * r) ^ d := by
  rcases hr.eq_or_lt with rfl | hpos
  · simp [Nat.ne_of_gt hd]
  · exact volume_ball_zero_fin_pi_of_pos hpos

/-- Volume of the open unit `ℓ_∞` ball in `Fin d → ℝ` (`99_appendix.tex:351`):
`volume (Metric.ball (0 : Fin d → ℝ) 1) = 2 ^ d`. -/
theorem volume_unitBall_zero_fin_pi (d : ℕ) :
    volume (Metric.ball (0 : Fin d → ℝ) 1) = 2 ^ d := by
  rw [volume_ball_zero_fin_pi_of_pos zero_lt_one, mul_one, ENNReal.ofReal_ofNat]

/-- **Corollary (`outer-measure-brunn-minkowsi-bound-l-infty`, `2_proof.tex:16-18`,
`99_appendix.tex:349-352`, repaired)**:
for `1 ≤ d`, any **nonempty** set `Y : Set (Fin d → ℝ)`, and `ε > 0`,
`Y + Metric.ball (0 : Fin d → ℝ) ε` is open and
`(volume Y ^ ((d : ℝ)⁻¹) + ENNReal.ofReal (2 * ε)) ^ d ≤ volume (Y + Metric.ball 0 ε)`.
(The source statement omits `Y.Nonempty`, which fails for `Y = ∅`.) -/
theorem outer_measure_brunn_minkowski_bound_linfty_repaired {d : ℕ} (hd : 1 ≤ d)
    {Y : Set (Fin d → ℝ)} (hY : Y.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    IsOpen (Y + Metric.ball (0 : Fin d → ℝ) ε) ∧
      (volume Y ^ ((d : ℝ)⁻¹) + ENNReal.ofReal (2 * ε)) ^ d ≤
        volume (Y + Metric.ball (0 : Fin d → ℝ) ε) := by
  have hn : Module.finrank ℝ (Fin d → ℝ) ≠ 0 := by
    rw [Module.finrank_fin_fun]
    omega
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨hopen, hbound⟩ := outer_measure_brunn_minkowski_bound_repaired volume hn hY hε
  refine ⟨hopen, ?_⟩
  rw [Module.finrank_fin_fun, volume_unitBall_zero_fin_pi d] at hbound
  have hroot : ((2 : ℝ≥0∞) ^ d) ^ ((d : ℝ)⁻¹) = 2 := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_inv_cancel₀ hd_ne, ENNReal.rpow_one]
  have hterm : ENNReal.ofReal ε * ((2 : ℝ≥0∞) ^ d) ^ ((d : ℝ)⁻¹) = ENNReal.ofReal (2 * ε) := by
    rw [hroot, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by positivity), mul_comm]
  simpa only [hterm] using hbound

/-! ### Open Orthant Ball `B_v` and Measure Enlargement Bound (`2_proof.tex:80-121`) -/

/-- The open orthant ball `B_v = ∏_{i=1}^d (-v_i · (0, ε))` (`2_proof.tex:80`) for an orientation
`v : Fin d → ℝ` and radius `ε : ℝ`, defined as the translate of the `ℓ_∞` ball of radius `ε / 2`
by `fun i ↦ -(v i) * (ε / 2)`. -/
noncomputable def orthantBall {d : ℕ} (v : Fin d → ℝ) (ε : ℝ) : Set (Fin d → ℝ) :=
  (fun i ↦ -(v i) * (ε / 2)) +ᵥ Metric.ball (0 : Fin d → ℝ) (ε / 2)

/-- Definitional unfolding of `orthantBall`. -/
theorem orthantBall_def {d : ℕ} (v : Fin d → ℝ) (ε : ℝ) :
    orthantBall v ε = (fun i ↦ -(v i) * (ε / 2)) +ᵥ Metric.ball (0 : Fin d → ℝ) (ε / 2) := by
  rw [orthantBall]

private theorem add_vadd_set_comm {E : Type*} [AddCommGroup E] (Y B : Set E) (c : E) :
    Y + (c +ᵥ B) = c +ᵥ (Y + B) := by
  ext x
  simp only [Set.mem_add, Set.mem_vadd_set, vadd_eq_add]
  constructor
  · rintro ⟨y, hy, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨y + b, ⟨y, hy, b, hb, rfl⟩, (add_left_comm y c b).symm⟩
  · rintro ⟨_, ⟨y, hy, b, hb, rfl⟩, rfl⟩
    exact ⟨y, hy, c + b, ⟨b, hb, rfl⟩, (add_left_comm c y b).symm⟩

/-- Coordinatewise interval characterization of `orthantBall v ε` for `0 < ε`. -/
theorem mem_orthantBall_iff_of_pos {d : ℕ} {v : Fin d → ℝ} {ε : ℝ} (hε : 0 < ε)
    (b : Fin d → ℝ) :
    b ∈ orthantBall v ε ↔
      ∀ i, b i ∈ Set.Ioo (-(v i) * (ε / 2) - ε / 2) (-(v i) * (ε / 2) + ε / 2) := by
  rw [orthantBall_def, Set.mem_vadd_set]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hxi : |x i| < ε / 2 := by
      simpa [Real.norm_eq_abs] using (pi_norm_lt_iff (half_pos hε)).mp hx i
    rw [abs_lt] at hxi
    simp only [vadd_eq_add, Pi.add_apply, Set.mem_Ioo]
    exact ⟨by linarith, by linarith⟩
  · intro hb
    refine ⟨b - fun i ↦ -(v i) * (ε / 2), ?_, add_sub_cancel _ b⟩
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (half_pos hε)]
    intro i
    have hbi := hb i
    simp only [Set.mem_Ioo] at hbi
    rw [Real.norm_eq_abs, Pi.sub_apply, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- When `v : Fin d → ℝ` takes values in `{-1, 1}` and `0 < ε`, `b ∈ orthantBall v ε` holds iff
`b i ∈ (-ε, 0)` whenever `v i = 1` and `b i ∈ (0, ε)` whenever `v i = -1` (`2_proof.tex:80`). -/
theorem mem_orthantBall_iff {d : ℕ} {v : Fin d → ℝ} (hv : ∀ i, v i = -1 ∨ v i = 1)
    {ε : ℝ} (hε : 0 < ε) (b : Fin d → ℝ) :
    b ∈ orthantBall v ε ↔
      ∀ i, (v i = 1 → b i ∈ Set.Ioo (-ε) 0) ∧ (v i = -1 → b i ∈ Set.Ioo 0 ε) := by
  rw [mem_orthantBall_iff_of_pos hε]
  refine forall_congr' fun i ↦ ?_
  have hneg : -((1 : ℝ) * (ε / 2)) - ε / 2 = -ε := by ring
  have hpos : -((-1 : ℝ) * (ε / 2)) + ε / 2 = ε := by ring
  rcases hv i with hvi | hvi
  · rw [hvi]
    simp only [Set.mem_Ioo]
    have h0 : -((-1 : ℝ) * (ε / 2)) - ε / 2 = 0 := by ring
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun h ↦ by norm_num at h, fun _ ↦ ⟨by linarith, by linarith⟩⟩
    · intro h
      have h' := h.2 trivial
      exact ⟨by linarith, by linarith⟩
  · rw [hvi]
    simp only [Set.mem_Ioo]
    have h0 : -((1 : ℝ) * (ε / 2)) + ε / 2 = 0 := by ring
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun _ ↦ ⟨by linarith, by linarith⟩, fun h ↦ by norm_num at h⟩
    · intro h
      have h' := h.1 trivial
      exact ⟨by linarith, by linarith⟩

/-- Product-box representation of `orthantBall v ε` when `∀ i, v i = -1 ∨ v i = 1` and `0 < ε`. -/
theorem orthantBall_eq_pi {d : ℕ} {v : Fin d → ℝ} (hv : ∀ i, v i = -1 ∨ v i = 1)
    {ε : ℝ} (hε : 0 < ε) :
    orthantBall v ε =
      Set.pi Set.univ fun i ↦ if v i = 1 then Set.Ioo (-ε) 0 else Set.Ioo 0 ε := by
  ext b
  rw [mem_orthantBall_iff hv hε, Set.mem_univ_pi]
  refine forall_congr' fun i ↦ ?_
  rcases hv i with hvi | hvi
  · rw [hvi]
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp [hne]
  · rw [hvi]
    simp
    norm_num

/-- Exact product-of-scaled-intervals presentation `B_v = ∏ i, (-v i) • (0, ε)`
(`2_proof.tex:80`) for `v : Fin d → ℝ` taking values in `{-1, 1}` and `0 < ε`. -/
theorem orthantBall_eq_pi_smul {d : ℕ} {v : Fin d → ℝ} (hv : ∀ i, v i = -1 ∨ v i = 1)
    {ε : ℝ} (hε : 0 < ε) :
    orthantBall v ε = Set.pi Set.univ fun i ↦ (-v i) • Set.Ioo (0 : ℝ) ε := by
  rw [orthantBall_eq_pi hv hε]
  ext b
  simp only [Set.mem_univ_pi]
  refine forall_congr' fun i ↦ ?_
  rcases hv i with hvi | hvi
  · rw [hvi]
    have hne : (-1 : ℝ) ≠ 1 := by norm_num
    simp [hne]
  · rw [hvi]
    simp only [↓reduceIte, Set.mem_smul_set, Set.mem_Ioo, neg_one_smul]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨-b i, ⟨by linarith, by linarith⟩, neg_neg _⟩
    · rintro ⟨y, ⟨h1, h2⟩, hy⟩
      exact ⟨by linarith, by linarith⟩

/-- Every open orthant ball `orthantBall v ε` for `v ∈ {-1, 1}^d` and `0 < ε` is contained in the
centered open `ℓ_∞` ball `Metric.ball (0 : Fin d → ℝ) ε` (`2_proof.tex:143`). -/
theorem orthantBall_subset_ball {d : ℕ} {v : Fin d → ℝ} (hv : ∀ i, v i = -1 ∨ v i = 1)
    {ε : ℝ} (hε : 0 < ε) :
    orthantBall v ε ⊆ Metric.ball (0 : Fin d → ℝ) ε := by
  intro b hb
  rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
  intro i
  have hbi := (mem_orthantBall_iff hv hε b).mp hb i
  rw [Real.norm_eq_abs, abs_lt]
  rcases hv i with hvi | hvi
  · have h := hbi.2 hvi
    simp only [Set.mem_Ioo] at h
    exact ⟨by linarith, h.2⟩
  · have h := hbi.1 hvi
    simp only [Set.mem_Ioo] at h
    exact ⟨h.1, by linarith⟩

/-- `orthantBall v ε` is open for any `v : Fin d → ℝ` and `ε : ℝ`. -/
theorem isOpen_orthantBall {d : ℕ} (v : Fin d → ℝ) (ε : ℝ) :
    IsOpen (orthantBall v ε) := by
  rw [orthantBall_def]
  exact isOpenMap_vadd _ _ Metric.isOpen_ball

/-- The Minkowski sum `Y + orthantBall v ε` is open for any `Y : Set (Fin d → ℝ)`, `v`, and `ε`
(`2_proof.tex:106`). -/
theorem isOpen_add_orthantBall {d : ℕ} (Y : Set (Fin d → ℝ)) (v : Fin d → ℝ) (ε : ℝ) :
    IsOpen (Y + orthantBall v ε) := by
  rw [orthantBall_def, add_vadd_set_comm]
  exact isOpenMap_vadd _ _ (isOpen_add_ball_zero Y (ε / 2))

/-- Translation invariance of Lebesgue measure equates `volume (Y + orthantBall v ε)` with
`volume (Y + Metric.ball (0 : Fin d → ℝ) (ε / 2))` (`2_proof.tex:111`). -/
theorem volume_add_orthantBall_eq {d : ℕ} (Y : Set (Fin d → ℝ)) (v : Fin d → ℝ) (ε : ℝ) :
    volume (Y + orthantBall v ε) = volume (Y + Metric.ball (0 : Fin d → ℝ) (ε / 2)) := by
  rw [orthantBall_def, add_vadd_set_comm, measure_vadd]

/-- **Orthant enlargement measure lower bound (`2_proof.tex:111`)**:
for `1 ≤ d`, nonempty `Y : Set (Fin d → ℝ)`, `v : Fin d → ℝ`, and `0 < ε`,
`(volume Y ^ ((d : ℝ)⁻¹) + ENNReal.ofReal ε) ^ d ≤ volume (Y + orthantBall v ε)`. -/
theorem volume_add_orthantBall_ge {d : ℕ} (hd : 1 ≤ d) {Y : Set (Fin d → ℝ)} (hY : Y.Nonempty)
    (v : Fin d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (volume Y ^ ((d : ℝ)⁻¹) + ENNReal.ofReal ε) ^ d ≤ volume (Y + orthantBall v ε) := by
  rw [volume_add_orthantBall_eq]
  have h2 : 2 * (ε / 2) = ε := by ring
  simpa only [h2] using (outer_measure_brunn_minkowski_bound_linfty_repaired hd hY (half_pos hε)).2

end Papers.arxiv_2306_12593
