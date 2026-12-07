module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Puchkin, Nikita Zhivotovskiy,
   "Exploring Local Norms in Exp-concave Statistical Learning", arXiv:2302.10726 (v2),
   https://arxiv.org/abs/2302.10726v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10726.Defs
public import TauCeti.Probability.Distributions.Rademacher.Basic

import PaperLib.Probability.EmpiricalProcess.Chaining
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2302_10726.LocalChaining
import Papers.arxiv_2302_10726.Properties
import Papers.arxiv_2302_10726.SymmetrizationEnvelope

/-!
# Peeling and Exponential Moment Bound for the Offset Rademacher Process

This module proves Lemma `th:exp_moment` (and Section `sec:exp_moment_proof`) of Puchkin and
Zhivotovskiy (2023), *Exploring Local Norms in Exp-concave Statistical Learning*
(`arXiv:2302.10726v2`, COLT 2023), completely under standard Lean axioms:

* `integral_exp_offsetRademacherSup_le`: samplewise exponential moment bound for
  `offsetRademacherSup` at $\lambda = \sigma n / (32 e L^2)$, obtained by dyadic seminorm shell
  peeling over $\mathcal{W}[0, r]$ and $\mathcal{W}[2^k r, 2^{k+1} r]$ ($k \ge 0$) with
  $r = (L / \sigma)\sqrt{d / n}$ together with Lemma `lem:local_chaining`.
* `ae_integral_exp_offsetRademacherSup_le`: almost sure exponential moment bound under
  `HasLocalNormCondition P W f H σ L`.
* `ae_integral_exp_offsetRademacherSup_le_exp_mul`: single-exponential form
  $\mathbb{E}_\varepsilon \exp(\lambda\,\mathrm{offsetRademacherSup}) \le \exp(C d)$ for
  `1 ≤ d` used in Theorem `th:excess_risk`.

## Main declarations

* `Papers.arxiv_2302_10726.integral_exp_offsetRademacherSup_le`: deterministic samplewise
  exponential moment bound.
* `Papers.arxiv_2302_10726.ae_integral_exp_offsetRademacherSup_le`: almost sure exponential
  moment bound under `HasLocalNormCondition`.
* `Papers.arxiv_2302_10726.ae_integral_exp_offsetRademacherSup_le_exp_mul`: single-exponential
  bound $\exp(C_{\mathrm{exp}} d)$ for `1 ≤ d`.

## Source correspondence

* `main.tex`:
  -  (lines 272–281) and
    (lines 318–483): `integral_exp_offsetRademacherSup_le`,
    `ae_integral_exp_offsetRademacherSup_le`,
    `ae_integral_exp_offsetRademacherSup_le_exp_mul`.
  - , , ,
    , , ,
    : peeling series decomposition and tail bounds inside
    `integral_exp_offsetRademacherSup_le`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal MatrixOrder NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2302_10726

/-! ### 1. Peeling Tail and Shell Series Helpers -/

section Helpers

private lemma nat_le_four_pow (m : ℕ) : (m + 1 : ℝ) ≤ (4 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ m ihm =>
    have hpow : (4 : ℝ) ^ (m + 1) = 4 * (4 : ℝ) ^ m := by ring
    rw [hpow]
    push_cast at *
    linarith

private lemma peeling_init_coeff_le_three :
    2 * (1 + Real.exp 1) / Real.exp 1 + 1 / (2048 * Real.exp 1) ≤ 3 := by
  have he : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  rw [show 2 * (1 + Real.exp 1) / Real.exp 1 + 1 / (2048 * Real.exp 1) =
      (4097 + 4096 * Real.exp 1) / (2048 * Real.exp 1) by
    field_simp [he0.ne']; ring]
  rw [div_le_iff₀ (by positivity)]
  linarith

private lemma peeling_shell_quad_le (k : ℕ) :
    128 * (1 + Real.exp 1) * (2 : ℝ) ^ k - (4 : ℝ) ^ k / 16 ≤
      (256 : ℝ) ^ 2 * (1 + Real.exp 1) ^ 2 := by
  have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h4]
  nlinarith [sq_nonneg ((2 : ℝ) ^ k / 4 - 256 * (1 + Real.exp 1))]

private lemma peeling_shell_tail_le {k : ℕ} (hk : 14 ≤ k) :
    128 * (1 + Real.exp 1) * (2 : ℝ) ^ k - (4 : ℝ) ^ k / 16 ≤ -(4 : ℝ) ^ k / 32 := by
  have he : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have h2k : (16384 : ℝ) ≤ (2 : ℝ) ^ k := by
    have h14 : (16384 : ℝ) = (2 : ℝ) ^ 14 := by norm_num
    rw [h14]
    exact pow_le_pow_right₀ (by norm_num) hk
  have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  have hcoeff : 128 * (1 + Real.exp 1) ≤ (2 : ℝ) ^ k / 32 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k)
  rw [h4]
  linarith

private lemma peeling_tail_term_le {d : ℕ} (hd : 1 ≤ d) (m : ℕ) :
    Real.exp ((d : ℝ) / (32 * Real.exp 1) *
        (128 * (1 + Real.exp 1) * (2 : ℝ) ^ (m + 14) - (4 : ℝ) ^ (m + 14) / 16)) ≤
      (Real.exp (-1)) ^ (m + 1) := by
  have he_gt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he_lt : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have htail := peeling_shell_tail_le (k := m + 14) (by omega)
  have hneg : (d : ℝ) / (32 * Real.exp 1) *
      (128 * (1 + Real.exp 1) * (2 : ℝ) ^ (m + 14) - (4 : ℝ) ^ (m + 14) / 16) ≤
      -((m + 1 : ℕ) : ℝ) := by
    have h1 : (d : ℝ) / (32 * Real.exp 1) *
        (128 * (1 + Real.exp 1) * (2 : ℝ) ^ (m + 14) - (4 : ℝ) ^ (m + 14) / 16) ≤
        -((4 : ℝ) ^ (m + 14) * (d : ℝ) / (1024 * Real.exp 1)) := by
      have hmul := mul_le_mul_of_nonneg_left htail (by positivity : 0 ≤ (d : ℝ) / (32 * Real.exp 1))
      refine hmul.trans_eq ?_
      ring
    have hpow_ge : (4 : ℝ) ^ 14 * (m + 1 : ℝ) ≤ (4 : ℝ) ^ (m + 14) := by
      rw [add_comm m 14, pow_add]
      exact mul_le_mul_of_nonneg_left (nat_le_four_pow m) (by positivity)
    have hge1 : (1 : ℝ) ≤ (4 : ℝ) ^ 14 * (d : ℝ) / (1024 * Real.exp 1) := by
      rw [le_div_iff₀ (by positivity)]
      have h414 : (268435456 : ℝ) = (4 : ℝ) ^ 14 := by norm_num
      nlinarith
    have hlow : ((m + 1 : ℕ) : ℝ) * (1024 * Real.exp 1) ≤ (4 : ℝ) ^ (m + 14) * (d : ℝ) := by
      have hnum : (1024 * Real.exp 1) * (m + 1 : ℝ) ≤ (4 : ℝ) ^ (m + 14) * (d : ℝ) := by
        have hstep : (1024 * Real.exp 1) ≤ (4 : ℝ) ^ 14 * (d : ℝ) := by
          have h414 : (268435456 : ℝ) = (4 : ℝ) ^ 14 := by norm_num
          nlinarith
        calc
          (1024 * Real.exp 1) * (m + 1 : ℝ)
              ≤ ((4 : ℝ) ^ 14 * (d : ℝ)) * (m + 1 : ℝ) :=
              mul_le_mul_of_nonneg_right hstep (by positivity)
          _ = ((4 : ℝ) ^ 14 * (m + 1 : ℝ)) * (d : ℝ) := by ring
          _ ≤ (4 : ℝ) ^ (m + 14) * (d : ℝ) := mul_le_mul_of_nonneg_right hpow_ge (by positivity)
      push_cast
      linarith
    have hlow' : ((m + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (m + 14) * (d : ℝ) / (1024 * Real.exp 1) := by
      rw [le_div_iff₀ (by positivity)]
      exact hlow
    linarith
  calc
    Real.exp ((d : ℝ) / (32 * Real.exp 1) *
        (128 * (1 + Real.exp 1) * (2 : ℝ) ^ (m + 14) - (4 : ℝ) ^ (m + 14) / 16))
        ≤ Real.exp (-((m + 1 : ℕ) : ℝ)) := Real.exp_le_exp.mpr hneg
    _ = (Real.exp (-1)) ^ (m + 1) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

private lemma peeling_series_summable_and_le (d : ℕ) (hd : 1 ≤ d) :
    let term : ℕ → ℝ := fun k ↦ Real.exp ((d : ℝ) / (32 * Real.exp 1) *
      (128 * (1 + Real.exp 1) * (2 : ℝ) ^ k - (4 : ℝ) ^ k / 16))
    Summable term ∧
      (∑' k : ℕ, term k) ≤
        Real.exp 1 + 14 * Real.exp (2048 * (1 + Real.exp 1) ^ 2 * d / Real.exp 1) := by
  intro term
  have he_gt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hlt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hs_geom : Summable (fun m : ℕ ↦ (Real.exp (-1)) ^ (m + 1)) :=
    (summable_geometric_of_lt_one (Real.exp_pos (-1)).le hlt1).comp_injective
      Nat.succ_injective
  have hs_shift : Summable (fun m : ℕ ↦ term (m + 14)) :=
    Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (peeling_tail_term_le hd) hs_geom
  have hs_all : Summable term := (summable_nat_add_iff 14).mp hs_shift
  have hhead : ∑ k ∈ Finset.range 14, term k ≤
      14 * Real.exp (2048 * (1 + Real.exp 1) ^ 2 * d / Real.exp 1) := by
    have hterm_le : ∀ k ∈ Finset.range 14,
        term k ≤ Real.exp (2048 * (1 + Real.exp 1) ^ 2 * d / Real.exp 1) := fun k _ ↦ by
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left (peeling_shell_quad_le k)
        (by positivity : 0 ≤ (d : ℝ) / (32 * Real.exp 1))
      refine hmul.trans_eq ?_
      field_simp [he0.ne']
      ring
    calc
      ∑ k ∈ Finset.range 14, term k
          ≤ ∑ _k ∈ Finset.range 14,
              Real.exp (2048 * (1 + Real.exp 1) ^ 2 * d / Real.exp 1) :=
          Finset.sum_le_sum hterm_le
      _ = 14 * Real.exp (2048 * (1 + Real.exp 1) ^ 2 * d / Real.exp 1) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have htail : (∑' m : ℕ, term (m + 14)) ≤ Real.exp 1 := by
    have h1 : (∑' m : ℕ, term (m + 14)) ≤ ∑' m : ℕ, (Real.exp (-1)) ^ (m + 1) :=
      hs_shift.tsum_le_tsum (peeling_tail_term_le hd) hs_geom
    have hsum_geom : (∑' m : ℕ, (Real.exp (-1)) ^ (m + 1)) =
        Real.exp (-1) * (1 - Real.exp (-1))⁻¹ := by
      have heq : (fun m : ℕ ↦ (Real.exp (-1)) ^ (m + 1)) =
          fun m ↦ Real.exp (-1) * (Real.exp (-1)) ^ m := funext fun m ↦ by ring
      rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos (-1)).le hlt1]
    have hle_e : Real.exp (-1) * (1 - Real.exp (-1))⁻¹ ≤ Real.exp 1 := by
      rw [Real.exp_neg]
      have hpos : 0 < 1 - (Real.exp 1)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
      rw [← div_eq_mul_inv, div_le_iff₀ hpos]
      have hinv : (Real.exp 1)⁻¹ * Real.exp 1 = 1 := inv_mul_cancel₀ he0.ne'
      nlinarith [mul_sub_left_distrib (Real.exp 1) 1 (Real.exp 1)⁻¹]
    exact h1.trans (hsum_geom ▸ hle_e)
  refine ⟨hs_all, ?_⟩
  rw [← hs_all.sum_add_tsum_nat_add 14]
  linarith

private lemma localRademacherSup_le_of_bound {d n : ℕ} {𝒵 : Type*}
    {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} {A : Set (EuclideanSpace ℝ (Fin d))}
    {wStar : EuclideanSpace ℝ (Fin d)} (hwStar : wStar ∈ A) {S : Fin n → 𝒵}
    {ε : Fin n → ℝ} (hn : 1 ≤ n) (hε : ∀ i, |ε i| ≤ 1) {B : ℝ}
    (hbound : ∀ w ∈ A, ∀ i : Fin n, |f w (S i) - f wStar (S i)| ≤ B) :
    localRademacherSup f A wStar S ε ≤ B := by
  rw [localRademacherSup_def]
  refine csSup_le (Set.Nonempty.image _ ⟨wStar, hwStar⟩) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact (le_abs_self _).trans
    (abs_rademacherMultiplierAvg_le_of_sign hn hε (g := fun z ↦ f w z - f wStar z) (hbound w hw))

private lemma integral_pi_rademacherMeasure_eq_expect_fin {n : ℕ} (Φ : (Fin n → ℝ) → ℝ) :
    ∫ ω, Φ ω ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) =
      𝔼 ε : Fin n → ℤˣ, Φ (fun i ↦ ((ε i : ℤ) : ℝ)) := by
  have h := ProbabilityTheory.integral_pi_rademacherMeasure_eq_expect (κ := Fin n) Φ
  dsimp only at h
  convert h

private lemma rademacher_expect_positive_exp {n : ℕ} (Φ : (Fin n → ℝ) → ℝ) :
    0 < ∫ ε, Real.exp (Φ ε)
      ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) := by
  rw [integral_pi_rademacherMeasure_eq_expect_fin, Fintype.expect_eq_sum_div_card]
  have hcard : (0 : ℝ) < Fintype.card (Fin n → ℤˣ) := Nat.cast_pos.mpr Fintype.card_pos
  exact div_pos (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty) hcard

end Helpers

/-! ### 2. Lemma `th:exp_moment`: Exponential Moment of the Offset Rademacher Process -/

section ExpMoment

variable {d n : ℕ} {𝒵 : Type*}

/-- **Samplewise Lemma `th:exp_moment` (exponential moment of the shifted Rademacher supremum)**:
for any sample `S : Fin n → 𝒵` (`1 ≤ n`), positive-semidefinite matrix `H`, reference point
`wStar ∈ W`, and constants `σ, L > 0` satisfying the empirical $L_2$-Lipschitz inequality and
uniform increment bound `4 * L ^ 2 / σ` on `W`, setting `lam = σ * n / (32 * Real.exp 1 * L ^ 2)`,
$\mathbb{E}_\varepsilon \exp(\lambda\,\mathrm{offsetRademacherSup}) \le e + e^{3 d} +
14 e^{2048 (1 + e)^2 d / e}$. -/
theorem integral_exp_offsetRademacherSup_le
    {W : Set (EuclideanSpace ℝ (Fin d))} {H : Matrix (Fin d) (Fin d) ℝ}
    {wStar : EuclideanSpace ℝ (Fin d)} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {S : Fin n → 𝒵} {σ L : ℝ} (hn : 1 ≤ n) (hH : H.PosSemidef) (hσ : 0 < σ) (hL : 0 < L)
    (hwStar : wStar ∈ W)
    (hlip : ∀ u ∈ W, ∀ v ∈ W,
      ProbabilityTheory.empiricalExpectation S (fun z ↦ (f u z - f v z) ^ 2) ≤
        L ^ 2 * psdSeminormSq H (u - v))
    (hbound : ∀ w ∈ W, ∀ i : Fin n, |f w (S i) - f wStar (S i)| ≤ 4 * L ^ 2 / σ) :
    ∫ ε, Real.exp ((σ * n / (32 * Real.exp 1 * L ^ 2)) *
        offsetRademacherSup f W H wStar σ S ε)
      ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) ≤
      Real.exp 1 + Real.exp (3 * d) +
        14 * Real.exp (2048 * (1 + Real.exp 1) ^ 2 * d / Real.exp 1) := by
  let μR : Measure (Fin n → ℝ) :=
    Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure
  let lam : ℝ := σ * n / (32 * Real.exp 1 * L ^ 2)
  have hlam : 0 < lam := by positivity
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hzero : ∀ ε : Fin n → ℝ, offsetRademacherSup f W H wStar σ S ε = 0 := fun ε ↦ by
      rw [offsetRademacherSup_def]
      have him : ((fun w ↦ rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z) -
          σ / 8 * psdSeminormSq H (w - wStar)) '' W) = {0} := by
        ext y
        simp only [Set.mem_image, Set.mem_singleton_iff]
        refine ⟨?_, fun hy ↦ ⟨wStar, hwStar, by simp [hy]⟩⟩
        rintro ⟨w, _, rfl⟩
        have hw_eq : w = wStar := Subsingleton.elim w wStar
        simp [hw_eq]
      rw [him, csSup_singleton]
    have hint1 : ∫ ε, Real.exp (lam * offsetRademacherSup f W H wStar σ S ε) ∂μR = 1 := by
      simp_rw [hzero, mul_zero, Real.exp_zero, integral_const, probReal_univ, one_smul]
    have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h0_exp : Real.exp (3 * ((0 : ℕ) : ℝ)) = 1 := by simp
    have h0_exp2 :
        14 * Real.exp (2048 * (1 + Real.exp 1) ^ 2 * ((0 : ℕ) : ℝ) / Real.exp 1) = 14 := by
      simp
    have hgoal_lhs : ∫ ε : Fin n → ℝ, Real.exp ((σ * n / (32 * Real.exp 1 * L ^ 2)) *
        offsetRademacherSup f W H wStar σ S ε)
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) = 1 := hint1
    rw [hgoal_lhs, h0_exp, h0_exp2]
    linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have he_gt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  let r : ℝ := L / σ * Real.sqrt ((d : ℝ) / n)
  have hr : 0 < r := by positivity
  have hrr : r * Real.sqrt ((d : ℝ) / n) = (L / σ) * ((d : ℝ) / n) := by
    dsimp only [r]
    rw [mul_assoc, ← sq, Real.sq_sqrt (by positivity)]
  have hr_sq : r ^ 2 = (L / σ) ^ 2 * ((d : ℝ) / n) := by
    dsimp only [r]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  let B₀ : ℝ := 4 * L ^ 2 / σ
  have hB₀ : 0 ≤ B₀ := by positivity
  have hBlam : B₀ * lam ≤ n := by
    have hmul : B₀ * lam = (n : ℝ) / (8 * Real.exp 1) := by
      dsimp [B₀, lam]; field_simp [hσ.ne', hL.ne', he0.ne']; ring
    rw [hmul]
    exact div_le_self hn_pos.le (by linarith)
  let T0 : (Fin n → ℝ) → ℝ := fun ε ↦
    localRademacherSup f (localBall W H wStar 0 r) wStar S ε
  let Tk : ℕ → (Fin n → ℝ) → ℝ := fun k ε ↦
    localRademacherSup f (localBall W H wStar 0 ((2 : ℝ) ^ (k + 1) * r)) wStar S ε -
      ((4 : ℝ) ^ k / 8) * σ * r ^ 2
  have hwStar_ball : ∀ R : ℝ, 0 ≤ R → wStar ∈ localBall W H wStar 0 R := fun R hR ↦
    mem_localBall_iff.mpr ⟨hwStar, by simp, by simp [hR]⟩
  have hrad_sign : ∀ (u : Fin n → ℤˣ) (i : Fin n), |(((u i : ℤ) : ℝ))| ≤ 1 := fun u i ↦ by
    rcases Int.units_eq_one_or (u i) with hu | hu <;> simp [hu]
  have hT0_exp : ∫ ε, Real.exp (lam * T0 ε) ∂μR ≤ Real.exp (3 * d) := by
    have hlog := log_integral_exp_localRademacherSup_le_of_mul_le hn hH hL hr.le hB₀ hlam.le
      hBlam hwStar hlip (fun w hw i ↦ hbound w (mem_localBall_iff.mp hw).1 i)
    have hpos := rademacher_expect_positive_exp (fun ε ↦ lam * T0 ε)
    have hexp_le : 64 * (1 + Real.exp 1) * lam * L * r * Real.sqrt ((d : ℝ) / n) +
        Real.exp 1 * lam ^ 2 * L ^ 2 * r ^ 2 / (2 * n) ≤ 3 * (d : ℝ) := by
      have hid : 64 * (1 + Real.exp 1) * lam * L * r * Real.sqrt ((d : ℝ) / n) +
          Real.exp 1 * lam ^ 2 * L ^ 2 * r ^ 2 / (2 * n) =
          (2 * (1 + Real.exp 1) / Real.exp 1 + 1 / (2048 * Real.exp 1)) * (d : ℝ) := by
        rw [mul_assoc (64 * (1 + Real.exp 1) * lam * L) r (Real.sqrt ((d : ℝ) / n)),
          hrr, hr_sq]
        dsimp only [lam]
        field_simp [hσ.ne', hL.ne', he0.ne', hn_pos.ne']
        ring
      rw [hid]
      exact mul_le_mul_of_nonneg_right peeling_init_coeff_le_three (Nat.cast_nonneg d)
    exact ((Real.log_le_iff_le_exp hpos).mp hlog).trans (Real.exp_le_exp.mpr hexp_le)
  let shellBound : ℕ → ℝ := fun k ↦ Real.exp ((d : ℝ) / (32 * Real.exp 1) *
    (128 * (1 + Real.exp 1) * (2 : ℝ) ^ k - (4 : ℝ) ^ k / 16))
  have hTk_exp : ∀ k : ℕ, ∫ ε, Real.exp (lam * Tk k ε) ∂μR ≤ shellBound k := fun k ↦ by
    have hrk : 0 ≤ (2 : ℝ) ^ (k + 1) * r := by positivity
    have hlog := log_integral_exp_localRademacherSup_le_of_mul_le hn hH hL hrk hB₀ hlam.le
      hBlam hwStar hlip (fun w hw i ↦ hbound w (mem_localBall_iff.mp hw).1 i)
    have hpos := rademacher_expect_positive_exp (fun ε ↦
      lam * localRademacherSup f (localBall W H wStar 0 ((2 : ℝ) ^ (k + 1) * r)) wStar S ε)
    have hloc_exp : ∫ ε, Real.exp (lam *
        localRademacherSup f (localBall W H wStar 0 ((2 : ℝ) ^ (k + 1) * r)) wStar S ε) ∂μR ≤
        Real.exp (64 * (1 + Real.exp 1) * lam * L * ((2 : ℝ) ^ (k + 1) * r) *
          Real.sqrt ((d : ℝ) / n) +
          Real.exp 1 * lam ^ 2 * L ^ 2 * ((2 : ℝ) ^ (k + 1) * r) ^ 2 / (2 * n)) :=
      (Real.log_le_iff_le_exp hpos).mp hlog
    have hpull : ∫ ε, Real.exp (lam * Tk k ε) ∂μR =
        Real.exp (-lam * (((4 : ℝ) ^ k / 8) * σ * r ^ 2)) *
          ∫ ε, Real.exp (lam *
            localRademacherSup f (localBall W H wStar 0 ((2 : ℝ) ^ (k + 1) * r)) wStar S ε)
          ∂μR := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ε ↦ ?_)
      dsimp only [Tk]; rw [← Real.exp_add]; congr 1; ring
    have hid : -lam * (((4 : ℝ) ^ k / 8) * σ * r ^ 2) +
        (64 * (1 + Real.exp 1) * lam * L * ((2 : ℝ) ^ (k + 1) * r) * Real.sqrt ((d : ℝ) / n) +
          Real.exp 1 * lam ^ 2 * L ^ 2 * ((2 : ℝ) ^ (k + 1) * r) ^ 2 / (2 * n)) =
        (d : ℝ) / (32 * Real.exp 1) *
          (128 * (1 + Real.exp 1) * (2 : ℝ) ^ k - (4 : ℝ) ^ k / 16) := by
      have h2k : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      have h4k : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hrk_sq : ((2 : ℝ) ^ (k + 1) * r) ^ 2 =
          4 * (4 : ℝ) ^ k * (L / σ) ^ 2 * ((d : ℝ) / n) := by
        rw [mul_pow, h2k, mul_pow, h4k, hr_sq]; ring
      rw [mul_assoc (64 * (1 + Real.exp 1) * lam * L) ((2 : ℝ) ^ (k + 1) * r) _,
        mul_assoc ((2 : ℝ) ^ (k + 1)) r _, hrr, hrk_sq, hr_sq, h2k]
      dsimp only [lam]
      field_simp [hσ.ne', hL.ne', he0.ne', hn_pos.ne']
      ring
    calc
      ∫ ε, Real.exp (lam * Tk k ε) ∂μR
          = Real.exp (-lam * (((4 : ℝ) ^ k / 8) * σ * r ^ 2)) *
              ∫ ε, Real.exp (lam *
                localRademacherSup f (localBall W H wStar 0 ((2 : ℝ) ^ (k + 1) * r)) wStar S ε)
              ∂μR := hpull
      _ ≤ Real.exp (-lam * (((4 : ℝ) ^ k / 8) * σ * r ^ 2)) *
            Real.exp (64 * (1 + Real.exp 1) * lam * L * ((2 : ℝ) ^ (k + 1) * r) *
              Real.sqrt ((d : ℝ) / n) +
              Real.exp 1 * lam ^ 2 * L ^ 2 * ((2 : ℝ) ^ (k + 1) * r) ^ 2 / (2 * n)) :=
          mul_le_mul_of_nonneg_left hloc_exp (Real.exp_pos _).le
      _ = Real.exp (-lam * (((4 : ℝ) ^ k / 8) * σ * r ^ 2) +
            (64 * (1 + Real.exp 1) * lam * L * ((2 : ℝ) ^ (k + 1) * r) *
              Real.sqrt ((d : ℝ) / n) +
              Real.exp 1 * lam ^ 2 * L ^ 2 * ((2 : ℝ) ^ (k + 1) * r) ^ 2 / (2 * n))) :=
          (Real.exp_add _ _).symm
      _ ≤ shellBound k := Real.exp_le_exp.mpr hid.le
  let signVec (u : Fin n → ℤˣ) : Fin n → ℝ := fun i ↦ ((u i : ℤ) : ℝ)
  have hsumm_pt : ∀ u : Fin n → ℤˣ, Summable (fun k : ℕ ↦ Real.exp (lam * Tk k (signVec u))) := by
    intro u
    let c : ℝ := lam * σ * r ^ 2 / 8
    have hc : 0 < c := by positivity
    have hlt : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ ?_)
      ((summable_geometric_of_lt_one (Real.exp_pos (-c)).le hlt).mul_left
        (Real.exp (lam * B₀)))
    have hsup_le : localRademacherSup f (localBall W H wStar 0 ((2 : ℝ) ^ (k + 1) * r))
        wStar S (signVec u) ≤ B₀ :=
      localRademacherSup_le_of_bound (hwStar_ball _ (by positivity)) hn (hrad_sign u)
        fun w hw i ↦ hbound w (mem_localBall_iff.mp hw).1 i
    have hk_le : (k : ℝ) ≤ (4 : ℝ) ^ k :=
      (le_add_of_nonneg_right zero_le_one).trans (nat_le_four_pow k)
    have hexp_le : lam * Tk k (signVec u) ≤ lam * B₀ + (k : ℝ) * (-c) := by
      dsimp only [Tk, c]
      have h1 : lam * (localRademacherSup f (localBall W H wStar 0 ((2 : ℝ) ^ (k + 1) * r))
          wStar S (signVec u) - (4 : ℝ) ^ k / 8 * σ * r ^ 2) ≤
          lam * B₀ - ((4 : ℝ) ^ k) * (lam * σ * r ^ 2 / 8) := by
        nlinarith [hsup_le, hlam]
      have h2 : (k : ℝ) * (lam * σ * r ^ 2 / 8) ≤ (4 : ℝ) ^ k * (lam * σ * r ^ 2 / 8) :=
        mul_le_mul_of_nonneg_right hk_le (by positivity)
      linarith
    calc
      Real.exp (lam * Tk k (signVec u))
          ≤ Real.exp (lam * B₀ + (k : ℝ) * (-c)) := Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (lam * B₀) * (Real.exp (-c)) ^ k := by
          rw [Real.exp_add, ← Real.exp_nat_mul]
  have hpt_u : ∀ u : Fin n → ℤˣ,
      Real.exp (lam * offsetRademacherSup f W H wStar σ S (signVec u)) ≤
        Real.exp (lam * T0 (signVec u)) + ∑' k : ℕ, Real.exp (lam * Tk k (signVec u)) := by
    intro u
    let ε := signVec u
    let M : ℝ := Real.exp (lam * T0 ε) + ∑' k : ℕ, Real.exp (lam * Tk k ε)
    have hM_pos : 0 < M := add_pos_of_pos_of_nonneg (Real.exp_pos _)
      (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
    have hw_exp : ∀ w ∈ W,
        Real.exp (lam * (rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z) -
          σ / 8 * psdSeminormSq H (w - wStar))) ≤ M := by
      intro w hw
      by_cases hle_r : psdSeminorm H (w - wStar) ≤ r
      · have hw_ball : w ∈ localBall W H wStar 0 r :=
          mem_localBall_iff.mpr ⟨hw, psdSeminorm_nonneg H _, hle_r⟩
        have hsup_bdd : BddAbove ((fun x ↦
            rademacherMultiplierAvg S ε (fun z ↦ f x z - f wStar z)) ''
            localBall W H wStar 0 r) :=
          ⟨B₀, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ (le_abs_self _).trans
            (abs_rademacherMultiplierAvg_le_of_sign hn (hrad_sign u)
              (g := fun z ↦ f x z - f wStar z) (hbound x (mem_localBall_iff.mp hx).1))⟩
        have hval_le : rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z) -
            σ / 8 * psdSeminormSq H (w - wStar) ≤ T0 ε := by
          have h1 : rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z) ≤ T0 ε :=
            le_csSup hsup_bdd ⟨w, hw_ball, rfl⟩
          linarith [mul_nonneg (show (0 : ℝ) ≤ σ / 8 by positivity)
            (psdSeminormSq_nonneg hH (w - wStar))]
        exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hval_le hlam.le)).trans
          (le_add_of_nonneg_right (tsum_nonneg fun _ ↦ (Real.exp_pos _).le))
      · have hgt_r : r < psdSeminorm H (w - wStar) := lt_of_not_ge hle_r
        have hex : ∃ k : ℕ, psdSeminorm H (w - wStar) ≤ (2 : ℝ) ^ (k + 1) * r := by
          obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (psdSeminorm H (w - wStar) / r)
            (by norm_num : (1 : ℝ) < 2)
          refine ⟨m, ?_⟩
          have h1 : psdSeminorm H (w - wStar) < (2 : ℝ) ^ m * r := (div_lt_iff₀ hr).mp hm
          have h2 : (2 : ℝ) ^ m * r ≤ (2 : ℝ) ^ (m + 1) * r :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) (Nat.le_succ m)) hr.le
          exact h1.le.trans h2
        classical
        let k : ℕ := Nat.find hex
        have hk_hi : psdSeminorm H (w - wStar) ≤ (2 : ℝ) ^ (k + 1) * r := Nat.find_spec hex
        have hk_lo : (2 : ℝ) ^ k * r ≤ psdSeminorm H (w - wStar) := by
          rcases hfind : k with _ | k'
          · simpa [hfind] using hgt_r.le
          · have hlt : k' < Nat.find hex := by
              change k' < k
              omega
            have hnot : ¬ (psdSeminorm H (w - wStar) ≤ (2 : ℝ) ^ (k' + 1) * r) :=
              Nat.find_min hex hlt
            exact (lt_of_not_ge hnot).le
        have hw_ball : w ∈ localBall W H wStar 0 ((2 : ℝ) ^ (k + 1) * r) :=
          mem_localBall_iff.mpr ⟨hw, psdSeminorm_nonneg H _, hk_hi⟩
        have hsup_bdd : BddAbove ((fun x ↦
            rademacherMultiplierAvg S ε (fun z ↦ f x z - f wStar z)) ''
            localBall W H wStar 0 ((2 : ℝ) ^ (k + 1) * r)) :=
          ⟨B₀, fun _ ⟨x, hx, hEq⟩ ↦ hEq ▸ (le_abs_self _).trans
            (abs_rademacherMultiplierAvg_le_of_sign hn (hrad_sign u)
              (g := fun z ↦ f x z - f wStar z) (hbound x (mem_localBall_iff.mp hx).1))⟩
        have hrad_le : rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z) ≤
            localRademacherSup f (localBall W H wStar 0 ((2 : ℝ) ^ (k + 1) * r)) wStar S ε :=
          le_csSup hsup_bdd ⟨w, hw_ball, rfl⟩
        have hnorm_lb : (4 : ℝ) ^ k * r ^ 2 ≤ psdSeminormSq H (w - wStar) := by
          have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ (2 : ℝ) ^ k * r) hk_lo 2
          have h4 : ((2 : ℝ) ^ k * r) ^ 2 = (4 : ℝ) ^ k * r ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
          rw [psdSeminorm_sq hH] at hpow
          linarith [hpow]
        have hval_le : rademacherMultiplierAvg S ε (fun z ↦ f w z - f wStar z) -
            σ / 8 * psdSeminormSq H (w - wStar) ≤ Tk k ε := by
          dsimp only [Tk]
          have hpen : ((4 : ℝ) ^ k / 8) * σ * r ^ 2 ≤ σ / 8 * psdSeminormSq H (w - wStar) := by
            nlinarith [mul_le_mul_of_nonneg_left hnorm_lb (by positivity : 0 ≤ σ / 8)]
          linarith
        have hexp_term : Real.exp (lam * Tk k ε) ≤ ∑' j : ℕ, Real.exp (lam * Tk j ε) :=
          (hsumm_pt u).le_tsum k (fun j _ ↦ (Real.exp_pos _).le)
        exact ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hval_le hlam.le)).trans
          hexp_term).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
    have hsup_le : offsetRademacherSup f W H wStar σ S ε ≤ Real.log M / lam := by
      rw [offsetRademacherSup_def]
      refine csSup_le (Set.Nonempty.image _ ⟨wStar, hwStar⟩) ?_
      rintro _ ⟨w, hw, rfl⟩
      exact (le_div_iff₀' hlam).mpr ((Real.le_log_iff_exp_le hM_pos).mpr (hw_exp w hw))
    exact (Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left hsup_le hlam.le).trans_eq
      (mul_div_cancel₀ _ hlam.ne'))).trans_eq (Real.exp_log hM_pos)
  obtain ⟨hs_shell, hshell_sum⟩ := peeling_series_summable_and_le d hd
  have hsum_int : Summable (fun k : ℕ ↦ ∫ ε, Real.exp (lam * Tk k ε) ∂μR) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ (Real.exp_pos _).le)
      hTk_exp hs_shell
  rw [integral_pi_rademacherMeasure_eq_expect_fin
    (fun ε ↦ Real.exp (lam * offsetRademacherSup f W H wStar σ S ε))]
  calc
    𝔼 u : Fin n → ℤˣ, Real.exp (lam * offsetRademacherSup f W H wStar σ S (signVec u))
        ≤ 𝔼 u : Fin n → ℤˣ,
            (Real.exp (lam * T0 (signVec u)) + ∑' k : ℕ, Real.exp (lam * Tk k (signVec u))) :=
          Finset.expect_le_expect fun u _ ↦ hpt_u u
    _ = (𝔼 u : Fin n → ℤˣ, Real.exp (lam * T0 (signVec u))) +
          𝔼 u : Fin n → ℤˣ, ∑' k : ℕ, Real.exp (lam * Tk k (signVec u)) := by
        rw [Finset.expect_add_distrib]
    _ = (𝔼 u : Fin n → ℤˣ, Real.exp (lam * T0 (signVec u))) +
          ∑' k : ℕ, 𝔼 u : Fin n → ℤˣ, Real.exp (lam * Tk k (signVec u)) := by
        congr 1
        simp only [Fintype.expect_eq_sum_div_card, div_eq_mul_inv]
        rw [tsum_mul_right]
        congr 1
        exact (Summable.tsum_finsetSum fun u _ ↦ hsumm_pt u).symm
    _ = (∫ ε, Real.exp (lam * T0 ε) ∂μR) +
          ∑' k : ℕ, (∫ ε, Real.exp (lam * Tk k ε) ∂μR) := by
        rw [integral_pi_rademacherMeasure_eq_expect_fin (fun ε ↦ Real.exp (lam * T0 ε))]
        congr 1
        refine tsum_congr fun k ↦ ?_
        exact (integral_pi_rademacherMeasure_eq_expect_fin (fun ε ↦ Real.exp (lam * Tk k ε))).symm
    _ ≤ Real.exp (3 * d) + ∑' k : ℕ, shellBound k :=
        add_le_add hT0_exp (hsum_int.tsum_le_tsum hTk_exp hs_shell)
    _ ≤ Real.exp (3 * d) +
          (Real.exp 1 + 14 * Real.exp (2048 * (1 + Real.exp 1) ^ 2 * d / Real.exp 1)) := by
        dsimp only [shellBound]
        linarith [hshell_sum]
    _ = Real.exp 1 + Real.exp (3 * d) +
          14 * Real.exp (2048 * (1 + Real.exp 1) ^ 2 * d / Real.exp 1) := by ring

/-- **Probabilistic Lemma `th:exp_moment`**: under `HasLocalNormCondition P W f H σ L` and
`wStar ∈ W`, almost surely over $S \sim P^{\otimes n}$, setting $\lambda = \sigma n / (32 e L^2)$,
$\mathbb{E}_\varepsilon \exp(\lambda\,\mathrm{offsetRademacherSup}(S, \varepsilon)) \le
e + e^{3 d} + 14 e^{2048 (1 + e)^2 d / e}$. -/
theorem ae_integral_exp_offsetRademacherSup_le [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ}
    (h : HasLocalNormCondition P W f H σ L) {wStar : EuclideanSpace ℝ (Fin d)}
    (hwStar : wStar ∈ W) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P),
      ∫ ε, Real.exp ((σ * n / (32 * Real.exp 1 * L ^ 2)) *
          offsetRademacherSup f W (H S) wStar σ S ε)
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) ≤
        Real.exp 1 + Real.exp (3 * d) +
          14 * Real.exp (2048 * (1 + Real.exp 1) ^ 2 * d / Real.exp 1) := by
  obtain ⟨hP, hn, _, _, hσ, hL, _, _, _, _, hH_psd, hae⟩ := hasLocalNormCondition_iff.mp h
  have : IsProbabilityMeasure P := hP
  filter_upwards [hae, ae_forall_mem_abs_sub_le_four_mul_sq_div h hwStar] with S hS hbound
  exact integral_exp_offsetRademacherSup_le hn (hH_psd S) hσ hL hwStar hS.2 hbound

/-- Explicit constant `C_exp = 3 + 2048 * (1 + Real.exp 1) ^ 2 / Real.exp 1` collapsing the three
exponentials of Lemma `th:exp_moment` into `Real.exp (C_exp * d)` when `1 ≤ d`. -/
noncomputable def expMomentCoeff : ℝ :=
  3 + 2048 * (1 + Real.exp 1) ^ 2 / Real.exp 1

/-- Definitional expansion of `expMomentCoeff`. -/
theorem expMomentCoeff_def :
    expMomentCoeff = 3 + 2048 * (1 + Real.exp 1) ^ 2 / Real.exp 1 := by rfl

/-- Positivity of `expMomentCoeff`. -/
theorem expMomentCoeff_pos : 0 < expMomentCoeff := by
  rw [expMomentCoeff_def]; positivity

/-- Single-exponential form of Lemma `th:exp_moment` when `1 ≤ d`: almost surely over
$S \sim P^{\otimes n}$,
$\mathbb{E}_\varepsilon \exp(\lambda\,\mathrm{offsetRademacherSup}(S, \varepsilon)) \le
\exp(\mathrm{expMomentCoeff} \cdot d)$. -/
theorem ae_integral_exp_offsetRademacherSup_le_exp_mul [MeasurableSpace 𝒵] {P : Measure 𝒵}
    {W : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    {H : (Fin n → 𝒵) → Matrix (Fin d) (Fin d) ℝ} {σ L : ℝ} (hd : 1 ≤ d)
    (h : HasLocalNormCondition P W f H σ L) {wStar : EuclideanSpace ℝ (Fin d)}
    (hwStar : wStar ∈ W) :
    ∀ᵐ S ∂(Measure.pi fun _ : Fin n ↦ P),
      ∫ ε, Real.exp ((σ * n / (32 * Real.exp 1 * L ^ 2)) *
          offsetRademacherSup f W (H S) wStar σ S ε)
        ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure) ≤
        Real.exp (expMomentCoeff * d) := by
  have he_gt : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let A : ℝ := 2048 * (1 + Real.exp 1) ^ 2 * d / Real.exp 1
  have h1 : 1 ≤ A := by
    dsimp only [A]
    rw [le_div_iff₀ he0]
    nlinarith [sq_nonneg (1 + Real.exp 1)]
  have h3d : 3 * (d : ℝ) ≤ A := by
    have hcoeff : 3 * Real.exp 1 ≤ 2048 * (1 + Real.exp 1) ^ 2 := by nlinarith
    dsimp only [A]
    rw [le_div_iff₀ he0]
    nlinarith [hd1]
  have hsum_le : Real.exp 1 + Real.exp (3 * d) + 14 * Real.exp A ≤ Real.exp (3 + A) := by
    have h16_le_e3 : (16 : ℝ) ≤ Real.exp 3 := by
      have hsq : (2.71 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by nlinarith
      have he3_pow : (16 : ℝ) ≤ (Real.exp 1) ^ 3 := by nlinarith
      have he3 : (Real.exp 1) ^ 3 = Real.exp 3 := by
        rw [← Real.exp_nat_mul]; norm_num
      linarith
    calc
      Real.exp 1 + Real.exp (3 * d) + 14 * Real.exp A
          ≤ Real.exp A + Real.exp A + 14 * Real.exp A := by
            gcongr
      _ = 16 * Real.exp A := by ring
      _ ≤ Real.exp 3 * Real.exp A := mul_le_mul_of_nonneg_right h16_le_e3 (Real.exp_pos _).le
      _ = Real.exp (3 + A) := (Real.exp_add 3 A).symm
  have hexp_le : 3 + A ≤ expMomentCoeff * d := by
    rw [expMomentCoeff_def]
    dsimp only [A]
    have hmul : (3 : ℝ) ≤ 3 * (d : ℝ) := by linarith
    calc
      3 + 2048 * (1 + Real.exp 1) ^ 2 * (d : ℝ) / Real.exp 1
          ≤ 3 * (d : ℝ) + 2048 * (1 + Real.exp 1) ^ 2 * (d : ℝ) / Real.exp 1 := by linarith
      _ = (3 + 2048 * (1 + Real.exp 1) ^ 2 / Real.exp 1) * (d : ℝ) := by ring
  filter_upwards [ae_integral_exp_offsetRademacherSup_le h hwStar] with S hS
  exact hS.trans (hsum_le.trans (Real.exp_le_exp.mpr hexp_le))

end ExpMoment

end Papers.arxiv_2302_10726

end
