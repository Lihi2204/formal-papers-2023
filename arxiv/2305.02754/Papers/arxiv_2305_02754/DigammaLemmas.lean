module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiehong Zhao, Miaokun Wang, "A lower bound
   for the beta function", arXiv:2305.02754, https://arxiv.org/abs/2305.02754. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.DigammaBounds.AlzerIvady
public import PaperLib.Analysis.SpecialFunctions.DigammaBounds.YangPolygammaSharp

/-!
# Section 1 & Section 2 Background Recalls: Ivády, Alzer (Lemma 2.1), and Yang (Lemma 2.2)

Provides 1-to-1 recalls inside `namespace Papers.arxiv_2305_02754` of the cited background
inequalities from `arXiv:2305.02754v1` proved in `PaperLib` under standard Lean axioms:

- **Section 1, `\eqref{inequal-Ivady}`**: Ivády's double inequality and sharp boundary equality
  characterizations (`ivady_beta_lower`, `ivady_beta_upper`, `ivady_beta_lower_eq_iff`,
  `ivady_beta_upper_eq_iff`).
- **Section 2, Lemma 2.1**: Alzer's telescoping rational lower bound for
  `\psi(x + 1) - \psi(x + s)` (`alzer_digamma_sub_gt`).
- **Section 2, Lemma 2.2**: Yang's approximant family
  `\mathcal{L}(x, a)` and its derivatives, critical constants `a_1, a_2, a_3`, full sharp
  trigamma and tetragamma chains (`lemma_2_2_trigamma`, `lemma_2_2_tetragamma`), and
  best-possible constant characterizations.
-/

public section

namespace Papers.arxiv_2305_02754

open Set

/-- Ivády's lower bound on Euler's beta function (`\eqref{inequal-Ivady}`). -/
theorem ivady_beta_lower {x y : ℝ} (hx : x ∈ Ioc 0 1) (hy : y ∈ Ioc 0 1) :
    (x + y - x * y) / (x * y) ≤ ProbabilityTheory.beta x y :=
  ProbabilityTheory.ivady_beta_lower hx hy

/-- Ivády's upper bound on Euler's beta function (`\eqref{inequal-Ivady}`). -/
theorem ivady_beta_upper {x y : ℝ} (hx : x ∈ Ioc 0 1) (hy : y ∈ Ioc 0 1) :
    ProbabilityTheory.beta x y ≤ (x + y) / (x * y * (1 + x * y)) :=
  ProbabilityTheory.ivady_beta_upper hx hy

/-- Sharp equality locus `x = 1 ∨ y = 1` for Ivády's lower bound on `(0, 1] × (0, 1]`. -/
theorem ivady_beta_lower_eq_iff {x y : ℝ} (hx : x ∈ Ioc 0 1) (hy : y ∈ Ioc 0 1) :
    ProbabilityTheory.beta x y = (x + y - x * y) / (x * y) ↔ x = 1 ∨ y = 1 :=
  ProbabilityTheory.ivady_beta_lower_eq_iff hx hy

/-- Sharp equality locus `x = 1 ∨ y = 1` for Ivády's upper bound on `(0, 1] × (0, 1]`. -/
theorem ivady_beta_upper_eq_iff {x y : ℝ} (hx : x ∈ Ioc 0 1) (hy : y ∈ Ioc 0 1) :
    ProbabilityTheory.beta x y = (x + y) / (x * y * (1 + x * y)) ↔ x = 1 ∨ y = 1 :=
  ProbabilityTheory.ivady_beta_upper_eq_iff hx hy

/-- **Lemma 2.1**: Alzer's telescoping rational lower bound for
`\psi(x + 1) - \psi(x + s)` with `x > 0` and `s ∈ (0, 1)`. -/
theorem alzer_digamma_sub_gt (n : ℕ) {x s : ℝ} (hx : 0 < x) (hs : s ∈ Ioo 0 1) :
    (1 - s) * (1 / (x + s + n) + ∑ i ∈ Finset.range n, 1 / ((x + i + 1) * (x + i + s))) <
      Real.digamma (x + 1) - Real.digamma (x + s) :=
  Real.alzer_digamma_sub_gt n hx hs

/-- Yang's logarithmic digamma approximant `\mathcal{L}(x, a)` from Section 2. -/
noncomputable abbrev yangDigammaApprox : ℝ → ℝ → ℝ := Real.yangDigammaApprox

/-- First derivative `\mathcal{L}_x(x, a)` approximating `\psi'(x + 1)` from Section 2. -/
noncomputable abbrev yangTrigammaApprox : ℝ → ℝ → ℝ := Real.yangTrigammaApprox

/-- Second derivative `\mathcal{L}_{xx}(x, a)` approximating `\psi''(x + 1)` from Section 2. -/
noncomputable abbrev yangTetragammaApprox : ℝ → ℝ → ℝ := Real.yangTetragammaApprox

/-- Critical constant `a_1` in Lemma 2.2. -/
noncomputable abbrev yangCriticalA1 : ℝ := Real.yangCriticalA1

/-- Critical constant `a_2` in Lemma 2.2. -/
noncomputable abbrev yangCriticalA2 : ℝ := Real.yangCriticalA2

/-- Critical constant `a_3` in Lemma 2.2. -/
noncomputable abbrev yangCriticalA3 : ℝ := Real.yangCriticalA3

/-- Rational specialization `\mathcal{L}_x(x, 2 / 5)` from Section 2. -/
theorem yangTrigammaApprox_two_fifths (x : ℝ) :
    yangTrigammaApprox x (2 / 5) =
      3 * (1 + 2 * x) * (61 + 90 * x + 90 * x ^ 2) /
        (2 * (11 + 15 * x + 15 * x ^ 2) * (5 + 18 * x + 18 * x ^ 2)) :=
  Real.yangTrigammaApprox_two_fifths x

/-- Rational specialization `\mathcal{L}_x(x, 4 / 5)` from Section 2. -/
theorem yangTrigammaApprox_four_fifths (x : ℝ) :
    yangTrigammaApprox x (4 / 5) =
      3 * (1 + 2 * x) * (199 + 180 * x + 180 * x ^ 2) /
        (2 * (17 + 15 * x + 15 * x ^ 2) * (11 + 36 * x + 36 * x ^ 2)) :=
  Real.yangTrigammaApprox_four_fifths x

/-- Rational specialization `\mathcal{L}_{xx}(x, 2 / 5)` from Section 2. -/
theorem yangTetragammaApprox_two_fifths (x : ℝ) :
    yangTetragammaApprox x (2 / 5) =
      -(3 * (4993 + 36546 * x + 110526 * x ^ 2 + 196560 * x ^ 3 +
          219780 * x ^ 4 + 145800 * x ^ 5 + 48600 * x ^ 6) /
        (2 * (11 + 15 * x + 15 * x ^ 2) ^ 2 * (5 + 18 * x + 18 * x ^ 2) ^ 2)) :=
  Real.yangTetragammaApprox_two_fifths x

/-- Rational specialization `\mathcal{L}_{xx}(x, 4 / 5)` from Section 2. -/
theorem yangTetragammaApprox_four_fifths (x : ℝ) :
    yangTetragammaApprox x (4 / 5) =
      -(3 * (46537 + 322206 * x + 784446 * x ^ 2 + 1118880 * x ^ 3 +
          1045440 * x ^ 4 + 583200 * x ^ 5 + 194400 * x ^ 6) /
        (2 * (17 + 15 * x + 15 * x ^ 2) ^ 2 * (11 + 36 * x + 36 * x ^ 2) ^ 2)) :=
  Real.yangTetragammaApprox_four_fifths x

/-- Strict antitonicity of `a ↦ \mathcal{L}_x(x, a)` on `(1 / 15, ∞)` for `x ≥ 0`. -/
theorem strictAntiOn_yangTrigammaApprox {x : ℝ} (hx : 0 ≤ x) :
    StrictAntiOn (yangTrigammaApprox x) (Ioi (1 / 15)) :=
  Real.strictAntiOn_yangTrigammaApprox hx

/-- Strict monotonicity of `a ↦ \mathcal{L}_{xx}(x, a)` on `(1 / 15, ∞)` for `x ≥ 0`. -/
theorem strictMonoOn_yangTetragammaApprox {x : ℝ} (hx : 0 ≤ x) :
    StrictMonoOn (yangTetragammaApprox x) (Ioi (1 / 15)) :=
  Real.strictMonoOn_yangTetragammaApprox hx

/-- Existence and uniqueness of `a_3 ∈ (1 / 15, ∞)` solving `\mathcal{L}_{xx}(0, a) = \psi''(1)`. -/
theorem existsUnique_yangCriticalA3 :
    ∃! a : ℝ, a ∈ Ioi (1 / 15) ∧ yangTetragammaApprox 0 a = Real.polygamma 2 1 :=
  Real.existsUnique_yangCriticalA3

/-- Endpoint identity `\mathcal{L}_x(0, a_2) = \psi'(1)`. -/
theorem yangTrigammaApprox_zero_yangCriticalA2 :
    yangTrigammaApprox 0 yangCriticalA2 = Real.polygamma 1 1 :=
  Real.yangTrigammaApprox_zero_yangCriticalA2

/-- Endpoint identity `\mathcal{L}_{xx}(0, a_3) = \psi''(1)`. -/
theorem yangTetragammaApprox_zero_yangCriticalA3 :
    yangTetragammaApprox 0 yangCriticalA3 = Real.polygamma 2 1 :=
  Real.yangTetragammaApprox_zero_yangCriticalA3

/-- Strict ordering `1 / 15 < 2 / 5 < a_3 < a_2 < a_1 < 4 / 5` of the Lemma 2.2 constants. -/
theorem yangCriticalA_strict_chain :
    (1 : ℝ) / 15 < 2 / 5 ∧ 2 / 5 < yangCriticalA3 ∧ yangCriticalA3 < yangCriticalA2 ∧
      yangCriticalA2 < yangCriticalA1 ∧ yangCriticalA1 < 4 / 5 :=
  Real.yangCriticalA_strict_chain

/-- **Lemma 2.2**: full sharp trigamma chain on `(0, ∞)`. -/
theorem lemma_2_2_trigamma {x : ℝ} (hx : 0 < x) :
    yangTrigammaApprox x (4 / 5) < yangTrigammaApprox x yangCriticalA1 ∧
      yangTrigammaApprox x yangCriticalA1 < Real.polygamma 1 (x + 1) ∧
      Real.polygamma 1 (x + 1) < yangTrigammaApprox x yangCriticalA2 ∧
      yangTrigammaApprox x yangCriticalA2 < yangTrigammaApprox x (2 / 5) :=
  Real.yangTrigammaApprox_chain hx

/-- **Lemma 2.2**: full sharp tetragamma chain on `(0, ∞)`. -/
theorem lemma_2_2_tetragamma {x : ℝ} (hx : 0 < x) :
    yangTetragammaApprox x (2 / 5) < yangTetragammaApprox x yangCriticalA3 ∧
      yangTetragammaApprox x yangCriticalA3 < Real.polygamma 2 (x + 1) ∧
      Real.polygamma 2 (x + 1) < yangTetragammaApprox x yangCriticalA1 ∧
      yangTetragammaApprox x yangCriticalA1 < yangTetragammaApprox x (4 / 5) :=
  Real.yangTetragammaApprox_chain hx

/-- Best-possible characterization of `a_1` for the trigamma lower bound in Lemma 2.2. -/
theorem yangTrigammaApprox_a1_best {a : ℝ} (ha : 1 / 15 < a) :
    (∀ x > 0, yangTrigammaApprox x a < Real.polygamma 1 (x + 1)) ↔ yangCriticalA1 ≤ a :=
  Real.forall_yangTrigammaApprox_lt_polygamma_one_iff ha

/-- Best-possible characterization of `a_2` for the trigamma upper bound in Lemma 2.2. -/
theorem yangTrigammaApprox_a2_best {a : ℝ} (ha : 1 / 15 < a) :
    (∀ x > 0, Real.polygamma 1 (x + 1) < yangTrigammaApprox x a) ↔ a ≤ yangCriticalA2 :=
  Real.forall_polygamma_one_lt_yangTrigammaApprox_iff ha

/-- Best-possible characterization of `a_3` for the tetragamma lower bound in Lemma 2.2. -/
theorem yangTetragammaApprox_a3_best {a : ℝ} (ha : 1 / 15 < a) :
    (∀ x > 0, yangTetragammaApprox x a < Real.polygamma 2 (x + 1)) ↔ a ≤ yangCriticalA3 :=
  Real.forall_yangTetragammaApprox_lt_polygamma_two_iff ha

/-- Best-possible characterization of `a_1` for the tetragamma upper bound in Lemma 2.2. -/
theorem yangTetragammaApprox_a1_best {a : ℝ} (ha : 1 / 15 < a) :
    (∀ x > 0, Real.polygamma 2 (x + 1) < yangTetragammaApprox x a) ↔ yangCriticalA1 ≤ a :=
  Real.forall_polygamma_two_lt_yangTetragammaApprox_iff ha

end Papers.arxiv_2305_02754
