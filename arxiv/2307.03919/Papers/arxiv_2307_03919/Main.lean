module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhu Prasad Tripathy, Bijan Kumar Patel,
   "Common terms of generalized Pell and Narayana's cows sequences", arXiv:2307.03919,
   https://arxiv.org/abs/2307.03919v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Int.KPell
public import PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent
public import PaperLib.NumberTheory.Real.SupergoldenRatio
public import Papers.arxiv_2307_03919.Narayana

import Mathlib.Tactic
import Papers.arxiv_2307_03919.FibNarayana
import Papers.arxiv_2307_03919.FiniteSearch
import Papers.arxiv_2307_03919.LargeK
import Papers.arxiv_2307_03919.SmallKCert

/-!
# Main Theorem: Common Terms of $k$-Generalized Pell and Narayana's Cows Sequences

This module assembles the complete classification of common terms of the $k$-generalized Pell
sequence `Int.kPellStdSeq k` ($k \ge 2$) and Narayana's cows sequence `narayana` from Bibhu Prasad
Tripathy and Bijan Kumar Patel, *"Common terms of generalized Pell and Narayana's cows sequences"*
(`arXiv:2307.03919v1`).

## Main declarations

* `Papers.arxiv_2307_03919.theorem_1_1`: Complete classification of all solutions to
  $P_n^{(k)} = N_m$ in non-negative integers $n, m \in \mathbb{N}$ and $k \ge 2$ (Theorem 1.1).
* `Papers.arxiv_2307_03919.theorem_1_1_pos`: Restriction of Theorem 1.1 to strictly positive
  integers $n \ge 1$, $m \ge 1$, $k \ge 2$.
* `Papers.arxiv_2307_03919.theorem_2_4`: Matveev's explicit lower bound for linear forms in
  logarithms of positive real algebraic numbers (Theorem 2.4), directly derived
  from `PaperLib.Real.matveev_linearForm_log`.
* `Papers.arxiv_2307_03919.theorem_1_1_solutions_inhabited`: Joint non-vacuity witness verifying
  that every solution family in Theorem 1.1 is realized on concrete non-negative integers.
* `Papers.arxiv_2307_03919.delta_cardano_typo_ne_conj`,
  `Papers.arxiv_2307_03919.lemma_2_6_strict_counterexample_zero`: Compiling counterexamples
  documenting the Cardano conjugate typo (Section 2.2, line 140) and the strictness edge case
  $x = 0$ in Lemma 2.6.

## Source correspondence

* `main.tex` (`arXiv:2307.03919v1`):
  - Section 1, Theorem 1.1 (lines 67–73): `theorem_1_1`, `theorem_1_1_pos`.
  - Section 2.3, Theorem 2.4 (lines 183–200): `theorem_2_4`.
  - Section 2.2 (line 140) and Section 2.5 (lines 220–229):
    `delta_cardano_typo_ne_conj`, `lemma_2_6_strict_counterexample_zero`.
-/

namespace Papers.arxiv_2307_03919

public section

/-- **Theorem 2.4 (Matveev's lower bound for linear forms in logarithms)**:
for positive real algebraic numbers $\eta_1, \dots, \eta_s$ in a real number field
$\mathbb{L} \subseteq \mathbb{R}$ of degree $d_{\mathbb{L}} = [\mathbb{L} : \mathbb{Q}]$ and
nonzero integers $a_1, \dots, a_s$ with
$\Lambda := \prod_{j=1}^s \eta_j^{a_j} - 1 \ne 0$, if $|a_j| \le D$ and
$\max\{d_{\mathbb{L}} h(\eta_j), |\log \eta_j|, 0.16\} \le B_j$ for all $j$, then
$$-\log |\Lambda| \le 1.4 \cdot 30^{s+3} s^{4.5} d_{\mathbb{L}}^2 (1 + \log d_{\mathbb{L}})
  (1 + \log D) \prod_{j=1}^s B_j.$$
Directly derived from the allowlisted published pillar `PaperLib.Real.matveev_linearForm_log`. -/
theorem theorem_2_4 {s : ℕ} (hs : 1 ≤ s) (L : IntermediateField ℚ ℝ) [FiniteDimensional ℚ L]
    (η : Fin s → L) (a : Fin s → ℤ) (D : ℝ) (B : Fin s → ℝ)
    (hη_pos : ∀ j : Fin s, 0 < (η j : ℝ))
    (ha_ne : ∀ j : Fin s, a j ≠ 0)
    (hΛ : PaperLib.Real.mulLinearFormSubOne a (fun j ↦ (η j : ℝ)) ≠ 0)
    (hD : ∀ j : Fin s, |(a j : ℝ)| ≤ D)
    (hB : ∀ j : Fin s,
      max ((Module.finrank ℚ L : ℝ) * NumberField.absLogHeight₁ (η j : ℝ))
        (max |Real.log (η j : ℝ)| 0.16) ≤ B j) :
    -Real.log |PaperLib.Real.mulLinearFormSubOne a (fun j ↦ (η j : ℝ))| ≤
      1.4 * 30 ^ (s + 3) * (s : ℝ) ^ (4.5 : ℝ) * (Module.finrank ℚ L : ℝ) ^ 2 *
        (1 + Real.log (Module.finrank ℚ L)) * (1 + Real.log D) * ∏ j, B j := by
  have h := PaperLib.Real.matveev_linearForm_log hs L η a D B hη_pos ha_ne hΛ hD hB
  rw [PaperLib.Real.matveevLowerBoundRHS_def] at h
  linarith

/-- **Theorem 1.1 (Tripathy–Patel, `arXiv:2307.03919v1`)**:
all solutions of the Diophantine equation $P_n^{(k)} = N_m$ in non-negative integers
$(n, m)$ with $k \ge 2$ are given by:
- $P_1^{(k)} = N_0 = N_1 = N_2 = 1$ (for all $k \ge 2$),
- $P_2^{(k)} = N_3 = 2$ (for all $k \ge 2$),
- $P_4^{(k)} = N_8 = 13$ (for all $k \ge 3$), and
- $P_6^{(4)} = N_{13} = 88$.

Proved under standard Lean axioms together with the allowlisted published theorem
`PaperLib.NumberField.matveev_reducedDegree_linearForm_log` (via
`PaperLib.Real.matveev_linearForm_log` in
`PaperLib.NumberTheory.DiophantineApproximation.MatveevLaurent`).
-/
theorem theorem_1_1 {k n m : ℕ} (hk : 2 ≤ k) :
    Int.kPellStdSeq k n = (narayana m : ℤ) ↔
      (n = 1 ∧ (m = 0 ∨ m = 1 ∨ m = 2)) ∨
      (n = 2 ∧ m = 3) ∨
      (n = 4 ∧ 3 ≤ k ∧ m = 8) ∨
      (k = 4 ∧ n = 6 ∧ m = 13) := by
  constructor
  · intro hsol
    by_cases hn4 : n ≤ 4
    · rcases (kPellStdSeq_le_four_iff hk hn4).mp hsol with h1 | h2 | h4
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h4))
    · have hn5 : 5 ≤ n := by omega
      by_cases hnk : n ≤ k + 1
      · exact absurd hsol (no_solution_mid_range hk hn5 hnk)
      · have hnk2 : k + 2 ≤ n := by omega
        by_cases hk360 : k ≤ 360
        · exact Or.inr (Or.inr (Or.inr (small_k_solutions hk hk360 hnk2 hsol)))
        · exact absurd hsol (no_solution_large_k (by omega) hnk2)
  · rintro (h1 | h2 | h4 | h6)
    · exact (kPellStdSeq_le_four_iff hk (by omega)).mpr (Or.inl h1)
    · exact (kPellStdSeq_le_four_iff hk (by omega)).mpr (Or.inr (Or.inl h2))
    · exact (kPellStdSeq_le_four_iff hk (by omega)).mpr (Or.inr (Or.inr h4))
    · rcases h6 with ⟨rfl, rfl, rfl⟩
      exact kPellStdSeq_eq_narayana_of_four_six

/-- Positive-index specialization of `theorem_1_1`: when restricting to $m \ge 1$ with $k \ge 2$
(noting that $n = 0$ already admits no solutions), the solutions of $P_n^{(k)} = N_m$ are
$P_1^{(k)} = N_1 = N_2$, $P_2^{(k)} = N_3$, $P_4^{(k)} = N_8$ ($k \ge 3$), and
$P_6^{(4)} = N_{13}$. -/
theorem theorem_1_1_pos {k n m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    Int.kPellStdSeq k n = (narayana m : ℤ) ↔
      (n = 1 ∧ (m = 1 ∨ m = 2)) ∨
      (n = 2 ∧ m = 3) ∨
      (n = 4 ∧ 3 ≤ k ∧ m = 8) ∨
      (k = 4 ∧ n = 6 ∧ m = 13) := by
  rw [theorem_1_1 hk]
  omega

/-- Concrete non-vacuity witness verifying that all four solution families of `theorem_1_1`
are inhabited on explicit $(k, n, m)$ triples. -/
theorem theorem_1_1_solutions_inhabited :
    Int.kPellStdSeq 2 1 = (narayana 0 : ℤ) ∧
    Int.kPellStdSeq 2 1 = (narayana 1 : ℤ) ∧
    Int.kPellStdSeq 2 1 = (narayana 2 : ℤ) ∧
    Int.kPellStdSeq 2 2 = (narayana 3 : ℤ) ∧
    Int.kPellStdSeq 3 4 = (narayana 8 : ℤ) ∧
    Int.kPellStdSeq 4 6 = (narayana 13 : ℤ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, kPellStdSeq_eq_narayana_of_four_six⟩
  · exact (theorem_1_1 (k := 2) (by omega)).mpr (Or.inl ⟨rfl, Or.inl rfl⟩)
  · exact (theorem_1_1 (k := 2) (by omega)).mpr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
  · exact (theorem_1_1 (k := 2) (by omega)).mpr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
  · exact (theorem_1_1 (k := 2) (by omega)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · exact (theorem_1_1 (k := 3) (by omega)).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega, rfl⟩)))

/-! ### Source discrepancy counterexamples -/

/-- Counterexample for the typographical Cardano formula for $\delta = \bar{\beta}$ on line 140
of `main.tex` (`arXiv:2307.03919v1`): with
$w = \frac{-1 + i\sqrt{3}}{2}$, the expression $\frac{1}{3} + w R + w^2 R$ (where both cube-root
terms share the same real radical $R = (29/54 + \sqrt{31/108})^{1/3}$) simplifies to the real
number $\frac{1}{3} - R$ because $w + w^2 = -1$, and therefore cannot equal the non-real
conjugate `starRingEnd ℂ Complex.supergoldenConj`. -/
theorem delta_cardano_typo_ne_conj (R : ℝ) :
    let w : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
    (1 / 3 : ℂ) + w * (R : ℂ) + w ^ 2 * (R : ℂ) ≠
      starRingEnd ℂ Complex.supergoldenConj := by
  intro w heq
  have hw : w + w ^ 2 = -1 := by
    have hs3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    dsimp [w]
    ring_nf
    rw [Complex.I_sq, hs3]
    ring
  have hlhs : (1 / 3 : ℂ) + w * (R : ℂ) + w ^ 2 * (R : ℂ) = ((1 / 3 - R : ℝ) : ℂ) := by
    have hmul : w * (R : ℂ) + w ^ 2 * (R : ℂ) = (w + w ^ 2) * (R : ℂ) := by ring
    rw [add_assoc, hmul, hw]
    push_cast
    ring
  rw [hlhs] at heq
  have him := congrArg Complex.im heq
  simp only [Complex.ofReal_im, Complex.conj_im] at him
  linarith [Complex.supergoldenConj_im_pos]

/-- Counterexample for the strict inequalities in Lemma 2.6 (lines 220–229 of
`main.tex`, `arXiv:2307.03919v1`): at $a = 1 / 2 \in (0, 1)$ and
$x = 0$ (which satisfies $|x| < a$), both sides of each inequality equal $0$, so both strict
inequalities fail. -/
theorem lemma_2_6_strict_counterexample_zero :
    ∃ a x : ℝ, 0 < a ∧ a < 1 ∧ |x| < a ∧
      ¬ (|Real.log (1 + x)| < (-Real.log (1 - a) / a) * |x|) ∧
      ¬ (|x| < (a / (1 - Real.exp (-a))) * |Real.exp x - 1|) := by
  refine ⟨1 / 2, 0, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;> simp

end

end Papers.arxiv_2307_03919
