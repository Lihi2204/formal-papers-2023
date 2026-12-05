module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter A. Kehowski, "Fibonacci Cycles and
   Fixed Points", arXiv:2310.04439 (v1), https://arxiv.org/abs/2310.04439. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04439.Beardon
public import Papers.arxiv_2310_04439.FibonacciCycles

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formalization Counterexamples (`arXiv:2310.04439v1`)

This module provides compiling counterexamples on canonical carriers (`Nat.digits`, `Nat.fib`,
`Polynomial ℚ`) for each statement discrepancy in `main.tex`
(`arXiv:2310.04439v1`) recorded in `README.md#formalization-notes`.

## Main declarations

* `erratum_fixedpointsuv_upper_bound`: at `b = 3`, `5 = 1.2|_3` is a fixed point corresponding to
  `(u, v) = (-1, 3)` with `v = b` rather than `v < b` (`eqn:fixedpointsuv`, `main.tex:214`).
* `erratum_psiminus_boundary_pair`: for `n = 2` (`N = 5`, `b = F_4 = 3`), `[4, 1] ∈ 𝒫_-(5)` is
  fixed by `ψ_-`, whereas `Ψ_-([4, 1]) = 10` satisfies `S_3(10) = 2 ≠ 10` (`eqn:psiminus`,
  `thm:fullfibminus`, `main.tex:424–428, 486`).
* `erratum_fibminuscycle_n_eq_two`: at `n = 2`, `F_2.F_3|_{F_4} = 5` is a fixed point of `S_3`
  (`minimalPeriod = 1`), not a cycle of length at least `2` (`thm:fibminuscycle`, `main.tex:490`).
* `erratum_arithFibonacci_ii_n_eq_two`: at `n = 2`, `(F_2 + F_1 k).(F_3 + F_2 k)|_{F_4 + F_3 k}`
  is a fixed point of `S_{3 + 2k}` (`minimalPeriod = 1`), not a cycle of length at least `2`
  (`thm:arithFibonacci-ii`, `main.tex:839`).
* `erratum_fixed_points_fib_not_isolated_on_nat`: at `n = 1`, `F_2.F_3|_{F_4} = 5` has preimage
  `7 = 2.1|_3 ≠ 5` under `S_3`, and `F_2.F_5|_{F_8} = 26` has preimage `106 = 5.1|_{21} ≠ 26`
  under `S_{21}` (`thm:fixed-points-fib`, `main.tex:526`).
* `erratum_companion_fib_n_eq_one`: at `n = 1` (`b = F_3 = 2`), `F_3 F_1 * b + F_2 F_1 = 5` is not
  fixed by `S_2` (`thm:companion-fib` `(a)`, `thm:companion-arith-fib`, `main.tex:545, 660`).
* `erratum_companion_triangular_swapped_bases`: at `n = 2`, `T_2.T_3|_7 = 27` is not fixed in
  base `7` and `T_3.T_2|_{13} = 81` is not fixed in base `13`, whereas `T_2.T_3|_{13} = 45` and
  `T_3.T_2|_7 = 45` are fixed (`thm:companion-triangular`, `main.tex:675`).
* `erratum_pellfibcycle_ii_top_index`: at `n = 1`, `i = n + 1 = 2`, `k = 1`, the `k^2` coefficient
  is `p_1(x) = 1 ≠ 0` and `polySumSqDigits b (x_1 * b + x_0) ≠ y_1 * b + y_0` over `ℚ[X]`
  (`thm:pellfibcycle-ii`, `main.tex:1003`).
* `erratum_pell_cycle_degenerate_base_cases`: at `n = 1` for Type I and `n = 2` for Type II, the
  Pell polynomial orbits have `minimalPeriod = 1` (fixed points, not cycles of length `≥ 2`).

## Source correspondence

Corresponds to the source discrepancies documented in `README.md#formalization-notes` for
`arXiv:2310.04439v1`.
-/

namespace Papers.arxiv_2310_04439

open Polynomial

public section

/-- **Erratum 1 (`eqn:fixedpointsuv`, `main.tex:214`)**: At `b = 3`, the fixed point `5 = 1.2|_3`
corresponds to `(u, v) = (2 * 1 - 3, 2 * 2 - 1) = (-1, 3)`, which has `v = b` rather than
`v < b`. -/
theorem erratum_fixedpointsuv_upper_bound :
    Function.IsFixedPt (sumSqDigits 3) (1 * 3 + 2) ∧
      ((-1 : ℤ), (3 : ℤ)) ∈ fixedPointUVFinset 3 ∧
      ¬ ((-1 : ℤ), (3 : ℤ)).2 < 3 := by
  refine ⟨?_, ?_, by omega⟩
  · change sumSqDigits 3 (1 * 3 + 2) = 1 * 3 + 2
    rw [sumSqDigits_two_digits (by decide) (by decide) (by decide)]
    norm_num
  · rw [mem_fixedPointUVFinset]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by norm_num, ?_, ⟨1, by ring⟩⟩
    decide

/-- **Erratum 2 (`eqn:psiminus`, `thm:fullfibminus`, `main.tex:424–428, 486`)**: For `n = 2`
(`N = 5`, `b = F_4 = 3`), the boundary pair `[4, 1] ∈ 𝒫_-(5)` is fixed by `ψ_-`, yet
`Ψ_-([4, 1]) = F_4 * F_4 + F_1 = 10` is not fixed by `S_3` (`S_3(10) = 2 ≠ 10`). -/
theorem erratum_psiminus_boundary_pair :
    let z : PairsMinus 5 := ⟨4, 1, by omega, by omega, ⟨0, rfl⟩⟩
    Function.IsFixedPt (psiMinus (odd_two_mul_add_one 2)) z ∧
      ¬ Function.IsFixedPt (sumSqDigits (Nat.fib 4)) (PsiMinus z) := by
  dsimp only
  have hpsi : psiMinus (odd_two_mul_add_one 2)
      ⟨4, 1, by omega, by omega, ⟨0, rfl⟩⟩ =
      ⟨4, 1, by omega, by omega, ⟨0, rfl⟩⟩ := by
    ext <;> simp
  refine ⟨hpsi, ?_⟩
  have h := not_sumSqDigits_PsiMinus_boundary (n := 2) le_rfl
  dsimp only at h
  intro hfix
  rw [hpsi] at h
  exact h hfix

/-- **Erratum 3 (`thm:fibminuscycle`, `main.tex:490`)**: At `n = 2` (`N = 5`, `b = F_4 = 3`),
`F_2.F_3|_3 = 5` is a fixed point (`minimalPeriod = 1`), contradicting the definition of a cycle
as having length at least `2` (`main.tex:187`). -/
theorem erratum_fibminuscycle_n_eq_two :
    Function.IsFixedPt (sumSqDigits (Nat.fib 4)) (Nat.fib 2 * Nat.fib 4 + Nat.fib 3) ∧
      ¬ IsCycle (sumSqDigits (Nat.fib 4)) (Nat.fib 2 * Nat.fib 4 + Nat.fib 3) := by
  refine ⟨fibminuscycle_two_fixedPt, ?_⟩
  rw [isCycle_iff, Function.minimalPeriod_eq_one_iff_isFixedPt.mpr fibminuscycle_two_fixedPt]
  omega

/-- **Erratum 4 (`thm:arithFibonacci-ii`, `main.tex:839`)**: At `n = 2` (`N = 5`,
`b = F_4 + F_3 k = 3 + 2k`), `(F_2 + F_1 k).(F_3 + F_2 k)|_b` is a fixed point of `S_b` for every
`k : ℕ`, so `minimalPeriod = 1` rather than `≥ 2`. -/
theorem erratum_arithFibonacci_ii_n_eq_two (k : ℕ) :
    let b := Nat.fib 4 + Nat.fib 3 * k
    let a := (Nat.fib 2 + Nat.fib 1 * k) * b + (Nat.fib 3 + Nat.fib 2 * k)
    Function.IsFixedPt (sumSqDigits b) a ∧ ¬ IsCycle (sumSqDigits b) a := by
  intro b a
  have hb : 2 ≤ b := by
    dsimp [b]
    norm_num [show Nat.fib 4 = 3 from rfl]
    omega
  have hd1 : Nat.fib 2 + Nat.fib 1 * k < b := by
    dsimp [b]
    norm_num [Nat.fib_one, Nat.fib_two, show Nat.fib 3 = 2 from rfl, show Nat.fib 4 = 3 from rfl]
    omega
  have hd0 : Nat.fib 3 + Nat.fib 2 * k < b := by
    dsimp [b]
    norm_num [Nat.fib_two, show Nat.fib 3 = 2 from rfl, show Nat.fib 4 = 3 from rfl]
    omega
  have hfix : Function.IsFixedPt (sumSqDigits b) a := by
    change sumSqDigits b a = a
    dsimp only [a]
    rw [sumSqDigits_two_digits hb hd1 hd0]
    dsimp [b]
    norm_num [Nat.fib_one, Nat.fib_two, show Nat.fib 3 = 2 from rfl, show Nat.fib 4 = 3 from rfl]
    ring
  refine ⟨hfix, ?_⟩
  rw [isCycle_iff, Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix]
  omega

/-- **Erratum 5 (`thm:fixed-points-fib`, `main.tex:526`)**: On `ℕ`, neither
`F_{2n}.F_{4n-1}|_{F_{6n-2}}` nor `F_{2n}.F_{4n+1}|_{F_{6n+2}}` is an isolated fixed point of
`sumSqDigits b`: at `n = 1`, `F_2.F_3|_3 = 5` has the distinct preimage `2.1|_3 = 7`, and
`F_2.F_5|_{21} = 26` has the distinct preimage `5.1|_{21} = 106`. -/
theorem erratum_fixed_points_fib_not_isolated_on_nat :
    ¬ IsIsolatedFixedPt (sumSqDigits (Nat.fib 4)) (Nat.fib 2 * Nat.fib 4 + Nat.fib 3) ∧
      ¬ IsIsolatedFixedPt (sumSqDigits (Nat.fib 8)) (Nat.fib 2 * Nat.fib 8 + Nat.fib 5) := by
  constructor
  · rw [isIsolatedFixedPt_iff]
    rintro ⟨_, huniq⟩
    have hpre : sumSqDigits (Nat.fib 4) 7 = Nat.fib 2 * Nat.fib 4 + Nat.fib 3 := by
      rw [show Nat.fib 4 = 3 from rfl, show (7 : ℕ) = 2 * 3 + 1 by norm_num,
        sumSqDigits_two_digits (by decide) (by decide) (by decide)]
      decide
    have heq := huniq 7 hpre
    revert heq
    decide
  · rw [isIsolatedFixedPt_iff]
    rintro ⟨_, huniq⟩
    have hpre : sumSqDigits (Nat.fib 8) 106 = Nat.fib 2 * Nat.fib 8 + Nat.fib 5 := by
      rw [show Nat.fib 8 = 21 from rfl, show (106 : ℕ) = 5 * 21 + 1 by norm_num,
        sumSqDigits_two_digits (by decide) (by decide) (by decide)]
      decide
    have heq := huniq 106 hpre
    revert heq
    decide

/-- **Erratum 6 (`thm:companion-fib` `(a)`, `thm:companion-arith-fib`, `main.tex:545, 660`)**:
At `n = 1` (`b = F_3 = 2`), `F_3 F_1 = 2 = b` overflows a single base-`2` digit, so
`F_3 F_1 * b + F_2 F_1 = 5` is not fixed by `S_2` (`S_2(5) = 2 ≠ 5`). -/
theorem erratum_companion_fib_n_eq_one :
    ¬ Function.IsFixedPt (sumSqDigits (Nat.fib 3))
        (Nat.fib 3 * Nat.fib 1 * Nat.fib 3 + Nat.fib 2 * Nat.fib 1) ∧
      ¬ IsCompanionBase (Nat.fib 3) (Nat.fib 4) := by
  refine ⟨?_, ?_⟩
  · change sumSqDigits (Nat.fib 3) _ ≠ _
    rw [show Nat.fib 3 = 2 from rfl, show Nat.fib 1 = 1 from rfl, show Nat.fib 2 = 1 from rfl]
    have h5 : 2 * 1 * 2 + 1 * 1 = 1 * 2 ^ 2 + 0 * 2 + 1 := by norm_num
    rw [h5, sumSqDigits_three_digits (by decide) (by decide) (by decide) (by decide)]
    norm_num
  · rw [show Nat.fib 3 = 2 from rfl, show Nat.fib 4 = 3 from rfl,
      isCompanionBase_iff_eq_sum_sq (by decide) (by decide)]
    rintro ⟨x, y, hxb, hyb, _, _, hpos, h1, _⟩
    omega

/-- **Erratum 7 (`thm:companion-triangular`, `main.tex:675`)**: At `n = 2` (`T_2 = 3`, `T_3 = 6`),
`T_2.T_3|_7 = 27` is not fixed in base `n^2 + n + 1 = 7` (`S_7(27) = 45`) and `T_3.T_2|_{13} = 81`
is not fixed in base `n^2 + 3n + 3 = 13` (`S_{13}(81) = 45`); the two bases are swapped. -/
theorem erratum_companion_triangular_swapped_bases :
    ¬ Function.IsFixedPt (sumSqDigits (2 ^ 2 + 2 + 1))
        (triangular 2 * (2 ^ 2 + 2 + 1) + triangular 3) ∧
      ¬ Function.IsFixedPt (sumSqDigits (2 ^ 2 + 3 * 2 + 3))
        (triangular 3 * (2 ^ 2 + 3 * 2 + 3) + triangular 2) := by
  have ht2 : triangular 2 = 3 := by rw [triangular_def]
  have ht3 : triangular 3 = 6 := by rw [triangular_def]
  constructor
  · change sumSqDigits 7 (triangular 2 * 7 + triangular 3) ≠ _
    rw [ht2, ht3, sumSqDigits_two_digits (by decide) (by decide) (by decide)]
    norm_num
  · change sumSqDigits 13 (triangular 3 * 13 + triangular 2) ≠ _
    rw [ht2, ht3, sumSqDigits_two_digits (by decide) (by decide) (by decide)]
    norm_num

/-- **Erratum 8 (`thm:pellfibcycle-ii`, `main.tex:1003`)**: For `n = 1`, `k = 1`, and the top
stated index `i = n + 1 = 2`, `N - 2i = 3 - 4 = 0` in `ℕ`, so the `k^2` coefficient is
`p_1(x) = 1 ≠ 0` and `polySumSqDigits b (x_1 * b + x_0) ≠ y_1 * b + y_0` over `ℚ[X]`. -/
theorem erratum_pellfibcycle_ii_top_index :
    let N := 2 * 1 + 1
    let k : ℚ[X] := 1
    let b := pellPoly ℚ (N - 1) + pellPoly ℚ (N - 2) * k
    let x₀ := pellPoly ℚ 2 + pellPoly ℚ (2 - 1) * k
    let x₁ := pellPoly ℚ (N - 2) + pellPoly ℚ (N - 2 - 1) * k
    let y₀ := pellPoly ℚ (2 * 2 - 1) + pellPoly ℚ (2 * 2 - 2) * k
    let y₁ := pellPoly ℚ (N - (2 * 2 - 1)) + pellPoly ℚ (N - 2 * 2) * k
    polySumSqDigits b (x₁ * b + x₀) ≠ y₁ * b + y₀ := by
  intro N k b x₀ x₁ y₀ y₁
  have hp3 : pellPoly ℚ 3 = 4 * X ^ 2 + 1 := by
    rw [pellPoly_add_two ℚ 1, pellPoly_two, pellPoly_one]
    ring
  have hb : b = 2 * X + 1 := by
    dsimp [b, N, k]
    norm_num [pellPoly_two ℚ, pellPoly_one ℚ]
  have hx₀ : x₀ = 2 * X + 1 := by
    dsimp [x₀, k]
    norm_num [pellPoly_two ℚ, pellPoly_one ℚ]
  have hx₁ : x₁ = 1 := by
    dsimp [x₁, N, k]
    norm_num [pellPoly_one ℚ, pellPoly_zero ℚ]
  have hy₀ : y₀ = 4 * X ^ 2 + 2 * X + 1 := by
    dsimp [y₀, k]
    norm_num [hp3, pellPoly_two ℚ]
    ring
  have hy₁ : y₁ = 0 := by
    dsimp [y₁, N, k]
    norm_num [pellPoly_zero ℚ]
  rw [hb, hx₀, hx₁, hy₀, hy₁]
  have h1 : (1 : ℚ[X]) * (2 * X + 1) + (2 * X + 1) = 2 * (2 * X + 1) + 0 := by ring
  have hdeg_b_eq : (2 * X + 1 : ℚ[X]).degree = ((1 : ℕ) : WithBot ℕ) := by
    have h2X : (2 * X : ℚ[X]).degree = ((1 : ℕ) : WithBot ℕ) := by
      rw [← pellPoly_two ℚ, degree_pellPoly_succ (by norm_num : (2 : ℚ) ≠ 0) 1]
    have hlt : (1 : ℚ[X]).degree < (2 * X : ℚ[X]).degree := by
      rw [h2X, Polynomial.degree_one]
      decide
    rw [Polynomial.degree_add_eq_left_of_degree_lt hlt, h2X]
  have hdeg_b : 0 < (2 * X + 1 : ℚ[X]).natDegree := by
    rw [Polynomial.natDegree_eq_of_degree_eq_some hdeg_b_eq]
    decide
  have hdeg_2 : (2 : ℚ[X]).degree < (2 * X + 1 : ℚ[X]).degree := by
    have h2C : (2 : ℚ[X]).degree = 0 := by
      rw [show (2 : ℚ[X]) = C 2 by exact (map_ofNat C 2).symm,
        Polynomial.degree_C (by norm_num : (2 : ℚ) ≠ 0)]
    rw [h2C, hdeg_b_eq]
    decide
  have hdeg_0 : (0 : ℚ[X]).degree < (2 * X + 1 : ℚ[X]).degree := by
    rw [Polynomial.degree_zero, hdeg_b_eq]
    decide
  rw [h1, polySumSqDigits_two_digits hdeg_b hdeg_2 hdeg_0]
  intro heq
  have heval := congrArg (fun p : ℚ[X] ↦ p.eval 0) heq
  simp at heval
  norm_num at heval

/-- **Erratum 9 (`thm:pellplus`, `thm:pellminus`, `main.tex:131, 151, 898, 910`)**: At `n = 1` for
`thm:pellplus` (`b = p_2(x) = 2x`, initial element `p_0(x).p_1(x)|_b = 1`) and `n = 2` for
`thm:pellminus` (`b = p_4(x)`, initial element `p_2(x).p_3(x)|_b`), the initial element is a fixed
point (`minimalPeriod = 1`), not a cycle of length at least `2`. -/
theorem erratum_pell_cycle_degenerate_base_cases :
    ¬ IsCycle (polySumSqDigits (pellPoly ℚ 2))
        (pellPoly ℚ 0 * pellPoly ℚ 2 + pellPoly ℚ 1) ∧
      ¬ IsCycle (polySumSqDigits (pellPoly ℚ 4))
        (pellPoly ℚ 2 * pellPoly ℚ 4 + pellPoly ℚ 3) := by
  constructor
  · have hb_deg : 0 < (pellPoly ℚ 2).natDegree := by
      rw [natDegree_pellPoly (by norm_num : (2 : ℚ) ≠ 0) 1]
      decide
    have hdeg0 : (pellPoly ℚ 0).degree < (pellPoly ℚ 2).degree :=
      degree_pellPoly_lt (by norm_num : (2 : ℚ) ≠ 0) (by decide)
    have hdeg1 : (pellPoly ℚ 1).degree < (pellPoly ℚ 2).degree :=
      degree_pellPoly_lt (by norm_num : (2 : ℚ) ≠ 0) (by decide)
    have hfix : Function.IsFixedPt (polySumSqDigits (pellPoly ℚ 2))
        (pellPoly ℚ 0 * pellPoly ℚ 2 + pellPoly ℚ 1) := by
      change polySumSqDigits (pellPoly ℚ 2) _ = _
      rw [polySumSqDigits_two_digits hb_deg hdeg0 hdeg1, pellPoly_zero, pellPoly_one]
      ring
    rw [isCycle_iff, Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix]
    omega
  · have hb_deg : 0 < (pellPoly ℚ 4).natDegree := by
      rw [natDegree_pellPoly (by norm_num : (2 : ℚ) ≠ 0) 3]
      decide
    have hdeg2 : (pellPoly ℚ 2).degree < (pellPoly ℚ 4).degree :=
      degree_pellPoly_lt (by norm_num : (2 : ℚ) ≠ 0) (by decide)
    have hdeg3 : (pellPoly ℚ 3).degree < (pellPoly ℚ 4).degree :=
      degree_pellPoly_lt (by norm_num : (2 : ℚ) ≠ 0) (by decide)
    have hp3 : pellPoly ℚ 3 = 4 * X ^ 2 + 1 := by
      rw [pellPoly_add_two ℚ 1, pellPoly_two, pellPoly_one]
      ring
    have hp4 : pellPoly ℚ 4 = 8 * X ^ 3 + 4 * X := by
      rw [pellPoly_add_two ℚ 2, hp3, pellPoly_two]
      ring
    have hfix : Function.IsFixedPt (polySumSqDigits (pellPoly ℚ 4))
        (pellPoly ℚ 2 * pellPoly ℚ 4 + pellPoly ℚ 3) := by
      change polySumSqDigits (pellPoly ℚ 4) _ = _
      rw [polySumSqDigits_two_digits hb_deg hdeg2 hdeg3, pellPoly_two, hp3, hp4]
      ring
    rw [isCycle_iff, Function.minimalPeriod_eq_one_iff_isFixedPt.mpr hfix]
    omega

end

end Papers.arxiv_2310_04439
