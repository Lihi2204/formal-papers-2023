module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Chlumsky-Harttmann, Marie Schmidt,
   and Anita Schöbel, "Approaches for Biobjective Integer Linear Robust Optimization",
   arXiv:2311.01883 (v1), https://arxiv.org/abs/2311.01883. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_01883.Dualization
public import Papers.arxiv_2311_01883.MultiObjOptPessExistence
public import Papers.arxiv_2311_01883.ROA

import Mathlib.Analysis.Convex.Strict.Extreme

/-!
# Concrete Counterexamples for Source Discrepancies in `arXiv:2311.01883v1`

This module formalizes concrete, self-contained counterexamples on genuine carriers for each of
the six discrepancies identified in Chlumsky-Harttmann, Schmidt, and Schöbel, *Approaches for
Biobjective Integer Linear Robust Optimization* (`arXiv:2311.01883v1`):

1. **Lemma `\label{lem:Dichotomic}` (`L854–865`, Section `\label{sec:DichotomicSearch-intro}`)**:
   - `erratum_lemDichotomic_unbounded_irrational_milp`: on an explicit unbounded polyhedron
     `P = Matrix.matrixPolyhedron C b ⊆ ℝ⁴` intersected with `ℤ⁴` (`X = broFeasibleSet P 4`) and
     genuinely linear objectives `g : (Fin 4 → ℝ) → Fin 2 → ℝ`, `(ideal)` (`HasIdealPoint X g`)
     holds and `extremeSupportedNondominatedSet (g '' X)` is finite (`{![0, 3], ![3, 0]}`), yet
     `¬ HasDominationProperty X g` and the weighted-sum subproblem on line 17 (`L823`) of
     `algo:DichotomicSearch` for `λ = chordNormal ![0, 3] ![3, 0] = ![3, 3]` has no minimizer in
     `X`.
2. **Iteration bounds in Lemmas `\label{lem:OptPessSingleObjective}(ii)` (`L1294–1297`),
   `\label{lem:OptPess-multiobjective}(ii)` (`L1972–1975`), and `\label{lem:ROA-works}(ii)`
   (`L2183–2186`)**:
   - `erratum_optPess_plus_one_iteration_bound`: when `U^(0) ∩ ext(U) = ∅` (`U = [-1, 1]`
     with `|ext(U)| = 2` and `U^(0) = {0}`), Algorithm `algo:OptPess-multiobjective` requires
     `K + 1 = 3 = |ext(U)| + 1 > |ext(U)|` iterations.
   - `erratum_singleOptPess_plus_one_iteration_bound`: for `U = [-1, 1]`, `U^(0) = {0}`, and
     bilinear `h(x, ξ) = x ξ`, Algorithm `algo:OptPess-single-objective` likewise requires
     `K + 1 = 3 = |ext(U)| + 1` iterations.
3. **Theorem `\label{thm:Konvergenzaussage_verstaerkt-esn}` (`L1737–1748`) and Lemma
   `\label{lem:OptPess-multiobjective}` (`L1966–1977`, Section 4.2)**:
   - `erratum_lemOptPessMultiobjective_noncompact_subproblem`: even when `(dom)` and `(ideal)`
     hold for `P(U)` and **every** nonempty subset `U' ⊆ U`, `f^U(X)` is compact, `U` is finite,
     and `f_i(x, ·)` is continuous and quasiconvex on `conv(U)`, omitting compactness of the
     subproblem image `f^{U_0}(X)` lets `R' = {(-1, 10), (10, -1)}` be a finite ESN-representative
     set for `P(U_0)` satisfying `(wc)` (terminating `algo:OptPess-multiobjective` at `K = 0`)
     while `(1, 1) ∈ Y_ESN(f^U(X)) \ f^U(R')`.
4. **Lemma `\label{lem:Construct_Paretofront_from_ESN-Points}` (`L2063–2078`, Section 5.1)**:
   - `erratum_constructParetofront_missing_endpoints`: on the genuine `(BRO)` polytope instance
     `X = P = conv{(0, 1), (1, 0)}`, `U = {0}`, `f(x, ξ) = x`, we have `Y = P` and
     `Y_ESN = {(0, 1), (1, 0)}`, whereas the open-segment union
     `⋃_{y^L, y^R ∈ Y_ESN, y^L_1 < y^R_1} openSegment(y^L, y^R)` omits the extreme supported
     nondominated endpoints `(0, 1)` and `(1, 0)`.
   - `erratum_constructParetofront_singleton_empty`: on the genuine `(BRO)` polytope instance
     `X = P = {0}`, `U = {0}`, `f(x, ξ) = (x_0, x_0)`, we have `n = |Y_ESN| = 1` and
     `paretoFrontSet Y = {(0, 0)}`, whereas the open-segment union is empty.
5. **Proof of Lemma `\label{lem:MOA-works}` (`L2416`, Section 5.2)**:
   - `erratum_barWeightedObj_not_quasiconvexOn`: on the genuine `(BRO)` instance `P = [1, 2]`,
     `k = 0`, `U = [-1, 1]`,
     `f(x, xi) = (x_0 max(0, min(1, 2 xi_0)), x_0 max(0, min(1, -2 xi_0)))`, at `x = 1 ∈ P`
     both `f_1(x, ·)` and `f_2(x, ·)` are continuous and quasiconvex on `U`, yet
     `\bar{f}_{(1,1)}(x, (xi_1, xi_2))` fails quasiconvexity on `U × U`
     (`\bar{f}(1, 0) = 1`, `\bar{f}(0, -1) = 1`, `\bar{f}(1/2, -1/2) = 2 > 1`).
6. **Algorithm `\label{algo:dichotomic_with_dual}` line 7 (`L2642`, Section 5.3)**:
   - `erratum_dualization_line6_xL_not_in_image`: on the genuine bilinear `(BRO)` instance
     `P = {(x_0, x_1) ≥ 0 : x_0 + x_1 = 1}`, `k = 0`, `U = {1}`, `f(x, xi) = (x_0 xi, x_1 xi)`,
     valid `IsDualizationInit` gives `x^L = (0, 1)` and `x^R = (1, 0)`, whereas evaluating the
     printed formula `y^R_printed = (g_{(1,0)}(x^L), eps_2)^t = (0, 0)` produces a vector
     outside `f^U(X) = P`.

## Main declarations

- `Papers.arxiv_2311_01883.erratum_lemDichotomic_unbounded_irrational_milp`
- `Papers.arxiv_2311_01883.erratum_optPess_plus_one_iteration_bound`
- `Papers.arxiv_2311_01883.erratum_singleOptPess_plus_one_iteration_bound`
- `Papers.arxiv_2311_01883.erratum_lemOptPessMultiobjective_noncompact_subproblem`
- `Papers.arxiv_2311_01883.erratum_constructParetofront_missing_endpoints`
- `Papers.arxiv_2311_01883.erratum_constructParetofront_singleton_empty`
- `Papers.arxiv_2311_01883.erratum_barWeightedObj_not_quasiconvexOn`
- `Papers.arxiv_2311_01883.erratum_dualization_line6_xL_not_in_image`

## Source correspondence

Anchored to `arXiv:2311.01883` file
`ChlumskySchmidtSchoebel_ApproachesForBiobjective_arxive.tex` (`arXiv:2311.01883v1`), lines
`L854–865`, `L1294–1297`, `L1737–1748`, `L1966–1977`, `L2063–2078`, `L2183–2186`, `L2416`, and
`L2642`.

## Formalization Notes

None (this module formalizes the counterexamples documented in `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2311_01883

open Multiobjective Set
open scoped Matrix

/-! ### Erratum 1: Unbounded irrational MILP with ideal point in `lem:Dichotomic` (`L854–865`) -/

private lemma pell_step_mem {u v : ℤ} (hu : 0 < u) (hv : 0 < v) (hpell : u ^ 2 - 2 * v ^ 2 = 1) :
    let u' : ℤ := 3 * u + 4 * v
    let v' : ℤ := 2 * u + 3 * v
    0 < u' ∧ 0 < v' ∧ v < v' ∧ u' ^ 2 - 2 * v' ^ 2 = 1 := by
  intro u' v'
  exact ⟨by dsimp [u']; omega, by dsimp [v']; omega, by dsimp [v']; omega,
    by dsimp [u', v']; linear_combination hpell⟩

private lemma exists_pell_gt (M : ℝ) :
    ∃ u v : ℤ, 1 ≤ u ∧ 1 ≤ v ∧ M < (v : ℝ) ∧ u ^ 2 - 2 * v ^ 2 = 1 := by
  obtain ⟨N, hN⟩ := exists_nat_gt M
  have hrec : ∀ k : ℕ, ∃ u v : ℤ, 1 ≤ u ∧ (k + 1 : ℤ) ≤ v ∧ u ^ 2 - 2 * v ^ 2 = 1 := by
    intro k
    induction k with
    | zero => exact ⟨3, 2, by omega, by omega, by norm_num⟩
    | succ k ih =>
      obtain ⟨u, v, hu, hv, hp⟩ := ih
      have hs := pell_step_mem (by omega) (by omega) hp
      exact ⟨3 * u + 4 * v, 2 * u + 3 * v, by omega, by omega, hs.2.2.2⟩
  obtain ⟨u, v, hu, hv, hp⟩ := hrec N
  refine ⟨u, v, hu, by omega, ?_, hp⟩
  have hNv : (N : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : (N : ℤ) < v)
  exact hN.trans hNv

private lemma nat_sq_ne_two_mul_sq : ∀ n m : ℕ, 0 < m → n ^ 2 ≠ 2 * m ^ 2
  | n, m, hm, heq => by
    have hn_even : 2 ∣ n ^ 2 := ⟨m ^ 2, heq⟩
    have hmod : n % 2 = 0 := by
      have : (n * n) % 2 = 0 := by
        have h1 : n ^ 2 = n * n := sq n
        omega
      rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h0 | h1'
      · exact h0
      · exfalso
        have : (n * n) % 2 = 1 := by rw [Nat.mul_mod, h1']
        omega
    let k := n / 2
    have hn_eq : n = 2 * k := by omega
    have hm_sq : m ^ 2 = 2 * k ^ 2 := by nlinarith
    have hk_pos : 0 < k := by
      by_contra hk0
      have : k = 0 := by omega
      nlinarith
    have hm_lt : k < m := by nlinarith
    exact nat_sq_ne_two_mul_sq m k hk_pos hm_sq
termination_by _ m => m

/-- **Counterexample 1 (`\label{lem:Dichotomic}`, `L854–865`)**: on the exact mixed-integer
linear setup of `\eqref{eq:bioobjective-linear-mip}` — an unbounded polyhedron
`P = Matrix.matrixPolyhedron C b ⊆ ℝ⁴` intersected with `ℤ⁴` (`X = broFeasibleSet P 4`) and
linear objectives `g : (Fin 4 → ℝ) → Fin 2 → ℝ` — every stated hypothesis of Lemma
`\label{lem:Dichotomic}` holds (`HasIdealPoint X g` holds, with `g_i(x) ≥ 0` on `X`, and
`extremeSupportedNondominatedSet (g '' X) = {![0, 3], ![3, 0]}` is finite), yet
`¬ HasDominationProperty X g` and the weighted-sum subproblem `min_{x ∈ X} λ^T g(x)` on line 17
(`L823`) of `algo:DichotomicSearch` for the initial chord normal
`λ = chordNormal (g x^L) (g x^R)` has no minimizer in `X`. -/
theorem erratum_lemDichotomic_unbounded_irrational_milp :
    ∃ (C : Matrix (Fin 10) (Fin 4) ℝ) (b : Fin 10 → ℝ) (g : (Fin 4 → ℝ) → Fin 2 → ℝ)
      (xL xR : Fin 4 → ℝ),
      let P := Matrix.matrixPolyhedron C b
      let X := broFeasibleSet P 4
      (∀ i : Fin 2, IsLinearMap ℝ (fun x ↦ g x i)) ∧
      X.Nonempty ∧
      HasIdealPoint X g ∧
      IsLexMinLeft (g '' X) (g xL) ∧ xL ∈ X ∧
      IsLexMinRight (g '' X) (g xR) ∧ xR ∈ X ∧
      g xL ≠ g xR ∧
      (extremeSupportedNondominatedSet (g '' X)).Finite ∧
      ¬ HasDominationProperty X g ∧
      ¬ ∃ xStar ∈ X, IsMinOn (fun x ↦ ∑ i, chordNormal (g xL) (g xR) i * g x i) X xStar := by
  let r2 : ℝ := Real.sqrt 2
  have hr2_pos : 0 < r2 := Real.sqrt_pos.mpr (by norm_num)
  have hr2_sq : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  let C : Matrix (Fin 10) (Fin 4) ℝ := Matrix.of
    ![![-1, 0, 0, 0],
      ![0, -1, 0, 0],
      ![0, 0, -1, 0],
      ![0, 0, 0, -1],
      ![0, 0, 1, 0],
      ![0, 0, 0, 1],
      ![0, 0, 1, 1],
      ![-1, -1, -1, -1],
      ![-1, r2, 1, -2],
      ![-1, r2, -2, 1]]
  let b : Fin 10 → ℝ := ![0, 0, 0, 0, 1, 1, 1, -1, 0, 0]
  let g : (Fin 4 → ℝ) → Fin 2 → ℝ := fun x ↦
    ![x 0 - r2 * x 1 - x 2 + 2 * x 3, x 0 - r2 * x 1 + 2 * x 2 - x 3]
  let P := Matrix.matrixPolyhedron C b
  let X := broFeasibleSet P 4
  let xL : Fin 4 → ℝ := ![1, 0, 1, 0]
  let xR : Fin 4 → ℝ := ![1, 0, 0, 1]
  have hlin : ∀ i : Fin 2, IsLinearMap ℝ (fun x ↦ g x i) := fun i ↦ by
    fin_cases i <;> exact
      { map_add := fun x y ↦ by simp [g]; ring
        map_smul := fun c x ↦ by simp [g]; ring }
  have hmem_X_iff : ∀ x : Fin 4 → ℝ, x ∈ X ↔
      ∃ z : Fin 4 → ℤ, (∀ j, x j = z j) ∧
        0 ≤ z 0 ∧ 0 ≤ z 1 ∧ 0 ≤ z 2 ∧ 0 ≤ z 3 ∧
        z 2 ≤ 1 ∧ z 3 ≤ 1 ∧ z 2 + z 3 ≤ 1 ∧ 1 ≤ z 0 + z 1 + z 2 + z 3 ∧
        0 ≤ (z 0 : ℝ) - r2 * (z 1 : ℝ) - (z 2 : ℝ) + 2 * (z 3 : ℝ) ∧
        0 ≤ (z 0 : ℝ) - r2 * (z 1 : ℝ) + 2 * (z 2 : ℝ) - (z 3 : ℝ) := by
    intro x
    rw [mem_broFeasibleSet_iff]
    constructor
    · rintro ⟨hxP, hxZ⟩
      choose z hz using fun j : Fin 4 ↦ hxZ j (by simp)
      have hp := fun r : Fin 10 ↦ hxP r
      have h0 : 0 ≤ x 0 := by
        have := hp 0; simp [C, b, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at this; linarith
      have h1 : 0 ≤ x 1 := by
        have := hp 1; simp [C, b, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at this; linarith
      have h2 : 0 ≤ x 2 := by
        have := hp 2; simp [C, b, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at this; linarith
      have h3 : 0 ≤ x 3 := by
        have := hp 3; simp [C, b, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at this; linarith
      have h4 : x 2 ≤ 1 := by
        have := hp 4; simp [C, b, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at this; linarith
      have h5 : x 3 ≤ 1 := by
        have := hp 5; simp [C, b, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at this; linarith
      have h6 : x 2 + x 3 ≤ 1 := by
        have := hp 6; simp [C, b, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at this; linarith
      have h7 : 1 ≤ x 0 + x 1 + x 2 + x 3 := by
        have := hp 7; simp [C, b, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at this; linarith
      have h8 : 0 ≤ x 0 - r2 * x 1 - x 2 + 2 * x 3 := by
        have := hp 8; simp [C, b, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at this; linarith
      have h9 : 0 ≤ x 0 - r2 * x 1 + 2 * x 2 - x 3 := by
        have := hp 9; simp [C, b, Matrix.mulVec, dotProduct, Fin.sum_univ_four] at this; linarith
      refine ⟨z, fun j ↦ (hz j).symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact_mod_cast (hz 0).trans_ge h0
      · exact_mod_cast (hz 1).trans_ge h1
      · exact_mod_cast (hz 2).trans_ge h2
      · exact_mod_cast (hz 3).trans_ge h3
      · exact_mod_cast (hz 2).le.trans h4
      · exact_mod_cast (hz 3).le.trans h5
      · have : ((z 2 + z 3 : ℤ) : ℝ) ≤ (1 : ℤ) := by push_cast; linarith [hz 2, hz 3]
        exact Int.cast_le.mp this
      · have : ((1 : ℤ) : ℝ) ≤ ((z 0 + z 1 + z 2 + z 3 : ℤ) : ℝ) := by
          push_cast; linarith [hz 0, hz 1, hz 2, hz 3]
        exact Int.cast_le.mp this
      · simpa only [← hz 0, ← hz 1, ← hz 2, ← hz 3] using h8
      · simpa only [← hz 0, ← hz 1, ← hz 2, ← hz 3] using h9
    · rintro ⟨z, hz, hz0, hz1, hz2, hz3, hz2_1, hz3_1, hz23, hsum1, hg0, hg1⟩
      refine ⟨fun r ↦ ?_, fun j _ ↦ ⟨z j, (hz j).symm⟩⟩
      have hx0 : 0 ≤ x 0 := by rw [hz 0]; exact_mod_cast hz0
      have hx1 : 0 ≤ x 1 := by rw [hz 1]; exact_mod_cast hz1
      have hx2 : 0 ≤ x 2 := by rw [hz 2]; exact_mod_cast hz2
      have hx3 : 0 ≤ x 3 := by rw [hz 3]; exact_mod_cast hz3
      have hx2_1 : x 2 ≤ 1 := by rw [hz 2]; exact_mod_cast hz2_1
      have hx3_1 : x 3 ≤ 1 := by rw [hz 3]; exact_mod_cast hz3_1
      have hx23 : x 2 + x 3 ≤ 1 := by rw [hz 2, hz 3]; exact_mod_cast hz23
      have hxsum : 1 ≤ x 0 + x 1 + x 2 + x 3 := by
        rw [hz 0, hz 1, hz 2, hz 3]; exact_mod_cast hsum1
      have hxg0 : 0 ≤ x 0 - r2 * x 1 - x 2 + 2 * x 3 := by
        simpa only [hz 0, hz 1, hz 2, hz 3] using hg0
      have hxg1 : 0 ≤ x 0 - r2 * x 1 + 2 * x 2 - x 3 := by
        simpa only [hz 0, hz 1, hz 2, hz 3] using hg1
      fin_cases r <;> simp [C, b, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> linarith
  have hxL_X : xL ∈ X := (hmem_X_iff xL).mpr ⟨![1, 0, 1, 0],
    fun j ↦ by fin_cases j <;> simp [xL],
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by simp, by simp; norm_num⟩
  have hxR_X : xR ∈ X := (hmem_X_iff xR).mpr ⟨![1, 0, 0, 1],
    fun j ↦ by fin_cases j <;> simp [xR],
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by simp; norm_num, by simp⟩
  have hgxL : g xL = ![0, 3] := by ext i; fin_cases i <;> simp [g, xL]; norm_num
  have hgxR : g xR = ![3, 0] := by ext i; fin_cases i <;> simp [g, xR]; norm_num
  have hg_nonneg : ∀ x ∈ X, (0 : Fin 2 → ℝ) ≤ g x := by
    intro x hx i
    obtain ⟨z, hz, _, _, _, _, _, _, _, _, hg0, hg1⟩ := (hmem_X_iff x).mp hx
    fin_cases i
    · simpa [g, hz 0, hz 1, hz 2, hz 3] using hg0
    · simpa [g, hz 0, hz 1, hz 2, hz 3] using hg1
  have hpell_mem : ∀ {u v : ℤ}, 1 ≤ u → 1 ≤ v → u ^ 2 - 2 * v ^ 2 = 1 →
      let xp : Fin 4 → ℝ := ![u, v, 0, 0]
      xp ∈ X ∧ 0 < (u : ℝ) - r2 * (v : ℝ) ∧
        (u : ℝ) - r2 * (v : ℝ) = 1 / ((u : ℝ) + r2 * (v : ℝ)) ∧
        g xp = ![(u : ℝ) - r2 * (v : ℝ), (u : ℝ) - r2 * (v : ℝ)] := by
    intro u v hu hv hpell xp
    have hu_pos : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
    have hv_pos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
    have hsum_pos : 0 < (u : ℝ) + r2 * (v : ℝ) := by positivity
    have hdiff_prod : ((u : ℝ) - r2 * (v : ℝ)) * ((u : ℝ) + r2 * (v : ℝ)) = 1 := by
      have hp_real : (u : ℝ) ^ 2 - 2 * (v : ℝ) ^ 2 = 1 := by exact_mod_cast hpell
      calc ((u : ℝ) - r2 * (v : ℝ)) * ((u : ℝ) + r2 * (v : ℝ))
          = (u : ℝ) ^ 2 - r2 ^ 2 * (v : ℝ) ^ 2 := by ring
        _ = (u : ℝ) ^ 2 - 2 * (v : ℝ) ^ 2 := by rw [hr2_sq]
        _ = 1 := hp_real
    have hd_eq : (u : ℝ) - r2 * (v : ℝ) = 1 / ((u : ℝ) + r2 * (v : ℝ)) := by
      rw [eq_div_iff hsum_pos.ne']; exact hdiff_prod
    have hd_pos : 0 < (u : ℝ) - r2 * (v : ℝ) := hd_eq ▸ div_pos one_pos hsum_pos
    have hxp_X : xp ∈ X := (hmem_X_iff xp).mpr ⟨![u, v, 0, 0],
      fun j ↦ by fin_cases j <;> simp [xp],
      by simp; omega, by simp; omega, by simp, by simp, by simp, by simp,
      by simp, by simp; omega, by simp; linarith, by simp; linarith⟩
    refine ⟨hxp_X, hd_pos, hd_eq, ?_⟩
    ext i; fin_cases i <;> simp [g, xp]
  have hx_cases : ∀ x ∈ X,
      (1 ≤ x 0 - r2 * x 1 ∧ g x = ![x 0 - r2 * x 1 - 1, x 0 - r2 * x 1 + 2]) ∨
      (1 ≤ x 0 - r2 * x 1 ∧ g x = ![x 0 - r2 * x 1 + 2, x 0 - r2 * x 1 - 1]) ∨
      (0 < x 0 - r2 * x 1 ∧ g x = ![x 0 - r2 * x 1, x 0 - r2 * x 1]) := by
    intro x hx
    obtain ⟨z, hz, hz0, hz1, hz2, hz3, hz2_1, hz3_1, hz23, hsum1, hg0, hg1⟩ :=
      (hmem_X_iff x).mp hx
    rcases (by omega : (z 2 = 1 ∧ z 3 = 0) ∨ (z 2 = 0 ∧ z 3 = 1) ∨ (z 2 = 0 ∧ z 3 = 0)) with
      ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨h2, h3⟩
    · left
      have hx2 : x 2 = 1 := by rw [hz 2, h2]; norm_num
      have hx3 : x 3 = 0 := by rw [hz 3, h3]; norm_num
      have hd_ge : 1 ≤ x 0 - r2 * x 1 := by
        rw [hz 0, hz 1]; rw [h2, h3] at hg0; push_cast at hg0; linarith
      refine ⟨hd_ge, ?_⟩
      ext i; fin_cases i <;> simp [g, hx2, hx3]
    · right; left
      have hx2 : x 2 = 0 := by rw [hz 2, h2]; norm_num
      have hx3 : x 3 = 1 := by rw [hz 3, h3]; norm_num
      have hd_ge : 1 ≤ x 0 - r2 * x 1 := by
        rw [hz 0, hz 1]; rw [h2, h3] at hg1; push_cast at hg1; linarith
      refine ⟨hd_ge, ?_⟩
      ext i; fin_cases i <;> simp [g, hx2, hx3]
    · right; right
      have hx2 : x 2 = 0 := by rw [hz 2, h2]; norm_num
      have hx3 : x 3 = 0 := by rw [hz 3, h3]; norm_num
      have hd_nonneg : 0 ≤ x 0 - r2 * x 1 := by
        rw [hz 0, hz 1]; rw [h2, h3] at hg0; push_cast at hg0; linarith
      have hd_ne : x 0 - r2 * x 1 ≠ 0 := by
        intro heq
        by_cases hz1_0 : z 1 = 0
        · have hz0_pos : 1 ≤ z 0 := by omega
          have hx0_pos : (1 : ℝ) ≤ x 0 := by rw [hz 0]; exact_mod_cast hz0_pos
          have hx1_0 : x 1 = 0 := by rw [hz 1, hz1_0]; norm_num
          rw [hx1_0, mul_zero, sub_zero] at heq
          linarith
        · have hz0_eq : (z 0 : ℝ) = r2 * (z 1 : ℝ) := by
            rw [hz 0, hz 1] at heq; linarith
          have hsq_r : ((z 0) ^ 2 : ℝ) = 2 * ((z 1) ^ 2 : ℝ) := by
            calc ((z 0 : ℝ) ^ 2) = (r2 * (z 1 : ℝ)) ^ 2 := by rw [hz0_eq]
              _ = r2 ^ 2 * (z 1 : ℝ) ^ 2 := by ring
              _ = 2 * (z 1 : ℝ) ^ 2 := by rw [hr2_sq]
          have hsq_z : (z 0) ^ 2 = 2 * (z 1) ^ 2 := by exact_mod_cast hsq_r
          obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hz0
          obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hz1
          rw [hn, hm] at hsq_z
          have hm_pos : 0 < m := by omega
          exact nat_sq_ne_two_mul_sq n m hm_pos (by exact_mod_cast hsq_z)
      refine ⟨lt_of_le_of_ne hd_nonneg hd_ne.symm, ?_⟩
      ext i; fin_cases i <;> simp [g, hx2, hx3]
  have hideal : HasIdealPoint X g := by
    intro i
    fin_cases i
    · exact ⟨xL, hxL_X, fun x hx ↦ by
        change g xL 0 ≤ g x 0; rw [hgxL]; exact hg_nonneg x hx 0⟩
    · exact ⟨xR, hxR_X, fun x hx ↦ by
        change g xR 1 ≤ g x 1; rw [hgxR]; exact hg_nonneg x hx 1⟩
  have hlexL : IsLexMinLeft (g '' X) (g xL) := by
    rw [isLexMinLeft_iff]
    refine ⟨⟨xL, hxL_X, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; rw [hgxL]; exact hg_nonneg x hx 0
    · rintro _ ⟨x, hx, rfl⟩ hle0
      rw [hgxL] at hle0 ⊢
      rcases hx_cases x hx with ⟨hd, hgx⟩ | ⟨hd, hgx⟩ | ⟨hd, hgx⟩
      · rw [hgx] at hle0 ⊢; simp at hle0 ⊢; linarith
      · rw [hgx] at hle0; simp at hle0; linarith
      · rw [hgx] at hle0; simp at hle0; linarith
  have hlexR : IsLexMinRight (g '' X) (g xR) := by
    rw [isLexMinRight_iff]
    refine ⟨⟨xR, hxR_X, rfl⟩, ?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; rw [hgxR]; exact hg_nonneg x hx 1
    · rintro _ ⟨x, hx, rfl⟩ hle1
      rw [hgxR] at hle1 ⊢
      rcases hx_cases x hx with ⟨hd, hgx⟩ | ⟨hd, hgx⟩ | ⟨hd, hgx⟩
      · rw [hgx] at hle1; simp at hle1; linarith
      · rw [hgx] at hle1 ⊢; simp at hle1 ⊢; linarith
      · rw [hgx] at hle1; simp at hle1; linarith
  have hpf_eq : paretoFrontSet (g '' X) = {g xL, g xR} := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro y ⟨⟨x, hx, rfl⟩, hno⟩
      rcases hx_cases x hx with ⟨hd, hgx⟩ | ⟨hd, hgx⟩ | ⟨hd, hgx⟩
      · left
        rcases eq_or_lt_of_le hd with hd1 | hd1
        · rw [hgx, hgxL, ← hd1]; ext i; fin_cases i <;> norm_num
        · exfalso
          refine hno (g xL) ⟨xL, hxL_X, rfl⟩ (lt_of_le_of_ne (fun i ↦ ?_) fun h ↦ ?_)
          · rw [hgxL, hgx]; fin_cases i <;> simp <;> linarith
          · have h0 := congrFun h 0; rw [hgxL, hgx] at h0; simp at h0; linarith
      · right
        rcases eq_or_lt_of_le hd with hd1 | hd1
        · rw [hgx, hgxR, ← hd1]; ext i; fin_cases i <;> norm_num
        · exfalso
          refine hno (g xR) ⟨xR, hxR_X, rfl⟩ (lt_of_le_of_ne (fun i ↦ ?_) fun h ↦ ?_)
          · rw [hgxR, hgx]; fin_cases i <;> simp <;> linarith
          · have h1 := congrFun h 1; rw [hgxR, hgx] at h1; simp at h1; linarith
      · exfalso
        obtain ⟨u, v, hu, hv, hv_gt, hpell⟩ := exists_pell_gt (1 / (x 0 - r2 * x 1))
        obtain ⟨hxp_X, hd_p, hd_eq_p, hgxp⟩ := hpell_mem hu hv hpell
        have hsum_gt : 1 / (x 0 - r2 * x 1) < (u : ℝ) + r2 * (v : ℝ) := by
          have hu_pos : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
          have hr2_ge1 : 1 ≤ r2 := by
            nlinarith [hr2_sq, hr2_pos]
          have hv_pos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
          nlinarith
        have hd_lt : (u : ℝ) - r2 * (v : ℝ) < x 0 - r2 * x 1 := by
          rw [hd_eq_p, div_lt_iff₀ (by linarith [div_pos one_pos hd])]
          have := (div_lt_iff₀ hd).mp hsum_gt
          linarith
        refine hno (g ![u, v, 0, 0]) ⟨![u, v, 0, 0], hxp_X, rfl⟩
          (lt_of_le_of_ne (fun i ↦ ?_) fun h ↦ ?_)
        · rw [hgxp, hgx]; fin_cases i <;> simp [hd_lt.le]
        · have h0 := congrFun h 0; rw [hgxp, hgx] at h0; simp at h0; linarith
    · rintro y (rfl | rfl)
      · exact hlexL.mem_paretoFrontSet
      · exact hlexR.mem_paretoFrontSet
  have hesn_fin : (extremeSupportedNondominatedSet (g '' X)).Finite := by
    refine ((Set.finite_singleton (g xR)).insert (g xL)).subset ?_
    exact (extremeSupportedNondominatedSet_subset_paretoFrontSet _).trans hpf_eq.subset
  have hnot_dom : ¬ HasDominationProperty X g := by
    intro hdom
    obtain ⟨hxp32_X, hd32_pos, _, hgxp32⟩ :=
      hpell_mem (u := 3) (v := 2) (by decide) (by decide) (by norm_num)
    norm_num at hxp32_X hgxp32
    have hd32_lt1 : (3 : ℝ) - r2 * 2 < 1 := by nlinarith [hr2_sq, hr2_pos]
    have hnot_pf : g ![(3 : ℝ), 2, 0, 0] ∉ paretoFront X g := by
      rw [paretoFront_eq_paretoFrontSet, hpf_eq]
      rintro (h | h)
      · have h1 := congrFun h 1; rw [hgxp32, hgxL] at h1; simp at h1; linarith
      · have h0 := congrFun h 0; rw [hgxp32, hgxR] at h0; simp at h0; linarith
    obtain ⟨yStar, hyStar, hlt⟩ := hdom _ ⟨⟨![3, 2, 0, 0], hxp32_X, rfl⟩, hnot_pf⟩
    rw [paretoFront_eq_paretoFrontSet, hpf_eq] at hyStar
    rcases hyStar with rfl | rfl
    · have h1 := hlt.le 1; rw [hgxL, hgxp32] at h1; simp at h1; linarith
    · have h0 := hlt.le 0; rw [hgxR, hgxp32] at h0; simp at h0; linarith
  have hnot_min :
      ¬ ∃ xStar ∈ X, IsMinOn (fun x ↦ ∑ i, chordNormal (g xL) (g xR) i * g x i) X xStar := by
    rintro ⟨xStar, hxStar, hmin⟩
    have hcn : chordNormal (g xL) (g xR) = ![3, 3] := by
      ext i; fin_cases i <;> simp [hgxL, hgxR]
    have hval_pos : 0 < ∑ i, chordNormal (g xL) (g xR) i * g xStar i := by
      rw [hcn, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases hx_cases xStar hxStar with ⟨hd, hgx⟩ | ⟨hd, hgx⟩ | ⟨hd, hgx⟩ <;>
        (rw [hgx]; simp; linarith)
    let val := ∑ i, chordNormal (g xL) (g xR) i * g xStar i
    obtain ⟨u, v, hu, hv, hv_gt, hpell⟩ := exists_pell_gt (6 / val)
    obtain ⟨hxp_X, _, hd_eq_p, hgxp⟩ := hpell_mem hu hv hpell
    have hsum_gt : 6 / val < (u : ℝ) + r2 * (v : ℝ) := by
      have hu_pos : (0 : ℝ) < u := by exact_mod_cast (by omega : 0 < u)
      have hv_pos : (0 : ℝ) < v := by exact_mod_cast (by omega : 0 < v)
      have hr2_ge1 : 1 ≤ r2 := by nlinarith [hr2_sq, hr2_pos]
      nlinarith
    have h6_lt : 6 * ((u : ℝ) - r2 * (v : ℝ)) < val := by
      have hden_pos : 0 < (u : ℝ) + r2 * (v : ℝ) := by
        linarith [div_pos (by norm_num : (0 : ℝ) < 6) hval_pos]
      rw [hd_eq_p, mul_one_div, div_lt_iff₀ hden_pos]
      have := (div_lt_iff₀ hval_pos).mp hsum_gt
      linarith
    have hle := hmin hxp_X
    change val ≤ ∑ i, chordNormal (g xL) (g xR) i * g ![u, v, 0, 0] i at hle
    rw [hcn, hgxp, Fin.sum_univ_two] at hle
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
    linarith
  exact ⟨C, b, g, xL, xR, hlin, ⟨xL, hxL_X⟩, hideal, hlexL, hxL_X, hlexR, hxR_X,
    fun h ↦ by have := congrFun h 0; rw [hgxL, hgxR] at this; simp at this,
    hesn_fin, hnot_dom, hnot_min⟩

/-! ### Erratum 2: `+ 1` iteration bound when `U₀ ∩ ext(U) = ∅` (`L1294`, `L1972`, `L2183`) -/

/-- **Counterexample 2 (`\label{lem:OptPess-multiobjective}(ii)`, `L1972–1975`)**: when
`U = [-1, 1]` (`|ext(U)| = 2`) and `U₀ = {0}` is disjoint from `ext(U)`, Algorithm
`algo:OptPess-multiobjective` requires `K + 1 = 3 = |ext(U)| + 1` iterations, strictly
exceeding the printed `|ext(U)|` bound. -/
theorem erratum_optPess_plus_one_iteration_bound :
    ∃ (P : Set (Fin 2 → ℝ)) (U U₀ : Set (Fin 1 → ℝ))
      (f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ)
      (U_seq : ℕ → Set (Fin 1 → ℝ)) (R_seq : ℕ → Set (Fin 2 → ℝ))
      (Y_seq : ℕ → Set (Fin 2 → ℝ)) (ξ_seq : ℕ → (Fin 2 → ℝ) → Fin 2 → Fin 1 → ℝ),
      IsBRO P 1 U f ∧
      IsMultiOptPessExtremeRun (broFeasibleSet P 1) U f U₀ U_seq R_seq Y_seq ξ_seq 2 ∧
      (U.extremePoints ℝ).ncard < 2 + 1 ∧
      2 + 1 = (U.extremePoints ℝ).ncard + 1 := by
  obtain ⟨P, U, U₀, f, U_seq, R_seq, Y_seq, ξ_seq, hbro, -, hextrun, -, -, -, -, hcard⟩ :=
    exists_nontrivial_multiObjOptPessAlgo_witness
  exact ⟨P, U, U₀, f, U_seq, R_seq, Y_seq, ξ_seq, hbro, hextrun, by omega, hcard⟩

/-- **Counterexample 2b (`\label{lem:OptPessSingleObjective}(ii)`, `L1294–1297`)**: for
`X = [-1, 1]`, `U = [-1, 1]` (`|ext(U)| = 2`), bilinear `h(x, ξ) = x ξ`, and `U₀ = {0}` disjoint
from `ext(U)`, `algo:OptPess-single-objective` takes `K + 1 = 3 = |ext(U)| + 1` iterations. -/
theorem erratum_singleOptPess_plus_one_iteration_bound :
    ∃ (X U U₀ : Set ℝ) (h : ℝ → ℝ → ℝ)
      (U_seq : ℕ → Set ℝ) (x_seq ξ_seq : ℕ → ℝ),
      X = Set.Icc (-1 : ℝ) 1 ∧ U = Set.Icc (-1 : ℝ) 1 ∧ U₀ = {(0 : ℝ)} ∧
      Convex.IsCompactPolyhedron U ∧
      (∀ x ∈ X, ContinuousOn (fun ξ ↦ h x ξ) (convexHull ℝ U)) ∧
      (∀ x ∈ X, QuasiconvexOn ℝ (convexHull ℝ U) fun ξ ↦ h x ξ) ∧
      (∃ x ∈ X, IsMinOn (singleRobustObj h U) X x) ∧
      (∀ U' ⊆ U, U'.Finite → U'.Nonempty →
        ∃ x ∈ X, IsMinOn (singleRobustObj h U') X x) ∧
      IsSingleOptPessExtremeRun X U h U₀ U_seq x_seq ξ_seq 2 ∧
      (U.extremePoints ℝ).ncard < 2 + 1 ∧
      2 + 1 = (U.extremePoints ℝ).ncard + 1 := by
  let X : Set ℝ := Set.Icc (-1 : ℝ) 1
  let U : Set ℝ := Set.Icc (-1 : ℝ) 1
  let U₀ : Set ℝ := {(0 : ℝ)}
  let h : ℝ → ℝ → ℝ := fun x ξ ↦ x * ξ
  let U_seq : ℕ → Set ℝ := fun k ↦
    if k = 0 then {(0 : ℝ)} else if k = 1 then {(1 : ℝ), 0} else {(-1 : ℝ), 1, 0}
  let x_seq : ℕ → ℝ := fun k ↦ if k = 0 then 1 else if k = 1 then -1 else 0
  let ξ_seq : ℕ → ℝ := fun k ↦ if k = 1 then -1 else 1
  have hU_poly : Convex.IsCompactPolyhedron U := by
    refine Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
      ⟨⟨0, by norm_num [U]⟩, {(-1 : ℝ), 1}, ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, convexHull_pair,
      segment_eq_Icc (show (-1 : ℝ) ≤ 1 by norm_num), U]
  have hExt_eq : U.extremePoints ℝ = {(-1 : ℝ), 1} := Set.extremePoints_Icc (by norm_num)
  have hcont : ∀ x ∈ X, ContinuousOn (fun ξ ↦ h x ξ) (convexHull ℝ U) := fun x _ ↦
    (by fun_prop : Continuous fun ξ ↦ x * ξ).continuousOn
  have hqc : ∀ x ∈ X, QuasiconvexOn ℝ (convexHull ℝ U) fun ξ ↦ h x ξ := fun x _ ↦ by
    have hconv : Convex ℝ (convexHull ℝ U) := convex_convexHull ℝ U
    rw [quasiconvexOn_iff_le_max]
    refine ⟨hconv, fun ξ _ η _ a b ha hb hab ↦ ?_⟩
    simp only [h, smul_eq_mul]
    rcases le_total (x * ξ) (x * η) with hle | hle
    · rw [max_eq_right hle]
      calc x * (a * ξ + b * η) = a * (x * ξ) + b * (x * η) := by ring
        _ ≤ a * (x * η) + b * (x * η) := by gcongr
        _ = x * η := by rw [← add_mul, hab, one_mul]
    · rw [max_eq_left hle]
      calc x * (a * ξ + b * η) = a * (x * ξ) + b * (x * η) := by ring
        _ ≤ a * (x * ξ) + b * (x * ξ) := by gcongr
        _ = x * ξ := by rw [← add_mul, hab, one_mul]
  have h1U : (1 : ℝ) ∈ U := by norm_num [U]
  have hm1U : (-1 : ℝ) ∈ U := by norm_num [U]
  have hoptU : ∃ x ∈ X, IsMinOn (singleRobustObj h U) X x := by
    refine ⟨0, by norm_num [X], fun x _ ↦ ?_⟩
    change singleRobustObj h U 0 ≤ singleRobustObj h U x
    have h0U : singleRobustObj h U 0 = 0 := by
      have him : (fun ξ ↦ h 0 ξ) '' U = {0} := by
        ext r; simp only [h, zero_mul, Set.mem_image, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, by norm_num [U], hr.symm⟩⟩
      rw [singleRobustObj_apply, him, csSup_singleton]
    have hbdd_x : BddAbove ((fun ξ ↦ h x ξ) '' U) :=
      hU_poly.isCompact.bddAbove_image
        ((by fun_prop : Continuous fun ξ ↦ x * ξ).continuousOn)
    have hle1 : h x 1 ≤ singleRobustObj h U x := le_singleRobustObj_of_mem hbdd_x h1U
    have hlem1 : h x (-1) ≤ singleRobustObj h U x := le_singleRobustObj_of_mem hbdd_x hm1U
    simp only [h, mul_one, mul_neg] at hle1 hlem1
    linarith
  have hopt_sub : ∀ U' ⊆ U, U'.Finite → U'.Nonempty →
      ∃ x ∈ X, IsMinOn (singleRobustObj h U') X x := fun U' _ hU'_fin hU'_ne ↦
    isCompact_Icc.exists_isMinOn ⟨0, by norm_num [X]⟩
      (continuousOn_singleRobustObj_of_finite hU'_fin hU'_ne fun ξ _ ↦
        (by fun_prop : Continuous fun x ↦ x * ξ).continuousOn)
  have hrob0 (x : ℝ) : singleRobustObj h {(0 : ℝ)} x = 0 := by
    have him : (fun ξ ↦ h x ξ) '' {(0 : ℝ)} = {0} := by
      ext r; simp [h]
    rw [singleRobustObj_apply, him, csSup_singleton]
  have hm1_val : singleRobustObj h {(1 : ℝ), 0} (-1) = 0 := by
    have him : (fun ξ ↦ h (-1) ξ) '' {(1 : ℝ), 0} = {0, -1} := by
      ext r; simp only [h, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ξ, rfl | rfl, rfl⟩ <;> [right; left] <;> norm_num
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inr rfl, by norm_num⟩
        · exact ⟨1, Or.inl rfl, by norm_num⟩
    rw [singleRobustObj_apply, him, csSup_pair, max_eq_left (by norm_num)]
  have hstep0 : IsSingleOptPessStep X U h (U_seq 0) (U_seq 1) (x_seq 0) (ξ_seq 0) := by
    rw [isSingleOptPessStep_iff]
    refine ⟨by norm_num [X, x_seq], fun x _ ↦ ?_, h1U, fun ξ hξ ↦ ?_, ?_⟩
    · change singleRobustObj h (U_seq 0) (x_seq 0) ≤ singleRobustObj h (U_seq 0) x
      simp only [U_seq, ↓reduceIte, hrob0, le_refl]
    · change h (x_seq 0) ξ ≤ h (x_seq 0) (ξ_seq 0)
      have hξ_le : ξ ≤ 1 := hξ.2
      simp only [x_seq, ξ_seq, ↓reduceIte, zero_ne_one, h, one_mul]; exact hξ_le
    · ext r; simp [U_seq, ξ_seq]
  have hstep1 : IsSingleOptPessStep X U h (U_seq 1) (U_seq 2) (x_seq 1) (ξ_seq 1) := by
    rw [isSingleOptPessStep_iff]
    refine ⟨by norm_num [X, x_seq], fun x _ ↦ ?_, hm1U, fun ξ hξ ↦ ?_, ?_⟩
    · change singleRobustObj h (U_seq 1) (x_seq 1) ≤ singleRobustObj h (U_seq 1) x
      have h0_le : 0 ≤ singleRobustObj h {(1 : ℝ), 0} x := by
        have hbdd : BddAbove ((fun ξ ↦ h x ξ) '' {(1 : ℝ), 0}) :=
          ((Set.finite_singleton _).insert _).image _ |>.bddAbove
        have hmem0 : (0 : ℝ) ∈ (fun ξ ↦ h x ξ) '' {(1 : ℝ), 0} :=
          ⟨0, Or.inr rfl, by simp [h]⟩
        rw [singleRobustObj_apply]
        exact le_csSup hbdd hmem0
      simp only [U_seq, x_seq, one_ne_zero, ↓reduceIte]
      rw [hm1_val]; exact h0_le
    · change h (x_seq 1) ξ ≤ h (x_seq 1) (ξ_seq 1)
      have hξ_ge : -1 ≤ ξ := hξ.1
      simp only [x_seq, ξ_seq, one_ne_zero, ↓reduceIte, h]; linarith
    · ext r
      simp only [U_seq, ξ_seq, one_ne_zero, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
  have hstep2 : IsSingleOptPessStep X U h (U_seq 2) (U_seq 3) (x_seq 2) (ξ_seq 2) := by
    rw [isSingleOptPessStep_iff]
    refine ⟨by norm_num [X, x_seq], fun x _ ↦ ?_, h1U, fun ξ _ ↦ ?_, ?_⟩
    · change singleRobustObj h (U_seq 2) (x_seq 2) ≤ singleRobustObj h (U_seq 2) x
      have h0_val : singleRobustObj h {(-1 : ℝ), 1, 0} 0 = 0 := by
        have him : (fun ξ ↦ h 0 ξ) '' {(-1 : ℝ), 1, 0} = {0} := by ext r; simp [h]
        rw [singleRobustObj_apply, him, csSup_singleton]
      have h0_le : 0 ≤ singleRobustObj h {(-1 : ℝ), 1, 0} x := by
        have hbdd : BddAbove ((fun ξ ↦ h x ξ) '' {(-1 : ℝ), 1, 0}) :=
          (((Set.finite_singleton _).insert _).insert _).image _ |>.bddAbove
        rw [singleRobustObj_apply]
        exact le_csSup hbdd ⟨0, Or.inr (Or.inr rfl), by simp [h]⟩
      simp only [U_seq, x_seq, OfNat.ofNat_ne_zero, ↓reduceIte, OfNat.ofNat_ne_one]
      rw [h0_val]; exact h0_le
    · change h (x_seq 2) ξ ≤ h (x_seq 2) (ξ_seq 2)
      simp [x_seq, ξ_seq, h]
    · ext r
      simp only [U_seq, ξ_seq, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
  have hlt0 : singleRobustObj h (U_seq 0) (x_seq 0) < singleRobustObj h U (x_seq 0) := by
    have h0 : singleRobustObj h (U_seq 0) (x_seq 0) = 0 := by
      simp only [U_seq, ↓reduceIte]; exact hrob0 (x_seq 0)
    have h1 : singleRobustObj h U (x_seq 0) = 1 :=
      (singleRobustObj_eq_of_isMaxOn h1U fun ξ hξ ↦ by
        change h (x_seq 0) ξ ≤ h (x_seq 0) 1
        have hξ_le : ξ ≤ 1 := hξ.2
        simp only [x_seq, ↓reduceIte, h, one_mul]; exact hξ_le).trans (by simp [x_seq, h])
    linarith
  have hlt1 : singleRobustObj h (U_seq 1) (x_seq 1) < singleRobustObj h U (x_seq 1) := by
    have h1_val : singleRobustObj h (U_seq 1) (x_seq 1) = 0 := by
      simp only [U_seq, x_seq, one_ne_zero, ↓reduceIte]; exact hm1_val
    have hU_val : singleRobustObj h U (x_seq 1) = 1 :=
      (singleRobustObj_eq_of_isMaxOn hm1U fun ξ hξ ↦ by
        change h (x_seq 1) ξ ≤ h (x_seq 1) (-1)
        have hξ_ge : -1 ≤ ξ := hξ.1
        simp only [x_seq, one_ne_zero, ↓reduceIte, h]; linarith).trans
          (by simp [x_seq, h])
    linarith
  have hterm2 : singleRobustObj h U (x_seq 2) = singleRobustObj h (U_seq 2) (x_seq 2) := by
    have himU : (fun ξ ↦ h (x_seq 2) ξ) '' U = {0} := by
      ext r; simp only [x_seq, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, ↓reduceIte, h, zero_mul,
        Set.mem_image, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, _, hr⟩ ↦ hr.symm, fun hr ↦ ⟨0, by norm_num [U], hr.symm⟩⟩
    have him2 : (fun ξ ↦ h (x_seq 2) ξ) '' U_seq 2 = {0} := by
      ext r; simp [U_seq, x_seq, h]
    rw [singleRobustObj_apply, singleRobustObj_apply, himU, him2]
  have hrun : IsSingleOptPessRun X U h U₀ U_seq x_seq ξ_seq 2 := by
    rw [isSingleOptPessRun_iff]
    refine ⟨rfl, Set.finite_singleton _, Set.singleton_nonempty _, by norm_num [U₀, U],
      fun k hk ↦ ?_, fun k hk ↦ ?_, hterm2⟩
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
        [exact hstep0; exact hstep1; exact hstep2]
    · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> [exact hlt0; exact hlt1]
  have hextrun : IsSingleOptPessExtremeRun X U h U₀ U_seq x_seq ξ_seq 2 := by
    rw [isSingleOptPessExtremeRun_iff]
    refine ⟨hrun, fun k _ ↦ ?_⟩
    rw [hExt_eq]
    by_cases hk1 : k = 1 <;> simp [ξ_seq, hk1]
  have hcard_ext : (U.extremePoints ℝ).ncard = 2 := by rw [hExt_eq, Set.ncard_pair (by norm_num)]
  exact ⟨X, U, U₀, h, U_seq, x_seq, ξ_seq, rfl, rfl, rfl, hU_poly, hcont, hqc, hoptU, hopt_sub,
    hextrun, by omega, by omega⟩

/-! ### Erratum 3: Subproblem image compactness in `thm:Konvergenzaussage_verstaerkt-esn`
(`L1737–1748`) and `lem:OptPess-multiobjective` (`L1966–1977`) -/

/-- **Counterexample 3 (`\label{thm:Konvergenzaussage_verstaerkt-esn}`, `L1737–1748`, and
`\label{lem:OptPess-multiobjective}`, `L1966–1977`)**: let
`X = {(-1, 10), (10, -1)} ∪ {(t, 1 - t) | 0 < t < 1}`, `U = {0, 1}`, `U₀ = {0}`, and
`f(x, ξ) = (1 - ξ) x + ξ g₁(x)` where `g₁(-1, 10) = (-1, 10)`, `g₁(10, -1) = (10, -1)`, and
`g₁(t, 1 - t) = (1, 1)`. Then `(dom)` and `(ideal)` hold for `P(U')` for **every** nonempty
subset `U' ⊆ U`, `f^U(X) = {(-1, 10), (10, -1), (1, 1)}` is finite and compact, `f_i(x, ·)` is
continuous and quasiconvex on `conv(U)`, and `R' = {(-1, 10), (10, -1)}` is a finite ESN
representative set for `P(U₀)` satisfying `(wc)` (terminating `algo:OptPess-multiobjective` at
`K = 0`), yet `(1, 1) ∈ Y_ESN(f^U(X)) \ f^U(R')`, so `R'` is not ESN-representative for `P(U)`.
-/
theorem erratum_lemOptPessMultiobjective_noncompact_subproblem :
    let a : Fin 2 → ℝ := ![-1, 10]
    let b : Fin 2 → ℝ := ![10, -1]
    let X : Set (Fin 2 → ℝ) := {a, b} ∪ {x | 0 < x 0 ∧ x 0 < 1 ∧ x 1 = 1 - x 0}
    let U : Set (Fin 1 → ℝ) := {![0], ![1]}
    let U₀ : Set (Fin 1 → ℝ) := {![0]}
    let g₁ : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x ↦ if x = a ∨ x = b then x else ![1, 1]
    let f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun x ξ ↦ (1 - ξ 0) • x + ξ 0 • g₁ x
    let R' : Set (Fin 2 → ℝ) := {a, b}
    U.Finite ∧ U.Nonempty ∧
    (∀ x ∈ X, ∀ i : Fin 2, ContinuousOn (fun ξ ↦ f x ξ i) (convexHull ℝ U) ∧
      QuasiconvexOn ℝ (convexHull ℝ U) (fun ξ ↦ f x ξ i)) ∧
    (∀ U' : Set (Fin 1 → ℝ), U' ⊆ U → U'.Nonempty →
      HasDominationProperty X (robustObj f U') ∧ HasIdealPoint X (robustObj f U')) ∧
    IsCompact (robustObj f U '' X) ∧
    R'.Finite ∧ IsExtremeSupportedRepresentativeSet X (robustObj f U₀) R' ∧
    (∀ x ∈ R', HasWorstCaseIncluded f U₀ U x) ∧
    IsMultiOptPessRun X U f U₀ (fun _ ↦ U₀) (fun _ ↦ R') (fun _ ↦ R') (fun _ _ _ ↦ ![0]) 0 ∧
    ¬ IsExtremeSupportedRepresentativeSet X (robustObj f U) R' := by
  intro a b X U U₀ g₁ f R'
  have ha_ne_b : a ≠ b := fun h ↦ by have := congrFun h 0; norm_num [a, b] at this
  have hS_ne_ab : ∀ x : Fin 2 → ℝ, 0 < x 0 → x 0 < 1 → x 1 = 1 - x 0 → x ≠ a ∧ x ≠ b := by
    intro x hx0 hx1 _
    exact ⟨fun h ↦ by have := congrFun h 0; simp [a] at this; linarith,
      fun h ↦ by have := congrFun h 0; simp [b] at this; linarith⟩
  have hf0 : ∀ x, f x ![0] = x := fun x ↦ by
    ext i; simp [f]
  have hf1 : ∀ x, f x ![1] = g₁ x := fun x ↦ by
    ext i; simp [f]
  have hrobU₀ : ∀ x, robustObj f U₀ x = x := fun x ↦ by
    ext i; rw [robustObj_apply]
    have him : (fun ξ ↦ f x ξ i) '' U₀ = {f x ![0] i} := Set.image_singleton
    rw [him, csSup_singleton, hf0]
  have hrobU₁ : ∀ x, robustObj f {![1]} x = g₁ x := fun x ↦ by
    ext i; rw [robustObj_apply]
    have him : (fun ξ ↦ f x ξ i) '' {![1]} = {f x ![1] i} := Set.image_singleton
    rw [him, csSup_singleton, hf1]
  have hrobU_ab : ∀ x, x = a ∨ x = b → robustObj f U x = x := fun x hx ↦ by
    have hg1 : g₁ x = x := by simp [g₁, hx]
    ext i; rw [robustObj_apply]
    have him : (fun ξ ↦ f x ξ i) '' U = {x i} := by
      ext r; simp only [U, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ξ, rfl | rfl, rfl⟩
        · simp [hf0]
        · simp [hf1, hg1]
      · rintro rfl; exact ⟨![0], Or.inl rfl, by simp [hf0]⟩
    rw [him, csSup_singleton]
  have hrobU_S : ∀ x : Fin 2 → ℝ, 0 < x 0 → x 0 < 1 → x 1 = 1 - x 0 →
      robustObj f U x = ![1, 1] := by
    intro x hx0 hx1 hx1_eq
    have ⟨hna, hnb⟩ := hS_ne_ab x hx0 hx1 hx1_eq
    have hg1 : g₁ x = ![1, 1] := by
      dsimp [g₁]; split_ifs with h <;> [exact absurd h (not_or.mpr ⟨hna, hnb⟩); rfl]
    ext i; rw [robustObj_apply]
    have hi1 : (![1, 1] : Fin 2 → ℝ) i = 1 := by fin_cases i <;> rfl
    have him : (fun ξ ↦ f x ξ i) '' U = {x i, (1 : ℝ)} := by
      ext r; simp only [U, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨ξ, rfl | rfl, rfl⟩
        · left; simp [hf0]
        · right; simp [hf1, hg1, hi1]
      · rintro (rfl | rfl)
        · exact ⟨![0], Or.inl rfl, by simp [hf0]⟩
        · exact ⟨![1], Or.inr rfl, by simp [hf1, hg1, hi1]⟩
    rw [him, csSup_pair]
    fin_cases i <;> simp <;> linarith
  have hrobU_im : robustObj f U '' X = {a, b, ![1, 1]} := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      rcases hx with (rfl | rfl) | ⟨hx0, hx1, hx1_eq⟩
      · left; exact hrobU_ab a (Or.inl rfl)
      · right; left; exact hrobU_ab b (Or.inr rfl)
      · right; right; exact hrobU_S x hx0 hx1 hx1_eq
    · rintro (rfl | rfl | rfl)
      · exact ⟨a, Or.inl (Or.inl rfl), hrobU_ab a (Or.inl rfl)⟩
      · exact ⟨b, Or.inl (Or.inr rfl), hrobU_ab b (Or.inr rfl)⟩
      · exact ⟨![1 / 2, 1 / 2], Or.inr ⟨by norm_num, by norm_num, by norm_num⟩,
          hrobU_S ![1 / 2, 1 / 2] (by norm_num) (by norm_num) (by norm_num)⟩
  have hrobU₁_im : robustObj f {![1]} '' X = {a, b, ![1, 1]} := by
    ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hrobU₁]
      rcases hx with (rfl | rfl) | ⟨hx0, hx1, hx1_eq⟩
      · left; dsimp [g₁]; split_ifs with h <;> [rfl; exact absurd (Or.inl rfl) h]
      · right; left; dsimp [g₁]; split_ifs with h <;> [rfl; exact absurd (Or.inr rfl) h]
      · right; right
        have ⟨hna, hnb⟩ := hS_ne_ab x hx0 hx1 hx1_eq
        dsimp [g₁]; split_ifs with h <;> [exact absurd h (not_or.mpr ⟨hna, hnb⟩); rfl]
    · rintro (rfl | rfl | rfl)
      · refine ⟨a, Or.inl (Or.inl rfl), ?_⟩
        rw [hrobU₁]; dsimp [g₁]; split_ifs with h <;> [rfl; exact absurd (Or.inl rfl) h]
      · refine ⟨b, Or.inl (Or.inr rfl), ?_⟩
        rw [hrobU₁]; dsimp [g₁]; split_ifs with h <;> [rfl; exact absurd (Or.inr rfl) h]
      · refine ⟨![1 / 2, 1 / 2], Or.inr ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
        rw [hrobU₁]
        have ⟨hna, hnb⟩ := hS_ne_ab ![1 / 2, 1 / 2] (by norm_num) (by norm_num) (by norm_num)
        dsimp [g₁]; split_ifs with h <;> [exact absurd h (not_or.mpr ⟨hna, hnb⟩); rfl]
  have hdom_ideal_three : ∀ J : (Fin 2 → ℝ) → Fin 2 → ℝ,
      J '' X = {a, b, ![1, 1]} →
      HasDominationProperty X J ∧ HasIdealPoint X J := by
    intro J hJ_im
    have hfin : (J '' X).Finite := by
      rw [hJ_im]; exact ((Set.finite_singleton _).insert _).insert _
    have hdom : HasDominationProperty X J := by
      have hid := hasDominationProperty_of_finite hfin (J := id)
      rw [hasDominationProperty_iff_upperSetlessLe, paretoFront_eq_paretoFrontSet,
        Set.image_id] at hid
      rw [hasDominationProperty_iff_upperSetlessLe, paretoFront_eq_paretoFrontSet]
      exact hid
    have hid_pt : HasIdealPoint X J := by
      intro i
      fin_cases i
      · obtain ⟨xa, hxa, hJa⟩ : ∃ x ∈ X, J x = a := by
          have : a ∈ J '' X := hJ_im ▸ Or.inl rfl
          simpa using this
        refine ⟨xa, hxa, fun x hx ↦ ?_⟩
        have hJx : J x ∈ ({a, b, ![1, 1]} : Set (Fin 2 → ℝ)) := hJ_im ▸ ⟨x, hx, rfl⟩
        change J xa 0 ≤ J x 0
        rw [hJa]
        rcases hJx with hJx | hJx | hJx <;> rw [hJx] <;> norm_num [a, b]
      · obtain ⟨xb, hxb, hJb⟩ : ∃ x ∈ X, J x = b := by
          have : b ∈ J '' X := hJ_im ▸ Or.inr (Or.inl rfl)
          simpa using this
        refine ⟨xb, hxb, fun x hx ↦ ?_⟩
        have hJx : J x ∈ ({a, b, ![1, 1]} : Set (Fin 2 → ℝ)) := hJ_im ▸ ⟨x, hx, rfl⟩
        change J xb 1 ≤ J x 1
        rw [hJb]
        rcases hJx with hJx | hJx | hJx <;> rw [hJx] <;> norm_num [a, b]
    exact ⟨hdom, hid_pt⟩
  have hpfU₀ : paretoFrontSet X = X := by
    refine Set.Subset.antisymm (paretoFrontSet_subset X) fun x hx ↦ ⟨hx, fun z hz hlt ↦ ?_⟩
    rcases hx with (rfl | rfl) | ⟨hx0, hx1, hx1_eq⟩
    · have h0 : z 0 ≤ a 0 := hlt.le 0
      rcases hz with (rfl | rfl) | ⟨hz0, hz1, hz1_eq⟩
      · exact hlt.ne rfl
      · norm_num [a, b] at h0
      · norm_num [a] at h0; linarith
    · have h1 : z 1 ≤ b 1 := hlt.le 1
      rcases hz with (rfl | rfl) | ⟨hz0, hz1, hz1_eq⟩
      · norm_num [a, b] at h1
      · exact hlt.ne rfl
      · norm_num [b] at h1; linarith
    · have hsum_le : z 0 + z 1 < x 0 + x 1 := by
        rcases (Pi.lt_def.mp hlt).2 with ⟨i, hi⟩
        fin_cases i
        · exact add_lt_add_of_lt_of_le hi (hlt.le 1)
        · exact add_lt_add_of_le_of_lt (hlt.le 0) hi
      rcases hz with (rfl | rfl) | ⟨hz0, hz1, hz1_eq⟩
      · simp [a] at hsum_le; linarith
      · simp [b] at hsum_le; linarith
      · linarith
  have hdom_ideal_U₀ : HasDominationProperty X (robustObj f U₀) ∧
      HasIdealPoint X (robustObj f U₀) := by
    have him : robustObj f U₀ '' X = X := by
      ext y; simp [hrobU₀]
    refine ⟨?_, ?_⟩
    · rw [hasDominationProperty_iff_upperSetlessLe, paretoFront_eq_paretoFrontSet, him, hpfU₀]
      exact UpperSetlessLe.refl X
    · intro i; fin_cases i
      · refine ⟨a, Or.inl (Or.inl rfl), fun x hx ↦ ?_⟩
        change robustObj f U₀ a 0 ≤ robustObj f U₀ x 0
        rw [hrobU₀, hrobU₀]
        rcases hx with (rfl | rfl) | ⟨hx0, _, _⟩ <;> simp [a, b] <;> linarith
      · refine ⟨b, Or.inl (Or.inr rfl), fun x hx ↦ ?_⟩
        change robustObj f U₀ b 1 ≤ robustObj f U₀ x 1
        rw [hrobU₀, hrobU₀]
        rcases hx with (rfl | rfl) | ⟨hx0, hx1, hx1_eq⟩ <;> simp [a, b] <;> linarith
  have hesn_U₀ : extremeSupportedNondominatedSet (robustObj f U₀ '' X) = R' := by
    have him : robustObj f U₀ '' X = X := by ext y; simp [hrobU₀]
    rw [him]
    ext y; constructor
    · intro hy
      have hyX : y ∈ X := extremeSupportedNondominatedSet_subset X hy
      rcases hyX with (rfl | rfl) | ⟨hy0, hy1, hy1_eq⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        let eps : ℝ := min (y 0) (1 - y 0) / 2
        have heps_pos : 0 < eps := by
          dsimp [eps]; exact div_pos (lt_min hy0 (sub_pos.mpr hy1)) (by norm_num)
        have heps_le1 : eps ≤ y 0 / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
        have heps_le2 : eps ≤ (1 - y 0) / 2 :=
          div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
        let y₁ : Fin 2 → ℝ := ![y 0 - eps, 1 - (y 0 - eps)]
        let y₂ : Fin 2 → ℝ := ![y 0 + eps, 1 - (y 0 + eps)]
        have hy₁_X : y₁ ∈ X := Or.inr ⟨by dsimp [y₁]; linarith, by dsimp [y₁]; linarith, rfl⟩
        have hy₂_X : y₂ ∈ X := Or.inr ⟨by dsimp [y₂]; linarith, by dsimp [y₂]; linarith, rfl⟩
        have hy₁_ne : y₁ ≠ y := fun h ↦ by
          have := congrFun h 0; simp [y₁] at this; linarith
        have hy₂_ne : y₂ ≠ y := fun h ↦ by
          have := congrFun h 0; simp [y₂] at this; linarith
        have hy₁_mem : y₁ ∈ paretoFrontSet X \ {y} := ⟨hpfU₀.symm ▸ hy₁_X, hy₁_ne⟩
        have hy₂_mem : y₂ ∈ paretoFrontSet X \ {y} := ⟨hpfU₀.symm ▸ hy₂_X, hy₂_ne⟩
        have hmid_mem :
            (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ ∈ convexHull ℝ (paretoFrontSet X \ {y}) :=
          convex_convexHull ℝ (paretoFrontSet X \ {y}) (subset_convexHull ℝ _ hy₁_mem)
            (subset_convexHull ℝ _ hy₂_mem) (by norm_num) (by norm_num) (by norm_num)
        have hmid_eq : (1 / 2 : ℝ) • y₁ + (1 / 2 : ℝ) • y₂ = y := by
          ext i; fin_cases i <;> simp [y₁, y₂] <;> linarith
        exact hy.2 _ hmid_mem (hmid_eq ▸ le_rfl)
    · rintro (rfl | rfl)
      · refine ⟨hpfU₀.symm ▸ Or.inl (Or.inl rfl), fun u hu hle ↦ ?_⟩
        have hsub : paretoFrontSet X \ {a} ⊆ {z : Fin 2 → ℝ | 0 ≤ z 0} := by
          rintro z ⟨hz_pf, hzna⟩
          rcases hpfU₀ ▸ hz_pf with (rfl | rfl) | ⟨hz0, _, _⟩
          · exact absurd rfl hzna
          · norm_num [b]
          · exact hz0.le
        have hconv0 : Convex ℝ {z : Fin 2 → ℝ | 0 ≤ z 0} := fun z₁ hz₁ z₂ hz₂ c₁ c₂ hc₁ hc₂ _ ↦ by
          simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz₁ hz₂ ⊢
          nlinarith
        have hu_mem := convexHull_min hsub hconv0 hu
        have ha0 := hle 0
        simp [a] at ha0 hu_mem
        linarith
      · refine ⟨hpfU₀.symm ▸ Or.inl (Or.inr rfl), fun u hu hle ↦ ?_⟩
        have hsub : paretoFrontSet X \ {b} ⊆ {z : Fin 2 → ℝ | 0 ≤ z 1} := by
          rintro z ⟨hz_pf, hznb⟩
          rcases hpfU₀ ▸ hz_pf with (rfl | rfl) | ⟨_, hz1, hz1_eq⟩
          · norm_num [a]
          · exact absurd rfl hznb
          · simp only [Set.mem_ofPred_eq]; linarith
        have hconv1 : Convex ℝ {z : Fin 2 → ℝ | 0 ≤ z 1} := fun z₁ hz₁ z₂ hz₂ c₁ c₂ hc₁ hc₂ _ ↦ by
          simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz₁ hz₂ ⊢
          nlinarith
        have hu_mem := convexHull_min hsub hconv1 hu
        have hb1 := hle 1
        simp [b] at hb1 hu_mem
        linarith
  have hrepU₀ : IsExtremeSupportedRepresentativeSet X (robustObj f U₀) R' := by
    refine ⟨?_, ?_⟩
    · rintro x (rfl | rfl) <;> [exact Or.inl (Or.inl rfl); exact Or.inl (Or.inr rfl)]
    · rw [hesn_U₀]
      ext y; simp [R', hrobU₀]
  have hwc_R' : ∀ x ∈ R', HasWorstCaseIncluded f U₀ U x := by
    rintro x (rfl | rfl)
    · exact (hrobU₀ a).trans (hrobU_ab a (Or.inl rfl)).symm
    · exact (hrobU₀ b).trans (hrobU_ab b (Or.inr rfl)).symm
  have hU_fin : U.Finite := (Set.finite_singleton _).insert _
  have hU_ne : U.Nonempty := ⟨![0], Or.inl rfl⟩
  have hcont_qc : ∀ x ∈ X, ∀ i : Fin 2, ContinuousOn (fun ξ ↦ f x ξ i) (convexHull ℝ U) ∧
      QuasiconvexOn ℝ (convexHull ℝ U) (fun ξ ↦ f x ξ i) := by
    intro x _ i
    have hcont : Continuous (fun ξ : Fin 1 → ℝ ↦ f x ξ i) := by
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    have hconv_fn : ConvexOn ℝ (convexHull ℝ U) (fun ξ ↦ f x ξ i) := by
      refine ⟨convex_convexHull ℝ U, fun ξ _ η _ c d hc hd hcd ↦ ?_⟩
      simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hlhs : (1 - (c * ξ 0 + d * η 0)) * x i + (c * ξ 0 + d * η 0) * g₁ x i =
          c * ((1 - ξ 0) * x i + ξ 0 * g₁ x i) +
          d * ((1 - η 0) * x i + η 0 * g₁ x i) := by
        calc (1 - (c * ξ 0 + d * η 0)) * x i + (c * ξ 0 + d * η 0) * g₁ x i
            = (c + d - (c * ξ 0 + d * η 0)) * x i + (c * ξ 0 + d * η 0) * g₁ x i := by rw [hcd]
          _ = c * ((1 - ξ 0) * x i + ξ 0 * g₁ x i) + d * ((1 - η 0) * x i + η 0 * g₁ x i) := by
              ring
      rw [hlhs]
    exact ⟨hcont.continuousOn, hconv_fn.quasiconvexOn⟩
  have hsub_props : ∀ U' : Set (Fin 1 → ℝ), U' ⊆ U → U'.Nonempty →
      HasDominationProperty X (robustObj f U') ∧ HasIdealPoint X (robustObj f U') := by
    intro U' hsub hU'ne
    have hcases : U' = U₀ ∨ U' = {![1]} ∨ U' = U := by
      rcases hU'ne with ⟨ξ, hξ⟩
      rcases hsub hξ with rfl | rfl
      · by_cases h1 : (![1] : Fin 1 → ℝ) ∈ U'
        · right; right; ext z
          exact ⟨fun hz ↦ hsub hz, fun hz ↦ by rcases hz with rfl | rfl <;> assumption⟩
        · left; ext z; constructor
          · intro hz
            rcases hsub hz with rfl | rfl
            · exact rfl
            · exact absurd hz h1
          · rintro rfl; exact hξ
      · by_cases h0 : (![0] : Fin 1 → ℝ) ∈ U'
        · right; right; ext z
          exact ⟨fun hz ↦ hsub hz, fun hz ↦ by rcases hz with rfl | rfl <;> assumption⟩
        · right; left; ext z; constructor
          · intro hz
            rcases hsub hz with rfl | rfl
            · exact absurd hz h0
            · exact rfl
          · rintro rfl; exact hξ
    rcases hcases with rfl | rfl | rfl
    · exact hdom_ideal_U₀
    · exact hdom_ideal_three (robustObj f {![1]}) hrobU₁_im
    · exact hdom_ideal_three (robustObj f U) hrobU_im
  have hcompU : IsCompact (robustObj f U '' X) := by
    rw [hrobU_im]; exact ((isCompact_singleton.insert b).insert a)
  have hstep0 : IsMultiOptPessStep X U f U₀ U₀ R' R' (fun _ _ ↦ ![0]) := by
    rw [isMultiOptPessStep_iff]
    refine ⟨(Set.finite_singleton b).insert a, hrepU₀, ?_, fun x hx i ↦ ?_, ?_⟩
    · ext y; simp [R', hrobU₀]
    · refine ⟨Or.inl rfl, fun ξ hξ ↦ ?_⟩
      change f x ξ i ≤ f x ![0] i
      have hxab : x = a ∨ x = b := hx
      have hg1 : g₁ x = x := by simp [g₁, hxab]
      rcases hξ with rfl | rfl <;> simp [hf0, hf1, hg1]
    · ext ξ; simp only [Set.mem_union, Set.mem_ofPred_eq, iff_self_or]
      rintro ⟨_, _, _, rfl⟩; exact rfl
  have hrun0 : IsMultiOptPessRun X U f U₀ (fun _ ↦ U₀) (fun _ ↦ R') (fun _ ↦ R')
      (fun _ _ _ ↦ ![0]) 0 := by
    rw [isMultiOptPessRun_iff]
    refine ⟨rfl, Set.finite_singleton _, Set.singleton_nonempty _,
      Set.singleton_subset_iff.mpr (Or.inl rfl), fun k hk ↦ ?_, fun k hk ↦ by omega, hwc_R'⟩
    have hk0 : k = 0 := by omega
    subst hk0; exact hstep0
  have hnot_rep : ¬ IsExtremeSupportedRepresentativeSet X (robustObj f U) R' := by
    rintro ⟨-, hEq⟩
    have h11_pf : (![1, 1] : Fin 2 → ℝ) ∈ paretoFrontSet (robustObj f U '' X) := by
      rw [hrobU_im]
      refine ⟨Or.inr (Or.inr rfl), fun z hz hlt ↦ ?_⟩
      rcases hz with rfl | rfl | rfl
      · have h1 := hlt.le 1; simp [a] at h1
      · have h0 := hlt.le 0; simp [b] at h0
      · exact hlt.ne rfl
    have h11_esn :
        (![1, 1] : Fin 2 → ℝ) ∈ extremeSupportedNondominatedSet (robustObj f U '' X) := by
      refine ⟨h11_pf, fun u hu hle ↦ ?_⟩
      have hsub_ab : paretoFrontSet (robustObj f U '' X) \ {![1, 1]} ⊆
          {z : Fin 2 → ℝ | 9 ≤ z 0 + z 1} := by
        rintro z ⟨hz_pf, hzne⟩
        have hz_im : z ∈ ({a, b, ![1, 1]} : Set (Fin 2 → ℝ)) :=
          hrobU_im ▸ paretoFrontSet_subset (robustObj f U '' X) hz_pf
        rcases hz_im with rfl | rfl | rfl
        · norm_num [a]
        · norm_num [b]
        · exact absurd rfl hzne
      have hconv_set : Convex ℝ {z : Fin 2 → ℝ | 9 ≤ z 0 + z 1} :=
        fun z₁ hz₁ z₂ hz₂ c₁ c₂ hc₁ hc₂ hsum ↦ by
          simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz₁ hz₂ ⊢
          nlinarith
      have hu_ge := convexHull_min hsub_ab hconv_set hu
      have hsum_le : u 0 + u 1 ≤ 2 := by
        have h0 := hle 0; have h1 := hle 1
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
        linarith
      simp only [Set.mem_ofPred_eq] at hu_ge
      linarith
    have h11_mem : (![1, 1] : Fin 2 → ℝ) ∈ robustObj f U '' R' := hEq.symm ▸ h11_esn
    rcases h11_mem with ⟨x, hxR', hx_eq⟩
    rcases hxR' with rfl | rfl
    · rw [hrobU_ab a (Or.inl rfl)] at hx_eq
      have := congrFun hx_eq 0; norm_num [a] at this
    · rw [hrobU_ab b (Or.inr rfl)] at hx_eq
      have := congrFun hx_eq 0; norm_num [b] at this
  exact ⟨hU_fin, hU_ne, hcont_qc, hsub_props, hcompU, (Set.finite_singleton b).insert a,
    hrepU₀, hwc_R', hrun0, hnot_rep⟩

/-! ### Erratum 4: `lem:Construct_Paretofront_from_ESN-Points` (`L2063–2078`) -/

private def simplex2Matrix : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of ![![-1, 0], ![0, -1], ![1, 1], ![-1, -1]]

private def simplex2Rhs : Fin 4 → ℝ := ![0, 0, 1, -1]

private lemma mem_simplex2_iff (x : Fin 2 → ℝ) :
    x ∈ Matrix.matrixPolyhedron simplex2Matrix simplex2Rhs ↔
      0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1 := by
  constructor
  · intro h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp [simplex2Matrix, simplex2Rhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      at h0 h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, hsum⟩ r
    fin_cases r <;>
      simp [simplex2Matrix, simplex2Rhs, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      linarith

private lemma isCompactPolyhedron_simplex2 :
    Convex.IsCompactPolyhedron (Matrix.matrixPolyhedron simplex2Matrix simplex2Rhs) := by
  have hne : (Matrix.matrixPolyhedron simplex2Matrix simplex2Rhs).Nonempty :=
    ⟨![0, 1], (mem_simplex2_iff _).mpr ⟨by norm_num, by norm_num, by norm_num⟩⟩
  have hbox : IsCompact (Set.Icc (![0, 0] : Fin 2 → ℝ) ![1, 1]) :=
    Set.pi_univ_Icc (![0, 0] : Fin 2 → ℝ) ![1, 1] ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hsub : Matrix.matrixPolyhedron simplex2Matrix simplex2Rhs ⊆ Set.Icc ![0, 0] ![1, 1] := by
    intro x hx
    obtain ⟨h0, h1, hsum⟩ := (mem_simplex2_iff x).mp hx
    exact ⟨fun i ↦ by fin_cases i <;> simp [h0, h1], fun i ↦ by fin_cases i <;> simp <;> linarith⟩
  exact isCompactPolyhedron_iff_exists_matrixPolyhedron.mpr
    ⟨hne, hbox.isBounded.subset hsub, 4, simplex2Matrix, simplex2Rhs, rfl⟩

private lemma isCompactPolyhedron_singleton_fin1 (a : Fin 1 → ℝ) :
    Convex.IsCompactPolyhedron ({a} : Set (Fin 1 → ℝ)) := by
  refine Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr ⟨⟨a, rfl⟩, {a}, ?_⟩
  simp [Finset.coe_singleton]

private lemma convex_pos_coord (i : Fin 2) : Convex ℝ {z : Fin 2 → ℝ | 0 < z i} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hz₁ hz₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hz₂
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hz₁) (mul_nonneg hb hz₂.le)

/-- **Counterexample 4a (`\label{lem:Construct_Paretofront_from_ESN-Points}`, `L2063–2078`)**:
on the genuine `(BRO)` polytope instance `X = P = conv{(0, 1), (1, 0)}`, `U = {0}`,
`f(x, ξ) = x`, we have `Y = P`, `Y_ESN = {(0, 1), (1, 0)}`, and `paretoFrontSet Y = P`,
whereas the open-segment union `⋃_{y^L, y^R ∈ Y_ESN, y^L_1 < y^R_1} openSegment(y^L, y^R)` omits
both extreme supported nondominated endpoints. -/
theorem erratum_constructParetofront_missing_endpoints :
    ∃ (P : Set (Fin 2 → ℝ)) (U : Set (Fin 1 → ℝ))
      (f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ),
      let X := broFeasibleSet P 0
      let Y := robustObj f U '' X
      let segUnion : Set (Fin 2 → ℝ) :=
        ⋃ (yL ∈ extremeSupportedNondominatedSet Y) (yR ∈ extremeSupportedNondominatedSet Y)
          (_ : yL 0 < yR 0), openSegment ℝ yL yR
      IsBRO P 0 U f ∧
      extremeSupportedNondominatedSet Y = {![0, 1], ![1, 0]} ∧
      (![0, 1] : Fin 2 → ℝ) ∈ paretoFrontSet Y ∧
      (![0, 1] : Fin 2 → ℝ) ∉ segUnion := by
  let P : Set (Fin 2 → ℝ) := Matrix.matrixPolyhedron simplex2Matrix simplex2Rhs
  let U : Set (Fin 1 → ℝ) := {![(0 : ℝ)]}
  let f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun x _ ↦ x
  have hP : Convex.IsCompactPolyhedron P := isCompactPolyhedron_simplex2
  have hU : Convex.IsCompactPolyhedron U := isCompactPolyhedron_singleton_fin1 ![0]
  have hX_eq : broFeasibleSet P 0 = P := broFeasibleSet_zero P
  have h01_P : (![0, 1] : Fin 2 → ℝ) ∈ P :=
    (mem_simplex2_iff _).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have h10_P : (![1, 0] : Fin 2 → ℝ) ∈ P :=
    (mem_simplex2_iff _).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  have hX_ne : (broFeasibleSet P 0).Nonempty := by rw [hX_eq]; exact ⟨![0, 1], h01_P⟩
  have hf_poly : IsBROPolytopeObj (broFeasibleSet P 0) U f :=
    isBROPolytopeObj_iff.mpr
      ⟨fun _ _ _ ↦ { map_add := fun _ _ ↦ rfl, map_smul := fun _ _ ↦ rfl },
        fun x _ i ↦ ⟨(convexOn_const (x i) (convex_convexHull ℝ U)).quasiconvexOn,
          continuousOn_const⟩⟩
  have hbro : IsBRO P 0 U f := isBRO_iff.mpr ⟨hP, by omega, hX_ne, Or.inr ⟨hU, hf_poly⟩⟩
  have hrob_eq : ∀ x, robustObj f U x = x := fun x ↦ by
    ext i; rw [robustObj_apply]; simp [U, f]
  have hY_eq : robustObj f U '' broFeasibleSet P 0 = P := by
    ext y; simp [hX_eq, hrob_eq]
  have hpf_eq : paretoFrontSet P = P := by
    refine Set.Subset.antisymm (paretoFrontSet_subset P) fun y hy ↦ ⟨hy, fun z hz hlt ↦ ?_⟩
    obtain ⟨_, _, hy_sum⟩ := (mem_simplex2_iff y).mp hy
    obtain ⟨_, _, hz_sum⟩ := (mem_simplex2_iff z).mp hz
    have h0 := hlt.1 0; have h1 := hlt.1 1
    exact hlt.ne (by ext i; fin_cases i <;> dsimp <;> linarith)
  have hesn_eq : extremeSupportedNondominatedSet (robustObj f U '' broFeasibleSet P 0) =
      {![0, 1], ![1, 0]} := by
    rw [hY_eq]
    ext y; constructor
    · intro hy
      obtain ⟨hy0, hy1, hysum⟩ :=
        (mem_simplex2_iff y).mp (extremeSupportedNondominatedSet_subset P hy)
      by_cases h0 : y 0 = 0
      · left; ext i; fin_cases i <;> simp <;> linarith
      · by_cases h1 : y 1 = 0
        · right; ext i; fin_cases i <;> simp <;> linarith
        · exfalso
          have hy0_pos : 0 < y 0 := lt_of_le_of_ne hy0 (Ne.symm h0)
          have hy1_pos : 0 < y 1 := lt_of_le_of_ne hy1 (Ne.symm h1)
          have hne01 : (![0, 1] : Fin 2 → ℝ) ≠ y := fun h ↦ h0 (congrFun h 0).symm
          have hne10 : (![1, 0] : Fin 2 → ℝ) ≠ y := fun h ↦ h1 (congrFun h 1).symm
          have hmem_hull : y ∈ convexHull ℝ (paretoFrontSet P \ {y}) := by
            have h1_hull : (![0, 1] : Fin 2 → ℝ) ∈ convexHull ℝ (paretoFrontSet P \ {y}) :=
              subset_convexHull ℝ _ ⟨hpf_eq.symm ▸ h01_P, hne01⟩
            have h2_hull : (![1, 0] : Fin 2 → ℝ) ∈ convexHull ℝ (paretoFrontSet P \ {y}) :=
              subset_convexHull ℝ _ ⟨hpf_eq.symm ▸ h10_P, hne10⟩
            have hcomb : (1 - y 0) • (![0, 1] : Fin 2 → ℝ) + y 0 • ![1, 0] = y := by
              ext i; fin_cases i <;> simp; linarith
            have hmem := convex_convexHull ℝ (paretoFrontSet P \ {y})
              h1_hull h2_hull (show 0 ≤ 1 - y 0 by linarith) hy0_pos.le (by ring)
            rwa [hcomb] at hmem
          exact hy.2 y hmem_hull le_rfl
    · rintro (rfl | rfl)
      · refine ⟨hpf_eq.symm ▸ h01_P, fun u hu hle ↦ ?_⟩
        have hsub : paretoFrontSet P \ {![0, 1]} ⊆ {z : Fin 2 → ℝ | 0 < z 0} := by
          rintro z ⟨hz_pf, hzne⟩
          have hzP : z ∈ P := by rw [← hpf_eq]; exact hz_pf
          obtain ⟨hz0, _, _⟩ := (mem_simplex2_iff z).mp hzP
          exact lt_of_le_of_ne hz0 fun h0 ↦ hzne <| by ext i; fin_cases i <;> simp <;> linarith
        have hu_pos := convexHull_min hsub (convex_pos_coord 0) hu
        have hle0 := hle 0
        simp at hu_pos hle0; linarith
      · refine ⟨hpf_eq.symm ▸ h10_P, fun u hu hle ↦ ?_⟩
        have hsub : paretoFrontSet P \ {![1, 0]} ⊆ {z : Fin 2 → ℝ | 0 < z 1} := by
          rintro z ⟨hz_pf, hzne⟩
          have hzP : z ∈ P := by rw [← hpf_eq]; exact hz_pf
          obtain ⟨_, hz1, _⟩ := (mem_simplex2_iff z).mp hzP
          exact lt_of_le_of_ne hz1 fun h1 ↦ hzne <| by ext i; fin_cases i <;> simp <;> linarith
        have hu_pos := convexHull_min hsub (convex_pos_coord 1) hu
        have hle1 := hle 1
        simp at hu_pos hle1; linarith
  refine ⟨P, U, f, hbro, hesn_eq, ?_, fun hmem ↦ ?_⟩
  · rw [hY_eq, hpf_eq]; exact h01_P
  · simp only [Set.mem_iUnion, hesn_eq] at hmem
    obtain ⟨yL, hyL, yR, hyR, hlt0, hseg⟩ := hmem
    rcases hyL with rfl | rfl <;> rcases hyR with rfl | rfl
    · simp at hlt0
    · obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
      have h0 := congrFun hcomb 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, mul_zero,
        mul_one, zero_add] at h0
      linarith
    · change (1 : ℝ) < 0 at hlt0; norm_num at hlt0
    · simp at hlt0

/-- **Counterexample 4b (`\label{lem:Construct_Paretofront_from_ESN-Points}`, `L2063–2078`)**:
on the genuine `(BRO)` polytope instance `X = P = {0}`, `U = {0}`, `f(x, ξ) = (x_0, x_0)`,
we have `n = |Y_ESN| = 1`, `paretoFrontSet Y = {(0, 0)}`, whereas the open-segment union is empty.
-/
theorem erratum_constructParetofront_singleton_empty :
    ∃ (P : Set (Fin 1 → ℝ)) (U : Set (Fin 1 → ℝ))
      (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ),
      let X := broFeasibleSet P 0
      let Y := robustObj f U '' X
      let segUnion : Set (Fin 2 → ℝ) :=
        ⋃ (yL ∈ extremeSupportedNondominatedSet Y) (yR ∈ extremeSupportedNondominatedSet Y)
          (_ : yL 0 < yR 0), openSegment ℝ yL yR
      IsBRO P 0 U f ∧
      extremeSupportedNondominatedSet Y = {![0, 0]} ∧
      (![0, 0] : Fin 2 → ℝ) ∈ paretoFrontSet Y ∧
      segUnion = ∅ := by
  let P : Set (Fin 1 → ℝ) := {![(0 : ℝ)]}
  let U : Set (Fin 1 → ℝ) := {![(0 : ℝ)]}
  let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun x _ ↦ ![x 0, x 0]
  have hP : Convex.IsCompactPolyhedron P := isCompactPolyhedron_singleton_fin1 ![0]
  have hU : Convex.IsCompactPolyhedron U := isCompactPolyhedron_singleton_fin1 ![0]
  have hX_eq : broFeasibleSet P 0 = P := broFeasibleSet_zero P
  have hX_ne : (broFeasibleSet P 0).Nonempty := by rw [hX_eq]; exact ⟨![0], rfl⟩
  have hf_poly : IsBROPolytopeObj (broFeasibleSet P 0) U f :=
    isBROPolytopeObj_iff.mpr
      ⟨fun _ _ i ↦ by fin_cases i <;> exact { map_add := fun _ _ ↦ rfl, map_smul := fun _ _ ↦ rfl },
        fun x _ i ↦ ⟨(convexOn_const (![x 0, x 0] i) (convex_convexHull ℝ U)).quasiconvexOn,
          continuousOn_const⟩⟩
  have hbro : IsBRO P 0 U f := isBRO_iff.mpr ⟨hP, by omega, hX_ne, Or.inr ⟨hU, hf_poly⟩⟩
  have hY_eq : robustObj f U '' broFeasibleSet P 0 = {![0, 0]} := by
    rw [hX_eq]
    have hrob0 : robustObj f U ![0] = ![0, 0] := by
      ext i; rw [robustObj_apply]; fin_cases i <;> simp [U, f]
    ext y; simp [P, hrob0]
  have hesn_eq : extremeSupportedNondominatedSet (robustObj f U '' broFeasibleSet P 0) =
      {![0, 0]} := by
    rw [hY_eq]
    refine Set.Subset.antisymm (extremeSupportedNondominatedSet_subset _) ?_
    rintro y rfl
    refine ⟨⟨rfl, fun z hz hlt ↦ hlt.ne (by simpa using hz)⟩, fun u hu _ ↦ ?_⟩
    have hpf : paretoFrontSet ({![0, 0]} : Set (Fin 2 → ℝ)) = {![0, 0]} :=
      Set.Subset.antisymm (paretoFrontSet_subset _) fun z hz ↦
        ⟨hz, fun w hw hlt ↦ hlt.ne (by simp_all)⟩
    rw [hpf, Set.sdiff_self, convexHull_empty] at hu
    exact hu.elim
  refine ⟨P, U, f, hbro, hesn_eq, ?_, ?_⟩
  · rw [hY_eq]; exact ⟨rfl, fun z hz hlt ↦ hlt.ne (by simpa using hz)⟩
  · ext z
    simp only [Set.mem_iUnion, hesn_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false,
      iff_false, not_exists]
    rintro yL rfl yR rfl hlt0 _; simp at hlt0

/-! ### Erratum 5: Failure of quasiconvexity of `\bar{f}_\lambda` (`lem:MOA-works`, `L2416`) -/

private lemma isCompactPolyhedron_Icc_fin1 {a b : ℝ} (hab : a ≤ b) :
    Convex.IsCompactPolyhedron (Set.Icc (![a] : Fin 1 → ℝ) ![b]) := by
  let A : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
  let rhs : Fin 2 → ℝ := ![b, -a]
  have hpoly_eq : Matrix.matrixPolyhedron A rhs = Set.Icc ![a] ![b] := by
    ext x
    simp only [Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Set.mem_Icc]
    constructor
    · intro h
      have h0 : x 0 ≤ b := by
        have h0' := h 0
        simp only [A, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one,
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, one_mul] at h0'
        exact h0'
      have h1 : a ≤ x 0 := by
        have h1' := h 1
        simp only [A, rhs, Matrix.mulVec, dotProduct, Matrix.of_apply, Fin.sum_univ_one,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, neg_mul, one_mul] at h1'
        linarith
      exact ⟨fun i ↦ by fin_cases i; exact h1, fun i ↦ by fin_cases i; exact h0⟩
    · rintro ⟨ha_x, hx_b⟩ i
      have ha0 : a ≤ x 0 := ha_x 0; have hb0 : x 0 ≤ b := hx_b 0
      fin_cases i <;> simp [A, rhs, Matrix.mulVec, dotProduct] <;> linarith
  have hcomp : IsCompact (Set.Icc (![a] : Fin 1 → ℝ) ![b]) :=
    Set.pi_univ_Icc ![a] ![b] ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact isCompactPolyhedron_iff_exists_matrixPolyhedron.mpr
    ⟨⟨![a], Set.left_mem_Icc.mpr fun i ↦ by fin_cases i; exact hab⟩,
      hcomp.isBounded, 2, A, rhs, hpoly_eq.symm⟩

/-- **Counterexample 5 (`\label{lem:MOA-works}` proof, `L2416`)**: on the genuine `(BRO)` instance
`P = [1, 2]`, `k = 0`, `U = [-1, 1]`,
`f(x, xi) = (x_0 max(0, min(1, 2 xi_0)), x_0 max(0, min(1, -2 xi_0)))`, at `x = 1 ∈ P` both
`f_1(x, ·)` and `f_2(x, ·)` are continuous and quasiconvex on `U`, yet
`\bar{f}_{(1,1)}(x, (xi_1, xi_2))` is not quasiconvex on `U × U` (`barUncertainty U`). -/
theorem erratum_barWeightedObj_not_quasiconvexOn :
    ∃ (P : Set (Fin 1 → ℝ)) (U : Set (Fin 1 → ℝ))
      (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ) (x : Fin 1 → ℝ),
      IsBRO P 0 U f ∧
      x ∈ broFeasibleSet P 0 ∧
      (∀ i : Fin 2, QuasiconvexOn ℝ U (fun xi ↦ f x xi i)) ∧
      ¬ QuasiconvexOn ℝ (barUncertainty U) (fun xibar ↦ barWeightedObj f ![1, 1] x xibar) := by
  let P : Set (Fin 1 → ℝ) := Set.Icc ![1] ![2]
  let U : Set (Fin 1 → ℝ) := Set.Icc ![-1] ![1]
  let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun x xi ↦
    ![x 0 * max 0 (min 1 (2 * xi 0)), x 0 * max 0 (min 1 (-2 * xi 0))]
  let x : Fin 1 → ℝ := ![1]
  have hP : Convex.IsCompactPolyhedron P := isCompactPolyhedron_Icc_fin1 (by norm_num)
  have hU : Convex.IsCompactPolyhedron U := isCompactPolyhedron_Icc_fin1 (by norm_num)
  have hX_eq : broFeasibleSet P 0 = P := broFeasibleSet_zero P
  have hx_mem : x ∈ broFeasibleSet P 0 := by
    rw [hX_eq]; exact ⟨fun i ↦ by fin_cases i; norm_num [x], fun i ↦ by fin_cases i; norm_num [x]⟩
  have hqc_set : ∀ (S : Set (Fin 1 → ℝ)), Convex ℝ S →
      ∀ i : Fin 2, QuasiconvexOn ℝ S (fun xi ↦ f x xi i) := by
    intro S hS_conv i
    rw [quasiconvexOn_iff_le_max]
    refine ⟨hS_conv, fun xi _ eta _ a b ha hb hab ↦ ?_⟩
    have hadd_eq : ∀ u : ℝ, a * u + b * u = u := fun u ↦ by rw [← add_mul, hab, one_mul]
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, f, x] <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · have hcomb : a * xi 0 + b * eta 0 ≤ max (xi 0) (eta 0) := by
        linarith [mul_le_mul_of_nonneg_left (le_max_left (xi 0) (eta 0)) ha,
          mul_le_mul_of_nonneg_left (le_max_right (xi 0) (eta 0)) hb,
          hadd_eq (max (xi 0) (eta 0))]
      rcases le_total (xi 0) (eta 0) with hle | hle
      · rw [max_eq_right hle] at hcomb
        exact le_trans (max_le_max_left 0 (min_le_min_left 1 (by linarith))) (le_max_right _ _)
      · rw [max_eq_left hle] at hcomb
        exact le_trans (max_le_max_left 0 (min_le_min_left 1 (by linarith))) (le_max_left _ _)
    · have hcomb : min (xi 0) (eta 0) ≤ a * xi 0 + b * eta 0 := by
        linarith [mul_le_mul_of_nonneg_left (min_le_left (xi 0) (eta 0)) ha,
          mul_le_mul_of_nonneg_left (min_le_right (xi 0) (eta 0)) hb,
          hadd_eq (min (xi 0) (eta 0))]
      rcases le_total (xi 0) (eta 0) with hle | hle
      · rw [min_eq_left hle] at hcomb
        exact le_trans (max_le_max_left 0 (min_le_min_left 1 (by linarith))) (le_max_left _ _)
      · rw [min_eq_right hle] at hcomb
        exact le_trans (max_le_max_left 0 (min_le_min_left 1 (by linarith))) (le_max_right _ _)
  have hqc_conv : ∀ y ∈ broFeasibleSet P 0, ∀ i : Fin 2,
      QuasiconvexOn ℝ (convexHull ℝ U) (fun xi ↦ f y xi i) := by
    intro y hy i
    have hy0_nonneg : 0 ≤ y 0 := by
      have h1 := (hX_eq ▸ hy).1 0; simp only [Matrix.cons_val_zero] at h1; linarith
    have h1 := (quasiconvexOn_iff_le_max.mp
      (hqc_set (convexHull ℝ U) (convex_convexHull ℝ U) i)).2
    rw [quasiconvexOn_iff_le_max]
    refine ⟨convex_convexHull ℝ U, fun xi hxi eta heta a b ha hb hab ↦ ?_⟩
    have hbase := h1 hxi heta ha hb hab
    have hscale : ∀ z, f y z i = y 0 * f x z i := fun z ↦ by fin_cases i <;> simp [f, x]
    rw [hscale, hscale, hscale, ← mul_max_of_nonneg _ _ hy0_nonneg]
    exact mul_le_mul_of_nonneg_left hbase hy0_nonneg
  have hf_poly : IsBROPolytopeObj (broFeasibleSet P 0) U f :=
    isBROPolytopeObj_iff.mpr
      ⟨fun _ _ i ↦ by fin_cases i <;> exact
          { map_add := fun u v ↦ by simp [f]; ring
            map_smul := fun c u ↦ by simp [f]; ring },
        fun y hy i ↦ ⟨hqc_conv y hy i,
          Continuous.continuousOn <| by fin_cases i <;> dsimp [f] <;> fun_prop⟩⟩
  have hbro : IsBRO P 0 U f := isBRO_iff.mpr ⟨hP, by omega, ⟨x, hx_mem⟩, Or.inr ⟨hU, hf_poly⟩⟩
  refine ⟨P, U, f, x, hbro, hx_mem, hqc_set U (convex_Icc ![-1] ![1]), fun hqc ↦ ?_⟩
  let a : Fin 2 → Fin 1 → ℝ := ![![1], ![0]]
  let b : Fin 2 → Fin 1 → ℝ := ![![0], ![-1]]
  have ha_U : a ∈ barUncertainty U := fun i ↦ by
    dsimp only [U]
    rw [Set.mem_Icc]; fin_cases i <;> constructor <;> intro j <;> fin_cases j <;> simp [a]
  have hb_U : b ∈ barUncertainty U := fun i ↦ by
    dsimp only [U]
    rw [Set.mem_Icc]; fin_cases i <;> constructor <;> intro j <;> fin_cases j <;> simp [b]
  rw [quasiconvexOn_iff_le_max] at hqc
  have hmid := @hqc.2 a ha_U b hb_U (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [barWeightedObj_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, one_mul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, f, x, a, b]
    at hmid
  norm_num at hmid

/-! ### Erratum 6: Line 7 of Algorithm `\label{algo:dichotomic_with_dual}` (`L2642`) -/

/-- **Counterexample 6 (`\label{algo:dichotomic_with_dual}`, `L2642`)**: on the genuine bilinear
`(BRO)` instance `P = {(x_0, x_1) ≥ 0 : x_0 + x_1 = 1}`, `k = 0`,
`U = Matrix.matrixPolyhedron C d = {1}`, `f(x, xi) = (x_0 xi_0, x_1 xi_0)`, valid
`IsDualizationInit` yields `x^L = (0, 1)` (`f^U(x^L) = (0, 1)`) and `x^R = (1, 0)`
(`f^U(x^R) = (1, 0)`), whereas evaluating the printed assignment
`y^R_printed = (g_{(1,0)}(x^L), eps_2)^t = (0, 0)` on `L2642` (line 7 of the algorithm) produces
a vector outside `f^U(X)`. -/
theorem erratum_dualization_line6_xL_not_in_image :
    ∃ (P : Set (Fin 2 → ℝ)) (C : Matrix (Fin 2) (Fin 1) ℝ) (d : Fin 2 → ℝ)
      (f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ)
      (chat : (Fin 2 → ℝ) → Fin 2 → Fin 1 → ℝ)
      (xL xR : Fin 2 → ℝ) (piL1 piL2 piR1 piR2 : Fin 2 → Fin 2 → ℝ)
      (L₀ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)))
      (Y₀ : Finset (Fin 2 → ℝ)) (X₀ : Finset (Fin 2 → ℝ)),
      let U := Matrix.matrixPolyhedron C d
      IsBRO P 0 U f ∧
      IsBROPolytopeObj (broFeasibleSet P 0) U f ∧
      IsBilinearObj f chat ∧
      IsDualizationInit P 0 C d chat xL piL1 piL2 xR piR1 piR2 L₀ Y₀ X₀ ∧
      let eps2 : ℝ := dualProjectedObj C d chat ![0, 1] xR
      let yR_printed : Fin 2 → ℝ := ![dualProjectedObj C d chat ![1, 0] xL, eps2]
      yR_printed ∉ robustObj f U '' broFeasibleSet P 0 := by
  let P : Set (Fin 2 → ℝ) := Matrix.matrixPolyhedron simplex2Matrix simplex2Rhs
  let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![-1]]
  let d : Fin 2 → ℝ := ![1, -1]
  let U := Matrix.matrixPolyhedron C d
  let M : Fin 2 → Matrix (Fin 1) (Fin 2) ℝ := ![Matrix.of ![![1, 0]], Matrix.of ![![0, 1]]]
  let chat : (Fin 2 → ℝ) → Fin 2 → Fin 1 → ℝ := fun x i ↦ M i *ᵥ x
  let f : (Fin 2 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun x xi i ↦ chat x i ⬝ᵥ xi
  let xL : Fin 2 → ℝ := ![0, 1]
  let xR : Fin 2 → ℝ := ![1, 0]
  let piL : Fin 2 → Fin 2 → ℝ := fun i ↦ ![xL i, 0]
  let piR : Fin 2 → Fin 2 → ℝ := fun i ↦ ![xR i, 0]
  let L₀ : List ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := [(![0, 1], ![1, 0])]
  let Y₀ : Finset (Fin 2 → ℝ) := {![0, 1], ![1, 0]}
  let X₀ : Finset (Fin 2 → ℝ) := {![0, 1], ![1, 0]}
  have hU_eq : U = {![1]} := by
    ext xi
    simp only [U, Matrix.mem_matrixPolyhedron_iff, Pi.le_def, Fin.forall_fin_two,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, C, d, Set.mem_singleton_iff]
    constructor
    · intro ⟨h1, h2⟩; ext i; fin_cases i; simp; linarith
    · rintro rfl; norm_num
  have hU_ne : U.Nonempty := ⟨![1], hU_eq ▸ rfl⟩
  have hU_comp : IsCompact U := hU_eq ▸ isCompact_singleton
  have hU_poly : Convex.IsCompactPolyhedron U := hU_eq ▸ isCompactPolyhedron_singleton_fin1 ![1]
  have hP : Convex.IsCompactPolyhedron P := isCompactPolyhedron_simplex2
  have hX_eq : broFeasibleSet P 0 = P := broFeasibleSet_zero P
  have hxL_P : xL ∈ P := (mem_simplex2_iff _).mpr ⟨by simp [xL], by simp [xL], by simp [xL]⟩
  have hxR_P : xR ∈ P := (mem_simplex2_iff _).mpr ⟨by simp [xR], by simp [xR], by simp [xR]⟩
  have hxL_X : xL ∈ broFeasibleSet P 0 := by rw [hX_eq]; exact hxL_P
  have hxR_X : xR ∈ broFeasibleSet P 0 := by rw [hX_eq]; exact hxR_P
  have hx_P : ∀ {x}, x ∈ broFeasibleSet P 0 → x ∈ P := fun hx ↦ by rwa [← hX_eq]
  have hf_poly : IsBROPolytopeObj (broFeasibleSet P 0) U f := isBROPolytopeObj_of_bilinear M
  have hf_bilin : IsBilinearObj f chat := fun _ _ _ ↦ rfl
  have hbro : IsBRO P 0 U f := isBRO_iff.mpr ⟨hP, by omega, ⟨xL, hxL_X⟩, Or.inr ⟨hU_poly, hf_poly⟩⟩
  have hrob_eq : ∀ x : Fin 2 → ℝ, robustObj f U x = x := fun x ↦ by
    ext i; rw [robustObj_apply, hU_eq, Set.image_singleton, csSup_singleton]
    fin_cases i <;> simp [f, chat, M, Matrix.mulVec, dotProduct]
  have hproj : ∀ lam x, (0 : Fin 2 → ℝ) ≤ lam →
      dualProjectedObj C d chat lam x = lam 0 * x 0 + lam 1 * x 1 := fun lam x hlam ↦ by
    rw [dualProjectedObj_eq_weightedRobustObj hU_ne hU_comp hf_bilin hlam x, hrob_eq]
    simp [Fin.sum_univ_two]
  have hproj10 : ∀ x, dualProjectedObj C d chat ![1, 0] x = x 0 := fun x ↦ by
    rw [hproj _ x (fun i ↦ by fin_cases i <;> norm_num)]; simp
  have hproj01 : ∀ x, dualProjectedObj C d chat ![0, 1] x = x 1 := fun x ↦ by
    rw [hproj _ x (fun i ↦ by fin_cases i <;> norm_num)]; simp
  have hpi_val : ∀ x pi i, IsDualMultiplierFeasible C chat x pi → d ⬝ᵥ pi i = x i := by
    intro x pi i hpi
    have hrow := congrFun (hpi i).1 0
    fin_cases i <;>
      (simp [C, d, chat, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hrow ⊢; linarith)
  have hpi_feas : ∀ x ∈ P, IsDualMultiplierFeasible C chat x (fun i ↦ ![x i, 0]) := by
    intro x hx
    obtain ⟨hx0, hx1, _⟩ := (mem_simplex2_iff x).mp hx
    intro i; refine ⟨?_, fun j ↦ ?_⟩
    · ext r; fin_cases r; fin_cases i <;>
        simp [C, chat, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · fin_cases j <;> fin_cases i <;> simp [hx0, hx1]
  have hpiL := hpi_feas xL hxL_P; have hpiR := hpi_feas xR hxR_P
  have hw_eq : ∀ lam x pi, IsDualMultiplierFeasible C chat x pi →
      dualWeightedObj d lam pi = lam 0 * x 0 + lam 1 * x 1 := fun lam x pi hpi ↦ by
    rw [dualWeightedObj_eq_sum, Fin.sum_univ_two, hpi_val x pi 0 hpi, hpi_val x pi 1 hpi]
  have heps1 : dualWeightedObj d ![1, 0] piL = 0 := by rw [hw_eq _ xL _ hpiL]; simp [xL]
  have heps2 : dualWeightedObj d ![0, 1] piR = 0 := by rw [hw_eq _ xR _ hpiR]; simp [xR]
  have hoptL1 : IsDualizedScalarizedOptimal (broFeasibleSet P 0) C d chat ![1, 0] xL piL :=
    ⟨hxL_X, hpiL, fun x hx pi hpi ↦ by
      rw [heps1, hw_eq _ x pi hpi]
      obtain ⟨hx0, _, _⟩ := (mem_simplex2_iff x).mp (hx_P hx); simp; linarith⟩
  have hoptL2 : IsDualizedScalarizedOptimal
      {x ∈ broFeasibleSet P 0 |
        dualProjectedObj C d chat ![1, 0] x ≤ dualWeightedObj d ![1, 0] piL}
      C d chat ![0, 1] xL piL :=
    ⟨⟨hxL_X, by rw [hproj10, heps1]; simp [xL]⟩, hpiL, fun x hx pi hpi ↦ by
      rw [hw_eq _ xL _ hpiL, hw_eq _ x pi hpi]
      obtain ⟨_, _, hxsum⟩ := (mem_simplex2_iff x).mp (hx_P hx.1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, xL]
      linarith [hx.2, hproj10 x, heps1]⟩
  have hoptR1 : IsDualizedScalarizedOptimal (broFeasibleSet P 0) C d chat ![0, 1] xR piR :=
    ⟨hxR_X, hpiR, fun x hx pi hpi ↦ by
      rw [heps2, hw_eq _ x pi hpi]
      obtain ⟨_, hx1, _⟩ := (mem_simplex2_iff x).mp (hx_P hx); simp; linarith⟩
  have hoptR2 : IsDualizedScalarizedOptimal
      {x ∈ broFeasibleSet P 0 |
        dualProjectedObj C d chat ![0, 1] x ≤ dualWeightedObj d ![0, 1] piR}
      C d chat ![1, 0] xR piR :=
    ⟨⟨hxR_X, by rw [hproj01, heps2]; simp [xR]⟩, hpiR, fun x hx pi hpi ↦ by
      rw [hw_eq _ xR _ hpiR, hw_eq _ x pi hpi]
      obtain ⟨_, _, hxsum⟩ := (mem_simplex2_iff x).mp (hx_P hx.1)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, xR]
      linarith [hx.2, hproj01 x, heps2]⟩
  have hyL_val : (![dualWeightedObj d ![1, 0] piL, dualWeightedObj d ![0, 1] piL] : Fin 2 → ℝ) =
      ![0, 1] := by ext i; fin_cases i <;> (dsimp; rw [hw_eq _ xL _ hpiL]; simp [xL])
  have hyR_val : (![dualWeightedObj d ![1, 0] piR, dualWeightedObj d ![0, 1] piR] : Fin 2 → ℝ) =
      ![1, 0] := by ext i; fin_cases i <;> (dsimp; rw [hw_eq _ xR _ hpiR]; simp [xR])
  have hinit : IsDualizationInit P 0 C d chat xL piL piL xR piR piR L₀ Y₀ X₀ := by
    refine ⟨hoptL1, hoptL2, hoptR1, hoptR2, fun heq ↦ ?_, fun _ ↦ ⟨?_, rfl⟩, ?_⟩
    · rw [hyL_val, hyR_val] at heq; have h0 := congrFun heq 0; norm_num at h0
    · simp only [L₀, hyL_val, hyR_val]
    · simp only [Y₀, hyL_val, hyR_val]
  refine ⟨P, C, d, f, chat, xL, xR, piL, piL, piR, piR, L₀, Y₀, X₀,
    hbro, hf_poly, hf_bilin, hinit, ?_⟩
  have hy_print : (![dualProjectedObj C d chat ![1, 0] xL,
      dualProjectedObj C d chat ![0, 1] xR] : Fin 2 → ℝ) = ![0, 0] := by
    ext i; fin_cases i <;> simp [hproj10, hproj01, xL, xR]
  dsimp only; rw [hy_print]
  rintro ⟨x, hx, hxeq⟩; rw [hrob_eq] at hxeq
  obtain ⟨_, _, hxsum⟩ := (mem_simplex2_iff x).mp (hx_P hx)
  rw [hxeq] at hxsum; norm_num at hxsum

end Papers.arxiv_2311_01883
