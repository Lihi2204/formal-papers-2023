module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Talat Nazir, Sergei Silvestrov, "Unique
   common fixed point results for four weakly commuting maps in $G$-metric spaces",
   arXiv:2307.11265, https://arxiv.org/abs/2307.11265. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11265.SumContraction

import Mathlib.Tactic

/-!
# Counterexamples and Sharp Repairs for Source Discrepancies

This module formalizes compiling counterexamples on genuine $G$-metric spaces—together with the
corresponding sharp repaired statements—for the discrepancies documented in
`README.md#formalization-notes` for `arXiv:2307.11265`
(`main.tex`).

## Main declarations

- `Papers.arxiv_2307_11265.erratum_gProp1_ii_counterexample`,
  `Papers.arxiv_2307_11265.erratum_gProp1_ii_repaired`: refutes $G(r, y, s) \le G(r, r, y) +
  G(y, s, y)$ (`\ref{GProp1}(ii)`, `main.tex:221`) on `(Bool, GMetric.asymMustafaSims)` and proves
  the repaired bound $G(r, y, s) \le G(r, y, y) + G(y, s, y)$.
- `Papers.arxiv_2307_11265.erratum_gProp1_vi_counterexample`,
  `Papers.arxiv_2307_11265.erratum_gProp1_vi_repaired`: refutes $G(r, u, s) \le G(r, y, y) +
  G(y, u, y) + G(x, x, s)$ (`\ref{GProp1}(vi)`, `main.tex:225`) on `(ℝ, metricMaxGMetric)` and
  proves the repaired bound $G(r, u, s) \le G(r, y, y) + G(y, u, y) + G(y, y, s)$.
- `Papers.arxiv_2307_11265.erratum_finThreeAsym_diagonal_eq`,
  `Papers.arxiv_2307_11265.erratum_scaledMetric_not_gMetric`: verifies the table values
  $G(a, a, c) = G(a, c, c) = 3$ at `main.tex:322` and refutes the $G$-metric axioms for the
  inconsistent asymmetric scaling formula at `main.tex:325-337`.
- `Papers.arxiv_2307_11265.erratum_corollary_1_7_counterexample`,
  `Papers.arxiv_2307_11265.erratum_corollary_2_8_counterexample`: refutes the union range
  hypothesis $SX \subseteq AX \cup BX$ in Corollaries 1.7 (`main.tex:592`) and 2.8 (`main.tex:876`)
  on `(Bool, discreteGMetric Bool)`.
- `Papers.arxiv_2307_11265.erratum_example_2_6_counterexample`: refutes the claimed contraction
  constant $h = 1/3$ in Example 2.6 (`main.tex:679-681`) at $(x, y) = (0, 1) \in [0, 1]^2$.
-/

@[expose] public section

namespace Papers.arxiv_2307_11265

open Set PaperLib PaperLib.GMetric

/-! ### 1. Proposition `\ref{GProp1}(ii)` (`main.tex:221`) -/

/-- Counterexample to `\ref{GProp1}(ii)` (`main.tex:221`): on the asymmetric $G$-metric space
`(Bool, GMetric.asymMustafaSims)`,
$G(\mathrm{false}, \mathrm{true}, \mathrm{true}) = 2 > 1 =
G(\mathrm{false}, \mathrm{false}, \mathrm{true}) +
G(\mathrm{true}, \mathrm{true}, \mathrm{true})$. -/
theorem erratum_gProp1_ii_counterexample :
    IsMustafaSimsGMetric GMetric.asymMustafaSims ∧
    ¬ (GMetric.asymMustafaSims false true true ≤
      GMetric.asymMustafaSims false false true + GMetric.asymMustafaSims true true true) := by
  refine ⟨isMustafaSimsGMetric_asymMustafaSims, ?_⟩
  norm_num [GMetric.asymMustafaSims_def]

/-- Sharp repair of `\ref{GProp1}(ii)`: $G(r, y, s) \le G(r, y, y) + G(y, s, y)$ holds in every
Mustafa–Sims $G$-metric space. -/
theorem erratum_gProp1_ii_repaired {X : Type*} {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (r y s : X) :
    G r y s ≤ G r y y + G y s y :=
  hG.le_pair_add_self r y s

/-! ### 2. Proposition `\ref{GProp1}(vi)` (`main.tex:225`) -/

/-- Counterexample to `\ref{GProp1}(vi)` (`main.tex:225`): on `(ℝ, metricMaxGMetric)` at
$(r, u, s, y, x) = (0, 0, 1, 0, 1)$, $G(0, 0, 1) = 1 > 0 = G(0, 0, 0) + G(0, 0, 0) + G(1, 1, 1)$. -/
theorem erratum_gProp1_vi_counterexample :
    IsMustafaSimsGMetric (metricMaxGMetric (X := ℝ)) ∧
    ¬ (metricMaxGMetric (0 : ℝ) 0 1 ≤
      metricMaxGMetric (0 : ℝ) 0 0 + metricMaxGMetric (0 : ℝ) 0 0 +
        metricMaxGMetric (1 : ℝ) 1 1) := by
  refine ⟨isMustafaSimsGMetric_metricMaxGMetric, ?_⟩
  simp [metricMaxGMetric_apply, Real.dist_eq]

/-- Sharp repair of `\ref{GProp1}(vi)`: replacing $G(x, x, s)$ by $G(y, y, s)$ yields
$G(r, u, s) \le G(r, y, y) + G(y, u, y) + G(y, y, s)$ in every Mustafa–Sims $G$-metric space. -/
theorem erratum_gProp1_vi_repaired {X : Type*} {G : X → X → X → ℝ}
    (hG : IsMustafaSimsGMetric G) (r u s y : X) :
    G r u s ≤ G r y y + G y u y + G y y s :=
  hG.le_three_stars r u s y

/-! ### 3. Unnumbered Asymmetric Examples (`main.tex:322` and `main.tex:325-337`) -/

/-- At `main.tex:322`, the three-point table satisfies $G(a, a, c) = G(a, c, c) = 3$, whereas
asymmetry is witnessed by $G(a, a, b) = 2 \ne 1 = G(a, b, b)$ (`not_symm_finThreeAsymGMetric`). -/
theorem erratum_finThreeAsym_diagonal_eq :
    finThreeAsymGMetric 0 0 2 = 3 ∧ finThreeAsymGMetric 0 2 2 = 3 :=
  ⟨finThreeAsymGMetric_zero_zero_two, finThreeAsymGMetric_zero_two_two⟩

/-- At `main.tex:325-337`, prescribing both $G(x, x, y) = \kappa d(x, y)$ and
$G(x, y, y) = 2\kappa d(x, y)$ for all $x, y$ with $\kappa = 1$ on $(\mathbb{R}, \mathrm{dist})$
violates $S_3$ symmetry $G(0, 1, 1) = G(1, 1, 0)$. -/
theorem erratum_scaledMetric_not_gMetric {G : ℝ → ℝ → ℝ → ℝ}
    (h1 : ∀ x y : ℝ, G x x y = 1 * dist x y)
    (h2 : ∀ x y : ℝ, G x y y = 2 * 1 * dist x y) :
    ¬ IsMustafaSimsGMetric G := by
  intro hG
  have heq : G 0 1 1 = G 1 1 0 := by
    rw [hG.symm_yxz 0 1 1, hG.symm_xzy 1 0 1]
  have hv1 : G 0 1 1 = 2 := by
    rw [h2 0 1, Real.dist_eq]
    norm_num
  have hv2 : G 1 1 0 = 1 := by
    rw [h1 1 0, Real.dist_eq]
    norm_num
  linarith

/-! ### 4. Corollaries 1.7 (`main.tex:592`) and 2.8 (`main.tex:876`) -/

/-- Counterexample to Corollary 1.7 (`\label{CorolNaSeG:1.7}`, `main.tex:592`) with the printed
union condition $SX \subseteq AX \cup BX$: on `(Bool, discreteGMetric Bool)` with $A(x) = \top$,
$B(x) = \bot$, $S(x) = \top$, and $h = 0$, every hypothesis of Corollary 1.7 holds, yet $A, B, S$
have no common fixed point. -/
theorem erratum_corollary_1_7_counterexample :
    let A : Bool → Bool := fun _ ↦ true
    let B : Bool → Bool := fun _ ↦ false
    let S : Bool → Bool := fun _ ↦ true
    IsMustafaSimsGMetric (discreteGMetric Bool) ∧
    IsMustafaSimsComplete (discreteGMetric Bool) ∧
    (∀ x y : Bool, discreteGMetric Bool (S x) (S y) (S y) ≤
      (0 : ℝ) * max (discreteGMetric Bool (A x) (B y) (B y))
        (max (discreteGMetric Bool (S x) (A x) (A x)) (discreteGMetric Bool (S y) (B y) (B y)))) ∧
    (∀ x y : Bool, discreteGMetric Bool (S x) (S x) (S y) ≤
      (0 : ℝ) * max (discreteGMetric Bool (A x) (A x) (B y))
        (max (discreteGMetric Bool (S x) (S x) (A x)) (discreteGMetric Bool (S y) (S y) (B y)))) ∧
    Set.range S ⊆ Set.range A ∪ Set.range B ∧
    IsMustafaSimsSeqContinuous (discreteGMetric Bool) A ∧
    IsMustafaSimsSeqContinuous (discreteGMetric Bool) B ∧
    WeaklyCommuting (discreteGMetric Bool) A S ∧
    WeaklyCommuting (discreteGMetric Bool) B S ∧
    ¬ ∃ z : Bool, A z = z ∧ B z = z ∧ S z = z := by
  dsimp only
  refine ⟨isMustafaSimsGMetric_discreteGMetric Bool, isMustafaSimsComplete_discreteGMetric Bool,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp [(isMustafaSimsGMetric_discreteGMetric Bool).self]
  · intro x y
    simp [(isMustafaSimsGMetric_discreteGMetric Bool).self]
  · rintro _ ⟨x, rfl⟩
    exact Or.inl ⟨x, rfl⟩
  · intro u p _
    rw [mustafaSimsConvergesTo_iff]
    intro ε hε
    exact ⟨0, fun _ _ _ _ ↦ by simpa [(isMustafaSimsGMetric_discreteGMetric Bool).self]⟩
  · intro u p _
    rw [mustafaSimsConvergesTo_iff]
    intro ε hε
    exact ⟨0, fun _ _ _ _ ↦ by simpa [(isMustafaSimsGMetric_discreteGMetric Bool).self]⟩
  · intro x
    simp [(isMustafaSimsGMetric_discreteGMetric Bool).self]
  · intro x
    simp
  · rintro ⟨z, hAz, hBz, _⟩
    cases z <;> simp at hAz hBz

/-- Counterexample to Corollary 2.8 (`\label{CorolNaSeG:2.8}`, `main.tex:876`) with the printed
union condition $SX \subseteq AX \cup BX$: on `(Bool, discreteGMetric Bool)` with $A(x) = \top$,
$B(x) = \bot$, $S(x) = \top$, and $\kappa = 0$, every hypothesis of Corollary 2.8 holds, yet
$A, B, S$ have no common fixed point. -/
theorem erratum_corollary_2_8_counterexample :
    let A : Bool → Bool := fun _ ↦ true
    let B : Bool → Bool := fun _ ↦ false
    let S : Bool → Bool := fun _ ↦ true
    IsMustafaSimsGMetric (discreteGMetric Bool) ∧
    IsMustafaSimsComplete (discreteGMetric Bool) ∧
    (∀ x y : Bool, discreteGMetric Bool (S x) (S y) (S y) ≤
      (0 : ℝ) * (discreteGMetric Bool (S x) (A x) (A x) +
        discreteGMetric Bool (S y) (B y) (B y))) ∧
    (∀ x y : Bool, discreteGMetric Bool (S x) (S x) (S y) ≤
      (0 : ℝ) * (discreteGMetric Bool (S x) (S x) (A x) +
        discreteGMetric Bool (S y) (S y) (B y))) ∧
    Set.range S ⊆ Set.range A ∪ Set.range B ∧
    IsMustafaSimsSeqContinuous (discreteGMetric Bool) A ∧
    IsMustafaSimsSeqContinuous (discreteGMetric Bool) B ∧
    WeaklyCommuting (discreteGMetric Bool) A S ∧
    WeaklyCommuting (discreteGMetric Bool) B S ∧
    ¬ ∃ z : Bool, A z = z ∧ B z = z ∧ S z = z := by
  dsimp only
  refine ⟨isMustafaSimsGMetric_discreteGMetric Bool, isMustafaSimsComplete_discreteGMetric Bool,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp [(isMustafaSimsGMetric_discreteGMetric Bool).self]
  · intro x y
    simp [(isMustafaSimsGMetric_discreteGMetric Bool).self]
  · rintro _ ⟨x, rfl⟩
    exact Or.inl ⟨x, rfl⟩
  · intro u p _
    rw [mustafaSimsConvergesTo_iff]
    intro ε hε
    exact ⟨0, fun _ _ _ _ ↦ by simpa [(isMustafaSimsGMetric_discreteGMetric Bool).self]⟩
  · intro u p _
    rw [mustafaSimsConvergesTo_iff]
    intro ε hε
    exact ⟨0, fun _ _ _ _ ↦ by simpa [(isMustafaSimsGMetric_discreteGMetric Bool).self]⟩
  · intro x
    simp [(isMustafaSimsGMetric_discreteGMetric Bool).self]
  · intro x
    simp
  · rintro ⟨z, hAz, hBz, _⟩
    cases z <;> simp at hAz hBz

/-! ### 5. Example 2.6 Contraction Constant (`main.tex:679-681`) -/

/-- Counterexample to the claimed contraction constant $h = 1/3$ in Example 2.6
(`\label{ExampleNaSeG:2.6}`, `main.tex:679-681`): at $x = 0$ and $y = 1$ in $[0, 1]$,
$G(Sx, Ty, Ty) = 1/12 > 1/18 = \frac{1}{3} \max\{G(Ax, By, By), G(Sx, Ax, Ax), G(Ty, By, By)\}$
(whereas `ex26_contraction_one` and `ex26_contraction_two` prove both inequalities with
$h = 3/4 \in [0, 1)$). -/
theorem erratum_example_2_6_counterexample :
    let x : IccZeroOne := ⟨0, le_rfl, zero_le_one⟩
    let y : IccZeroOne := ⟨1, zero_le_one, le_rfl⟩
    ¬ (ex26G (ex26S x) (ex26T y) (ex26T y) ≤
      (1 / 3 : ℝ) * max (ex26G (ex26A x) (ex26B y) (ex26B y))
        (max (ex26G (ex26S x) (ex26A x) (ex26A x)) (ex26G (ex26T y) (ex26B y) (ex26B y)))) := by
  dsimp only
  simp only [ex26G_apply, metricMaxGMetric_apply, Subtype.dist_eq, ex26A_apply, ex26B_apply,
    ex26S_apply, ex26T_apply, Real.dist_eq, dist_self]
  norm_num

end Papers.arxiv_2307_11265
