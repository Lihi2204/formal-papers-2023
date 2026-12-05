# Formalization of *The logic with unsharp implication and negation*

Lean 4 formalization of Ivan Chajda and Helmut Länger, *The logic with unsharp implication and negation* (`arXiv:2301.02205v1`), developed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `PaperLib` order-theoretic carriers.

## Formalization Notes

All notes below refer to the compiled source `main.tex` (`arXiv:2301.02205v1`) by Ivan Chajda and Helmut Länger, *The logic with unsharp implication and negation*.

### 1. Subset inequality on unsharp negations of meets (`main.tex:149`)

- **Compiled statement**: Immediately after Theorem 3.1 (line 149), the text writes:
  "From (iii) of Theorem 3.1 there follows immediately $x^0 \wedge y^0 \le (x \wedge y)^0$."
- **Note**: In Section 2 (`main.tex:87-88`), $A \le B$ denotes the strong subset relation `Order.SetStrongLe` ($a \le b$ for all $a \in A$ and $b \in B$), whereas Theorem 3.1(iii) gives only the cofinality relation `IsCofinalFor` ($b^0 \le_1 a^0$). Because `unsharpNeg (x ⊓ y)` can contain multiple incomparable maximal elements, strong subset inequality fails even when $x = y$ in finite bounded modular lattices. Specifically, in `ModularM (Fin 3)` with $x = y = \mathrm{atom}\, 0$, $\mathrm{atom}\, 1 \in (\mathrm{atom}\, 0)^0 \wedge (\mathrm{atom}\, 0)^0$ and $\mathrm{atom}\, 2 \in (\mathrm{atom}\, 0 \wedge \mathrm{atom}\, 0)^0$, yet $\mathrm{atom}\, 1 \not\le \mathrm{atom}\, 2$. Similarly, in Figure 1 ($a^0 \wedge b^0 = \{0, c\}$, $(a \wedge b)^0 = \{a, b, c\}$, $c \not\le a$) and Figure 2 ($a^0 \wedge a^0 = \{0, g, h\}$, $a^0 = \{g, h\}$, $g \not\le h$).
- **Counterexample and formalization**: Disproved in `Papers.arxiv_2301_02205.not_setStrongLe_modularM_fin_three` (`UnsharpNegation.lean`), `Papers.arxiv_2301_02205.not_setStrongLe_fig1_a_b`, and `Papers.arxiv_2301_02205.not_setStrongLe_fig2_a_a` (`ExamplesNegation.lean`); the intended cofinal inequality `x^0 ∧ y^0 ≤₁ (x ⊓ y)^0` (`IsCofinalFor`) is proved in `Papers.arxiv_2301_02205.isCofinalFor_setInf_unsharpNeg` (`UnsharpNegation.lean`) and `Papers.arxiv_2301_02205.isCofinalFor_fig1_a_b` (`ExamplesNegation.lean`).

### 2. Sharpness of $\mathbf{M}_n$ and products at cardinal $n = 1$ (`main.tex:252-260`)

- **Compiled statement**: Lines 252–260 define $\mathbf{M}_n$ for every cardinal $n$ as the bounded modular lattice of length $2$ having $n$ atoms, and Remark 3.4 and its justification assert that every element of $\mathbf{M}_n$—and hence every element of a direct product of a Boolean algebra and copies of $\mathbf{M}_n$—is sharp.
- **Note**: For $n = 1$, $\mathbf{M}_1$ (`ModularM Unit`) is the three-element chain $0 < a < 1$. Here $a^0 = \{0\}$ and $a^{00} = 0^0 = \{1\} \ne \{a\}$, so the unique atom $a$ is not sharp. Likewise, in `Bool × ModularM Unit`, $(\mathrm{false}, a)^{00} = \{(\mathrm{false}, 1)\} \ne \{(\mathrm{false}, a)\}$. The remark holds for all $n \ge 2$ (`[Nontrivial I]`), as well as for the two-element Boolean algebra (which has length $1$ rather than length $2$).
- **Counterexample and formalization**: Disproved at $n = 1$ in `Papers.arxiv_2301_02205.not_isSharp_modularM_unit` and `Papers.arxiv_2301_02205.not_isSharp_bool_prod_modularM_unit`; sharpness for arbitrary Boolean algebras, `ModularM I` with `[Nontrivial I]` ($n \ge 2$), and products $B \times \prod_j \mathbf{M}_{I_j}$ with `[∀ j, Nontrivial (I j)]` is proved in `Papers.arxiv_2301_02205.isSharp_modularM` and `Papers.arxiv_2301_02205.isSharp_boolean_prod_pi_modularM` (`UnsharpNegation.lean`).

### 3. Typo $e^0 \wedge f^0$ for $\{0, b\}$ in Example 3.5 (`main.tex:310`)

- **Compiled statement**: Line 310 in Example 3.5 writes $(c^0 \wedge f^0)^{00} = (\{b, f\} \wedge \{b, c\})^{00} = \{0, b\}^{00} = \{c, f\}^0 = b \neq \{0, b\} = e^0 \wedge f^0$ in the lattice of Figure 3.
- **Note**: In Figure 3 (`Fig3`), $e$ meets $a, b, c, d, f$ above $0$ (in fact $e \wedge d = a$ and $e \wedge f = a$), so $e^0 = \{0\}$ and therefore $e^0 \wedge f^0 = \{0\} \wedge \{b, c\} = \{0\} \neq \{0, b\}$. The true expression for $\{0, b\}$ is $c^0 \wedge f^0 = \{b, f\} \wedge \{b, c\} = \{0, b\}$, matching the left-hand side of line 310.
- **Counterexample and formalization**: Proved in `Papers.arxiv_2301_02205.fig3_zero_b_ne_setInf_unsharpNeg_e_f` together with `Papers.arxiv_2301_02205.setInf_unsharpNeg_fig3_e_f` and `Papers.arxiv_2301_02205.setInf_unsharpNeg_fig3_c_f` (`ExamplesNegation.lean`).

### 4. Entry $a \to c$ in the Figure 1 implication table (`main.tex:373`, Example 4.1)

- **Compiled statement**: Line 373 of Example 4.1 prints `ab` ($\{a, b\}$) in the row for $a$ and column for $c$ of the $\to$ table for Figure 1.
- **Note**: In Figure 1 (`Fig1`), $a, b, c$ are pairwise incomparable maximal elements above $0$. Thus $a \wedge a = a \not\le c$, so $a \notin a \to c$. Since $a \wedge b = 0 \le c$ and $a \wedge c = 0 \le c$, the true set is $a \to c = \{b, c\}$.
- **Counterexample and formalization**: Disproved in `Papers.arxiv_2301_02205.unsharpImp_fig1_a_c_ne_ab`; the exact value $a \to c = \{b, c\}$ and the remaining 15 entries are verified in `Papers.arxiv_2301_02205.unsharpImp_fig1_a_c` and `Papers.arxiv_2301_02205.unsharpImp_fig1_eq_table` (`ExamplesImplication.lean`).

### 5. Evaluation of $(d \to e) \wedge e$ in Example 4.7 (`main.tex:542`)

- **Compiled statement**: Line 542 in Example 4.7 computes $(d \to e) \wedge e = e \wedge e = e$ in the modular lattice of Figure 4.
- **Note**: As noted earlier in Example 4.4 (`main.tex:481-483`), in Figure 4 (`Fig4`) we have $d \to e = \{e, f\} \neq \{e\}$ (since $d \wedge f = 0 \le e$ and $f$ is maximal below $1$ with $d \wedge 1 = d \not\le e$), and therefore $(d \to e) \wedge e = \{e, f\} \wedge \{e\} = \{c, e\} \neq \{e\}$. What does hold is the cofinal equivalence $(d \to e) \wedge e = \{c, e\} \approx_1 \{e\}$ illustrating axiom `(R3)`.
- **Counterexample and formalization**: Disproved in `Papers.arxiv_2301_02205.unsharpImp_fig4_d_e_ne_singleton` and `Papers.arxiv_2301_02205.setInf_unsharpImp_fig4_d_e_ne_singleton`; the exact values and cofinal equivalence $(d \to e) \wedge \{e\} \approx_1 \{e\}$ are proved in `Papers.arxiv_2301_02205.setInf_unsharpImp_fig4_d_e_e` and `Papers.arxiv_2301_02205.cofinalEquiv_setInf_unsharpImp_fig4_d_e` (`ExamplesImplication.lean`).

## Source & Attribution

- **Title**: *The logic with unsharp implication and negation*
- **Author(s)**: Ivan Chajda, Helmut Länger
- **Copyright**: Copyright © 2023 Ivan Chajda, Helmut Länger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.02205 (`arXiv:2301.02205v1`); arXiv math.LO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, lemmas, theorems, finite lattice models, and counterexamples in `Papers.arxiv_2301_02205` are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero non-standard axioms.

Five local mathematical discrepancies in `arXiv:2301.02205v1` (`main.tex`) are documented with compiling counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

- **`Papers.arxiv_2301_02205`** (`Papers/arxiv_2301_02205.lean`): root umbrella module exporting all paper modules.
- **`Papers.arxiv_2301_02205.Defs`** (`Papers/arxiv_2301_02205/Defs.lean`): Section 2 preliminaries (`WellFoundedGT` / ACC, `Order.maxElements`, strong and cofinal subset relations `Order.SetStrongLe`, `IsCofinalFor`, `Order.CofinalEquiv`, elementwise meet `setInf`) and core Section 3–5 definitions (`unsharpNeg`, `setUnsharpNeg`, `IsSharp`, `unsharpImp`, `setUnsharpImp`, `IsDeductiveSystem`, `filterRel`, `congrClass`).
- **`Papers.arxiv_2301_02205.UnsharpNegation`** (`Papers/arxiv_2301_02205/UnsharpNegation.lean`): Section 3 general theory — Theorem 3.1 (i)–(viii), repaired cofinal inequality `x^0 ∧ y^0 ≤₁ (x ⊓ y)^0` (with `ModularM (Fin 3)` refutation of strong subset inequality), non-complement singleton example in `WithTop (Bool × Bool)`, sharpness classification for Boolean algebras, height-2 modular lattices `ModularM I` (`n ≥ 2`), and arbitrary direct products `B × ∏ M_n` (with `M₁` counterexample), and the four-axiom characterization Theorem 3.6.
- **`Papers.arxiv_2301_02205.UnsharpImplication`** (`Papers/arxiv_2301_02205/UnsharpImplication.lean`): Section 4 and Conclusion (Section 6) — Modus Ponens `{x} ∧ (x → y) ≤ {y}`, Theorem 4.3 (i)–(xiii), unsharp adjointness and t-norm / divisibility properties (Remark 4.5), and the six-axiom characterization Theorem 4.6.
- **`Papers.arxiv_2301_02205.DeductiveSystems`** (`Papers/arxiv_2301_02205/DeductiveSystems.lean`): Section 5 — equivalence with Mathlib's `Order.IsPFilter` and `Order.PFilter`, finite filter duality `Order.PFilter S ≃o Sᵒᵈ` with `[x) ⊔ [y) = [x ⊓ y)`, congruence kernel `[⊤]Φ` and `Θ([⊤]Φ) ≤ Φ` (Lemma 5.2), three-way equivalence of deductive systems, filters, and congruences `Order.InfCon S` (Theorem 5.3), implication characterization of `Θ(F)` (Proposition 5.4), and a proper nontrivial deductive system witness on `ModularM (Fin 3)`.
- **`Papers.arxiv_2301_02205.FiniteModels`** (`Papers/arxiv_2301_02205/FiniteModels.lean`): explicit finite meet-semilattice and lattice models of Figures 1–4 (`Fig1`, `Fig2` with `Fig2 ≃o Bool × ModularM (Fin 3)`, `Fig3`, and `Fig4` with lower/upper interval isomorphisms to `ModularM (Fin 3)`) and a computable `Finset` evaluation bridge.
- **`Papers.arxiv_2301_02205.ExamplesNegation`** (`Papers/arxiv_2301_02205/ExamplesNegation.lean`): Section 3 concrete evaluations, complemented sublattice `{0, d, e, 1}` in `Fig2`, and formalization notes counterexamples (Examples 3.2, 3.3, 3.5).
- **`Papers.arxiv_2301_02205.ExamplesImplication`** (`Papers/arxiv_2301_02205/ExamplesImplication.lean`): Section 4 complete implication tables for `Fig1` and `Fig3`, concrete evaluations on `Fig4`, and formalization notes counterexamples (Examples 4.1, 4.2, 4.4, 4.7).

## Canonical Shared Carriers & Prerequisites

- `Mathlib.Order.PFilter` (`Order.PFilter`, `Order.IsPFilter`, `Order.PFilter.principal`)
- `Mathlib.Order.Bounds.Defs` (`IsCofinalFor`)
- `Mathlib.Order.Antichain` (`IsAntichain`)
- `Mathlib.Order.ModularLattice` (`IsModularLattice`)
- `Mathlib.Order.Sublattice` (`Sublattice`)
- `PaperLib.Order.UpperLower.CompactPoset` (`Order.maximalElements`, `Order.maxElements`)
- `PaperLib.Order.OrthomodularPoset.Basic` (`Order.SetStrongLe`, `Order.CofinalEquiv`)
- `PaperLib.Order.Lattice.ModularHeightTwo` (`ModularM`)
- `PaperLib.Order.Semilattice.InfCongruence` (`Order.IsInfCon`, `Order.InfCon`, promoted meet-semilattice congruence carrier and API)
