# Automorphisms of Veronese subalgebras of polynomial algebras and free Poisson algebras

## Formalization Notes

### 1. Characteristic divisibility condition `(d : K) ≠ 0` in Theorem 1 and Corollary 1

- **Source location**: `main.tex` (`arXiv:2307.07823v1`), Section 4, Theorem 1, proof of equation (15), and Corollary 1.
- **Note**: Theorem 1 states that over any field $K$ closed with respect to taking all $d$-th roots, every Poisson automorphism of the $d$-th Veronese subalgebra $P_0$ of $P = P\langle x_1, \ldots, x_n \rangle$ ($n > 1$) is induced by a $d$-graded Poisson automorphism of $P$, and Corollary 1 deduces $\mathrm{Aut}\,P_0 \cong \mathrm{Aut}_d P / E$. While the polynomial lifting argument (Corollaries 4 and 5) holds without any characteristic restriction on $K$ (including when $\operatorname{char}(K) = p > 0$ and $p \mid d$), the Poisson-bracket step in the proof of equation (15) in Theorem 1 derives
  $$d^2 \beta(e_i)^{d-1}\beta(e_j)^{d-1}\{\beta(e_i), \beta(e_j)\} = d^2 \beta(e_i)^{d-1}\beta(e_j)^{d-1}\beta(\{e_i, e_j\})$$
  and cancels $d^2$, which requires $\operatorname{char}(K) \nmid d$ (`(d : K) ≠ 0`). When $\operatorname{char}(K) = 2$ and $d = 2$ (for example $K = \overline{\mathbb{F}_2}$, $n = 2$), the conclusion of Theorem 1 (and the surjectivity in Corollary 1) does not hold: let $D_1(u) = u_{\mathrm{odd}}$ be the odd-degree projection on $P = P_0 \oplus P_1$ and $D_2$ be the Poisson derivation of $P$ given by $D_2(x_1) = x_1$, $D_2(x_2) = 0$. In characteristic $2$, $\{u, v\}_{\mathrm{new}} = \{u, v\} + D_1(u) D_2(v) + D_2(u) D_1(v)$ defines a Poisson bracket on $P$ that agrees with $\{u, v\}$ on $P_0 \times P_0$ (since $D_1|_{P_0} = 0$). The induced involutive $K$-algebra automorphism $\beta : P \to P$ fixing $x_1, x_2$ restricts to a Poisson automorphism $\alpha = \beta|_{P_0}$ of $P_0$ satisfying $\alpha(\{x_1, x_2\}) = \{x_1, x_2\} + x_1 x_2$. Any $2$-graded Poisson automorphism $\gamma$ of $P$ inducing $\alpha$ on $P_0$ satisfies $\gamma(x_i)^2 = \gamma(x_i^2) = x_i^2$, hence $\gamma(x_i) = x_i$ in characteristic $2$, forcing $\gamma(\{x_1, x_2\}) = \{\gamma(x_1), \gamma(x_2)\} = \{x_1, x_2\} \neq \alpha(\{x_1, x_2\})$.
- **Lean counterexample**: `Papers.arxiv_2307_07823.exists_not_veronese_poissonAlgEquiv_extension_char_two` in `Papers/arxiv_2307_07823/PoissonVeroneseCharTwo.lean` constructs this counterexample on `K = AlgebraicClosure (ZMod 2)`, `σ = Fin 2`, and `d = 2`.
- **Amended formalization**: `Papers.arxiv_2307_07823.exists_modGraded_poissonAlgEquiv_veronese_extension`, `Papers.arxiv_2307_07823.exists_modGraded_poissonAlgEquiv_veronese_extension_fin`, and `Papers.arxiv_2307_07823.veronesePoissonAlgEquivQuotientEquiv` in `Papers/arxiv_2307_07823/PoissonVeroneseAut.lean` include the exact hypothesis `(hd0 : (d : K) ≠ 0)`.

### 2. Characteristic divisibility condition `(d : K) ≠ 0` in the Section 5 univariate automorphism counterexample

- **Source location**: `main.tex` (`arXiv:2307.07823v1`), Section 5, unnumbered univariate polynomial counterexample ($A = K[x]$, $A_0 = K[x^d]$).
- **Note**: Section 5 notes that for the univariate polynomial algebra $A = K[x]$ and its $d$-th Veronese subalgebra $A_0 = K[x^d]$ ($d \ge 2$), the automorphism $x^d \mapsto x^d + 1$ of $A_0$ cannot be induced by any automorphism of $A$. While this holds whenever $\operatorname{char}(K) \nmid d$ (in particular in characteristic zero), when $\operatorname{char}(K) = p > 0$ and $d = p$, we have $(x + 1)^p = x^p + 1$, so the $K$-algebra automorphism $x \mapsto x + 1$ of $K[x]$ does induce $x^p \mapsto x^p + 1$ on $K[x^p]$.
- **Amended formalization**: `Papers.arxiv_2307_07823.exists_polynomial_veronese_algEquiv_not_extendable` in `Papers/arxiv_2307_07823/PolynomialVeronese.lean` includes the explicit hypothesis `(hd0 : (d : K) ≠ 0)`. By contrast, Corollaries 4 and 5 (for $n \ge 2$) and the other three Section 5 counterexamples hold over any field without requiring `(d : K) ≠ 0`.

## Source & Attribution

- **Title**: *Automorphisms of Veronese subalgebras of polynomial algebras and free Poisson algebras*
- **Author(s)**: Bakhyt Aitzhanova, Leonid Makar-Limanov, Ualbai Umirbaev
- **Copyright**: Copyright © 2023 Bakhyt Aitzhanova, Leonid Makar-Limanov, Ualbai Umirbaev (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.07823 (`arXiv:2307.07823`, formalized from `arXiv:2307.07823v1`); DOI: https://doi.org/10.1142/s0219498825500951; *Journal of Algebra and Its Applications*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers Sections 2–5 of Bakhyt Aitzhanova, Leonid Makar-Limanov, and Ualbai Umirbaev, *Automorphisms of Veronese subalgebras of polynomial algebras and free Poisson algebras* (`arXiv:2307.07823v1`). Every theorem, lemma, corollary, and boundary counterexample in the compiled preprint is formalized completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2307_07823`.

### Standing Hypotheses & Formalization Notes Summary

- **Characteristic zero (`[CharZero K]`) in Section 3**: Section 3 of `arXiv:2307.07823v1` assumes $\operatorname{char}(K) = 0$ (`[CharZero K]` in the derivation extension theorems: Lemmas 2 and 3, and Corollaries 2 and 3).
- **Closedness under `d`-th roots (`∀ c : K, ∃ r : K, r ^ d = c`) and `(d : K) ≠ 0`**:
  - For polynomial algebras (Corollaries 4 and 5), the lifting and quotient theorems hold over any field $K$ closed under taking $d$-th roots (including when $\operatorname{char}(K) = p > 0$ divides $d$), and are formalized without any `(d : K) ≠ 0` assumption.
  - For free Poisson algebras (Theorem 1 and Corollary 1), the proof of equation (15) cancels $d^2$ from $\{e_i^d, e_j^d\}$ and requires `(d : K) ≠ 0` ($\operatorname{char}(K) \nmid d$); over `K = AlgebraicClosure (ZMod 2)` with `n = 2` and `d = 2`, there is an explicit Poisson automorphism of $P_0$ not induced by any $2$-graded Poisson automorphism of $P$ (formalized in `Papers/arxiv_2307_07823/PoissonVeroneseCharTwo.lean` and documented in `## Formalization Notes`). Theorem 1 and Corollary 1 are formalized with the sharp hypothesis `(hd0 : (d : K) ≠ 0)`.
- **Variable count (`n ≥ 2` / `[Nontrivial σ]`) and Veronese degree (`d ≥ 2` / `1 ≤ d`)**: The positive extension and quotient results are proved for arbitrary index types `σ` with `[Nontrivial σ]` (and specialized to `Fin n` with `2 ≤ n` and `2 ≤ d`), while the `n = 1` (`[Unique σ]` / `K[x]`) counterexamples are proved separately (with `(d : K) ≠ 0` for the univariate polynomial automorphism counterexample).

## Module Structure

- **`PaperLib.RingTheory.Poisson.Free`** (`PaperLib/RingTheory/Poisson/Free.lean`):
  Canonical free Poisson algebra `FreePoissonAlgebra R σ := SymmetricAlgebra R (FreeLieAlgebra R σ)`, universal property (`FreePoissonAlgebra.lift`, `FreePoissonAlgebra.poissonAlgHom_ext`), basis-free standard `ℕ`-grading `FreePoissonAlgebra.homogeneousSubmodule`, Veronese Poisson subalgebra `FreePoissonAlgebra.veroneseBracket`, homogeneous Lie basis `FreeLieAlgebra.homogeneousBasis`, and weighted polynomial realization `FreePoissonAlgebra.equivMvPolynomial` and `FreePoissonAlgebra.veroneseEquivMvPolynomial`.
- **`Papers.arxiv_2307_07823.WeightedVeronese`** (`Papers/arxiv_2307_07823/WeightedVeronese.lean`):
  Mod-`d` grading `weightedModSubmodule` and Veronese subalgebra `weightedVeroneseSubalgebra` on weighted polynomial rings `MvPolynomial ι K`; unique extension of derivations from `weightedVeroneseSubalgebra K w d` to `d`-graded derivations (`existsUnique_weightedVeronese_derivation_extension`, `extendWeightedVeroneseDerivation`); Vasconcelos radical-extension ascent of local nilpotency (`exists_iterate_eq_zero_of_pow_mem_integral_subalgebra`, `isLocallyNilpotent_of_weightedVeronese`, `extendWeightedVeroneseDerivation_isLocallyNilpotent`).
- **`Papers.arxiv_2307_07823.FreePoissonField`** (`Papers/arxiv_2307_07823/FreePoissonField.lean`):
  Free Poisson field `FreePoissonField K σ := FractionRing (FreePoissonAlgebra K σ)`, quotient bracket formula (`FreePoissonField.bracket_div`, equation (6)), derivation transport across algebra equivalences (`derivationEquivCongr`), and unique extension of Poisson derivations to `FreePoissonField K σ` (**Lemma 1**, `existsUnique_field_poissonDerivation_extension`).
- **`Papers.arxiv_2307_07823.PoissonDerivations`** (`Papers/arxiv_2307_07823/PoissonDerivations.lean`):
  Mod-`d` grading `FreePoissonAlgebra.modSubmodule` (equation (7)), unique extension of Poisson derivations of `P_0` to `d`-graded Poisson derivations of `P` (**Lemma 2**, `FreePoissonAlgebra.existsUnique_modGraded_poissonDerivation_extension`), preservation of local nilpotency (**Lemma 3**, `FreePoissonAlgebra.existsUnique_locallyNilpotent_modGraded_poissonDerivation_extension`), `n = 1` non-extendability witness (`FreePoissonAlgebra.exists_veronese_poissonDerivation_not_extendable_of_unique`), and explicit `ℚ`-witness on `Fin 2` (`FreePoissonAlgebra.shearDerivationRatFinTwo_veronese_two_witness`).
- **`Papers.arxiv_2307_07823.WeightedVeroneseAut`**, **`WeightedVeroneseRatio`**, **`WeightedVeroneseLift`**, and **`UniformVeroneseAut`**:
  `d`-graded polynomial automorphisms `IsModGradedAlgEquiv`, scalar `d`-th-root-of-unity subgroup `scalarAlgEquivHom`, fraction-field lifting of weighted Veronese automorphisms up to a `(ZMod d)ˣ` degree twist (`exists_weightedVeronese_algEquiv_extension`), triviality of the degree twist in the uniform-weight case (**Corollary 4**, `exists_isModGradedAlgEquiv_veronese_extension`), and quotient group isomorphism (**Corollary 5**, `veroneseAlgEquivQuotientEquiv`) over any field closed under `d`-th roots.
- **`Papers.arxiv_2307_07823.PoissonAutomorphisms`**, **`PoissonVeroneseAut`**, and **`PoissonVeroneseCharTwo`**:
  Poisson automorphism group `poissonVeroneseAutSubgroup` ($\mathrm{Aut}\,P_0$), `d`-graded Poisson automorphism group `modGradedPoissonAlgEquivSubgroup` ($\mathrm{Aut}_d P$), scalar `d`-th-root subgroup `poissonScalarAutHom` ($E$), extension of Poisson automorphisms from `P_0` to `d`-graded Poisson automorphisms of `P` (**Theorem 1**, `exists_modGraded_poissonAlgEquiv_veronese_extension`), quotient isomorphism $\mathrm{Aut}\,P_0 \cong \mathrm{Aut}_d P / E$ (**Corollary 1**, `veronesePoissonAlgEquivQuotientEquiv`), and the characteristic-2 counterexample `exists_not_veronese_poissonAlgEquiv_extension_char_two` when `(d : K) = 0`.
- **`Papers.arxiv_2307_07823.PolynomialVeronese`** (`Papers/arxiv_2307_07823/PolynomialVeronese.lean`):
  Section 5 specializations to `A = K[x_1, ..., x_n]` (**Corollaries 2–5**) and the four boundary counterexamples for univariate `K[x]` (`exists_polynomial_veronese_derivation_not_extendable`, `exists_polynomial_veronese_algEquiv_not_extendable`) and the free associative algebra `K⟨x, y⟩` at `d = 2` (`exists_freeAlgebra_veronese_derivation_not_extendable`, `exists_freeAlgebra_veronese_algEquiv_not_extendable`).
- **`Papers.arxiv_2307_07823`** (`Papers/arxiv_2307_07823.lean`):
  Root umbrella module re-exporting all formalization modules for `arXiv:2307.07823v1`.
