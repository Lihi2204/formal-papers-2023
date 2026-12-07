# Positive Harmonic Functions on Graphs with Nilpotent Group Actions (`arXiv:2305.01354v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Matti Richter, *Positive Harmonic Functions on Graphs with Nilpotent Group Actions* (`arXiv:2305.01354v1`, 2023-05-02), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Formalization Notes

Discrepancies observed between the literal text of Matti Richter, *Positive Harmonic Functions on Graphs with Nilpotent Group Actions* (`arXiv:2305.01354v1`, `main.tex`) and the verified Lean 4 formalization. Items 1–5 are backed by formal counterexample theorems in [`Witnesses.lean`](Papers/arxiv_2305_01354/Witnesses.lean).

### 1. Typographical variable in `Dom(H_{b, c})` (`main.tex` line 138)

- **Location**: Section 1.1, `main.tex` line 138 (`arXiv:2305.01354v1`).
- **Literal statement**: Defines $\mathrm{Dom}(H_{b, c}) \defeq \{ f \in C(X) \mid \sum_{y \in X} b(x, y) |f(x)| < \infty \}$ (omitting also the $\forall x \in X$ quantifier).
- **Note**: Because $|f(x)|$ is independent of the summation variable $y$ and $\sum_{y \in X} b(x, y) < \infty$ holds for every graph, the condition $\sum_{y \in X} b(x, y) |f(x)| < \infty$ holds for *every* function $f : X \to \mathbb{R}$, whereas the definition of $H_{b, c} f(x)$ (line 135) and the subsequent calculations at lines 147 and 506 require $\sum_{y \in X} b(x, y) |f(y)| < \infty$.
- **Lean repair & witness**: `WeightedDigraph.schrodingerDom` in [`Defs.lean`](Papers/arxiv_2305_01354/Defs.lean) uses `∀ x, Summable (fun y ↦ W.b x y * |f y|)`. The theorem `schrodingerDom_typo_counterexample` in [`Witnesses.lean`](Papers/arxiv_2305_01354/Witnesses.lean) constructs `b 0 n = (1 / 2)^(n + 1)` and `f n = 2^(n + 1)` on `ℕ`, where `∑' y, b x y * |f x|` converges everywhere while `f ∉ W.schrodingerDom`.

### 2. Implicit zero-diagonal hypothesis in `Lemma HGinv` (`main.tex` lines 165–190)

- **Location**: Section 1.1, `Lemma HGinv`, `main.tex` lines 165–190 (`arXiv:2305.01354v1`).
- **Literal statement**: Asserts unconditionally that $R$-invariance of $H_{b, c}$ implies $R$-invariance of $(b, c)$ (meaning $b(gx, gy) = b(x, y)$ and $c(gx) = c(x)$ for all $x, y \in X$) and $\deg(gx) = \deg(x)$.
- **Note**: In the converse proof (line 185), the paper writes $b(x, x) = 0 = b(gx, gx)$, which holds only under the additional assumption $\forall x \in X,\, b(x, x) = 0$. Since diagonal weights $b(x, x)$ contribute $b(x, x)(f(x) - f(x)) = 0$ to $H_{b, c} f(x)$, the operator $H_{b, c}$ is insensitive to $b(x, x)$, whereas the paper explicitly allows nonzero diagonal weights (lines 127 and 415). Without vanishing diagonals, $H_{b, c}$ can be $G$-invariant while $b(gx, gx) \ne b(x, x)$ and $\deg(gx) \ne \deg(x)$.
- **Lean repair & witness**: [`Harnack.lean`](Papers/arxiv_2305_01354/Harnack.lean) proves the off-diagonal converse unconditionally (`WeightedDigraph.isGraphInvariant_offDiag_of_isOpInvariant`), the full equivalence under `∀ x, W.b x x = 0` (`WeightedDigraph.isGraphInvariant_iff_isOpInvariant`), and the uniform Harnack inequality unconditionally via `W.offDiag`. The theorem `hgInv_nonzero_diag_counterexample` in [`Witnesses.lean`](Papers/arxiv_2305_01354/Witnesses.lean) gives a two-vertex graph on `Bool` under `Equiv.Perm Bool` where `W.IsOpInvariant ⊤` holds yet `¬ W.IsGraphInvariant ⊤` and `W.deg (swap • false) ≠ W.deg false`.

### 3. Divergence of `∑_{r ∈ R} b(x, ry)` for non-free subgroups in `Definition factorsDef` (`main.tex` line 411)

- **Location**: Section 2.2, `Definition factorsDef`, `main.tex` line 411 (`arXiv:2305.01354v1`).
- **Literal statement**: Defines $b_R(Rx, Ry) := \sum_{r \in R} b(x, ry)$ for a general normal subgroup $R \subseteq G$.
- **Note**: When $R$ does not act freely—specifically, when some vertex $y$ has an infinite stabilizer in $R$ and $b(x, y') > 0$ for some $y' \in Ry$—the $R$-indexed sum repeats the positive term $b(x, y')$ infinitely many times and diverges, contradicting the degree computation at lines 427 and 505 ($\sum_{Ry \in X_R} \sum_{y' \in Ry} b(x, y') = \sum_{y' \in X} b(x, y')$). Notably, the proof of `thm3` applies `factorsDef` to the subgroup $R$ from `lemZd`, which is required to contain all point stabilizers.
- **Lean repair & witness**: `WeightedDigraph.factoredDigraph` in [`Quotient.lean`](Papers/arxiv_2305_01354/Quotient.lean) sums over the $R$-orbit fiber `{y' : X // Quotient.mk (MulAction.orbitRel R X) y' = Ry}`, matching the proofs at lines 427 and 505 and agreeing with `∑' r : R, W.b x ((r : G) • y)` whenever $R$ acts freely (`WeightedDigraph.factoredDigraph_b_mk_eq_tsum_subgroup_of_free`). The theorem `factorsDef_nonfree_sum_counterexample` in [`Witnesses.lean`](Papers/arxiv_2305_01354/Witnesses.lean) exhibits `G = Multiplicative ℤ` acting trivially on `Unit` with `b () () = 1`, where `(W.factoredDigraph ⊤ hW).deg ⟦()⟧ = 1` while `fun r : ⊤ ↦ W.b () ((r : G) • ())` is not summable.

### 4. Strict positivity claim `λ₀ > 0` in `Theorem thm3` (`main.tex` line 630)

- **Location**: Section 3.2, `Theorem thm3`, `main.tex` line 630 (`arXiv:2305.01354v1`).
- **Literal statement**: Asserts that there exists $\lambda_0 > 0$ and $d \in \mathbb{N}_0$ satisfying properties (a)–(d).
- **Note**: For any locally finite connected graph with vanishing potential $c = 0$ and cocompact nilpotent group action, the constant function $1$ is positive, $0$-harmonic, and $G$-multiplicative, while $\lambda_0$ can equal $0$ (for example on $\mathbb{Z}$ with nearest-neighbor unit weights and $c = 0$, where $\Lambda(\alpha) = 2 - (e^\alpha + e^{-\alpha}) \le 0$ has supremum $\lambda_0 = 0$). Shifting the potential to $c = -1$ even yields $\lambda_0 = -1 < 0$. Notice that properties (a)–(d) hold verbatim with the genuine critical value $\lambda_0 \in \mathbb{R}$ without requiring $\lambda_0 > 0$.
- **Lean repair & witness**: `WeightedDigraph.multiplicative_eigenfunction_structure` in [`Eigenfunctions.lean`](Papers/arxiv_2305_01354/Eigenfunctions.lean) states `∃ (l₀ : ℝ) (d : ℕ), ...` without `l₀ > 0`. The theorems `intCycle_lambdaZero_zero` and `intCycle_lambdaZero_neg_one` in [`Witnesses.lean`](Papers/arxiv_2305_01354/Witnesses.lean) verify on `ℤ` with standard translation action that `lambdaZero = 0` for `c = 0` and `lambdaZero = -1` for `c = -1`.

### 5. Missing "positive" qualifier in Remark 3.8 (`main.tex` lines 807–808)

- **Location**: Section 3.2, first remark after `λ₀`, `main.tex` lines 807–808 (`arXiv:2305.01354v1`).
- **Literal statement**: Writes that "$\lambda_0$ is the supremum of all $\lambda \in \mathbb{R}$ for which there exist *any* $\lambda$-harmonic functions, as $\mathcal{M}_\lambda$ is empty if and only if $\mathcal{K}_\lambda$ is empty."
- **Note**: The equivalence $\mathcal{M}_\lambda = \emptyset \iff \mathcal{K}_\lambda = \emptyset \iff \mathcal{H}^+_\lambda = \emptyset$ characterizes the existence of *positive* $\lambda$-harmonic functions ($\mathcal{H}^+_\lambda$), not arbitrary real-valued $\lambda$-harmonic functions ($\mathcal{H}_\lambda$). Sign-changing $\lambda$-harmonic eigenfunctions can exist strictly above $\lambda_0$: on $\mathbb{Z}$ with unit nearest-neighbor weights and $c = 0$ ($\lambda_0 = 0$), the function $f(n) = (-1)^n$ satisfies $H f = 4 f$, even though $\mathcal{H}^+_4 = \emptyset$.
- **Lean repair & witness**: `WeightedDigraph.lambdaZero_eq_sSup_posHarmonic` in [`PerronParam.lean`](Papers/arxiv_2305_01354/PerronParam.lean) proves `W.lambdaZero d x₀ = sSup {l : ℝ | (W.posHarmonicSetLambda l).Nonempty}`. The theorem `intCycle_oscillating_four_harmonic` in [`Witnesses.lean`](Papers/arxiv_2305_01354/Witnesses.lean) establishes on `ℤ` with `c = 0` that `posHarmonicSetLambda 4 = ∅` while `fun n ↦ (-1 : ℝ) ^ n` lies in `(W.subPotential 4).harmonicSet`.

### 6. Implicit connectedness hypothesis in `Lemma supersubharm` (Lemma 3.3, `main.tex` lines 581–590)

- **Location**: Section 3.1, `Lemma supersubharm` (Lemma 3.3), `main.tex` lines 581–590 (`arXiv:2305.01354v1`).
- **Literal statement**: Omits connectedness of `(b, c)` from the lemma statement, while its proof invokes `Corollary harCor1` (Corollary 1.3), which requires connectedness.
- **Note**: Without connectedness, a cocompact graph can admit multiple connected components (for example, two disjoint copies of `ℤ` with no edges between them), allowing distinct normalized positive multiplicative harmonic functions `f₁, f₂` with the same character `γ` to take different values on the component not containing `x₀`.
- **Lean repair**: `WeightedDigraph.eq_and_mem_harmonicSet_of_superharmonic_of_isSubharmonic` in [`ExtremePoints.lean`](Papers/arxiv_2305_01354/ExtremePoints.lean) explicitly includes `hconn : W.IsConnected`.

## Source & Attribution

- **Title**: *Positive Harmonic Functions on Graphs with Nilpotent Group Actions*
- **Author(s)**: Matti Richter
- **Copyright**: Copyright © 2023 Matti Richter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.01354 (`arXiv:2305.01354`, version `arXiv:2305.01354v1`); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes all definitions, lemmas, theorems, corollaries, and remarks in `main.tex` (`arXiv:2305.01354v1`):
  - Section 1 (`Setting`): directed weighted graphs `(b, c)` (allowing asymmetric weights and nonzero diagonals), discrete Schrödinger operators `H_{b, c}`, cocompact group actions, fundamental domains, uniform Harnack inequality (`harnack`, `harCor1`), compactness of `𝒮₁⁺` (`Scomp`), and Choquet concentration on harmonic functions (`harmEx`).
  - Section 2 (`Positive harmonic functions for nilpotent groups`): Margulis' theorem for cocompact nilpotent group actions (`Qcomm`, `lem1`, `lem2`, `thm1`), Choquet integral representation (`CorChoq`), and normal-subgroup quotient graphs `(X_R, b_R, c_R)` (`factorsDef`, `factorsLem` (a)–(h) and commutative diagram).
  - Section 3 (`Structural results for locally finite graphs`): `ℳ = ex 𝒦` via Milman's converse and Stone–Weierstrass/Riesz–Markov (`supersubharm`, `MKlem`, `MKisexK`), Liouville property for zero potential, reduction to free `ℤ^d` actions (`lemZd`), Perron–Frobenius bijection `ρ : ℳ_ℝ ↔ ℝ^d` (`rhobij`), concavity and continuity of `Λ` (`lambdaProp`), homeomorphism `ρ : ℳ_{(-∞, λ₀]} ≃ₜ ℝ^d` (`hhomeo`), convex/frontier geometry of `𝒜_λ` (`Aprop`), and the eigenfunction structure theorem (`thm3`), together with Remarks 3.8 and 3.9.
- **Source Discrepancies**: Six formalization discrepancies between the literal wording in `arXiv:2305.01354v1` and the formalized statements (concerning the `Dom(H)` typo, diagonal terms in `HGinv`, non-free quotient weights in `factorsDef`, the strict positivity claim `λ₀ > 0` in `thm3`, the missing "positive" qualifier in Remark 3.8, and the implicit `hconn : W.IsConnected` hypothesis in `supersubharm`) are documented in `## Formalization Notes` (with formal counterexamples for items 1–5 in [`Witnesses.lean`](Papers/arxiv_2305_01354/Witnesses.lean)).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2305_01354/Defs.lean) | Directed weighted graphs `WeightedDigraph`, `deg`, `IsLocallyFinite`, `IsConnected`, `schrodingerDom`, `schrodingerOp`, harmonic/superharmonic/subharmonic sets |
| [`GroupAction.lean`](Papers/arxiv_2305_01354/GroupAction.lean) | `IsCocompactAction`, `IsFundamentalDomain`, `shiftOp`, multiplicativity and invariance predicates |
| [`Harnack.lean`](Papers/arxiv_2305_01354/Harnack.lean) | `posHarmonicSet`, `posSuperharmonicSet`, `HGinv`, `harnack`, `harCor1`, `Scomp`, `normPosHarmonicClosure`, `normPosHarmonicClosureInv` |
| [`Margulis.lean`](Papers/arxiv_2305_01354/Margulis.lean) | `harmEx`, `quotientCenterPreimage`, `Qcomm`, `lem1`, `lem2`, `thm1` (`margulis_group_action`), `CorChoq` (`choquet_posHarmonic_representation`) |
| [`Quotient.lean`](Papers/arxiv_2305_01354/Quotient.lean) | `FactoredSpace`, `factoredDigraph`, well-definedness, `factorsLem` (a)–(h), induced homeomorphisms on `𝒦` and `ℳ` |
| [`ExtremePoints.lean`](Papers/arxiv_2305_01354/ExtremePoints.lean) | `supersubharm`, `MKlem`, `MKisexK` (`multNormPosHarmonicClosure_eq_extremePoints`), Liouville property, `λ`-parameterized sets |
| [`LatticeReduction.lean`](Papers/arxiv_2305_01354/LatticeReduction.lean) | `multCharacterKer` and quotient reduction `G / R ≅ ℤ^d` (`lemZd`) |
| [`LatticeAction.lean`](Papers/arxiv_2305_01354/LatticeAction.lean) | `latticeInner`, `rhoMap`, `groundStateOp`, `perronMatrix`, irreducibility and `rhobij` (`bijective_rhoMap`) |
| [`PerronParam.lean`](Papers/arxiv_2305_01354/PerronParam.lean) | `charParamSetLambda`, `charParamSetUnion`, `lambdaMap`, `lambdaZero`, Remarks 3.8 and 3.9 |
| [`Eigenfunctions.lean`](Papers/arxiv_2305_01354/Eigenfunctions.lean) | `lambdaProp` (`strictConcaveOn_lambdaMap`, `continuous_lambdaMap`), `hhomeo` (`rhoHomeomorph`), `Aprop`, `thm3` (`multiplicative_eigenfunction_structure`) |
| [`Witnesses.lean`](Papers/arxiv_2305_01354/Witnesses.lean) | Joint non-abelian nilpotent non-Cayley witness on `TauCeti.HeisenbergGroup ℤ × Bool` and five formalization notes counterexamples |

## Shared Mathematical Foundations Used

- **Convex analysis & fixed points (`PaperLib`)**: Choquet's theorem (`PaperLib.Analysis.Convex.ChoquetRepresentation`), Fan–Glicksberg / Schauder–Tychonoff fixed point theorem (`PaperLib.Topology.FixedPoint.FanGlicksberg`), extreme points in the frontier (`PaperLib.Analysis.Convex.CompactFrontier`), reducible Perron–Frobenius root API (`PaperLib.LinearAlgebra.Matrix.PerronReducible`), and Milman's partial converse to the Krein–Milman theorem added in [`MilmanConverse.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Convex/MilmanConverse.lean).
- **Group actions, Heisenberg group & Perron–Frobenius (`TauCeti`)**: quotient group action (`TauCeti.Algebra.GroupAction.OrbitRelQuotient`), irreducible Perron–Frobenius theorem (`TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible`), and integer Heisenberg group (`TauCeti.GroupTheory.SpecificGroups.Heisenberg`).
- **Convex gauge homeomorphism, Riesz–Markov & Stone–Weierstrass (`Mathlib`)**: `exists_homeomorph_image_interior_closure_frontier_eq_unitBall`, `Homeomorph.unitBall`, Riesz–Markov representation, Krein–Milman theorem, and Stone–Weierstrass theorem.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2305_01354'
```
