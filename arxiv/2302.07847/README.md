# Controlled $\ast$-$K$-Operator Frame for $End_\mathcal{A}^\ast(\mathcal{H})$ (`arXiv:2302.07847v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all definitions, examples, propositions, and theorems from Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, and Nadia Assila, *Controlled $\ast$-K-operator frame for $End_\mathcal{A}^\ast(\mathcal{H})$* (`arXiv:2302.07847v1`, `main.tex`).

## Formalization Notes

The notes below record mathematical statement discrepancies and typographical issues identified while formalizing compiled `main.tex` (`arXiv:2302.07847v1`, Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, and Nadia Assila, *Controlled $\ast$-K-operator frame for $End_\mathcal{A}^\ast(\mathcal{H})$*).

### 1. Section 1, Theorem 1.4 (Douglas Factorization Without Closed Range, `main.tex` lines 160–171)

- **Source statement**: For $T \in End_{\mathcal{A}}^*(E, F)$ and $T' \in End_{\mathcal{A}}^*(G, F)$ with $\overline{R(T^*)}$ orthogonally complemented, Theorem 1.4 states that (1) $T'(T')^* \le \lambda T T^*$ for some $\lambda > 0$, (2) $\|(T')^* x\| \le \mu \|T^* x\|$ for some $\mu > 0$, (3) $T' = T D$ for some $D \in End_{\mathcal{A}}^*(G, E)$, and (4) $R(T') \subseteq R(T)$ are all equivalent.
- **Note**: Over a general $C^*$-algebra $\mathcal{A}$, orthogonal complementation of $\overline{R(T^*)}$ makes $(3) \iff (4)$ and $(4) \implies (1) \iff (2)$ hold, but $(1), (2) \implies (4)$ can fail unless $R(T)$ is closed in $F$ (as in Fang–Yu–Yao, *Linear Algebra Appl.* 431 (2009), Theorem 1.1).
- **Formalization**: `CStarModule.AdjointableMap.majorization_iff_norm_adjoint_le`, `norm_adjoint_le_of_range_subset`, `majorization_of_range_subset`, and `exists_factor_of_range_subset_of_isOrthComplemented` formalize the unconditional implications and the $\overline{R(T^*)}$-complemented equivalence, `counterexample_douglas_nonclosed_range` (`Papers/arxiv_2302_07847/ErrataCounterexamples.lean`) exhibits a non-closed-range operator on $\ell^2(\mathbb{N}, \ell^\infty(\mathbb{N}))$ satisfying $(1)$ and $(2)$ with $\overline{R(T^*)} = E$ orthogonally complemented while $(4)$ fails, and `douglas_tfae_of_isClosed_range_paper` (`Papers/arxiv_2302_07847/Defs.lean`) establishes the full four-way equivalence under `IsClosed (Set.range T)`.

### 2. Section 2, Example 2.2 (`main.tex` lines 186–261)

- **Source statement**: Takes $\mathcal{H} = \ell^2(\mathbb{C})$ and $\mathcal{A} = \ell^\infty(\mathbb{N}, \mathbb{C})$ with $\langle \{a_n\}, \{b_n\} \rangle_{\mathcal{A}} = \{a_n \overline{b_n}/n\}_{n \in \mathbb{N}}$, defines $K(\{a_n\}_{n \in \mathbb{N}}) = \{a_{2k+1}\}_{k \in \mathbb{N}}$, and sets $A = \sqrt{\alpha\beta} \{1/\sqrt{k}\}_{k \in \mathbb{N}^*}$.
- **Note**:
  1. Indexing from $n = 0$ divides by $0$ in $a_n \overline{b_n}/n$, and even with $n + 1$ in the denominator, the induced Hilbert $\mathcal{A}$-module norm $\sup_n |a_n|/\sqrt{n+1}$ is strictly weaker than the $\ell^2(\mathbb{C})$ norm $(\sum |a_n|^2)^{1/2}$, so $\ell^2(\mathbb{C})$ is not complete with respect to $\langle \cdot, \cdot \rangle_{\mathcal{A}}$.
  2. The coordinate-shifting map $\{a_n\}_{n \in \mathbb{N}} \mapsto \{a_{2k+1}\}_{k \in \mathbb{N}}$ is not $\mathcal{A}$-module linear (`counterexample_example2_shift_not_module_linear` in `Papers/arxiv_2302_07847/ErrataCounterexamples.lean`), and scaling by $\{1/\sqrt{k}\}$ produces denominator $k(2k+1)$ rather than $(2k+1)^2$.
- **Formalization**: `Papers/arxiv_2302_07847/Examples.lean` realizes the example on the complete Hilbert $\mathcal{A}$-module `L2 ℕ (ℕ →ᵇ ℂ) (ℕ →ᵇ ℂ)` with `repairedExampleOp` and the $\mathcal{A}$-linear odd-coordinate scaling operator `repairedExampleK`, proving tightness (`repairedExample_isTightControlledStarKOperatorFrame`), the Parseval case $\alpha = \beta = 1$ (`repairedExample_isParsevalControlledStarKOperatorFrame`), and failure of the uncontrolled frame lower bound (`repairedExample_not_isControlledStarOperatorFrame`).

### 3. Section 2, Proposition 2.5 (Commutativity of $C$ and $C'$, `main.tex` lines 296–332)

- **Source statement**: Assumes $C, C' \in GL^+(\mathcal{H})$ commute with each $T_i$ and with $K$, and concludes that $\{T_i\}_{i \in I}$ is a $(C, C')$-controlled $\ast$-$K$-operator frame whenever it is a $\ast$-$K$-operator frame.
- **Note**: Line 308 rewrites $\sum_{i \in I} \langle T_i C x, T_i C' x \rangle_{\mathcal{A}} = \sum_{i \in I} \langle T_i (CC')^{1/2} x, T_i (CC')^{1/2} x \rangle_{\mathcal{A}}$, which requires $C$ and $C'$ to commute with each other ($CC' = C'C$) so that $CC' \ge 0$ and $((CC')^{1/2})^2 = CC'$. Without $CC' = C'C$, $\langle C x, C' x \rangle_{\mathcal{A}}$ need not even be self-adjoint (`counterexample_prop3_noncommuting_controls` in `Papers/arxiv_2302_07847/ErrataCounterexamples.lean`).
- **Formalization**: `controlledStarKOperatorFrame_of_starKOperatorFrame` (`Papers/arxiv_2302_07847/FrameProperties.lean`) includes `hCC' : C * C' = C' * C`.

### 4. Section 2, Frame Operator Formula & Theorem 2.7 (Eq. (2.7), `main.tex` lines 342, 366–423)

- **Source statement**:
  1. Line 342 writes $S_{(C,C')} x = T_{(C,C')} T_{(C,C')}^* x = \sum_{i \in I} C' T_i^* T_i C x$.
  2. Theorem 2.7 (Eq. (2.7), line 371) states for best frame bounds $(A, B)$ of $\{T_i\}$ and $(M, N)$ of $\{T_i Q\}$ that $A\|Q^{-1}\|^{-1} \le M \le A\|Q\|$ and $A\|Q^{-1}\|^{-1} \le N \le B\|Q\|$.
- **Note**:
  1. In line 342, the composition order is $T_{(C,C')}^* T_{(C,C')}$ (matching the displayed sum $\sum_{i \in I} C' T_i^* T_i C x$).
  2. In a general $C^*$-algebra $\mathcal{A}$, best frame bounds are well-defined when restricted to positive bounds $A, B \ge 0$. However, the spectral order of a general $C^*$-algebra need not be Dedekind complete: even when $\{T_i\}_{i \in I}$ admits best positive frame bounds $(A, B)$, $\{T_i Q\}_{i \in I}$ need not admit best positive frame bounds $(M, N)$ over $\mathcal{A} = C([0,1], \mathbb{C})$ (`counterexample_thm2_best_bounds_not_guaranteed` in `Papers/arxiv_2302_07847/ErrataCounterexamples.lean`). Line 399 of `main.tex` implicitly assumes $(M, N)$ exist.
  3. Moreover, line 420 (Eq. (2.9)) derives $B \le N\|Q^{-1}\|$, i.e., $B\|Q^{-1}\|^{-1} \le N$; the lower bound $A\|Q^{-1}\|^{-1} \le N$ printed in Eq. (2.7) fails whenever $A > B$ (`counterexample_thm2_lower_bound_of_N` in `Papers/arxiv_2302_07847/ErrataCounterexamples.lean`).
- **Formalization**: `bestPosFrameBounds_comp_right_bounds` (`Papers/arxiv_2302_07847/Transformations.lean`) takes the implicit existence hypothesis `hTQ_best : IsBestPosFrameBounds C C' K (fun i ↦ T i * Q) M_bd N_bd` explicitly over general $C^*$-algebras and proves `‖Q⁻¹‖⁻¹ • A_bd ≤ M_bd ≤ ‖Q‖ • A_bd` and `‖Q⁻¹‖⁻¹ • B_bd ≤ N_bd ≤ ‖Q‖ • B_bd`. In the Hilbert space case $\mathcal{A} = \mathbb{C}$, `bestPosFrameBounds_comp_right_bounds_complex` (`Papers/arxiv_2302_07847/Transformations.lean`) discharges existence of `(M_bd, N_bd)` unconditionally from `hT_best` and establishes the same sharp bounds.

### 5. Section 2, Theorem 2.8 (Nonzero Transferred Bounds & Adjoint Intertwining, `main.tex` lines 425–453)

- **Source statement**: Transfers a $(C, C')$-controlled $\ast$-$K$-operator frame along a $\ast$-homomorphism $\varphi : \mathcal{A} \to \mathcal{B}$ and surjective map $\theta$ satisfying $\langle \theta x, \theta y \rangle_{\mathcal{B}} = \varphi(\langle x, y \rangle_{\mathcal{A}})$ and commuting with $T_i, C, C', K^*$, concluding that $\{T_i\}$ is a $(C, C')$-controlled $\ast$-$K$-operator frame for $(\mathcal{H}, \mathcal{B}, \langle \cdot, \cdot \rangle_{\mathcal{B}})$ with bounds $\varphi(A), \varphi(B)$ and $\langle S_{\mathcal{B}} \theta x, \theta y \rangle_{\mathcal{B}} = \varphi(\langle S_{\mathcal{A}} x, y \rangle_{\mathcal{A}})$.
- **Note**:
  1. Definition 2.1 requires frame bounds to be strictly nonzero, which fails if $\varphi(A) = 0$ or $\varphi(B) = 0$ even when $\theta$ is bijective and all operators intertwine (`counterexample_thm3_zero_homomorphism` in `Papers/arxiv_2302_07847/ErrataCounterexamples.lean` takes $\mathcal{A} = \mathbb{C} \times \mathbb{C}$, $\mathcal{B} = \mathbb{C}$, $\varphi(z_1, z_2) = z_1$, $\theta = \mathrm{id}$, and $A = (0, 1)$).
  2. Viewing $T_i, C, C', K$ as $\mathcal{B}$-adjointable operators on $(\mathcal{H}, \mathcal{B}, \langle \cdot, \cdot \rangle_{\mathcal{B}})$ requires $\theta$ to also intertwine their $\mathcal{A}$-adjoints $T_i^*$ and $K$.
- **Formalization**: `controlledStarKOperatorFrame_transfer` and `controlledFrameOp_transfer` (`Papers/arxiv_2302_07847/Transformations.lean`) assume `φ A_bd ≠ 0`, `φ B_bd ≠ 0`, and $\theta$-commutation with $T_i, T_i^*, C, C', K, K^*$.

### 6. Section 3, Theorem 3.2 (Zero Divisors in $\mathcal{A}$, `main.tex` lines 470–485)

- **Source statement**: Assumes $K \in End_{\mathcal{A}}^*(\mathcal{H})$ has dense range, $U \in End_{\mathcal{A}}^*(\mathcal{H})$ has closed range and commutes with $C, C'$, and $\{T_i U\}$, $\{T_i U^*\}$ are $(C, C')$-controlled $\ast$-$K$-operator frames, and concludes that $U$ is invertible.
- **Note**: Line 479 infers $\langle K^* x, K^* x \rangle_{\mathcal{A}} = 0$ from $A_1 \langle K^* x, K^* x \rangle_{\mathcal{A}} A_1^* \le 0$ and $A_1 \ne 0$. Over a $C^*$-algebra with zero divisors such as $\mathcal{A} = \mathbb{C} \times \mathbb{C}$, $A_1 = (1, 0) \ne 0$ annihilates $(0, 1) > 0$, allowing non-invertible closed-range $U$ (`counterexample_thm4_zero_divisors` in `Papers/arxiv_2302_07847/ErrataCounterexamples.lean`).
- **Formalization**: `Papers/arxiv_2302_07847/RangeAndInvertibility.lean` proves the sharp general result under trivial positive-conjugation kernel `∀ y ≥ 0, A_k * y * star A_k = 0 → y = 0` (`isUnit_of_controlledStarKOperatorFrame_mul_left_right`), the invertible-bounds corollary (`isUnit_of_controlledStarKOperatorFrame_mul_left_right_of_isUnit`), and the unconditional Hilbert-space case $\mathcal{A} = \mathbb{C}$ (`isUnit_of_controlledStarKOperatorFrame_mul_left_right_complex`).

## Source & Attribution

- **Title**: *Controlled $\ast$-K-operator frame for $End_\mathcal{A}^\ast (\mathcal{H})$*
- **Author(s)**: Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, Nadia Assila
- **Copyright**: Copyright © 2023 Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, and Nadia Assila (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.07847 (`arXiv:2302.07847v1`); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Every definition, example, proposition, and theorem in compiled `main.tex` is formalized on complete Hilbert $C^*$-modules `CStarModule A H` over unital $C^*$-algebras `A` and adjointable operator algebras `CStarModule.AdjointableEnd A H`.
- **Statement discrepancies repaired**: Six statements in `arXiv:2302.07847v1` omit hypotheses required over general $C^*$-algebras or contain typographical bound errors (Section 1 Theorem 1.4, Section 2 Example 2.2, Section 2 Proposition 2.5, Section 2 Theorem 2.7 / Eq. (2.7), Section 2 Theorem 2.8, and Section 3 Theorem 3.2). Each is formalized in its sharp amended form together with compiling counterexamples in `Papers/arxiv_2302_07847/ErrataCounterexamples.lean`; see `## Formalization Notes` for details.

## Section-to-Module Mapping

| Source Section & Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1, $GL^+(\mathcal{H})$ | `Papers/arxiv_2302_07847/Defs.lean` | `IsPosInvertible`, `ofPosCLM`, `isPosInvertible_clm_iff` |
| Section 1, Lemma 1.2 (Arambašić) | `Papers/arxiv_2302_07847/Defs.lean` | `arambasic_surjective_tfae_three` |
| Section 1, Lemma 1.3 (Paschke) | `Papers/arxiv_2302_07847/Defs.lean` | `paschke_inner_map_self_le` |
| Section 1, Theorem 1.4 (Douglas, repaired) | `Papers/arxiv_2302_07847/Defs.lean` | `douglas_tfae_of_isClosed_range_paper` |
| Section 2, Definition 2.1 (Eq. (2.1)) | `Papers/arxiv_2302_07847/Defs.lean` | `IsControlledStarKOperatorFrameWith`, `IsControlledStarKOperatorFrame`, `IsTightControlledStarKOperatorFrame`, `IsParsevalControlledStarKOperatorFrame` |
| Section 2, Example 2.2 (repaired) | `Papers/arxiv_2302_07847/Examples.lean` | `repairedExampleOp`, `repairedExampleK`, `repairedExample_isTightControlledStarKOperatorFrame`, `repairedExample_isParsevalControlledStarKOperatorFrame`, `repairedExample_not_isControlledStarOperatorFrame` |
| Section 2, Proposition 2.3 | `Papers/arxiv_2302_07847/FrameProperties.lean` | `controlledStarKOperatorFrame_of_controlledStarOperatorFrame` |
| Section 2, Proposition 2.4 | `Papers/arxiv_2302_07847/FrameProperties.lean` | `controlledStarOperatorFrame_of_surjective` |
| Section 2, Proposition 2.5 (repaired) | `Papers/arxiv_2302_07847/FrameProperties.lean` | `controlledStarKOperatorFrame_of_starKOperatorFrame` |
| Section 2, $T_{(C,C')}$, $T_{(C,C')}^*$, $S_{(C,C')}$ | `Papers/arxiv_2302_07847/FrameOperators.lean` | `controlledAnalysisOp`, `controlledSynthesisOp`, `controlledFrameOp`, `controlledFrameOp_nonneg`, `controlledFrameOp_isSelfAdjoint`, `hasSum_controlledFrameOp` |
| Section 2, Theorem 2.6 (generalized) | `Papers/arxiv_2302_07847/Transformations.lean` | `controlledStarKOperatorFrame_comp_right`, `controlledFrameOp_comp_right` |
| Section 2, Theorem 2.7 (Eq. (2.7), repaired) | `Papers/arxiv_2302_07847/Transformations.lean` | `controlledStarKOperatorFrame_comp_right_of_isUnit`, `bestPosFrameBounds_comp_right_bounds`, `bestPosFrameBounds_comp_right_bounds_complex` |
| Section 2, Theorem 2.8 (repaired) | `Papers/arxiv_2302_07847/Transformations.lean` | `liftAdjointableToSecond`, `controlledStarKOperatorFrame_transfer`, `controlledFrameOp_transfer` |
| Section 3, Proposition 3.1 | `Papers/arxiv_2302_07847/RangeAndInvertibility.lean` | `controlledStarKOperatorFrame_of_range_subset` |
| Section 3, Theorem 3.2 (repaired) | `Papers/arxiv_2302_07847/RangeAndInvertibility.lean` | `isUnit_of_controlledStarKOperatorFrame_mul_left_right`, `isUnit_of_controlledStarKOperatorFrame_mul_left_right_of_isUnit`, `isUnit_of_controlledStarKOperatorFrame_mul_left_right_complex` |
| Noncommutative intended-domain witnesses | `Papers/arxiv_2302_07847/Witnesses.lean` | `noncommutative_controlledFrame_joint_witness`, `noncommutative_transfer_joint_witness` |
| Counterexamples for source discrepancies | `Papers/arxiv_2302_07847/ErrataCounterexamples.lean` | `counterexample_douglas_nonclosed_range`, `counterexample_example2_shift_not_module_linear`, `counterexample_thm2_lower_bound_of_N`, `counterexample_thm2_best_bounds_not_guaranteed`, `counterexample_thm3_zero_homomorphism`, `counterexample_prop3_noncommuting_controls`, `counterexample_thm4_zero_divisors` |
