# The Sum of EP Elements in a Ring with Involution

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Huanyin Chen and Marjan Sheibani Abdolyousefi, *The sum of EP elements in a
ring with involution* (`arXiv:2306.09779v1`).

## Formalization Notes

The notes below record mathematical discrepancies observed during the Lean 4 formalization of Huanyin
Chen and Marjan Sheibani Abdolyousefi, *The sum of EP elements in a ring with involution*,
`arXiv:2306.09779v1` (`main.tex`). All line citations refer strictly
to the compiled TeX source of `arXiv:2306.09779v1`.

### 1. `Theorem 4.3` (`main.tex:541`, proof `main.tex:599, 616–676`)

#### Compiled statement

In `main.tex:520–525`, $M = \begin{pmatrix} A & B \\ C & D \end{pmatrix} \in \mathbb{C}^{(m+n)\times(m+n)}$
with $A \in \mathbb{C}^{m\times m}$, $B \in \mathbb{C}^{m\times n}$, $C \in \mathbb{C}^{n\times m}$,
and $D \in \mathbb{C}^{n\times n}$. `Theorem 4.3` (`main.tex:541`) states:

> Let $A, D$ and $BC$ be EP. If $(BC)^\pi A = 0$, $C(BC)^\pi = 0$, $(CB)^\pi D = 0$,
> $B(CB)^\pi = 0$, $AB = \lambda BD$ and $DC = \lambda CA$ for some $\lambda \in \mathbb{C}^*$,
> then $M$ has core inverse.

#### Discrepancies

1. **Missing `CB` EP assumption when `m ≠ n`**: At `main.tex:599`, the proof invokes that both $BC$
   and $CB$ are EP in order to show $(QQ^\#)^* = QQ^\#$, where $Q = \begin{pmatrix} 0 & B \\ C & 0 \end{pmatrix}$.
   However, the theorem statement only assumes that $BC$ is EP. When $m \neq n$, the hypotheses of
   `Theorem 4.3` do not force $CB$ to be EP (refuted in
   `Papers.arxiv_2306_09779.not_unamended_theorem_4_3_isEP_CB`).
2. **Omitted `(1, 2)` block in $PP^\# Q$ (`main.tex:628–633, 666`)**: For
   $P = \begin{pmatrix} A & 0 \\ 0 & D \end{pmatrix}$ and $Q = \begin{pmatrix} 0 & B \\ C & 0 \end{pmatrix}$,
   the actual matrix product is
   $$PP^\# Q = \begin{pmatrix} AA^\# & 0 \\ 0 & DD^\# \end{pmatrix}
   \begin{pmatrix} 0 & B \\ C & 0 \end{pmatrix} =
   \begin{pmatrix} 0 & AA^\# B \\ DD^\# C & 0 \end{pmatrix}.$$
   In `main.tex:628–633`, the `(1, 2)` block $AA^\# B$ is inaccurately dropped as $0$, leading to
   $PP^\# Q + QQ^\# P = \begin{pmatrix} A & 0 \\ DD^\# C & D \end{pmatrix}$ at `main.tex:666` and
   an invalid invocation of `Lemma 4.1` (`main.tex:671`). When $AA^\# B \neq 0$,
   $$PP^\# Q + QQ^\# P = \begin{pmatrix} A & AA^\# B \\ DD^\# C & D \end{pmatrix}$$
   need not be core invertible, and the conclusion that $M$ is core invertible fails even when all
   of $A, D, BC, CB$ are invertible and $m = n$ (refuted in
   `Papers.arxiv_2306_09779.not_unamended_theorem_4_3` and
   `Papers.arxiv_2306_09779.not_unamended_theorem_4_3_sq`).

#### Compiling `ℂ` counterexamples (`Papers/arxiv_2306_09779/BlockWitnesses.lean`)

- **Failure of `IsEP (C * B)` for `m ≠ n` (`Papers.arxiv_2306_09779.errataCounterexampleRect_spec`, first part; `not_unamended_theorem_4_3_isEP_CB`)**:
  Take $m = 1, n = 2$, $A = 0_1$, $D = 0_2$, $B = \begin{pmatrix} 1 & 0 \end{pmatrix}$,
  $C = \begin{pmatrix} 1 \\ 1 \end{pmatrix}$, and $\lambda = 1$. Then $A, D, BC = (1)$ are EP,
  $(BC)^\pi A = 0$, $C(BC)^\pi = 0$, $(CB)^\pi D = 0$, $B(CB)^\pi = 0$, $AB = BD$, $DC = CA$, yet
  $CB = \begin{pmatrix} 1 & 0 \\ 1 & 0 \end{pmatrix}$ is idempotent and non-Hermitian, so
  $\neg\,\mathrm{IsEP}(CB)$.
- **Failure of `IsCoreInvertible M` for `m = n = 1, λ = -1` (`Papers.arxiv_2306_09779.errataCounterexampleOne_spec`; `not_unamended_theorem_4_3`, `not_unamended_theorem_4_3_sq`)**:
  Take $A = (i)$, $B = (1)$, $C = (1)$, $D = (-i)$, $\lambda = -1$. Every matrix $A, D, BC, CB$ is
  invertible (hence EP with zero spectral idempotent), $AB = (-1)BD$, and $DC = (-1)CA$, yet
  $M = \begin{pmatrix} i & 1 \\ 1 & -i \end{pmatrix} \neq 0$ satisfies $M^2 = 0$, so $M$ is not
  group invertible and hence not core invertible.
- **Failure of `IsCoreInvertible M` for `m = n = 2, λ = 1` (`Papers.arxiv_2306_09779.errataCounterexampleTwo_spec`; `not_unamended_theorem_4_3_sq`)**:
  Take $A = C = D = I_2$, $B = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$, $\lambda = 1$. Again
  $A, D, BC, CB$ are all invertible (hence EP with zero spectral idempotent), $AB = BD$, $DC = CA$,
  yet for $v = (-1, -2, 0, 2)^T$ we have $Mv \neq 0$ while $M^2 v = 0$, so $M$ is not group
  invertible and hence not core invertible.

#### Sharp amended statements (`Papers/arxiv_2306_09779/BlockMatrix.lean`, `BlockWitnesses.lean`)

- `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep`: restores the hypotheses
  `IsEP (C * B)` and
  `IsCoreInvertible (fromBlocks A (A * drazinInverse A * B) (D * drazinInverse D * C) D)`, proved
  in full generality over any `[Field K] [StarRing K]`.
- `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep_of_mul_eq_zero`: companion criterion
  when `A * B = 0` that omits the spectral-idempotent hypotheses `(B * C)^π * A = 0` and
  `(C * B)^π * D = 0`, yielding a non-degenerate `A * B = 0` theorem (inhabited with `A ≠ 0` and
  `D ≠ 0` in `Papers.arxiv_2306_09779.witnessBlockMulZero_spec`).
- **Impossibility of a non-degenerate `A * B = 0` reduction with `(B * C)^π * A = 0` and `(C * B)^π * D = 0` (`Papers.arxiv_2306_09779.theorem_4_3_mul_eq_zero_collapses`)**:
  Adding `A * A^# * B = 0` (equivalently `A * B = 0` since `A` is EP) together with all hypotheses
  of `Theorem 4.3` algebraically forces `A = 0` and `D = 0` (since $\lambda \neq 0$ and
  $AB = \lambda BD$ give $BD = 0$, hence $D = (CB)^\# C(BD) = 0$ from $(CB)^\pi D = 0$, and
  $A^2 = (AB)C(BC)^\# A = 0$ gives $A = A^\# A^2 = 0$), collapsing $M$ to
  $\begin{pmatrix} 0 & B \\ C & 0 \end{pmatrix}$. Thus the `Lemma 4.1` step in `main.tex:671`
  cannot be salvaged by assuming `A * B = 0` together with `(B * C)^π * A = 0` and
  `(C * B)^π * D = 0` without collapsing both diagonal blocks.

### 2. `Corollary 4.4` (`main.tex:679–681`)

#### Compiled statement

`Corollary 4.4` (`main.tex:679–681`) states:

> Let $A, D$ be EP and $BC$ be invertible. If $AB = \lambda BD$ and $DC = \lambda CA$ for some
> $\lambda \in \mathbb{C}^*$, then $M$ has core inverse.

The proof (`main.tex:680–681`) asserts: *"Since $BC$ be invertible, then so is $CB$."*

#### Discrepancies

1. **Rectangular dimension obstruction (`m ≠ n`)**: Since $B \in \mathbb{C}^{m\times n}$ and
   $C \in \mathbb{C}^{n\times m}$ are generally rectangular, invertibility of $BC \in \mathbb{C}^{m\times m}$
   does not imply invertibility of $CB \in \mathbb{C}^{n\times n}$ when $m < n$.
2. **Inherited counterexamples even when `m = n`**: Even when $m = n$ (so invertibility of $BC$
   implies invertibility of $CB$), `Corollary 4.4` inherits the missing core-invertibility hypothesis
   on `fromBlocks A (A * A^# * B) (D * D^# * C) D` from `Theorem 4.3` (refuted in
   `Papers.arxiv_2306_09779.not_unamended_corollary_4_4` and
   `Papers.arxiv_2306_09779.not_unamended_corollary_4_4_sq`).

#### Compiling `ℂ` counterexamples (`Papers/arxiv_2306_09779/BlockWitnesses.lean`)

- **Rectangular non-invertibility of $CB$ and non-core-invertible $M$ (`Papers.arxiv_2306_09779.errataCounterexampleRect_spec`, second part; `not_unamended_corollary_4_4`)**:
  Take $m = 1, n = 2$, $A' = (-i)$, $D' = \mathrm{diag}(i, 0)$,
  $B' = \begin{pmatrix} 1 & 0 \end{pmatrix}$, $C' = \begin{pmatrix} 1 \\ 0 \end{pmatrix}$,
  $\lambda = -1$. Then $A', D'$ are EP, $B' C' = (1)$ is invertible, $A' B' = (-1) B' D'$,
  $D' C' = (-1) C' A'$, yet $C' B' = \mathrm{diag}(1, 0)$ is singular and
  $\begin{pmatrix} A' & B' \\ C' & D' \end{pmatrix}$ has square $0$ and is nonzero, so it is not
  core invertible.
- **Square-block counterexamples (`m = n`; `not_unamended_corollary_4_4_sq`)**:
  `Papers.arxiv_2306_09779.errataCounterexampleOne_spec` (`m = n = 1`, $\lambda = -1$) and
  `Papers.arxiv_2306_09779.errataCounterexampleTwo_spec` (`m = n = 2`, $\lambda = 1$) satisfy
  all hypotheses of `Corollary 4.4` while failing `IsCoreInvertible M`.

#### Sharp amended statements (`Papers/arxiv_2306_09779/BlockMatrix.lean`)

- `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep_of_isUnit`: adds `IsUnit (C * B)`
  and `IsCoreInvertible (fromBlocks A (A * drazinInverse A * B) (D * drazinInverse D * C) D)` for
  arbitrary dimensions $m, n$ over any `[Field K] [StarRing K]`.
- `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep_of_isUnit_sq`: equal-dimension ($m = n$)
  version discharging `IsUnit (C * B)` from `IsUnit (B * C)` via `Matrix.det_mul_comm`, requiring
  only `IsCoreInvertible (fromBlocks A (A * drazinInverse A * B) (D * drazinInverse D * C) D)`.

## Source & Attribution

- **Title**: *The sum of EP elements in a ring with involution* (source license record: *The Sum of EP
  elements in a ring with involution*)
- **Author(s)**: Huanyin Chen, Marjan Sheibani Abdolyousefi (listed as Huanyin Chen and Marjan
  Sheibani in `main.tex`)
- **Copyright**: Copyright © 2023 Huanyin Chen, Marjan Sheibani Abdolyousefi (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2306.09779> (`arXiv:2306.09779v1`, dated 2023-06-16, `math.RA`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legalcode:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and this adaptation are provided as-is without
  warranties of any kind (see Section 5 of CC BY 4.0,
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2306_09779/*.lean`,
  `README.md`) is an AI-generated Lean 4 formalization adapted from the source preprint.
  Mathematical statements and proofs have been translated into Lean 4, with explicit refutations,
  counterexamples, and sharp repaired forms provided for two discrepancies in Section 4
  (`Theorem 4.3` and `Corollary 4.4`, documented in `## Formalization Notes`).
- **Non-Endorsement Notice**: The original authors and copyright holders have not reviewed or
  endorsed this formalization, and no endorsement by or affiliation with them is implied.

## Scope

- **Coverage, refutations, and amended statements**: All 12 formal statements in Sections 1–4 of
  `arXiv:2306.09779v1` are formalized inside `namespace Papers.arxiv_2306_09779` (`Theorem 1.1`,
  `Lemma 2.1`–`Lemma 2.4`, `Theorem 3.1`, `Corollary 3.2`–`3.3`, `Lemma 4.1`–`4.2`, and sharp
  amended forms of `Theorem 4.3` and `Corollary 4.4`, together with explicit universal refutations
  of the unamended Section 4 claims). Five results (`Lemma 2.1`, `Lemma 2.2`, `Corollary 3.3`,
  `Lemma 4.1`, and `Lemma 4.2`) strictly generalize the source hypotheses (e.g., from `ℂ` to
  arbitrary unital `StarRing`s or fields with involution, and dropping `a^* * b = b * a^*`). As
  documented in `## Formalization Notes`, the unamended `Theorem 4.3` and `Corollary 4.4` are false
  as stated over `ℂ`; both are explicitly refuted (`not_unamended_theorem_4_3*`,
  `not_unamended_corollary_4_4*`) and proved in sharp amended forms
  (`isCoreInvertible_fromBlocks_of_ep`, `isCoreInvertible_fromBlocks_of_ep_of_mul_eq_zero`,
  `isCoreInvertible_fromBlocks_of_ep_of_isUnit`, `isCoreInvertible_fromBlocks_of_ep_of_isUnit_sq`).

## Module & Source Correspondence

| Source (`arXiv:2306.09779v1`) | Lean declaration(s) | Module | Notes |
|:--- |:--- |:--- |:--- |
| `Theorem 1.1` (`main.tex:63`) | `StarRing.isCoreInvertible_five_tfae`, `Papers.arxiv_2306_09779.coreInverse_eq_of_five_eqs`, `Papers.arxiv_2306_09779.isCoreInvertible_char_with_unique` | `PaperLib/RingTheory/CoreInverse/EP.lean`, `PeirceLemmas.lean` | Five-way TFAE and witness uniqueness |
| `Lemma 2.1` (`main.tex:104`) | `Papers.arxiv_2306_09779.mul_one_sub_drazinInverse` | `PeirceLemmas.lean` | Drops unused `p^2 = p` assumption |
| `Lemma 2.2` (`main.tex:114`) | `Papers.arxiv_2306_09779.isGroupInvertible_peirce_iff`, `Papers.arxiv_2306_09779.drazinInverse_peirce_eq` | `PeirceLemmas.lean` | Generalized from projection to idempotent |
| `Lemma 2.3` (`main.tex:130`) | `Papers.arxiv_2306_09779.isCoreInvertible_peirce` | `KeyLemmas.lean` | Lower-triangular Peirce core invertibility |
| `Lemma 2.4` (`main.tex:213`) | `Papers.arxiv_2306_09779.isCoreInvertible_add_iff_of_isEP_isCoreInvertible`, `Papers.arxiv_2306_09779.coreInverse_mul_one_add_eq` | `KeyLemmas.lean` | Additive corner equivalence and inverse formula |
| `Theorem 3.1` (`main.tex:338`) | `Papers.arxiv_2306_09779.additive_ep_coreInvertible_iff` | `AdditiveEP.lean` | Necessary and sufficient criterion for `a + b` |
| `Corollary 3.2` (`main.tex:495`) | `Papers.arxiv_2306_09779.isCoreInvertible_add_of_mul_drazinInverse_eq` | `AdditiveEP.lean` | Equal cross-projections `aa^# b = bb^# a` |
| `Corollary 3.3` (`main.tex:502`) | `Papers.arxiv_2306_09779.isCoreInvertible_add_iff_of_commute_ep` | `AdditiveEP.lean` | Drops redundant `a^* b = b a^*` assumption |
| `Lemma 4.1` (`main.tex:527`) | `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_lower` | `BlockMatrix.lean` | Generalized from `ℂ` to arbitrary `[Ring R] [StarRing R]` |
| `Lemma 4.2` (`main.tex:535`) | `Papers.arxiv_2306_09779.isCoreInvertible_add_of_mul_eq_smul_swap` | `BlockMatrix.lean` | Generalized from `ℂ` to arbitrary `[Field K] [StarRing K]` |
| `Theorem 4.3` (`main.tex:541`) | `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep`, `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep_of_mul_eq_zero`, `Papers.arxiv_2306_09779.not_unamended_theorem_4_3*`, `Papers.arxiv_2306_09779.theorem_4_3_mul_eq_zero_collapses` | `BlockMatrix.lean`, `BlockWitnesses.lean` | Refuted as stated; sharp repaired formulation, `A * B = 0` companion, and `ℂ` counterexamples |
| `Corollary 4.4` (`main.tex:679`) | `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep_of_isUnit`, `Papers.arxiv_2306_09779.isCoreInvertible_fromBlocks_of_ep_of_isUnit_sq`, `Papers.arxiv_2306_09779.not_unamended_corollary_4_4*` | `BlockMatrix.lean`, `BlockWitnesses.lean` | Refuted as stated; adjusted formulations and `ℂ` counterexamples |

## Non-Degenerate Witnesses & Counterexamples

- **Additive EP witness (`AdditiveEP.lean`)**: `Papers.arxiv_2306_09779.witnessEPA_add_witnessEPB_spec`
  exhibits noncommuting singular `4 × 4` rational EP matrices `witnessEPA, witnessEPB` with nonzero
  spectral idempotents `a^π ≠ 0`, `b^π ≠ 0`, nonzero off-diagonal spectral products `a^π b ≠ 0`,
  `b^π a ≠ 0`, Drazin-invertible products `a^π b, b^π a`, vanishing mixed products `a^π b^π a = 0`
  and `b^π a^π b = 0`, core-invertible `aa^# b + bb^# a`, and a singular, non-EP, core-invertible
  sum `a + b`.
- **Section 4 positive witnesses (`BlockWitnesses.lean`)**:
  `Papers.arxiv_2306_09779.witnessBlockLower_spec`,
  `Papers.arxiv_2306_09779.witnessScaledEP_spec`,
  `Papers.arxiv_2306_09779.witnessBlockEP_spec` (`4 × 4` singular non-Hermitian EP blocks with
  `(B * C)^π ≠ 0` and `0 ≠ A * A^# * B ≠ B`),
  `Papers.arxiv_2306_09779.witnessBlockUnit_spec`, and
  `Papers.arxiv_2306_09779.witnessBlockMulZero_spec` (`4 × 4` singular non-Hermitian EP `A, D ≠ 0`
  with `A * B = 0`) witness every positive Section 4 theorem, corollary, and companion criterion.
- **Section 4 counterexamples and universal refutations (`BlockWitnesses.lean`)**:
  `Papers.arxiv_2306_09779.errataCounterexampleOne_spec`,
  `Papers.arxiv_2306_09779.errataCounterexampleTwo_spec`,
  `Papers.arxiv_2306_09779.errataCounterexampleRect_spec`,
  `Papers.arxiv_2306_09779.not_unamended_theorem_4_3`,
  `Papers.arxiv_2306_09779.not_unamended_theorem_4_3_sq`,
  `Papers.arxiv_2306_09779.not_unamended_theorem_4_3_isEP_CB`,
  `Papers.arxiv_2306_09779.not_unamended_corollary_4_4`,
  `Papers.arxiv_2306_09779.not_unamended_corollary_4_4_sq`, and
  `Papers.arxiv_2306_09779.theorem_4_3_mul_eq_zero_collapses` establish the falsity of the
  unamended `Theorem 4.3` and `Corollary 4.4` over `ℂ`, the diagonal collapse under `A * B = 0`
  with `(B * C)^π * A = 0` and `(C * B)^π * D = 0`, and the sharpness of the amended hypotheses.

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2306_09779.BlockWitnesses
```
