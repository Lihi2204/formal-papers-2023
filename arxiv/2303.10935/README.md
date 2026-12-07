# Exact Quantum Query Complexity of $\text{MOD}_m^n$ and $\text{EXACT}_{k,l}^n$ (`arXiv:2303.10935`)

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Penghui Yao and Zekun Ye, *"On the exact quantum query
complexity of $\text{MOD}_m^n$ and $\text{EXACT}_{k,l}^n$"* (`arXiv:2303.10935v5`).

## Source & Attribution

- **Title**: *On the exact quantum query complexity of $\text{MOD}_m^n$ and $\text{EXACT}_{k,l}^n$*
- **Author(s)**: Penghui Yao, Zekun Ye
- **Copyright**: Copyright © 2023 Penghui Yao, Zekun Ye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.10935 (`arXiv:2303.10935v5`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Conjecture axioms**: None. Open conjectures (Conjectures 2, 3, and 4) are formalized strictly
  as `Prop` definitions, while Conjecture 1 is proved unconditionally.

## Module Structure

### Shared `PaperLib` Foundation (`PaperLib.Computability.QueryComplexity.*`)

- `PaperLib.Computability.QueryComplexity.ExactQuantumQuery`: modular-addition quantum query
  oracle on `ZMod d`, Fourier phase kickback, general POVM query model (`QuantumQueryAlgorithm`,
  `ExactQuantumComputableIn`, `exactQuantumQueryComplexity`), exactness-implies-orthogonality,
  amplitude multilinear degree bounds, and Minsky–Papert root-counting lower bounds.
- `PaperLib.Computability.QueryComplexity.ExactQuantumComposition`: computational-basis readout
  algorithms (`ReadoutAlgorithm`, `ReadoutSpecInMod`, `ReadoutComputableInMod`), query padding,
  subinstance embedding, modulus-divisibility lifting (`modulusLift`), coordinatewise input masking
  at modulus `2`, adaptive sequential composition (`bind`), Deutsch's $1$-query XOR algorithm, and
  the trivial upper bound $Q_E(f) \le n$.
- `PaperLib.Computability.QueryComplexity.SymmetricExactQuery`: symmetric functions,
  `MOD_m^n` / `EXACT_k^n` / `EXACT_{k,l}^n`, majority indices, arithmetic ceiling identity
  $\lceil n(1 - 1/m) \rceil = n - \lfloor n/m \rfloor$, lower bounds for `MOD_m^n`, `EXACT_k^n`,
  and `EXACT_{k,l}^n`, the `AIS13` $1$-query linear-isometry pair-finder and exact algorithm for
  `EXACT_k^n`, and the `AIN17` $3$-query algorithm for `EXACT_{1,4}^5` with majority-index witness.

### Paper Formalization (`Papers.arxiv_2303_10935.*`)

- `Papers.arxiv_2303_10935.Defs`: Section 2 operators ($F_n$, $\hat{O}_x$, $U_a$, $O_{x,a}$),
  phase-kickback formulas (`hatOracle_ket`, `shiftedOracle_ket`), Fourier basis states $|\phi_k\rangle$
  and projective POVM $\{P_j\}$ (`fourierPOVM`), and Conjectures 1–4.
- `Papers.arxiv_2303_10935.Mod`: Section 3 — Algorithm 1 (`algorithm1QQA`,
  `algorithm1_raw_finalState`, `readoutComputableInMod_mod_self` at literal modulus $d = n$
  including Equations `eqSx1` and `eqSx2`), Algorithm 2 (`readoutComputableInMod_mod` at $d = m$),
  Theorem 1 (`theorem_mod`), proof of Conjecture 1 (`conjecture_mod_proved`), Corollary 1 and
  Algorithm 3 (`corollary_lessn`, `corollary_lessn_tight`), and the Conjecture 3/4 evasiveness
  results (`evasive_of_boundary_unique`, `conjecture_con1_of_con2`).
- `Papers.arxiv_2303_10935.ExactKL`: Section 4 — Lemma 1 (`lemma_klzero`), Lemma 2
  (`readoutSpecInMod_exactPair_one`, `lemma_klone`), Theorem 2 (`theorem_kl`, `theorem_kl_zero`,
  `theorem_kl_one`), and the modulus-sharpness witness (`non_computable_xor_single_query_mod_three`).

## Main Formalized Results

| Paper Item | Lean Declaration | Summary |
| --- | --- | --- |
| Def. 1–6, Sec. 2 (`R3.tex:313-434`) | `Defs.fourierPOVM`, `Defs.shiftedOracle_ket`, `Defs.inner_fourierKet` | Fourier/shift operators, phase kickback, and orthonormal Fourier POVM |
| Alg. 1 (`R3.tex:441-480`) | `Mod.algorithm1_raw_finalState`, `Mod.algorithm1QQA_computesExactly`, `Mod.readoutComputableInMod_mod_self` | Exact $(n-1)$-query algorithm for $\text{MOD}_n^n$ at literal modulus $d = n$ |
| Alg. 2 & Thm. 1 (`R3.tex:484-517`) | `Mod.readoutComputableInMod_mod`, `Mod.theorem_mod` | Exact $\lceil n(1 - 1/m) \rceil$-query algorithm for $\text{MOD}_m^n$ at $d = m$ |
| Conj. 1 (`R3.tex:286, 518`) | `Mod.conjecture_mod_proved` | $Q_E(\text{MOD}_m^n) = \lceil n(1 - 1/m) \rceil$ for $1 < m \le n$ |
| Cor. 1 & Alg. 3 (`R3.tex:521-565`) | `Mod.corollary_lessn`, `Mod.corollary_lessn_tight` | $Q_E(f) < n$ when $F(0)=F(k)$ and $F(n-k)=F(n)$; tight at $n - 1$ |
| Conj. 3 & 4 (`R3.tex:571-584`) | `Mod.evasive_of_boundary_unique`, `Mod.conjecture_con1_of_con2` | Uniqueness of $F(0)$ or $F(n)$ forces $Q_E(f)=n$; Conj. 4 implies Conj. 3 |
| Lemma 1 (`R3.tex:605-623`) | `ExactKL.lemma_klzero` | $\text{EXACT}_{0,l}^n$ in $n - 1$ queries for $2 \le l \le n$ |
| Lemma 2 (`R3.tex:624-656`) | `ExactKL.readoutSpecInMod_exactPair_one`, `ExactKL.lemma_klone` | $\text{EXACT}_{1,n-1}^n$ in $n - 2$ queries for $n \ge 4$ (with majority index) |
| Theorem 2 (`R3.tex:659-661`) | `ExactKL.theorem_kl` | $Q_E(\text{EXACT}_{k,l}^n) = \max\{n - k, l\} - 1$ for $k = 0$ and $(k, l) = (1, n - 1)$ |

## Formalization Notes

- **Answer-register modulus in Definition 2 (`R3.tex:318, 331-332`, `arXiv:2303.10935v5`)**: Definition 2
  writes the modular-addition oracle as $O_x |i\rangle |b\rangle = |i\rangle |b + x_i\rangle$ with
  answer register $b \in \mathbb{Z}_n$, and Section 2 (`R3.tex:331-332`) states that recursive calls
  on smaller instances transform into this model with the same query complexity. Throughout the
  paper, however, recursive and composite algorithms (Algorithms 2 and 3, Lemma 1, and Lemma 2)
  invoke sub-instances on smaller lengths ($m$, $k$, $n-k$, $l$, $n-2$) and binary two-bit XOR /
  `AIS13` / `AIN17` subroutines whose modular-addition oracles operate on $\mathbb{Z}_d$ with
  $d \nmid n$. Fixing the answer register literally to $\mathbb{Z}_n$ for a single query would
  prevent these compositions: as proved in
  `Papers.arxiv_2303_10935.non_computable_xor_single_query_mod_three`, even $x_0 \oplus x_1$
  on $3$-bit inputs cannot be computed in $1$ query at fixed modulus $d = 3$ (the Fourier-basis
  orthogonality constraints from $\langle \psi_{000} | \psi_{100} \rangle = 0$ and
  $\langle \psi_{000} | \psi_{010} \rangle = 0$ force non-zero-frequency weight $\ge 4/3 > 1$).
  Following the standard modular-addition model, `QuantumQueryAlgorithm` is parameterized by an
  arbitrary positive modulus $d \ge 1$ and `ExactQuantumComputableIn` quantifies existentially over
  $d \ge 1$. Under this convention: (i) all lower bounds hold uniformly over all $d \ge 1$
  (strictly stronger than fixed $d = n$); (ii) Algorithm 1 is formalized at the exact literal
  modulus $d = n$ (`algorithm1QQA`, `readoutComputableInMod_mod_self`) and Algorithm 2 at $d = m$;
  and (iii) every composite or recursive algorithm flattens into a single flat query algorithm at
  a single modulus via `ReadoutSpecInMod.modulusLift` (e.g., $d = \mathrm{lcm}\{1, \dots, n\}$).
- **Implicit parameter domain $l \le n$ for $\text{EXACT}_{k,l}^n$ (`R3.tex:291, 659`)**:
  In Conjecture 2 (`ConjectureExactKL`, `Defs.lean`) and Theorem 2 (`theorem_kl`, `ExactKL.lean`),
  we include the standing domain hypothesis $l \le n$ (written explicitly as $2 \le l \le n$ in
  Lemma 1 at `R3.tex:606`) alongside $l - k \ge 2$ (`k + 2 ≤ l`). Since the Hamming weight of an
  $n$-bit string satisfies $0 \le |x| \le n$, $\text{EXACT}_{k,l}^n$ is intended for
  $0 \le k < l \le n$; for $l \ge n + 2$, the formula $\max\{n - k, l\} - 1 \ge l - 1 > n$ would
  exceed the trivial upper bound $Q_E(f) \le n$ (for instance, $\text{EXACT}_{0,4}^2 = \text{EXACT}_0^2$
  has $Q_E = 2 \ne \max\{2, 4\} - 1 = 3$).
