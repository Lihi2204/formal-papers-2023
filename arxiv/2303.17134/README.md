# Measure Theoretic Laws for Limsup Sets Defined by Rectangles

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dmitry Kleinbock and Baowei Wang, *Measure theoretic laws for limsup sets
defined by rectangles* (`arXiv:2303.17134`).

## Scope

Every definition, lemma, proposition, theorem, and corollary in the compiled source (`main.tex`,
Sections 1–6) is formalized in `namespace Papers.arxiv_2303_17134` under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or `megatheorem` imports.
Two mathematical boundary discrepancies in the source (unbounded target functions in Theorem 2.6 /
Section 4 for $d \ge 2$, and uncapped auxiliary ubiquity radii in Lemma 5.1 / Lemma 6.2 when
coordinate target functions decay at different rates) are documented with machine-checked
counterexamples and adjusted formulations in `## Formalization Notes`.

## Formalization Notes

Source inspected: `main.tex` (`arXiv:2303.17134`, submitted
2023-03-29).

---

### 1. Unbounded Target Functions in Theorem 2.6 and Section 4 ($M_c(\psi)$)

- **Source location**: `main.tex`, Section 2.2, Theorem 2.6 (, lines 410–421), and
  Section 4 (, lines 823–825 and 855–857), `arXiv:2303.17134`.
- **Statement in source**: For integers $b_1, \dots, b_d \ge 2$, $T_i(x) = b_i x \pmod 1$, any
  $x_o \in [0, 1]^d$, and any $d$-tuple $\Psi = (\psi_1, \dots, \psi_d)$ of positive functions
  $\psi_i : \mathbb{N} \to \mathbb{R}_+$, Theorem 2.6 states that the Lebesgue measure of
  $$\mathfrak{S}(\Psi) = \big\{x \in [0, 1]^d : |T_i^n x_i - x_{o,i}| < \psi_i(n) \ \forall\, 1 \le i \le d \text{ i.m. } n \in \mathbb{N}\big\}$$
  is $0$ or $1$ according to whether $\sum_{n=1}^\infty \prod_{i=1}^d \psi_i(n)$ converges or
  diverges; Section 4 (lines 855–857) similarly states that for digit-restricted Cantor sets
  $\mathcal{C}_i$ of dimension $\delta_i = \log \sharp\Lambda_i / \log b_i$,
  $\mu(M_c(\psi)) = 1$ or $0$ according to whether
  $\sum_{n=1}^\infty \prod_{i=1}^d \psi_i(n)^{\delta_i}$ diverges or converges.
- **Note**: Because $T_i^n x_i, x_{o,i} \in [0, 1]$ (and $\|b_i^n x_i - x_{o,i}\| \le 1/2$),
  any coordinate condition $|T_i^n x_i - x_{o,i}| < \psi_i(n)$ with $\psi_i(n) > 1$ is automatically
  satisfied on all of $[0, 1]$ and cannot increase the measure of the coordinate slice beyond $1$.
  When $d \ge 2$ and $\psi_i$ is not bounded above, a rapidly growing factor $\psi_1(n)$ can make
  $\sum_{n=1}^\infty \prod_{i=1}^d \psi_i(n) = \infty$ even while $\sum_{n=1}^\infty \psi_2(n) < \infty$
  forces $\mathfrak{S}(\Psi)$ (and $M_c(\psi)$) to have measure $0$ by Borel–Cantelli. Note also
  that applying Theorem 2.5 directly to $\Psi(n) = (\psi_1(n) b_1^{-n}, \dots, \psi_d(n) b_d^{-n})$
  requires the hypothesis $\Psi(u_n) \le \rho(u_n)$, i.e. $\psi_i(n) \le 1$ eventually.
- **Machine-checked counterexample**: `Papers.arxiv_2303_17134.exists_counterexample_shrinkingTarget_unbounded`
  (`ShrinkingTarget.lean`) takes $d = 2$, $b = (2, 2)$, $x_o = (1/2, 1/2)$,
  $\psi_1(n) = n^2$, and $\psi_2(n) = n^{-3}$ (for $n \ge 1$, indexed as `n + 1`), verifying all
  standing assumptions ($b_i \ge 2$, $x_o \in [0, 1]^2$, $\psi_i(n) > 0$), divergence of
  $\sum_{n \ge 1} \psi_1(n) \psi_2(n) = \sum_{n \ge 1} (n + 1)^{-1} = \infty$, and yet
  $\mathcal{L}(\mathfrak{S}(\Psi)) = 0$ and $\mu(M_c(\psi)) = 0$.
- **Amended statements**: In `ShrinkingTarget.lean`, we prove both:
  1. the unconditional sharp characterization for arbitrary positive $\psi_i$ with each factor
     replaced by $\min(\psi_i(n), 1)$ (`volume_shrinkingTargetSet_eq_zero_iff`,
     `volume_shrinkingTargetSet_eq_one_iff`, `measure_cantorShrinkingTargetSet_eq_zero_iff`,
     `measure_cantorShrinkingTargetSet_eq_one_iff`), together with the unconditional zero-one
     dichotomy (`volume_shrinkingTargetSet_zero_or_one`,
     `measure_cantorShrinkingTargetSet_zero_or_one`); and
  2. the paper's stated divergence criterion whenever $\psi_i$ is uniformly bounded above (in
     particular when $\psi_i \le 1$): `volume_shrinkingTargetSet_eq_one` and
     `measure_cantorShrinkingTargetSet_eq_one`.
  The convergence halves (`volume_shrinkingTargetSet_eq_zero`,
  `measure_cantorShrinkingTargetSet_eq_zero`) hold unconditionally as stated.

---

### 2. Uncapped Auxiliary Ubiquity Radius in Lemma 5.1 and Lemma 6.2

- **Source location**: `main.tex`, Section 5, Equation `\eqref{f7}` and Lemma 5.1 (,
  lines 943–955), and Section 6, Equation `\eqref{f10}`, line 1227, and Lemma 6.2 (,
  lines 1187–1190 and 1226–1285), `arXiv:2303.17134`.
- **Statement in source**: After the WLOG reductions `\eqref{f6}` ($q \prod_{i=1}^d \varphi_i(q) \le 1$)
  and `\eqref{f8}` ($\varphi_i(q) \ge q^{-1 - 1/(2d)}$) in Section 5 — and analogously Lemma 6.1
  (`\eqref{e6}`) and `\eqref{g2}` ($\prod_i \varphi_i(u) \prod_k \Phi_k(u) \le 1$) in Section 6 —
  the paper defines
  $$\widetilde{\rho}_i(u) = \varphi_i(u) \left(\prod_{j=1}^d \varphi_j(u) \cdot \prod_{k=1}^h \Phi_k(u)\right)^{-1/d}$$
  (with $\rho_i(q) = q^{-1} \widetilde{\rho}_i(q)$ in `\eqref{f7}` for $h = 1, \Phi_1(q) = q$, and
  $\rho_i(u) = M \widetilde{\rho}_i(u) / \max_k \Phi_k(u)$ in `\eqref{f10}`), and asserts in
  Lemma 5.1 and Lemma 6.2 that $(\{\mathfrak{R}_\alpha\}, \beta)$
  is a ubiquitous system for rectangles with respect to $\rho$.
- **Note**: When $d \ge 2$ and the coordinate functions $\varphi_i$ decay at
  different rates, the uniform geometric-mean scaling factor can make $\widetilde{\rho}_i(u) > 1$
  for one coordinate while over-shrinking another coordinate:
  1. In Minkowski's theorem for linear forms (`main.tex`, lines 1236–1243), the integer point
     $(\mathbf{q}, \mathbf{p}) \in \mathbb{Z}^{h+d} \smallsetminus \{0\}$ satisfying
     $|A_i \mathbf{q} - p_i| < \widetilde{\rho}_i(u)$ and $|q_k| \le \Phi_k(u)$ can have
     $\mathbf{q} = 0$ with $p_i \ne 0$ whenever some $\widetilde{\rho}_i(u) > 1$
     (`exists_counterexample_minkowski_of_gt_one` in `MinkowskiHyperplanes.lean`).
  2. More fundamentally, even for $h = 1$, $\Phi_1(q) = q$, the resulting function $\rho$ in
     `\eqref{f7}` and `\eqref{f10}` fails rectangular ubiquity: excess radius above $1$ in the first
     coordinate is clipped by the unit cube $[0, 1]$, while the second coordinate radius becomes
     too small for the stage-$n$ union of rectangles to cover a positive proportion of $[0, 1]^2$.
- **Machine-checked counterexample**: `Papers.arxiv_2303_17134.exists_counterexample_uncapped_simApprox_ubiquity`
  (`SimultaneousApprox.lean`) sets $d = 2$ ($h = 1, \Phi_1(q) = q$),
  $\varphi_1(q) = q^{-1/8}$, and $\varphi_2(q) = q^{-5/4}$ ($q \ge 1$). Both functions are positive,
  non-increasing, tend to $0$, and satisfy `\eqref{f6}` ($q \varphi_1(q) \varphi_2(q) = q^{-3/8} \le 1$),
  `\eqref{f8}` ($\varphi_i(q) \ge q^{-5/4} = q^{-1 - 1/(2d)}$), and `\eqref{e6}`
  ($q^3 \varphi_1(q) \varphi_2(q) = q^{13/8} \to \infty$). Yet $\widetilde{\rho}_1(q) = q^{1/16} > 1$
  for all $q \ge 2$, and $\rho_2^{\mathrm{orig}}(q) = q^{-33/16}$, so for every constant $C > 0$
  and every $M > 1$ the stage-$n$ union of $(C \cdot \rho^{\mathrm{orig}}(M^n))$-neighborhoods has
  total measure at most $6 C M^{-n/16} \to 0$, giving a counterexample to `IsRectUbiquitous`.
- **Amended statements**: In `LinearFormsModification.lean`, `LinearFormsUbiquity.lean`, and
  `SimultaneousApprox.lean`, we replace the uniform geometric-mean factor by the capped
  water-filling vector $\widetilde{\rho}_i(u) = \min(s^*(u)\,\varphi_i(u), 1)$ (`waterFillVec`)
  chosen by the intermediate value theorem so that $\varphi_i(u) \le \widetilde{\rho}_i(u) \le 1$
  and $\prod_{i=1}^d \widetilde{\rho}_i(u) = (\prod_{k=1}^h \Phi_k(u))^{-1}$ (`waterFillVec_spec`).
  This preserves the exact product identity used in the divergence series and establishes
  rectangular ubiquity in `isRectUbiquitous_linearForms` (Lemma 6.2 ) and
  `isRectUbiquitous_simApprox` (Lemma 5.1 ), leaving Theorem 2.7
  and Corollary 2.8 completely intact as stated.

## Source & Attribution

- **Title**: *Measure theoretic laws for limsup sets defined by rectangles*
- **Author(s)**: Dmitry Kleinbock, Baowei Wang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2303.17134 (`arXiv:2303.17134v1`); arXiv math.NT (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Section-to-Module Mapping

| Source Section | Mathematical Content | Lean Module(s) |
|:--- |:--- |:--- |
| §1 Introduction | Regular systems (Def. 1.1), ball ubiquity (Def. 1.2 ), BDV ball-ubiquity theorem (Thm. 1.3 ), Khintchine–Groshev theorem (Cor. 1.4), Minkowski simultaneous rational approximation | `Foundations.lean`, `MainTheorem.lean`, `LinearFormsSetup.lean`, `LinearFormsTheorem.lean` |
| §2 The Framework and Main Results | Product metric/measure framework, Ahlfors regularity (Def. 2.1), `κ`-scaling (Def. 2.2 + point/hyperplane examples), `λ`-regularity (Def. 2.3), rectangular ubiquity (Def. 2.4 ), Theorem 2.5, Theorem 2.6, Theorem 2.7, Corollary 2.8, Remark 2.9 (necessity of ubiquity) | `Foundations.lean`, `MainTheorem.lean`, `ShrinkingTarget.lean`, `LinearFormsSetup.lean`, `LinearFormsTheorem.lean`, `SimultaneousApprox.lean` |
| §3 Proof of the Main Result | Chung–Erdős inequality (Lem. 3.1 ), local ball-density lemma (Lem. 3.2 ), `5r`-covering lemma for uniform-in-size aligned rectangles (Lem. 3.3), stagewise limsup inclusion (`\eqref{1}`), Steps 1–4 packing and pair-correlation proof of Theorem 2.5 | `Foundations.lean`, `MainTheoremSteps.lean`, `MainTheoremCore.lean`, `MainTheorem.lean` |
| §4 A Shrinking Target Problem | Base-$b$ digit-restricted Cantor sets $\mathcal{C}_i$, self-similar Cantor measures and $\delta_i$-Ahlfors regularity, Proposition 4.1, Cantor shrinking target zero-one law for $M_c(\psi)$, proof of Theorem 2.6 | `CantorIFS.lean`, `ShrinkingTarget.lean` |
| §5 Simultaneous Diophantine Approximation | WLOG reductions (`\eqref{f6}`, `\eqref{f8}`), Lemma 5.1, Lemma 5.2, proof of Corollary 2.8 | `SimultaneousApprox.lean` |
| §6 Systems of Linear Forms | Minkowski's theorem for linear forms, hyperplane strip volume & counting bounds, Lemma 6.1, water-filled auxiliary radii, Lemma 6.2, proof of Theorem 2.7 | `MinkowskiHyperplanes.lean`, `LinearFormsSetup.lean`, `LinearFormsModification.lean`, `LinearFormsUbiquity.lean`, `LinearFormsTheorem.lean` |
