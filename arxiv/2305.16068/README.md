# Optimal Polynomial Approximants in $H^p$ (`arXiv:2305.16068`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Raymond Centner, Raymond Cheng, and Christopher Felder, *Optimal Polynomial Approximants in $H^p$* (`arXiv:2305.16068`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Target source: Raymond Centner, Raymond Cheng, and Christopher Felder, *Optimal Polynomial Approximants in $H^p$*, `arXiv:2305.16068` (`OPAs_ACT_I_FINAL.tex`).

Items 1–2 below document compiled theorem/proposition statements in Section 4 that fail as stated at $p = 4$ under all standing assumptions, with formal counterexamples and amended statements. Items 3–4 document compiled proof-step and constant-transcription discrepancies in Section 5 Lemmas 5.4 and 5.8; because both lemmas quantify over arbitrarily small $|w|$ (conjectured vacuous in Section 6, `OPAs_ACT_I_FINAL.tex:1292`, and ruled out independently for inner functions and even integers $p > 2$ by Theorems 5.13 and 5.16 without invoking these lemmas), items 3–4 formally refute the faulty intermediate proof steps and prove the exact proof-derived constants.

### 1. Proposition 4.2 (Section 4, `OPAs_ACT_I_FINAL.tex:506-515`)

- **Compiled statement**: For $1 < p < \infty$, $f \in H^p$, and $Q(z) = Q_0 (1 - z / z_0)$ with $z_0 \in \mathbb{D} \setminus \{0\}$, the paper claims
  $$|z_0| \ge \frac{\|Q_0 f\|_p}{\|Q_0 f\|_p + \|Q f - 1\|_p}.$$
- **Note**: The proof relies on the claimed operator-norm estimate $\|D_{z_0}\| \le 1 / (1 - |z_0|)$ (`OPAs_ACT_I_FINAL.tex:501`) for the difference-quotient operator $D_{z_0} g(z) = (g(z) - g(z_0)) / (z - z_0)$ (`OPAs_ACT_I_FINAL.tex:489`). On $H^2$, orthogonality of constant and $z H^2$ components gives $\|g - g(z_0)\|_2 \le \|g\|_2$, so both `L501` and Proposition 4.2 hold verbatim on $H^2$. For $p \ne 2$, subtracting the constant $g(z_0) = -1$ does not contract the $H^p$ norm; applying the triangle inequality $\|Q f\|_p = \|(Q f - 1) + 1\|_p \le \|Q f - 1\|_p + 1$ introduces an extra $+1$ in the denominator.
- **Formal counterexample**: `Papers.arxiv_2305_16068.not_fromdiffquot_four` (`Papers/arxiv-2305.16068/DegreeOne.lean`) proves that at $p = 4$ with $f(z) = 3 - 2 z \in H^4(\mathbb{D})$, $Q_0 = 1 / 100$, and $z_0 = 1 / 100$, the stated inequality fails: $\|Q_0 f\|_4^4 = 241 / 10^8$ and $\|Q f - 1\|_4^4 = 22459902241 / 10^8$, whence $\|Q_0 f\|_4 / (\|Q_0 f\|_4 + \|Q f - 1\|_4) > 1 / 100 = |z_0|$.
- **Formalized exact & amended results**:
  - `Papers.arxiv_2305_16068.norm_root_ge_of_linear_two` proves the verbatim inequality for $p = 2$.
  - `Papers.arxiv_2305_16068.norm_root_ge_of_linear_repaired` proves the sharp general-$p$ inequality ($1 \le p$)
    $$|z_0| \ge \frac{\|Q_0 f\|_p}{\|Q_0 f\|_p + \|Q f - 1\|_p + 1}.$$

### 2. Theorem 4.5, equation (4) (Section 4, `OPAs_ACT_I_FINAL.tex:618`)

- **Compiled statement**: In Theorem 4.5, equation (4) (`OPAs_ACT_I_FINAL.tex:618`) states
  $$a = \frac{B - w A}{2 C - w \overline{D} - \overline{w} D}.$$
- **Note**: The $2 \times 2$ Birkhoff--James orthogonality system (`OPAs_ACT_I_FINAL.tex:635-648`) is
  $$-a w C + a \overline{D} = A, \qquad -a w D + a C = B.$$
  Forming $B - w A$ yields
  $$B - w A = a (C - w D - w \overline{D} + w^2 C).$$
  The denominator $2 C - w \overline{D} - \overline{w} D$ in equation (4) replaces $(1 + w^2) C - w (D + \overline{D})$ with $2 C - w \overline{D} - \overline{w} D$, which differs whenever $w^2 \ne 1$ or $w \notin \mathbb{R}$.
- **Formal counterexample**: `Papers.arxiv_2305_16068.not_formulasforw_four_tex` (`Papers/arxiv-2305.16068/DegreeOneFormulas.lean`) proves that at $p = 4$ for the normalized polynomial $f(z) = (2 + z) / \|2 + z\|_4 \in H^4(\mathbb{D})$ (satisfying $\|f\|_4 = 1$ and $f(0) \ne 0$), $q_{1,4}[f]$ genuinely has degree $1$ ($\exists a, w \in \mathbb{C},\, a \ne 0 \wedge q_{1,4}[f](z) = a(z - w)$), and every such linear representation satisfies $a \ne (B - w A) / (2 C - w \overline{D} - \overline{w} D)$.
- **Formalization**: `Papers.arxiv_2305_16068.opa_one_leading_eq_four_repaired` proves the exact identity
  $$a = \frac{B - w A}{C - w D - w \overline{D} + w^2 C}$$
  whenever the denominator is nonzero.

### 3. Lemma 5.4 proof steps & constants (Section 5, `OPAs_ACT_I_FINAL.tex:743-750, 784-791`)

- **Compiled statement & proof steps**: For $1 < p < \infty$, $p \ne 2$, $f \in H^p$ with $f(0) \ne 0$ (and standing normalization $\|f\|_p = 1$, `L711`), and $Q(z) = q_{1,p}[f](z) = a(z - w)$ with $|w|$ sufficiently small, lines `746-747` state
  $$|w|^p \ge \frac{p K_1}{K_2} |a|^{2-p} \quad (1 < p < 2), \qquad |w|^2 \ge \frac{p K_1}{4 K_2} |a|^{p-2} \quad (2 < p < \infty),$$
  while the proof derives (5.6) (`L784`) and (5.7) (`L785`), $|a w|^2 \ge \frac{K_1}{p K_2} |a|^p$, and asserts at `L791` that dividing (5.7) by $|a|^2$ yields `L747`.
- **Note**:
  1. For $2 < p < \infty$, dividing (5.7) (`L785`) by $|a|^2$ yields $\frac{K_1}{p K_2} |a|^{p-2}$, which is strictly weaker than $\frac{p K_1}{4 K_2} |a|^{p-2}$ for every $p > 2$ (since $4 < p^2$). Moreover, by strict concavity of $u \mapsto (1 + u)^{2/p}$, the bound $(1 + u)^{2/p} - 1 < \frac{2}{p} u$ holds for all $u > 0$, so (5.6) yields the compiled constant $\frac{p K_1}{4 K_2}$ only on the sharp subrange $2 < p < 2\sqrt{2}$ (where $p / 4 < 2 / p$) and cannot yield it for any $p \ge 2\sqrt{2}$ (including $p = 4$).
  2. For $1 < p < 2$, strict concavity of $u \mapsto (1 + u)^{p/2}$ gives $(1 + u)^{p/2} - 1 < \frac{p}{2} u < p u$ for all $u > 0$, so the (5.6) analogue cannot yield the constant $\frac{p K_1}{K_2}$ of `L746`; the proof-derived half-derivative constant is $\frac{p K_1}{4 K_2}$.
- **Formal refutations of the proof steps**:
  - `Papers.arxiv_2305_16068.not_pumpkinpie2_binomial_step_lt_two` (`Papers/arxiv-2305.16068/AsymptoticBounds.lean`) refutes $((1 + K_1 x)^{p/2} - 1) / K_2 \ge (p K_1 / K_2) x$ for every $1 < p < 2$ and $x > 0$.
  - `Papers.arxiv_2305_16068.not_pumpkinpie2_binomial_step_gt_two` proves $K_1 / (p K_2) < p K_1 / (4 K_2)$ for every $2 < p$ (counterexample to `L785 → L791`) and refutes $((1 + K_1 x)^{2/p} - 1) / K_2 \ge (p K_1 / (4 K_2)) x$ for every $p$ with $p^2 \ge 8$ and $x > 0$.
- **Formalized results**:
  - `Papers.arxiv_2305_16068.exists_delta_root_ge_const_mul_leading` proves the exact proof-derived constants $\frac{p K_1}{4 K_2}$ ($1 < p < 2$) and $\frac{K_1}{p K_2}$ ($2 < p < \infty$, matching (5.7) at `L785`).
  - `Papers.arxiv_2305_16068.exists_delta_root_ge_tex_const_of_lt_sqrt_eight` proves the verbatim compiled constant $\frac{p K_1}{4 K_2}$ of `L747` for all $2 < p < 2\sqrt{2}$.

### 4. Lemma 5.8 proof step & constant (Section 5, `OPAs_ACT_I_FINAL.tex:801-807`)

- **Compiled statement**: For $1 < p < 2$, $f \in H^p$ with $\|f\|_p = 1$, $f(0) \ne 0$, $\lambda = q_{0,p}[f]$, and $Q(z) = q_{1,p}[f](z) = a(z - w)$ with $|w|$ small, line `804` states
  $$\frac{4 K_2}{p} |a|^p (1 + |w|)^p \ge K_2 |\lambda|^2,$$
  whereas line `805` ($2 < p < \infty$) has $K_1 |\lambda|^p$ on the right-hand side.
- **Note**: The right-hand side of both regimes arises from the lower Pythagorean inequality (`L828`) applied to $1 = -(\lambda f - 1) + \lambda f$, which carries the lower Pythagorean constant $K_1 = p - 1 < 1$ rather than the upper Pythagorean constant $K_2 = (2^{p-1} - 1)^{-1} > 1$. Substituting $K_2$ for $K_1$ in the lower Pythagorean inequality $1 - \|\lambda f - 1\|_p^2 \ge K_2 |\lambda|^2$ fails for every $1 < p < 2$, already at the normalized constant function $f(z) = 1$ ($\lambda = 1$, $1 - 0 = 1 < K_2$).
- **Formal refutation of the proof step**: `Papers.arxiv_2305_16068.not_ginandtonic2_lower_pythag_step_lt_two` (`Papers/arxiv-2305.16068/AsymptoticBounds.lean`) proves that for every $1 < p < 2$, $K_1 < K_2$ and the normalized Hardy function $f = \mathrm{monomial}\; p\; 0 \in H^p(\mathbb{D})$ ($\|f\|_p = 1$, $f(0) = 1 \ne 0$) violates $K_2 |\lambda|^2 \le 1 - \|1 - \lambda f\|_p^2$.
- **Formalization**: `Papers.arxiv_2305_16068.exists_delta_leading_ge_const_opaZero` proves the exact compiled `L805` inequality for $2 < p < \infty$ and the proof-derived inequality $(4 K_2 / p) |a|^p (1 + |w|)^p \ge K_1 |\lambda|^2$ for $1 < p < 2$.

## Source & Attribution

- **Title**: *Optimal Polynomial Approximants in $H^p$*
- **Author(s)**: Raymond Centner, Raymond Cheng, Christopher Felder
- **Copyright**: Copyright © 2023 Raymond Centner, Raymond Cheng, Christopher Felder (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.16068 (`arXiv:2305.16068v1`); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, and corollary in `OPAs_ACT_I_FINAL.tex` is formalized on the canonical Hardy-space carrier `Complex.DiskHardySpace p` (`PaperLib.Analysis.Complex.DiskSpace.RadialDensity`), together with the two supporting $L^p$ orthogonality and Pythagorean modules added in `PaperLib.Analysis.NormedSpace.{LpOrthogonality,LpQuadraticPythagorean}`. All theorems compile under standard Lean axioms with zero custom axioms, zero megatheorems, and zero `sorry`s.

Four compiled discrepancies are documented in `## Formalization Notes`:
1. Two Section 4 statements that fail as stated at $p = 4$ (Proposition 4.2 and Theorem 4.5 equation (4)), formalized with genuine-carrier counterexamples and sharp amended theorems.
2. Two Section 5 small-root asymptotic lemmas with faulty proof-step / transcribed constants (Lemma 5.4 `L746-747` vs (5.6)/(5.7) `L784-791`, and Lemma 5.8 `L804` using $K_2$ instead of $K_1$ on the right-hand side for $1 < p < 2$), formalized with proof-derived constants (plus the verbatim `L747` constant on the sharp range $2 < p < 2\sqrt{2}$) and formal refutations of the faulty intermediate steps. Neither main theorem (Theorem 5.13, Theorem 5.16) depends on those two lemmas.

## Module Map

| Module | Paper Section | Key Declarations |
| --- | --- | --- |
| `PaperLib.Analysis.NormedSpace.LpOrthogonality` | §2 (Theorem 2.1, Theorem 2.3) | `MeasureTheory.Lp.isBirkhoffOrthogonal_iff_integral_eq_zero`, `norm_add_rpow_le_of_isBirkhoffOrthogonal`, `norm_add_rpow_ge_of_isBirkhoffOrthogonal` |
| `PaperLib.Analysis.NormedSpace.LpQuadraticPythagorean` | §2 (Theorem 2.3) | `MeasureTheory.Lp.norm_add_sq_le_of_isBirkhoffOrthogonal`, `norm_add_sq_ge_of_isBirkhoffOrthogonal`, `norm_add_sq_eq_of_isBirkhoffOrthogonal_two` |
| `Papers.arxiv_2305_16068.Basic` | §2 | `signedRpow`, `lowerPythagExp`, `upperPythagExp`, `norm_add_rpow_ge_lowerPythag`, `norm_add_rpow_le_upperPythag`, `polyToHardy`, `polyMulHardy`, `exists_unique_opa`, `opa` |
| `Papers.arxiv_2305_16068.CentnerBounds` | §2–§3, §5 (Centner Props. 5.1–5.2) | `boundaryLp_polyMulHardy_ae_eq`, `opa_zero_iff_eval_zero`, `norm_eval_rpow_le_div_one_sub_sq`, `norm_root_sq_ge_one_sub_norm_rpow` |
| `Papers.arxiv_2305_16068.DegreeZero` | §3 | `norm_opa_zero_le`, `norm_opa_zero_rpow_sub_one_le`, `norm_opa_zero_rpow_ge`, `norm_opa_zero_rpow_ge_inv_eval_zero` |
| `Papers.arxiv_2305_16068.DegreeOne` | §4 (Propositions 4.1, 4.2) | `exists_opa_eval_eq_zero_iff_exists_linear`, `diffQuotient`, `norm_root_ge_of_linear_two`, `norm_root_ge_of_linear_repaired`, `not_fromdiffquot_four` |
| `Papers.arxiv_2305_16068.DegreeOneBounds` | §4 (Propositions 4.3, 4.4) | `norm_linear_opa_root_bounds`, `norm_linear_opa_root_bounds_of_lt_two`, `norm_linear_opa_root_bounds_of_gt_two`, `norm_leading_opa_one_rpow_sub_one_le` |
| `Papers.arxiv_2305_16068.DegreeOneFormulas` | §4 (Theorem 4.5) | `opaOneIntA`–`opaOneIntD`, `IntegrableOpaOneInt`, `opaOneInt_system`, `opa_one_root_eq_one`–`opa_one_leading_eq_five`, `not_formulasforw_four_tex` |
| `Papers.arxiv_2305_16068.AsymptoticBounds` | §5 (Proposition 5.1, Lemmas 5.2–5.11) | `IsCyclicHardy`, `tendsto_norm_root_of_isCyclic`, `norm_polyMulHardy_linear_ge`, `exists_delta_root_ge_const_mul_leading`, `exists_delta_root_ge_tex_const_of_lt_sqrt_eight`, `exists_delta_leading_ge_const_opaZero`, `norm_eval_zero_le_const_opaZero`, `exists_delta_root_mul_eval_zero_bounds`, `not_pumpkinpie2_binomial_step_lt_two`, `not_pumpkinpie2_binomial_step_gt_two`, `not_ginandtonic2_lower_pythag_step_lt_two` |
| `Papers.arxiv_2305_16068.PhiInterpolation` | §5 (Lemmas 5.22, 5.23) | `opaPhi`, `opaPhiNorm`, `integral_norm_rpow_le_phi`, `poly_ineq_le_const_mul`, `exists_const_mul_ge_of_poly_ineq` |
| `Papers.arxiv_2305_16068.EvenBoundaryVanishing` | §5 (even-exponent boundary orthogonality) | `integral_star_circleChar_mul_pow_eq_zero` |
| `Papers.arxiv_2305_16068.EvenRootBounds` | §5 (Theorem 5.16) | `exists_rho_even_opa_one_root_ge`, `exists_rho_even_nat_opa_one_root_ge`, `exists_rho_four_opa_one_root_ge` |
| `Papers.arxiv_2305_16068.InnerRootBounds` | §5 (Theorem 5.13) | `boundaryLp_ae_eq_innerRadialMap`, `exists_rho_ae_unit_boundary_opa_one_root_ge`, `exists_rho_inner_opa_one_root_ge`, `exists_rho_isInnerElement_opa_one_root_ge`, `blaschkeFactor_half_inner_witness` |
| `Papers.arxiv_2305_16068` | Umbrella export | Re-exports all modules in `Papers/arxiv-2305.16068/` |
