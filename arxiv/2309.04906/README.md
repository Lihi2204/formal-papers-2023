# Formalization of `arXiv:2309.04906v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical results in *Stability and Regularity for Double Wall Carbon Nanotubes Modeled as Timoshenko Beams with Thermoelastic Effects and Intermediate Damping* (`arXiv:2309.04906v1`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Stability and Regularity for Double Wall Carbon Nanotubes Modeled as Timoshenko Beams with Thermoelastic Effects and Intermediate Damping*
- **Author(s)**: Fredy M. Sobrado Suárez, Lesly D. Barbosa Sobrado, Gabriel L. Lacerda de Araujo, Filomena B. Rodrigues Mendes
- **Copyright**: Copyright © 2023 Fredy M. Sobrado Suárez, Lesly D. Barbosa Sobrado, Gabriel L. Lacerda de Araujo, Filomena B. Rodrigues Mendes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.04906 (`arXiv:2309.04906v1`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The paper studies two double-walled carbon nanotube (DWCNT) Timoshenko-beam systems on $(0,l)$ coupled with the Fourier heat equation and fractional intermediate dampings of orders $\tau_i \in [0,1]$ (System 1, zero-order thermal-rotation coupling $\beta\psi_t$) and $\beta_i \in [0,1]$ (System 2, strong thermal-rotation coupling $\delta\psi_{xxt}$):

1. **System 1**: well-posedness and contraction $C_0$-semigroup generation (Section 2.1, Theorem 2, Theorem 4), mild and higher regularity (Theorem 3, `DWCNTsFredy.tex:413–418`), and exponential stability (Theorem 9) for $(\tau_1,\tau_2,\tau_3) \in [0,1]^3$.
2. **System 2**: well-posedness and contraction $C_0$-semigroup generation (Section 3.1, equations (92)–(103), Theorem 2), mild and higher regularity (Theorem 3, `DWCNTsFredy.tex:413–418`), exponential stability (Theorem 14) for $(\beta_1,\beta_2,\beta_3) \in [0,1]^3$, analyticity (Theorem 23) for $(\beta_1,\beta_2,\beta_3) \in [1/2,1]^3$, and Gevrey-class regularity of order $s > (1+\phi)/(2\phi)$ (Theorem 26, where $\phi = \min\{\beta_1,\beta_2,\beta_3\}$) for $(\beta_1,\beta_2,\beta_3) \in (0,1)^3$.

All results in this formalization are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s. In particular, Taylor's resolvent criterion for Gevrey-class semigroups (Theorem 25) and the resulting factorial-power derivative estimates (Definition 24) are proved directly from first principles via Hankel contour inversion in the reusable `PaperLib.Analysis.Semigroups` modules:

- `PaperLib.Analysis.Semigroups.GevreyContourExt`
- `PaperLib.Analysis.Semigroups.HankelInversion`
- `PaperLib.Analysis.Semigroups.GevreySmoothness`
- `PaperLib.Analysis.Semigroups.GevreyResolvent`

Four concrete source-text discrepancies (swapped $\rho_3/\rho_4$ norm weights and an extra $\delta$ weight in the System 2 inner product; naive decoupled operator domains and $H^3 \cap H_0^1$ vs. $\mathcal{D}(A^{3/2})$; the false identity $\|A^{-1/2}\psi_x\| = \|\psi\|$; and a $\beta_2$/$\beta_3$ typo in the $A^{1/2}z$ Gevrey estimate `Eq01ParaA12z` at `DWCNTsFredy.tex:1440` together with omitted $\|F\|^2$ terms in `Gevrey001`–`Gevrey003` at `DWCNTsFredy.tex:1446–1458`) are documented in [Formalization Notes](#formalization-notes) and formally disproved on genuine carriers in `ErrataCounterexamples.lean`, with the repaired definitions and proofs establishing all main theorems.

## Module Map (`namespace Papers.arxiv_2309_04906`)

| Module | Contents |
|---|---|
| `DirichletLaplacian.lean` | $L^2(0,l)$, Sobolev spaces $H_0^1(0,l)$ and $H^2(0,l)\cap H_0^1(0,l)$, weak derivative, Poincaré inequality, and the Dirichlet Laplacian $A = -\partial_x^2$. |
| `SineBasis.lean` | Orthonormal Dirichlet sine eigenbasis $e_k(x) = \sqrt{2/l}\sin((k+1)\pi x/l)$ and spectral characterization of $H_0^1$ and $\mathcal{D}(A)$. |
| `DirichletPowers.lean` | Fractional powers $A^\sigma$ ($\sigma \in \mathbb{R}$), embeddings, Lions interpolation (Theorem 16), resolvent splitting `(iλ + A)u = f`, and $\|A^{-1/2}\psi_x\| \le \|\psi\|$. |
| `SemigroupTools.lean` | Complex Lax–Milgram, higher regularity for `C₀`-semigroups, Gearhart–Prüss exponential stability (Theorem 5), and Liu–Zheng analyticity criteria (Theorem 17, Remark 18). |
| `PhaseSpaces.lean` | System 1 parameter bundle `NanotubeSystem1Coeffs` and Hilbert energy phase space `PhaseSpace1` ($\mathcal{H}_1$). |
| `PhaseSpace2.lean` | System 2 parameter bundle `NanotubeSystem2Coeffs` and Hilbert energy phase space `PhaseSpace2` ($\mathcal{H}_2$). |
| `System1WellPosed.lean` | Coupled domain `opB1Domain`, generator `opB1`, dissipativity, $0 \in \rho(\mathbb{B}_1)$, contraction semigroup `semigroup1`, well-posedness, and higher regularity. |
| `System1Stability.lean` | Resolvent estimates (Lemma 7, Lemma 8), imaginary-axis resolvent (Lemma 10), and exponential decay (Theorem 9). |
| `System2WellPosed.lean` | Coupled domain `opB2Domain`, generator `opB2`, dissipativity, $0 \in \rho(\mathbb{B}_2)$, contraction semigroup `semigroup2`, well-posedness, and higher regularity. |
| `System2Stability.lean` | Resolvent estimates (Lemma 12, Lemma 13), imaginary-axis resolvent (Lemma 15), and exponential decay (Theorem 14). |
| `System2AnalyticLemmas.lean` | All-$[0,1]^3$ resolvent reductions (Lemma 19, Lemma 20 (i) and reductions (iv)–(v), Lemma 21, Lemma 22 (i) and reduction (iii)) shared by analyticity and Gevrey regularity. |
| `System2Analytic.lean` | $[1/2,1]^3$ resolvent estimates (Lemma 20, Lemma 22) and analyticity of System 2 (Theorem 23). |
| `System2Gevrey.lean` | Taylor's Gevrey criterion (Definition 24, Theorem 25), velocity splittings, resolvent decay (147), and Gevrey-class regularity (Theorem 26). |
| `ErrataCounterexamples.lean` | Formal counterexamples refuting the four source discrepancies catalogued in [Formalization Notes](#formalization-notes). |

## Paper-to-Lean Correspondence

| Paper Reference (`DWCNTsFredy.tex`) | Lean Declaration (`Papers.arxiv_2309_04906.*`) |
|---|---|
| Section 2, Remark 1 (`DWCNTsFredy.tex:334–339`) | `dirichletLaplacian`, `fracPow`, `fracNegPowCLM`, `fracSubmodule_mono`, `fracSubmodule_half_eq_h1Zero` |
| Theorem 16 (Lions' Interpolation) | `lions_interpolation` |
| Section 2.1 (Theorem 2, Theorem 3 at `DWCNTsFredy.tex:413–418`, Theorem 4) | `tLiuZ`, `zero_mem_resolventSet_opB1`, `semigroup1`, `system1_mild_and_classical_regularity`, `system1_hilleYosida` |
| Theorem 5, Remark 6 | `liuZExponential`, `liuZExponential_bounded`, `eqvExponential` |
| Lemma 7 (System 1) | `lemma3_sys1` |
| Lemma 8 (System 1) | `lemma2_sys1` |
| Lemma 10 (System 1) | `eImaginary_sys1` |
| Theorem 9 (System 1) | `tdExponential_sys1` |
| Section 3.1 (equations (92)–(103), Theorem 2, `DWCNTsFredy.tex:660–766`) | `zero_mem_resolventSet_opB2`, `semigroup2`, `system2_mild_and_classical_regularity` |
| Lemma 12 (System 2) | `lemma32` |
| Lemma 13 (System 2) | `lemma22` |
| Lemma 15 (System 2) | `eImaginary2` |
| Theorem 14 (System 2) | `tdExponential2` |
| Theorem 17, Remark 18 | `liuZAnaliticity`, `liuZAnaliticity_isAnalyticSemigroup`, `obsEquivAnaly` |
| Lemma 19 | `lemma62` |
| Lemma 20 | `lemma52_i`–`lemma52_v`, `lemma52` |
| Lemma 21 | `lemma72` |
| Lemma 22 | `lemma82_i`–`lemma82_iii`, `lemma82` |
| Theorem 23 | `apriori_analytic_sys2`, `analiticidadeS2` |
| Definition 24, Theorem 25 | `IsGevreySemigroupOfOrder`, `norm_iteratedDeriv_complexLinearOperator_le`, `theorem12_tebou` |
| Theorem 26 | `gevrey_resolvent_bound`, `tGevreyC` |

## Formalization Notes

This file records four concrete mathematical discrepancies observed in the compiled source preprint `DWCNTsFredy.tex` (`arXiv:2309.04906v1`). Each discrepancy is repairable without changing any of the paper's main theorems (well-posedness, higher regularity, exponential stability for Systems 1 and 2, analyticity for System 2 when $(\beta_1,\beta_2,\beta_3) \in [1/2,1]^3$, and Gevrey regularity for System 2 when $(\beta_1,\beta_2,\beta_3) \in (0,1)^3$). Every counterexample below is proved under standard Lean axioms in `Papers/arxiv-2309.04906/ErrataCounterexamples.lean`.

---

### 1. Energy Norm Weight Transposition and System 2 Thermal Inner-Product Weight

- **Source locations**: `DWCNTsFredy.tex:389` (equation (53)), `DWCNTsFredy.tex:682` (System 2 inner product), and `DWCNTsFredy.tex:686` (equation (89)).
- **Discrepancy**:
  1. In both equation (53) (`DWCNTsFredy.tex:389`) and equation (89) (`DWCNTsFredy.tex:686`), the displayed norm formulas swap the velocity weights $\rho_3$ and $\rho_4$, writing $\rho_3\|w\|^2 + \rho_4\|s\|^2$ instead of the $\rho_3\|s\|^2 + \rho_4\|w\|^2$ dictated by the PDEs (`DWCNTsFredy.tex:291-294`, `630-633`) and the inner products (`DWCNTsFredy.tex:383`, `680`).
  2. In the System 2 inner product (`DWCNTsFredy.tex:682`), the thermal component carries the extra factor $\delta$, writing $+\rho_5\delta\langle\theta_1,\theta_2\rangle$, whereas the System 2 norm (89) (`DWCNTsFredy.tex:686`) has $+\rho_5\|\theta\|^2$. Under the inner product with $+\rho_5\delta\langle\theta_1,\theta_2\rangle$, the cross-coupling terms between the fourth and ninth equations fail to cancel whenever $\delta \neq 1$, and the generator $\mathbb{B}_2$ ceases to be dissipative.
- **Formal counterexamples**:
  - `Papers.arxiv_2309_04906.paperNormSq1_ne_norm_sq_of_ne` and `Papers.arxiv_2309_04906.paperNormSq1_ne_norm_sq`: for any parameters with $\rho_3 \neq \rho_4$ (e.g., $\rho_3 = 1, \rho_4 = 2$) and the first sine mode placed in the $s$-slot, equation (53) disagrees with the squared norm induced by the System 1 inner product.
  - `Papers.arxiv_2309_04906.paperNormSq2_ne_norm_sq_of_ne` and `Papers.arxiv_2309_04906.paperNormSq2_ne_norm_sq`: analogous disproof for equation (89).
  - `Papers.arxiv_2309_04906.wrong_system2_inner_breaks_dissipativity`: for concrete positive parameters with $\delta = 2, K = 1$ and $U \in \mathcal{D}(\mathbb{B}_2)$ supported on the first sine mode with $v = -10 e_0$ and $\theta = e_0$, the literal `DWCNTsFredy.tex:682` inner product gives $\mathrm{Re}\langle \mathbb{B}_2 U, U\rangle_{\text{L682}} > 0$.
- **Repair**: Use the physically consistent energy weights $\rho_3\|s\|^2 + \rho_4\|w\|^2$ in both phase spaces and $+\rho_5\langle\theta_1,\theta_2\rangle$ in `PhaseSpace2`, restoring exact cancellation and dissipativity (`dissipative_opB1`, `dissipative_opB2`).

---

### 2. Coupled Operator Domains and Thermal Regularity in $\mathcal{D}(\mathbb{B}_1)$ and $\mathcal{D}(\mathbb{B}_2)$

- **Source locations**: `DWCNTsFredy.tex:393-397` (equation (54)) and `DWCNTsFredy.tex:690-694` (equation (90)).
- **Discrepancy**:
  1. Both equation (54) and equation (90) list decoupled $H^2 \cap H_0^1$ regularity on the individual displacement/thermal components alongside $A^{\tau_j}$ or $A^{\beta_j}$ velocity damping (and thermal coupling $\kappa_1\varphi + \gamma_1 A^{\beta_1-1}u$, $b_1\psi - \delta\theta$, $K\theta + \delta v$, etc.). When the damping exponent equals $1$ (e.g., $\tau_1 = 1$ in System 1) or for the Fourier heat coupling $A(K\theta + \delta v)$ in System 2, requiring individual $H^2 \cap H_0^1$ membership forces $u \in H^2 \cap H_0^1$ or $v \in H^2 \cap H_0^1$, which prevents $-\mathbb{B}_1$ and $-\mathbb{B}_2$ from mapping onto data with $f^1, f^3 \in H_0^1 \setminus H^2$ and therefore breaks $0 \in \rho(\mathbb{B}_i)$ / surjectivity.
  2. In equation (54) (`DWCNTsFredy.tex:394`), the thermal regularity is written as $\theta \in H^3(0,l) \cap H_0^1(0,l)$. However, $\mathbb{B}_1 U \in \mathcal{H}_1$ requires the thermal component of $\mathbb{B}_1 U$ (involving $A\theta = -\theta_{xx}$) to lie in $H_0^1(0,l)$, i.e., $\theta \in \mathcal{D}(A^{3/2}) = \{\theta \in H^3 \cap H_0^1 : \theta_{xx}(0) = \theta_{xx}(l) = 0\}$, which is strictly smaller than $H^3 \cap H_0^1$.
- **Formal counterexamples**:
  - `Papers.arxiv_2309_04906.naive_decoupled_domain2_not_surjective`: exhibits $f_3 \in H_0^1(0,1) \setminus (H^2 \cap H_0^1)$ for which no $U \in \mathcal{D}(\mathbb{B}_2)$ with $\theta \in H^2 \cap H_0^1$ satisfies $-\mathbb{B}_2 U = (0,0,f_3,0,0,0,0,0,0)$.
  - `Papers.arxiv_2309_04906.naive_decoupled_domain1_not_surjective`: exhibits $f_1 \in H_0^1(0,1) \setminus (H^2 \cap H_0^1)$ for which, when $\tau_1 = 1$, no $U \in \mathcal{D}(\mathbb{B}_1)$ with $\varphi, u \in H^2 \cap H_0^1$ satisfies $-\mathbb{B}_1 U = (f_1,0,\dots,0)$.
  - `Papers.arxiv_2309_04906.h3_inter_h1Zero_not_h2_laplacian` and `Papers.arxiv_2309_04906.cubicBoundaryL2_not_mem_three_halves`: the smooth function $\theta(x) = x^2(1-x)$ belongs to $C^\infty([0,1]) \cap H_0^1(0,1) \subset H^3(0,1) \cap H_0^1(0,1)$ and to $\mathcal{D}(A)$, yet $A\theta(x) = 6x - 2 \notin H_0^1(0,1)$, so $\theta \notin \mathcal{D}(A^{3/2})$.
- **Repair**: Define `opB1Domain` and `opB2Domain` via the maximal coupled regularity conditions ($\kappa_1\varphi + \gamma_1 A^{\tau_1-1}u \in \mathcal{D}(A)$, etc., and $\theta \in \mathcal{D}(A^{3/2})$ in System 1; $K\theta + \delta v \in \mathcal{D}(A)$ and $b_1\psi - \delta\theta \in \mathcal{D}(A)$ in System 2). On these coupled domains, both operators agree with the formal PDE expressions whenever the individual terms are smooth (`opB1_eq_termwise_of_mem`, `opB2_eq_termwise_of_mem`), are densely defined and dissipative, satisfy $0 \in \rho(\mathbb{B}_i)$ (`zero_mem_resolventSet_opB1`, `zero_mem_resolventSet_opB2`), and generate contraction $C_0$-semigroups.

---

### 3. False Identity $\|A^{-1/2}\psi_x\| = \|\psi\|$

- **Source locations**: `DWCNTsFredy.tex:1315` and `DWCNTsFredy.tex:1364`.
- **Discrepancy**: In the proof of Theorem 26, the paper asserts $\|A^{-1/2}\psi_x\|^2 = \langle -A^{-1/2}\psi_{xx}, A^{-1/2}\psi\rangle = \|\psi\|^2$ (and similarly $\|A^{-1/2}z_x\|^2 = \|z\|^2$). This equality fails because the weak derivative $\partial_x$ does not commute with the Dirichlet Laplacian $A$ (it maps sine modes to cosine modes, which do not satisfy homogeneous Dirichlet boundary conditions).
- **Formal counterexamples**:
  - `Papers.arxiv_2309_04906.norm_fracNegPow_half_weakDeriv_le_half_of_first_mode` and `Papers.arxiv_2309_04906.norm_fracNegPow_half_weakDeriv_lt_of_first_mode`: for any $l > 0$ and the first Dirichlet eigenfunction $\psi(x) = \sqrt{2/l}\sin(\pi x/l)$, one has $\|A^{-1/2}\psi_x\| \le \frac{1}{2}\|\psi\| < \|\psi\|$.
- **Repair**: Only the upper bound $\|A^{-1/2}\psi_x\| \le \|\psi\|$ is needed for the Gevrey resolvent estimates. This bound is true and proved by duality in `Papers.arxiv_2309_04906.norm_fracPow_half_weakDeriv_neg_half_le` (since for every $v \in \mathcal{D}(A^{1/2})$, $|\langle \psi_x, A^{-1/2}v\rangle| = |\langle \psi, (A^{-1/2}v)_x\rangle| \le \|\psi\|\,\|A^{1/2}A^{-1/2}v\| = \|\psi\|\,\|v\|$).

---

### 4. Index Typo ($\beta_2$ vs. $\beta_3$) in `Eq01ParaA12z` (`DWCNTsFredy.tex:1440`) and Missing $\|F\|^2$ Terms in `Gevrey001`–`Gevrey003` (`DWCNTsFredy.tex:1446–1458`)

- **Source locations**: `DWCNTsFredy.tex:1440` (`Eq01ParaA12z`) and `DWCNTsFredy.tex:1446-1458` (`Gevrey001`–`Gevrey003`).
- **Discrepancy**:
  1. The $A^{1/2}z$ Gevrey estimate (`Eq01ParaA12z`, `DWCNTsFredy.tex:1440`) substitutes the $\beta_3$-dependent $w$-estimate (`Eq119AnalyRRT`) into equation (143), but writes the right-hand side with $\beta_2$ instead of $\beta_3$:
     $$|\lambda|\|A^{1/2}z\|^2 \le C_\delta |\lambda|^{\frac{1-3\beta_2}{1+\beta_2}}\Bigl(|\lambda|^{\frac{2\beta_2}{1+\beta_2}}\|F\|\|U\| + \|F\|^2\Bigr).$$
     When $\beta_3 < \beta_2$, the literal inequality with $\beta_2$ fails uniformly as $|\lambda| \to \infty$.
  2. When combining the component bounds into the intermediate summed estimates `Gevrey001` and `Gevrey003` (`DWCNTsFredy.tex:1446, 1454`), the paper drops the $|\lambda|^{-2\phi/(1+\phi)}\|F\|^2$ (or $|\lambda|^{-1}\|F\|^2$) terms before summing and absorbing $\|U\|$.
- **Formal counterexample**:
  - `Papers.arxiv_2309_04906.paper_eq01ParaA12z_false_of_coeffs` and `Papers.arxiv_2309_04906.paper_eq01ParaA12z_false`: for parameters with $(\beta_1,\beta_2,\beta_3) = (1,1,0)$, testing on the single-mode family $U_k = (0,0,0,0,0,0,e_k,i\lambda_k e_k,0)$ with $\lambda_k = \sqrt{\mu_k + 1}$ yields a left-hand side growing as $\mu_k^{3/2}$ while the literal `Eq01ParaA12z` right-hand side grows only as $\mu_k$, refuting the existence of any uniform constant $C > 0$.
- **Repair**: Use $\beta_3$ from `gevrey_w_estimate` together with `lemma82_iii_reduction` to control $|\lambda|^{2\phi/(1+\phi)}\|A^{1/2}z\|^2$, and retain the $|\lambda|^{-1}\|F\|^2$ term through the sum over all ten energy components before applying Young's inequality. This yields the exact resolvent bound (147) (`gevrey_resolvent_bound`) and Gevrey regularity (`tGevreyC`).
