# Self-Dual Maxwell Fields from Clifford Analysis (`arXiv:2308.01736`)

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Calum Robson's paper *"Self-Dual Maxwell Fields from Clifford Analysis"*.

## Formalization Notes

All entries below refer to the compiled LaTeX source `CliffordMaxwell.tex` (`arXiv:2308.01736`, *Self-Dual Maxwell Fields from Clifford Analysis* by Calum Robson). Each discrepancy is accompanied by a verified Lean 4 counterexample on canonical Clifford algebra carriers in `namespace Papers.arxiv_2308_01736` and the corresponding amended identity or theorem.

---

### 1. Section 1.1 (lines 199–200): 1-Vector Dot and Wedge Product Formulas

- **Source location**: `CliffordMaxwell.tex`, Section 1.1, Eq. (1.2) (lines 199–200):
  $$a \cdot b = ab - ba, \qquad a \wedge b = ab - ba.$$
- **Note**: Both formulas print $ab - ba$ without the factor $\tfrac{1}{2}$, and the inner product uses a minus sign rather than a plus sign. For 1-vectors $a, b$ in a Clifford algebra, $a \cdot b = \tfrac{1}{2}(ab + ba)$ and $a \wedge b = \tfrac{1}{2}(ab - ba)$, so that $ab = a \cdot b + a \wedge b$.
- **Lean counterexamples**:
  - `counterexample_sec1_vecDot_ne_commutator` (`CliffordAnalysis.lean`): in $C\ell(3, 1)$, $e_0 \cdot e_0 = 1 \neq 0 = e_0 e_0 - e_0 e_0$.
  - `counterexample_sec1_vecWedge_ne_commutator` (`CliffordAnalysis.lean`): in $C\ell(3, 1)$, $e_0 \wedge e_1 = e_0 e_1 \neq 2 e_0 e_1 = e_0 e_1 - e_1 e_0$.
- **Amended statements**: `vecDot_ι_eq_half_anticommutator` and `vecWedge_ι_eq_half_commutator` in `Defs.lean`.

---

### 2. Section 1.1 (lines 208–209): Duality Exchange Between Inner and Outer Products

- **Source location**: `CliffordMaxwell.tex`, Section 1.1, Eq. (1.4) (lines 208–209):
  $$A \wedge B I^{-1} = (A \wedge B) I^{-1}, \qquad A \cdot B I^{-1} = (A \cdot B) I^{-1}.$$
- **Note**: Right multiplication by the inverse pseudoscalar $I^{-1}$ maps grade $k$ to complementary grade $n - k$, thereby exchanging grade-lowering inner products with grade-raising outer products rather than preserving each operation. For a 1-vector $a$ and any multivector $B$, $a \cdot (B I^{-1}) = (a \wedge B) I^{-1}$ and $a \wedge (B I^{-1}) = (a \cdot B) I^{-1}$.
- **Lean counterexamples**:
  - `counterexample_sec1_duality_wedge_noswap` (`CliffordAnalysis.lean`): in $C\ell(3, 1)$, $e_0 \wedge (1 I^{-1}) = 0 \neq e_0 I^{-1} = (e_0 \wedge 1) I^{-1}$.
  - `counterexample_sec1_duality_dot_noswap` (`CliffordAnalysis.lean`): in $C\ell(3, 1)$, $e_0 \cdot (e_0 I^{-1}) = 0 \neq I^{-1} = (e_0 \cdot e_0) I^{-1}$.
- **Amended statements**: `vecDot_cliffordDual` and `vecWedge_cliffordDual` in `Defs.lean`.

---

### 3. Section 1.1 (line 213): Sign in the 3D Cross-Product Duality Relation

- **Source location**: `CliffordMaxwell.tex`, Section 1.1, Eq. (1.5) (line 213):
  $$a \wedge b = (a \times b) I^{-1}.$$
- **Note**: In $C\ell(3, 0)$ with $I = e_0 e_1 e_2$, the pseudoscalar satisfies $I^2 = -1$, hence $I^{-1} = -I$. Consequently $(a \times b) I^{-1} = -(a \times b) I = -(a \wedge b)$, whereas the positive-orientation identity is $a \wedge b = (a \times b) I$.
- **Lean counterexample**: `counterexample_sec1_crossProduct_realDual` (`CliffordAnalysis.lean`): for $e_0, e_1 \in \mathbb{R}^3$, $e_0 \wedge e_1 = e_0 e_1 \neq -e_0 e_1 = (e_0 \times e_1) I^{-1}$.
- **Formalized statement**: `vecWedge_three_zero_eq_crossProduct_mul_pseudoscalar` and `vecWedge_three_zero_eq_neg_realDual_crossProduct` in `CliffordAnalysis.lean`.

---

### 4. Section 1.2 (line 239): Sign in the `Cℓ(2)` Cauchy–Riemann Equations

- **Source location**: `CliffordMaxwell.tex`, Section 1.2, Eq. (1.10) (line 239):
  $$u_x = v_y; \quad u_y = v_x.$$
- **Note**: Expanding $\boldsymbol{\partial}(u + I v) = e_1(u_x - v_y) + e_2(u_y + v_x) = 0$ in $C\ell(2)$ (line 235) yields $u_x = v_y$ and $u_y = -v_x$; the second equation on line 239 omits the minus sign.
- **Lean counterexample**: `counterexample_sec1_cauchy_riemann_sign` (`CliffordAnalysis.lean`): $u(x, y) = y$, $v(x, y) = x$ satisfies $u_x = v_y$ and $u_y = v_x$, yet $\boldsymbol{\partial}(u + I v) = 2 e_2 \neq 0$.
- **Formalized statement**: `isMonogenic_spinTwoField_iff` in `CliffordAnalysis.lean`.

---

### 5. Section 1.2, Theorem 1.1 (line 244): Hodge Harmonicity vs Wave Harmonicity

- **Source location**: `CliffordMaxwell.tex`, Section 1.2, Theorem 1.1 (line 244):
  > *"$\mathrm{Mon}_p(\mathcal{M})$, the vector space of monogenic functions of degree $p$ over a space $\mathcal{M}$, is identical to $\mathrm{Har}_p(\mathcal{M})$, the vector space of harmonic forms of degree $p$."*
- **Note**: Directly above Theorem 1.1 (line 242), "harmonic" is defined via the d'Alembertian/Laplacian condition $\boldsymbol{\partial}^2 \mathbf{z} = 0$. On $k$-blades, $\boldsymbol{\partial} f = 0$ is equivalent to **Hodge harmonicity** ($\boldsymbol{\partial} \cdot f = 0$ and $\boldsymbol{\partial} \wedge f = 0$), which implies $\boldsymbol{\partial}^2 f = 0$, whereas $\boldsymbol{\partial}^2 f = 0$ alone does not imply $\boldsymbol{\partial} f = 0$.
- **Lean counterexample**: `counterexample_thm1_1_waveHarmonic_not_monogenic` (`CliffordAnalysis.lean`): in any signature $(p, q)$ with $p + q > 0$ and any basis blade $B = e_s$, the linear field $z(x) = x_0 B$ satisfies $\boldsymbol{\partial}^2 z = 0$ identically, yet $\boldsymbol{\partial} z(0) = e^0 B \neq 0$.
- **Amended statements**: `isMonogenicOfGrade_iff_isHodgeHarmonicOfGrade` and `isWaveHarmonicOfGrade_of_isMonogenicOfGrade` in `CliffordAnalysis.lean`.

---

### 6. Section 1.3 (line 261): 3D Geometric Algebra Curl Equation

- **Source location**: `CliffordMaxwell.tex`, Section 1.3, Eq. (1.12) (line 261):
  $$\boldsymbol{\nabla} \times \mathbf{B} = \frac{\partial}{\partial t}(I \mathbf{E}).$$
- **Note**: In $C\ell(3, 0)$, $\boldsymbol{\nabla} \times \mathbf{B}$ is a grade-1 vector whereas $\partial_t(I \mathbf{E})$ is a grade-2 bivector. Using $\boldsymbol{\nabla} \wedge \mathbf{B} = I(\boldsymbol{\nabla} \times \mathbf{B})$, the Geometric Algebra form of Ampère's law is $\boldsymbol{\nabla} \wedge \mathbf{B} = \frac{\partial}{\partial t}(I \mathbf{E})$.
- **Lean counterexample**: `counterexample_sec1_vecDerivWedge_ne_curl_vector` (`Maxwell.lean`): for $\mathbf{B}(y) = (0, y_0, 0)$ in $C\ell(3, 0)$, $\boldsymbol{\partial} \wedge \mathbf{B}(0) = e_0 e_1$ (grade 2) whereas $\boldsymbol{\nabla} \times \mathbf{B}(0) = e_2$ (grade 1).
- **Formalized statement**: `vecDerivWedge_three_zero_eq_pseudoscalar_mul_spatialCurl3D` in `Maxwell.lean`.

---

### 7. Section 2, Eq. (2.3) (line 310): Index Exclusion Range in the General CCR Equations

- **Source location**: `CliffordMaxwell.tex`, Section 2, Eq. (2.3) (line 310):
  $$\boldsymbol{\partial} \cdot \mathbf{f}_{i+1} = -\boldsymbol{\partial} \wedge \mathbf{f}_{i-1}, \quad i \neq \{1, n-1\}.$$
- **Note**: Because $\mathbf{z} = \sum_{k=0}^n \mathbf{f}_k$ ranges over grades $0 \le k \le n$, collecting terms of grade $i \in \{0, \dots, n\}$ yields $\boldsymbol{\partial} \cdot \mathbf{f}_1 = 0$ at $i = 0$, $\boldsymbol{\partial} \cdot \mathbf{f}_{i+1} = -\boldsymbol{\partial} \wedge \mathbf{f}_{i-1}$ for all interior grades $1 \le i \le n - 1$ (i.e., $i \notin \{0, n\}$), and $\boldsymbol{\partial} \wedge \mathbf{f}_{n-1} = 0$ at $i = n$. Excluding $i \in \{1, n-1\}$ drops the non-trivial equations at grades $i = 1$ and $i = n - 1$ (e.g., $\boldsymbol{\partial} f_0 = -\boldsymbol{\partial} \cdot \mathbf{f}_2$ and $\boldsymbol{\partial} \wedge \mathbf{f}_2 = -\boldsymbol{\partial} \cdot \mathbf{f}_4$ in $n = 4$).
- **Lean counterexample**: `counterexample_sec2_ccr_index_exclusion` (`CliffordAnalysis.lean`): in $C\ell(3, 1)$, $z(x) = x_0$ satisfies the $i \notin \{1, 3\}$ equations vacuously while violating the grade-1 CCR equation ($\boldsymbol{\partial} z(0) = e_0 \neq 0$).
- **Formalized statement**: `isMonogenic_iff_isCliffordCauchyRiemann` in `CliffordAnalysis.lean`.

---

### 8. Sections 2.1 & 3.1 (lines 329, 354, 365, 385): Half-Dual Sign and Lorentzian Self-Duality

- **Source location**: `CliffordMaxwell.tex`, Eq. (2.10) (line 329), Eq. (3.6) (line 354), Eq. (3.9) (line 365), and Eq. (3.12) (line 385):
  $$\boldsymbol{\partial} \wedge \mathbf{f}_{n/2-1} = \boldsymbol{\partial} \wedge \mathbf{g}_{n/2-1} I^{-1}, \qquad \boldsymbol{\partial} \wedge \mathbf{f}_1 = -\boldsymbol{\partial} \wedge \mathbf{g}_1 I^{-1}, \qquad \boldsymbol{\partial} \wedge \tilde{\mathbf{A}} = (\boldsymbol{\partial} \wedge \tilde{\mathbf{A}}) I^{-1}.$$
- **Note**:
  1. For any interior grade $0 < i < n$, substituting $\mathbf{f}_{i+1} = \mathbf{g}_{n-(i+1)} I^{-1}$ into $\boldsymbol{\partial} \cdot \mathbf{f}_{i+1} = -\boldsymbol{\partial} \wedge \mathbf{f}_{i-1}$ and using $\boldsymbol{\partial} \cdot (\mathbf{g}_{n-(i+1)} I^{-1}) = (\boldsymbol{\partial} \wedge \mathbf{g}_{n-(i+1)}) I^{-1}$ yields $\boldsymbol{\partial} \wedge \mathbf{f}_{i-1} = -(\boldsymbol{\partial} \wedge \mathbf{g}_{n-(i+1)}) I^{-1}$. In particular, for $n = 2m$, $\boldsymbol{\partial} \wedge \mathbf{f}_{m-1} = -(\boldsymbol{\partial} \wedge \mathbf{g}_{m-1}) I^{-1}$. Thus Eqs. (2.9)–(2.10) (lines 325 and 329) omit the minus sign (whereas Eq. (3.6) on line 354 carries the correct minus sign), and Eqs. (3.9) and (3.12) (lines 365 and 385) omit the minus sign required for anti-self-duality $\boldsymbol{\partial} \wedge \tilde{\mathbf{A}} = -(\boldsymbol{\partial} \wedge \tilde{\mathbf{A}}) I^{-1}$.
  2. Furthermore, in real Lorentzian signature $C\ell(3, 1)$, $I^2 = -1$ implies $(X I^{-1}) I^{-1} = -X$, so any real bivector satisfying $\mathbf{F} = \pm \mathbf{F} I^{-1}$ is identically zero; non-trivial real anti-self-dual solutions arise either in Euclidean signature $C\ell(4, 0)$ (where $I^2 = +1$) or in $C\ell(3, 1)$ by pairing two distinct odd potentials $(f_1, g_1)$ via $\boldsymbol{\partial} \wedge f_1 = -(\boldsymbol{\partial} \wedge g_1) I^{-1}$.
- **Lean counterexamples**:
  - `counterexample_sec2_half_dual_sign` (`CliffordAnalysis.lean`): in $C\ell(3, 1)$ ($n = 4$, $m = 2$), the linear odd monogenic field $z(x) = x_1 e_0 + x_2 e_0 e_1 e_2$ satisfies `IsCliffordCauchyRiemann 3 1 z`, yet $\boldsymbol{\partial} \wedge f_1(0) = -e_0 e_1 \neq +e_0 e_1 = (\boldsymbol{\partial} \wedge g_1(0)) I^{-1}$.
  - `counterexample_sec3_lorentzian_self_dual_trivial` (`SpacetimeOdd.lean`): in $C\ell(3, 1)$, $\boldsymbol{\partial} \wedge A(x) = \pm (\boldsymbol{\partial} \wedge A(x)) I^{-1} \implies \boldsymbol{\partial} \wedge A(x) = 0$, whereas $f_1(x) = x_1 e_0$, $g_1(x) = -x_3 e_2$ is a non-trivial paired odd CCR solution.
  - `counterexample_sec3_asd_sign_four_zero` (`SpacetimeOdd.lean`): in Euclidean $C\ell(4, 0)$, $A(x) = x_1 e_0 - x_0 e_1 + x_3 e_2 - x_2 e_3$ satisfies $\boldsymbol{\partial} \cdot A = 0$, $\boldsymbol{\partial} \wedge A = -(\boldsymbol{\partial} \wedge A) I^{-1}$, and $\boldsymbol{\partial} \wedge A(0) \neq +(\boldsymbol{\partial} \wedge A(0)) I^{-1}$.
- **Amended statements**: `ccr_half_dual_wedge` (`CliffordAnalysis.lean`), `isCliffordCauchyRiemann_odd_three_one_iff`, and `antiSelfDual_maxwell_four_zero` (`SpacetimeOdd.lean`).

---

### 9. Section 3.2 (lines 411, 415, 419): Spinor Amplitude Factor `1/2` and Non-Commuting Bivector Exponentials

- **Source location**: `CliffordMaxwell.tex`, Section 3.2, Eqs. (3.19)–(3.21) (lines 411, 415, and 419):
  $$\boldsymbol{\partial} \phi = \left(\frac{\partial \rho}{\rho} + \boldsymbol{\partial}(IB) + \boldsymbol{\partial} \boldsymbol{\theta}\right) \rho^{1/2} e^{IB} e^{\boldsymbol{\theta}/2} = 0, \qquad \boldsymbol{\partial}\ln(\rho) = -\boldsymbol{\partial} \cdot \boldsymbol{\theta}/2.$$
- **Note**:
  1. Differentiating $\rho^{1/2} = \exp(\tfrac{1}{2} \ln \rho)$ produces $\boldsymbol{\partial}(\rho^{1/2}) = \tfrac{1}{2}(\boldsymbol{\partial} \ln \rho)\rho^{1/2}$, so the scalar-bivector CCR equation is $\boldsymbol{\partial}(\tfrac{1}{2} \ln \rho) = -\boldsymbol{\partial} \cdot (\boldsymbol{\theta}/2)$ (consistent with line 426, where $\rho^{1/2} = e^{a/2}$ gives $f_0 = a/2 = \tfrac{1}{2} \ln \rho$). Eq. (3.21) (line 419) omits the factor $\tfrac{1}{2}$ on $\ln(\rho)$.
  2. Writing $\boldsymbol{\partial}(e^{\boldsymbol{\theta}/2}) = (\boldsymbol{\partial} \boldsymbol{\theta}/2) e^{\boldsymbol{\theta}/2}$ requires $\boldsymbol{\theta}(x)$ to commute with its directional derivatives (for instance, $[\boldsymbol{\theta}(x), \boldsymbol{\theta}(y)] = 0$); for non-commuting bivector fields, the Fréchet derivative of $\exp(\boldsymbol{\theta}/2)$ does not reduce to left multiplication by $\boldsymbol{\partial}(\boldsymbol{\theta}/2)$.
- **Lean counterexamples**:
  - `counterexample_sec3_spinor_half_log_factor` (`SpacetimeSynthesis.lean`): for $\rho(x) = e^{2 x_0}$, $B = 0$, $\boldsymbol{\theta}(x) = 2 x_1 e_0 e_1$, the Hestenes spinor satisfies $\boldsymbol{\partial} \phi = 0$, while $\boldsymbol{\partial}(\ln \rho)(0) = 2 e_0 \neq e_0 = -\boldsymbol{\partial} \cdot (\boldsymbol{\theta}/2)(0)$.
  - `counterexample_sec3_noncommuting_bivector_exp` (`SpacetimeSynthesis.lean`): for $\rho = 1$, $B = 0$, $\boldsymbol{\theta}(x) = x_0 e_0 e_1 + x_2 e_1 e_2$, $\boldsymbol{\theta}/2$ is monogenic, yet $\boldsymbol{\partial}\phi(\pi e_0) = -\tfrac{1}{2} e_0 - \pi^{-1} e_1 \neq 0$.
- **Amended statements**: `vecDeriv_hestenesSpinorField`, `isMonogenic_hestenesSpinorField_iff`, and `isMonogenic_hestenesSpinorField_iff_ccr` in `SpacetimeEven.lean`.

## Source & Attribution

- **Title**: *Self-Dual Maxwell Fields from Clifford Analysis*
- **Author(s)**: Calum Robson
- **Copyright**: Copyright © 2023 Calum Robson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.01736 (`arXiv:2308.01736`); DOI: https://doi.org/10.1007/s00006-024-01368-1; Adv. Appl. Clifford Algebras (2025) 35:7
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2308.01736` (`CliffordMaxwell.tex`, matching *Adv. Appl. Clifford Algebras* (2025) 35:7).
- **Canonical carriers**: Built directly on `CliffordAlgebra`, `TauCeti.realCliffordForm p q`, `CliffordAlgebra.basis`, `CliffordAlgebra.evenOdd`, `NormedSpace.exp`, and Mathlib Fréchet calculus (`fderiv`, `HasFDerivAt`, `ContDiff`).
- **Formalization notes**: Several typographical/algebraic discrepancies in the source preprint are documented with formal counterexamples and sharp amended statements in `## Formalization Notes`.

## Module Overview & Source Correspondence

| Module | Source Section (`CliffordMaxwell.tex`) | Main Declarations (`Papers.arxiv_2308_01736`) |
| --- | --- | --- |
| [`Defs.lean`](Papers/arxiv_2308_01736/Defs.lean) | Section 1.1 (lines 182–220): Geometric algebras `Cℓ(p, q)`, multivector grading, inner/outer products, pseudoscalar duality | `gradeSubmodule`, `gradeProj`, `evenPart`, `oddPart`, `bladeDot`, `bladeWedge`, `vecDot`, `vecWedge`, `ι_mul_eq_vecDot_add_vecWedge`, `vecDot_ι_eq_half_anticommutator`, `vecWedge_ι_eq_half_commutator`, `pseudoscalarUnit`, `cliffordDual`, `vecDot_cliffordDual`, `vecWedge_cliffordDual`, `stdVec`, `recipVec`, `stdRecipVec`, `realPseudoscalar`, `realPseudoscalarInv`, `realDual` |
| [`VectorDerivative.lean`](Papers/arxiv_2308_01736/VectorDerivative.lean) | Section 1.1 (lines 221–229, Eq. (1.7)): Vector derivative `∂ = ∂ · + ∂ ∧`, nilpotence, d'Alembertian/Laplacian `∂²` | `vecDeriv`, `vecDerivDot`, `vecDerivWedge`, `vecDerivSq`, `IsMonogenic`, `vecDeriv_eq_vecDerivDot_add_vecDerivWedge`, `vecDeriv_realDual`, `vecDerivDot_realDual`, `vecDerivWedge_realDual`, `vecDerivWedge_vecDerivWedge_eq_zero`, `vecDerivDot_vecDerivDot_eq_zero`, `vecDerivSq_eq_dalembertian`, `vecDerivSq_eq_dot_wedge_add_wedge_dot` |
| [`CliffordAnalysis.lean`](Papers/arxiv_2308_01736/CliffordAnalysis.lean) | Section 1.2 (lines 230–246, Theorem 1.1): `Cℓ(2)` Cauchy–Riemann equations, Hodge vs wave harmonicity; Sections 2 & 2.1 (lines 298–331, Eqs. (2.3)–(2.10)): Clifford–Cauchy–Riemann (CCR) equations | `vecWedge_three_zero_eq_crossProduct_mul_pseudoscalar`, `spinTwoField`, `isMonogenic_spinTwoField_iff`, `IsMonogenicOfGrade`, `IsHodgeHarmonicOfGrade`, `IsWaveHarmonicOfGrade`, `isMonogenicOfGrade_iff_isHodgeHarmonicOfGrade`, `isWaveHarmonicOfGrade_of_isMonogenicOfGrade`, `IsCliffordCauchyRiemann`, `isMonogenic_iff_isCliffordCauchyRiemann`, `isMonogenic_iff_evenPart_and_oddPart`, `isCliffordCauchyRiemann_iff_evenPart_and_oddPart`, `dualPartnerGrade`, `isCliffordCauchyRiemann_iff_dualPartner`, `ccr_half_dual_wedge`, `ccr_even_dim_middle_wedge`, plus Section 1.1–2 formalization notes counterexamples |
| [`Maxwell.lean`](Papers/arxiv_2308_01736/Maxwell.lean) | Section 1.3 (lines 247–292, Eq. (1.15)): Source-free Maxwell equations `∂ F = 0` in `Cℓ(3, 1)`, gauge invariance `∂ ∧ (A + ∂ϕ) = ∂ ∧ A`, 3D curl identity `∂ ∧ B = I (∇ × B)` | `spatialDiv3`, `spatialCurl3`, `timeDeriv3`, `IsMaxwell3DAt`, `IsMaxwell3D`, `spacetimeBivector`, `emFieldStrength`, `emFieldStrength_mem_gradeSubmodule_two`, `vecDeriv_emFieldStrength_eq_basis_sum`, `vecDeriv_emFieldStrength_eq_zero_iff`, `isMonogenic_emFieldStrength_iff`, `isMonogenic_emFieldStrength_neg_iff`, `vecDerivWedge_add_vecDeriv_algebraMap`, `isMonogenic_vecDerivWedge_iff`, `spatialCurl3D`, `vecDerivWedge_three_zero_eq_pseudoscalar_mul_spatialCurl3D`, `sampleMaxwellE`, `sampleMaxwellB`, `sampleMaxwell_isMaxwell3D`, `sampleMaxwell_isMonogenic` |
| [`SpacetimeOdd.lean`](Papers/arxiv_2308_01736/SpacetimeOdd.lean) | Section 3.1 (lines 347–397, Eqs. (3.3)–(3.15)): Odd-sector CCR equations in `Cℓ(3, 1)`, gauge harmonicity `∂²(λ₁ - λ₂) = 0`, Lorentzian self-duality vs Euclidean `Cℓ(4, 0)` | `realDual_realDual_three_one`, `odd_three_one_decomposition`, `isCliffordCauchyRiemann_odd_three_one_iff`, `odd_ccr_paired_maxwell`, `odd_ccr_gauge_harmonic_diff`, `realDual_fixed_eq_zero_three_one`, `counterexample_sec3_lorentzian_self_dual_trivial`, `antiSelfDual_maxwell_four_zero`, `counterexample_sec3_asd_sign_four_zero` |
| [`SpacetimeEven.lean`](Papers/arxiv_2308_01736/SpacetimeEven.lean) | Section 3.2 (lines 398–426, Eqs. (3.16)–(3.18)): Even-sector CCR equations, Banach exponential calculus, Hestenes spinor `ϕ = √ρ exp(I B) exp(θ / 2)` | `isCliffordCauchyRiemann_even_three_one_iff`, `hasFDerivAt_exp_of_commute`, `exp_smul_of_sq_eq_neg_one`, `hestenesSpinorField`, `hestenesSpinorField_mem_evenOdd_zero`, `hestenesSpinorField_mul_inv`, `vecDeriv_hestenesSpinorField`, `isMonogenic_hestenesSpinorField_iff`, `isMonogenic_hestenesSpinorField_iff_ccr`, `isMonogenic_hestenesSpinorField_exp_amp_iff` |
| [`SpacetimeSynthesis.lean`](Papers/arxiv_2308_01736/SpacetimeSynthesis.lean) | Section 3.2 (lines 411, 415, 419) & Section 4 (lines 427–436, Eq. (4.1)): Spinor formalization notes counterexamples, combined five-grade synthesis `z = (1/2) ln ρ + f₁ + θ/2 + g₁ I⁻¹ + B I`, and non-degenerate full-grade witness | `counterexample_sec3_spinor_half_log_factor`, `counterexample_sec3_noncommuting_bivector_exp`, `isMonogenic_combined_multivector_iff`, `isMonogenic_combined_multivector_iff_ccr`, `exists_monogenic_combined_multivector_all_grades_nonzero` |
| [`../arxiv_2308_01736.lean`](Papers/arxiv_2308_01736/) | Top-level re-export module | Re-exports all seven modules above |
