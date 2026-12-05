# Formalization of `arXiv:2306.13974v1`

Lean 4 formalization of Rahul Barthwal and T. Raja Sekhar, *"On a degenerate boundary value problem to relativistic magnetohydrodynamics with a general pressure law"* (`arXiv:2306.13974v1`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled source of Rahul Barthwal and T. Raja Sekhar, *"On a degenerate boundary value problem to relativistic magnetohydrodynamics with a general pressure law"* (`arXiv:2306.13974v1`, `main.tex`), together with Lean 4 counterexamples (proved under standard Lean axioms in `Papers/arxiv_2306_13974/Errata.lean`) and adjusted formulations proved in the formalization.

---

### Note 1: Continuity-Enthalpy Identity (2.13) and Quasilinear Speed (2.16) for $\kappa_0 \neq 0$

- **Source location**: `main.tex`, lines 272–296 (Eqs. (2.13) and (2.16), `arXiv:2306.13974v1`).
- **Note**: Taking the scalar product of $(\gamma, -\gamma u, -\gamma v)$ with the conservative system Eq. (2.12) and using the thermodynamic relation $di/n = dp/n$ together with the magnetic enthalpy contribution $d(\kappa_0^2 n) = \kappa_0^2 dn$ yields the exact continuity-enthalpy identity
  $$i\big[(\gamma u)_x + (\gamma v)_y\big] = -(\gamma u \rho_x + \gamma v \rho_y),$$
  with gas enthalpy $i = \rho + p(\rho)$ rather than total enthalpy $i + H^2/\gamma^2 = i + \kappa_0^2 n^2$ as written in Eq. (2.13). Combining the exact identity with Eq. (2.15) yields the quasilinear velocity equation Eq. (2.16) with the fast magnetosonic speed
  $$c_f = \sqrt{\frac{i\,p'(\rho) + \kappa_0^2 n^2}{i + \kappa_0^2 n^2}}$$
  in place of the magneto-acoustic speed $w = \sqrt{p'(\rho) + \kappa_0^2 n^2 / i}$. The two speeds coincide when $\kappa_0 = 0$ (`quasilinear_eq_of_kappa_zero`), whereas for $\kappa_0 \neq 0$ one has $c_f < w$.
- **Lean counterexample**: `Papers.arxiv_2306_13974.erratum_213_216_kappa_nonzero` (`Errata.lean`) constructs a smooth ($C^2$) radial relativistic magnetized source flow $(\rho, u, v)$ on an open disk around $(1, 0)$ for `quadraticEOS_magnetized` ($\kappa_0 = 1/5 \neq 0$), proves that it satisfies all three steady irrotational RMHD conservation laws (`IsSteadyIrrotationalRMHD`), and proves that at $(1, 0)$ both Eq. (2.13) (with $i + \kappa_0^2 n^2$) and Eq. (2.16) (with $w$) fail strictly, while the amended identities with $i$ and $c_f$ hold.
- **Formalization**: `exact_continuity_enthalpy_eq`, `quasilinear_fastMagnetosonic_eq`, and `quasilinear_eq_of_kappa_zero` in `RelativisticMHD.lean`. All downstream characteristic, hodograph, and physical-plane proofs are carried out for the quasilinear system Eq. (2.16) directly (and match the conservative RMHD system at $\kappa_0 = 0$).

---

### Note 2: Higher-Order Corner Compatibility Required in Eq. (4.12) and Theorem 4.1

- **Source location**: `main.tex`, lines 600–604 (Eq. (4.12)), lines 913–939 (differentiated Picard iteration for $(U_\zeta, V_\zeta)$), and lines 962–964 (Theorem 4.1, `arXiv:2306.13974v1`).
- **Note**: Section 4.3 verifies existence of continuous spatial derivatives $(U_\zeta, V_\zeta)$ only in the region $\zeta \ge \bar{\chi}(\tau)$, remarking that the region $0 \le \zeta < \bar{\chi}(\tau)$ is similar. Along the boundary $\chi = 0$, however, differentiating the integral representation for $U$ with respect to $\zeta$ introduces a boundary term
  $$b_\chi(s) = \frac{\text{integrand}_U(s, 0) - b_1'(s)}{\lambda(s)}$$
  divided by $\lambda(s) = 2 s^2 \sqrt{1 - s^2} / F(s) = O(s^2)$. For $(U_\zeta, V_\zeta)$ to exist continuously up to the corner $(0, 0)$ in any classical $C^1$ solution, the boundary datum $b_1(s) = b_0(s) - a_0(0) + a_1(0) s$ must satisfy not only the first-order compatibility conditions $b_1(0) = b_1'(0) = 0$ stated after Eq. (4.12), but also higher-order corner Taylor compatibility at $s = 0$:
  $$b_1''(0) = -c_2(0)\,a_0(0), \qquad b_1'''(0) = -\frac{5\,a_0'(0)}{F(0)},$$
  and for the Picard spatial-derivative bootstrap $b_\chi(s) = O(s^2)$, the fourth-order expansion
  $$b_1'(s) = 2\beta_2 s + 3\beta_3 s^2 + 4\beta_4 s^3 + O(s^4)$$
  with $\beta_2 = -\tfrac{1}{2} c_2(0) a_0(0)$, $\beta_3 = -\tfrac{5}{6} a_0'(0)/F(0)$, and $\beta_4 = \tfrac{1}{8}(c_2(0)^2 - c_2''(0)) a_0(0) + \tfrac{7}{12} a_1'(0)/F(0)$.
- **Lean counterexample & necessity**:
  - `Papers.arxiv_2306_13974.erratum_412_theorem_41_no_c1_solution` (`Errata.lean`) takes `quadraticEOS_magnetized` at sonic density $\rho_s = 1/2$ with smooth constant boundary data $\hat{a}_0 \equiv -1$, $\hat{a}_1 \equiv 0$, $\bar{b}_0 \equiv 1$ at $r_2 = 0$, verifies every regularity, sign, and first-order compatibility assumption of Eq. (4.12), and proves that for every $\delta \in (0, \delta_0)$ there exists **no** classical $C^1$ solution `(W, Z)` to Eqs. (4.5) and (4.11) on $\Omega'_\delta$.
  - `Papers.arxiv_2306_13974.necessity_corner_compat_order2` and `necessity_corner_compat_order3` (`CornerCompatibility.lean`) prove in general that the second- and third-order corner compatibility identities are necessary for any classical $C^1$ solution of the homogenized system.
- **Formalization**: `exists_unique_homogenizedC1Sol_of_cornerCompat` (`CornerExistence.lean`) and `theorem_4_1_rmhd_hodograph` (`MainTheorems.lean`) establish existence and unconditional $C^1$ uniqueness under the fourth-order corner compatibility condition on $b_1'$, with joint non-vacuity verified on `quadraticEOS_magnetized` in `theorem_4_1_5_1_magnetized_witness`.

---

### Note 3: $C^2$ Positive Characteristic Obstruction in Section 3 and Tricomi-Cusp Geometry in Theorem 5.1

- **Source location**: `main.tex`, lines 441–447 (Eq. (3.2)), lines 466–468 (Eq. (3.4)), lines 493–498 (Eq. (3.7)), and lines 1057–1059 (Theorem 5.1, `arXiv:2306.13974v1`).
- **Note**: Section 3 and Theorem 5.1 assume that the positive characteristic $\widehat{AB}$ is a smooth ($C^4$, in particular $C^2$) graph $x = \psi(y)$ on $(y_A, y_B]$ with finite second derivative $\psi''(y_B) < 0$ reaching the sonic curve $\tilde{\varpi}(y_B) = 1$, while simultaneously assuming in Eq. (3.7) that $\tilde{b}_0(y) = W|_{\widehat{AB}} \ge \epsilon_0 > 0$ up to $y = y_B$. However, differentiating the slope-Riemann-invariant relation in Eq. (3.2) gives
  $$\left(\frac{1}{\sqrt{1 - \tilde{\varpi}(y)^2}} - Q'(\tilde{\varpi}(y))\right) \tilde{\varpi}'(y) = -\frac{\psi''(y)}{1 + \psi'(y)^2}.$$
  Because $\psi''(y)$ stays bounded as $y \to y_B^-$ while $(1 - \tilde{\varpi}(y)^2)^{-1/2} \to +\infty$, one necessarily has $\tilde{\varpi}'(y) \to 0$ and therefore $\tilde{b}_0(y) \to 0$ as $y \to y_B^-$, contradicting $\tilde{b}_0(y) \ge \epsilon_0 > 0$. Conversely, any positive characteristic recovered by the Section 5.1 hodograph inversion with $b_0(0) = W(0, 0) > 0$ develops a Tricomi cusp at $B$ whose physical second derivative $|d^2x/dy^2|$ blows up at exact rate $t^{-1}$ as $t \to 0^+$.
- **Lean counterexamples**:
  - `Papers.arxiv_2306_13974.erratum_section3_c2_concave_char_vanishing` (`Errata.lean`) proves for any `EquationOfState` and any $C^2$ curve $x = \psi(y)$ satisfying Eq. (3.2) up to $\tilde{\varpi}(y_B) = 1$ that $\tilde{\varpi}'(y) \to 0$ and $\tilde{b}_0(y) \to 0$ as $y \to y_B^-$.
  - `Papers.arxiv_2306_13974.erratum_section3_c2_concave_witness` (`Errata.lean`) instantiates all hypotheses on the concrete smooth concave curve $\psi(y) = -y^2$ ($\psi''(0) = -2 < 0$) for `quadraticEOS_magnetized` at $\rho_s = 1/2$, confirming non-vacuity of the obstruction.
  - `Papers.arxiv_2306_13974.erratum_section3_tricomi_cusp_blowup` (`Errata.lean`) proves the converse: along the inverted positive characteristic $(x(t), y(t)) = \Phi(t, 0)$ with $b_0(0) > 0$, $t \cdot (d^2x/dy^2) \to -2 F(0) / (b_0(0) \cos(\bar{r}(0))^3) \neq 0$ and $|d^2x/dy^2| \to +\infty$ as $t \to 0^+$.
- **Formalization**: `theorem_5_1_rmhd_physical` and `theorem_5_1_rmhd_physical_unique` (`MainTheorems.lean`) state and prove physical-plane existence and uniqueness for Tricomi-cusp positive characteristics parameterized by $t = \cos\omega$ with compatible $\bar{b}_0(t)$ (and note also that line 1058 writes $\varphi(x_B) = 1$ in place of $\hat{\varpi}(x_B) = 1$). Specifically, `theorem_5_1_rmhd_physical_unique` establishes uniqueness among physical-plane solutions induced by classical hodograph solutions (`IsHodographWZSol`), matching the paper's hodograph-uniqueness proof rather than proving direct uniqueness among arbitrary `IsCharSystemSol` solutions. Joint non-vacuity on `quadraticEOS_magnetized` is established by `theorem_4_1_5_1_magnetized_witness`.

---

### Minor Typographical Notes in Intermediate Equations

For completeness, the following minor typographical slips in intermediate expressions of `main.tex` (`arXiv:2306.13974v1`) do not affect the corrected statements above and are handled directly in the corresponding modules:

- **Line 586** (`HodographReduction.lean`): $\bar{\partial}_0 \varpi|_{\widehat{BC}}$ omits a factor of $2$, which cancels with the factor $1/(2 F(0))$ from Eq. (4.9) to yield the correct formula Eq. (4.10) for $\hat{a}_1(x)$.
- **Line 634** (`HodographHomogenization.lean`): $\widetilde{W}_\upsilon(0, \chi) = -\widetilde{Z}_\upsilon(0, \chi) = a_1(\chi)$ has the signs reversed relative to Eqs. (4.11) and (4.13) and the homogenization Eq. (4.18) ($U = \widetilde{W} - a_0 + a_1 \upsilon$, $V = \widetilde{Z} - a_0 - a_1 \upsilon$, which requires $\widetilde{W}_\upsilon(0, \chi) = -a_1(\chi)$ and $\widetilde{Z}_\upsilon(0, \chi) = a_1(\chi)$).
- **Line 671** (`HodographHomogenization.lean`): the leading bracket in $E_2(\upsilon, \chi)$ omits division by $F(\upsilon)$ (compare the corresponding term in $E_1(\upsilon, \chi)$ on line 666 and in Eq. (4.20) on line 661).
- **Line 1058** (`MainTheorems.lean`): Theorem 5.1 writes $\varphi(x_B) = 1$ where the sonic boundary condition is $\hat{\varpi}(x_B) = 1$.

## Source & Attribution

- **Title**: *On a degenerate boundary value problem to relativistic magnetohydrodynamics with a general pressure law*
- **Author(s)**: Rahul Barthwal, T. Raja Sekhar
- **Copyright**: Copyright © 2023 Rahul Barthwal, T. Raja Sekhar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.13974 (`arXiv:2306.13974v1`); arXiv math.AP
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- **Axioms**: Every theorem and lemma is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no additional axioms.
- **Namespace**: All declarations reside strictly in `namespace Papers.arxiv_2306_13974`, exported via `Papers/arxiv_2306_13974.lean`.
- **Coverage**: Formalizes the full analytical development of `main.tex` (`arXiv:2306.13974v1`), including the steady irrotational relativistic magnetohydrodynamics (RMHD) conservation laws, Bernoulli's law, Lemma 2.1 (limit speed), characteristic decompositions, partial hodograph reduction (Lemma 4.1), singular Picard iteration (Lemmas 4.2 and 4.3), classical `C¹` hodograph existence and uniqueness (amended Theorem 4.1), closed 1-form inversion and global bi-Lipschitz injectivity, physical-plane verification and existence/uniqueness (amended Theorem 5.1, with uniqueness among `IsHodographWZSol`-induced physical solutions), Remark 1 (Newtonian limit), and a concrete magnetized non-vacuity witness (`quadraticEOS_magnetized`, $\kappa_0 = 1/5 \neq 0$) jointly satisfying every hypothesis of Theorems 4.1 and 5.1.
- **Source Discrepancies & Repairs**: Three mathematical discrepancies in `arXiv:2306.13974v1` were identified and resolved with smooth-carrier counterexamples in `Errata.lean` and sharp amended hypotheses in `RelativisticMHD.lean`, `CornerCompatibility.lean`, `CornerExistence.lean`, and `MainTheorems.lean`. Full details, exact `main.tex` line citations, and counterexample declarations are documented in `## Formalization Notes`.
- **Figures**: Figure 1 (`Transonic_duct.eps` / `Transonic_duct.eps.png`) is a schematic illustration of transonic flow in a duct with a supersonic bubble, sonic curve $\widehat{BC}$, and positive characteristic curve $\widehat{AB}$; the geometric boundary configuration it depicts is formalized analytically in `HodographReduction.lean`, `InversionMap.lean`, and `MainTheorems.lean`.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2306_13974.lean` | Top-level entry point re-exporting all 15 modules. |
| `RelativisticMHD.lean` | Thermodynamic `EquationOfState`, Lorentz factor, steady irrotational RMHD conservation laws `(1.7)`, Bernoulli's law `(2.11)`, Lemma 2.1 (`exists_limitSpeed_of_bernoulli`), quasilinear reduction `(2.13)`–`(2.16)` with exact fast magnetosonic speed `c_f` and unmagnetized agreement (`κ₀ = 0`), Remark 1 Newtonian limit (`c → ∞`), and concrete magnetized/unmagnetized quadratic EOS witnesses. |
| `CharacteristicFrame.lean` | Proper Mach numbers, hyperbolic eigenvalues `Λ±`, Mach angle `ω`, directional derivatives `∂̄±`, `∂̄₀`, `∂̄_⊥`, and commutator identities `(2.16)`–`(2.19)`, `(2.23)`–`(2.30)`. |
| `BernoulliBranch.lean` | Equation-of-state weights and coefficients `D(ρ)`, `f(w)`, `B(ρ)`, `F₁`, `F₂`, `F(t)`, Bernoulli-branch derivatives `(2.20)`–`(2.27)`, and local `C²` sonic-branch inversions `ρ(ϖ)` and `ρ(t)`. |
| `CharacteristicDecomp.lean` | First-order characteristic system `(2.28)` (`IsCharSystemSol`), auxiliary potential `I(ϖ)`, characteristic variables `(W, Z)`, and second-order characteristic decompositions `(2.31)`–`(2.32)`. |
| `HodographReduction.lean` | Section 3 boundary data (`charInvariantQ`, `charTraceB0`, `sonicA0`, `sonicA1`), partial hodograph map `(x, y) ↦ (t, r)`, Jacobian `(4.3)`, Lemma 4.1 (`lemma_4_1_posChar_hodograph`), and reduction of `(2.32)` to `(4.5)`. |
| `PicardIteration.lean` | Abstract `SingularHyperbolicKernel` and `SingularIntegralForcing`, characteristic curves, singular integral operators `(4.22)`–`(4.24)`, contraction and geometric bounds (Lemmas 4.2 and 4.3), and continuous fixed-point uniqueness. |
| `HodographRegularity.lean` | Classical `C¹` predicate `IsHomogenizedC1Sol` for the homogenized singular system `(4.19)`–`(4.20)` and Fubini spatial regularity of `(solU, solV)`. |
| `HodographSolution.lean` | Temporal differentiability, classical `C¹` solution verification (`sol_isHomogenizedC1Sol`), and unconditional `C¹` uniqueness via integral Gronwall inequality (`isHomogenizedC1Sol_unique`). |
| `CornerCompatibility.lean` | Even-`C²` Taylor remainder estimates, `HomogenizedCornerBVP`, integrating-factor singular ODE estimate, and necessity of second- and third-order corner compatibility at `(0, 0)` (`necessity_corner_compat_order2`, `necessity_corner_compat_order3`). |
| `CornerExistence.lean` | Two-pass `O(s⁵)` Taylor bootstrap along `χ = 0` (`solV_zero_snd_taylor`), `O(s⁴)` boundary residual bound (`integrandU_sub_b'_O_s4`), and classical `C¹` existence under fourth-order corner compatibility (`exists_unique_homogenizedC1Sol_of_cornerCompat`). |
| `HodographHomogenization.lean` | Linearization `(4.13)`–`(4.14)`, characteristic rectification `(4.15)`–`(4.16)`, boundary homogenization `(4.19)`–`(4.20)`, `IsHodographWZSol`, and bidirectional `C¹` equivalence and uniqueness. |
| `InversionMap.lean` | Desingularized closed 1-form `(5.1)`–`(5.4)`, exact inversion map `(x, y) = Φ(t, χ)`, boundary traces along `BC` and `AB`, Jacobian `j`, and global bi-Lipschitz injectivity in `(t², χ)`. |
| `PhysicalVerification.lean` | Openness of the physical image `Ω_phys`, global `C¹` inverse `Ψ` with continuous boundary extension (`exists_c1_inverse_on_physDomain`), physical partial derivatives `(5.2)`, verification of `(2.28)` (`physSol_satisfies_charSystem`), and recovery of `(u, v)` satisfying `(5.8)`, Bernoulli's law, irrotationality, and `(2.16)` (`physSol_velocity_satisfies_216`). |
| `MainTheorems.lean` | Amended Theorem 4.1 (`theorem_4_1_rmhd_hodograph`), amended Theorem 5.1 (`theorem_5_1_rmhd_physical` and `theorem_5_1_rmhd_physical_unique`), and concrete magnetized physical instantiation (`theorem_4_1_5_1_magnetized_witness`). |
| `Errata.lean` | Smooth-carrier counterexamples and sharp obstructions for Formalization Notes 1–3 (`erratum_213_216_kappa_nonzero`, `erratum_412_theorem_41_no_c1_solution`, `erratum_section3_c2_concave_char_vanishing`, `erratum_section3_c2_concave_witness`, `erratum_section3_tricomi_cusp_blowup`). |

## Paper-to-Lean Correspondence

| Source Item (`main.tex`, `arXiv:2306.13974v1`) | Lean Declaration(s) in `Papers.arxiv_2306_13974` |
| --- | --- |
| Sec. 1–2, Eqs. `(1.7)`, `(2.1)`–`(2.11)` (Bernoulli's law) | `EquationOfState`, `IsSteadyIrrotationalRMHD`, `bernoulliQuantity_eq_const_on_rect` (`RelativisticMHD.lean`) |
| Sec. 2, Lemma 2.1 (lines 253–262, limit speed) | `exists_limitSpeed_of_bernoulli` (`RelativisticMHD.lean`) |
| Sec. 2, Eqs. `(2.13)`–`(2.16)` (quasilinear reduction) | `exact_continuity_enthalpy_eq`, `quasilinear_fastMagnetosonic_eq`, `quasilinear_eq_of_kappa_zero` (`RelativisticMHD.lean`); Note 1 counterexample `erratum_213_216_kappa_nonzero` (`Errata.lean`) |
| Sec. 2–2.1, Eqs. `(2.17)`–`(2.32)` (characteristic system & decompositions) | `quasilinear_iff_characteristic_eqs`, `dirDeriv_commutator` (`CharacteristicFrame.lean`), `exists_sonic_rho_of_varpi`, `exists_sonic_rho_of_t` (`BernoulliBranch.lean`), `charSystem_of_quasilinear`, `charDecomp_W_eq_231`, `charDecomp_Z_eq_231` (`CharacteristicDecomp.lean`) |
| Sec. 3, Eqs. `(3.1)`–`(3.7)` (boundary data) | `charCurve_riemann_invariant`, `charVarW_along_posChar`, `sonic_curve_boundary_WZ` (`HodographReduction.lean`); Note 3 obstruction `erratum_section3_c2_concave_char_vanishing`, `erratum_section3_c2_concave_witness` (`Errata.lean`) |
| Sec. 4.1, Lemma 4.1 (lines 543–560) & Eqs. `(4.1)`–`(4.11)` | `hodograph_jacobian_eq_43`, `lemma_4_1_posChar_hodograph`, `charDecomp_to_hodograph_4_5` (`HodographReduction.lean`) |
| Sec. 4.2, Eqs. `(4.13)`–`(4.20)` (linearization & homogenization) | `hodograph_45_iff_linear_414`, `linear_414_iff_rect_415`, `rect_415_iff_homog_420`, `isHodographWZSol_of_isHomogenizedC1Sol`, `IsHodographWZSol.toHomogenizedC1Sol` (`HodographHomogenization.lean`) |
| Sec. 4.2, Lemmas 4.2 & 4.3 (lines 747–905) | `picardIter_bound`, `picardIter_diff_bound`, `exists_unique_singularIntegral_solution` (`PicardIteration.lean`) |
| Sec. 4.3, Theorem 4.1 (lines 962–964, repaired) | `theorem_4_1_rmhd_hodograph` (`MainTheorems.lean`), `exists_unique_homogenizedC1Sol_of_cornerCompat` (`CornerExistence.lean`); Note 2 counterexample `erratum_412_theorem_41_no_c1_solution` (`Errata.lean`) |
| Sec. 5.1–5.2, Eqs. `(5.1)`–`(5.8)` (inversion & verification) | `invMap`, `exists_delta_invMap_biLipschitz_inj` (`InversionMap.lean`), `exists_c1_inverse_on_physDomain`, `physSol_satisfies_charSystem`, `physSol_velocity_satisfies_216` (`PhysicalVerification.lean`) |
| Sec. 5.2, Theorem 5.1 (lines 1057–1059, repaired) | `theorem_5_1_rmhd_physical`, `theorem_5_1_rmhd_physical_unique` (uniqueness among `IsHodographWZSol`-induced solutions), `theorem_4_1_5_1_magnetized_witness` (`MainTheorems.lean`); Note 3 Tricomi-cusp blow-up `erratum_section3_tricomi_cusp_blowup` (`Errata.lean`) |
| Sec. 5.2, Remark 1 (lines 1060–1070, Newtonian limit) | `tendsto_lorentzFactor_c`, `tendsto_relativistic_enthalpy_ratio`, `tendsto_newtonian_fluxes`, `tendsto_newtonian_euler_fluxes` (`RelativisticMHD.lean`) |
