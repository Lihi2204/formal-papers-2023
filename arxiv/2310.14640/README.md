# A Multiple Time Scale Approach for Anisotropic Inertial Wave Turbulence (`arXiv:2310.14640v1`)

Lean 4 formalization of Sébastien Galtier, *A multiple time scale approach for anisotropic inertial wave turbulence* (`arXiv:2310.14640v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Sébastien Galtier, *A multiple time scale approach for anisotropic inertial wave turbulence* (`arXiv:2310.14640v1`, `arxiv-v1.tex`).

### 1. Exact Energy Identity in Equation (8) (`arxiv-v1.tex`, Section 2.1, line 112)

- **Source statement**: Prior to taking the anisotropic limit `k_⊥ ≫ |k_∥|`, equation (8) writes `|A_k^+|² + |A_k^-|² = 2 |uHat_k|²`, where `A_k^s = k² φHat_k - s k ψHat_k` and `uHat_k = i ψHat_k (k × e_∥) + φHat_k (k² e_∥ - k_∥ k)`.
- **Note**: Evaluating the squared norms of the orthogonal vectors `k × e_∥` (`|k × e_∥|² = k_⊥²`) and `k² e_∥ - k_∥ k` (`|k² e_∥ - k_∥ k|² = k² k_⊥²`) gives `|uHat_k|² = k_⊥² (|ψHat_k|² + k² |φHat_k|²)`, whereas `|A_k^+|² + |A_k^-|² = 2 k² (|ψHat_k|² + k² |φHat_k|²)`. Consequently, the exact pre-asymptotic identity is `k_⊥² (|A_k^+|² + |A_k^-|²) = 2 k² |uHat_k|²`, which reduces to `|A_k^+|² + |A_k^-|² = 2 |uHat_k|²` when `k_∥ = 0` (so `k_⊥² = k²`) or asymptotically as `k_⊥ / |k_∥| → ∞`, and fails by the factor `k² / k_⊥²` whenever `k_∥ ≠ 0`.
- **Formalized counterexample & sharp statement**:
  - Counterexample: `counterexample_eq8_when_kPar_ne_zero` in [`CanonicalVariables.lean`](Papers/arxiv_2310_14640/CanonicalVariables.lean) takes `e_∥ = (0, 0, 1)`, `k = (1, 0, 1)`, `ψHat_k = 1`, `φHat_k = 0`, where `|A_k^+|² + |A_k^-|² = 4` while `2 |uHat_k|² = 2`.
  - Exact characterizations: `norm_sq_canonicalVar_sum` proves `k_⊥² (|A_k^+|² + |A_k^-|²) = 2 k² |uHat_k|²` in general, and `norm_sq_canonicalVar_sum_of_kPar_zero` proves equation (8) when `k_∥ = 0` and `k_⊥ > 0`.

### 2. Sign in Coupling Symmetry Equation (29c) (`arxiv-v1.tex`, Section 2.3, line 264)

- **Source statement**: Equation (29c) states `L_{pkq}^{s_p s s_q} = -(s_p ω_p / (s ω_k)) L_{kpq}^{s s_p s_q}` on a resonant triad (citing the resonance ratios (11) for `k + p + q = 0`, `s ω_k + s_p ω_p + s_q ω_q = 0`).
- **Note**: In `L_{kpq}^{s s_p s_q}`, swapping `k` and `p` flips the sign of the perpendicular cross product (`k_⊥ × q_⊥ = -(p_⊥ × q_⊥)` when `k_⊥ + p_⊥ + q_⊥ = 0`), while also flipping the sign of the resonance ratio `(s_q q_⊥ - s k_⊥) / (s_p ω_p) = -(s_q q_⊥ - s_p p_⊥) / (s ω_k)` (from equation (11)). The two minus signs cancel, giving `L_{pkq}^{s_p s s_q} = +(s_p ω_p / (s ω_k)) L_{kpq}^{s s_p s_q}`. The minus sign instead appears when permuting and negating `q` on the convolution triad `k = p + q`: `L_{p,-q,k}^{s_p s_q s} = -(s_p ω_p / (s ω_k)) L_{kpq}^{s s_p s_q}`, which is the identity actually needed in Section 3.2.
- **Formalized counterexample & sharp statement**:
  - Counterexample: `counterexample_eq29c_sign` in [`WaveAmplitude.lean`](Papers/arxiv_2310_14640/WaveAmplitude.lean) constructs the resonant triad `e_∥ = (0, 0, 1)`, `Ω₀ = 1`, `k = (-1, 2, -1)`, `p = (-1, -1, 2)`, `q = (2, -1, -1)`, `s = s_p = s_q = +1`, where `IsResonantTriad 1 ePar k p q .pos .pos .pos` holds, `L_{kpq}^{+++} ≠ 0`, and `L_{pkq}^{+++} = 0` (contradicting `-2 L_{kpq}^{+++} = 0`, even in magnitude because the isotropic vs. anisotropic `k_∥ / k` ratio also differs when `k_∥ ≠ 0`).
  - Exact characterizations: `couplingCoeff_swap_kp_of_resonantTriad` proves the `+` sign for `L_{pkq}^{s_p s s_q}` on `k + p + q = 0` under the anisotropic resonance ratio, and `convTriad_aniso_ratio_eq` together with `couplingCoeff_cyclic_conv` prove `L_{p,-q,k}^{s_p s_q s} = -(s_p ω_p / (s ω_k)) L_{kpq}^{s s_p s_q}` on `k = p + q` with `s ω_k - s_p ω_p - s_q ω_q = 0`.

### 3. Signs of the `e_k e_q` and `e_k e_p` Terms in Equation (64) (`arxiv-v1.tex`, Section 3.2, lines 543–546)

- **Source statement**: After symmetrizing the `T₂` closure equation (63) over the convolution manifold `k = p + q`, `Ω_{k,pq} = s ω_k - s_p ω_p - s_q ω_q = 0`, equation (64) writes the frequency-weighted energy bracket as `[s ω_k e_p^{s_p} e_q^{s_q} + s_p ω_p e_k^s e_q^{s_q} + s_q ω_q e_k^s e_p^{s_p}]`.
- **Note**: Substituting `L_{p,-q,k}^{s_p s_q s} = -(s_p ω_p / (s ω_k)) L_{kpq}^{s s_p s_q}` and `L_{q,-p,k}^{s_q s_p s} = -(s_q ω_q / (s ω_k)) L_{kpq}^{s s_p s_q}` (Section 2.3 / item 2 above) into the two `+ 4 π L_{kpq} L_{p,-q,k} e_k e_q + 4 π L_{kqp} L_{q,-p,k} e_k e_p` terms of equation (63) produces minus signs on `s_p ω_p e_k^s e_q^{s_q}` and `s_q ω_q e_k^s e_p^{s_p}`, yielding `[s ω_k e_p^{s_p} e_q^{s_q} - s_p ω_p e_k^s e_q^{s_q} - s_q ω_q e_k^s e_p^{s_p}]`. With those minus signs, the bracket vanishes identically for Rayleigh–Jeans equipartition `e_k^s = e_p^{s_p} = e_q^{s_q} = c` (since `s ω_k - s_p ω_p - s_q ω_q = 0`) and satisfies detailed triadic energy conservation, whereas the printed `+` signs yield `2 s ω_k c² ≠ 0` at equipartition.
- **Formalized counterexample & sharp statement**:
  - Counterexample: `counterexample_eq64_sign` in [`KineticEquation.lean`](Papers/arxiv_2310_14640/KineticEquation.lean) evaluates the non-degenerate strongly anisotropic resonant triad `e_∥ = (0, 0, 1)`, `Ω₀ = 1`, `k = (30, 40, 5)`, `p = (30, 0, -3)`, `q = (0, 40, 8)`, `s = s_p = s_q = +1`, `θ_k = π / 2`, and `e ≡ 1`, where equation (63) gives `0` while the printed RHS of equation (64) is strictly positive.
  - Exact characterizations: `kineticEquation_integrand_eq` proves the exact equivalence between equation (63) and the corrected equation (64), while `kineticTriadIntegrand_equipartition` and `kineticTriadIntegrand_energy_conservation` prove Rayleigh–Jeans equipartition and three-leg energy conservation.

## Source & Attribution

- **Title**: *A multiple time scale approach for anisotropic inertial wave turbulence*
- **Author(s)**: Sebastien Galtier
- **Copyright**: Copyright © 2023 Sebastien Galtier (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.14640 (`arXiv:2310.14640v1`); arXiv physics.flu-dyn (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions, intermediate derivations, asymptotic long-time distributional limits, and kinetic-equation reductions from Sections 2–3 (`arxiv-v1.tex`, equations (1)–(64)) are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms.
- Section 1 (Introduction) and Section 4 (Discussion and conclusion) are physical commentary (aside from the dimensional Rossby-to-linear time-scale ratio `χ`, which defines no mathematical theorem); all mathematical derivations in Sections 2 and 3 are covered.
- Three statement discrepancies in the source preprint—concerning equation (8) (`|A_k^+|² + |A_k^-|² = 2 |uHat_k|²` prior to taking `k_∥ = 0`), the sign in equation (29c) (`L_{pkq}^{s_p s s_q}` vs. `L_{p,-q,k}^{s_p s_q s}`), and the signs of the `e_k e_q` and `e_k e_p` terms in equation (64)—are documented with compiling counterexamples and exact sharp formulations in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2310_14640.lean`](Papers/arxiv_2310_14640/): root entry module importing all five paper modules.
- [`Papers/arxiv_2310_14640/CanonicalVariables.lean`](Papers/arxiv_2310_14640/CanonicalVariables.lean): toroidal-poloidal decomposition, Fourier velocity/vorticity, linear Coriolis projection, inertial wave dispersion relation `ω_k`, canonical variables `A_k^s`, exact energy identity, three-wave resonance ratios, and local-interaction anisotropy (Sections 2.1–2.2, equations (1)–(12)).
- [`Papers/arxiv_2310_14640/WaveAmplitude.lean`](Papers/arxiv_2310_14640/WaveAmplitude.lean): exact and anisotropic nonlinear advection-stretching integrands, canonical reconstruction and symmetrization, anisotropic Coriolis projection, wave amplitude equation, coupling coefficient `L_{kpq}^{s s_p s_q}`, six coupling symmetries, and collinear / equal-wavenumber-equal-polarity vanishing laws (Section 2.3, equations (13)–(29f)).
- [`Papers/arxiv_2310_14640/MultipleTimeScale.lean`](Papers/arxiv_2310_14640/MultipleTimeScale.lean): multiple time scale `ε`-expansion, order-by-order hierarchy, oscillatory phase kernel `Δ(X, t)`, fast-time integrated ansatzes, and nested time-integral identities (Section 3, equations (31)–(42)).
- [`Papers/arxiv_2310_14640/OscillatoryAsymptotics.lean`](Papers/arxiv_2310_14640/OscillatoryAsymptotics.lean): distributional long-time limits (`t → +∞`) for `Δ(X, t)`, `Δ(X, t) Δ(-X, t) / t`, and the secular kernel `((Δ(X, t) - Δ(0, t)) / (i X)) / t` on compactly supported test functions (Sections 3.1–3.2, equations (47), (52), and (60)).
- [`Papers/arxiv_2310_14640/KineticEquation.lean`](Papers/arxiv_2310_14640/KineticEquation.lean): second-order and `n`-th order `T₁` asymptotic closures, `O(ε²)` fourth-order cumulant contractions, Cauchy principal-value cancellation between `k` and `-k`, `T₂` closure, triangle Law of Sines geometry, anisotropic kinetic equation, equipartition, and triadic energy conservation (Sections 3.1–3.2, equations (43)–(64)).

## Correspondence with Source Preprint

| Source Item (`arxiv-v1.tex`) | Lean Declaration(s) (`Papers.arxiv_2310_14640`) |
|:--- |:--- |
| Section 2.1, toroidal-poloidal Fourier fields & vorticity (Eqs. 1–4, lines 78–94) | `kPar`, `kPerpVec`, `waveNumberSq`, `waveNumber`, `kPerp`, `poloidalBasis`, `fourierVelocity`, `fourierVorticity`, `fourierVelocity_solenoidal`, `fourierVorticity_solenoidal`, `fourierVorticity_eq_I_mul_cross`, `norm_sq_fourierVelocity` |
| Section 2.1, linear Coriolis system, dispersion & canonical variables (Eqs. 5–9, lines 95–118) | `coriolisLinearProjection`, `inertialFreq`, `inertialFreq_sq`, `inertialWave_secondOrder_rel`, `Polarity`, `canonicalVar`, `psiHat_eq_sum_canonicalVar`, `phiHat_eq_sum_canonicalVar`, `norm_sq_canonicalVar_sum`, `norm_sq_canonicalVar_sum_of_kPar_zero`, `counterexample_eq8_when_kPar_ne_zero`, `canonicalVar_linear_ode` |
| Section 2.2, three-wave resonance & local anisotropy (Eqs. 10–12, lines 121–143) | `IsResonantTriad`, `resonantTriad_ratio_eq`, `local_interaction_anisotropy` |
| Section 2.3, exact & anisotropic nonlinear integrands (Eqs. 13–20, lines 151–215) | `complexDot`, `nonlinearTerm1Integrand`, `nonlinearTerm1Integrand_eq_dot_smul`, `nonlinearTerm1Anisotropic`, `nonlinearTerm2Integrand`, `nonlinearTerm2Integrand_eq_dot_smul`, `nonlinearTerm2Anisotropic`, `nonlinearCombinedAnisotropic`, `nonlinearTerm1Anisotropic_sub_nonlinearTerm2Anisotropic_of_kPar_zero`, `anisoPsiHat`, `anisoPhiHat`, `nonlinearCombinedAnisotropic_canonical`, `nonlinearCombinedAnisotropic_symm` |
| Section 2.3, anisotropic wave amplitude equation & symmetries (Eqs. 21–29f, lines 216–274) | `anisoInertialFreq`, `anisoCanonicalVar`, `anisoCoriolisProjection`, `kPerp_sq_sub_eq`, `canonicalVar_aniso_nonlinear_rhs`, `interactionAmplitude`, `hasDerivAt_interactionAmplitude`, `freqMismatch`, `couplingCoeff`, `waveAmplitude_integrand_eq`, `couplingCoeff_zero_left`, `couplingCoeff_swap_pq`, `couplingCoeff_swap_kp_of_resonantTriad`, `convTriad_aniso_ratio_eq`, `couplingCoeff_cyclic_conv`, `counterexample_eq29c_sign`, `couplingCoeff_neg_pol`, `couplingCoeff_neg_k`, `couplingCoeff_neg_all`, `couplingCoeff_eq_zero_of_collinear`, `couplingCoeff_eq_zero_of_eq_kPerp_eq_pol` |
| Section 3, multiple time scale expansion & phase integrals (Eqs. 31–42, lines 282–357) | `multiScaleExpand`, `multiScaleDeriv`, `multiScaleHierarchy`, `multiScaleDeriv_eq_of_hierarchy`, `multiScaleHierarchy_of_forall_eps`, `phaseDelta`, `phaseDelta_eq_div`, `hasDerivAt_phaseDelta`, `phaseDelta_neg`, `hasDerivAt_firstOrder_ansatz`, `hasDerivAt_secondOrder_ansatz`, `integral_phaseDelta_add_mul_exp`, `integral_phaseDelta_mul_exp`, `freqMismatch_sub_eq` |
| Sections 3.1–3.2, distributional limits of `Δ`, `Δ(X)Δ(-X)`, secular kernel (Eqs. 47, 52, 60) | `phaseDelta_eq_re_add_im`, `phaseDelta_mul_neg_eq_normSq`, `normSq_phaseDelta_eq_fejer`, `secularKernel`, `inv_mul_secularKernel_eq`, `tendsto_integral_mul_fejerSincKernel`, `tendsto_integral_phaseDelta_mul_neg`, `tendsto_integral_sin_div_mul`, `tendsto_integral_one_sub_cos_div_mul`, `tendsto_integral_phaseDelta`, `tendsto_integral_secularKernel` |
| Section 3.1, `T₁` closure & `n`-th order moment hierarchy (Eqs. 43–48, 56–58) | `secondMomentExpand_eq`, `anisoInertialFreq_neg`, `freqMismatch_neg_triad`, `freqMismatch_neg_triad_neg_pol`, `freqMismatch_neg_triad_eq_neg_iff`, `secondOrderEps1_eq`, `tendsto_inv_mul_integral_phaseDelta_eq_zero`, `firstClosure_T1_eq_zero`, `nthOrderMomentEps1`, `nthOrderEps1_eq`, `nthOrderClosure_T1_eq_zero` |
| Section 3.2, `T₂` closure & anisotropic kinetic equation (Eqs. 49–55, 59–64) | `secondOrderEps2_eq`, `fourthOrderGaussianExpand`, `b1_contraction_pair1_eq_zero`, `b1_contraction_pair23_eq`, `tendsto_inv_mul_prod_phaseDelta_eq_zero`, `b2_contraction_pair1_eq_zero`, `b2_contraction_pair23_eq`, `secularKernel_neg_eq_star`, `secularKernel_add_neg`, `b2_k_add_neg_k_eq`, `secular_closure_T2_eq`, `cross_perp_sq_eq_triAreaSq`, `triAreaSq_symm_add`, `exists_oppositeAngle_perp`, `kineticTriadIntegrand`, `kineticEquation_eq_kineticTriadIntegrand`, `kineticEquation_integrand_eq`, `counterexample_eq64_sign`, `kineticTriadIntegrand_equipartition`, `kineticTriadIntegrand_energy_conservation` |
