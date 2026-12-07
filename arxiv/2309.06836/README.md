# Advantages of the Kirkwood-Dirac Distribution Among General Quasi-Probabilities (`arXiv:2309.06836v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Advantages of the Kirkwood-Dirac distribution among general quasi-probabilities for finite-state quantum systems*
- **Author(s)**: Shun Umekawa, Jaeha Lee, Naomichi Hatano
- **Copyright**: Copyright © 2023 Shun Umekawa, Jaeha Lee, Naomichi Hatano (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.06836 (`arXiv:2309.06836v1`); DOI: https://doi.org/10.1093/ptep/ptae005; Prog. Theor. Exp. Phys. 2024(2) 023A02 (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository entry formalizes the mathematical definitions, constructions, propositions, lemmas, and corollaries of Sections 2–5 of `arXiv:2309.06836v1` in Lean 4 on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or open-conjecture assumptions.

- **Exact formalization scope**: All 17 numbered/named propositions, lemmas, and corollaries in `umekawa-lee-hatano.tex` (Sections 2–5) are proved inside `namespace Papers.arxiv_2309_06836`. Nine compiled-source formula repairs and explicit standing-hypothesis clarifications are documented under `## Formalization Notes` below.
- **Explanatory plots & asymptotic remarks**: Schematic figures (`figure1.eps`–`figure6.eps`), Section 6 physical discussion prose, and the asymptotic integral heuristic (`≃`) in Eq. (48) are outside the formal theorem scope; the formal content of Eq. (48)—coincidence `W_{z+} = W_{z-}`, non-distinguishability of `W`, and proof that `W_{z+}` is not any linear combination of Dirac deltas supported on the possible-value set `{(±1/2, ±1/2)}`—is proved rigorously.

## Canonical Upstream Carriers

- **Density matrices**: `Matrix.IsDensityMatrix` (`PaperLib.InformationTheory.QuantumEntropy.Gibbs`).
- **Distinct eigenvalues & orthogonal projections**: `Matrix.IsHermitian.eigenvalueFinset`, `Matrix.IsHermitian.eigenvalueProj`, `Matrix.IsHermitian.exp_complex_smul_eq_sum_eigenvalueProj` (`PaperLib.Analysis.Matrix.EigenvalueProjection`).
- **Tempered distributions, Fourier inverse, conjugation & support**: `𝓢'(EuclideanSpace ℝ (Fin n), ℂ)`, `𝓕⁻`, `TemperedDistribution.delta`, `Distribution.dsupport`, `Distribution.IsVanishingOn`, `TemperedDistribution.conjDist`, `TemperedDistribution.sum_smul_delta_eq_iff` (`Mathlib.Analysis.Distribution.{TemperedDistribution,Support}`, `PaperLib.Analysis.Distribution.FourierDelta`).
- **Spin-1/2 & `SU(2)`**: `TauCeti.pauli`, `TauCeti.pauliCoord` (`TauCeti.LinearAlgebra.Matrix.Pauli`), `TauCeti.SU2`, `TauCeti.SU2.toSO3` (`TauCeti.RepresentationTheory.SU2.Adjoint`), `Matrix.specialUnitaryGroup`.
- **Matrix exponential & rank**: `NormedSpace.exp` (`Mathlib.Analysis.Normed.Algebra.MatrixExponential`), `Matrix.rank` (`Mathlib.LinearAlgebra.Matrix.Rank`).

## Module Map

| Module | Paper Coverage | Key Formalized Results |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2309_06836/Defs.lean) | Subsecs. 2.1, 2.3 | `bornProb`, `bornDist`, `schwartzFunctionalCalculus`, `qjsd`, `qjpd`, `quantize`, `qjpd_apply_eq_trace_quantize`, `qjpd_eq_sum_delta_of_planeWave_sum` |
| [QuasiClassicalization.lean](Papers/arxiv_2309_06836/QuasiClassicalization.lean) | Subsecs. 2.1–2.3 | `kirkwoodDiracHashedOp`, `wignerHashedOp`, `sAlphaHashedOp`, `margenauHillHashedOp`, `bornJordanHashedOp`, `HasStandardMarginals2`, `qjpd_isRealDist_forall_iff_isHermitianQJSD`, `isHermitianQJSD_qjsd_iff_conjTranspose_neg`, `IsPossibleValue`, `IsStateDistinguishable` |
| [BlochSphere.lean](Papers/arxiv_2309_06836/BlochSphere.lean) | Subsec. 3.1, Eqs. 31–36, 78–79 | `pauliMat`, `spinHalf`, `blochVec`, `isDensityMatrix_iff_blochVec`, `rhoZPlus`, `rhoZMinus`, `rhoYPlus`, `unitaryExp_spinHalf_zero`, `unitaryExp_spinHalf_one` |
| [SpinHalfExamples.lean](Papers/arxiv_2309_06836/SpinHalfExamples.lean) | Subsec. 3.2, Eqs. 37–48, 51–54 | Closed-form `S_α`, `K`, `S_{1/2}`, `M_0`, `W`, and repaired `B` hashed operators (`bornJordanHashedOp_spinHalf_xy` + counterexample); `K_{z±}`, `S_{z±}`, `K_{y+}`, `S_{y+}`, and `W_{z+}=W_{z-}` |
| [SpinHalfKirkwoodDirac.lean](Papers/arxiv_2309_06836/SpinHalfKirkwoodDirac.lean) | Subsec. 3.3 | Prop. 3.1 (`dsupport_kirkwoodDiracDist2_spinHalf_xy_subset`), Prop. 3.2 (`isStateDistinguishable_kirkwoodDiracDist2_spinHalf_xy`), Lemma 3.1 (`exists_theta_phi_of_bloch_xy_plane`), Prop. 3.3 (`trace_spinHalf_two_eq_zero_iff_isRealDist`) |
| [SpinHalfAlternating.lean](Papers/arxiv_2309_06836/SpinHalfAlternating.lean) | Subsec. 3.4 | Alternating `SU(2)` product hashed operators `spinHalfHashedOpT1`–`T4` (repaired Eqs. 75–77 pairings) and support uniqueness `kirkwoodDirac_unique_of_dsupport_subset_spinHalfPossibleValues` |
| [SpinHalfNonHermitian.lean](Papers/arxiv_2309_06836/SpinHalfNonHermitian.lean) | Subsec. 3.4 | Lemma 3.2 (`isStateDistinguishable_qjpd_iff_qjsd_diag_ne`), Lemma 3.3 (`su2_diag_eq_iff_im_eq_zero`), Lemma 3.4 (`HasSpinHalfParity`), Prop. 3.4 (`isStateDistinguishable_qjpd_iff_not_isHermitianQJSD`, `isStateDistinguishable_qjpd_iff_exists_not_isRealDist`) |
| [SpinHalfOtherObservables.lean](Papers/arxiv_2309_06836/SpinHalfOtherObservables.lean) | Subsec. 3.5 | Unitary/scaling/shift symmetries, `canonicalObsB`, Eq. (109) repair and counterexample (`kdCanonicalCoeff_inv_b`, `kdCanonicalCoeff_inv_b_printed_counterexample`), `exists_so3_frame_of_cross_ne_zero`, Prop. 3.5 (`isStateDistinguishable_kirkwoodDiracDist2_of_not_commute`) |
| [SpinOne.lean](Papers/arxiv_2309_06836/SpinOne.lean) | Subsecs. 4.1–4.2 | `spinOne`, closed-form exponentials (`unitaryExp_spinOne_{zero,one,two}` + misprint refutations), Prop. 4.1 (`dsupport_kirkwoodDiracDist2_spinOne_xy_subset`), Prop. 4.2 (`rank_spinOneKDMatrix`, `isStateDistinguishable_kirkwoodDiracDist2_spinOne_xy`), Prop. 4.3 (`trace_spinOne_two_eq_zero_of_isRealDist` + converse counterexample) |
| [SpinOneOtherObservables.lean](Papers/arxiv_2309_06836/SpinOneOtherObservables.lean) | Subsec. 4.3 | `spinOneRep` (Eq. 145), `spinOneOfSO3_conj_spinOneRep`, repaired `18 × 8` affine matrix `spinOneOtherKDMatrix` (`rank = 8`) + Eqs. (150)–(151) refutations (`spinOneOtherKD_printed_errata_counterexample`), Prop. 4.4 (`isStateDistinguishable_kirkwoodDiracDist2_spinOne_of_not_commute`) |
| [FiniteState.lean](Papers/arxiv_2309_06836/FiniteState.lean) | Subsecs. 2.1, 3.2, 3.4, Sec. 5 | Marginal Born consistency (`qjpd_marginal_left_eq_sum_delta`, `sum_filter_planeWave_marginal_left_eq_bornProb`), Lie–Trotter (`tendsto_kirkwoodDiracPow_wignerHashedOp2`), `wignerDist2_spinHalf_xy_rhoZPlus_not_eq_sum_delta`, Prop. 5.1 (`kirkwoodDiracDist_eq_sum_delta` + product-ansatz counterexample), Prop. 5.2 & Cors. 5.1–5.2 (`card_eigenvalueFinset_ineq_of_isStateDistinguishable_kirkwoodDiracDist2`, `redSpinA`/`redSpinB` counterexample) |

## Formalization Notes

All references below are to the compiled source `umekawa-lee-hatano.tex` (`arXiv:2309.06836v1`). Each entry records an intermediate compiled formula repair or an explicit standing-hypothesis clarification made during formalization (with compiling counterexamples on genuine quantum states where applicable) under standard Lean axioms. All 17 main propositions, lemmas, and corollaries of the paper hold and are proved in full.

1. **Born–Jordan hashed operator off-diagonal signs (Subsection 3.2, Equation (41), `umekawa-lee-hatano.tex:458–466`)**:
   - The printed `(0, 1)` and `(1, 0)` real parts have `+ (sin(s/2)/(s/2)) sin(t/2)` and `- (sin(s/2)/(s/2)) sin(t/2)`.
   - Direct evaluation of `(1/2) ∫_{-1}^1 e^{-i((1-k)/2) s J₁} e^{-it J₂} e^{-i((1+k)/2) s J₁} dk` yields the opposite signs `-(sin(s/2)/(s/2)) sin(t/2)` at `(0, 1)` and `+(sin(s/2)/(s/2)) sin(t/2)` at `(1, 0)`, matching the `s → 0` boundary value `e^{-it J₂}` from Equation (36).
   - Formalized in [SpinHalfExamples.lean](Papers/arxiv_2309_06836/SpinHalfExamples.lean): repaired formulas `Papers.arxiv_2309_06836.bornJordanHashedOp_spinHalf_xy` (`s ≠ 0`) and `Papers.arxiv_2309_06836.bornJordanHashedOp_spinHalf_xy_zero_left` (`s = 0`); counterexample `Papers.arxiv_2309_06836.bornJordanHashedOp_spinHalf_xy_printed_counterexample` at `(s, t) = (π, π)` (`-2 / π ≠ 2 / π`).

2. **Exponent pairings in alternating unitary hashed operators (Subsection 3.4, Equations (75)–(77), `umekawa-lee-hatano.tex:825–836`)**:
   - In the definitions of the alternating `SU(2)` product families `T2`–`T4`, the printed formulas swap the phase-space variables `(s, t)` on several factors relative to `(J₁, J₂)`: Equation (75) (`T2`) ends with `e^{-i s b_n J₂} e^{-i t a_{n+1} J₁}` instead of `e^{-i t b_n J₂} e^{-i s a_{n+1} J₁}`; Equation (76) (`T3`) pairs `s` with `b_k J₂` and `t` with `a_k J₁` in every factor; and Equation (77) (`T4`) pairs `s` with `b_k J₂` and `t` with `a_k J₁` in its prefix factors before reverting to `e^{-i s a_n J₁} e^{-i t b_{n+1} J₂}` at the end.
   - As printed, setting `t = 0` or `s = 0` fails to reproduce the standard single-observable marginals `e^{-i s J₁}` and `e^{-i t J₂}` (and contradicts the subsequent `n = 1` Kirkwood–Dirac form `e^{-i t J₂} e^{-i s J₁}` at line 863). Consistently pairing `s` with `a_k J₁` and `t` with `b_k J₂` restores `HasStandardMarginals2 (spinHalf 0) (spinHalf 1)` whenever `∑ a_k = ∑ b_k = 1`.
   - Formalized in [SpinHalfAlternating.lean](Papers/arxiv_2309_06836/SpinHalfAlternating.lean): repaired definitions `Papers.arxiv_2309_06836.spinHalfHashedOpT2`, `Papers.arxiv_2309_06836.spinHalfHashedOpT3`, and `Papers.arxiv_2309_06836.spinHalfHashedOpT4`, with marginal consistency proved in `Papers.arxiv_2309_06836.hasStandardMarginals2_spinHalfHashedOpT2`–`T4` and parity/distinguishability proved in [SpinHalfNonHermitian.lean](Papers/arxiv_2309_06836/SpinHalfNonHermitian.lean).

3. **Explicit standing hypotheses in Proposition 3.4 (Subsection 3.4, Proposition 3.4, `umekawa-lee-hatano.tex:867–870`)**:
   - The printed statement of Proposition 3.4 omits the Subsection 3.4 standing assumptions on the hashed operator `H(s, t)` introduced in lines 820–840 and invoked through Lemmas 3.2–3.4 in the proof (lines 1027–1035).
   - For general hashed operators without these restrictions, non-Hermiticity of the QJSD does not imply state distinguishability: for instance, multiplying an `SU(2)` hashed operator with equal diagonal entries by a non-real phase (leaving `SU(2)`) or breaking off-diagonal sign-flip parity `H(-p) = σ₃ H(p) σ₃` can break QJSD Hermiticity while leaving `Q₁₁ = Q₂₂` (so `|z+⟩` and `|z-⟩` remain indistinguishable).
   - Formalized in [SpinHalfNonHermitian.lean](Papers/arxiv_2309_06836/SpinHalfNonHermitian.lean): `Papers.arxiv_2309_06836.isStateDistinguishable_qjpd_iff_not_isHermitianQJSD` and `Papers.arxiv_2309_06836.isStateDistinguishable_qjpd_iff_exists_not_isRealDist` make `Continuous H`, `∀ p, H p ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ`, `HasStandardMarginals2 (spinHalf 0) (spinHalf 1) H`, and `HasSpinHalfParity H` explicit, and instantiate them on the alternating families `T1`–`T4` in `Papers.arxiv_2309_06836.isStateDistinguishable_qjpd_spinHalfHashedOpT1_iff`–`T4_iff`.

4. **Linear inversion formula for `b` (Subsection 3.5, Equation (109), `umekawa-lee-hatano.tex:1121–1123`)**:
   - In the proof of Proposition 3.5, the printed inversion writes `b = (K^φ_{++} + K^φ_{-+} - 1) / sin φ - (K^φ_{++} + K^φ_{+-}) / tan φ`.
   - Substituting Equations (104)–(107) gives `K^φ_{++} + K^φ_{-+} = (1 - cos φ)/2 + a cos φ + b sin φ` with `a = K^φ_{++} + K^φ_{+-}`, so the constant subtracted in the first numerator is `(1 - cos φ) / 2` rather than `1`.
   - Formalized in [SpinHalfOtherObservables.lean](Papers/arxiv_2309_06836/SpinHalfOtherObservables.lean): repaired inversion `Papers.arxiv_2309_06836.kdCanonicalCoeff_inv_b`; counterexample `Papers.arxiv_2309_06836.kdCanonicalCoeff_inv_b_printed_counterexample` at `φ = π / 3` on the genuine spin-1/2 state `rhoZMinus` (`a = b = c = 0`), where the printed expression evaluates to `-√3 / 2 ≠ 0`.

5. **`(3, 3)` entry of `exp(-i s J₁^{(1)})` (Subsection 4.2, Equation (113), `umekawa-lee-hatano.tex:1189–1196`)**:
   - In the proof of Proposition 4.1, line 1194 prints `(1/2) ((1/2)(e^{-is} + e^{is}) - 1)` in the `(3, 3)` entry of `e^{-i s J₁^{(1)}}`.
   - Spectral expansion gives `(1/2) ((1/2)(e^{-is} + e^{is}) + 1)` (matching the `(1, 1)` entry and `e^0 = I`).
   - Formalized in [SpinOne.lean](Papers/arxiv_2309_06836/SpinOne.lean): repaired formulas `Papers.arxiv_2309_06836.unitaryExp_spinOne_zero` and `Papers.arxiv_2309_06836.unitaryExp_spinOne_zero_trig`; counterexample `Papers.arxiv_2309_06836.unitaryExp_spinOne_zero_printed_counterexample` at `s = 0` (`0 ≠ 1`).

6. **Prefactor and `(3, 3)` entry of `exp(-i t J₂^{(1)})` (Subsection 4.2, Equation (114), `umekawa-lee-hatano.tex:1197–1204`)**:
   - In the proof of Proposition 4.1, line 1198 prints an overall matrix prefactor `1/4` and line 1202 prints `(1/2)(e^{-it} + e^{it}) - 1` in the `(3, 3)` entry.
   - Spectral expansion yields overall prefactor `1/2` and `(3, 3)` inner term `(1/2)(e^{-it} + e^{it}) + 1` (which Equations (116)–(124) already use when computing `e^{-is J₁^{(1)}} e^{-it J₂^{(1)}}`).
   - Formalized in [SpinOne.lean](Papers/arxiv_2309_06836/SpinOne.lean): repaired formulas `Papers.arxiv_2309_06836.unitaryExp_spinOne_one` and `Papers.arxiv_2309_06836.unitaryExp_spinOne_one_trig`; counterexample `Papers.arxiv_2309_06836.unitaryExp_spinOne_one_printed_counterexample` at `t = 0` (`1/2 ≠ 1` in `(1, 1)` and `0 ≠ 1` in `(3, 3)`).

7. **Spin-1 `su(2)` observable parametrization (Subsection 4.3, Equation (145), `umekawa-lee-hatano.tex:1386–1390`)**:
   - In the proof of Proposition 4.4, Equation (145) prints `A = ∑_{i=1}^3 a_i σ_i` with `a_i ∈ ℝ` and `∑_{i=1}^3 a_i = 1`, writing the `2 × 2` Pauli matrices `σ_i` rather than the `3 × 3` spin-1 generators `J_i^{(1)}` and adding an unintended affine-sum constraint `∑_{i=1}^3 a_i = 1` (which contradicts the reduction to `J_3^{(1)} cos φ + J_1^{(1)} sin φ` in Equation (146)).
   - Matching the statement of Proposition 4.4 ("any non-commutative pair of observables in the spin 1 representation of `su(2)`") and Equation (146), the formalization takes arbitrary real linear combinations `spinOneRep u = ∑ i : Fin 3, (u i : ℂ) • spinOne i` for `u : Fin 3 → ℝ`.
   - Formalized in [SpinOneOtherObservables.lean](Papers/arxiv_2309_06836/SpinOneOtherObservables.lean): `Papers.arxiv_2309_06836.spinOneRep`, `Papers.arxiv_2309_06836.isStateDistinguishable_kirkwoodDiracDist2_spinOne_of_not_commute`, and the identity-shifted extension `Papers.arxiv_2309_06836.isStateDistinguishable_kirkwoodDiracDist2_spinOne_affine_of_not_commute`.

8. **Affine system `K^{φ(1)} = T^φ ρ + K₀^φ` (Subsection 4.3, Equations (150)–(151), `umekawa-lee-hatano.tex:1429–1476`)**:
   - In the proof of Proposition 4.4: (a) the offset vector `K₀^φ` places `C₀ = cos² φ` in 0-based row `9` (`Im K^{(1)}_{00}`) rather than row `8` (`Re K^{(1)}_{00}`); (b) all nine imaginary-part rows of `T^φ` (0-based indices `1, 3, 5, 7, 9, 11, 13, 15, 17`) have negated signs relative to the density-matrix parametrization `ρ` of Equation (125); and (c) row `14` (`Re K^{(1)}_{-0}`), column `h` writes `+Q₊` instead of `-Q₊`.
   - Formalized in [SpinOneOtherObservables.lean](Papers/arxiv_2309_06836/SpinOneOtherObservables.lean): repaired system `Papers.arxiv_2309_06836.spinOneOtherKDMatrix`, `Papers.arxiv_2309_06836.spinOneOtherKDOffset`, `Papers.arxiv_2309_06836.spinOneOtherKDRowVec_eq_mulVec`, `Papers.arxiv_2309_06836.spinOneOtherKDLeftInv_mul_spinOneOtherKDMatrix`, and `Papers.arxiv_2309_06836.rank_spinOneOtherKDMatrix`; counterexample `Papers.arxiv_2309_06836.spinOneOtherKD_printed_errata_counterexample` refuting all three discrepancies on genuine three-state density matrices (`(1/3) I` at `φ = 0`, `|ψ₁⟩⟨ψ₁|` with `ψ₁ = ![1/√2, i/√2, 0]` at `φ = π/2`, and `|ψ₂⟩⟨ψ₂|` with `ψ₂ = ![0, 1/√2, 1/√2]` at `φ = π/2`).

9. **Product ansatz in the `n`-observable Kirkwood-Dirac distribution (Subsection 5.1, Equation (165), `umekawa-lee-hatano.tex:1560–1563`)**:
   - In the proof of Proposition 5.1, Equation (165) writes `K^{A_1,...,A_n}_ρ(x_1,...,x_n) = ∏_{k=1}^n ∑_{l=1}^N c_{kl} δ(x_k - α_{kl})` with `∏_{k=1}^n ∑_{l=1}^N c_{kl} = 1`.
   - Expanding `Tr[(∏_{k=1}^n E_{A_k}(α_k)) ρ]` over all eigenvalue tuples `(α₁, ..., αₙ)` yields a general linear combination `∑_α Tr[(∏_k E_{A_k}(α_k)) ρ] δ_α` of tensor-product Dirac deltas summing to `Tr[ρ] = 1`; the printed factorized rank-1 product ansatz does not represent general non-commuting weights.
   - Formalized in [FiniteState.lean](Papers/arxiv_2309_06836/FiniteState.lean): repaired expansion `Papers.arxiv_2309_06836.kirkwoodDiracDist_eq_sum_delta`, `Papers.arxiv_2309_06836.dsupport_kirkwoodDiracDist_subset`, `Papers.arxiv_2309_06836.isVanishingOn_kirkwoodDiracDist`, and `Papers.arxiv_2309_06836.sum_kirkwoodDiracCoeff_eq_trace`; counterexample `Papers.arxiv_2309_06836.kirkwoodDirac_product_ansatz_counterexample` showing no product coefficients reproduce `kirkwoodDiracDist2 (spinHalf 0) (spinHalf 1) rhoZPlus`.

## Verification

Verified under `module` and `warningAsError = true` using:

- `lake build`
- `lake exe runLinter --no-build`
- `lake env .lake/build/bin/module-system Papers.arxiv_2309_06836`
