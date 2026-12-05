# Giant Gravitons and Non-Conformal Vacua in Twisted Holography

Lean 4 formalization of the mathematical constructions, matrix identities, variational equations,
and geometric patch formulas in Kasia Budzik, *Giant Gravitons and non-conformal vacua in twisted
holography* (`arXiv:2310.16721v1`).

## Source & Attribution

- **Title**: *Giant Gravitons and non-conformal vacua in twisted holography*
- **Author(s)**: Kasia Budzik
- **Copyright**: Copyright © 2023 Kasia Budzik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.16721 (`arXiv:2310.16721v1`); arXiv hep-th (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations in this formalization are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) using Mathlib's matrix, special linear group
(`Matrix.SpecialLinearGroup (Fin 2) ℂ`), complex analysis, and series libraries:

- **Symplectic boson determinants and saddle-point equations (Section 2.1 & Section 2.3.2)**:
  Formalizes `Z(u; z) = X + u Y`, the gauge-invariant determinant operator
  `D(m; u; z) = det(m + Z(u; z))`, the large-`N` effective action `S[ρ]`, its exact complex
  directional derivatives with respect to diagonal (`∂S/∂mᵢ = (ρ⁻¹)ᵢᵢ`) and off-diagonal entries,
  and the equivalence between the componentwise off-diagonal saddle-point equations and the matrix
  commutator equation `[ζ, ρ] + [μ, ρ⁻¹] = 0`.
- **Spectral curve matrix pencil and `SL(2, ℂ)` locus (Section 2.2)**:
  Formalizes the commuting matrix pencil `B(a) = a μ - ρ`, `C(a) = a ζ + ρ⁻¹`,
  `D(a) = a ζ μ + ρ⁻¹ μ - ζ ρ`, proves pairwise commutativity on the saddle locus, establishes
  the deformed-conifold matrix identity `a D(a) - B(a) C(a) = 1`, proves that every simultaneous
  eigenvalue tuple `(a, b, c, d)` lies in `SL(2, ℂ)` (`a d - b c = 1`), verifies the large-`a`
  asymptotic limits `a⁻¹ B(a) → μ` and `a⁻¹ C(a) → ζ`, and provides a concrete non-diagonal
  `2 × 2` saddle-point witness.
- **Single-trace observables, determinant modifications, and brane excitations (Sections 2.3.1 & 2.3.3)**:
  Formalizes the saddle-point single-trace observable `-N Tr((-ρ⁻¹ (μ - u)(ζ - z)⁻¹)ⁿ)`,
  Jacobi's first-order determinant variation `Tr(adj(X) W) = d/dt|_{t=0} det(X + t W)` modeling
  polarized determinant modifications, the global `sl(2, ℂ)` symmetry generators acting on `(X, Y)`,
  and the Giant Graviton brane deformations `g + δg` inside `SL(2, ℂ)`.
- **Backreacted patch gluing and Coulomb-branch geometries (Sections 1.3 & 3.1)**:
  Formalizes the backreacted `SL(2, ℂ)` holomorphic patch coordinates, transition functions
  `ã_c / ã_b = exp(1 / (b c))` and `d̃_c / d̃_b = exp(-1 / (b c))`, and gluing relation
  `ã_b d̃_b = 1 + b c`; the `2^n` multi-center patch Čech 1-cocycle `z_I - z_{I'}`; the convergent
  double geometric/Laurent expansion of `z_0 - z_∞` for `‖xᵢ‖ < ‖x‖` and `‖yᵢ‖ < ‖y‖`; recovery of
  the deformed conifold `w_0 y - w_∞ x = 1` in the coincident limit; and the block-diagonal
  single-trace expectation value `Tr(X^k Y^l) = ∑ i, Nᵢ xᵢ^k yᵢ^l`.

Path-integral heuristics and unformalized physical motivation (such as Grassmann-fermion
Hubbard-Stratonovich path integrals in Section 2.1 and BCOV Witten-diagram integrals in
Sections 2.3.1–2.3.2) are represented through their explicit matrix, variational, and geometric
statements above.

## Module Structure

| Module | Paper Section(s) | Summary of Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2310_16721.lean` | All | Root module re-exporting all submodules |
| `Papers/arxiv_2310_16721/SaddleAndSpectralCurve.lean` | §2.1, §2.2, §2.3.2 | Determinant operators, `S[ρ]` derivatives, `[ζ, ρ] + [μ, ρ⁻¹] = 0`, commuting pencil `B(a), C(a), D(a)`, `SL(2, ℂ)` locus, large-`a` asymptotics, `2 × 2` saddle witness |
| `Papers/arxiv_2310_16721/DeterminantModifications.lean` | §2.3.1, §2.3.3 | Single-trace saddle observable, Jacobi determinant variation `Tr(adj(X) W)`, `sl(2, ℂ)` generators, `SL(2, ℂ)` Giant Graviton brane deformations |
| `Papers/arxiv_2310_16721/NonConformalVacua.lean` | §1.3, §3.1 | Backreacted `SL(2, ℂ)` patch transitions, `2^n` patch Čech 1-cocycle, double Laurent series expansion, `w_0 y - w_∞ x = 1`, block-diagonal vacuum traces |
