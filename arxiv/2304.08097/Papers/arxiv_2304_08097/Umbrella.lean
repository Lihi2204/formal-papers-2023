module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arindam Chakraborty, "Bi-orthogonal spinors
   associated to T -pseudo-Hermitian Rashba Hamiltonian : Time reversal in Clifford Algebra
   Cl3(R) and Pseudo-Supersymmetry", arXiv:2304.08097 (v1), https://arxiv.org/abs/2304.08097.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08097.CliffordBasic
public import Papers.arxiv_2304_08097.BiorthogonalSystem
public import Papers.arxiv_2304_08097.GalileiGroup
public import Papers.arxiv_2304_08097.LevyLeblond
public import Papers.arxiv_2304_08097.RashbaHamiltonian
public import Papers.arxiv_2304_08097.TimeReversalClifford
public import Papers.arxiv_2304_08097.RashbaSpectrum
public import Papers.arxiv_2304_08097.RashbaBiorthogonal
public import Papers.arxiv_2304_08097.FourierCompleteness
public import Papers.arxiv_2304_08097.SUSYPseudoSUSY

/-!
# Formalization of `arXiv:2304.08097v1`

Umbrella module exporting the Lean 4 formalization of Arindam Chakraborty,
*Bi-orthogonal spinors associated to $\mathcal{T}$-pseudo-Hermitian Rashba Hamiltonian :
Time reversal in Clifford Algebra $Cl_3(\mathbb{R})$ and Pseudo-Supersymmetry*
(`arXiv:2304.08097v1`, April 2023), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Module map

- `Papers.arxiv_2304_08097.CliffordBasic`: Section 2 Clifford algebra $Cl_3(\mathbb{R})$,
  Pauli representation, exterior/quaternion isomorphisms, and $\gamma$-deformed generators.
- `Papers.arxiv_2304_08097.BiorthogonalSystem`: Section 2 bi-orthogonal pairs in $\mathbb{C}^2$,
  Hermitian transformations, $\gamma$-deformed Pauli outer-product construction, and Auerbach's
  theorem.
- `Papers.arxiv_2304_08097.GalileiGroup`: Section 3 Galilei group $G(1,3)$, homogeneous Galilei
  group $HG(1,3)$, semidirect products, and Galilean covariance of the 3D free Schrödinger
  equation.
- `Papers.arxiv_2304_08097.LevyLeblond`: Section 3 Lévy-Leblond $4 \times 4$ linearization,
  five-index anticommutation relations, coupled spinor lift, and $\gamma$-deformed extension.
- `Papers.arxiv_2304_08097.RashbaHamiltonian`: Section 4 generalized Clifford momentum,
  contraction/exterior product, $4 \times 4$ block decoupling, 2D/3D non-Hermitian Rashba
  Hamiltonians $R^\pm_{\pm\gamma}$, and magnetic-field Zeeman extension.
- `Papers.arxiv_2304_08097.TimeReversalClifford`: Section 6.1 fermionic time reversal
  $\mathcal{T}$ (Theorem 5, Theorem 6) and Section 6.2 Clifford involutions, spinor left ideal
  $\mathcal{S}$, basis flip $\flat$, division ring $\mathcal{R}$, forms $\mathcal{C}_1,
  \mathcal{C}_2$, and invariance groups.
- `Papers.arxiv_2304_08097.RashbaSpectrum`: Section 5 eigenvalues, two-parameter bi-orthogonal
  eigenspinors, phase reflection laws (Remark 6), Proposition 2 Rashba $\mathcal{C}_1,
  \mathcal{C}_2$ bi-orthogonality, planar spin vector (Remark 7), and bi-orthogonal continuity law
  (Remark 8).
- `Papers.arxiv_2304_08097.RashbaBiorthogonal`: Section 5 Proposition 1, projection operators
  $\Pi_1^+, \Pi_2^+$, negative-momentum plane-wave eigenspinors, Brody associated states (Remark 9),
  and Section 6.1 Inference 1.
- `Papers.arxiv_2304_08097.FourierCompleteness`: Section 5 translation eigenfunctions, symmetric
  2D Fourier inversion, spectral translation formula, Plancherel theorem, Gelfand triple, and
  finite-dimensional unitary eigenbasis completeness.
- `Papers.arxiv_2304_08097.SUSYPseudoSUSY`: Section 6.1 $\mathcal{T}$-pseudo-Hermiticity of
  $R^\pm_{\pm\gamma}$, Section 6.2.1 time-reversal of $\wp_\gamma^{A,B}$, and Section 7 SUSY and
  Mostafazadeh pseudo-SUSY structure.
-/

public section

namespace Papers.arxiv_2304_08097

end Papers.arxiv_2304_08097
