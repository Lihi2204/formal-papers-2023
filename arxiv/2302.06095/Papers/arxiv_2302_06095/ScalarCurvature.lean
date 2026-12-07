module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. N. Storchak, "On the geometric
   representation of the path integral reduction Jacobian in the path integral for interacting
   systems: The case of dependent coordinates in the description of reduced motion on the orbit
   space", arXiv:2302.06095 (v2), https://arxiv.org/abs/2302.06095. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_06095.CovariantOrbitMetric
public import Papers.arxiv_2302_06095.ManifoldBridge
public import Papers.arxiv_2302_06095.O3Errata
public import Papers.arxiv_2302_06095.O3Witness
import Mathlib.Algebra.Order.Star.Real
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Prod
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace

/-!
# Scalar Curvature of $\tilde{\mathcal P}$, Reduction Jacobian $\tilde J$, and Joint Non-Vacuity

This module derives the main scalar-curvature decomposition (`curvat_itog`, `main.tex` line 1448),
the geometric representation of the path-integral reduction Jacobian integrand $\tilde J$ and $J$
(`main.tex` lines 438, 1466), the reduced Kolmogorov and Schrödinger Hamiltonians (`main.tex` lines
458, 1473), the Section 4 intrinsic Riemannian product-manifold moving-frame scalar-curvature
corollary (`main.tex` line 1478), and joint non-vacuity instantiations on genuine compact
semisimple $O(3)$ charts (`o3GaugeSlice` at `o3BasePoint` and `o3FlatSlice` at `o3CounterPoint`),
all proved under standard Lean axioms.

## Main declarations

- `sum_horizMetricInv_checkRicciRemainder_simplified`:
  simplified horizontal remainder $h^{\tilde A \tilde C} \check R'_{\tilde A \tilde C}$.
- `sum_horizMetricInv_checkRicciRemainder_add_orbit`:
  combined horizontal + orbit remainder contraction.
- `sum_nonholonomicMetricPseudoInv_mul_checkRicci_eq`,
  `sum_nonholonomicMetricPseudoInv_mul_checkRicci_eq_closed`,
  `sum_nonholonomicMetricPseudoInv_checkRicci_blocks_eq_closed`:
  Main Theorem 1 (`curvat_itog`, `main.tex` line 1448).
- `scalarCurvature_eq_add_reducedJacobianTilde`,
  `reducedJacobianTilde_eq_scalarCurvature_sub`, `reducedJacobian_eq_scalarCurvature`,
  `reducedKolmogorovOp_eq_scalarCurvature`, `reducedHamiltonian_eq_scalarCurvature`:
  Main Theorem 2 (Section 4 geometric representation, `main.tex` lines 438, 458, 1466–1473).
- `nonholonomicScalarCurvature_prod_vectorSpace`,
  `checkScalarCurvature_prod_constPosDefMatrix_apply`:
  Section 4 product-manifold scalar-curvature corollaries (`main.tex` line 1478).
- `o3GaugeSlice_isUnimodular`, `o3BasePoint_scalarCurvature_eq_closed`,
  `o3BasePoint_reducedHamiltonian_eq_scalarCurvature`,
  `o3CounterPoint_scalarCurvature_and_mixed_traces`:
  joint non-vacuity instantiations on $O(3)$ gauge slices.

## Source correspondence

- `main.tex` (`arXiv:2302.06095v2`):
  Section 2 (lines 438–465), Section 3.3 (lines 1396–1458), Section 4 (lines 1462–1479).

## Formalization notes

- None in this file (see `KillingAndSigma.lean`, `O3Witness.lean`, `RicciBlocks.lean`,
  `RicciRemaindersBlocks.lean`, and `O3Errata.lean` for verified discrepancies in `main.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06095

open scoped ContDiff Manifold Matrix Matrix.Norms.Operator
open Bundle CovariantDerivative Filter Manifold Matrix TauCeti Topology VectorField

section ScalarCurvature

variable {E_G : Type*} [NormedAddCommGroup E_G] [NormedSpace ℝ E_G] [FiniteDimensional ℝ E_G]
  {H_G : Type*} [TopologicalSpace H_G] {I_G : ModelWithCorners ℝ E_G H_G}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H_G G] [Group G] [LieGroup I_G ∞ G]
  {nP nV nG : ℕ}

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### 1. Main Theorem 1: Total scalar curvature $\check R_{\tilde{\mathcal P}}$ (`curvat_itog`)
-/

/-- Simplified horizontal remainder contraction on `fullDomain S` for unimodular `G`:
$h^{\tilde A \tilde C} \check R'_{\tilde A \tilde C} =
\frac12 h^{\tilde E \tilde C} \sigma_{\tilde E \tilde C} -
\frac12 h^{\tilde B \tilde C} {}^{\mathrm H}\Gamma^{\tilde E}_{\tilde B \tilde C} \sigma_{\tilde E}
+ \|j\|^2 + \frac12 \mathscr F^2$. -/
theorem sum_horizMetricInv_checkRicciRemainder_simplified
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (∑ A : Idx nP nV, ∑ C : Idx nP nV,
        horizMetricInv S x A C * checkRicciRemainder S x a A C) =
      (1 / 2 : ℝ) * ∑ E : Idx nP nV, ∑ C : Idx nP nV,
        horizMetricInv S x E C * pderiv E (fun y ↦ sigmaDeriv S y C) x -
      (1 / 2 : ℝ) * ∑ B : Idx nP nV, ∑ C : Idx nP nV, ∑ E : Idx nP nV,
        horizMetricInv S x B C * horizChristoffel S x E B C * sigmaDeriv S x E +
      secondFundFormSq S x +
      (1 / 2 : ℝ) * mechCurvSq S x := by
  rw [sum_horizMetricInv_checkRicciRemainder S hx a,
    sum_horizMetricInv_mul_horizDeriv_twistedMetric_sq_left S hx a]

/-- Combined remainder contraction (`main.tex` lines 1396–1445) on `fullDomain S` for unimodular
`G`: $h^{\tilde A \tilde C} \check R'_{\tilde A \tilde C} +
\tilde d^{\alpha\beta} \check R'_{\alpha\beta} =
\frac14 \mathscr F^2 + \|j\|^2 + \triangle^{\mathrm H}_{\tilde\Sigma} \sigma +
\frac14 \langle \partial\sigma, \partial\sigma \rangle_{\tilde\Sigma}$. -/
theorem sum_horizMetricInv_checkRicciRemainder_add_orbit
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (∑ A : Idx nP nV, ∑ C : Idx nP nV,
        horizMetricInv S x A C * checkRicciRemainder S x a A C) +
      (∑ α : Fin nG, ∑ β : Fin nG,
        twistedMetricInv S.basis (orbitMetricInv S x) a α β *
          checkRicciRemainderOrbit S x a α β) =
      (1 / 4 : ℝ) * mechCurvSq S x +
      secondFundFormSq S x +
      horizLaplacian S (logDetOrbit S) x +
      (1 / 4 : ℝ) * sigmaGradSq S x := by
  rw [sum_horizMetricInv_checkRicciRemainder_simplified S hx a,
    sum_twistedMetricInv_checkRicciRemainderOrbit_simplified S hx a, horizLaplacian_def]
  have h1 : (∑ A : Idx nP nV, ∑ B : Idx nP nV,
        horizMetricInv S x A B * pderiv A (pderiv B (logDetOrbit S)) x) =
      ∑ E : Idx nP nV, ∑ C : Idx nP nV,
        horizMetricInv S x E C * pderiv E (fun y ↦ sigmaDeriv S y C) x :=
    Finset.sum_congr rfl fun E _ ↦ Finset.sum_congr rfl fun C _ ↦ by
      simp only [sigmaDeriv_def]
  have h2 : (∑ B : Idx nP nV, ∑ M : Idx nP nV, ∑ R : Idx nP nV,
        horizMetricInv S x B M * horizChristoffel S x R B M * pderiv R (logDetOrbit S) x) =
      ∑ B : Idx nP nV, ∑ M : Idx nP nV, ∑ R : Idx nP nV,
        horizMetricInv S x B M * horizChristoffel S x R B M * sigmaDeriv S x R := by
    simp only [sigmaDeriv_def]
  rw [h1, h2]; ring

/-- **Main Theorem 1** (orbit-curvature form, `main.tex` line 1448): on `fullDomain S` for a
unimodular Lie group `G`, the total nonholonomic scalar curvature decomposes as
$\check G^{\mathscr A \mathscr C} \check R_{\mathscr A \mathscr C} =
{}^{\mathrm H}R_{\tilde\Sigma} + R_{\mathcal G}(a) + \frac14 \mathscr F^2 + \|j\|^2 +
\triangle^{\mathrm H}_{\tilde\Sigma} \ln d +
\frac14 \langle \partial\sigma, \partial\sigma \rangle_{\tilde\Sigma}$. -/
theorem sum_nonholonomicMetricPseudoInv_mul_checkRicci_eq
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (∑ A : BundleIdx nP nV nG, ∑ C : BundleIdx nP nV nG,
        nonholonomicMetricPseudoInv S x a A C * checkRicci S x a A C) =
      horizScalarCurv S x +
      orbitScalarCurv S.basis (orbitMetric S x) (orbitMetricInv S x) a +
      (1 / 4 : ℝ) * mechCurvSq S x +
      secondFundFormSq S x +
      horizLaplacian S (logDetOrbit S) x +
      (1 / 4 : ℝ) * sigmaGradSq S x := by
  rw [sum_nonholonomicMetricPseudoInv_mul_checkRicci S hx a, add_assoc, add_assoc,
    sum_horizMetricInv_checkRicciRemainder_add_orbit S hx a]
  ring

/-- **Main Theorem 1** (`curvat_itog`, `main.tex` line 1448): closed-form orbit-scalar-curvature
version independent of the group variable `a : G` on `fullDomain S` for unimodular `G`:
$\check G^{\mathscr A \mathscr C} \check R_{\mathscr A \mathscr C} =
{}^{\mathrm H}R_{\tilde\Sigma} + R_{\mathcal G} + \frac14 \mathscr F^2 + \|j\|^2 +
\triangle^{\mathrm H}_{\tilde\Sigma} \ln d +
\frac14 \langle \partial\sigma, \partial\sigma \rangle_{\tilde\Sigma}$. -/
theorem sum_nonholonomicMetricPseudoInv_mul_checkRicci_eq_closed
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (∑ A : BundleIdx nP nV nG, ∑ C : BundleIdx nP nV nG,
        nonholonomicMetricPseudoInv S x a A C * checkRicci S x a A C) =
      horizScalarCurv S x +
      orbitScalarCurvClosed S.basis (orbitMetric S x) (orbitMetricInv S x) +
      (1 / 4 : ℝ) * mechCurvSq S x +
      secondFundFormSq S x +
      horizLaplacian S (logDetOrbit S) x +
      (1 / 4 : ℝ) * sigmaGradSq S x := by
  have hxP : coordP x ∈ S.domain := (mem_fullDomain S x).mp hx
  have hd : (orbitMetric S x).IsSymm := Matrix.ext fun i j ↦ orbitMetric_symm S hxP j i
  have hdInv : (orbitMetricInv S x).IsSymm := Matrix.ext fun i j ↦ orbitMetricInv_symm S hxP j i
  rw [sum_nonholonomicMetricPseudoInv_mul_checkRicci_eq S hx a,
    orbitScalarCurv_eq_closed S.basis hd hdInv (orbitMetricInv_mul_orbitMetric S hxP) a]

/-- Five-block corollary of `sum_nonholonomicMetricPseudoInv_mul_checkRicci_eq_closed`
(`main.tex` lines 1208 and 1448). -/
theorem sum_nonholonomicMetricPseudoInv_checkRicci_blocks_eq_closed
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (∑ A : Fin nP, ∑ C : Fin nP, horizMetricInv S x (Sum.inl A) (Sum.inl C) *
        checkRicci S x a (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inl C))) +
      (∑ A : Fin nP, ∑ b : Fin nV, horizMetricInv S x (Sum.inl A) (Sum.inr b) *
        checkRicci S x a (Sum.inl (Sum.inl A)) (Sum.inl (Sum.inr b))) +
      (∑ b : Fin nV, ∑ A : Fin nP, horizMetricInv S x (Sum.inr b) (Sum.inl A) *
        checkRicci S x a (Sum.inl (Sum.inr b)) (Sum.inl (Sum.inl A))) +
      (∑ c : Fin nV, ∑ b : Fin nV, horizMetricInv S x (Sum.inr c) (Sum.inr b) *
        checkRicci S x a (Sum.inl (Sum.inr c)) (Sum.inl (Sum.inr b))) +
      (∑ α : Fin nG, ∑ β : Fin nG, twistedMetricInv S.basis (orbitMetricInv S x) a α β *
        checkRicci S x a (Sum.inr α) (Sum.inr β)) =
      horizScalarCurv S x +
      orbitScalarCurvClosed S.basis (orbitMetric S x) (orbitMetricInv S x) +
      (1 / 4 : ℝ) * mechCurvSq S x +
      secondFundFormSq S x +
      horizLaplacian S (logDetOrbit S) x +
      (1 / 4 : ℝ) * sigmaGradSq S x := by
  rw [← sum_nonholonomicMetricPseudoInv_eq_blocks,
    sum_nonholonomicMetricPseudoInv_mul_checkRicci_eq_closed S hx a]

/-! ### 2. Main Theorem 2: Geometric representation of $\tilde J$, $J$, and $\hat H_{\tilde\Sigma}$
-/

/-- **Main Theorem 2** (Section 4, `main.tex` line 1466): scalar-curvature decomposition in terms
of the geometric reduction-Jacobian factor `reducedJacobianTilde S x` ($\tilde J$):
$\check G^{\mathscr A \mathscr C} \check R_{\mathscr A \mathscr C} =
{}^{\mathrm H}R_{\tilde\Sigma} + R_{\mathcal G} + \frac14 \mathscr F^2 + \|j\|^2 + \tilde J$. -/
theorem scalarCurvature_eq_add_reducedJacobianTilde
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    (∑ A : BundleIdx nP nV nG, ∑ C : BundleIdx nP nV nG,
        nonholonomicMetricPseudoInv S x a A C * checkRicci S x a A C) =
      horizScalarCurv S x +
      orbitScalarCurvClosed S.basis (orbitMetric S x) (orbitMetricInv S x) +
      (1 / 4 : ℝ) * mechCurvSq S x +
      secondFundFormSq S x +
      reducedJacobianTilde S x := by
  rw [sum_nonholonomicMetricPseudoInv_mul_checkRicci_eq_closed S hx a, reducedJacobianTilde_def]
  ring

/-- Geometric representation of $\tilde J$ (`main.tex` line 1466):
$\tilde J = \check R_{\tilde{\mathcal P}} - {}^{\mathrm H}R_{\tilde\Sigma} - R_{\mathcal G} -
\frac14 \mathscr F^2 - \|j\|^2$. -/
theorem reducedJacobianTilde_eq_scalarCurvature_sub
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G) :
    reducedJacobianTilde S x =
      (∑ A : BundleIdx nP nV nG, ∑ C : BundleIdx nP nV nG,
        nonholonomicMetricPseudoInv S x a A C * checkRicci S x a A C) -
      horizScalarCurv S x -
      orbitScalarCurvClosed S.basis (orbitMetric S x) (orbitMetricInv S x) -
      (1 / 4 : ℝ) * mechCurvSq S x -
      secondFundFormSq S x := by
  linarith [scalarCurvature_eq_add_reducedJacobianTilde S hx a]

/-- Geometric representation of the path-integral reduction-Jacobian integrand $J$ (`main.tex`
lines 438 and 1466). -/
theorem reducedJacobian_eq_scalarCurvature
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (μSq κ : ℝ) :
    reducedJacobian S μSq κ x =
      -(1 / 8 : ℝ) * μSq * κ *
        ((∑ A : BundleIdx nP nV nG, ∑ C : BundleIdx nP nV nG,
            nonholonomicMetricPseudoInv S x a A C * checkRicci S x a A C) -
          horizScalarCurv S x -
          orbitScalarCurvClosed S.basis (orbitMetric S x) (orbitMetricInv S x) -
          (1 / 4 : ℝ) * mechCurvSq S x -
          secondFundFormSq S x) := by
  rw [reducedJacobian_def, reducedJacobianTilde_eq_scalarCurvature_sub S hx a]

/-- Geometric scalar-curvature representation of the reduced forward Kolmogorov operator
$\hat H_\kappa \psi$ (`main.tex` lines 458 and 1466). -/
theorem reducedKolmogorovOp_eq_scalarCurvature
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (hbar m : ℝ) (κ : ℂ) (V ψ : CoordSpace nP nV → ℝ) :
    reducedKolmogorovOp S hbar m κ V ψ x =
      ((hbar : ℂ) * κ / (2 * (m : ℂ))) * (reducedLaplacian S ψ x : ℂ) -
      ((hbar : ℂ) * κ / (8 * (m : ℂ))) *
        (((∑ A : BundleIdx nP nV nG, ∑ C : BundleIdx nP nV nG,
            nonholonomicMetricPseudoInv S x a A C * checkRicci S x a A C) -
          horizScalarCurv S x -
          orbitScalarCurvClosed S.basis (orbitMetric S x) (orbitMetricInv S x) -
          (1 / 4 : ℝ) * mechCurvSq S x -
          secondFundFormSq S x : ℝ) : ℂ) * (ψ x : ℂ) +
      (1 / ((hbar : ℂ) * κ)) * (V x : ℂ) * (ψ x : ℂ) := by
  rw [reducedKolmogorovOp_def, reducedJacobianTilde_eq_scalarCurvature_sub S hx a]

/-- Geometric scalar-curvature representation of the reduced Schrödinger Hamiltonian
$\hat H_{\tilde\Sigma} \psi$ (`main.tex` line 1473). -/
theorem reducedHamiltonian_eq_scalarCurvature
    (S : GaugeSlice I_G G nP nV nG)
    [LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra I_G G)]
    {x : CoordSpace nP nV} (hx : x ∈ fullDomain S) (a : G)
    (hbar m : ℝ) (V ψ : CoordSpace nP nV → ℝ) :
    reducedHamiltonian S hbar m V ψ x =
      -(hbar ^ 2 / (2 * m)) * reducedLaplacian S ψ x +
      (hbar ^ 2 / (8 * m)) *
        ((∑ A : BundleIdx nP nV nG, ∑ C : BundleIdx nP nV nG,
            nonholonomicMetricPseudoInv S x a A C * checkRicci S x a A C) -
          horizScalarCurv S x -
          orbitScalarCurvClosed S.basis (orbitMetric S x) (orbitMetricInv S x) -
          (1 / 4 : ℝ) * mechCurvSq S x -
          secondFundFormSq S x) * ψ x + V x * ψ x := by
  rw [reducedHamiltonian_def, reducedJacobianTilde_eq_scalarCurvature_sub S hx a]

end ScalarCurvature

/-! ### 3. Section 4 intrinsic product-manifold scalar-curvature corollary (`main.tex` line 1478)
-/

section ProductScalarCurvatureCorollary

/-- Intrinsic Section 4 corollary (`main.tex` line 1478): on a product manifold `P × V` where
`V` is a finite-dimensional real inner-product space and `s` is any $C^2$ (or smoother) local
moving frame on an open set `u ⊆ P × V`, the nonholonomic moving-frame scalar curvature of `P × V`
equals the Storchak-sign scalar curvature $-\mathrm{scalarCurvature}(P, p)$ of `P` alone. -/
theorem nonholonomicScalarCurvature_prod_vectorSpace
    {E_P : Type*} [NormedAddCommGroup E_P] [NormedSpace ℝ E_P] [FiniteDimensional ℝ E_P]
    {H_P : Type*} [TopologicalSpace H_P] {I_P : ModelWithCorners ℝ E_P H_P}
    {P : Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace H_P P] [IsManifold I_P ∞ P]
    [RiemannianBundle (TangentSpace I_P : P → Type _)]
    [IsContMDiffRiemannianBundle I_P ∞ E_P (TangentSpace I_P : P → Type _)]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {n : ℕ∞ω} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → Π pv : P × V, TangentSpace (I_P.prod 𝓘(ℝ, V)) pv} {u : Set (P × V)}
    (hs : IsLocalFrameOn (I_P.prod 𝓘(ℝ, V)) (E_P × V) n s u) (hn : 2 ≤ n) (hu : IsOpen u)
    {p : P} {v : V} (hpv : (p, v) ∈ u) :
    nonholonomicScalarCurvature (I_P.prod 𝓘(ℝ, V)) s hs
        (CovariantDerivative.leviCivitaConnection (I_P.prod 𝓘(ℝ, V)) (P × V)) (p, v) =
      -(CovariantDerivative.leviCivitaConnection I_P P).scalarCurvature p := by
  have : IsManifold (I_P.prod 𝓘(ℝ, V)) ∞ (P × V) := IsManifold.prod P V
  let _ : IsContMDiffRiemannianBundle 𝓘(ℝ, V) ∞ V (fun x : V ↦ TangentSpace 𝓘(ℝ, V) x) :=
    (IsContMDiffRiemannianBundle.vectorSpace (E := V)).of_le le_top
  rw [nonholonomicScalarCurvature_eq_neg_scalarCurvature (I_P.prod 𝓘(ℝ, V)) hs hn hu
      (CovariantDerivative.leviCivitaConnection (I_P.prod 𝓘(ℝ, V)) (P × V)) hpv,
    scalarCurvature_prod_vectorSpace]

/-- Intrinsic Riemannian product-manifold substitution in `reducedHamiltonian` (`main.tex` lines
1473 and 1478): when `checkR_tildeP` is realized as the Storchak-sign scalar curvature
`-(g_P.prodTangentSpace (constMatrixMetric G_V hGV)).scalarCurvature (p, v)` of a Riemannian
product `P × (Fin nV → ℝ)` with constant positive-definite metric `G_V`, the flat $\mathcal V$
factor drops out so `checkR_tildeP = -g_P.scalarCurvature p`. -/
theorem checkScalarCurvature_prod_constPosDefMatrix_apply
    {E_P : Type*} [NormedAddCommGroup E_P] [NormedSpace ℝ E_P] [FiniteDimensional ℝ E_P]
    {H_P : Type*} [TopologicalSpace H_P] {I_P : ModelWithCorners ℝ E_P H_P}
    {P : Type*} [TopologicalSpace P] [T2Space P] [ChartedSpace H_P P] [IsManifold I_P ∞ P]
    (g_P : ContMDiffRiemannianMetric I_P ∞ E_P (fun x : P ↦ TangentSpace I_P x))
    {nV : ℕ} (G_V : Matrix (Fin nV) (Fin nV) ℝ) (hGV : G_V.PosDef)
    (p : P) (v : Fin nV → ℝ) :
    -(g_P.prodTangentSpace (constMatrixMetric G_V hGV)).scalarCurvature (p, v) =
      -g_P.scalarCurvature p :=
  checkScalarCurvature_prod_constPosDefMatrix g_P G_V hGV p v

end ProductScalarCurvatureCorollary

/-! ### 4. Joint non-vacuity instantiation on $O(3)$ gauge slices -/

section O3Instantiation

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-- The compact Lie group $O(3)$ has a unimodular Lie algebra `GroupLieAlgebra o3Model O3`. -/
theorem o3GaugeSlice_isUnimodular : LieAlgebra.IsUnimodular ℝ (GroupLieAlgebra o3Model O3) :=
  @isUnimodular_of_compactSpace _ _ _ _ _ _ o3Model O3 _ _ _ _ compactSpace_o3

/-- Joint non-vacuity witness for **Main Theorem 1** (`curvat_itog`, `main.tex` line 1448) at
`o3BasePoint` on the genuine compact semisimple $O(3)$ curved-slice chart `o3GaugeSlice`, with
$\chi(Q_0) = 0$, $R_{\mathcal G}(x_0) \ne 0$, $h^{u_1, f_3}(x_0) \ne 0$, and
$\partial_{u_1} N^{v_3}_{u_1}(x_0) \ne 0$. -/
theorem o3BasePoint_scalarCurvature_eq_closed (a : O3) :
    (∑ A : BundleIdx 6 3 3, ∑ C : BundleIdx 6 3 3,
        nonholonomicMetricPseudoInv o3GaugeSlice o3BasePoint a A C *
          checkRicci o3GaugeSlice o3BasePoint a A C) =
      horizScalarCurv o3GaugeSlice o3BasePoint +
      orbitScalarCurvClosed o3GaugeSlice.basis
        (orbitMetric o3GaugeSlice o3BasePoint)
        (orbitMetricInv o3GaugeSlice o3BasePoint) +
      (1 / 4 : ℝ) * mechCurvSq o3GaugeSlice o3BasePoint +
      secondFundFormSq o3GaugeSlice o3BasePoint +
      horizLaplacian o3GaugeSlice (logDetOrbit o3GaugeSlice) o3BasePoint +
      (1 / 4 : ℝ) * sigmaGradSq o3GaugeSlice o3BasePoint ∧
    o3GaugeSlice.chi (coordP o3BasePoint) = 0 ∧
    orbitScalarCurvClosed o3GaugeSlice.basis
      (orbitMetric o3GaugeSlice o3BasePoint)
      (orbitMetricInv o3GaugeSlice o3BasePoint) ≠ 0 ∧
    horizMetricInv o3GaugeSlice o3BasePoint (Sum.inl 0) (Sum.inr 2) ≠ 0 ∧
    pderiv (Sum.inl 0) (fun y ↦ projN o3GaugeSlice y (Sum.inl 5) (Sum.inl 0)) o3BasePoint ≠ 0 :=
  have := o3GaugeSlice_isUnimodular
  ⟨sum_nonholonomicMetricPseudoInv_mul_checkRicci_eq_closed
      o3GaugeSlice o3BasePoint_mem_fullDomain a,
    o3Chi_basePoint, o3_orbitScalarCurvClosed_ne_zero, o3_horizMetricInv_mixed_ne_zero,
    o3_pderiv_projN_ne_zero⟩

/-- Joint non-vacuity witness for **Main Theorem 2** (`main.tex` lines 1466 and 1473) on the
curved-slice $O(3)$ chart `o3GaugeSlice` at `o3BasePoint` on $\chi = 0$. -/
theorem o3BasePoint_reducedHamiltonian_eq_scalarCurvature (a : O3) (hbar m : ℝ)
    (V ψ : CoordSpace 6 3 → ℝ) :
    reducedHamiltonian o3GaugeSlice hbar m V ψ o3BasePoint =
      -(hbar ^ 2 / (2 * m)) * reducedLaplacian o3GaugeSlice ψ o3BasePoint +
      (hbar ^ 2 / (8 * m)) *
        ((∑ A : BundleIdx 6 3 3, ∑ C : BundleIdx 6 3 3,
            nonholonomicMetricPseudoInv o3GaugeSlice o3BasePoint a A C *
              checkRicci o3GaugeSlice o3BasePoint a A C) -
          horizScalarCurv o3GaugeSlice o3BasePoint -
          orbitScalarCurvClosed o3GaugeSlice.basis
            (orbitMetric o3GaugeSlice o3BasePoint)
            (orbitMetricInv o3GaugeSlice o3BasePoint) -
          (1 / 4 : ℝ) * mechCurvSq o3GaugeSlice o3BasePoint -
          secondFundFormSq o3GaugeSlice o3BasePoint) *
        ψ o3BasePoint + V o3BasePoint * ψ o3BasePoint :=
  have := o3GaugeSlice_isUnimodular
  reducedHamiltonian_eq_scalarCurvature o3GaugeSlice o3BasePoint_mem_fullDomain a hbar m V ψ

/-- Joint witness on `o3FlatSlice` at `o3CounterPoint` showing that Main Theorem 1 holds identically
even though the individual mixed Christoffel traces $\sum_p \check\Gamma^p_{p0} = 1/5$ and
$\sum_B \check\Gamma^B_{B0} = -1/5$ are separately nonzero. -/
theorem o3CounterPoint_scalarCurvature_and_mixed_traces (a : O3) :
    (∑ A : BundleIdx 6 3 3, ∑ C : BundleIdx 6 3 3,
        nonholonomicMetricPseudoInv o3FlatSlice o3CounterPoint a A C *
          checkRicci o3FlatSlice o3CounterPoint a A C) =
      horizScalarCurv o3FlatSlice o3CounterPoint +
      orbitScalarCurvClosed o3FlatSlice.basis
        (orbitMetric o3FlatSlice o3CounterPoint)
        (orbitMetricInv o3FlatSlice o3CounterPoint) +
      (1 / 4 : ℝ) * mechCurvSq o3FlatSlice o3CounterPoint +
      secondFundFormSq o3FlatSlice o3CounterPoint +
      horizLaplacian o3FlatSlice (logDetOrbit o3FlatSlice) o3CounterPoint +
      (1 / 4 : ℝ) * sigmaGradSq o3FlatSlice o3CounterPoint ∧
    o3FlatSlice.chi (coordP o3CounterPoint) = 0 ∧
    (∑ p : Fin 3, checkGamma o3FlatSlice o3CounterPoint 1
      (Sum.inl (Sum.inr p)) (Sum.inl (Sum.inr p)) (Sum.inr 0) ≠ 0) ∧
    (∑ B : Fin 6, checkGamma o3FlatSlice o3CounterPoint 1
      (Sum.inl (Sum.inl B)) (Sum.inl (Sum.inl B)) (Sum.inr 0) ≠ 0) :=
  have := o3GaugeSlice_isUnimodular
  ⟨sum_nonholonomicMetricPseudoInv_mul_checkRicci_eq_closed
      o3FlatSlice o3CounterPoint_mem_fullDomain a,
    o3FlatSlice_chi_counterPoint,
    sum_checkGamma_inl_V_diag_inr_counterexample,
    sum_checkGamma_inl_P_diag_inr_counterexample⟩

end O3Instantiation

end Papers.arxiv_2302_06095

end
