module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elkaïoum M. Moutuou, Obaï B. K. Ali, Habib
   Benali, "Topology and spectral interconnectivities of higher-order multilayer networks",
   arXiv:2305.05860 (v2), https://arxiv.org/abs/2305.05860v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05860.CrossHodgeIsom
public import Papers.arxiv_2305_05860.CrossKitesCones
public import Papers.arxiv_2305_05860.CrossLaplacianMatrix
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.WithBot

import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Spectral Cross-Hubs, Harmonic and Principal Cross-Hubs, and Spectral Persistence

Eigenvalues and nonnegativity of top and bottom cross-Laplacians, eigenvector coordinate relations
(Eq. (11)), basis-independent spectral cross-hubs (SCHs), spectral cross-clusters, harmonic
cross-hubs (HCHs), principal cross-hubs (PCHs), `L¹` and `L∞` cross-edge intensities and hubness
measures, cone characterization of harmonic cross-hubs, and spectral persistence bars and
tie-breaking persistence scores.

## Main declarations

- `Papers.arxiv_2305_05860.isSymmetric_topCrossLaplacian`,
  `Papers.arxiv_2305_05860.isSymmetric_botCrossLaplacian`,
  `Papers.arxiv_2305_05860.eigenvalue_topCrossLaplacian_nonneg`,
  `Papers.arxiv_2305_05860.eigenvalue_botCrossLaplacian_nonneg`,
  `Papers.arxiv_2305_05860.topMaxEigenvalue`,
  `Papers.arxiv_2305_05860.botMaxEigenvalue`,
  `Papers.arxiv_2305_05860.hasEigenvalue_topMaxEigenvalue`,
  `Papers.arxiv_2305_05860.le_topMaxEigenvalue`.
- `Papers.arxiv_2305_05860.topChi`, `Papers.arxiv_2305_05860.botChi`,
  `Papers.arxiv_2305_05860.topCrossLaplacian_eigenvector_coord_mul`,
  `Papers.arxiv_2305_05860.topCrossLaplacian_eigenvector_coord_eq`,
  `Papers.arxiv_2305_05860.botCrossLaplacian_eigenvector_coord_mul`,
  `Papers.arxiv_2305_05860.botCrossLaplacian_eigenvector_coord_eq`.
- `Papers.arxiv_2305_05860.IsTopSpectralCrossHub`,
  `Papers.arxiv_2305_05860.IsBotSpectralCrossHub`,
  `Papers.arxiv_2305_05860.topSpectralCrossCluster`,
  `Papers.arxiv_2305_05860.botSpectralCrossCluster`,
  `Papers.arxiv_2305_05860.IsTopHarmonicCrossHub`,
  `Papers.arxiv_2305_05860.IsBotHarmonicCrossHub`,
  `Papers.arxiv_2305_05860.IsTopPrincipalCrossHub`,
  `Papers.arxiv_2305_05860.IsBotPrincipalCrossHub`.
- `Papers.arxiv_2305_05860.crossEdgeL1Intensity`,
  `Papers.arxiv_2305_05860.crossEdgeLInfIntensity`,
  `Papers.arxiv_2305_05860.topCrossHubnessL1`,
  `Papers.arxiv_2305_05860.botCrossHubnessL1`,
  `Papers.arxiv_2305_05860.topCrossHubnessLInf`,
  `Papers.arxiv_2305_05860.botCrossHubnessLInf`,
  `Papers.arxiv_2305_05860.topSimpleCrossHubness`,
  `Papers.arxiv_2305_05860.botSimpleCrossHubness`.
- `Papers.arxiv_2305_05860.isTopHarmonicCrossHub_iff_exists_isTopCone`,
  `Papers.arxiv_2305_05860.isTopHarmonicCrossHub_iff_two_le_card_connectedComponent`,
  `Papers.arxiv_2305_05860.topHarmonicCrossCluster_eq_topNeighborSet`,
  `Papers.arxiv_2305_05860.isBotHarmonicCrossHub_iff_exists_isBotCone`,
  `Papers.arxiv_2305_05860.isBotHarmonicCrossHub_iff_two_le_card_connectedComponent`,
  `Papers.arxiv_2305_05860.botHarmonicCrossCluster_eq_botNeighborSet`.
- `Papers.arxiv_2305_05860.topSpectralPersistenceSet`,
  `Papers.arxiv_2305_05860.topSpectralPersistence`,
  `Papers.arxiv_2305_05860.topSpectralHubCount`,
  `Papers.arxiv_2305_05860.topPersistenceScore`,
  `Papers.arxiv_2305_05860.botSpectralPersistenceSet`,
  `Papers.arxiv_2305_05860.botSpectralPersistence`,
  `Papers.arxiv_2305_05860.botSpectralHubCount`,
  `Papers.arxiv_2305_05860.botPersistenceScore`.

## Source correspondence

- `hodge.tex:169-172, 242-272, 310-330`: eigenvector coordinate formula (Eq. (11)), spectral
  cross-hubs (SCHs), harmonic cross-hubs (HCHs), principal cross-hubs (PCHs), cross-edge
  intensities, hubness measures, and spectral persistence bars.
- `discussion.tex:4`: lexicographic tie-breaking rule ranking equally persistent SCHs by their
  largest eigenvalue along the spectrum.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_05860

/-! ### 1. Spectrum, nonnegativity, and largest eigenvalue of cross-Laplacians -/

section SpectrumAndMaxEigenvalue

variable {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] (X : CrossBicomplex V₁ V₂)
  (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) (hw : X.IsPositiveWeight w)

/-- `topCrossLaplacian` is a symmetric linear endomorphism of `WeightedCrossForm X w hw k l`. -/
theorem isSymmetric_topCrossLaplacian [LinearOrder V₁] (k l : ℤ) :
    (topCrossLaplacian X w hw k l).toLinearMap.IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_topCrossLaplacian X w hw k l)

/-- `botCrossLaplacian` is a symmetric linear endomorphism of `WeightedCrossForm X w hw k l`. -/
theorem isSymmetric_botCrossLaplacian [LinearOrder V₂] (k l : ℤ) :
    (botCrossLaplacian X w hw k l).toLinearMap.IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (isSelfAdjoint_botCrossLaplacian X w hw k l)

/-- Every eigenvalue of `topCrossLaplacian X w hw k l` is nonnegative (`hodge.tex:242`). -/
theorem eigenvalue_topCrossLaplacian_nonneg [LinearOrder V₁] {k l : ℤ} {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (topCrossLaplacian X w hw k l).toLinearMap μ) :
    0 ≤ μ :=
  eigenvalue_nonneg_of_nonneg hμ fun φ ↦ by
    rw [RCLike.re_to_real, real_inner_comm]
    exact (isPositive_topCrossLaplacian X w hw k l).inner_nonneg_left φ

/-- Every eigenvalue of `botCrossLaplacian X w hw k l` is nonnegative (`hodge.tex:242`). -/
theorem eigenvalue_botCrossLaplacian_nonneg [LinearOrder V₂] {k l : ℤ} {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (botCrossLaplacian X w hw k l).toLinearMap μ) :
    0 ≤ μ :=
  eigenvalue_nonneg_of_nonneg hμ fun φ ↦ by
    rw [RCLike.re_to_real, real_inner_comm]
    exact (isPositive_botCrossLaplacian X w hw k l).inner_nonneg_left φ

/-- The set of real eigenvalues of `topCrossLaplacian X w hw k l` is finite. -/
theorem finite_hasEigenvalue_topCrossLaplacian [LinearOrder V₁] (k l : ℤ) :
    {μ : ℝ | Module.End.HasEigenvalue (topCrossLaplacian X w hw k l).toLinearMap μ}.Finite := by
  let hSym := isSymmetric_topCrossLaplacian X w hw k l
  let hn := WeightedCrossForm.finrank_weightedCrossForm X w hw k l
  refine (Set.finite_range (hSym.eigenvalues hn)).subset fun μ hμ ↦ ?_
  obtain ⟨i, rfl⟩ := hSym.exists_eigenvalues_eq hn hμ
  exact ⟨i, rfl⟩

/-- The set of real eigenvalues of `botCrossLaplacian X w hw k l` is finite. -/
theorem finite_hasEigenvalue_botCrossLaplacian [LinearOrder V₂] (k l : ℤ) :
    {μ : ℝ | Module.End.HasEigenvalue (botCrossLaplacian X w hw k l).toLinearMap μ}.Finite := by
  let hSym := isSymmetric_botCrossLaplacian X w hw k l
  let hn := WeightedCrossForm.finrank_weightedCrossForm X w hw k l
  refine (Set.finite_range (hSym.eigenvalues hn)).subset fun μ hμ ↦ ?_
  obtain ⟨i, rfl⟩ := hSym.exists_eigenvalues_eq hn hμ
  exact ⟨i, rfl⟩

/-- When `X.Cell k l` is nonempty, `topCrossLaplacian X w hw k l` admits at least one eigenvalue. -/
theorem nonempty_hasEigenvalue_topCrossLaplacian [LinearOrder V₁] (k l : ℤ)
    [Nonempty (X.Cell k l)] :
    {μ : ℝ | Module.End.HasEigenvalue (topCrossLaplacian X w hw k l).toLinearMap μ}.Nonempty := by
  let hSym := isSymmetric_topCrossLaplacian X w hw k l
  let hn := WeightedCrossForm.finrank_weightedCrossForm X w hw k l
  have hpos : 0 < Nat.card (X.Cell k l) := Nat.card_pos
  exact ⟨hSym.eigenvalues hn ⟨0, hpos⟩, hSym.hasEigenvalue_eigenvalues hn ⟨0, hpos⟩⟩

/-- When `X.Cell k l` is nonempty, `botCrossLaplacian X w hw k l` admits at least one eigenvalue. -/
theorem nonempty_hasEigenvalue_botCrossLaplacian [LinearOrder V₂] (k l : ℤ)
    [Nonempty (X.Cell k l)] :
    {μ : ℝ | Module.End.HasEigenvalue (botCrossLaplacian X w hw k l).toLinearMap μ}.Nonempty := by
  let hSym := isSymmetric_botCrossLaplacian X w hw k l
  let hn := WeightedCrossForm.finrank_weightedCrossForm X w hw k l
  have hpos : 0 < Nat.card (X.Cell k l) := Nat.card_pos
  exact ⟨hSym.eigenvalues hn ⟨0, hpos⟩, hSym.hasEigenvalue_eigenvalues hn ⟨0, hpos⟩⟩

/-- Largest eigenvalue `\lambda^T_{\max}` of `topCrossLaplacian X w hw k l`
(`hodge.tex:246, 310`). -/
def topMaxEigenvalue [LinearOrder V₁] (k l : ℤ) : ℝ :=
  sSup {μ : ℝ | Module.End.HasEigenvalue (topCrossLaplacian X w hw k l).toLinearMap μ}

/-- Largest eigenvalue `\lambda^B_{\max}` of `botCrossLaplacian X w hw k l` (`hodge.tex:310`). -/
def botMaxEigenvalue [LinearOrder V₂] (k l : ℤ) : ℝ :=
  sSup {μ : ℝ | Module.End.HasEigenvalue (botCrossLaplacian X w hw k l).toLinearMap μ}

/-- `topMaxEigenvalue` is itself an eigenvalue of `topCrossLaplacian X w hw k l`. -/
theorem hasEigenvalue_topMaxEigenvalue [LinearOrder V₁] (k l : ℤ) [Nonempty (X.Cell k l)] :
    Module.End.HasEigenvalue (topCrossLaplacian X w hw k l).toLinearMap
      (topMaxEigenvalue X w hw k l) :=
  (nonempty_hasEigenvalue_topCrossLaplacian X w hw k l).csSup_mem
    (finite_hasEigenvalue_topCrossLaplacian X w hw k l)

/-- Every eigenvalue of `topCrossLaplacian X w hw k l` is at most `topMaxEigenvalue`. -/
theorem le_topMaxEigenvalue [LinearOrder V₁] {k l : ℤ} {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (topCrossLaplacian X w hw k l).toLinearMap μ) :
    μ ≤ topMaxEigenvalue X w hw k l :=
  le_csSup (finite_hasEigenvalue_topCrossLaplacian X w hw k l).bddAbove hμ

/-- `topMaxEigenvalue` is nonnegative. -/
theorem topMaxEigenvalue_nonneg [LinearOrder V₁] (k l : ℤ) [Nonempty (X.Cell k l)] :
    0 ≤ topMaxEigenvalue X w hw k l :=
  eigenvalue_topCrossLaplacian_nonneg X w hw (hasEigenvalue_topMaxEigenvalue X w hw k l)

/-- `botMaxEigenvalue` is itself an eigenvalue of `botCrossLaplacian X w hw k l`. -/
theorem hasEigenvalue_botMaxEigenvalue [LinearOrder V₂] (k l : ℤ) [Nonempty (X.Cell k l)] :
    Module.End.HasEigenvalue (botCrossLaplacian X w hw k l).toLinearMap
      (botMaxEigenvalue X w hw k l) :=
  (nonempty_hasEigenvalue_botCrossLaplacian X w hw k l).csSup_mem
    (finite_hasEigenvalue_botCrossLaplacian X w hw k l)

/-- Every eigenvalue of `botCrossLaplacian X w hw k l` is at most `botMaxEigenvalue`. -/
theorem le_botMaxEigenvalue [LinearOrder V₂] {k l : ℤ} {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (botCrossLaplacian X w hw k l).toLinearMap μ) :
    μ ≤ botMaxEigenvalue X w hw k l :=
  le_csSup (finite_hasEigenvalue_botCrossLaplacian X w hw k l).bddAbove hμ

/-- `botMaxEigenvalue` is nonnegative. -/
theorem botMaxEigenvalue_nonneg [LinearOrder V₂] (k l : ℤ) [Nonempty (X.Cell k l)] :
    0 ≤ botMaxEigenvalue X w hw k l :=
  eigenvalue_botCrossLaplacian_nonneg X w hw (hasEigenvalue_botMaxEigenvalue X w hw k l)

end SpectrumAndMaxEigenvalue

/-! ### 2. Eigenvector coordinate relation (Eq. (11)) -/

section EigenvectorCoordinates

variable {V₁ V₂ : Type*} (X : CrossBicomplex V₁ V₂)

/-- Top indicator `\chi(a_i, a_j)` from Eq. (11) (`hodge.tex:245`), equal to `1` when `a = b` or
when `a` and `b` share their bottom vertex without spanning a `(1, 0)`-cross-triangle. -/
def topChi (a b : X.Cell 0 0) : ℝ :=
  by
    classical
    exact
      if a = b ∨ ((X.cellZeroZeroEquiv a).1.2 = (X.cellZeroZeroEquiv b).1.2 ∧
        ({(X.cellZeroZeroEquiv a).1.1, (X.cellZeroZeroEquiv b).1.1},
          {(X.cellZeroZeroEquiv a).1.2}) ∉ X) then 1 else 0

/-- Bottom dual indicator `\chi^B(a_i, a_j)`, equal to `1` when `a = b` or when `a` and `b` share
their top vertex without spanning a `(0, 1)`-cross-triangle. -/
def botChi (a b : X.Cell 0 0) : ℝ :=
  by
    classical
    exact
      if a = b ∨ ((X.cellZeroZeroEquiv a).1.1 = (X.cellZeroZeroEquiv b).1.1 ∧
        ({(X.cellZeroZeroEquiv a).1.1},
          {(X.cellZeroZeroEquiv a).1.2, (X.cellZeroZeroEquiv b).1.2}) ∉ X) then 1 else 0

/-- Relation between `topCrossLaplacianMatrix` at unit weight and `topChi`:
`(L^T_{0,0})_{a,b} = (deg_{TO}(a) + 1) δ_{a,b} + (topChi a b - δ_{a,b})`. -/
theorem topCrossLaplacianMatrix_unitWeight_eq_topChi [Finite V₁] [Finite V₂] [LinearOrder V₁]
    (a b : X.Cell 0 0) :
    topCrossLaplacianMatrix X X.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight X) 0 0 a b =
      (by classical exact if a = b then X.degTO X.unitWeight a else 0) + topChi X a b := by
  classical
  rw [topCrossLaplacianMatrix_unitWeight_zero_zero_eq]
  dsimp only [topChi]
  by_cases hab : a = b
  · simp [hab]
  · simp only [hab, ↓reduceIte, zero_add, false_or]
    congr 1; apply propext
    exact and_congr_right fun _ ↦ not_congr ⟨fun h ↦ by convert h, fun h ↦ by convert h⟩

/-- Relation between `botCrossLaplacianMatrix` at unit weight and `botChi`. -/
theorem botCrossLaplacianMatrix_unitWeight_eq_botChi [Finite V₁] [Finite V₂] [LinearOrder V₂]
    (a b : X.Cell 0 0) :
    botCrossLaplacianMatrix X X.unitWeight
        (CrossBicomplex.isPositiveWeight_unitWeight X) 0 0 a b =
      (by classical exact if a = b then X.degBO X.unitWeight a else 0) + botChi X a b := by
  classical
  rw [botCrossLaplacianMatrix_unitWeight_zero_zero_eq]
  dsimp only [botChi]
  by_cases hab : a = b
  · simp [hab]
  · simp only [hab, ↓reduceIte, zero_add, false_or]
    congr 1; apply propext
    exact and_congr_right fun _ ↦ not_congr ⟨fun h ↦ by convert h, fun h ↦ by convert h⟩

/-- Unconditional coordinate identity for an eigenvector `φ` of `L^T_{0,0}` at unit weight
(`hodge.tex:243-245`): `(\lambda^T - \deg_{TO}(a)) \phi(a) = \sum_b \chi(a, b) \phi(b)`. -/
theorem topCrossLaplacian_eigenvector_coord_mul [Finite V₁] [Finite V₂] [LinearOrder V₁]
    [Fintype (X.Cell 0 0)] {μ : ℝ}
    {φ : WeightedCrossForm X X.unitWeight (CrossBicomplex.isPositiveWeight_unitWeight X) 0 0}
    (hφ : topCrossLaplacian X X.unitWeight (CrossBicomplex.isPositiveWeight_unitWeight X) 0 0 φ =
      μ • φ) (a : X.Cell 0 0) :
    (μ - X.degTO X.unitWeight a) * φ a = ∑ b : X.Cell 0 0, topChi X a b * φ b := by
  classical
  have hcoord := congrArg (fun ψ ↦ ψ a) hφ
  rw [topCrossLaplacian_apply_eq_mulVec, WeightedCrossForm.smul_apply] at hcoord
  simp only [Matrix.mulVec, dotProduct, topCrossLaplacianMatrix_unitWeight_eq_topChi,
    add_mul, Finset.sum_add_distrib] at hcoord
  have hdiag : ∑ b : X.Cell 0 0, (if a = b then X.degTO X.unitWeight a else 0) * φ b =
      X.degTO X.unitWeight a * φ a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      simp [Ne.symm hba]
    · simp
  rw [hdiag] at hcoord
  linarith

/-- Eq. (11) (`hodge.tex:244`): when `\lambda^T \neq \deg_{TO}(a)`,
`x_i = (\lambda^T - \deg_{TO}(a_i))^{-1} \sum_j \chi(a_i, a_j) x_j`. -/
theorem topCrossLaplacian_eigenvector_coord_eq [Finite V₁] [Finite V₂] [LinearOrder V₁]
    [Fintype (X.Cell 0 0)] {μ : ℝ}
    {φ : WeightedCrossForm X X.unitWeight (CrossBicomplex.isPositiveWeight_unitWeight X) 0 0}
    (hφ : topCrossLaplacian X X.unitWeight (CrossBicomplex.isPositiveWeight_unitWeight X) 0 0 φ =
      μ • φ) {a : X.Cell 0 0} (hne : μ ≠ X.degTO X.unitWeight a) :
    φ a = (μ - X.degTO X.unitWeight a)⁻¹ * ∑ b : X.Cell 0 0, topChi X a b * φ b := by
  rw [← topCrossLaplacian_eigenvector_coord_mul X hφ a]
  exact (inv_mul_cancel_left₀ (sub_ne_zero.mpr hne) (φ a)).symm

/-- Bottom dual unconditional coordinate identity for an eigenvector of `L^B_{0,0}` at unit
weight. -/
theorem botCrossLaplacian_eigenvector_coord_mul [Finite V₁] [Finite V₂] [LinearOrder V₂]
    [Fintype (X.Cell 0 0)] {μ : ℝ}
    {φ : WeightedCrossForm X X.unitWeight (CrossBicomplex.isPositiveWeight_unitWeight X) 0 0}
    (hφ : botCrossLaplacian X X.unitWeight (CrossBicomplex.isPositiveWeight_unitWeight X) 0 0 φ =
      μ • φ) (a : X.Cell 0 0) :
    (μ - X.degBO X.unitWeight a) * φ a = ∑ b : X.Cell 0 0, botChi X a b * φ b := by
  classical
  have hcoord := congrArg (fun ψ ↦ ψ a) hφ
  rw [botCrossLaplacian_apply_eq_mulVec, WeightedCrossForm.smul_apply] at hcoord
  simp only [Matrix.mulVec, dotProduct, botCrossLaplacianMatrix_unitWeight_eq_botChi,
    add_mul, Finset.sum_add_distrib] at hcoord
  have hdiag : ∑ b : X.Cell 0 0, (if a = b then X.degBO X.unitWeight a else 0) * φ b =
      X.degBO X.unitWeight a * φ a := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      simp [Ne.symm hba]
    · simp
  rw [hdiag] at hcoord
  linarith

/-- Bottom dual of Eq. (11) (`hodge.tex:244`): when `\lambda^B \neq \deg_{BO}(a)`,
`x_i = (\lambda^B - \deg_{BO}(a_i))^{-1} \sum_j \chi^B(a_i, a_j) x_j`. -/
theorem botCrossLaplacian_eigenvector_coord_eq [Finite V₁] [Finite V₂] [LinearOrder V₂]
    [Fintype (X.Cell 0 0)] {μ : ℝ}
    {φ : WeightedCrossForm X X.unitWeight (CrossBicomplex.isPositiveWeight_unitWeight X) 0 0}
    (hφ : botCrossLaplacian X X.unitWeight (CrossBicomplex.isPositiveWeight_unitWeight X) 0 0 φ =
      μ • φ) {a : X.Cell 0 0} (hne : μ ≠ X.degBO X.unitWeight a) :
    φ a = (μ - X.degBO X.unitWeight a)⁻¹ * ∑ b : X.Cell 0 0, botChi X a b * φ b := by
  rw [← botCrossLaplacian_eigenvector_coord_mul X hφ a]
  exact (inv_mul_cancel_left₀ (sub_ne_zero.mpr hne) (φ a)).symm

end EigenvectorCoordinates

/-! ### 3. Spectral, harmonic, and principal cross-hubs and intensities -/

section CrossHubsAndIntensities

variable {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] (X : CrossBicomplex V₁ V₂)
  (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) (hw : X.IsPositiveWeight w)

/-- A bottom vertex `v₂ : V₂` is a top spectral cross-hub (SCH) at eigenvalue `μ : ℝ` if some
`μ`-eigenform of `L^T_{0,0}` is nonzero on at least one cross-edge incident to `v₂`
(`hodge.tex:169, 310`). -/
def IsTopSpectralCrossHub [LinearOrder V₁] (μ : ℝ) (v₂ : V₂) : Prop :=
  ∃ φ ∈ Module.End.eigenspace (topCrossLaplacian X w hw 0 0).toLinearMap μ,
    ∃ (v₁ : V₁) (hmem : ({v₁}, {v₂}) ∈ X),
      φ ((X.cellZeroZeroEquiv).symm ⟨(v₁, v₂), hmem⟩) ≠ 0

/-- The top spectral cross-cluster controlled by `v₂ : V₂` at eigenvalue `μ : ℝ`: the set of top
vertices `v₁ : V₁` whose cross-edge `[v₁; v₂]` has nonzero coordinate in some `μ`-eigenform of
`L^T_{0,0}` (`hodge.tex:169-170, 310`). -/
def topSpectralCrossCluster [LinearOrder V₁] (μ : ℝ) (v₂ : V₂) : Set V₁ :=
  {v₁ : V₁ | ∃ (hmem : ({v₁}, {v₂}) ∈ X),
    ∃ φ ∈ Module.End.eigenspace (topCrossLaplacian X w hw 0 0).toLinearMap μ,
      φ ((X.cellZeroZeroEquiv).symm ⟨(v₁, v₂), hmem⟩) ≠ 0}

/-- A bottom node `v₂` is a top SCH at `μ` iff its top spectral cross-cluster is nonempty. -/
theorem isTopSpectralCrossHub_iff_nonempty_cluster [LinearOrder V₁] {μ : ℝ} {v₂ : V₂} :
    IsTopSpectralCrossHub X w hw μ v₂ ↔ (topSpectralCrossCluster X w hw μ v₂).Nonempty := by
  constructor
  · rintro ⟨φ, hφ, v₁, hmem, hne⟩
    exact ⟨v₁, hmem, φ, hφ, hne⟩
  · rintro ⟨v₁, hmem, φ, hφ, hne⟩
    exact ⟨φ, hφ, v₁, hmem, hne⟩

/-- Every top spectral cross-cluster controlled by `v₂` is contained in `X.topNeighborSet v₂`. -/
theorem topSpectralCrossCluster_subset_topNeighborSet [LinearOrder V₁] (μ : ℝ) (v₂ : V₂) :
    topSpectralCrossCluster X w hw μ v₂ ⊆ X.topNeighborSet v₂ :=
  fun _ ⟨hmem, _⟩ ↦ X.mem_topNeighborSet_iff.mpr hmem

/-- A top vertex `v₁ : V₁` is a bottom spectral cross-hub (SCH) at eigenvalue `μ : ℝ` if some
`μ`-eigenform of `L^B_{0,0}` is nonzero on at least one cross-edge incident to `v₁`
(`hodge.tex:310`). -/
def IsBotSpectralCrossHub [LinearOrder V₂] (μ : ℝ) (v₁ : V₁) : Prop :=
  ∃ φ ∈ Module.End.eigenspace (botCrossLaplacian X w hw 0 0).toLinearMap μ,
    ∃ (v₂ : V₂) (hmem : ({v₁}, {v₂}) ∈ X),
      φ ((X.cellZeroZeroEquiv).symm ⟨(v₁, v₂), hmem⟩) ≠ 0

/-- The bottom spectral cross-cluster controlled by `v₁ : V₁` at eigenvalue `μ : ℝ`. -/
def botSpectralCrossCluster [LinearOrder V₂] (μ : ℝ) (v₁ : V₁) : Set V₂ :=
  {v₂ : V₂ | ∃ (hmem : ({v₁}, {v₂}) ∈ X),
    ∃ φ ∈ Module.End.eigenspace (botCrossLaplacian X w hw 0 0).toLinearMap μ,
      φ ((X.cellZeroZeroEquiv).symm ⟨(v₁, v₂), hmem⟩) ≠ 0}

/-- A top node `v₁` is a bottom SCH at `μ` iff its bottom spectral cross-cluster is nonempty. -/
theorem isBotSpectralCrossHub_iff_nonempty_cluster [LinearOrder V₂] {μ : ℝ} {v₁ : V₁} :
    IsBotSpectralCrossHub X w hw μ v₁ ↔ (botSpectralCrossCluster X w hw μ v₁).Nonempty := by
  constructor
  · rintro ⟨φ, hφ, v₂, hmem, hne⟩
    exact ⟨v₂, hmem, φ, hφ, hne⟩
  · rintro ⟨v₂, hmem, φ, hφ, hne⟩
    exact ⟨φ, hφ, v₂, hmem, hne⟩

/-- Every bottom spectral cross-cluster controlled by `v₁` is contained in `X.botNeighborSet v₁`. -/
theorem botSpectralCrossCluster_subset_botNeighborSet [LinearOrder V₂] (μ : ℝ) (v₁ : V₁) :
    botSpectralCrossCluster X w hw μ v₁ ⊆ X.botNeighborSet v₁ :=
  fun _ ⟨hmem, _⟩ ↦ X.mem_botNeighborSet_iff.mpr hmem

/-- Layer swap identifies bottom SCHs on `X` with top SCHs on `X.swap`. -/
theorem isBotSpectralCrossHub_iff_swap [LinearOrder V₂] {μ : ℝ} {v₁ : V₁} :
    IsBotSpectralCrossHub X w hw μ v₁ ↔
      IsTopSpectralCrossHub X.swap (WeightedCrossForm.swapWeight X w)
        (WeightedCrossForm.isPositiveWeight_swap X w hw) μ v₁ := by
  constructor
  · rintro ⟨φ, hφ, v₂, hmem, hne⟩
    refine ⟨WeightedCrossForm.swapFormEquiv X w hw 0 0 φ, ?_, v₂, X.mem_swap_iff.mpr hmem, ?_⟩
    · rw [Module.End.mem_eigenspace_iff] at hφ ⊢
      have hφ' : botCrossLaplacian X w hw 0 0 φ = μ • φ := hφ
      exact (swapFormEquiv_botCrossLaplacian X w hw φ).symm.trans (by rw [hφ', map_smul])
    · have hc : (CrossBicomplex.Cell.swapEquiv X 0 0).symm
          ((X.swap.cellZeroZeroEquiv).symm ⟨(v₂, v₁), X.mem_swap_iff.mpr hmem⟩) =
          (X.cellZeroZeroEquiv).symm ⟨(v₁, v₂), hmem⟩ := CrossBicomplex.Cell.ext rfl
      simpa [WeightedCrossForm.swapFormEquiv_apply, hc] using hne
  · rintro ⟨ψ, hψ, v₂, hmem, hne⟩
    refine ⟨(WeightedCrossForm.swapFormEquiv X w hw 0 0).symm ψ, ?_, v₂,
      X.mem_swap_iff.mp hmem, ?_⟩
    · rw [Module.End.mem_eigenspace_iff] at hψ ⊢
      apply (WeightedCrossForm.swapFormEquiv X w hw 0 0).injective
      have hψ' : topCrossLaplacian X.swap (WeightedCrossForm.swapWeight X w)
          (WeightedCrossForm.isPositiveWeight_swap X w hw) 0 0 ψ = μ • ψ := hψ
      exact (swapFormEquiv_botCrossLaplacian X w hw
        ((WeightedCrossForm.swapFormEquiv X w hw 0 0).symm ψ)).trans (by
          rw [LinearIsometryEquiv.apply_symm_apply, hψ', map_smul,
            LinearIsometryEquiv.apply_symm_apply])
    · have hc : CrossBicomplex.Cell.swap
          ((X.cellZeroZeroEquiv).symm ⟨(v₁, v₂), X.mem_swap_iff.mp hmem⟩) =
          (X.swap.cellZeroZeroEquiv).symm ⟨(v₂, v₁), hmem⟩ := CrossBicomplex.Cell.ext rfl
      simpa [WeightedCrossForm.swapFormEquiv_symm_apply, hc] using hne

/-- A bottom node `v₂ : V₂` is a top harmonic cross-hub (HCH) if it is a top SCH at `μ = 0`
(`hodge.tex:169`). -/
def IsTopHarmonicCrossHub [LinearOrder V₁] (v₂ : V₂) : Prop :=
  IsTopSpectralCrossHub X w hw 0 v₂

/-- Top harmonic cross-cluster controlled by `v₂ : V₂` (`hodge.tex:169-170`). -/
def topHarmonicCrossCluster [LinearOrder V₁] (v₂ : V₂) : Set V₁ :=
  topSpectralCrossCluster X w hw 0 v₂

/-- A top node `v₁ : V₁` is a bottom harmonic cross-hub (HCH) if it is a bottom SCH at `μ = 0`. -/
def IsBotHarmonicCrossHub [LinearOrder V₂] (v₁ : V₁) : Prop :=
  IsBotSpectralCrossHub X w hw 0 v₁

/-- Bottom harmonic cross-cluster controlled by `v₁ : V₁`. -/
def botHarmonicCrossCluster [LinearOrder V₂] (v₁ : V₁) : Set V₂ :=
  botSpectralCrossCluster X w hw 0 v₁

/-- A bottom node `v₂ : V₂` is a top principal cross-hub (PCH) if it is a top SCH at the largest
eigenvalue `\lambda^T_{\max}` of `L^T_{0,0}` (`hodge.tex:266, 310`). -/
def IsTopPrincipalCrossHub [LinearOrder V₁] (v₂ : V₂) : Prop :=
  IsTopSpectralCrossHub X w hw (topMaxEigenvalue X w hw 0 0) v₂

/-- Definitional characterization of `IsTopPrincipalCrossHub`. -/
theorem isTopPrincipalCrossHub_def [LinearOrder V₁] (v₂ : V₂) :
    IsTopPrincipalCrossHub X w hw v₂ ↔
      IsTopSpectralCrossHub X w hw (topMaxEigenvalue X w hw 0 0) v₂ := Iff.rfl

/-- A top node `v₁ : V₁` is a bottom principal cross-hub (PCH) if it is a bottom SCH at the largest
eigenvalue `\lambda^B_{\max}` of `L^B_{0,0}` (`hodge.tex:266, 310`). -/
def IsBotPrincipalCrossHub [LinearOrder V₂] (v₁ : V₁) : Prop :=
  IsBotSpectralCrossHub X w hw (botMaxEigenvalue X w hw 0 0) v₁

/-- Definitional characterization of `IsBotPrincipalCrossHub`. -/
theorem isBotPrincipalCrossHub_def [LinearOrder V₂] (v₁ : V₁) :
    IsBotPrincipalCrossHub X w hw v₁ ↔
      IsBotSpectralCrossHub X w hw (botMaxEigenvalue X w hw 0 0) v₁ := Iff.rfl

/-- `L¹` intensity of a cross-edge `a ∈ X_{0,0}` across a finite indexed family of cross-forms
`{ω_j}_{j ∈ s}`: `\sum_{j ∈ s} |\omega_j(a)|` (`hodge.tex:170, 266`). -/
def crossEdgeL1Intensity {ι : Type*} (s : Finset ι)
    (ω : ι → WeightedCrossForm X w hw 0 0) (a : X.Cell 0 0) : ℝ :=
  ∑ j ∈ s, |ω j a|

omit [Finite V₁] [Finite V₂] in
/-- Definitional formula for `crossEdgeL1Intensity`. -/
theorem crossEdgeL1Intensity_def {ι : Type*} (s : Finset ι)
    (ω : ι → WeightedCrossForm X w hw 0 0) (a : X.Cell 0 0) :
    crossEdgeL1Intensity X w hw s ω a = ∑ j ∈ s, |ω j a| := rfl

/-- `L∞` (maximum-coordinate) intensity of a cross-edge `a ∈ X_{0,0}` across a nonempty finite
indexed family of cross-forms `{ω_j}_{j ∈ s}` (`tables/SI_harmonic-xcycles.tex`). -/
def crossEdgeLInfIntensity {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (ω : ι → WeightedCrossForm X w hw 0 0) (a : X.Cell 0 0) : ℝ :=
  s.sup' hs fun j ↦ |ω j a|

omit [Finite V₁] [Finite V₂] in
/-- Definitional formula for `crossEdgeLInfIntensity`. -/
theorem crossEdgeLInfIntensity_def {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (ω : ι → WeightedCrossForm X w hw 0 0) (a : X.Cell 0 0) :
    crossEdgeLInfIntensity X w hw hs ω a = s.sup' hs fun j ↦ |ω j a| := rfl

/-- Top `L¹` cross-hubness of a bottom node `v₂ : V₂` with respect to a family `{ω_j}_{j ∈ s}`:
sum of `L¹` cross-edge intensities over all cross-edges `[v₁; v₂]` incident to `v₂`
(`hodge.tex:169-172`). -/
def topCrossHubnessL1 {ι : Type*} (s : Finset ι)
    (ω : ι → WeightedCrossForm X w hw 0 0) (v₂ : V₂) : ℝ :=
  ∑ᶠ p : {v₁ : V₁ // ({v₁}, {v₂}) ∈ X},
    crossEdgeL1Intensity X w hw s ω ((X.cellZeroZeroEquiv).symm ⟨(p.1, v₂), p.2⟩)

omit [Finite V₁] [Finite V₂] in
/-- Definitional formula for `topCrossHubnessL1`. -/
theorem topCrossHubnessL1_def {ι : Type*} (s : Finset ι)
    (ω : ι → WeightedCrossForm X w hw 0 0) (v₂ : V₂) :
    topCrossHubnessL1 X w hw s ω v₂ =
      ∑ᶠ p : {v₁ : V₁ // ({v₁}, {v₂}) ∈ X},
        crossEdgeL1Intensity X w hw s ω ((X.cellZeroZeroEquiv).symm ⟨(p.1, v₂), p.2⟩) := rfl

/-- Bottom `L¹` cross-hubness of a top node `v₁ : V₁` with respect to a family `{ω_j}_{j ∈ s}`
(`hodge.tex:172`). -/
def botCrossHubnessL1 {ι : Type*} (s : Finset ι)
    (ω : ι → WeightedCrossForm X w hw 0 0) (v₁ : V₁) : ℝ :=
  ∑ᶠ p : {v₂ : V₂ // ({v₁}, {v₂}) ∈ X},
    crossEdgeL1Intensity X w hw s ω ((X.cellZeroZeroEquiv).symm ⟨(v₁, p.1), p.2⟩)

omit [Finite V₁] [Finite V₂] in
/-- Definitional formula for `botCrossHubnessL1`. -/
theorem botCrossHubnessL1_def {ι : Type*} (s : Finset ι)
    (ω : ι → WeightedCrossForm X w hw 0 0) (v₁ : V₁) :
    botCrossHubnessL1 X w hw s ω v₁ =
      ∑ᶠ p : {v₂ : V₂ // ({v₁}, {v₂}) ∈ X},
        crossEdgeL1Intensity X w hw s ω ((X.cellZeroZeroEquiv).symm ⟨(v₁, p.1), p.2⟩) := rfl

/-- Top `L∞` cross-hubness of a bottom node `v₂ : V₂` (`tables/SI_harmonic-xcycles.tex`). -/
def topCrossHubnessLInf {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (ω : ι → WeightedCrossForm X w hw 0 0) (v₂ : V₂) : ℝ :=
  ∑ᶠ p : {v₁ : V₁ // ({v₁}, {v₂}) ∈ X},
    crossEdgeLInfIntensity X w hw hs ω ((X.cellZeroZeroEquiv).symm ⟨(p.1, v₂), p.2⟩)

omit [Finite V₁] [Finite V₂] in
/-- Definitional formula for `topCrossHubnessLInf`. -/
theorem topCrossHubnessLInf_def {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (ω : ι → WeightedCrossForm X w hw 0 0) (v₂ : V₂) :
    topCrossHubnessLInf X w hw hs ω v₂ =
      ∑ᶠ p : {v₁ : V₁ // ({v₁}, {v₂}) ∈ X},
        crossEdgeLInfIntensity X w hw hs ω ((X.cellZeroZeroEquiv).symm ⟨(p.1, v₂), p.2⟩) := rfl

/-- Bottom `L∞` cross-hubness of a top node `v₁ : V₁` (`hodge.tex:172`). -/
def botCrossHubnessLInf {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (ω : ι → WeightedCrossForm X w hw 0 0) (v₁ : V₁) : ℝ :=
  ∑ᶠ p : {v₂ : V₂ // ({v₁}, {v₂}) ∈ X},
    crossEdgeLInfIntensity X w hw hs ω ((X.cellZeroZeroEquiv).symm ⟨(v₁, p.1), p.2⟩)

omit [Finite V₁] [Finite V₂] in
/-- Definitional formula for `botCrossHubnessLInf`. -/
theorem botCrossHubnessLInf_def {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (ω : ι → WeightedCrossForm X w hw 0 0) (v₁ : V₁) :
    botCrossHubnessLInf X w hw hs ω v₁ =
      ∑ᶠ p : {v₂ : V₂ // ({v₁}, {v₂}) ∈ X},
        crossEdgeLInfIntensity X w hw hs ω ((X.cellZeroZeroEquiv).symm ⟨(v₁, p.1), p.2⟩) := rfl

/-- Any two unit vectors in a `1`-dimensional real submodule are equal up to sign. -/
theorem eq_or_eq_neg_of_finrank_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Submodule ℝ E} (hdim : Module.finrank ℝ S = 1) {x y : E} (hxS : x ∈ S) (hyS : y ∈ S)
    (hx1 : ‖x‖ = 1) (hy1 : ‖y‖ = 1) :
    x = y ∨ x = -y := by
  have hx0 : (⟨x, hxS⟩ : S) ≠ 0 := by
    intro h0
    have : ‖x‖ = 0 := by simpa using congrArg (fun u : S ↦ ‖(u : E)‖) h0
    linarith
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨x, hxS⟩ hx0).mp hdim ⟨y, hyS⟩
  have hry : r • x = y := congrArg Subtype.val hr
  have hnorm : |r| = 1 := by
    have h1 : ‖r • x‖ = ‖y‖ := congrArg norm hry
    rw [norm_smul, Real.norm_eq_abs, hx1, hy1, mul_one] at h1
    exact h1
  rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hnorm with rfl | rfl
  · left; simpa using hry
  · right; simpa [neg_eq_iff_eq_neg] using hry

/-- Canonical, basis-independent top cross-hubness of `v₂ : V₂` at a simple eigenvalue `μ`
(such as `\lambda^T_{\max}` when the top eigenspace is `1`-dimensional; `hodge.tex:310-316`):
sum of `|φ([v₁; v₂])|` over `v₁ ~ v₂` for any unit `μ`-eigenvector `φ`. -/
def topSimpleCrossHubness [LinearOrder V₁] (μ : ℝ) (v₂ : V₂) : ℝ :=
  by
    classical
    exact
      if h : ∃ φ ∈ Module.End.eigenspace (topCrossLaplacian X w hw 0 0).toLinearMap μ, ‖φ‖ = 1 then
        ∑ᶠ p : {v₁ : V₁ // ({v₁}, {v₂}) ∈ X},
          |h.choose ((X.cellZeroZeroEquiv).symm ⟨(p.1, v₂), p.2⟩)|
      else 0

/-- When the `μ`-eigenspace of `L^T_{0,0}` has dimension `1`, `topSimpleCrossHubness` equals
`∑ᶠ p, |φ [p.1; v₂]|` for every unit `μ`-eigenvector `φ`. -/
theorem topSimpleCrossHubness_eq_of_finrank_eq_one [LinearOrder V₁] {μ : ℝ}
    (hdim : Module.finrank ℝ
      (Module.End.eigenspace (topCrossLaplacian X w hw 0 0).toLinearMap μ) = 1)
    {φ : WeightedCrossForm X w hw 0 0}
    (hφ : φ ∈ Module.End.eigenspace (topCrossLaplacian X w hw 0 0).toLinearMap μ)
    (hφ1 : ‖φ‖ = 1) (v₂ : V₂) :
    topSimpleCrossHubness X w hw μ v₂ =
      ∑ᶠ p : {v₁ : V₁ // ({v₁}, {v₂}) ∈ X},
        |φ ((X.cellZeroZeroEquiv).symm ⟨(p.1, v₂), p.2⟩)| := by
  classical
  have hex : ∃ ψ ∈ Module.End.eigenspace (topCrossLaplacian X w hw 0 0).toLinearMap μ, ‖ψ‖ = 1 :=
    ⟨φ, hφ, hφ1⟩
  dsimp only [topSimpleCrossHubness]
  split_ifs with hex'
  · refine finsum_congr fun p ↦ ?_
    rcases eq_or_eq_neg_of_finrank_eq_one hdim hex'.choose_spec.1 hφ hex'.choose_spec.2 hφ1 with
      heq | hneg
    · rw [heq]
    · rw [hneg, WeightedCrossForm.neg_apply, abs_neg]
  · exact absurd hex hex'

/-- Canonical, basis-independent bottom cross-hubness of `v₁ : V₁` at a simple eigenvalue `μ`
(`hodge.tex:310-316`). -/
def botSimpleCrossHubness [LinearOrder V₂] (μ : ℝ) (v₁ : V₁) : ℝ :=
  by
    classical
    exact
      if h : ∃ φ ∈ Module.End.eigenspace (botCrossLaplacian X w hw 0 0).toLinearMap μ, ‖φ‖ = 1 then
        ∑ᶠ p : {v₂ : V₂ // ({v₁}, {v₂}) ∈ X},
          |h.choose ((X.cellZeroZeroEquiv).symm ⟨(v₁, p.1), p.2⟩)|
      else 0

/-- When the `μ`-eigenspace of `L^B_{0,0}` has dimension `1`, `botSimpleCrossHubness` equals
`∑ᶠ p, |φ [v₁; p.1]|` for every unit `μ`-eigenvector `φ`. -/
theorem botSimpleCrossHubness_eq_of_finrank_eq_one [LinearOrder V₂] {μ : ℝ}
    (hdim : Module.finrank ℝ
      (Module.End.eigenspace (botCrossLaplacian X w hw 0 0).toLinearMap μ) = 1)
    {φ : WeightedCrossForm X w hw 0 0}
    (hφ : φ ∈ Module.End.eigenspace (botCrossLaplacian X w hw 0 0).toLinearMap μ)
    (hφ1 : ‖φ‖ = 1) (v₁ : V₁) :
    botSimpleCrossHubness X w hw μ v₁ =
      ∑ᶠ p : {v₂ : V₂ // ({v₁}, {v₂}) ∈ X},
        |φ ((X.cellZeroZeroEquiv).symm ⟨(v₁, p.1), p.2⟩)| := by
  classical
  have hex : ∃ ψ ∈ Module.End.eigenspace (botCrossLaplacian X w hw 0 0).toLinearMap μ, ‖ψ‖ = 1 :=
    ⟨φ, hφ, hφ1⟩
  dsimp only [botSimpleCrossHubness]
  split_ifs with hex'
  · refine finsum_congr fun p ↦ ?_
    rcases eq_or_eq_neg_of_finrank_eq_one hdim hex'.choose_spec.1 hφ hex'.choose_spec.2 hφ1 with
      heq | hneg
    · rw [heq]
    · rw [hneg, WeightedCrossForm.neg_apply, abs_neg]
  · exact absurd hex hex'

end CrossHubsAndIntensities

/-! ### 4. Cone characterization of harmonic cross-hubs -/

section HarmonicHubConeCharacterization

variable {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] (X : CrossBicomplex V₁ V₂)
  (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) (hw : X.IsPositiveWeight w)

private noncomputable def topFiberEdgeCell (v₂ : V₂) (x : X.topNeighborSet v₂) : X.Cell 0 0 :=
  (X.cellZeroZeroEquiv).symm ⟨(x.1, v₂), X.mem_topNeighborSet_iff.mp x.2⟩

omit [Finite V₁] [Finite V₂] in
private theorem topFiberEdgeCell_val (v₂ : V₂) (x : X.topNeighborSet v₂) :
    (topFiberEdgeCell X v₂ x).1 = ({x.1}, {v₂}) := rfl

omit [Finite V₁] [Finite V₂] in
private theorem cellZeroZeroEquiv_topFiberEdgeCell_fst (v₂ : V₂) (x : X.topNeighborSet v₂) :
    (X.cellZeroZeroEquiv (topFiberEdgeCell X v₂ x)).1.1 = x.1 := by
  simp [topFiberEdgeCell]

omit [Finite V₁] [Finite V₂] in
private theorem cellZeroZeroEquiv_topFiberEdgeCell_snd (v₂ : V₂) (x : X.topNeighborSet v₂) :
    (X.cellZeroZeroEquiv (topFiberEdgeCell X v₂ x)).1.2 = v₂ := by
  simp [topFiberEdgeCell]

private theorem harmonic_zero_zero_const_on_fiber_walk [LinearOrder V₁]
    {φ : WeightedCrossForm X w hw 0 0} (hφ : φ ∈ topHarmonicSpace X w hw 0 0) {v₂ : V₂}
    {x y : X.topNeighborSet v₂} (p : (X.topFiberComplex v₂).oneSkeleton.Walk x y) :
    φ (topFiberEdgeCell X v₂ x) = φ (topFiberEdgeCell X v₂ y) := by
  classical
  have hkerCob : topCoboundary X w hw 0 0 φ = 0 :=
    LinearMap.mem_ker.mp ((topHarmonicSpace_eq_inf_ker X w hw 0 0).le hφ).2
  induction p with
  | nil => rfl
  | @cons a b c hadj q ih =>
    rw [← ih]
    rw [AbstractSimplicialComplex.oneSkeleton_adj, CrossBicomplex.mem_topFiberComplex_iff] at hadj
    obtain ⟨hne_sub, _, hmem_map⟩ := hadj
    have hne : a.1 ≠ b.1 := fun h ↦ hne_sub (Subtype.ext h)
    have hmem : ({a.1, b.1}, {v₂}) ∈ X := by
      simpa [Finset.map_insert] using hmem_map
    let tri : X.Cell ((0 + 1 : ℕ) : ℤ) 0 :=
      ⟨({a.1, b.1}, {v₂}), hmem, by rw [Finset.card_pair hne]; norm_num, by simp⟩
    have h0 : topCoboundary X w hw ((0 : ℕ) : ℤ) 0 φ tri = 0 :=
      congrArg (fun ψ ↦ ψ tri) hkerCob
    rw [topCoboundary_apply_succ, Fin.sum_univ_two] at h0
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, one_mul] at h0
    have htv : tri.topVertex = ![min a.1 b.1, max a.1 b.1] := by
      refine (Finset.orderEmbOfFin_unique (α := V₁) _ ?_ ?_).symm
      · intro i
        fin_cases i <;> rcases le_total a.1 b.1 with h | h <;>
          simp [tri, h]
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp at hij
        exact min_lt_max.mpr hne
    have hf0 : CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.topFace tri 0) =
        (X.cellZeroZeroEquiv).symm ⟨(max a.1 b.1, v₂),
          by rcases le_total a.1 b.1 with h | h
             · simp [max_eq_right h, X.mem_topNeighborSet_iff.mp b.2]
             · simp [max_eq_left h, X.mem_topNeighborSet_iff.mp a.2]⟩ := by
      refine CrossBicomplex.Cell.ext (Prod.ext ?_ rfl)
      have htv0 : tri.topVertex 0 = min a.1 b.1 := congrFun htv 0
      have hfst : (CrossBicomplex.Cell.topFace tri 0).1.1 =
          ({a.1, b.1} : Finset V₁).erase (tri.topVertex 0) :=
        congrArg Prod.fst (CrossBicomplex.Cell.topFace_val tri 0)
      change (CrossBicomplex.Cell.topFace tri 0).1.1 = {max a.1 b.1}
      rw [hfst, htv0]
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      rcases le_total a.1 b.1 with h | h
      · rw [min_eq_left h, max_eq_right h]; grind
      · rw [min_eq_right h, max_eq_left h]; grind
    have hf1 : CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.topFace tri 1) =
        (X.cellZeroZeroEquiv).symm ⟨(min a.1 b.1, v₂),
          by rcases le_total a.1 b.1 with h | h
             · simp [min_eq_left h, X.mem_topNeighborSet_iff.mp a.2]
             · simp [min_eq_right h, X.mem_topNeighborSet_iff.mp b.2]⟩ := by
      refine CrossBicomplex.Cell.ext (Prod.ext ?_ rfl)
      have htv1 : tri.topVertex 1 = max a.1 b.1 := congrFun htv 1
      have hfst : (CrossBicomplex.Cell.topFace tri 1).1.1 =
          ({a.1, b.1} : Finset V₁).erase (tri.topVertex 1) :=
        congrArg Prod.fst (CrossBicomplex.Cell.topFace_val tri 1)
      change (CrossBicomplex.Cell.topFace tri 1).1.1 = {min a.1 b.1}
      rw [hfst, htv1]
      ext z
      simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      rcases le_total a.1 b.1 with h | h
      · rw [min_eq_left h, max_eq_right h]; grind
      · rw [min_eq_right h, max_eq_left h]; grind
    rw [hf0, hf1] at h0
    rcases le_total a.1 b.1 with h | h
    · have ha_eq : topFiberEdgeCell X v₂ a =
          (X.cellZeroZeroEquiv).symm ⟨(min a.1 b.1, v₂), by
            simp [min_eq_left h, X.mem_topNeighborSet_iff.mp a.2]⟩ :=
        CrossBicomplex.Cell.ext (by simp [topFiberEdgeCell_val, min_eq_left h])
      have hb_eq : topFiberEdgeCell X v₂ b =
          (X.cellZeroZeroEquiv).symm ⟨(max a.1 b.1, v₂), by
            simp [max_eq_right h, X.mem_topNeighborSet_iff.mp b.2]⟩ :=
        CrossBicomplex.Cell.ext (by simp [topFiberEdgeCell_val, max_eq_right h])
      rw [ha_eq, hb_eq]
      linarith
    · have ha_eq : topFiberEdgeCell X v₂ a =
          (X.cellZeroZeroEquiv).symm ⟨(max a.1 b.1, v₂), by
            simp [max_eq_left h, X.mem_topNeighborSet_iff.mp a.2]⟩ :=
        CrossBicomplex.Cell.ext (by simp [topFiberEdgeCell_val, max_eq_left h])
      have hb_eq : topFiberEdgeCell X v₂ b =
          (X.cellZeroZeroEquiv).symm ⟨(min a.1 b.1, v₂), by
            simp [min_eq_right h, X.mem_topNeighborSet_iff.mp b.2]⟩ :=
        CrossBicomplex.Cell.ext (by simp [topFiberEdgeCell_val, min_eq_right h])
      rw [ha_eq, hb_eq]
      linarith

private noncomputable def topFiberComponentWeight (v₂ : V₂)
    (C : (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent) : ℝ :=
  by
    classical
    let _ := Fintype.ofFinite (X.topNeighborSet v₂)
    exact ∑ x : X.topNeighborSet v₂,
      if (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk x = C then
        w (topFiberEdgeCell X v₂ x)
      else 0

omit [Finite V₂] in
private theorem topFiberComponentWeight_pos (hw : X.IsPositiveWeight w) (v₂ : V₂)
    (C : (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent) :
    0 < topFiberComponentWeight X w v₂ C := by
  classical
  let _ := Fintype.ofFinite (X.topNeighborSet v₂)
  dsimp only [topFiberComponentWeight]
  obtain ⟨x₀, hx₀⟩ := C.exists_rep
  refine Finset.sum_pos' (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
  · split_ifs
    · exact (hw _).le
    · exact le_refl 0
  · have hx₀' : (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk x₀ = C := hx₀
    rw [ite_eq_left hx₀']
    exact hw _

private noncomputable def topComponentHarmonicForm (v₂ : V₂)
    (C₁ C₂ : (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent) :
    WeightedCrossForm X w hw 0 0 :=
  by
    classical
    exact
      ⟨fun a ↦
        if h2 : (X.cellZeroZeroEquiv a).1.2 = v₂ then
          let x : X.topNeighborSet v₂ := ⟨(X.cellZeroZeroEquiv a).1.1,
            X.mem_topNeighborSet_iff.mpr
              (by simpa [h2] using (X.cellZeroZeroEquiv a).2)⟩
          let Cx := (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk x
          if Cx = C₁ then (topFiberComponentWeight X w v₂ C₁)⁻¹
          else if Cx = C₂ then -(topFiberComponentWeight X w v₂ C₂)⁻¹
          else 0
        else 0⟩

omit [Finite V₂] in
private theorem topComponentHarmonicForm_apply_topFiberEdgeCell (v₂ : V₂)
    (C₁ C₂ : (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent) (hne : C₁ ≠ C₂)
    (x : X.topNeighborSet v₂) :
    topComponentHarmonicForm X w hw v₂ C₁ C₂ (topFiberEdgeCell X v₂ x) =
      by
        classical
        exact
          (if (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk x = C₁ then
            (topFiberComponentWeight X w v₂ C₁)⁻¹ else 0) -
          (if (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk x = C₂ then
            (topFiberComponentWeight X w v₂ C₂)⁻¹ else 0) := by
  classical
  have h2 : (X.cellZeroZeroEquiv (topFiberEdgeCell X v₂ x)).1.2 = v₂ :=
    cellZeroZeroEquiv_topFiberEdgeCell_snd X v₂ x
  have h1 : (X.cellZeroZeroEquiv (topFiberEdgeCell X v₂ x)).1.1 = x.1 :=
    cellZeroZeroEquiv_topFiberEdgeCell_fst X v₂ x
  dsimp only [topComponentHarmonicForm, WeightedCrossForm.coe_mk]
  refine (dite_eq_left h2).trans ?_
  have hx_eq : (⟨(X.cellZeroZeroEquiv (topFiberEdgeCell X v₂ x)).1.1,
      X.mem_topNeighborSet_iff.mpr
        (by simpa [h2] using (X.cellZeroZeroEquiv (topFiberEdgeCell X v₂ x)).2)⟩ :
      X.topNeighborSet v₂) = x := Subtype.ext h1
  rw [hx_eq]
  by_cases hc1 : (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk x = C₁
  · have hc2 : (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk x ≠ C₂ :=
      fun h ↦ hne (hc1.symm.trans h)
    rw [ite_eq_left hc1, ite_eq_left hc1, ite_eq_right hc2, sub_zero]
  · rw [ite_eq_right hc1, ite_eq_right hc1, zero_sub]
    by_cases hc2 : (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk x = C₂
    · rw [ite_eq_left hc2, ite_eq_left hc2]
    · rw [ite_eq_right hc2, ite_eq_right hc2, neg_zero]

omit [Finite V₂] in
private theorem topComponentHarmonicForm_apply_ne (v₂ : V₂)
    (C₁ C₂ : (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent)
    {a : X.Cell 0 0} (hne : (X.cellZeroZeroEquiv a).1.2 ≠ v₂) :
    topComponentHarmonicForm X w hw v₂ C₁ C₂ a = 0 := by
  dsimp only [topComponentHarmonicForm, WeightedCrossForm.coe_mk]
  exact dite_eq_right (fun h ↦ absurd h hne)

private theorem topComponentHarmonicForm_mem [LinearOrder V₁] (v₂ : V₂)
    (C₁ C₂ : (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent) (hne : C₁ ≠ C₂) :
    topComponentHarmonicForm X w hw v₂ C₁ C₂ ∈ topHarmonicSpace X w hw 0 0 := by
  classical
  let _ := Fintype.ofFinite (X.topNeighborSet v₂)
  let _ := Fintype.ofFinite (X.Cell 0 0)
  rw [topHarmonicSpace_eq_inf_ker, Submodule.mem_inf, ← topWeightScaleEquiv_mem_ker_iff,
    LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · ext d
    rw [Finsupp.zero_apply]
    let d₀ : X.Cell (-1) 0 := CrossBicomplex.Cell.cast (by omega) rfl d
    let v₂' : V₂ := X.cellNegOneZeroEquiv d₀
    have hd_val : d.1 = (∅, {v₂'}) := (X.cellNegOneZeroEquiv_apply_eq_iff (a := d₀)).mp rfl
    conv_lhs => rw [← (topWeightScaleEquiv X w hw 0 0
      (topComponentHarmonicForm X w hw v₂ C₁ C₂)).sum_single]
    rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_subset (Finset.subset_univ _)]
    · have hterm : ∀ a : X.Cell 0 0,
          (topBoundary X ℝ 0 0
            (Finsupp.single a
              (topWeightScaleEquiv X w hw 0 0
                (topComponentHarmonicForm X w hw v₂ C₁ C₂) a))) d =
            if (X.cellZeroZeroEquiv a).1.2 = v₂' then
              w a * topComponentHarmonicForm X w hw v₂ C₁ C₂ a
            else 0 := by
        intro a
        have hsing : topBoundary X ℝ 0 0
            (Finsupp.single a
              (topWeightScaleEquiv X w hw 0 0
                (topComponentHarmonicForm X w hw v₂ C₁ C₂) a)) =
            (topWeightScaleEquiv X w hw 0 0
              (topComponentHarmonicForm X w hw v₂ C₁ C₂) a) •
              Finsupp.single (CrossBicomplex.Cell.cast (by omega) rfl
                (CrossBicomplex.Cell.botHoriz a (le_refl 0))) (1 : ℝ) := by
          rw [topBoundary_single, topBoundaryCell_zero_of_nonneg X ℝ (le_refl 0) a]
        have hsing_d := congrArg (fun z ↦ z d) hsing
        rw [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at hsing_d
        have heq_iff : (CrossBicomplex.Cell.cast (by omega : ((0 : ℤ) - 1) = -1) rfl
              (CrossBicomplex.Cell.botHoriz a (le_refl 0)) = d) ↔
            (X.cellZeroZeroEquiv a).1.2 = v₂' := by
          constructor
          · intro h
            have h2 : a.1.2 = {v₂'} := (congrArg (fun c ↦ c.1.2) h).trans (congrArg Prod.snd hd_val)
            have ha := (X.cellZeroZeroEquiv_apply_eq_iff (a := a)).mp rfl
            rw [ha] at h2
            exact Finset.singleton_injective h2
          · intro h
            apply CrossBicomplex.Cell.ext
            have ha := (X.cellZeroZeroEquiv_apply_eq_iff (a := a)).mp rfl
            exact Prod.ext (congrArg Prod.fst hd_val).symm
              (by change a.1.2 = d.1.2; rw [ha, hd_val, h])
        refine hsing_d.trans ?_
        rw [topWeightScaleEquiv_apply]
        by_cases hc : (X.cellZeroZeroEquiv a).1.2 = v₂'
        · have hL : (if CrossBicomplex.Cell.cast (by omega : ((0 : ℤ) - 1) = -1) rfl
              (CrossBicomplex.Cell.botHoriz a (le_refl 0)) = d then (1 : ℝ) else 0) = 1 :=
            ite_eq_left (heq_iff.mpr hc)
          have hR : (if (X.cellZeroZeroEquiv a).1.2 = v₂' then
              w a * topComponentHarmonicForm X w hw v₂ C₁ C₂ a else 0) =
              w a * topComponentHarmonicForm X w hw v₂ C₁ C₂ a :=
            ite_eq_left hc
          exact (congrArg _ hL).trans ((mul_one _).trans hR.symm)
        · have hL : (if CrossBicomplex.Cell.cast (by omega : ((0 : ℤ) - 1) = -1) rfl
              (CrossBicomplex.Cell.botHoriz a (le_refl 0)) = d then (1 : ℝ) else 0) = 0 :=
            ite_eq_right fun h ↦ absurd (heq_iff.mp h) hc
          have hR : (if (X.cellZeroZeroEquiv a).1.2 = v₂' then
              w a * topComponentHarmonicForm X w hw v₂ C₁ C₂ a else 0) = 0 :=
            ite_eq_right hc
          exact (congrArg _ hL).trans ((mul_zero _).trans hR.symm)
      simp_rw [hterm]
      by_cases hv : v₂' = v₂
      · subst hv
        let emb : X.topNeighborSet v₂' ↪ X.Cell 0 0 :=
          ⟨topFiberEdgeCell X v₂', fun x y h ↦ Subtype.ext
            ((cellZeroZeroEquiv_topFiberEdgeCell_fst X v₂' x).symm.trans
              ((congrArg (fun c ↦ (X.cellZeroZeroEquiv c).1.1) h).trans
                (cellZeroZeroEquiv_topFiberEdgeCell_fst X v₂' y)))⟩
        have hmap : ∑ x : X.topNeighborSet v₂',
              w (emb x) * topComponentHarmonicForm X w hw v₂' C₁ C₂ (emb x) =
            ∑ a ∈ Finset.univ.map emb,
              if (X.cellZeroZeroEquiv a).1.2 = v₂' then
                w a * topComponentHarmonicForm X w hw v₂' C₁ C₂ a
              else 0 := by
          rw [Finset.sum_map]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          change w (topFiberEdgeCell X v₂' x) *
              topComponentHarmonicForm X w hw v₂' C₁ C₂ (topFiberEdgeCell X v₂' x) =
            if (X.cellZeroZeroEquiv (topFiberEdgeCell X v₂' x)).1.2 = v₂' then
              w (topFiberEdgeCell X v₂' x) *
                topComponentHarmonicForm X w hw v₂' C₁ C₂ (topFiberEdgeCell X v₂' x)
            else 0
          rw [ite_eq_left (cellZeroZeroEquiv_topFiberEdgeCell_snd X v₂' x)]
        have hsub : ∑ a ∈ Finset.univ.map emb,
              (if (X.cellZeroZeroEquiv a).1.2 = v₂' then
                w a * topComponentHarmonicForm X w hw v₂' C₁ C₂ a
              else 0) =
            ∑ a : X.Cell 0 0,
              if (X.cellZeroZeroEquiv a).1.2 = v₂' then
                w a * topComponentHarmonicForm X w hw v₂' C₁ C₂ a
              else 0 := by
          refine Finset.sum_subset (Finset.subset_univ _) fun a _ hnot ↦ ?_
          rw [ite_eq_right]
          intro ha2
          apply hnot
          rw [Finset.mem_map]
          have ha_mem : ({(X.cellZeroZeroEquiv a).1.1}, {v₂'}) ∈ X := by
            simpa [ha2] using (X.cellZeroZeroEquiv a).2
          refine ⟨⟨(X.cellZeroZeroEquiv a).1.1, X.mem_topNeighborSet_iff.mpr ha_mem⟩,
            Finset.mem_univ _, CrossBicomplex.Cell.ext ?_⟩
          have ha_pair := (X.cellZeroZeroEquiv_apply_eq_iff (a := a)).mp rfl
          change (topFiberEdgeCell X v₂' _).1 = a.1
          simp [topFiberEdgeCell_val, ha_pair, ha2]
        rw [← hsub, ← hmap]
        have hsplit : ∀ x : X.topNeighborSet v₂',
            w (emb x) * topComponentHarmonicForm X w hw v₂' C₁ C₂ (emb x) =
              (if (X.topFiberComplex v₂').oneSkeleton.connectedComponentMk x = C₁ then
                w (emb x) * (topFiberComponentWeight X w v₂' C₁)⁻¹ else 0) -
              (if (X.topFiberComplex v₂').oneSkeleton.connectedComponentMk x = C₂ then
                w (emb x) * (topFiberComponentWeight X w v₂' C₂)⁻¹ else 0) := by
          intro x
          change w (topFiberEdgeCell X v₂' x) *
            topComponentHarmonicForm X w hw v₂' C₁ C₂ (topFiberEdgeCell X v₂' x) =
            (if (X.topFiberComplex v₂').oneSkeleton.connectedComponentMk x = C₁ then
              w (topFiberEdgeCell X v₂' x) * (topFiberComponentWeight X w v₂' C₁)⁻¹ else 0) -
            (if (X.topFiberComplex v₂').oneSkeleton.connectedComponentMk x = C₂ then
              w (topFiberEdgeCell X v₂' x) * (topFiberComponentWeight X w v₂' C₂)⁻¹ else 0)
          rw [topComponentHarmonicForm_apply_topFiberEdgeCell X w hw v₂' C₁ C₂ hne x]
          split_ifs <;> ring
        simp_rw [hsplit, Finset.sum_sub_distrib]
        have hW1 : (∑ x : X.topNeighborSet v₂',
            if (X.topFiberComplex v₂').oneSkeleton.connectedComponentMk x = C₁ then
              w (emb x) * (topFiberComponentWeight X w v₂' C₁)⁻¹ else 0) =
            topFiberComponentWeight X w v₂' C₁ * (topFiberComponentWeight X w v₂' C₁)⁻¹ := by
          calc (∑ x : X.topNeighborSet v₂',
                if (X.topFiberComplex v₂').oneSkeleton.connectedComponentMk x = C₁ then
                  w (emb x) * (topFiberComponentWeight X w v₂' C₁)⁻¹ else 0)
              = ∑ x : X.topNeighborSet v₂',
                  (if (X.topFiberComplex v₂').oneSkeleton.connectedComponentMk x = C₁ then
                    w (topFiberEdgeCell X v₂' x) else 0) *
                    (topFiberComponentWeight X w v₂' C₁)⁻¹ := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                change (if (X.topFiberComplex v₂').oneSkeleton.connectedComponentMk x = C₁ then
                    w (topFiberEdgeCell X v₂' x) * (topFiberComponentWeight X w v₂' C₁)⁻¹ else 0) =
                  (if (X.topFiberComplex v₂').oneSkeleton.connectedComponentMk x = C₁ then
                    w (topFiberEdgeCell X v₂' x) else 0) * (topFiberComponentWeight X w v₂' C₁)⁻¹
                split_ifs <;> ring
            _ = topFiberComponentWeight X w v₂' C₁ * (topFiberComponentWeight X w v₂' C₁)⁻¹ := by
                rw [← Finset.sum_mul]
                rfl
        have hW2 : (∑ x : X.topNeighborSet v₂',
            if (X.topFiberComplex v₂').oneSkeleton.connectedComponentMk x = C₂ then
              w (emb x) * (topFiberComponentWeight X w v₂' C₂)⁻¹ else 0) =
            topFiberComponentWeight X w v₂' C₂ * (topFiberComponentWeight X w v₂' C₂)⁻¹ := by
          calc (∑ x : X.topNeighborSet v₂',
                if (X.topFiberComplex v₂').oneSkeleton.connectedComponentMk x = C₂ then
                  w (emb x) * (topFiberComponentWeight X w v₂' C₂)⁻¹ else 0)
              = ∑ x : X.topNeighborSet v₂',
                  (if (X.topFiberComplex v₂').oneSkeleton.connectedComponentMk x = C₂ then
                    w (topFiberEdgeCell X v₂' x) else 0) *
                    (topFiberComponentWeight X w v₂' C₂)⁻¹ := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                change (if (X.topFiberComplex v₂').oneSkeleton.connectedComponentMk x = C₂ then
                    w (topFiberEdgeCell X v₂' x) * (topFiberComponentWeight X w v₂' C₂)⁻¹ else 0) =
                  (if (X.topFiberComplex v₂').oneSkeleton.connectedComponentMk x = C₂ then
                    w (topFiberEdgeCell X v₂' x) else 0) * (topFiberComponentWeight X w v₂' C₂)⁻¹
                split_ifs <;> ring
            _ = topFiberComponentWeight X w v₂' C₂ * (topFiberComponentWeight X w v₂' C₂)⁻¹ := by
                rw [← Finset.sum_mul]
                rfl
        rw [hW1, hW2, mul_inv_cancel₀ (topFiberComponentWeight_pos X w hw v₂' C₁).ne',
          mul_inv_cancel₀ (topFiberComponentWeight_pos X w hw v₂' C₂).ne', sub_self]
      · refine Finset.sum_eq_zero fun a _ ↦ ?_
        by_cases ha2 : (X.cellZeroZeroEquiv a).1.2 = v₂'
        · rw [ite_eq_left ha2,
            topComponentHarmonicForm_apply_ne X w hw v₂ C₁ C₂ (by rw [ha2]; exact hv), mul_zero]
        · exact ite_eq_right ha2
    · intro a _ hnot
      rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_zero, map_zero, Finsupp.zero_apply]
  · ext c
    let c' : X.Cell ((0 + 1 : ℕ) : ℤ) 0 := CrossBicomplex.Cell.cast (by omega) rfl c
    have hc_eq : c = CrossBicomplex.Cell.cast (by omega) rfl c' := CrossBicomplex.Cell.ext rfl
    have h0 : topCoboundary X w hw ((0 : ℕ) : ℤ) 0
        (topComponentHarmonicForm X w hw v₂ C₁ C₂) c' =
        ∑ i : Fin (0 + 2), (-1 : ℝ) ^ (i : ℕ) *
          topComponentHarmonicForm X w hw v₂ C₁ C₂
            (CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.topFace c' i)) :=
      topCoboundary_apply_succ X w hw (topComponentHarmonicForm X w hw v₂ C₁ C₂) c'
    rw [WeightedCrossForm.zero_apply]
    have hlhs : topCoboundary X w hw 0 0 (topComponentHarmonicForm X w hw v₂ C₁ C₂) c =
        topCoboundary X w hw ((0 : ℕ) : ℤ) 0 (topComponentHarmonicForm X w hw v₂ C₁ C₂) c' := by
      rw [hc_eq]; rfl
    refine hlhs.trans (h0.trans ?_)
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, one_mul]
    let f0 : X.Cell 0 0 :=
      CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.topFace c' 0)
    let f1 : X.Cell 0 0 :=
      CrossBicomplex.Cell.cast (by omega) rfl (CrossBicomplex.Cell.topFace c' 1)
    have hf0_snd : f0.1.2 = c'.1.2 := rfl
    have hf1_snd : f1.1.2 = c'.1.2 := rfl
    have hc2_card : c'.1.2.card = 1 := by have := c'.card_snd; omega
    obtain ⟨w₂, hc2⟩ := Finset.card_eq_one.mp hc2_card
    by_cases hw₂ : w₂ = v₂
    · subst hw₂
      have hf0_2 : (X.cellZeroZeroEquiv f0).1.2 = w₂ := by
        have h := (X.cellZeroZeroEquiv_apply_eq_iff (a := f0)).mp rfl
        exact Finset.singleton_injective ((congrArg Prod.snd h).symm.trans (hf0_snd.trans hc2))
      have hf1_2 : (X.cellZeroZeroEquiv f1).1.2 = w₂ := by
        have h := (X.cellZeroZeroEquiv_apply_eq_iff (a := f1)).mp rfl
        exact Finset.singleton_injective ((congrArg Prod.snd h).symm.trans (hf1_snd.trans hc2))
      let x0 : X.topNeighborSet w₂ := ⟨(X.cellZeroZeroEquiv f0).1.1,
        X.mem_topNeighborSet_iff.mpr (by simpa [hf0_2] using (X.cellZeroZeroEquiv f0).2)⟩
      let x1 : X.topNeighborSet w₂ := ⟨(X.cellZeroZeroEquiv f1).1.1,
        X.mem_topNeighborSet_iff.mpr (by simpa [hf1_2] using (X.cellZeroZeroEquiv f1).2)⟩
      have hf0_eq : f0 = topFiberEdgeCell X w₂ x0 := by
        apply CrossBicomplex.Cell.ext
        have h := (X.cellZeroZeroEquiv_apply_eq_iff (a := f0)).mp rfl
        simp [topFiberEdgeCell_val, x0, h, hf0_2]
      have hf1_eq : f1 = topFiberEdgeCell X w₂ x1 := by
        apply CrossBicomplex.Cell.ext
        have h := (X.cellZeroZeroEquiv_apply_eq_iff (a := f1)).mp rfl
        simp [topFiberEdgeCell_val, x1, h, hf1_2]
      have hadj : (X.topFiberComplex w₂).oneSkeleton.Adj x0 x1 := by
        rw [AbstractSimplicialComplex.oneSkeleton_adj, CrossBicomplex.mem_topFiberComplex_iff]
        have hf0_1 : x0.1 ∈ c'.1.1 := by
          have hsub : f0.1.1 ⊆ c'.1.1 := by
            change (CrossBicomplex.Cell.topFace c' 0).1.1 ⊆ c'.1.1
            rw [CrossBicomplex.Cell.topFace_val]
            exact Finset.erase_subset _ _
          have h := (X.cellZeroZeroEquiv_apply_eq_iff (a := f0)).mp rfl
          exact hsub (by simp [x0, h])
        have hf1_1 : x1.1 ∈ c'.1.1 := by
          have hsub : f1.1.1 ⊆ c'.1.1 := by
            change (CrossBicomplex.Cell.topFace c' 1).1.1 ⊆ c'.1.1
            rw [CrossBicomplex.Cell.topFace_val]
            exact Finset.erase_subset _ _
          have h := (X.cellZeroZeroEquiv_apply_eq_iff (a := f1)).mp rfl
          exact hsub (by simp [x1, h])
        have hne_x : x0.1 ≠ x1.1 := by
          intro heq
          change (X.cellZeroZeroEquiv f0).1.1 = (X.cellZeroZeroEquiv f1).1.1 at heq
          have hf_eq : f0 = f1 := CrossBicomplex.Cell.ext (Prod.ext
            (by rw [(congrArg Prod.fst ((X.cellZeroZeroEquiv_apply_eq_iff (a := f0)).mp rfl)),
              (congrArg Prod.fst ((X.cellZeroZeroEquiv_apply_eq_iff (a := f1)).mp rfl)), heq])
            (hf0_snd.trans hf1_snd.symm))
          have hface_eq := CrossBicomplex.Cell.topFace_injective c'
            (CrossBicomplex.Cell.ext (congrArg (fun a ↦ a.1) hf_eq))
          exact absurd hface_eq (by decide)
        have hpair_c : ({x0.1, x1.1} : Finset V₁) = c'.1.1 :=
          Finset.eq_of_subset_of_card_le
            (Finset.insert_subset_iff.mpr ⟨hf0_1, Finset.singleton_subset_iff.mpr hf1_1⟩)
            (by rw [Finset.card_pair hne_x]; have := c'.card_fst; omega)
        have hc_mem : (c'.1.1, {w₂}) ∈ X := by
          rw [← hc2]
          exact c'.2.1
        refine ⟨fun h ↦ hne_x (congrArg Subtype.val h), Finset.insert_nonempty _ _, ?_⟩
        simpa [Finset.map_insert, hpair_c] using hc_mem
      have hcomp_eq : (X.topFiberComplex w₂).oneSkeleton.connectedComponentMk x0 =
          (X.topFiberComplex w₂).oneSkeleton.connectedComponentMk x1 :=
        SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj
      change topComponentHarmonicForm X w hw w₂ C₁ C₂ f0 +
        -(topComponentHarmonicForm X w hw w₂ C₁ C₂ f1) = 0
      rw [hf0_eq, hf1_eq,
        topComponentHarmonicForm_apply_topFiberEdgeCell X w hw w₂ C₁ C₂ hne x0,
        topComponentHarmonicForm_apply_topFiberEdgeCell X w hw w₂ C₁ C₂ hne x1, hcomp_eq]
      ring
    · have hf0_ne : (X.cellZeroZeroEquiv f0).1.2 ≠ v₂ := by
        have h := (X.cellZeroZeroEquiv_apply_eq_iff (a := f0)).mp rfl
        have hs : ({(X.cellZeroZeroEquiv f0).1.2} : Finset V₂) = {w₂} :=
          (congrArg Prod.snd h).symm.trans (hf0_snd.trans hc2)
        rw [Finset.singleton_injective hs]
        exact hw₂
      have hf1_ne : (X.cellZeroZeroEquiv f1).1.2 ≠ v₂ := by
        have h := (X.cellZeroZeroEquiv_apply_eq_iff (a := f1)).mp rfl
        have hs : ({(X.cellZeroZeroEquiv f1).1.2} : Finset V₂) = {w₂} :=
          (congrArg Prod.snd h).symm.trans (hf1_snd.trans hc2)
        rw [Finset.singleton_injective hs]
        exact hw₂
      change topComponentHarmonicForm X w hw v₂ C₁ C₂ f0 +
        -(topComponentHarmonicForm X w hw v₂ C₁ C₂ f1) = 0
      rw [topComponentHarmonicForm_apply_ne X w hw v₂ C₁ C₂ hf0_ne,
        topComponentHarmonicForm_apply_ne X w hw v₂ C₁ C₂ hf1_ne, neg_zero, add_zero]

/-- A bottom node `v₂ : V₂` is a top harmonic cross-hub iff it is the apex of at least one top
cone `(u, u', v₂)` (`hodge.tex:169-172`). -/
theorem isTopHarmonicCrossHub_iff_exists_isTopCone [LinearOrder V₁] (v₂ : V₂) :
    IsTopHarmonicCrossHub X w hw v₂ ↔ ∃ u u' : V₁, IsTopCone X u u' v₂ := by
  classical
  constructor
  · rintro ⟨φ, hφ, v₁, hmem, hne⟩
    rw [Module.End.mem_eigenspace_iff, zero_smul] at hφ
    have hφH : φ ∈ topHarmonicSpace X w hw 0 0 := hφ
    by_contra hno
    push Not at hno
    have hreach : ∀ x y : X.topNeighborSet v₂,
        (X.topFiberComplex v₂).oneSkeleton.Reachable x y := by
      intro x y
      by_contra hnr
      exact hno x.1 y.1 ((isTopCone_iff_not_reachable
        (X.mem_topNeighborSet_iff.mp x.2) (X.mem_topNeighborSet_iff.mp y.2)).mpr hnr)
    let x₀ : X.topNeighborSet v₂ := ⟨v₁, X.mem_topNeighborSet_iff.mpr hmem⟩
    have hconst : ∀ x : X.topNeighborSet v₂,
        φ (topFiberEdgeCell X v₂ x) = φ (topFiberEdgeCell X v₂ x₀) := fun x ↦
      harmonic_zero_zero_const_on_fiber_walk X w hw hφH (hreach x x₀).some
    have hkerB : topBoundary X ℝ 0 0 (topWeightScaleEquiv X w hw 0 0 φ) = 0 :=
      (topWeightScaleEquiv_mem_ker_iff X w hw φ).mpr
        ((topHarmonicSpace_eq_inf_ker X w hw 0 0).le hφH).1
    let d : X.Cell ((0 : ℤ) - 1) 0 :=
      CrossBicomplex.Cell.cast (by omega) rfl ((X.cellNegOneZeroEquiv).symm v₂)
    have hd_val : d.1 = (∅, {v₂}) := rfl
    have hd0 := congrArg (fun z ↦ z d) hkerB
    rw [Finsupp.zero_apply] at hd0
    let _ := Fintype.ofFinite (X.Cell 0 0)
    let _ := Fintype.ofFinite (X.topNeighborSet v₂)
    conv_lhs at hd0 => rw [← (topWeightScaleEquiv X w hw 0 0 φ).sum_single]
    rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_subset (Finset.subset_univ _)]
      at hd0
    · let emb : X.topNeighborSet v₂ ↪ X.Cell 0 0 :=
        ⟨topFiberEdgeCell X v₂, fun x y h ↦ Subtype.ext
          ((cellZeroZeroEquiv_topFiberEdgeCell_fst X v₂ x).symm.trans
            ((congrArg (fun c ↦ (X.cellZeroZeroEquiv c).1.1) h).trans
              (cellZeroZeroEquiv_topFiberEdgeCell_fst X v₂ y)))⟩
      have hterm_out : ∀ a ∈ (Finset.univ : Finset (X.Cell 0 0)), a ∉ Finset.univ.map emb →
          (topBoundary X ℝ 0 0
            (Finsupp.single a (topWeightScaleEquiv X w hw 0 0 φ a))) d = 0 := by
        intro a _ hnot
        have hsing : topBoundary X ℝ 0 0
            (Finsupp.single a (topWeightScaleEquiv X w hw 0 0 φ a)) =
            (topWeightScaleEquiv X w hw 0 0 φ a) •
              Finsupp.single (CrossBicomplex.Cell.cast (by omega) rfl
                (CrossBicomplex.Cell.botHoriz a (le_refl 0))) (1 : ℝ) := by
          rw [topBoundary_single, topBoundaryCell_zero_of_nonneg X ℝ (le_refl 0) a]
        have hsing_d := congrArg (fun z ↦ z d) hsing
        rw [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at hsing_d
        have hne_d : CrossBicomplex.Cell.cast (by omega : ((0 : ℤ) - 1) = -1) rfl
            (CrossBicomplex.Cell.botHoriz a (le_refl 0)) ≠ d := by
          intro heq
          have ha2 : a.1.2 = {v₂} := (congrArg (fun c ↦ c.1.2) heq).trans (congrArg Prod.snd hd_val)
          have ha_pair := (X.cellZeroZeroEquiv_apply_eq_iff (a := a)).mp rfl
          have ha2' : (X.cellZeroZeroEquiv a).1.2 = v₂ :=
            Finset.singleton_injective ((congrArg Prod.snd ha_pair).symm.trans ha2)
          apply hnot
          rw [Finset.mem_map]
          have ha_mem : ({(X.cellZeroZeroEquiv a).1.1}, {v₂}) ∈ X := by
            simpa [ha2'] using (X.cellZeroZeroEquiv a).2
          refine ⟨⟨(X.cellZeroZeroEquiv a).1.1, X.mem_topNeighborSet_iff.mpr ha_mem⟩,
            Finset.mem_univ _, CrossBicomplex.Cell.ext ?_⟩
          have ha_pair := (X.cellZeroZeroEquiv_apply_eq_iff (a := a)).mp rfl
          change (topFiberEdgeCell X v₂ _).1 = a.1
          simp [topFiberEdgeCell_val, ha_pair, ha2']
        exact hsing_d.trans (by rw [ite_eq_right hne_d, mul_zero])
      have hsum_sub : ∑ a ∈ Finset.univ.map emb,
            (topBoundary X ℝ 0 0
              (Finsupp.single a (topWeightScaleEquiv X w hw 0 0 φ a))) d =
          ∑ a : X.Cell 0 0,
            (topBoundary X ℝ 0 0
              (Finsupp.single a (topWeightScaleEquiv X w hw 0 0 φ a))) d :=
        Finset.sum_subset (Finset.subset_univ _) hterm_out
      have hsum_map : ∑ a ∈ Finset.univ.map emb,
            (topBoundary X ℝ 0 0
              (Finsupp.single a (topWeightScaleEquiv X w hw 0 0 φ a))) d =
          (∑ x : X.topNeighborSet v₂, w (emb x)) * φ (topFiberEdgeCell X v₂ x₀) := by
        rw [Finset.sum_map, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hsing : topBoundary X ℝ 0 0
            (Finsupp.single (emb x) (topWeightScaleEquiv X w hw 0 0 φ (emb x))) =
            (topWeightScaleEquiv X w hw 0 0 φ (emb x)) •
              Finsupp.single (CrossBicomplex.Cell.cast (by omega) rfl
                (CrossBicomplex.Cell.botHoriz (emb x) (le_refl 0))) (1 : ℝ) := by
          rw [topBoundary_single, topBoundaryCell_zero_of_nonneg X ℝ (le_refl 0) (emb x)]
        have hsing_d := congrArg (fun z ↦ z d) hsing
        rw [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at hsing_d
        have heq_d : CrossBicomplex.Cell.cast (by omega : ((0 : ℤ) - 1) = -1) rfl
            (CrossBicomplex.Cell.botHoriz (emb x) (le_refl 0)) = d :=
          CrossBicomplex.Cell.ext rfl
        refine hsing_d.trans ?_
        rw [ite_eq_left heq_d, mul_one, topWeightScaleEquiv_apply]
        change w (emb x) * φ (topFiberEdgeCell X v₂ x) = _
        rw [hconst x]
      rw [← hsum_sub, hsum_map, mul_eq_zero] at hd0
      have hw_pos : 0 < ∑ x : X.topNeighborSet v₂, w (emb x) :=
        Finset.sum_pos (fun x _ ↦ hw _) ⟨x₀, Finset.mem_univ x₀⟩
      rcases hd0 with hw0 | hφ0
      · linarith
      · exact hne hφ0
    · intro a _ hnot
      rw [Finsupp.notMem_support_iff.mp hnot, Finsupp.single_zero, map_zero, Finsupp.zero_apply]
  · rintro ⟨u, u', hcone⟩
    let xu : X.topNeighborSet v₂ := ⟨u, X.mem_topNeighborSet_iff.mpr hcone.1⟩
    let xu' : X.topNeighborSet v₂ := ⟨u', X.mem_topNeighborSet_iff.mpr hcone.2.1⟩
    let Cu := (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk xu
    let Cu' := (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk xu'
    have hneC : Cu ≠ Cu' := fun h ↦
      ((isTopCone_iff_not_reachable hcone.1 hcone.2.1).mp hcone)
        (SimpleGraph.ConnectedComponent.exact h)
    refine ⟨topComponentHarmonicForm X w hw v₂ Cu Cu', ?_, u, hcone.1, ?_⟩
    · rw [Module.End.mem_eigenspace_iff, zero_smul]
      exact topComponentHarmonicForm_mem X w hw v₂ Cu Cu' hneC
    · change topComponentHarmonicForm X w hw v₂ Cu Cu' (topFiberEdgeCell X v₂ xu) ≠ 0
      rw [topComponentHarmonicForm_apply_topFiberEdgeCell X w hw v₂ Cu Cu' hneC xu]
      rw [ite_eq_left rfl, ite_eq_right hneC, sub_zero]
      exact inv_ne_zero (topFiberComponentWeight_pos X w hw v₂ Cu).ne'

/-- A bottom node `v₂ : V₂` is a top harmonic cross-hub iff `(X.topFiberComplex v₂).oneSkeleton`
has at least `2` connected components. -/
theorem isTopHarmonicCrossHub_iff_two_le_card_connectedComponent [LinearOrder V₁] (v₂ : V₂) :
    IsTopHarmonicCrossHub X w hw v₂ ↔
      2 ≤ Nat.card (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent := by
  let _ := Fintype.ofFinite (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent
  rw [isTopHarmonicCrossHub_iff_exists_isTopCone, Nat.card_eq_fintype_card,
    show (2 ≤ Fintype.card (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent) ↔
      1 < Fintype.card (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent by omega,
    Fintype.one_lt_card_iff]
  constructor
  · rintro ⟨u, u', hcone⟩
    let xu : X.topNeighborSet v₂ := ⟨u, X.mem_topNeighborSet_iff.mpr hcone.1⟩
    let xu' : X.topNeighborSet v₂ := ⟨u', X.mem_topNeighborSet_iff.mpr hcone.2.1⟩
    have hne : (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk xu ≠
        (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk xu' := fun h ↦
      ((isTopCone_iff_not_reachable hcone.1 hcone.2.1).mp hcone)
        (SimpleGraph.ConnectedComponent.exact h)
    exact ⟨_, _, hne⟩
  · rintro ⟨C₁, C₂, hne⟩
    obtain ⟨x₁, rfl⟩ := C₁.exists_rep
    obtain ⟨x₂, rfl⟩ := C₂.exists_rep
    refine ⟨x₁.1, x₂.1, (isTopCone_iff_not_reachable
      (X.mem_topNeighborSet_iff.mp x₁.2) (X.mem_topNeighborSet_iff.mp x₂.2)).mpr ?_⟩
    exact fun hr ↦ hne (SimpleGraph.ConnectedComponent.sound hr)

/-- Whenever `v₂ : V₂` is a top harmonic cross-hub, its top harmonic cross-cluster equals its
entire top neighbor set `X.topNeighborSet v₂` (`hodge.tex:170`). -/
theorem topHarmonicCrossCluster_eq_topNeighborSet [LinearOrder V₁] {v₂ : V₂}
    (hhub : IsTopHarmonicCrossHub X w hw v₂) :
    topHarmonicCrossCluster X w hw v₂ = X.topNeighborSet v₂ := by
  apply Set.Subset.antisymm (topSpectralCrossCluster_subset_topNeighborSet X w hw 0 v₂)
  intro u hu
  let _ := Fintype.ofFinite (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent
  have hcard := (isTopHarmonicCrossHub_iff_two_le_card_connectedComponent X w hw v₂).mp hhub
  rw [Nat.card_eq_fintype_card,
    show (2 ≤ Fintype.card (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent) ↔
      1 < Fintype.card (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent by omega,
    Fintype.one_lt_card_iff] at hcard
  obtain ⟨C₁, C₂, hne⟩ := hcard
  let xu : X.topNeighborSet v₂ := ⟨u, hu⟩
  let Cu := (X.topFiberComplex v₂).oneSkeleton.connectedComponentMk xu
  have hex : ∃ C' : (X.topFiberComplex v₂).oneSkeleton.ConnectedComponent, Cu ≠ C' := by
    by_cases h1 : Cu = C₁
    · exact ⟨C₂, h1 ▸ hne⟩
    · exact ⟨C₁, h1⟩
  obtain ⟨C', hne'⟩ := hex
  have hu_mem : ({u}, {v₂}) ∈ X := X.mem_topNeighborSet_iff.mp hu
  refine ⟨hu_mem, topComponentHarmonicForm X w hw v₂ Cu C', ?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, zero_smul]
    exact topComponentHarmonicForm_mem X w hw v₂ Cu C' hne'
  · change topComponentHarmonicForm X w hw v₂ Cu C' (topFiberEdgeCell X v₂ xu) ≠ 0
    rw [topComponentHarmonicForm_apply_topFiberEdgeCell X w hw v₂ Cu C' hne' xu]
    rw [ite_eq_left rfl, ite_eq_right hne', sub_zero]
    exact inv_ne_zero (topFiberComponentWeight_pos X w hw v₂ Cu).ne'

/-- A top node `v₁ : V₁` is a bottom harmonic cross-hub iff it is the apex of at least one bottom
cone `(u, u', v₁)`. -/
theorem isBotHarmonicCrossHub_iff_exists_isBotCone [LinearOrder V₂] (v₁ : V₁) :
    IsBotHarmonicCrossHub X w hw v₁ ↔ ∃ u u' : V₂, IsBotCone X u u' v₁ := by
  dsimp only [IsBotHarmonicCrossHub]
  rw [isBotSpectralCrossHub_iff_swap]
  exact isTopHarmonicCrossHub_iff_exists_isTopCone X.swap
    (WeightedCrossForm.swapWeight X w) (WeightedCrossForm.isPositiveWeight_swap X w hw) v₁

/-- A top node `v₁ : V₁` is a bottom harmonic cross-hub iff `(X.botFiberComplex v₁).oneSkeleton`
has at least `2` connected components. -/
theorem isBotHarmonicCrossHub_iff_two_le_card_connectedComponent [LinearOrder V₂] (v₁ : V₁) :
    IsBotHarmonicCrossHub X w hw v₁ ↔
      2 ≤ Nat.card (X.botFiberComplex v₁).oneSkeleton.ConnectedComponent := by
  dsimp only [IsBotHarmonicCrossHub]
  rw [isBotSpectralCrossHub_iff_swap]
  exact isTopHarmonicCrossHub_iff_two_le_card_connectedComponent X.swap
    (WeightedCrossForm.swapWeight X w) (WeightedCrossForm.isPositiveWeight_swap X w hw) v₁

/-- Whenever `v₁ : V₁` is a bottom harmonic cross-hub, its bottom harmonic cross-cluster equals
its entire bottom neighbor set `X.botNeighborSet v₁`. -/
theorem botHarmonicCrossCluster_eq_botNeighborSet [LinearOrder V₂] {v₁ : V₁}
    (hhub : IsBotHarmonicCrossHub X w hw v₁) :
    botHarmonicCrossCluster X w hw v₁ = X.botNeighborSet v₁ := by
  apply Set.Subset.antisymm (botSpectralCrossCluster_subset_botNeighborSet X w hw 0 v₁)
  intro u hu
  have hhub' : IsTopHarmonicCrossHub X.swap (WeightedCrossForm.swapWeight X w)
      (WeightedCrossForm.isPositiveWeight_swap X w hw) v₁ :=
    (isBotSpectralCrossHub_iff_swap X w hw).mp hhub
  have hu' : u ∈ topHarmonicCrossCluster X.swap (WeightedCrossForm.swapWeight X w)
      (WeightedCrossForm.isPositiveWeight_swap X w hw) v₁ := by
    rw [topHarmonicCrossCluster_eq_topNeighborSet]
    · exact X.mem_topNeighborSet_iff.mpr (X.mem_botNeighborSet_iff.mp hu)
    · exact hhub'
  obtain ⟨hmem', ψ, hψ, hne⟩ := hu'
  refine ⟨X.mem_botNeighborSet_iff.mp hu,
    (WeightedCrossForm.swapFormEquiv X w hw 0 0).symm ψ, ?_, ?_⟩
  · rw [Module.End.mem_eigenspace_iff, zero_smul] at hψ ⊢
    apply (WeightedCrossForm.swapFormEquiv X w hw 0 0).injective
    have hψ' : topCrossLaplacian X.swap (WeightedCrossForm.swapWeight X w)
        (WeightedCrossForm.isPositiveWeight_swap X w hw) 0 0 ψ = 0 := hψ
    exact (swapFormEquiv_botCrossLaplacian X w hw
      ((WeightedCrossForm.swapFormEquiv X w hw 0 0).symm ψ)).trans (by
        rw [LinearIsometryEquiv.apply_symm_apply, hψ', map_zero])
  · have hc : CrossBicomplex.Cell.swap
        ((X.cellZeroZeroEquiv).symm ⟨(v₁, u), X.mem_botNeighborSet_iff.mp hu⟩) =
        (X.swap.cellZeroZeroEquiv).symm ⟨(u, v₁), hmem'⟩ := CrossBicomplex.Cell.ext rfl
    simpa [WeightedCrossForm.swapFormEquiv_symm_apply, hc] using hne

end HarmonicHubConeCharacterization

/-! ### 5. Spectral persistence bars and tie-breaking ranking -/

section SpectralPersistence

variable {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] (X : CrossBicomplex V₁ V₂)
  (w : ∀ {k l : ℤ}, X.Cell k l → ℝ) (hw : X.IsPositiveWeight w)

/-- Spectral persistence bar of a bottom node `v₂ : V₂` with respect to `L^T_{0,0}`: the set of
eigenvalues `μ : ℝ` at which `v₂` emerges as a top spectral cross-hub (`hodge.tex:237, 329`). -/
def topSpectralPersistenceSet [LinearOrder V₁] (v₂ : V₂) : Set ℝ :=
  {μ : ℝ | IsTopSpectralCrossHub X w hw μ v₂}

/-- Definitional formula for `topSpectralPersistenceSet`. -/
theorem topSpectralPersistenceSet_def [LinearOrder V₁] (v₂ : V₂) :
    topSpectralPersistenceSet X w hw v₂ = {μ : ℝ | IsTopSpectralCrossHub X w hw μ v₂} := rfl

/-- Spectral persistence bar of a top node `v₁ : V₁` with respect to `L^B_{0,0}`
(`hodge.tex:237, 329`). -/
def botSpectralPersistenceSet [LinearOrder V₂] (v₁ : V₁) : Set ℝ :=
  {μ : ℝ | IsBotSpectralCrossHub X w hw μ v₁}

/-- Definitional formula for `botSpectralPersistenceSet`. -/
theorem botSpectralPersistenceSet_def [LinearOrder V₂] (v₁ : V₁) :
    botSpectralPersistenceSet X w hw v₁ = {μ : ℝ | IsBotSpectralCrossHub X w hw μ v₁} := rfl

/-- Every eigenvalue in `topSpectralPersistenceSet X w hw v₂` is an eigenvalue of `L^T_{0,0}`. -/
theorem topSpectralPersistenceSet_subset_hasEigenvalue [LinearOrder V₁] (v₂ : V₂) :
    topSpectralPersistenceSet X w hw v₂ ⊆
      {μ : ℝ | Module.End.HasEigenvalue (topCrossLaplacian X w hw 0 0).toLinearMap μ} := by
  rintro μ ⟨φ, hφ, v₁, hmem, hne⟩
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨hφ, fun h0 ↦ hne ?_⟩
  rw [h0, WeightedCrossForm.zero_apply]

/-- Every eigenvalue in `botSpectralPersistenceSet X w hw v₁` is an eigenvalue of `L^B_{0,0}`. -/
theorem botSpectralPersistenceSet_subset_hasEigenvalue [LinearOrder V₂] (v₁ : V₁) :
    botSpectralPersistenceSet X w hw v₁ ⊆
      {μ : ℝ | Module.End.HasEigenvalue (botCrossLaplacian X w hw 0 0).toLinearMap μ} := by
  rintro μ ⟨φ, hφ, v₂, hmem, hne⟩
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨hφ, fun h0 ↦ hne ?_⟩
  rw [h0, WeightedCrossForm.zero_apply]

/-- `topSpectralPersistenceSet X w hw v₂` is finite. -/
theorem finite_topSpectralPersistenceSet [LinearOrder V₁] (v₂ : V₂) :
    (topSpectralPersistenceSet X w hw v₂).Finite :=
  (finite_hasEigenvalue_topCrossLaplacian X w hw 0 0).subset
    (topSpectralPersistenceSet_subset_hasEigenvalue X w hw v₂)

/-- `botSpectralPersistenceSet X w hw v₁` is finite. -/
theorem finite_botSpectralPersistenceSet [LinearOrder V₂] (v₁ : V₁) :
    (botSpectralPersistenceSet X w hw v₁).Finite :=
  (finite_hasEigenvalue_botCrossLaplacian X w hw 0 0).subset
    (botSpectralPersistenceSet_subset_hasEigenvalue X w hw v₁)

/-- Number of distinct eigenvalues of `L^T_{0,0}` at which `v₂ : V₂` emerges as a top SCH
(`hodge.tex:329`, `discussion.tex:3-4`). -/
def topSpectralPersistence [LinearOrder V₁] (v₂ : V₂) : ℕ :=
  (topSpectralPersistenceSet X w hw v₂).ncard

/-- Definitional formula for `topSpectralPersistence`. -/
theorem topSpectralPersistence_def [LinearOrder V₁] (v₂ : V₂) :
    topSpectralPersistence X w hw v₂ = (topSpectralPersistenceSet X w hw v₂).ncard := rfl

/-- Number of distinct eigenvalues of `L^B_{0,0}` at which `v₁ : V₁` emerges as a bottom SCH. -/
def botSpectralPersistence [LinearOrder V₂] (v₁ : V₁) : ℕ :=
  (botSpectralPersistenceSet X w hw v₁).ncard

/-- Definitional formula for `botSpectralPersistence`. -/
theorem botSpectralPersistence_def [LinearOrder V₂] (v₁ : V₁) :
    botSpectralPersistence X w hw v₁ = (botSpectralPersistenceSet X w hw v₁).ncard := rfl

/-- Number of bottom nodes emerging as top SCHs at eigenvalue `μ : ℝ` (`hodge.tex:237, 329`). -/
def topSpectralHubCount [LinearOrder V₁] (μ : ℝ) : ℕ :=
  {v₂ : V₂ | IsTopSpectralCrossHub X w hw μ v₂}.ncard

/-- Number of top nodes emerging as bottom SCHs at eigenvalue `μ : ℝ` (`hodge.tex:237, 329`). -/
def botSpectralHubCount [LinearOrder V₂] (μ : ℝ) : ℕ :=
  {v₁ : V₁ | IsBotSpectralCrossHub X w hw μ v₁}.ncard

/-- Largest eigenvalue at which `v₂ : V₂` emerges as a top SCH (`⊥` if `v₂` is never a SCH;
`discussion.tex:4`). -/
def topMaxHubEigenvalue [LinearOrder V₁] (v₂ : V₂) : WithBot ℝ :=
  by
    classical
    exact
      if h : (topSpectralPersistenceSet X w hw v₂).Nonempty then
        ↑(sSup (topSpectralPersistenceSet X w hw v₂))
      else ⊥

/-- Largest eigenvalue at which `v₁ : V₁` emerges as a bottom SCH (`⊥` if `v₁` is never a SCH). -/
def botMaxHubEigenvalue [LinearOrder V₂] (v₁ : V₁) : WithBot ℝ :=
  by
    classical
    exact
      if h : (botSpectralPersistenceSet X w hw v₁).Nonempty then
        ↑(sSup (botSpectralPersistenceSet X w hw v₁))
      else ⊥

/-- Lexicographic spectral persistence ranking score `(persistenceCount, maxHubEigenvalue)` in
`ℕ ×ₗ WithBot ℝ`, breaking persistence ties in favor of the node emerging later along the
spectrum (`discussion.tex:4`). -/
def topPersistenceScore [LinearOrder V₁] (v₂ : V₂) : ℕ ×ₗ WithBot ℝ :=
  toLex (topSpectralPersistence X w hw v₂, topMaxHubEigenvalue X w hw v₂)

/-- Lexicographic spectral persistence ranking score for bottom SCHs (`discussion.tex:4`). -/
def botPersistenceScore [LinearOrder V₂] (v₁ : V₁) : ℕ ×ₗ WithBot ℝ :=
  toLex (botSpectralPersistence X w hw v₁, botMaxHubEigenvalue X w hw v₁)

end SpectralPersistence

end Papers.arxiv_2305_05860

end
