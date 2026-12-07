module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyriakos Destounis, Valentin Boyanov,
   Rodrigo Panosso Macedo, "Pseudospectrum of de Sitter black holes", arXiv:2312.11630 (v2),
   https://arxiv.org/abs/2312.11630v2, DOI: https://doi.org/10.1103/PhysRevD.109.044023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.TransientGrowth.Pseudospectrum
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.Perturbation
import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Operator Pseudospectrum, Condition Numbers, and Discrete Energy Norm

Formalization of Sections 2.4–2.5 and 3.1.1 of Destounis, Boyanov, and Panosso Macedo,
"Pseudospectrum of de Sitter black holes" (`arXiv:2312.11630v2`), under standard Lean axioms.

## Main declarations

- `opPseudospectrum`, `opPseudospectrum_matrix_eq`,
  `opPseudospectrum_matrix_eq_exists_add_spectrum`, `mem_opPseudospectrum_of_perturbation`:
  abstract operator `ε`-pseudospectrum, identification with `Matrix.pseudospectrum`,
  perturbation characterization, and perturbation containment.
- `condNumber`, `one_le_condNumber`, `condNumber_eq_one_of_isStarNormal`,
  `eigenvalue_dist_le_of_normal_matrix`, `pseudospectrum_normal_eq_iUnion_ball`: eigenvalue
  condition number, normal-operator stability `κ = 1`, `ε`-ball containment, and exact
  concentric-circle characterization of normal-matrix pseudospectra.
- `deriv_eigenvalue_norm_le_condNumber`: sharp first-order asymptotic eigenvalue perturbation bound
  repairing Eq. (27) of the source paper.
- `condNumber_bound_finite_eps_false`, `exists_continuous_eigenvalue_branch_counterex`: concrete
  `3 × 3` counterexample showing that Eq. (27) fails globally at finite `ε` (`ε = 1 / 5`) even
  when `κ = 1` at the simple unperturbed eigenvalue `ω = 0`.
- `energyAdjoint`, `inner_mulVec_energyAdjoint`, `inducedEnergyNorm`,
  `isGreatest_spectrum_energyAdjoint_mul_self`, `gramMatrix_singular_of_kernel`,
  `posSemidef_singular_of_zero_norm`: discrete `H`-adjoint, induced energy norm, and singularity of
  Hermitian / PSD Gram matrices with a kernel vector or vanishing-norm mode.

## Source correspondence

Formalizes Sections 2.4–2.5 and the finite-dimensional spectral mechanics of Sections 3.1.1–3.1.2
(`pseudospectrum`, `perturbed operator`, `condnumb`, `matrix evolution`, `dagger operator`) of
`arXiv:2312.11630v2` (`dS_pseudospectrum.tex`).

## Formalization Notes

- Eq. (263) (`dS_pseudospectrum.tex:263`) states `|ω_n(ε) - ω_n| ≤ ε κ_n` globally at finite `ε`
  rather than to first order as `ε → 0⁺`; disproved at `ε = 1 / 5` with `κ = 1` by
  `condNumber_bound_finite_eps_false` and repaired asymptotically by
  `deriv_eigenvalue_norm_le_condNumber`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_11630

open Filter Matrix
open scoped ComplexOrder InnerProduct InnerProductSpace Matrix.Norms.L2Operator Topology

/-! ### 1. Operator `ε`-Pseudospectrum (Sec. 2.4, Eqs. 20–21) -/

section OpPseudospectrum

/-- The open `ε`-pseudospectrum of an element `a` of a complex normed algebra, returning `∅` for
`ε ≤ 0`. -/
def opPseudospectrum {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (a : A) (ε : ℝ) : Set ℂ :=
  {ω : ℂ | 0 < ε ∧ (ω ∈ spectrum ℂ a ∨ ε⁻¹ < ‖resolvent a ω‖)}

/-- Definitional expansion of `opPseudospectrum`. -/
theorem opPseudospectrum_def {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (a : A) (ε : ℝ) :
    opPseudospectrum a ε =
      {ω : ℂ | 0 < ε ∧ (ω ∈ spectrum ℂ a ∨ ε⁻¹ < ‖resolvent a ω‖)} := by
  rfl

/-- Membership characterization for `opPseudospectrum`. -/
@[simp, grind =]
theorem mem_opPseudospectrum_iff {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {a : A} {ε : ℝ}
    {ω : ℂ} :
    ω ∈ opPseudospectrum a ε ↔ 0 < ε ∧ (ω ∈ spectrum ℂ a ∨ ε⁻¹ < ‖resolvent a ω‖) := by
  rfl

/-- For nonpositive `ε`, `opPseudospectrum a ε` is empty. -/
@[simp]
theorem opPseudospectrum_of_nonpos {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (a : A) {ε : ℝ}
    (hε : ε ≤ 0) : opPseudospectrum a ε = ∅ := by
  ext ω
  simp only [mem_opPseudospectrum_iff, Set.mem_empty_iff_false, iff_false, not_and]
  exact fun h ↦ absurd h hε.not_gt

/-- For `0 < ε`, the spectrum is contained in `opPseudospectrum a ε`. -/
theorem spectrum_subset_opPseudospectrum {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (a : A)
    {ε : ℝ} (hε : 0 < ε) : spectrum ℂ a ⊆ opPseudospectrum a ε :=
  fun _ hω ↦ ⟨hε, Or.inl hω⟩

/-- Monotonicity of `opPseudospectrum a ε` in `ε`. -/
theorem opPseudospectrum_mono {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (a : A) {ε₁ ε₂ : ℝ}
    (hε : ε₁ ≤ ε₂) : opPseudospectrum a ε₁ ⊆ opPseudospectrum a ε₂ := by
  intro ω ⟨h1pos, hω⟩
  exact ⟨h1pos.trans_le hε, hω.imp_right fun hlt ↦ (inv_anti₀ h1pos hε).trans_lt hlt⟩

/-- For complex matrices under the Euclidean `ℓ²` operator norm, `opPseudospectrum` coincides
with `Matrix.pseudospectrum`. -/
theorem opPseudospectrum_matrix_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
    (ε : ℝ) : opPseudospectrum A ε = A.pseudospectrum ε := by
  ext ω
  simp only [mem_opPseudospectrum_iff, Matrix.mem_pseudospectrum_iff, resolvent,
    Algebra.algebraMap_eq_smul_one, Matrix.nonsing_inv_eq_ringInverse]

/-- Perturbation characterization of `opPseudospectrum` on complex matrices:
`ω ∈ opPseudospectrum A ε` iff `ω ∈ spectrum ℂ (A + E)` for some `E` with `‖E‖ < ε`. -/
theorem opPseudospectrum_matrix_eq_exists_add_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ε : ℝ) {ω : ℂ} :
    ω ∈ opPseudospectrum A ε ↔ ∃ E : Matrix ι ι ℂ, ‖E‖ < ε ∧ ω ∈ spectrum ℂ (A + E) := by
  rw [opPseudospectrum_matrix_eq, Matrix.mem_pseudospectrum_iff_exists_add_spectrum]

private lemma one_le_norm_resolvent_mul {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {a E : A} {ε : ℝ} (hε : 0 < ε) {ω : ℂ} (ha : ω ∉ spectrum ℂ a)
    (hω : ω ∈ spectrum ℂ (a + (ε : ℂ) • E)) : 1 ≤ ‖resolvent a ω‖ * (ε * ‖E‖) := by
  have hmem : ω ∈ resolventSet ℂ a := spectrum.notMem_iff.mp ha
  have hu : IsUnit (algebraMap ℂ A ω - a) := hmem
  have hres : resolvent a ω = (↑(hu.unit⁻¹) : A) := spectrum.resolvent_eq hmem
  have hfac : algebraMap ℂ A ω - (a + (ε : ℂ) • E) =
      (hu.unit : A) * (1 - resolvent a ω * ((ε : ℂ) • E)) := by
    rw [mul_sub, mul_one, ← mul_assoc, hres, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_mul, hu.unit_spec]
    abel
  have hnot : ¬ IsUnit (1 - resolvent a ω * ((ε : ℂ) • E)) := fun h1 ↦
    spectrum.mem_iff.mp hω (hfac ▸ hu.unit.isUnit.mul h1)
  have hge : 1 ≤ ‖resolvent a ω * ((ε : ℂ) • E)‖ := by
    by_contra! hlt
    exact hnot (isUnit_one_sub_of_norm_lt_one hlt)
  refine hge.trans ((norm_mul_le _ _).trans ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε.le]

/-- Perturbation resolvent lower bound: if `0 < ε`, `‖E‖ ≤ 1`, and `ω ∈ spectrum ℂ (a + ε • E)`,
then either `ω ∈ spectrum ℂ a` or `ε⁻¹ ≤ ‖resolvent a ω‖`. -/
theorem inv_le_norm_resolvent_of_perturbation {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {a E : A} {ε : ℝ} (hε : 0 < ε) (hE : ‖E‖ ≤ 1) {ω : ℂ}
    (hω : ω ∈ spectrum ℂ (a + (ε : ℂ) • E)) :
    ω ∈ spectrum ℂ a ∨ ε⁻¹ ≤ ‖resolvent a ω‖ := by
  by_cases ha : ω ∈ spectrum ℂ a
  · exact Or.inl ha
  · right
    have hnorm := one_le_norm_resolvent_mul hε ha hω
    by_contra! hlt
    have h1 : ‖resolvent a ω‖ * (ε * ‖E‖) ≤ ‖resolvent a ω‖ * ε := by
      gcongr; exact mul_le_of_le_one_right hε.le hE
    have h2 : ‖resolvent a ω‖ * ε < 1 := by
      simpa [inv_mul_cancel₀ hε.ne'] using mul_lt_mul_of_pos_right hlt hε
    linarith

/-- Strict perturbation containment in `opPseudospectrum`: if `0 < ε`, `‖E‖ < 1`, and
`ω ∈ spectrum ℂ (a + (ε : ℂ) • E)`, then `ω ∈ opPseudospectrum a ε`. -/
theorem mem_opPseudospectrum_of_perturbation {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {a E : A} {ε : ℝ} (hε : 0 < ε) (hE : ‖E‖ < 1) {ω : ℂ}
    (hω : ω ∈ spectrum ℂ (a + (ε : ℂ) • E)) : ω ∈ opPseudospectrum a ε := by
  by_cases ha : ω ∈ spectrum ℂ a
  · exact ⟨hε, Or.inl ha⟩
  · refine ⟨hε, Or.inr ?_⟩
    have hnorm := one_le_norm_resolvent_mul hε ha hω
    by_contra! hle
    have h1 : ‖resolvent a ω‖ * (ε * ‖E‖) ≤ ε⁻¹ * (ε * ‖E‖) := by gcongr
    have h2 : ε⁻¹ * (ε * ‖E‖) = ‖E‖ := by rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
    linarith

/-- Perturbation containment for `‖E‖ ≤ 1` in any strictly larger `ε' > ε` pseudospectrum. -/
theorem mem_opPseudospectrum_of_perturbation_lt {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [CompleteSpace A] {a E : A} {ε ε' : ℝ} (hε : 0 < ε) (hε' : ε < ε') (hE : ‖E‖ ≤ 1) {ω : ℂ}
    (hω : ω ∈ spectrum ℂ (a + (ε : ℂ) • E)) : ω ∈ opPseudospectrum a ε' := by
  have hε'_pos : 0 < ε' := hε.trans hε'
  rcases inv_le_norm_resolvent_of_perturbation hε hE hω with ha | hres
  · exact ⟨hε'_pos, Or.inl ha⟩
  · exact ⟨hε'_pos, Or.inr (((inv_lt_inv₀ hε'_pos hε).mpr hε').trans_le hres)⟩

end OpPseudospectrum

/-! ### 2. Eigenvalue Condition Number and Normal-Operator Stability (Sec. 2.4, Eq. 26) -/

section ConditionNumber

/-- The eigenvalue condition number `κ(u, v) = ‖u‖ * ‖v‖ / ‖⟪u, v⟫_ℂ‖` of a left/right
eigenvector pair `(u, v)`. -/
def condNumber {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u v : H) : ℝ :=
  ‖u‖ * ‖v‖ / ‖⟪u, v⟫_ℂ‖

/-- Definitional expansion of `condNumber`. -/
theorem condNumber_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u v : H) :
    condNumber u v = ‖u‖ * ‖v‖ / ‖⟪u, v⟫_ℂ‖ := by
  rfl

/-- `condNumber u v` is always nonnegative. -/
theorem condNumber_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u v : H) :
    0 ≤ condNumber u v := by
  rw [condNumber_def]; positivity

/-- `condNumber u v` is symmetric in `u` and `v`. -/
theorem condNumber_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (u v : H) :
    condNumber u v = condNumber v u := by
  rw [condNumber_def, condNumber_def, mul_comm ‖u‖ ‖v‖, norm_inner_symm]

/-- For any nonzero vector `v`, `condNumber v v = 1`. -/
@[simp]
theorem condNumber_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {v : H}
    (hv : v ≠ 0) : condNumber v v = 1 := by
  rw [condNumber_def, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg v), sq]
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  exact div_self (mul_ne_zero hnorm hnorm)

/-- Cauchy–Schwarz lower bound: whenever `⟪u, v⟫_ℂ ≠ 0`, `1 ≤ condNumber u v`. -/
theorem one_le_condNumber {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {u v : H}
    (huv : ⟪u, v⟫_ℂ ≠ 0) : 1 ≤ condNumber u v := by
  rw [condNumber_def]
  exact (one_le_div (norm_pos_iff.mpr huv)).mpr (norm_inner_le_norm u v)

/-- For a normal continuous linear operator `L`, every right eigenvector for `ω` is also a left
eigenvector (`(L†) v = star ω • v`). -/
theorem adjoint_apply_eq_of_isStarNormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (L : H →L[ℂ] H) [hL : IsStarNormal L] {v : H}
    {ω : ℂ} (hv : L v = ω • v) : (L†) v = star ω • v := by
  let T : H →L[ℂ] H := L - ω • (1 : H →L[ℂ] H)
  have hTnorm : IsStarNormal T := by
    rw [isStarNormal_iff, commute_iff_eq]
    have hcomm : star L * L = L * star L := star_comm_self' L
    have hstar : star T = star L - star ω • (1 : H →L[ℂ] H) := by
      simp only [T, star_sub, star_smul, star_one]
    rw [hstar]
    simp only [T, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hcomm]
    rw [smul_sub, smul_sub, smul_smul, smul_smul, mul_comm (star ω) ω]
    abel
  have hTadj : (T†) v = 0 :=
    (ContinuousLinearMap.IsStarNormal.adjoint_apply_eq_zero_iff hTnorm v).mpr (by simp [T, hv])
  have hTadj_eq : T† = L† - star ω • (1 : H →L[ℂ] H) := by
    change star T = star L - star ω • (1 : H →L[ℂ] H)
    simp only [T, star_sub, star_smul, star_one]
  rw [hTadj_eq, sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] at hTadj
  exact hTadj

/-- For a normal operator `L` and eigenvector `L v = ω • v` (`v ≠ 0`), `v` is a left eigenvector
and `condNumber v v = 1`. -/
theorem condNumber_eq_one_of_isStarNormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (L : H →L[ℂ] H) [IsStarNormal L] {v : H} {ω : ℂ}
    (hv_ne : v ≠ 0) (hv : L v = ω • v) : (L†) v = star ω • v ∧ condNumber v v = 1 :=
  ⟨adjoint_apply_eq_of_isStarNormal L hv, condNumber_self hv_ne⟩

/-- Unitary Bauer–Fike distance bound for normal complex matrices: any eigenvalue `μ` of `L + E`
lies within `‖E‖` of `spectrum ℂ L`. -/
theorem exists_spectrum_dist_le_of_isStarNormal {n : Type*} [Fintype n] [DecidableEq n]
    {L E : Matrix n n ℂ} [hL : IsStarNormal L] {μ : ℂ} (hμ : μ ∈ spectrum ℂ (L + E)) :
    ∃ ω ∈ spectrum ℂ L, ‖μ - ω‖ ≤ ‖E‖ := by
  obtain ⟨U, hU, d, hLdiag⟩ :=
    (Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star L).mp hL
  have hUinv : star U = U⁻¹ := (Matrix.inv_eq_right_inv (Unitary.mul_star_self_of_mem hU)).symm
  have hLsim : L = U * diagonal d * U⁻¹ := by simpa only [hUinv] using hLdiag
  have hdet : (μ • (1 : Matrix n n ℂ) - (L + E)).det = 0 := by
    simpa only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not] using hμ
  obtain ⟨x, hx0, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hEx : (L + E) *ᵥ x = μ • x := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hker
    exact hker.symm
  obtain ⟨i, hi⟩ :=
    Matrix.exists_norm_sub_le_l2_opNorm_of_mem_unitaryGroup_of_mulVec_eq_smul hU hLsim hEx hx0
  have hspec : d i ∈ spectrum ℂ L := by
    have hUunit : IsUnit U := isUnit_iff_exists_inv.mpr ⟨star U, Unitary.mul_star_self_of_mem hU⟩
    rw [hLsim]
    have hcoe : (hUunit.unit : Matrix n n ℂ) * diagonal d * (hUunit.unit⁻¹ : _) =
        U * diagonal d * U⁻¹ := by simp only [IsUnit.unit_spec, coe_units_inv]
    rw [← hcoe, spectrum.units_conjugate, Matrix.mem_spectrum_iff_isRoot_charpoly,
      Polynomial.IsRoot, Matrix.charpoly_diagonal, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  exact ⟨d i, hspec, hi⟩

/-- Normal-matrix perturbation stability: for `IsStarNormal L`, `0 ≤ ε`, and `‖E‖ ≤ 1`, every
eigenvalue `μ` of `L + (ε : ℂ) • E` lies within `ε` of `spectrum ℂ L`. -/
theorem eigenvalue_dist_le_of_normal_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {L E : Matrix n n ℂ} [IsStarNormal L] {ε : ℝ} (hε : 0 ≤ ε) (hE : ‖E‖ ≤ 1) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (L + (ε : ℂ) • E)) :
    ∃ ω ∈ spectrum ℂ L, ‖μ - ω‖ ≤ ε := by
  obtain ⟨ω, hω, hdist⟩ := exists_spectrum_dist_le_of_isStarNormal hμ
  refine ⟨ω, hω, hdist.trans ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hε]
  exact mul_le_of_le_one_right hε hE

/-- Concentric-circle characterization of normal-matrix pseudospectra: for any normal complex
matrix `L`, `L.pseudospectrum ε` equals the union of open Euclidean balls `Metric.ball ω ε`
over `ω ∈ spectrum ℂ L`. -/
theorem pseudospectrum_normal_eq_iUnion_ball {n : Type*} [Fintype n] [DecidableEq n]
    (L : Matrix n n ℂ) [IsStarNormal L] (ε : ℝ) :
    L.pseudospectrum ε = ⋃ ω ∈ spectrum ℂ L, Metric.ball ω ε := by
  ext z
  simp only [Matrix.mem_pseudospectrum_iff_exists_add_spectrum, Set.mem_iUnion, Metric.mem_ball,
    dist_eq_norm]
  constructor
  · rintro ⟨E, hE, hz⟩
    obtain ⟨ω, hω, hdist⟩ := exists_spectrum_dist_le_of_isStarNormal hz
    exact ⟨ω, hω, hdist.trans_lt hE⟩
  · rintro ⟨ω, hω, hz⟩
    refine ⟨(z - ω) • (1 : Matrix n n ℂ), ?_, ?_⟩
    · have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
        rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
        exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ norm_one.le
      rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans_lt hz
    · have heq : algebraMap ℂ (Matrix n n ℂ) z - (L + (z - ω) • (1 : Matrix n n ℂ)) =
          algebraMap ℂ (Matrix n n ℂ) ω - L := by
        simp only [Algebra.algebraMap_eq_smul_one, sub_smul]
        abel
      rw [spectrum.mem_iff, heq]
      exact spectrum.mem_iff.mp hω

end ConditionNumber

/-! ### 3. First-Order Asymptotic Condition-Number Bound (Sharp Repair of Eq. 27) -/

section FirstOrderPerturbation

private lemma isBoundedBilinearMap_clmApplyℂ {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] :
    IsBoundedBilinearMap ℝ (fun p : (H →L[ℂ] H) × H ↦ p.1 p.2) where
  add_left T₁ T₂ v := add_apply T₁ T₂ v
  smul_left _ _ _ := rfl
  add_right T v₁ v₂ := map_add T v₁ v₂
  smul_right r T v := T.map_smul_of_tower r v
  bound := ⟨1, one_pos, fun T v ↦ by simpa only [one_mul] using T.le_opNorm v⟩

/-- First-order eigenvalue perturbation identity: `ω' * ⟪u, v 0⟫_ℂ = ⟪u, δL (v 0)⟫_ℂ`. -/
theorem deriv_eigenvalue_mul_inner_eq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {L : ℝ → (H →L[ℂ] H)} {δL : H →L[ℂ] H} {v : ℝ → H} {v' : H} {ω : ℝ → ℂ}
    {ω' : ℂ} (hL : HasDerivAt L δL 0) (hv : HasDerivAt v v' 0) (hω : HasDerivAt ω ω' 0)
    (heig : ∀ t, L t (v t) = ω t • v t) {u : H} (hu : ((L 0)†) u = star (ω 0) • u) :
    ω' * ⟪u, v 0⟫_ℂ = ⟪u, δL (v 0)⟫_ℂ := by
  have hLHS_vec : HasDerivAt (fun t ↦ L t (v t)) (L 0 v' + δL (v 0)) 0 := by
    have hf := (isBoundedBilinearMap_clmApplyℂ (H := H)).hasFDerivAt (L 0, v 0)
    have hc := (hf.comp 0 (hL.hasFDerivAt.prodMk hv.hasFDerivAt)).hasDerivAt
    simpa [Function.comp_def, IsBoundedBilinearMap.deriv_apply] using hc
  have hRHS_vec : HasDerivAt (fun t ↦ ω t • v t) (ω 0 • v' + ω' • v 0) 0 := hω.smul hv
  let proj : H →L[ℝ] ℂ := (innerSL ℂ u).restrictScalars ℝ
  have hLHS := proj.hasFDerivAt.comp_hasDerivAt 0 hLHS_vec
  have hRHS := proj.hasFDerivAt.comp_hasDerivAt 0 hRHS_vec
  have hfun : (proj ∘ fun t ↦ L t (v t)) = (proj ∘ fun t ↦ ω t • v t) := funext fun t ↦ by
    simp only [Function.comp_apply, heig t]
  rw [hfun] at hLHS
  have heq : ⟪u, L 0 v' + δL (v 0)⟫_ℂ = ⟪u, ω 0 • v' + ω' • v 0⟫_ℂ := by
    simpa [proj] using hLHS.unique hRHS
  rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right] at heq
  have hadj : ⟪u, L 0 v'⟫_ℂ = ω 0 * ⟪u, v'⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left (L 0) v' u, hu, inner_smul_left]
    simp only [starRingEnd_apply, star_star]
  rw [hadj] at heq
  linear_combination -heq

/-- **First-order asymptotic eigenvalue condition-number bound (sharp repair of Eq. 27)**:
`‖ω'‖ ≤ ‖δL‖ * condNumber u (v 0)` whenever `⟪u, v 0⟫_ℂ ≠ 0`. -/
theorem deriv_eigenvalue_norm_le_condNumber {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {L : ℝ → (H →L[ℂ] H)} {δL : H →L[ℂ] H} {v : ℝ → H}
    {v' : H} {ω : ℝ → ℂ} {ω' : ℂ} (hL : HasDerivAt L δL 0) (hv : HasDerivAt v v' 0)
    (hω : HasDerivAt ω ω' 0) (heig : ∀ t, L t (v t) = ω t • v t) {u : H}
    (hu : ((L 0)†) u = star (ω 0) • u) (huv : ⟪u, v 0⟫_ℂ ≠ 0) :
    ‖ω'‖ ≤ ‖δL‖ * condNumber u (v 0) := by
  have hid := deriv_eigenvalue_mul_inner_eq hL hv hω heig hu
  have hnorm_eq : ‖ω'‖ * ‖⟪u, v 0⟫_ℂ‖ = ‖⟪u, δL (v 0)⟫_ℂ‖ := by rw [← norm_mul, hid]
  have hbound : ‖⟪u, δL (v 0)⟫_ℂ‖ ≤ ‖δL‖ * (‖u‖ * ‖v 0‖) :=
    (norm_inner_le_norm u (δL (v 0))).trans (by
      simpa [mul_left_comm] using
        mul_le_mul_of_nonneg_left (δL.le_opNorm (v 0)) (norm_nonneg u))
  rw [condNumber_def, mul_div_assoc']
  exact (le_div_iff₀ (norm_pos_iff.mpr huv)).mpr (hnorm_eq ▸ hbound)

/-- Specialization of `deriv_eigenvalue_norm_le_condNumber` for `‖δL‖ ≤ 1`. -/
theorem deriv_eigenvalue_norm_le_condNumber_of_norm_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {L : ℝ → (H →L[ℂ] H)} {δL : H →L[ℂ] H} {v : ℝ → H}
    {v' : H} {ω : ℝ → ℂ} {ω' : ℂ} (hL : HasDerivAt L δL 0) (hv : HasDerivAt v v' 0)
    (hω : HasDerivAt ω ω' 0) (heig : ∀ t, L t (v t) = ω t • v t) {u : H}
    (hu : ((L 0)†) u = star (ω 0) • u) (huv : ⟪u, v 0⟫_ℂ ≠ 0) (hδL : ‖δL‖ ≤ 1) :
    ‖ω'‖ ≤ condNumber u (v 0) :=
  (deriv_eigenvalue_norm_le_condNumber hL hv hω heig hu huv).trans
    (mul_le_of_le_one_left (condNumber_nonneg u (v 0)) hδL)

/-- Specialization to a normal unperturbed operator `L 0` (`κ = 1`, `‖ω'‖ ≤ ‖δL‖`). -/
theorem deriv_eigenvalue_norm_le_of_isStarNormal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {L : ℝ → (H →L[ℂ] H)} {δL : H →L[ℂ] H} {v : ℝ → H}
    {v' : H} {ω : ℝ → ℂ} {ω' : ℂ} (hL : HasDerivAt L δL 0) (hv : HasDerivAt v v' 0)
    (hω : HasDerivAt ω ω' 0) (heig : ∀ t, L t (v t) = ω t • v t) [IsStarNormal (L 0)]
    (hv0 : v 0 ≠ 0) : ‖ω'‖ ≤ ‖δL‖ := by
  have hu := adjoint_apply_eq_of_isStarNormal (L 0) (heig 0)
  have h1 := deriv_eigenvalue_norm_le_condNumber hL hv hω heig hu (inner_self_ne_zero.mpr hv0)
  rwa [condNumber_self hv0, mul_one] at h1

end FirstOrderPerturbation

/-! ### 4. Finite-`ε` Disproof of Global Eq. (27) via a `3 × 3` Matrix Witness -/

section Counterexample

/-- Unperturbed `3 × 3` complex matrix `L` with simple eigenvalues `0, 4/5, 6/5` and condition
number `κ = 1` at `ω = 0`. -/
def counterexL : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 1, 1 => 1
    | 1, 2 => 99
    | 2, 1 => 1 / 2475
    | 2, 2 => 1
    | _, _ => 0

/-- Unit-norm `3 × 3` complex perturbation matrix `E` (`‖E‖ = 1`). -/
def counterexE : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 1 => -1
    | 2, 0 => 1
    | _, _ => 0

/-- First standard basis vector `e₀ ∈ EuclideanSpace ℂ (Fin 3)`. -/
def counterexE0 : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 (Pi.single 0 (1 : ℂ))

/-- Entrywise expansion of `counterexL`. -/
@[simp]
theorem counterexL_apply (i j : Fin 3) :
    counterexL i j =
      match i.1, j.1 with
      | 1, 1 => 1
      | 1, 2 => 99
      | 2, 1 => 1 / 2475
      | 2, 2 => 1
      | _, _ => 0 := by
  rfl

/-- Entrywise expansion of `counterexE`. -/
@[simp]
theorem counterexE_apply (i j : Fin 3) :
    counterexE i j =
      match i.1, j.1 with
      | 0, 1 => -1
      | 2, 0 => 1
      | _, _ => 0 := by
  rfl

/-- `counterexE0` is nonzero and has Euclidean norm `1`. -/
theorem counterexE0_norm_one : counterexE0 ≠ 0 ∧ ‖counterexE0‖ = 1 := by
  have hnorm : ‖counterexE0‖ = 1 := by
    rw [counterexE0, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  exact ⟨fun h ↦ by rw [h, norm_zero] at hnorm; norm_num at hnorm, hnorm⟩

/-- Characteristic polynomial of `counterexL`: `X * (X - 4/5) * (X - 6/5)`. -/
theorem charpoly_counterexL :
    counterexL.charpoly =
      Polynomial.X * (Polynomial.X - Polynomial.C (4 / 5 : ℂ)) *
        (Polynomial.X - Polynomial.C (6 / 5 : ℂ)) := by
  have h24 : (1 : Polynomial ℂ) - Polynomial.C 99 * Polynomial.C (1 / 2475) =
      Polynomial.C (24 / 25) := by
    rw [← map_one Polynomial.C, ← Polynomial.C_mul, ← Polynomial.C_sub]
    norm_num
  have h2 : Polynomial.C (4 / 5 : ℂ) + Polynomial.C (6 / 5 : ℂ) = 2 := by
    rw [← Polynomial.C_add]
    norm_num
    exact map_ofNat Polynomial.C 2
  have hprod : Polynomial.C (4 / 5 : ℂ) * Polynomial.C (6 / 5 : ℂ) = Polynomial.C (24 / 25) := by
    rw [← Polynomial.C_mul]
    norm_num
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, counterexL_apply]
  norm_num
  linear_combination Polynomial.X * h24 + Polynomial.X ^ 2 * h2 - Polynomial.X * hprod

/-- The spectrum of `counterexL` is `{0, 4/5, 6/5}`. -/
theorem spectrum_counterexL : spectrum ℂ counterexL = {0, (4 / 5 : ℂ), (6 / 5 : ℂ)} := by
  ext μ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, charpoly_counterexL]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    mul_eq_zero, sub_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- `e₀` is both a right and left eigenvector of `counterexL` for `0`, giving
`condNumber e₀ e₀ = 1`. -/
theorem counterexL_e0_eigenvector :
    Matrix.toEuclideanCLM (𝕜 := ℂ) counterexL counterexE0 = 0 ∧
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) counterexL)†) counterexE0 = 0 ∧
      condNumber counterexE0 counterexE0 = 1 := by
  have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) counterexL counterexE0 = 0 := by
    apply WithLp.ofLp_injective 2
    ext i
    rw [Matrix.ofLp_toEuclideanCLM]
    fin_cases i <;> simp [counterexE0, Matrix.mulVec, dotProduct]
  have hadj : ((Matrix.toEuclideanCLM (𝕜 := ℂ) counterexL)†) counterexE0 = 0 := by
    have hstar : ((Matrix.toEuclideanCLM (𝕜 := ℂ) counterexL)†) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) counterexLᴴ :=
      (map_star (Matrix.toEuclideanCLM (𝕜 := ℂ)) counterexL).symm
    rw [hstar]
    apply WithLp.ofLp_injective 2
    ext i
    rw [Matrix.ofLp_toEuclideanCLM]
    fin_cases i <;> simp [counterexE0, Matrix.mulVec, dotProduct]
  exact ⟨hmul, hadj, condNumber_self counterexE0_norm_one.1⟩

/-- The Euclidean `ℓ²` operator norm of `counterexE` equals `1`. -/
theorem norm_counterexE : ‖counterexE‖ = 1 := by
  have hEE : counterexEᴴ * counterexE = diagonal ![(1 : ℂ), 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]
  have hsq : ‖counterexE‖ * ‖counterexE‖ = 1 * 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hEE, Matrix.l2_opNorm_diagonal]
    have hsup : ‖(![(1 : ℂ), 1, 0] : Fin 3 → ℂ)‖ = 1 := by
      refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_) ?_
      · fin_cases i <;> norm_num
      · simpa using norm_le_pi_norm (![(1 : ℂ), 1, 0] : Fin 3 → ℂ) 0
    linarith [hsup]
  nlinarith [norm_nonneg counterexE]

/-- Characteristic polynomial of `counterexL + t • counterexE` for any scalar `t : ℂ`. -/
theorem charpoly_counterexL_add_smul (t : ℂ) :
    (counterexL + t • counterexE).charpoly =
      Polynomial.X ^ 3 - 2 * Polynomial.X ^ 2 + Polynomial.C (24 / 25 : ℂ) * Polynomial.X +
        Polynomial.C (99 * t ^ 2) := by
  have h24 : (1 : Polynomial ℂ) - Polynomial.C 99 * Polynomial.C (1 / 2475) =
      Polynomial.C (24 / 25) := by
    rw [← map_one Polynomial.C, ← Polynomial.C_mul, ← Polynomial.C_sub]
    norm_num
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    counterexL_apply, counterexE_apply]
  norm_num
  linear_combination Polynomial.X * h24

/-- At `ε = 1 / 5`, `-1` is an eigenvalue of `counterexL + (1 / 5 : ℂ) • counterexE`. -/
theorem neg_one_mem_spectrum_counterex :
    (-1 : ℂ) ∈ spectrum ℂ (counterexL + (1 / 5 : ℂ) • counterexE) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, charpoly_counterexL_add_smul]
  norm_num

/-- Every eigenvalue `μ ∈ spectrum ℂ (counterexL + (1 / 5 : ℂ) • counterexE)` satisfies
`1 ≤ ‖μ - 0‖`. -/
theorem forall_mem_spectrum_counterex_norm_ge_one :
    ∀ μ ∈ spectrum ℂ (counterexL + (1 / 5 : ℂ) • counterexE), 1 ≤ ‖μ - 0‖ := by
  intro μ hμ
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot,
    charpoly_counterexL_add_smul] at hμ
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_C] at hμ
  have hfac : (μ + 1) * (μ ^ 2 - 3 * μ + 99 / 25) = 0 := by linear_combination hμ
  rw [sub_zero]
  rcases mul_eq_zero.mp hfac with h1 | h2
  · rw [eq_neg_of_add_eq_zero_left h1, norm_neg, norm_one]
  · have hre : μ.re ^ 2 - μ.im ^ 2 - 3 * μ.re + 99 / 25 = 0 := by
      simpa [sq, Complex.mul_re] using congr_arg Complex.re h2
    have him : μ.im * (2 * μ.re - 3) = 0 := by
      have him' : μ.re * μ.im + μ.im * μ.re - 3 * μ.im = 0 := by
        simpa [sq, Complex.mul_im] using congr_arg Complex.im h2
      linarith
    have hre_ge : 3 / 2 ≤ μ.re := by
      rcases mul_eq_zero.mp him with him0 | hre0
      · exfalso
        rw [him0] at hre
        nlinarith [sq_nonneg (μ.re - 3 / 2)]
      · linarith
    exact (le_trans (by norm_num) hre_ge).trans (Complex.re_le_norm μ)

/-- Continuous real eigenvalue branch `ω : ℝ → ℝ` on `[0, 1/5]` starting at `ω 0 = 0` and
reaching `ω (1 / 5) = -1`. -/
theorem exists_continuous_eigenvalue_branch_counterex :
    ∃ ω : ℝ → ℝ,
      ContinuousOn ω (Set.Icc 0 (1 / 5)) ∧
      ω 0 = 0 ∧
      ω (1 / 5) = -1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) (1 / 5),
        ω t ∈ Set.Icc (-1 : ℝ) 0 ∧ (ω t : ℂ) ∈ spectrum ℂ (counterexL + (t : ℂ) • counterexE) := by
  let g : ℝ → ℝ := fun x ↦ x ^ 3 - 2 * x ^ 2 + (24 / 25 : ℝ) * x
  have hg_cont : Continuous g := by fun_prop
  have hg_lip : ∀ {x y : ℝ}, x ≤ 0 → y ≤ 0 → (24 / 25 : ℝ) * |x - y| ≤ |g x - g y| := by
    intro x y hx hy
    have hfac : g x - g y = (x - y) * (x ^ 2 + x * y + y ^ 2 - 2 * (x + y) + 24 / 25) := by
      dsimp [g]; ring
    have hsq : 0 ≤ x ^ 2 + x * y + y ^ 2 := by
      nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y]
    have hpoly : 24 / 25 ≤ x ^ 2 + x * y + y ^ 2 - 2 * (x + y) + 24 / 25 := by linarith
    have habs : |x ^ 2 + x * y + y ^ 2 - 2 * (x + y) + 24 / 25| =
        x ^ 2 + x * y + y ^ 2 - 2 * (x + y) + 24 / 25 := abs_of_nonneg (by linarith)
    rw [hfac, abs_mul, habs, mul_comm (24 / 25 : ℝ)]
    exact mul_le_mul_of_nonneg_left hpoly (abs_nonneg (x - y))
  have hex : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 5), ∃ x ∈ Set.Icc (-1 : ℝ) 0, g x = -99 * t ^ 2 := by
    intro t ht
    have hlo : g (-1) ≤ -99 * t ^ 2 := by
      dsimp [g]
      have hsq : t ^ 2 ≤ (1 / 5 : ℝ) ^ 2 := sq_le_sq' (by linarith [ht.1, ht.2]) ht.2
      linarith
    have hhi : -99 * t ^ 2 ≤ g 0 := by dsimp [g]; nlinarith [sq_nonneg t]
    exact intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 0) hg_cont.continuousOn ⟨hlo, hhi⟩
  classical
  choose ω hω_spec using fun t ↦
    show ∃ x : ℝ, t ∈ Set.Icc (0 : ℝ) (1 / 5) → x ∈ Set.Icc (-1 : ℝ) 0 ∧ g x = -99 * t ^ 2 from by
      by_cases ht : t ∈ Set.Icc (0 : ℝ) (1 / 5)
      · obtain ⟨x, hx1, hx2⟩ := hex t ht
        exact ⟨x, fun _ ↦ ⟨hx1, hx2⟩⟩
      · exact ⟨0, fun h ↦ absurd h ht⟩
  have hω_mem : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 5), ω t ∈ Set.Icc (-1 : ℝ) 0 :=
    fun t ht ↦ (hω_spec t ht).1
  have hω_eq : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 5), g (ω t) = -99 * t ^ 2 :=
    fun t ht ↦ (hω_spec t ht).2
  have hω_zero : ω 0 = 0 := by
    have h0 := hω_mem 0 ⟨le_rfl, by norm_num⟩
    have hg0 : g (ω 0) = 0 := by simpa using hω_eq 0 ⟨le_rfl, by norm_num⟩
    have hle := hg_lip h0.2 (le_rfl : (0 : ℝ) ≤ 0)
    have hgz : g 0 = 0 := by simp [g]
    rw [hg0, hgz, sub_self, abs_zero, sub_zero] at hle
    exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
  have hω_end : ω (1 / 5) = -1 := by
    have he := hω_mem (1 / 5) ⟨by norm_num, le_rfl⟩
    have hge := hω_eq (1 / 5) ⟨by norm_num, le_rfl⟩
    have hgm1 : g (-1) = -99 * (1 / 5 : ℝ) ^ 2 := by dsimp [g]; norm_num
    have hle := hg_lip he.2 (by norm_num : (-1 : ℝ) ≤ 0)
    rw [hge, hgm1, sub_self, abs_zero] at hle
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _)))
  have hω_cont : ContinuousOn ω (Set.Icc 0 (1 / 5)) := by
    rw [Metric.continuousOn_iff]
    intro t ht δ hδ
    refine ⟨δ / 45, by positivity, fun s hs hst ↦ ?_⟩
    have h1 := hg_lip (hω_mem s hs).2 (hω_mem t ht).2
    rw [hω_eq s hs, hω_eq t ht] at h1
    have hst_bound : |-99 * s ^ 2 - -99 * t ^ 2| ≤ 40 * |s - t| := by
      have hid : -99 * s ^ 2 - -99 * t ^ 2 = -99 * (s + t) * (s - t) := by ring
      rw [hid, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 99)]
      have hsum : |s + t| ≤ 2 / 5 := by
        rw [abs_of_nonneg (add_nonneg hs.1 ht.1)]; linarith [hs.2, ht.2]
      nlinarith [abs_nonneg (s - t)]
    rw [Real.dist_eq] at hst ⊢
    nlinarith
  refine ⟨ω, hω_cont, hω_zero, hω_end, fun t ht ↦ ⟨hω_mem t ht, ?_⟩⟩
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, charpoly_counterexL_add_smul]
  have hgt : (ω t) ^ 3 - 2 * (ω t) ^ 2 + 24 / 25 * ω t + 99 * t ^ 2 = 0 := by
    have := hω_eq t ht
    dsimp [g] at this
    linarith
  have hC : (((ω t) ^ 3 - 2 * (ω t) ^ 2 + 24 / 25 * ω t + 99 * t ^ 2 : ℝ) : ℂ) = 0 := by
    exact_mod_cast hgt
  push_cast at hC
  simpa using hC

/-- **Disproof of global finite-`ε` Eq. (27)**: there exist `L, E : Matrix (Fin 3) (Fin 3) ℂ`, a
simple eigenvalue `0` of `L` with coinciding unit left/right eigenvector `e₀` (`κ = 1`),
`‖E‖ = 1`, and `ε = 1 / 5 > 0` such that every eigenvalue `μ` of `L + (ε : ℂ) • E` satisfies
`1 ≤ ‖μ - 0‖ > ε * condNumber e₀ e₀` (witnessed by `μ = -1`). -/
theorem condNumber_bound_finite_eps_false :
    ∃ (L E : Matrix (Fin 3) (Fin 3) ℂ) (e₀ : EuclideanSpace ℂ (Fin 3)) (ε : ℝ),
      0 < ε ∧
      e₀ ≠ 0 ∧
      spectrum ℂ L = {0, (4 / 5 : ℂ), (6 / 5 : ℂ)} ∧
      Matrix.toEuclideanCLM (𝕜 := ℂ) L e₀ = 0 ∧
      ((Matrix.toEuclideanCLM (𝕜 := ℂ) L)†) e₀ = 0 ∧
      condNumber e₀ e₀ = 1 ∧
      ‖E‖ = 1 ∧
      (-1 : ℂ) ∈ spectrum ℂ (L + (ε : ℂ) • E) ∧
      ∀ μ ∈ spectrum ℂ (L + (ε : ℂ) • E), ε * condNumber e₀ e₀ < ‖μ - 0‖ := by
  have hcast : ((1 / 5 : ℝ) : ℂ) = (1 / 5 : ℂ) := by push_cast; rfl
  refine ⟨counterexL, counterexE, counterexE0, 1 / 5, by norm_num, counterexE0_norm_one.1,
    spectrum_counterexL, counterexL_e0_eigenvector.1, counterexL_e0_eigenvector.2.1,
    counterexL_e0_eigenvector.2.2, norm_counterexE,
    by rw [hcast]; exact neg_one_mem_spectrum_counterex, fun μ hμ ↦ ?_⟩
  rw [hcast] at hμ
  rw [counterexL_e0_eigenvector.2.2, mul_one]
  exact lt_of_lt_of_le (by norm_num) (forall_mem_spectrum_counterex_norm_ge_one μ hμ)

end Counterexample

/-! ### 5. Discrete `H`-Adjoint, Induced Energy Norm, and Singular Gram Matrix (Sec. 2.5 & 3.1.1) -/

section DiscreteEnergy

/-- The discrete `H`-adjoint `L† = H⁻¹ * Lᴴ * H` with respect to an energy matrix `H` (Eq. 29). -/
def energyAdjoint {n : Type*} [Fintype n] [DecidableEq n] (H L : Matrix n n ℂ) : Matrix n n ℂ :=
  H⁻¹ * Lᴴ * H

/-- Definitional expansion of `energyAdjoint`. -/
theorem energyAdjoint_def {n : Type*} [Fintype n] [DecidableEq n] (H L : Matrix n n ℂ) :
    energyAdjoint H L = H⁻¹ * Lᴴ * H := by
  rfl

/-- `energyAdjoint` of the identity matrix is the identity when `H` is positive definite. -/
@[simp]
theorem energyAdjoint_one {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.PosDef) : energyAdjoint H 1 = 1 := by
  have hdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH.isUnit
  rw [energyAdjoint_def, conjTranspose_one, Matrix.mul_one, Matrix.nonsing_inv_mul H hdet]

/-- `energyAdjoint` reverses matrix multiplication when `H` is positive definite. -/
theorem energyAdjoint_mul {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.PosDef) (A B : Matrix n n ℂ) :
    energyAdjoint H (A * B) = energyAdjoint H B * energyAdjoint H A := by
  have hdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH.isUnit
  simp only [energyAdjoint_def, conjTranspose_mul, Matrix.mul_assoc]
  calc H⁻¹ * (Bᴴ * (Aᴴ * H))
    _ = H⁻¹ * (Bᴴ * ((H * H⁻¹) * (Aᴴ * H))) := by
        rw [Matrix.mul_nonsing_inv H hdet, Matrix.one_mul]
    _ = H⁻¹ * (Bᴴ * (H * (H⁻¹ * (Aᴴ * H)))) := by simp only [Matrix.mul_assoc]

/-- `energyAdjoint` is an involution when `H` is positive definite. -/
@[simp]
theorem energyAdjoint_energyAdjoint {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.PosDef) (L : Matrix n n ℂ) : energyAdjoint H (energyAdjoint H L) = L := by
  have hdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH.isUnit
  have hHerm : Hᴴ = H := hH.isHermitian
  have hInvHerm : H⁻¹ᴴ = H⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hHerm]
  rw [energyAdjoint_def, energyAdjoint_def, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, hHerm, hInvHerm]
  calc H⁻¹ * (H * (L * H⁻¹)) * H
    _ = (H⁻¹ * H) * L * (H⁻¹ * H) := by simp only [Matrix.mul_assoc]
    _ = L := by rw [Matrix.nonsing_inv_mul H hdet, Matrix.one_mul, Matrix.mul_one]

/-- Adjoint identity in the discrete `H`-inner product:
`star u ⬝ᵥ (H *ᵥ (energyAdjoint H L *ᵥ v)) = star (L *ᵥ u) ⬝ᵥ (H *ᵥ v)`. -/
theorem inner_mulVec_energyAdjoint {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.PosDef) (L : Matrix n n ℂ) (u v : n → ℂ) :
    star u ⬝ᵥ (H *ᵥ (energyAdjoint H L *ᵥ v)) = star (L *ᵥ u) ⬝ᵥ (H *ᵥ v) := by
  have hdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH.isUnit
  simp only [energyAdjoint_def, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc H H⁻¹ (Lᴴ * H), Matrix.mul_nonsing_inv H hdet, Matrix.one_mul,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec]

/-- Left-slot adjoint identity in the discrete `H`-inner product:
`star (energyAdjoint H L *ᵥ u) ⬝ᵥ (H *ᵥ v) = star u ⬝ᵥ (H *ᵥ (L *ᵥ v))`. -/
theorem inner_energyAdjoint_mulVec {n : Type*} [Fintype n] [DecidableEq n] {H : Matrix n n ℂ}
    (hH : H.PosDef) (L : Matrix n n ℂ) (u v : n → ℂ) :
    star (energyAdjoint H L *ᵥ u) ⬝ᵥ (H *ᵥ v) = star u ⬝ᵥ (H *ᵥ (L *ᵥ v)) := by
  have h := inner_mulVec_energyAdjoint hH (energyAdjoint H L) u v
  rw [energyAdjoint_energyAdjoint hH L] at h
  exact h.symm

/-- Discrete energy vector norm `‖u‖_H = √(Re (uᴴ H u))`. -/
def energyNorm {n : Type*} [Fintype n] (H : Matrix n n ℂ) (u : n → ℂ) : ℝ :=
  Real.sqrt (RCLike.re (star u ⬝ᵥ (H *ᵥ u)))

/-- Definitional expansion of `energyNorm`. -/
theorem energyNorm_def {n : Type*} [Fintype n] (H : Matrix n n ℂ) (u : n → ℂ) :
    energyNorm H u = Real.sqrt (RCLike.re (star u ⬝ᵥ (H *ᵥ u))) := by
  rfl

/-- `energyNorm H u` is always nonnegative. -/
theorem energyNorm_nonneg {n : Type*} [Fintype n] (H : Matrix n n ℂ) (u : n → ℂ) :
    0 ≤ energyNorm H u :=
  Real.sqrt_nonneg _

/-- Induced energy operator norm `‖A‖_E = sup_{‖x‖_H ≤ 1} ‖A x‖_H`. -/
def inducedEnergyNorm {n : Type*} [Fintype n] (H A : Matrix n n ℂ) : ℝ :=
  sSup {r : ℝ | ∃ x : n → ℂ, energyNorm H x ≤ 1 ∧ r = energyNorm H (A *ᵥ x)}

/-- Definitional expansion of `inducedEnergyNorm`. -/
theorem inducedEnergyNorm_def {n : Type*} [Fintype n] (H A : Matrix n n ℂ) :
    inducedEnergyNorm H A =
      sSup {r : ℝ | ∃ x : n → ℂ, energyNorm H x ≤ 1 ∧ r = energyNorm H (A *ᵥ x)} := by
  rfl

/-- `inducedEnergyNorm` is always nonnegative. -/
theorem inducedEnergyNorm_nonneg {n : Type*} [Fintype n] (H A : Matrix n n ℂ) :
    0 ≤ inducedEnergyNorm H A := by
  rw [inducedEnergyNorm_def]
  exact Real.sSup_nonneg fun r ⟨x, _, hr⟩ ↦ hr ▸ energyNorm_nonneg H (A *ᵥ x)

private def posDefSqrt {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ)
    (hH : H.PosDef) : Matrix n n ℂ :=
  (hH.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
    diagonal (fun i ↦ (Real.sqrt (hH.isHermitian.eigenvalues i) : ℂ)) *
    star (hH.isHermitian.eigenvectorUnitary : Matrix n n ℂ)

private lemma posDefSqrt_hermitian {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ)
    (hH : H.PosDef) : (posDefSqrt H hH).IsHermitian := by
  let U : Matrix n n ℂ := hH.isHermitian.eigenvectorUnitary
  let d : n → ℂ := fun i ↦ (Real.sqrt (hH.isHermitian.eigenvalues i) : ℂ)
  change (U * diagonal d * star U).IsHermitian
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    ← Matrix.star_eq_conjTranspose, star_star, Matrix.diagonal_conjTranspose, Matrix.mul_assoc]
  have hd : star d = d := by ext i; simp [d]
  rw [hd]
  rfl

private lemma posDefSqrt_mul_self {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ)
    (hH : H.PosDef) : posDefSqrt H hH * posDefSqrt H hH = H := by
  let U := hH.isHermitian.eigenvectorUnitary
  let d : n → ℂ := fun i ↦ (Real.sqrt (hH.isHermitian.eigenvalues i) : ℂ)
  have hU' : (star (U : Matrix n n ℂ)) * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
  have hmul : posDefSqrt H hH * posDefSqrt H hH =
      (U : Matrix n n ℂ) * diagonal (fun i ↦ d i * d i) * star (U : Matrix n n ℂ) := by
    change ((U : Matrix n n ℂ) * diagonal d * star (U : Matrix n n ℂ)) *
        ((U : Matrix n n ℂ) * diagonal d * star (U : Matrix n n ℂ)) = _
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (U : Matrix n n ℂ)) (U : Matrix n n ℂ), hU', Matrix.one_mul,
      ← Matrix.mul_assoc (diagonal d), Matrix.diagonal_mul_diagonal]
  have hdd : (fun i ↦ d i * d i) = RCLike.ofReal ∘ hH.isHermitian.eigenvalues := by
    ext i
    dsimp [d]
    norm_cast
    exact Real.mul_self_sqrt (hH.eigenvalues_pos i).le
  rw [hmul, hdd]
  exact hH.isHermitian.spectral_theorem.symm

private lemma posDefSqrt_isUnit {n : Type*} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ)
    (hH : H.PosDef) : IsUnit (posDefSqrt H hH) := by
  have hHdet : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH.isUnit
  rw [← posDefSqrt_mul_self H hH, Matrix.det_mul] at hHdet
  exact (posDefSqrt H hH).isUnit_iff_isUnit_det.mpr (isUnit_of_mul_isUnit_left hHdet)

private lemma l2_norm_posDefSqrt_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (hH : H.PosDef) (x : n → ℂ) :
    ‖WithLp.toLp 2 (posDefSqrt H hH *ᵥ x)‖ = energyNorm H x := by
  have hsq_l2 : ‖WithLp.toLp 2 (posDefSqrt H hH *ᵥ x)‖ ^ 2 =
      RCLike.re (star (posDefSqrt H hH *ᵥ x) ⬝ᵥ (posDefSqrt H hH *ᵥ x)) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, Complex.conj_mul', ← Complex.ofReal_pow]
  have hquad : star (posDefSqrt H hH *ᵥ x) ⬝ᵥ (posDefSqrt H hH *ᵥ x) = star x ⬝ᵥ (H *ᵥ x) := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      (posDefSqrt_hermitian H hH).eq, posDefSqrt_mul_self H hH, ← Matrix.dotProduct_mulVec]
  rw [hquad] at hsq_l2
  rw [energyNorm_def]
  exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt hsq_l2)

private lemma inducedEnergyNorm_eq_posDefSqrt {n : Type*} [Fintype n] [DecidableEq n]
    (H : Matrix n n ℂ) (hH : H.PosDef) (A : Matrix n n ℂ) :
    inducedEnergyNorm H A = ‖posDefSqrt H hH * A * (posDefSqrt H hH)⁻¹‖ := by
  let S := posDefSqrt H hH
  have hSdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp (posDefSqrt_isUnit H hH)
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) (S * A * S⁻¹)
  have hnorm_T : ‖T‖ = ‖S * A * S⁻¹‖ := Matrix.l2_opNorm_toEuclideanCLM (S * A * S⁻¹)
  let B : Set ℝ := {r : ℝ | ∃ x : n → ℂ, energyNorm H x ≤ 1 ∧ r = energyNorm H (A *ᵥ x)}
  have hTx : ∀ x : n → ℂ,
      T (WithLp.toLp 2 (S *ᵥ x)) = WithLp.toLp 2 (S *ᵥ (A *ᵥ x)) := fun x ↦ by
    apply WithLp.ofLp_injective 2
    rw [Matrix.ofLp_toEuclideanCLM]
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul S hSdet,
      Matrix.mul_one]
  have hB_le : ∀ r ∈ B, r ≤ ‖T‖ := by
    rintro r ⟨x, hx, rfl⟩
    calc energyNorm H (A *ᵥ x)
      _ = ‖WithLp.toLp 2 (S *ᵥ (A *ᵥ x))‖ := (l2_norm_posDefSqrt_mulVec H hH _).symm
      _ = ‖T (WithLp.toLp 2 (S *ᵥ x))‖ := by rw [hTx]
      _ ≤ ‖T‖ * ‖WithLp.toLp 2 (S *ᵥ x)‖ := T.le_opNorm _
      _ = ‖T‖ * energyNorm H x := by rw [l2_norm_posDefSqrt_mulVec]
      _ ≤ ‖T‖ * 1 := by gcongr
      _ = ‖T‖ := mul_one _
  have hB_bdd : BddAbove B := ⟨‖T‖, hB_le⟩
  have hB_ne : B.Nonempty := ⟨energyNorm H (A *ᵥ 0), ⟨0, by simp [energyNorm_def], rfl⟩⟩
  have hsub : ((fun y : EuclideanSpace ℂ n ↦ ‖T y‖) '' Metric.ball 0 1) ⊆ B := by
    rintro r ⟨y, hy, rfl⟩
    have hy1 : ‖y‖ ≤ 1 := by simpa [dist_zero_right] using (Metric.mem_ball.mp hy).le
    refine ⟨S⁻¹ *ᵥ y.ofLp, ?_, ?_⟩
    · have hSy : S *ᵥ (S⁻¹ *ᵥ y.ofLp) = y.ofLp := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S hSdet, Matrix.one_mulVec]
      rwa [← l2_norm_posDefSqrt_mulVec H hH, hSy, WithLp.toLp_ofLp]
    · have hTy : T y = WithLp.toLp 2 (S *ᵥ (A *ᵥ (S⁻¹ *ᵥ y.ofLp))) := by
        apply WithLp.ofLp_injective 2
        rw [Matrix.ofLp_toEuclideanCLM]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      dsimp only
      rw [hTy, l2_norm_posDefSqrt_mulVec]
  have hball_ne : ((fun y : EuclideanSpace ℂ n ↦ ‖T y‖) '' Metric.ball 0 1).Nonempty :=
    ⟨‖T 0‖, ⟨0, Metric.mem_ball_self one_pos, rfl⟩⟩
  rw [inducedEnergyNorm_def, ← hnorm_T]
  refine le_antisymm (csSup_le hB_ne hB_le) ?_
  · rw [← ContinuousLinearMap.sSup_unit_ball_eq_norm T]
    exact csSup_le_csSup hB_bdd hball_ne hsub

/-- Operator norm bound in the discrete energy norm: `‖A *ᵥ x‖_H ≤ ‖A‖_E * ‖x‖_H`. -/
theorem energyNorm_mulVec_le {n : Type*} [Fintype n] (H : Matrix n n ℂ)
    (hH : H.PosDef) (A : Matrix n n ℂ) (x : n → ℂ) :
    energyNorm H (A *ᵥ x) ≤ inducedEnergyNorm H A * energyNorm H x := by
  classical
  rw [inducedEnergyNorm_eq_posDefSqrt H hH A]
  let S := posDefSqrt H hH
  have hSdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp (posDefSqrt_isUnit H hH)
  let y : EuclideanSpace ℂ n := WithLp.toLp 2 (S *ᵥ x)
  have hSy : (S * A * S⁻¹) *ᵥ y.ofLp = S *ᵥ (A *ᵥ x) := by
    simp only [y, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul S hSdet, Matrix.mul_one, ← Matrix.mulVec_mulVec]
  have hbound := (S * A * S⁻¹).l2_opNorm_mulVec y
  have hleft : ‖(EuclideanSpace.equiv n ℂ).symm ((S * A * S⁻¹) *ᵥ y.ofLp)‖ =
      energyNorm H (A *ᵥ x) := by
    rw [hSy]
    exact l2_norm_posDefSqrt_mulVec H hH (A *ᵥ x)
  rwa [hleft, l2_norm_posDefSqrt_mulVec H hH x] at hbound

/-- Spectral-radius formula for the induced energy norm (Eq. 30): on `[Nonempty n]`,
`(inducedEnergyNorm H A) ^ 2` is the greatest element of `spectrum ℝ (energyAdjoint H A * A)`. -/
theorem isGreatest_spectrum_energyAdjoint_mul_self {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] (H : Matrix n n ℂ) (hH : H.PosDef) (A : Matrix n n ℂ) :
    IsGreatest (spectrum ℝ (energyAdjoint H A * A)) (inducedEnergyNorm H A ^ 2) := by
  let S := posDefSqrt H hH
  have hSunit : IsUnit S := posDefSqrt_isUnit H hH
  have hSdet : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hSunit
  have hSHerm : Sᴴ = S := posDefSqrt_hermitian H hH
  have hSS : S * S = H := posDefSqrt_mul_self H hH
  have hSinvHerm : S⁻¹ᴴ = S⁻¹ := by rw [Matrix.conjTranspose_nonsing_inv, hSHerm]
  have hSinvSS : S⁻¹ * S⁻¹ = H⁻¹ := by
    refine Matrix.inv_eq_left_inv ?_ |>.symm
    calc (S⁻¹ * S⁻¹) * H
      _ = S⁻¹ * (S⁻¹ * S) * S := by rw [← hSS]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul S hSdet, Matrix.mul_one,
          Matrix.nonsing_inv_mul S hSdet]
  have hconj : S * (energyAdjoint H A * A) * S⁻¹ = (S * A * S⁻¹)ᴴ * (S * A * S⁻¹) := by
    rw [energyAdjoint_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hSHerm, hSinvHerm]
    calc S * (H⁻¹ * Aᴴ * H * A) * S⁻¹
      _ = (S * S⁻¹) * (S⁻¹ * Aᴴ * S) * (S * A * S⁻¹) := by
          rw [← hSinvSS, ← hSS]; simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (Aᴴ * S) * (S * A * S⁻¹) := by
          rw [Matrix.mul_nonsing_inv S hSdet, Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have hspec_eq : spectrum ℝ (energyAdjoint H A * A) =
      spectrum ℝ ((S * A * S⁻¹)ᴴ * (S * A * S⁻¹)) := by
    rw [← spectrum.preimage_algebraMap ℂ (a := energyAdjoint H A * A),
      ← spectrum.preimage_algebraMap ℂ (a := (S * A * S⁻¹)ᴴ * (S * A * S⁻¹))]
    congr 1
    have hcoe : (hSunit.unit : Matrix n n ℂ) * (energyAdjoint H A * A) * (hSunit.unit⁻¹ : _) =
        S * (energyAdjoint H A * A) * S⁻¹ := by simp only [IsUnit.unit_spec, coe_units_inv]
    rw [← hconj, ← hcoe, spectrum.units_conjugate]
  rw [hspec_eq, inducedEnergyNorm_eq_posDefSqrt H hH A]
  exact Matrix.isGreatest_spectrum_conjTranspose_mul_self (S * A * S⁻¹)

/-- Explicit square-root spectral formula `‖A‖_E = √(sup σ(A† A))` (Eq. 30). -/
theorem inducedEnergyNorm_eq_sqrt_sSup {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (H : Matrix n n ℂ) (hH : H.PosDef) (A : Matrix n n ℂ) :
    inducedEnergyNorm H A = Real.sqrt (sSup (spectrum ℝ (energyAdjoint H A * A))) := by
  have hg := isGreatest_spectrum_energyAdjoint_mul_self H hH A
  rw [hg.csSup_eq, Real.sqrt_sq (inducedEnergyNorm_nonneg H A)]

/-- Every matrix `G` with a nonzero kernel vector `c` (`G *ᵥ c = 0`) is singular: `G.det = 0`,
`¬ IsUnit G`, and `0 ∈ spectrum ℂ G`. -/
theorem gramMatrix_singular_of_kernel {n : Type*} [Fintype n] [DecidableEq n] {G : Matrix n n ℂ}
    {c : n → ℂ} (hc : c ≠ 0) (hker : G *ᵥ c = 0) :
    G.det = 0 ∧ ¬ IsUnit G ∧ (0 : ℂ) ∈ spectrum ℂ G := by
  have hdet : G.det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc, hker⟩
  have hnot : ¬ IsUnit G := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet]
    exact not_isUnit_zero
  exact ⟨hdet, hnot, (spectrum.zero_mem_iff ℂ).mpr hnot⟩

/-- Every Hermitian matrix `G` with a nonzero vector `c` in its radical
(`∀ v, star c ⬝ᵥ (G *ᵥ v) = 0`) has `G *ᵥ c = 0` and is singular. -/
theorem gramMatrix_singular_of_radical {n : Type*} [Fintype n] [DecidableEq n] {G : Matrix n n ℂ}
    (hG : G.IsHermitian) {c : n → ℂ} (hc : c ≠ 0) (hrad : ∀ v : n → ℂ, star c ⬝ᵥ (G *ᵥ v) = 0) :
    G *ᵥ c = 0 ∧ G.det = 0 ∧ ¬ IsUnit G ∧ (0 : ℂ) ∈ spectrum ℂ G := by
  have hker : G *ᵥ c = 0 := by
    rw [← dotProduct_star_self_eq_zero, Matrix.star_mulVec, hG.eq, ← Matrix.dotProduct_mulVec]
    exact hrad (G *ᵥ c)
  exact ⟨hker, gramMatrix_singular_of_kernel hc hker⟩

/-- Singularity of the Gram matrix `G i j = B (e i) (e j)` of a Hermitian sesquilinear form `B`
whenever a nonzero linear combination `∑ j, c j • e j` lies in its radical. -/
theorem gramMatrix_of_sesqForm_singular {n V : Type*} [Fintype n] [DecidableEq n]
    [AddCommGroup V] [Module ℂ V] (B : V → V → ℂ)
    (hBherm : ∀ x y : V, B x y = star (B y x))
    (hBadd : ∀ x y z : V, B x (y + z) = B x y + B x z)
    (hBsmul : ∀ (a : ℂ) (x y : V), B x (a • y) = a * B x y)
    (e : n → V) {c : n → ℂ} (hc : c ≠ 0) (hrad : ∀ i : n, B (e i) (∑ j : n, c j • e j) = 0) :
    let G : Matrix n n ℂ := Matrix.of fun i j ↦ B (e i) (e j)
    G.IsHermitian ∧ G.det = 0 ∧ ¬ IsUnit G ∧ (0 : ℂ) ∈ spectrum ℂ G := by
  intro G
  have hG : G.IsHermitian := by ext i j; simp [G, hBherm (e j) (e i)]
  have hBsum : ∀ (x : V) (s : Finset n) (f : n → V),
      B x (∑ j ∈ s, f j) = ∑ j ∈ s, B x (f j) := by
    intro x s f
    classical
    induction s using Finset.induction_on with
    | empty =>
        have hzero : B x 0 = 0 := by simpa using hBsmul 0 x 0
        simpa using hzero
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hBadd, ih]
  have hker : G *ᵥ c = 0 := by
    ext i
    have hi := hrad i
    rw [hBsum (e i) Finset.univ (fun j ↦ c j • e j)] at hi
    simpa [G, Matrix.mulVec, dotProduct, hBsmul, mul_comm] using hi
  exact ⟨hG, gramMatrix_singular_of_kernel hc hker⟩

/-- For a positive-semidefinite matrix `G`, any nonzero mode `c` with `star c ⬝ᵥ (G *ᵥ c) = 0` is
a zero eigenvector, making `G` singular and not positive definite. -/
theorem posSemidef_singular_of_zero_norm {n : Type*} [Fintype n] [DecidableEq n]
    {G : Matrix n n ℂ} (hG : G.PosSemidef) {c : n → ℂ} (hc : c ≠ 0)
    (hzero : star c ⬝ᵥ (G *ᵥ c) = 0) :
    G *ᵥ c = 0 ∧ G.det = 0 ∧ ¬ IsUnit G ∧ (0 : ℂ) ∈ spectrum ℂ G ∧ ¬ G.PosDef := by
  have hker : G *ᵥ c = 0 := hG.dotProduct_mulVec_zero_iff.mp hzero
  have hsing := gramMatrix_singular_of_kernel hc hker
  have hnotpd : ¬ G.PosDef := fun hpd ↦ by
    have hpos := hpd.dotProduct_mulVec_pos hc
    rw [hzero] at hpos
    exact lt_irrefl (0 : ℂ) hpos
  exact ⟨hker, hsing.1, hsing.2.1, hsing.2.2, hnotpd⟩

end DiscreteEnergy

end Papers.arxiv_2312_11630
