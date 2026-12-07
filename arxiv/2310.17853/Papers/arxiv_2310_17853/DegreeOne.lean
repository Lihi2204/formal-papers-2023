module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki, "Rahman polynomials",
   arXiv:2310.17853 (arXiv:2310.17853v2), https://arxiv.org/abs/2310.17853, DOI:
   https://doi.org/10.1007/s11139-024-00966-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2310_17853.CharacteristicRoots
public import Papers.arxiv_2310_17853.GeneratingFunction
import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Coprime.Lemmas
import Papers.arxiv_2310_17853.ReversibleMarkov

/-!
# Rahman Polynomials: Degree-One Eigenpolynomials and System Parameters

Formalization of Section 3.1 of Ryu Sasaki, *Rahman polynomials*, `arXiv:2310.17853v2`
(`main.tex`, lines 581--796), under standard Lean axioms.

## Main declarations

- Degree-one eigenpolynomials, identification, orthogonality, and irrationality:
  `rahmanHypergeom_single_one`, `isLeftEigenvector_degOne_type1`, `isLeftEigenvector_degOne_type2`,
  `charMatrix1_mulVec_of_isLeftEigenvector_degOne`, `eq_sysParam1_of_isLeftEigenvector_degOne`,
  `eq_sysParam1_matrix_of_isLeftEigenvector`, `charMatrix2_mulVec_of_isLeftEigenvector_degOne`,
  `eq_sysParam2_of_isLeftEigenvector_degOne`, `eq_sysParam2_matrix_of_isLeftEigenvector`,
  `sum_revEta1_mul_sysParam1`, `sum_revEta1_mul_sysParam1_mul`, `sum_revEta2_mul_sysParam2`,
  `sum_revEta2_mul_sysParam2_mul`, `degOne_ortho_const_type1`, `degOne_ortho_type1`,
  `degOne_ortho_const_type2`, `degOne_ortho_type2`, `exists_rational_params_irrational_sysParam2`.
- Determinant/trace identities, one-variable reduction, permutation symmetry, and coinciding
  parameters: `prod_charRoots_eq_det`, `sum_charRoots_eq_trace`, `prod_charRoots_type1`,
  `sum_charRoots_type1`, `prod_charRoots_type2`, `sum_charRoots_type2`, `charRoot_n_one_type1`,
  `charRoot_n_one_type2`, `isCharRootSeq_comp_perm`, `sysParam1_comp_perm`, `sysParam2_comp_perm`,
  `rahmanHypergeom_sysParam1_comp_perm`, `rahmanHypergeom_sysParam2_comp_perm`,
  `det_charMatrix1_eq_zero_of_alpha_eq`, `det_charMatrix2_eq_zero_of_alpha_eq`.

## Source correspondence

Source file: `main.tex` (`arXiv:2310.17853v2`):

- `\label{lam1eq}`--`\label{P1ort}`, Theorem `\label{uformula}` (`main.tex:594-718`):
  `rahmanHypergeom_single_one`, `isLeftEigenvector_degOne_type1`, `isLeftEigenvector_degOne_type2`,
  `charMatrix1_mulVec_of_isLeftEigenvector_degOne`, `eq_sysParam1_of_isLeftEigenvector_degOne`,
  `eq_sysParam1_matrix_of_isLeftEigenvector`, `charMatrix2_mulVec_of_isLeftEigenvector_degOne`,
  `eq_sysParam2_of_isLeftEigenvector_degOne`, `eq_sysParam2_matrix_of_isLeftEigenvector`,
  `sum_revEta1_mul_sysParam1`, `sum_revEta1_mul_sysParam1_mul`, `sum_revEta2_mul_sysParam2`,
  `sum_revEta2_mul_sysParam2_mul`, `degOne_ortho_const_type1`, `degOne_ortho_type1`,
  `degOne_ortho_const_type2`, `degOne_ortho_type2`, `exists_rational_params_irrational_sysParam2`.
- Remarks `\label{eigprod}`, `\label{n=1}` (`main.tex:729-755`): `prod_charRoots_type1`,
  `sum_charRoots_type1`, `prod_charRoots_type2`, `sum_charRoots_type2`, `charRoot_n_one_type1`,
  `charRoot_n_one_type2`.
- Proposition `\label{Snsymm}`, Subsubsection `\label{sec:excep}`, Remark `\label{rema:excep}`
  (`main.tex:757-788`): `isCharRootSeq_comp_perm`, `sysParam1_comp_perm`, `sysParam2_comp_perm`,
  `rahmanHypergeom_sysParam1_comp_perm`, `rahmanHypergeom_sysParam2_comp_perm`,
  `det_charMatrix1_eq_zero_of_alpha_eq`, `det_charMatrix2_eq_zero_of_alpha_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_17853

open Finset Matrix Polynomial

/-! ### Part 3: Degree-One Eigenpolynomials, Identification, Orthogonality, and Irrationality -/

/-- Explicit degree-one evaluation of the Aomoto--Gelfand polynomial at $\bm{m} = \bm{e}_j$:
$P_{\bm{e}_j}(\bm{x}; \bm{u}) = 1 - \frac{1}{N} \sum_{i=1}^n u_{ij} x_i$ for $N \ge 1$. -/
theorem rahmanHypergeom_single_one {n N : ℕ} (hN : 1 ≤ N) (u : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) (x : Fin n → ℝ) :
    rahmanHypergeom N u (Pi.single j 1) x = 1 - (N : ℝ)⁻¹ * ∑ i, u i j * x i := by
  rw [← unitMultiIndex_def]
  exact rahmanHypergeom_unitMultiIndex hN u j x

private theorem isLeftEigenvector_degOne_aux {n N : ℕ} (hN : 1 ≤ N)
    (K : Matrix (simplexLattice n N) (simplexLattice n N) ℝ)
    (α β c : Fin n → ℝ) (u : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ) (j : Fin n)
    (hK1 : ∀ y, ∑ x, K x y = 1)
    (hKmom : ∀ y i, ∑ x, (x.1 i : ℝ) * K x y =
      β i * (N : ℝ) - β i * (∑ k, c k * (y.1 k : ℝ)) + α i * (y.1 i : ℝ))
    (hsumu : ∑ i, β i * u i j = 1 - lam)
    (hrel : ∀ i, -(1 - lam) * c i + u i j * α i = lam * u i j) :
    IsLeftEigenvector K (rahmanPolyVec N u (Pi.single j 1)) lam := by
  rw [isLeftEigenvector_iff]; intro y
  simp_rw [rahmanPolyVec_apply, rahmanHypergeom_single_one hN]
  have hrew : ∀ x : simplexLattice n N,
      K x y * (1 - (N : ℝ)⁻¹ * ∑ i, u i j * (x.1 i : ℝ)) =
      K x y - (N : ℝ)⁻¹ * ∑ i, u i j * ((x.1 i : ℝ) * K x y) := fun x ↦ by
    have hm : K x y * ∑ i, u i j * (x.1 i : ℝ) = ∑ i, u i j * ((x.1 i : ℝ) * K x y) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    linear_combination -(N : ℝ)⁻¹ * hm
  rw [sum_congr rfl fun x _ ↦ hrew x, sum_sub_distrib, hK1 y, ← mul_sum, sum_comm,
    sum_congr rfl fun i _ ↦ by rw [← mul_sum, hKmom y i]]
  have hsplit : ∑ i, u i j * (β i * (N : ℝ) - β i * (∑ k, c k * (y.1 k : ℝ)) + α i * (y.1 i : ℝ)) =
      (∑ i, β i * u i j) * (N : ℝ) +
        ∑ i, (-(∑ r, β r * u r j) * c i + u i j * α i) * (y.1 i : ℝ) := by
    have h1 : ∑ i, u i j * (β i * (N : ℝ)) = (∑ i, β i * u i j) * (N : ℝ) := by
      rw [sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
    have h2 : ∑ i, u i j * (β i * ∑ k, c k * (y.1 k : ℝ)) =
        ∑ k, ((∑ r, β r * u r j) * c k) * (y.1 k : ℝ) := by
      calc ∑ i, u i j * (β i * ∑ k, c k * (y.1 k : ℝ))
          = ∑ i, (β i * u i j) * ∑ k, c k * (y.1 k : ℝ) := sum_congr rfl fun _ _ ↦ by ring
        _ = (∑ i, β i * u i j) * ∑ k, c k * (y.1 k : ℝ) := (sum_mul _ _ _).symm
        _ = _ := by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    simp_rw [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, h1, h2]
    simp_rw [add_mul, neg_mul, sum_add_distrib, sum_neg_distrib]
    have h3 : ∑ i, u i j * (α i * (y.1 i : ℝ)) = ∑ i, u i j * α i * (y.1 i : ℝ) :=
      sum_congr rfl fun _ _ ↦ by ring
    linarith [h3]
  rw [hsplit, hsumu, sum_congr rfl fun i _ ↦ show (-(1 - lam) * c i + u i j * α i) * (y.1 i : ℝ) =
      lam * (u i j * (y.1 i : ℝ)) by rw [hrel i]; ring, ← mul_sum]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hNne]; ring

/-- Degree-one eigenpolynomial equation (Type 1): $P_{\bm{e}_j}(\cdot; u^{(1)})$ is a left
eigenvector of $K_n^{(1)}$ with eigenvalue $\lambda_j$. -/
theorem isLeftEigenvector_degOne_type1 {n N : ℕ} (hN : 1 ≤ N) {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) (j : Fin n) :
    IsLeftEigenvector (rahmanKernel1 N α β)
      (rahmanPolyVec N (sysParam1 α lam) (Pi.single j 1)) (lam j) :=
  isLeftEigenvector_degOne_aux hN _ α β α (sysParam1 α lam) (lam j) j
    ((isConservationOfProb_iff _).mp (isConservationOfProb_rahmanKernel1 N hparam))
    (sum_coord_mul_rahmanKernel1 α β) (sum_beta_mul_sysParam1 hparam hinj hlam j) fun i ↦ by
      have hne : lam j - α i ≠ 0 := sub_ne_zero.mpr
        (charRoot_ne_alpha_type1 hparam hinj (((isCharRootSeq_iff _ _).mp hlam).2 j) i)
      simp only [sysParam1_apply]; field_simp [hne]; ring

/-- Degree-one eigenpolynomial equation (Type 2): $P_{\bm{e}_j}(\cdot; u^{(2)})$ is a left
eigenvector of $K_n^{(2)}$ with eigenvalue $\lambda_j$. -/
theorem isLeftEigenvector_degOne_type2 {n N : ℕ} (hN : 1 ≤ N) {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) (j : Fin n) :
    IsLeftEigenvector (rahmanKernel2 N α β)
      (rahmanPolyVec N (sysParam2 α lam) (Pi.single j 1)) (lam j) :=
  isLeftEigenvector_degOne_aux hN _ α β (fun _ ↦ 1) (sysParam2 α lam) (lam j) j
    ((isConservationOfProb_iff _).mp (isConservationOfProb_rahmanKernel2 N hparam))
    (fun y i ↦ by simpa [one_mul, mul_sub] using sum_coord_mul_rahmanKernel2 α β y i)
    (sum_beta_mul_sysParam2 hparam hinj hlam j) fun i ↦ by
      have hne : lam j - α i ≠ 0 := sub_ne_zero.mpr
        (charRoot_ne_alpha_type2 hparam hinj (((isCharRootSeq_iff _ _).mp hlam).2 j) i)
      simp only [sysParam2_apply]; field_simp [hne]; ring

private theorem degOne_eig_eval_split {n N : ℕ}
    (K : Matrix (simplexLattice n N) (simplexLattice n N) ℝ)
    (α β d c : Fin n → ℝ) (hK1 : ∀ y, ∑ x, K x y = 1)
    (hKmom : ∀ y i, ∑ x, (x.1 i : ℝ) * K x y =
      β i * (N : ℝ) - β i * (∑ k, d k * (y.1 k : ℝ)) + α i * (y.1 i : ℝ))
    (y : simplexLattice n N) :
    ∑ x : simplexLattice n N, K x y * (1 - (N : ℝ)⁻¹ * ∑ i, c i * (x.1 i : ℝ)) =
      1 - (N : ℝ)⁻¹ * ∑ i, c i *
        (β i * (N : ℝ) - β i * (∑ k, d k * (y.1 k : ℝ)) + α i * (y.1 i : ℝ)) := by
  have hrew : ∀ x : simplexLattice n N,
      K x y * (1 - (N : ℝ)⁻¹ * ∑ i, c i * (x.1 i : ℝ)) =
      K x y - (N : ℝ)⁻¹ * ∑ i, c i * ((x.1 i : ℝ) * K x y) := fun x ↦ by
    have hm : K x y * ∑ i, c i * (x.1 i : ℝ) = ∑ i, c i * ((x.1 i : ℝ) * K x y) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    linear_combination -(N : ℝ)⁻¹ * hm
  rw [sum_congr rfl fun x _ ↦ hrew x, sum_sub_distrib, hK1 y, ← mul_sum, sum_comm]
  congr 2; refine sum_congr rfl fun i _ ↦ ?_; rw [← mul_sum, hKmom y i]

/-- Characteristic-matrix equation forced by any degree-one left eigenvector of $K_n^{(1)}$. -/
theorem charMatrix1_mulVec_of_isLeftEigenvector_degOne {n N : ℕ} (hN : 1 ≤ N)
    {α β : Fin n → ℝ} (hparam : IsValidRahmanParams α β) (c : Fin n → ℝ) (lam : ℝ)
    (heig : IsLeftEigenvector (rahmanKernel1 N α β)
      (fun x ↦ 1 - (N : ℝ)⁻¹ * ∑ i, c i * (x.1 i : ℝ)) lam) :
    (∑ i, β i * c i = 1 - lam) ∧ charMatrix1 α β *ᵥ c = lam • c := by
  have hK1 := (isConservationOfProb_iff _).mp (isConservationOfProb_rahmanKernel1 N hparam)
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNinv : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero hN0
  rw [isLeftEigenvector_iff] at heig
  have h0 := heig ⟨0, zero_mem_simplexLattice n N⟩
  rw [degOne_eig_eval_split _ α β α c hK1 (sum_coord_mul_rahmanKernel1 α β)] at h0
  simp only [Pi.zero_apply, Nat.cast_zero, mul_zero, sum_const_zero, sub_zero, add_zero] at h0
  have hsum : ∑ i, β i * c i = 1 - lam := by
    have h1 : ∑ i, c i * (β i * (N : ℝ)) = (N : ℝ) * ∑ i, β i * c i := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [h1, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul, mul_one] at h0; linarith
  refine ⟨hsum, funext fun k ↦ ?_⟩
  have hk := heig ⟨unitMultiIndex k, unitMultiIndex_mem_simplexLattice hN k⟩
  rw [degOne_eig_eval_split _ α β α c hK1 (sum_coord_mul_rahmanKernel1 α β)] at hk
  have hs1 : (∑ j, α j * (unitMultiIndex k j : ℝ)) = α k := by simp [unitMultiIndex_apply]
  have hs2 : (∑ i, c i * (unitMultiIndex k i : ℝ)) = c k := by simp [unitMultiIndex_apply]
  have hs3 : (∑ i, c i * (β i * (N : ℝ) - β i * α k + α i * (unitMultiIndex k i : ℝ))) =
      (N : ℝ) * (∑ i, β i * c i) - α k * (∑ i, β i * c i) + α k * c k := by
    simp_rw [show ∀ i, c i * (β i * (N : ℝ) - β i * α k + α i * (unitMultiIndex k i : ℝ)) =
      (N : ℝ) * (β i * c i) - α k * (β i * c i) +
        (c i * α i * (unitMultiIndex k i : ℝ)) from fun _ ↦ by ring,
      sum_add_distrib, sum_sub_distrib, ← mul_sum]
    simp [unitMultiIndex_apply]; ring
  rw [hs1, hs2, hs3, hsum] at hk
  have hmul : (N : ℝ)⁻¹ * (-(1 - lam) * α k + α k * c k) = (N : ℝ)⁻¹ * (lam * c k) := by
    have : 1 - (N : ℝ)⁻¹ * ((N : ℝ) * (1 - lam) - α k * (1 - lam) + α k * c k) =
        lam - (N : ℝ)⁻¹ * (-(1 - lam) * α k + α k * c k) := by
      field_simp [hN0]; ring
    linarith [show lam * (1 - (N : ℝ)⁻¹ * c k) = lam - (N : ℝ)⁻¹ * (lam * c k) by ring]
  have heq := mul_left_cancel₀ hNinv hmul
  rw [Matrix.mulVec, dotProduct]
  calc ∑ j, charMatrix1 α β k j * c j
      = ∑ j, (-α k * (β j * c j) + (if k = j then α k * c j else 0)) := sum_congr rfl fun j _ ↦ by
        rw [charMatrix1_apply]; split_ifs <;> ring
    _ = -α k * (∑ j, β j * c j) + α k * c k := by
        rw [sum_add_distrib, ← mul_sum, Finset.sum_ite_eq,
          ite_eq_left_iff.mpr fun h ↦ absurd (mem_univ k) h]
    _ = lam * c k := by rw [hsum]; linarith

/-- Complete identification of Type (1) system parameters $u^{(1)}_{ij}$ from any non-constant
degree-one left eigenvector of $K_n^{(1)}$. -/
theorem eq_sysParam1_of_isLeftEigenvector_degOne {n N : ℕ} (hN : 1 ≤ N)
    {α β : Fin n → ℝ} (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    {c : Fin n → ℝ} (hc : c ≠ 0) {lam : ℝ}
    (heig : IsLeftEigenvector (rahmanKernel1 N α β)
      (fun x ↦ 1 - (N : ℝ)⁻¹ * ∑ i, c i * (x.1 i : ℝ)) lam) :
    (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - charMatrix1 α β).det = 0 ∧
      (∀ i, lam ≠ α i) ∧ (∑ i, α i * β i / (lam - α i) = -1) ∧
      ∀ i, c i = α i * (lam - 1) / (lam - α i) := by
  obtain ⟨hsum, hmv⟩ := charMatrix1_mulVec_of_isLeftEigenvector_degOne hN hparam c lam heig
  have hdet : (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - charMatrix1 α β).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨c, hc, by simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hmv]⟩
  have hne := charRoot_ne_alpha_type1 hparam hinj hdet
  refine ⟨hdet, hne, sum_rule_type1 hparam hinj hdet, fun i ↦ ?_⟩
  have hi := congr_fun hmv i
  have hci : (∑ j, charMatrix1 α β i j * c j) = -α i * (1 - lam) + α i * c i := by
    calc ∑ j, charMatrix1 α β i j * c j
        = ∑ j, (-α i * (β j * c j) + (if i = j then α i * c j else 0)) :=
          sum_congr rfl fun j _ ↦ by rw [charMatrix1_apply]; split_ifs <;> ring
      _ = -α i * (∑ j, β j * c j) + α i * c i := by
          rw [sum_add_distrib, ← mul_sum, Finset.sum_ite_eq,
            ite_eq_left_iff.mpr fun h ↦ absurd (mem_univ i) h]
      _ = -α i * (1 - lam) + α i * c i := by rw [hsum]
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
  have hlin : c i * (lam - α i) = α i * (lam - 1) := by linarith
  exact eq_div_of_mul_eq (sub_ne_zero.mpr (hne i)) hlin

/-- Matrix recovery for Type (1): if $\{P_{\bm{e}_j}(\cdot; \bm{u})\}$ are non-constant degree-one
left eigenvectors of $K_n^{(1)}$ with eigenvalues $\bm{\lambda}$, then $\bm{u} = u^{(1)}$. -/
theorem eq_sysParam1_matrix_of_isLeftEigenvector {n N : ℕ} (hN : 1 ≤ N)
    {α β : Fin n → ℝ} (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    {u : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} (huz : ∀ j, ∃ i, u i j ≠ 0)
    (heig : ∀ j, IsLeftEigenvector (rahmanKernel1 N α β)
      (rahmanPolyVec N u (Pi.single j 1)) (lam j)) :
    (∀ j, (lam j • (1 : Matrix (Fin n) (Fin n) ℝ) - charMatrix1 α β).det = 0) ∧
      u = sysParam1 α lam := by
  have hcol : ∀ j, (lam j • (1 : Matrix (Fin n) (Fin n) ℝ) - charMatrix1 α β).det = 0 ∧
      ∀ i, u i j = sysParam1 α lam i j := fun j ↦ by
    obtain ⟨i₀, hi₀⟩ := huz j
    have hcnz : (fun i ↦ u i j) ≠ 0 := fun h0 ↦ hi₀ (congr_fun h0 i₀)
    have heig' : IsLeftEigenvector (rahmanKernel1 N α β)
        (fun x ↦ 1 - (N : ℝ)⁻¹ * ∑ i, u i j * (x.1 i : ℝ)) (lam j) := by
      simpa [rahmanPolyVec_apply, rahmanHypergeom_single_one hN] using heig j
    obtain ⟨hdet, _, _, hu⟩ :=
      eq_sysParam1_of_isLeftEigenvector_degOne hN hparam hinj hcnz heig'
    exact ⟨hdet, fun i ↦ by simpa [sysParam1_apply] using hu i⟩
  exact ⟨fun j ↦ (hcol j).1, Matrix.ext fun i j ↦ (hcol j).2 i⟩

/-- Characteristic-matrix equation forced by any degree-one left eigenvector of $K_n^{(2)}$. -/
theorem charMatrix2_mulVec_of_isLeftEigenvector_degOne {n N : ℕ} (hN : 1 ≤ N)
    {α β : Fin n → ℝ} (hparam : IsValidRahmanParams α β) (c : Fin n → ℝ) (lam : ℝ)
    (heig : IsLeftEigenvector (rahmanKernel2 N α β)
      (fun x ↦ 1 - (N : ℝ)⁻¹ * ∑ i, c i * (x.1 i : ℝ)) lam) :
    (∑ i, β i * c i = 1 - lam) ∧ charMatrix2 α β *ᵥ c = lam • c := by
  have hK1 := (isConservationOfProb_iff _).mp (isConservationOfProb_rahmanKernel2 N hparam)
  have hKmom : ∀ y i, ∑ x, (x.1 i : ℝ) * rahmanKernel2 N α β x y =
      β i * (N : ℝ) - β i * (∑ k, (1 : ℝ) * (y.1 k : ℝ)) + α i * (y.1 i : ℝ) := fun y i ↦ by
    simpa [one_mul, mul_sub] using sum_coord_mul_rahmanKernel2 α β y i
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNinv : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero hN0
  rw [isLeftEigenvector_iff] at heig
  have h0 := heig ⟨0, zero_mem_simplexLattice n N⟩
  rw [degOne_eig_eval_split _ α β (fun _ ↦ 1) c hK1 hKmom] at h0
  simp only [Pi.zero_apply, Nat.cast_zero, mul_zero, sum_const_zero, sub_zero, add_zero] at h0
  have hsum : ∑ i, β i * c i = 1 - lam := by
    have h1 : ∑ i, c i * (β i * (N : ℝ)) = (N : ℝ) * ∑ i, β i * c i := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [h1, ← mul_assoc, inv_mul_cancel₀ hN0, one_mul, mul_one] at h0; linarith
  refine ⟨hsum, funext fun k ↦ ?_⟩
  have hk := heig ⟨unitMultiIndex k, unitMultiIndex_mem_simplexLattice hN k⟩
  rw [degOne_eig_eval_split _ α β (fun _ ↦ 1) c hK1 hKmom] at hk
  have hs1 : (∑ j, (1 : ℝ) * (unitMultiIndex k j : ℝ)) = 1 := by simp [unitMultiIndex_apply]
  have hs2 : (∑ i, c i * (unitMultiIndex k i : ℝ)) = c k := by simp [unitMultiIndex_apply]
  have hs3 : (∑ i, c i * (β i * (N : ℝ) - β i * 1 + α i * (unitMultiIndex k i : ℝ))) =
      (N : ℝ) * (∑ i, β i * c i) - (∑ i, β i * c i) + α k * c k := by
    simp_rw [show ∀ i, c i * (β i * (N : ℝ) - β i * 1 + α i * (unitMultiIndex k i : ℝ)) =
      (N : ℝ) * (β i * c i) - (β i * c i) +
        (c i * α i * (unitMultiIndex k i : ℝ)) from fun _ ↦ by ring,
      sum_add_distrib, sum_sub_distrib, ← mul_sum]
    simp [unitMultiIndex_apply]; ring
  rw [hs1, hs2, hs3, hsum] at hk
  have hmul : (N : ℝ)⁻¹ * (-(1 - lam) + α k * c k) = (N : ℝ)⁻¹ * (lam * c k) := by
    have : 1 - (N : ℝ)⁻¹ * ((N : ℝ) * (1 - lam) - (1 - lam) + α k * c k) =
        lam - (N : ℝ)⁻¹ * (-(1 - lam) + α k * c k) := by
      field_simp [hN0]; ring
    linarith [show lam * (1 - (N : ℝ)⁻¹ * c k) = lam - (N : ℝ)⁻¹ * (lam * c k) by ring]
  have heq := mul_left_cancel₀ hNinv hmul
  rw [Matrix.mulVec, dotProduct]
  calc ∑ j, charMatrix2 α β k j * c j
      = ∑ j, (-(β j * c j) + (if k = j then α k * c j else 0)) := sum_congr rfl fun j _ ↦ by
        rw [charMatrix2_apply]; split_ifs <;> ring
    _ = -(∑ j, β j * c j) + α k * c k := by
        rw [sum_add_distrib, sum_neg_distrib, Finset.sum_ite_eq,
          ite_eq_left_iff.mpr fun h ↦ absurd (mem_univ k) h]
    _ = lam * c k := by rw [hsum]; linarith

/-- Complete identification of Type (2) system parameters $u^{(2)}_{ij}$ from any non-constant
degree-one left eigenvector of $K_n^{(2)}$. -/
theorem eq_sysParam2_of_isLeftEigenvector_degOne {n N : ℕ} (hN : 1 ≤ N)
    {α β : Fin n → ℝ} (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    {c : Fin n → ℝ} (hc : c ≠ 0) {lam : ℝ}
    (heig : IsLeftEigenvector (rahmanKernel2 N α β)
      (fun x ↦ 1 - (N : ℝ)⁻¹ * ∑ i, c i * (x.1 i : ℝ)) lam) :
    (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - charMatrix2 α β).det = 0 ∧
      (∀ i, lam ≠ α i) ∧ (∑ i, β i / (lam - α i) = -1) ∧
      ∀ i, c i = (lam - 1) / (lam - α i) := by
  obtain ⟨hsum, hmv⟩ := charMatrix2_mulVec_of_isLeftEigenvector_degOne hN hparam c lam heig
  have hdet : (lam • (1 : Matrix (Fin n) (Fin n) ℝ) - charMatrix2 α β).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    exact ⟨c, hc, by simp [Matrix.sub_mulVec, Matrix.smul_mulVec, hmv]⟩
  have hne := charRoot_ne_alpha_type2 hparam hinj hdet
  refine ⟨hdet, hne, sum_rule_type2 hparam hinj hdet, fun i ↦ ?_⟩
  have hi := congr_fun hmv i
  have hci : (∑ j, charMatrix2 α β i j * c j) = -(1 - lam) + α i * c i := by
    calc ∑ j, charMatrix2 α β i j * c j
        = ∑ j, (-(β j * c j) + (if i = j then α i * c j else 0)) :=
          sum_congr rfl fun j _ ↦ by rw [charMatrix2_apply]; split_ifs <;> ring
      _ = -(∑ j, β j * c j) + α i * c i := by
          rw [sum_add_distrib, sum_neg_distrib, Finset.sum_ite_eq,
            ite_eq_left_iff.mpr fun h ↦ absurd (mem_univ i) h]
      _ = -(1 - lam) + α i * c i := by rw [hsum]
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hi
  have hlin : c i * (lam - α i) = lam - 1 := by linarith
  exact eq_div_of_mul_eq (sub_ne_zero.mpr (hne i)) hlin

/-- Matrix recovery for Type (2): if $\{P_{\bm{e}_j}(\cdot; \bm{u})\}$ are non-constant degree-one
left eigenvectors of $K_n^{(2)}$ with eigenvalues $\bm{\lambda}$, then $\bm{u} = u^{(2)}$. -/
theorem eq_sysParam2_matrix_of_isLeftEigenvector {n N : ℕ} (hN : 1 ≤ N)
    {α β : Fin n → ℝ} (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    {u : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ} (huz : ∀ j, ∃ i, u i j ≠ 0)
    (heig : ∀ j, IsLeftEigenvector (rahmanKernel2 N α β)
      (rahmanPolyVec N u (Pi.single j 1)) (lam j)) :
    (∀ j, (lam j • (1 : Matrix (Fin n) (Fin n) ℝ) - charMatrix2 α β).det = 0) ∧
      u = sysParam2 α lam := by
  have hcol : ∀ j, (lam j • (1 : Matrix (Fin n) (Fin n) ℝ) - charMatrix2 α β).det = 0 ∧
      ∀ i, u i j = sysParam2 α lam i j := fun j ↦ by
    obtain ⟨i₀, hi₀⟩ := huz j
    have hcnz : (fun i ↦ u i j) ≠ 0 := fun h0 ↦ hi₀ (congr_fun h0 i₀)
    have heig' : IsLeftEigenvector (rahmanKernel2 N α β)
        (fun x ↦ 1 - (N : ℝ)⁻¹ * ∑ i, u i j * (x.1 i : ℝ)) (lam j) := by
      simpa [rahmanPolyVec_apply, rahmanHypergeom_single_one hN] using heig j
    obtain ⟨hdet, _, _, hu⟩ :=
      eq_sysParam2_of_isLeftEigenvector_degOne hN hparam hinj hcnz heig'
    exact ⟨hdet, fun i ↦ by simpa [sysParam2_apply] using hu i⟩
  exact ⟨fun j ↦ (hcol j).1, Matrix.ext fun i j ↦ (hcol j).2 i⟩

private theorem sum_secular_ortho1 {n : ℕ} {α w : Fin n → ℝ} {μ : ℝ}
    (h1 : ∀ i, 1 - α i ≠ 0) (h2 : ∀ i, μ - α i ≠ 0)
    (hD : 1 + ∑ k, w k / (1 - α k) ≠ 0) (hrule : ∑ i, w i / (μ - α i) = -1) :
    ∑ i, (w i / (1 - α i) * (1 + ∑ k, w k / (1 - α k))⁻¹) * ((μ - 1) / (μ - α i)) = 1 := by
  have hpf : ∀ i, (w i / (1 - α i) * (1 + ∑ k, w k / (1 - α k))⁻¹) * ((μ - 1) / (μ - α i)) =
      (1 + ∑ k, w k / (1 - α k))⁻¹ * (w i / (1 - α i) - w i / (μ - α i)) := fun i ↦ by
    field_simp [h1 i, h2 i, hD]; ring
  simp_rw [hpf, ← mul_sum, sum_sub_distrib, hrule]; field_simp [hD]; ring

private theorem sum_secular_ortho2 {n : ℕ} {α w : Fin n → ℝ} {μ ν b : ℝ}
    (h1 : ∀ i, 1 - α i ≠ 0) (h2 : ∀ i, μ - α i ≠ 0) (h3 : ∀ i, ν - α i ≠ 0)
    (hD : 1 + ∑ k, w k / (1 - α k) ≠ 0) (hμν : μ - ν ≠ 0)
    (hμ : ∑ i, w i / (μ - α i) = -1) (hν : ∑ i, w i / (ν - α i) = -1) :
    ∑ i, (w i / (1 - α i) * (1 + ∑ k, w k / (1 - α k))⁻¹) *
      ((b * α i + (1 - b)) * ((μ - 1) / (μ - α i)) * ((ν - 1) / (ν - α i))) = 1 := by
  have hpf : ∀ i, (w i / (1 - α i) * (1 + ∑ k, w k / (1 - α k))⁻¹) *
        ((b * α i + (1 - b)) * ((μ - 1) / (μ - α i)) * ((ν - 1) / (ν - α i))) =
      (1 + ∑ k, w k / (1 - α k))⁻¹ * (w i / (1 - α i)
        + ((b * μ + (1 - b)) * (ν - 1) / (μ - ν)) * (w i / (μ - α i))
        - ((b * ν + (1 - b)) * (μ - 1) / (μ - ν)) * (w i / (ν - α i))) := fun i ↦ by
    field_simp [h1 i, h2 i, h3 i, hD, hμν]; ring
  simp_rw [hpf, ← mul_sum, sum_sub_distrib, sum_add_distrib, ← mul_sum, hμ, hν]
  field_simp [hD, hμν]; ring

private theorem denom_ne_zero {n : ℕ} {α w : Fin n → ℝ}
    (hα : ∀ i, α i < 1) (hw : ∀ i, 0 ≤ w i) : 1 + ∑ k, w k / (1 - α k) ≠ 0 :=
  ne_of_gt <| by
    have : 0 ≤ ∑ k, w k / (1 - α k) := sum_nonneg fun k _ ↦ div_nonneg (hw k) (by linarith [hα k])
    linarith

/-- First Type (1) algebraic orthogonality identity: $\sum_i \eta^{(1)}_i u^{(1)}_{ij} = 1$. -/
theorem sum_revEta1_mul_sysParam1 {n : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) (j : Fin n) :
    ∑ i, revEta1 α β i * sysParam1 α lam i j = 1 := by
  have hp := (isValidRahmanParams_iff _ _).mp hparam
  have hlam' := (isCharRootSeq_iff _ _).mp hlam
  simpa [revEta1_apply, revDenom1_def, sysParam1_apply, mul_div_assoc, mul_assoc, mul_left_comm,
    mul_comm] using sum_secular_ortho1 (w := fun i ↦ α i * β i)
    (fun i ↦ by linarith [(hp.1 i).2])
    (fun i ↦ sub_ne_zero.mpr (charRoot_ne_alpha_type1 hparam hinj (hlam'.2 j) i))
    (denom_ne_zero (fun i ↦ (hp.1 i).2) fun i ↦ mul_nonneg (hp.1 i).1.le (hp.2.1 i).1.le)
    (sum_rule_type1 hparam hinj (hlam'.2 j))

/-- Second Type (1) algebraic orthogonality identity: for $j \ne k$,
$\sum_i \eta^{(1)}_i u^{(1)}_{ij} u^{(1)}_{ik} = 1$. -/
theorem sum_revEta1_mul_sysParam1_mul {n : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) {j k : Fin n} (hjk : j ≠ k) :
    ∑ i, revEta1 α β i * sysParam1 α lam i j * sysParam1 α lam i k = 1 := by
  have hp := (isValidRahmanParams_iff _ _).mp hparam
  have hlam' := (isCharRootSeq_iff _ _).mp hlam
  have hres := sum_secular_ortho2 (w := fun i ↦ α i * β i) (b := 1)
    (fun i ↦ by linarith [(hp.1 i).2])
    (fun i ↦ sub_ne_zero.mpr (charRoot_ne_alpha_type1 hparam hinj (hlam'.2 j) i))
    (fun i ↦ sub_ne_zero.mpr (charRoot_ne_alpha_type1 hparam hinj (hlam'.2 k) i))
    (denom_ne_zero (fun i ↦ (hp.1 i).2) fun i ↦ mul_nonneg (hp.1 i).1.le (hp.2.1 i).1.le)
    (sub_ne_zero.mpr fun h ↦ hjk (hlam'.1 h))
    (sum_rule_type1 hparam hinj (hlam'.2 j)) (sum_rule_type1 hparam hinj (hlam'.2 k))
  rw [← hres]; refine sum_congr rfl fun i _ ↦ ?_
  simp only [revEta1_apply, revDenom1_def, sysParam1_apply]; ring

/-- First Type (2) algebraic orthogonality identity: $\sum_i \eta^{(2)}_i u^{(2)}_{ij} = 1$. -/
theorem sum_revEta2_mul_sysParam2 {n : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) (j : Fin n) :
    ∑ i, revEta2 α β i * sysParam2 α lam i j = 1 := by
  have hp := (isValidRahmanParams_iff _ _).mp hparam
  have hlam' := (isCharRootSeq_iff _ _).mp hlam
  simpa [revEta2_apply, revDenom2_def, sysParam2_apply] using sum_secular_ortho1 (w := β)
    (fun i ↦ by linarith [(hp.1 i).2])
    (fun i ↦ sub_ne_zero.mpr (charRoot_ne_alpha_type2 hparam hinj (hlam'.2 j) i))
    (denom_ne_zero (fun i ↦ (hp.1 i).2) fun i ↦ (hp.2.1 i).1.le)
    (sum_rule_type2 hparam hinj (hlam'.2 j))

/-- Second Type (2) algebraic orthogonality identity: for $j \ne k$,
$\sum_i \eta^{(2)}_i u^{(2)}_{ij} u^{(2)}_{ik} = 1$. -/
theorem sum_revEta2_mul_sysParam2_mul {n : ℕ} {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) {j k : Fin n} (hjk : j ≠ k) :
    ∑ i, revEta2 α β i * sysParam2 α lam i j * sysParam2 α lam i k = 1 := by
  have hp := (isValidRahmanParams_iff _ _).mp hparam
  have hlam' := (isCharRootSeq_iff _ _).mp hlam
  have hres := sum_secular_ortho2 (w := β) (b := 0)
    (fun i ↦ by linarith [(hp.1 i).2])
    (fun i ↦ sub_ne_zero.mpr (charRoot_ne_alpha_type2 hparam hinj (hlam'.2 j) i))
    (fun i ↦ sub_ne_zero.mpr (charRoot_ne_alpha_type2 hparam hinj (hlam'.2 k) i))
    (denom_ne_zero (fun i ↦ (hp.1 i).2) fun i ↦ (hp.2.1 i).1.le)
    (sub_ne_zero.mpr fun h ↦ hjk (hlam'.1 h))
    (sum_rule_type2 hparam hinj (hlam'.2 j)) (sum_rule_type2 hparam hinj (hlam'.2 k))
  rw [← hres]; refine sum_congr rfl fun i _ ↦ ?_
  simp only [revEta2_apply, revDenom2_def, sysParam2_apply]; ring

private theorem degOne_ortho_const_aux {n N : ℕ} (hN : 1 ≤ N) (η : Fin n → ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) (hsum : ∑ i, η i * u i j = 1) :
    ∑ x : simplexLattice n N,
      simplexMultinomDist N η x * rahmanPolyVec N u (Pi.single j 1) x = 0 := by
  simpa [rahmanHypergeom_single_one hN, unitMultiIndex_def, hsum] using
    sum_simplexMultinomDist_mul_unitMultiIndex hN η u j

private theorem degOne_ortho_aux {n N : ℕ} (hN : 1 ≤ N) (η : Fin n → ℝ)
    (u : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n)
    (hj : ∑ i, η i * u i j = 1) (hk : ∑ i, η i * u i k = 1)
    (hjk : ∑ i, η i * u i j * u i k = 1) :
    ∑ x : simplexLattice n N, simplexMultinomDist N η x *
      rahmanPolyVec N u (Pi.single j 1) x * rahmanPolyVec N u (Pi.single k 1) x = 0 := by
  simp_rw [simplexMultinomDist_apply, rahmanPolyVec_apply, rahmanHypergeom_single_one hN]
  rw [univ_eq_attach, sum_attach (simplexLattice n N)
    (fun x ↦ multinomWeight x N η * (1 - (N : ℝ)⁻¹ * ∑ i, u i j * (x i : ℝ)) *
      (1 - (N : ℝ)⁻¹ * ∑ l, u l k * (x l : ℝ)))]
  have hexp : ∀ x ∈ simplexLattice n N,
      multinomWeight x N η * (1 - (N : ℝ)⁻¹ * ∑ i, u i j * (x i : ℝ)) *
        (1 - (N : ℝ)⁻¹ * ∑ l, u l k * (x l : ℝ)) =
      multinomWeight x N η
        - (N : ℝ)⁻¹ * ((∑ i, u i j * (x i : ℝ)) * multinomWeight x N η)
        - (N : ℝ)⁻¹ * ((∑ l, u l k * (x l : ℝ)) * multinomWeight x N η)
        + (N : ℝ)⁻¹ ^ 2 * ∑ i, ∑ l, u i j * u l k *
            ((x i : ℝ) * (x l : ℝ) * multinomWeight x N η) := fun x _ ↦ by
    have h3 : (∑ i, u i j * (x i : ℝ)) * (∑ l, u l k * (x l : ℝ)) * multinomWeight x N η =
        ∑ i, ∑ l, u i j * u l k * ((x i : ℝ) * (x l : ℝ) * multinomWeight x N η) := by
      rw [sum_mul, sum_mul]
      exact sum_congr rfl fun i _ ↦ by rw [mul_sum, sum_mul]; exact sum_congr rfl fun _ _ ↦ by ring
    linear_combination (N : ℝ)⁻¹ ^ 2 * h3
  have hS3 : ∑ x ∈ simplexLattice n N, ∑ i, ∑ l,
      u i j * u l k * ((x i : ℝ) * (x l : ℝ) * multinomWeight x N η) = (N : ℝ) ^ 2 := by
    rw [sum_comm]
    have hstep : ∀ i : Fin n, ∑ x ∈ simplexLattice n N, ∑ l,
          u i j * u l k * ((x i : ℝ) * (x l : ℝ) * multinomWeight x N η) =
        ((N : ℝ) * ((N : ℝ) - 1)) * (η i * u i j) * (∑ l, η l * u l k) +
          (N : ℝ) * (η i * u i j * u i k) := fun i ↦ by
      rw [sum_comm, sum_congr rfl fun l _ ↦ by
        rw [← mul_sum, sum_multinomWeight_mul_coord_mul_coord, Nat.cast_sub hN, Nat.cast_one,
          mul_add], sum_add_distrib]
      congr 1
      · rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      · rw [sum_eq_single i (fun _ _ hli ↦ by simp [hli.symm]) (fun h ↦ absurd (mem_univ i) h)]
        simp; ring
    rw [sum_congr rfl fun i _ ↦ hstep i, sum_add_distrib, ← sum_mul, ← mul_sum, ← mul_sum,
      hj, hk, hjk]; ring
  have hlin (q : Fin n) :
      (∑ x ∈ simplexLattice n N, (∑ i, u i q * (x i : ℝ)) * multinomWeight x N η) =
        (N : ℝ) * ∑ i, η i * u i q := by
    simp_rw [sum_mul]; rw [sum_comm, mul_sum]; refine sum_congr rfl fun i _ ↦ ?_
    trans (u i q * ∑ x ∈ simplexLattice n N, (x i : ℝ) * multinomWeight x N η)
    · rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    · rw [sum_multinomWeight_mul_coord]; ring
  rw [sum_congr rfl hexp, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, sum_multinomWeight,
    ← mul_sum, ← mul_sum, ← mul_sum, hlin j, hlin k, hj, hk, hS3]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); field_simp [hNne]; ring

/-- Type (1) orthogonality of degree-one eigenpolynomials with $P_{\bm{0}} = 1$. -/
theorem degOne_ortho_const_type1 {n N : ℕ} (hN : 1 ≤ N) {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) (j : Fin n) :
    ∑ x : simplexLattice n N, simplexMultinomDist N (revEta1 α β) x *
      rahmanPolyVec N (sysParam1 α lam) (Pi.single j 1) x = 0 :=
  degOne_ortho_const_aux hN _ _ j (sum_revEta1_mul_sysParam1 hparam hinj hlam j)

/-- Type (1) orthogonality among distinct degree-one eigenpolynomials. -/
theorem degOne_ortho_type1 {n N : ℕ} (hN : 1 ≤ N) {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) {j k : Fin n} (hjk : j ≠ k) :
    ∑ x : simplexLattice n N, simplexMultinomDist N (revEta1 α β) x *
      rahmanPolyVec N (sysParam1 α lam) (Pi.single j 1) x *
      rahmanPolyVec N (sysParam1 α lam) (Pi.single k 1) x = 0 :=
  degOne_ortho_aux hN _ _ j k (sum_revEta1_mul_sysParam1 hparam hinj hlam j)
    (sum_revEta1_mul_sysParam1 hparam hinj hlam k)
    (sum_revEta1_mul_sysParam1_mul hparam hinj hlam hjk)

/-- Type (2) orthogonality of degree-one eigenpolynomials with $P_{\bm{0}} = 1$. -/
theorem degOne_ortho_const_type2 {n N : ℕ} (hN : 1 ≤ N) {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) (j : Fin n) :
    ∑ x : simplexLattice n N, simplexMultinomDist N (revEta2 α β) x *
      rahmanPolyVec N (sysParam2 α lam) (Pi.single j 1) x = 0 :=
  degOne_ortho_const_aux hN _ _ j (sum_revEta2_mul_sysParam2 hparam hinj hlam j)

/-- Type (2) orthogonality among distinct degree-one eigenpolynomials. -/
theorem degOne_ortho_type2 {n N : ℕ} (hN : 1 ≤ N) {α β lam : Fin n → ℝ}
    (hparam : IsValidRahmanParams α β) (hinj : Function.Injective α)
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) {j k : Fin n} (hjk : j ≠ k) :
    ∑ x : simplexLattice n N, simplexMultinomDist N (revEta2 α β) x *
      rahmanPolyVec N (sysParam2 α lam) (Pi.single j 1) x *
      rahmanPolyVec N (sysParam2 α lam) (Pi.single k 1) x = 0 :=
  degOne_ortho_aux hN _ _ j k (sum_revEta2_mul_sysParam2 hparam hinj hlam j)
    (sum_revEta2_mul_sysParam2 hparam hinj hlam k)
    (sum_revEta2_mul_sysParam2_mul hparam hinj hlam hjk)

/-- Irrationality witness: for $n = 2$ with rational valid parameters $\bm{\alpha} = (1/4, 3/4)$
and $\bm{\beta} = (1/4, 1/4)$, every Type (2) eigenvalue and system parameter is irrational. -/
theorem exists_rational_params_irrational_sysParam2 :
    ∃ (αq βq : Fin 2 → ℚ),
      let α : Fin 2 → ℝ := fun i ↦ (αq i : ℝ)
      let β : Fin 2 → ℝ := fun i ↦ (βq i : ℝ)
      IsValidRahmanParams α β ∧ Function.Injective α ∧
        ∀ lam : Fin 2 → ℝ, IsCharRootSeq (charMatrix2 α β) lam →
          ∀ i j : Fin 2, Irrational (lam j) ∧ Irrational (sysParam2 α lam i j) := by
  refine ⟨![1 / 4, 3 / 4], ![1 / 4, 1 / 4], ?_, ?_, ?_⟩
  · rw [isValidRahmanParams_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num, fun i ↦ by fin_cases i <;> norm_num,
      by norm_num [Fin.sum_univ_two]⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> norm_num at hij
  · intro lam hlam i j
    have hdet := ((isCharRootSeq_iff _ _).mp hlam).2 j
    rw [det_sub_charMatrix2] at hdet; simp only [Fin.prod_univ_two, Fin.sum_univ_two] at hdet
    rw [show univ.erase (0 : Fin 2) = {1} by decide, show univ.erase (1 : Fin 2) = {0} by decide,
      prod_singleton, prod_singleton] at hdet; norm_num at hdet
    have hirr : Irrational (lam j) := by
      have h4 : Irrational (4 * lam j - 1) := by
        have hfact : (4 * lam j - 1 - Real.sqrt 2) * (4 * lam j - 1 + Real.sqrt 2) = 0 := by
          have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num); linarith
        rcases mul_eq_zero.mp hfact with h1 | h2
        · rw [show 4 * lam j - 1 = Real.sqrt 2 by linarith]; exact irrational_sqrt_two
        · rw [show 4 * lam j - 1 = -Real.sqrt 2 by linarith]; exact irrational_sqrt_two.neg
      exact (show Irrational ((4 : ℤ) * lam j) by simpa using h4.add_intCast 1).of_intCast_mul 4
    have hfrac : ∀ q : ℚ, q - 1 ≠ 0 → Irrational ((lam j - 1) / (lam j - (q : ℝ))) := fun q hq ↦ by
      have hne : lam j - (q : ℝ) ≠ 0 := sub_ne_zero.mpr (hirr.ne_rat q)
      rw [show (lam j - 1) / (lam j - (q : ℝ)) = (1 : ℚ) + ((q - 1 : ℚ) : ℝ) / (lam j - (q : ℝ)) by
        rw [div_eq_iff hne, add_mul, div_mul_cancel₀ _ hne]; push_cast; ring]
      exact ((hirr.sub_ratCast q).ratCast_div hq).ratCast_add 1
    refine ⟨hirr, ?_⟩; simp only [sysParam2_apply]
    fin_cases i <;> [exact hfrac (1 / 4) (by norm_num); exact hfrac (3 / 4) (by norm_num)]

/-! ### Part 4: Determinant/Trace Identities, One-Variable Reduction, Symmetry, and Coinciding
Parameters -/

private theorem charpoly_eq_prod_of_isCharRootSeq {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ}
    {lam : Fin n → ℝ} (hlam : IsCharRootSeq F lam) :
    F.charpoly = ∏ i, (X - C (lam i)) := by
  have hlam' := (isCharRootSeq_iff _ _).mp hlam
  have hdvd : (∏ i, (X - C (lam i))) ∣ F.charpoly :=
    Fintype.prod_dvd_of_coprime (fun i j hij ↦ by
      have hne : lam i - lam j ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (hlam'.1 h)
      refine ⟨-C (lam i - lam j)⁻¹, C (lam i - lam j)⁻¹, ?_⟩
      have hm : C (lam i - lam j)⁻¹ * (C (lam i) - C (lam j)) = 1 := by
        rw [← map_sub, ← map_mul, inv_mul_cancel₀ hne, map_one]
      linear_combination hm) fun i ↦ by
        rw [dvd_iff_isRoot, IsRoot, Matrix.eval_charpoly, show Matrix.scalar (Fin n) (lam i) =
          lam i • (1 : Matrix (Fin n) (Fin n) ℝ) by
          ext a b; rw [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.smul_apply,
            Matrix.one_apply]; simp]
        exact hlam'.2 i
  exact eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (lam i)) F.charpoly_monic hdvd (by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
        natDegree_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C (lam i)]; simp)

/-- Product of eigenvalues equals the determinant: $\prod_i \lambda_i = \det F$. -/
theorem prod_charRoots_eq_det {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hlam : IsCharRootSeq F lam) :
    ∏ i, lam i = F.det := by
  rw [Matrix.det_eq_sign_charpoly_coeff, Fintype.card_fin, coeff_zero_eq_eval_zero,
    charpoly_eq_prod_of_isCharRootSeq hlam, eval_prod,
    show (-1 : ℝ) ^ n = ∏ _i : Fin n, (-1 : ℝ) by simp, ← prod_mul_distrib]
  exact prod_congr rfl fun _ _ ↦ by simp

/-- Sum of eigenvalues equals the trace: $\sum_i \lambda_i = \mathrm{tr}(F)$. -/
theorem sum_charRoots_eq_trace {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hlam : IsCharRootSeq F lam) :
    ∑ i, lam i = F.trace := by
  cases n with
  | zero => simp [Matrix.trace]
  | succ m =>
    rw [Matrix.trace_eq_neg_charpoly_coeff F, charpoly_eq_prod_of_isCharRootSeq hlam,
      Fintype.card_fin]
    have hc := prod_X_sub_C_coeff_card_pred (univ : Finset (Fin (m + 1))) lam (by simp)
    simp only [card_univ, Fintype.card_fin] at hc; rw [hc, neg_neg]

/-- Product of Type (1) eigenvalues:
$\prod_i \lambda_i = (\prod_i \alpha_i)(1 - \sum_i \beta_i)$. -/
theorem prod_charRoots_type1 {n : ℕ} {α β lam : Fin n → ℝ}
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) :
    ∏ i, lam i = (∏ i, α i) * (1 - ∑ i, β i) := by
  rw [prod_charRoots_eq_det hlam, show charMatrix1 α β =
      Matrix.diagonal α - Matrix.vecMulVec α β by
      ext i j; rw [charMatrix1_apply, Matrix.sub_apply, Matrix.diagonal_apply,
        Matrix.vecMulVec_apply]; split_ifs <;> ring,
    Matrix.det_diagonal_sub_vecMulVec, sum_congr rfl fun i _ ↦
      show α i * β i * ∏ k ∈ univ.erase i, α k = (∏ k, α k) * β i by
        rw [← mul_prod_erase _ _ (mem_univ i)]; ring, ← mul_sum]; ring

/-- Sum of Type (1) eigenvalues: $\sum_i \lambda_i = \sum_i \alpha_i (1 - \beta_i)$. -/
theorem sum_charRoots_type1 {n : ℕ} {α β lam : Fin n → ℝ}
    (hlam : IsCharRootSeq (charMatrix1 α β) lam) :
    ∑ i, lam i = ∑ i, α i * (1 - β i) := by
  rw [sum_charRoots_eq_trace hlam, Matrix.trace]
  exact sum_congr rfl fun _ _ ↦ by
    simp only [Matrix.diag_apply, charMatrix1_apply, ↓reduceIte]; ring

/-- Product of Type (2) eigenvalues:
$\prod_i \lambda_i = \prod_i \alpha_i - \sum_j \beta_j \prod_{k \ne j} \alpha_k$. -/
theorem prod_charRoots_type2 {n : ℕ} {α β lam : Fin n → ℝ}
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) :
    ∏ i, lam i = (∏ i, α i) - ∑ j, β j * ∏ k ∈ univ.erase j, α k := by
  rw [prod_charRoots_eq_det hlam, show charMatrix2 α β =
      Matrix.diagonal α - Matrix.vecMulVec (fun _ ↦ 1) β by
      ext i j; rw [charMatrix2_apply, Matrix.sub_apply, Matrix.diagonal_apply,
        Matrix.vecMulVec_apply]; split_ifs <;> ring,
    Matrix.det_diagonal_sub_vecMulVec]; simp only [one_mul]

/-- Sum of Type (2) eigenvalues: $\sum_i \lambda_i = \sum_i (\alpha_i - \beta_i)$. -/
theorem sum_charRoots_type2 {n : ℕ} {α β lam : Fin n → ℝ}
    (hlam : IsCharRootSeq (charMatrix2 α β) lam) :
    ∑ i, lam i = ∑ i, (α i - β i) := by
  rw [sum_charRoots_eq_trace hlam, Matrix.trace]
  exact sum_congr rfl fun _ _ ↦ by
    simp only [Matrix.diag_apply, charMatrix2_apply, ↓reduceIte]; ring

/-- One-variable reduction ($n = 1$, Type 1): $\lambda = \alpha(1 - \beta)$ and
$u = \frac{1 - \alpha + \alpha \beta}{\beta} = \eta^{-1}$. -/
theorem charRoot_n_one_type1 {α β lam : Fin 1 → ℝ}
    (hparam : IsValidRahmanParams α β) (hlam : IsCharRootSeq (charMatrix1 α β) lam) :
    lam 0 = α 0 * (1 - β 0) ∧ sysParam1 α lam 0 0 = (1 - α 0 + α 0 * β 0) / β 0 ∧
      sysParam1 α lam 0 0 = (revEta1 α β 0)⁻¹ := by
  rw [isValidRahmanParams_iff] at hparam
  have hlam0 : lam 0 = α 0 * (1 - β 0) := by simpa [Fin.sum_univ_one] using sum_charRoots_type1 hlam
  have hα0 : α 0 ≠ 0 := (hparam.1 0).1.ne'
  have h1α : 1 - α 0 ≠ 0 := by linarith [(hparam.1 0).2]
  have hβ0 : β 0 ≠ 0 := (hparam.2.1 0).1.ne'
  refine ⟨hlam0, ?_, ?_⟩
  · simp only [sysParam1_apply, hlam0]; field_simp [hα0, hβ0]; ring
  · simp only [sysParam1_apply, revEta1_apply, revDenom1_def, Fin.sum_univ_one, hlam0]
    field_simp [hα0, h1α, hβ0]; ring

/-- One-variable reduction ($n = 1$, Type 2): $\lambda = \alpha - \beta$ and
$u = \frac{1 - \alpha + \beta}{\beta} = \eta^{-1}$. -/
theorem charRoot_n_one_type2 {α β lam : Fin 1 → ℝ}
    (hparam : IsValidRahmanParams α β) (hlam : IsCharRootSeq (charMatrix2 α β) lam) :
    lam 0 = α 0 - β 0 ∧ sysParam2 α lam 0 0 = (1 - α 0 + β 0) / β 0 ∧
      sysParam2 α lam 0 0 = (revEta2 α β 0)⁻¹ := by
  rw [isValidRahmanParams_iff] at hparam
  have hlam0 : lam 0 = α 0 - β 0 := by simpa [Fin.sum_univ_one] using sum_charRoots_type2 hlam
  have h1α : 1 - α 0 ≠ 0 := by linarith [(hparam.1 0).2]
  have hβ0 : β 0 ≠ 0 := (hparam.2.1 0).1.ne'
  refine ⟨hlam0, ?_, ?_⟩
  · simp only [sysParam2_apply, hlam0]; field_simp [hβ0]; ring
  · simp only [sysParam2_apply, revEta2_apply, revDenom2_def, Fin.sum_univ_one, hlam0]
    field_simp [h1α, hβ0]; ring

/-- Permuting a sequence of characteristic roots preserves `IsCharRootSeq`. -/
theorem isCharRootSeq_comp_perm {n : ℕ} {F : Matrix (Fin n) (Fin n) ℝ} {lam : Fin n → ℝ}
    (hlam : IsCharRootSeq F lam) (σ : Equiv.Perm (Fin n)) :
    IsCharRootSeq F (lam ∘ σ) := by
  rw [isCharRootSeq_iff] at hlam ⊢; exact ⟨hlam.1.comp σ.injective, fun j ↦ hlam.2 (σ j)⟩

/-- Column-permutation action on `sysParam1`. -/
theorem sysParam1_comp_perm {n : ℕ} (α lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    sysParam1 α (lam ∘ σ) = Matrix.of fun i j ↦ sysParam1 α lam i (σ j) := by
  ext i j; simp [sysParam1_apply]

/-- Column-permutation action on `sysParam2`. -/
theorem sysParam2_comp_perm {n : ℕ} (α lam : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    sysParam2 α (lam ∘ σ) = Matrix.of fun i j ↦ sysParam2 α lam i (σ j) := by
  ext i j; simp [sysParam2_apply]

/-- Symmetric-group invariance of `rahmanHypergeom` for Type (1) system parameters. -/
theorem rahmanHypergeom_sysParam1_comp_perm {n : ℕ} (N : ℕ) (α lam : Fin n → ℝ)
    (m : Fin n → ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    rahmanHypergeom N (sysParam1 α (lam ∘ σ)) (m ∘ σ) x =
      rahmanHypergeom N (sysParam1 α lam) m x := by
  rw [sysParam1_comp_perm, rahmanHypergeom_perm_col]

/-- Symmetric-group invariance of `rahmanHypergeom` for Type (2) system parameters. -/
theorem rahmanHypergeom_sysParam2_comp_perm {n : ℕ} (N : ℕ) (α lam : Fin n → ℝ)
    (m : Fin n → ℕ) (x : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    rahmanHypergeom N (sysParam2 α (lam ∘ σ)) (m ∘ σ) x =
      rahmanHypergeom N (sysParam2 α lam) m x := by
  rw [sysParam2_comp_perm, rahmanHypergeom_perm_col]

/-- Coinciding parameters (Type 1): when $\alpha_i = \alpha_j$ for $i \ne j$, $\alpha_i$ is an
eigenvalue of $F^{(1)}$ because rows $i$ and $j$ of $\alpha_i I_n - F^{(1)}$ coincide. -/
theorem det_charMatrix1_eq_zero_of_alpha_eq {n : ℕ} (α β : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) (hα : α i = α j) :
    (α i • (1 : Matrix (Fin n) (Fin n) ℝ) - charMatrix1 α β).det = 0 := by
  refine Matrix.det_zero_of_row_eq hij (funext fun k ↦ ?_)
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.one_apply, charMatrix1_apply, charMatrix1_apply]; simp only [smul_eq_mul]
  split_ifs with hik hjk hjk
  · exact absurd (hik.trans hjk.symm) hij
  · rw [← hik, hα]; ring
  · rw [← hjk, hα]; ring
  · rw [hα]

/-- Coinciding parameters (Type 2): when $\alpha_i = \alpha_j$ for $i \ne j$, $\alpha_i$ is an
eigenvalue of $F^{(2)}$ because rows $i$ and $j$ of $\alpha_i I_n - F^{(2)}$ coincide. -/
theorem det_charMatrix2_eq_zero_of_alpha_eq {n : ℕ} (α β : Fin n → ℝ) {i j : Fin n}
    (hij : i ≠ j) (hα : α i = α j) :
    (α i • (1 : Matrix (Fin n) (Fin n) ℝ) - charMatrix2 α β).det = 0 := by
  refine Matrix.det_zero_of_row_eq hij (funext fun k ↦ ?_)
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.one_apply, charMatrix2_apply, charMatrix2_apply]; simp only [smul_eq_mul]
  split_ifs with hik hjk hjk
  · exact absurd (hik.trans hjk.symm) hij
  · ring
  · rw [← hjk, hα]; ring
  · rfl

end Papers.arxiv_2310_17853
