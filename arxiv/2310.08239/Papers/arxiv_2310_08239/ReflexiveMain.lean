/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cleonice F. Bracciali, Glalco S. Costa,
   Teresa E. Pérez, "Centrosymmetric and reverse matrices in bivariate orthogonal polynomials",
   arXiv:2310.08239, https://arxiv.org/abs/2310.08239, DOI:
   https://doi.org/10.1016/j.laa.2024.03.037. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ReverseMatrix
public import PaperLib.LinearAlgebra.Matrix.CentrosymmetricSpectral
public import Papers.arxiv_2310_08239.Defs
public import Papers.arxiv_2310_08239.MomentMatrix
public import Papers.arxiv_2310_08239.Section2AndBasis
public import Papers.arxiv_2310_08239.WeightFunctional

/-!
# Reflexive Bivariate Orthogonal Polynomials and Centrosymmetric Three-Term Matrices

This module formalizes Sections 4 and 5 (together with the three-term equivalence stated in
Section 1) of Bracciali, Costa, and Pérez (`arXiv:2310.08239`), connecting reflexive moment
functionals and weight functions, reflexive monic and orthonormal bivariate orthogonal polynomial
systems, reverse recurrence-matrix pairs, and centrosymmetric Gram, change-of-basis, square-root,
and block-diagonal Jacobi matrices.

## Main declarations

* `IsOPS.isPosDefFunctional`, `IsMOPS.eq_detConstructedPoly`, `IsOPS.exists_general3TR`,
  `IsOPS.coeff_eq_zero_of_odd_add_degree`,
  `isCentrallySymmetricFunctional_iff_general3TR_Gamma_eq_zero`,
  `thm_reflexive_mops_of_reflexive_functional`, `thm_prop_sim_pol_det`, `thm_prop_sim_pol`:
  general OPS three-term relations and central-symmetry parity/vanishing, and reflexivity of the
  MOPS associated with a reflexive moment functional or weight function.
* `gramMatrix_isCentrosymmetric_of_isReflexive`, `cor_gramMatrix_mops_isCentrosymmetric`,
  `cor_Hn_isCentrosymmetric`: centrosymmetry of the Gram matrices `H_n = ⟨u, Q_n Q_n^T⟩`.
* `cor_ops_reflexive_iff_leading_centrosymmetric`,
  `cor_ops_weight_reflexive_iff_leading_centrosymmetric`,
  `cor_ops_reflexive_iff_centrosymmetric`, `cor_ops_reflexive_iff_G_centrosymmetric`:
  centrosymmetry criterion for `G_n` in `P_n = G_n Q_n`.
* `thm_M3TR_isReverse_of_reflexive`, `thm_sobre_E1_E2_functional`, `thm_sobre_E1_E2`,
  `thm_monicPS_isReflexive_of_M3TR_isReverse`, `thm_mops_isReflexive_of_M3TR_isReverse`,
  `IsMOPS.isReflexiveFunctional_iff_isReflexivePS`, `isReflexiveFunctional_iff_M3TR_isReverse`:
  equivalence between reflexivity of `u`, reflexivity of `Q`, and `C_{n,1} ⇋ C_{n,2}`,
  `D_{n,1} ⇋ D_{n,2}`.
* `thm_blockDiag_C_D_isCentrosymmetric`, `thm_blockDiagMul_C_D_isCentrosymmetric`,
  `thm_En_centrosymmetric_matrix`: centrosymmetry of `diag(C_{n,1}, C_{n,2})` and
  `diag(D_{n,1}, D_{n,2})`.
* `lemma_sqrt_weaver_diag`, `lemma_sqrt_posDef_isCentrosymmetric`,
  `lemma_invSqrt_posDef_isCentrosymmetric`: centrosymmetry of `X^{1/2}` and `X^{-1/2}` for
  symmetric centrosymmetric positive-definite `X`, including the Weaver spectral formula.
* `orthonormalSystem_O3TR_eq_from_M3TR`, `thm_self_rev_functional`, `thm_self_rev`,
  `cor_orthonormalSystem_isReflexivePS`, `cor_O3TR_A_B_isReverse`,
  `cor_orthonormalSystem_weight_isReflexivePS`, `cor_orthonormalSystem_weight_O3TR_isReverse`:
  centrosymmetry of `diag(A_{n,1}, A_{n,2})` and `diag(B_{n,1}, B_{n,2})`, reflexivity of
  `P_n = H_n^{-1/2} Q_n`, and `A_{n,1} ⇋ A_{n,2}`, `B_{n,1} ⇋ B_{n,2}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.08239`), Sections 1, 4, 5:
* Section 1 (lines 129–139, 158): `IsOPS.exists_general3TR`,
  `IsOPS.coeff_eq_zero_of_odd_add_degree`,
  `isCentrallySymmetricFunctional_iff_general3TR_Gamma_eq_zero`,
  `IsMOPS.isReflexiveFunctional_iff_isReflexivePS`, `isReflexiveFunctional_iff_M3TR_isReverse`.
* Section 4 (lines 652–796): Theorem `\ref{prop_sim_pol}` (`thm_prop_sim_pol`,
  `thm_prop_sim_pol_det`, `thm_reflexive_mops_of_reflexive_functional`),
  Corollary `\ref{Hn is self}` (`cor_Hn_isCentrosymmetric`,
  `cor_gramMatrix_mops_isCentrosymmetric`), and Corollary 4.4
  (`cor_ops_weight_reflexive_iff_leading_centrosymmetric`,
  `cor_ops_reflexive_iff_G_centrosymmetric`).
* Section 5 (lines 807–1147): Theorem `\ref{sobre_E_1_E_2}` (`thm_sobre_E1_E2`,
  `thm_M3TR_isReverse_of_reflexive`), Theorem 5.2 (`thm_mops_isReflexive_of_M3TR_isReverse`),
  Theorem `\ref{E_n centrosymmetric matrix}` (`thm_En_centrosymmetric_matrix`),
  Lemma `\ref{Lemmasquare}` (`lemma_sqrt_posDef_isCentrosymmetric`, `lemma_sqrt_weaver_diag`),
  Theorem `\ref{Teorema Self-Rev}` (`thm_self_rev`, `thm_self_rev_functional`), and
  Corollary 5.6 (`cor_orthonormalSystem_weight_isReflexivePS`,
  `cor_orthonormalSystem_weight_O3TR_isReverse`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_08239

open scoped BigOperators Matrix MatrixOrder

/-! ### 1. Positive definiteness of functionals with an OPS and index-reversal helpers -/

private theorem apply_sum_smul_mul_self_local (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (P : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ) (d : ℕ) (v : Fin (d + 1) → ℝ) :
    u ((∑ i, v i • P d i) * (∑ j, v j • P d j)) = v ⬝ᵥ (gramMatrix u P d d *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, gramMatrix_apply, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (P d j)]; ring

/-- Every moment functional `u` admitting an orthogonal polynomial system `P` (with positive
definite diagonal Gram blocks `H_n`) is positive definite on all nonzero bivariate polynomials. -/
theorem IsOPS.isPosDefFunctional {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {P : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hP : IsOPS u P) :
    IsPosDefFunctional u := by
  rcases (isOPS_def u P).mp hP with ⟨_, hpos, hortho⟩
  rw [isPosDefFunctional_def]; intro p hp
  let n := p.totalDegree
  have hmem : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ n := by
    rw [MvPolynomial.mem_restrictTotalDegree]
  rw [← hP.span_eq_restrictTotalDegree n, Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hcp⟩ := hmem
  let v : ∀ d : Fin (n + 1), Fin (d.val + 1) → ℝ := fun d k ↦ c ⟨d, k⟩
  let q : Fin (n + 1) → MvPolynomial (Fin 2) ℝ := fun d ↦ ∑ k : Fin (d.val + 1), v d k • P d.val k
  have hp_sum : p = ∑ d : Fin (n + 1), q d := by rw [← hcp, Fintype.sum_sigma]
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : Fin (n + 1), v d₀ ≠ 0 := by
    by_contra hall; push Not at hall; apply hp; rw [hp_sum]
    exact Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun k _ ↦ by simp [hall d]
  have hcross : ∀ d₁ d₂ : Fin (n + 1), d₁ ≠ d₂ → u (q d₁ * q d₂) = 0 := fun d₁ d₂ hne ↦ by
    simp only [q, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
    have hgm : gramMatrix u P d₁.val d₂.val i j = 0 := by
      rw [hortho d₁.val d₂.val (Fin.val_ne_of_ne hne)]; rfl
    rw [← gramMatrix_apply, hgm, mul_zero, mul_zero]
  have hquad : u (p * p) = ∑ d : Fin (n + 1), v d ⬝ᵥ (gramMatrix u P d.val d.val *ᵥ v d) := by
    rw [hp_sum, Finset.sum_mul, map_sum]; refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.mul_sum, map_sum, Finset.sum_eq_single d₁]
    · exact apply_sum_smul_mul_self_local u P d₁.val (v d₁)
    · exact fun d₂ _ hne ↦ hcross d₁ d₂ hne.symm
    · exact fun h ↦ absurd (Finset.mem_univ d₁) h
  rw [hquad]
  refine Finset.sum_pos' (fun d _ ↦ ?_)
    ⟨d₀, Finset.mem_univ d₀, (hpos d₀.val).dotProduct_mulVec_pos hd₀⟩
  by_cases hvd : v d = 0
  · simp [hvd]
  · exact le_of_lt ((hpos d.val).dotProduct_mulVec_pos hvd)

/-- Every MOPS `Q` associated with a moment functional `u` coincides with the determinantal MOPS
`detConstructedPoly u`. -/
theorem IsMOPS.eq_detConstructedPoly {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q) :
    Q = detConstructedPoly u :=
  hQ.unique (prop_construction_of_pol hQ.isOPS.isPosDefFunctional)

private theorem map_C_mul_local {r s t : ℕ} (A : Matrix (Fin r) (Fin s) ℝ)
    (B : Matrix (Fin s) (Fin t) ℝ) :
    (A * B).map (MvPolynomial.C (σ := Fin 2)) =
      A.map (MvPolynomial.C (σ := Fin 2)) * B.map (MvPolynomial.C (σ := Fin 2)) :=
  funext fun i ↦ funext fun j ↦ RingHom.map_matrix_mul A B i j MvPolynomial.C

/-- Existence of general three-term relation coefficient matrices for any OPS `P`. -/
theorem IsOPS.exists_general3TR {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {P : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hP : IsOPS u P) :
    ∃ Λ₁ Λ₂ Γ₁ Γ₂ Υ₁ Υ₂, SatisfiesGeneral3TR P Λ₁ Λ₂ Γ₁ Γ₂ Υ₁ Υ₂ := by
  let Q := detConstructedPoly u
  have hQ : IsMOPS u Q := prop_construction_of_pol hP.isPosDefFunctional
  obtain ⟨C₁, C₂, D₁, D₂, hm3⟩ := hQ.exists_M3TR
  let G : ∀ d : ℕ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := fun d ↦ coeffMatrixOfPolyVec (P d) d
  have hPQ : ∀ d, P d = (G d).map MvPolynomial.C *ᵥ Q d := fun d ↦ hP.eq_leading_mulVec_mops hQ d
  have hQP : ∀ d, Q d = (G d)⁻¹.map MvPolynomial.C *ᵥ P d := fun d ↦ by
    rw [hPQ d, Matrix.mulVec_mulVec, ← map_C_mul_local,
      Matrix.nonsing_inv_mul _ (hP.isUnit_det_leadingMatrix d)]
    funext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite]
  let Λ₁ := fun n ↦ G n * L1Matrix n * (G (n + 1))⁻¹
  let Λ₂ := fun n ↦ G n * L2Matrix n * (G (n + 1))⁻¹
  let Γ₁ := fun n ↦ G n * C₁ n * (G n)⁻¹
  let Γ₂ := fun n ↦ G n * C₂ n * (G n)⁻¹
  let Υ₁ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ
    | 0 => 0 | m + 1 => G (m + 1) * D₁ (m + 1) * (G m)⁻¹
  let Υ₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ
    | 0 => 0 | m + 1 => G (m + 1) * D₂ (m + 1) * (G m)⁻¹
  refine ⟨Λ₁, Λ₂, Γ₁, Γ₂, Υ₁, Υ₂, (satisfiesGeneral3TR_def ..).mpr fun n ↦ ?_⟩
  have hm3' := ((satisfiesGeneral3TR_def ..).mp ((satisfiesM3TR_def ..).mp hm3)) n
  have hmul : ∀ z : MvPolynomial (Fin 2) ℝ,
      (fun k ↦ z * P n k) = (G n).map MvPolynomial.C *ᵥ (fun k ↦ z * Q n k) := fun z ↦ by
    funext i; rw [hPQ n]; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  cases n with
  | zero =>
    have hstep0 (z : MvPolynomial (Fin 2) ℝ) (L Λ : Matrix (Fin 1) (Fin 2) ℝ)
        (C Γ : Matrix (Fin 1) (Fin 1) ℝ) (D Υ : Matrix (Fin 1) (Fin 0) ℝ)
        (hΛ : Λ = G 0 * L * (G 1)⁻¹) (hΓ : Γ = G 0 * C * (G 0)⁻¹)
        (hz : (fun k ↦ z * Q 0 k) = L.map MvPolynomial.C *ᵥ Q 1 +
          C.map MvPolynomial.C *ᵥ Q 0 + D.map MvPolynomial.C *ᵥ prevVec Q 0) :
        (fun k ↦ z * P 0 k) = Λ.map MvPolynomial.C *ᵥ P 1 +
          Γ.map MvPolynomial.C *ᵥ P 0 + Υ.map MvPolynomial.C *ᵥ prevVec P 0 := by
      rw [hmul z, hz, Matrix.mulVec_add, Matrix.mulVec_add, hQP 1, hQP 0, hΛ, hΓ]
      simp only [map_C_mul_local, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      congr 1
    exact ⟨hstep0 varX _ _ _ _ _ _ rfl rfl hm3'.1, hstep0 varY _ _ _ _ _ _ rfl rfl hm3'.2⟩
  | succ m =>
    have hstepS (z : MvPolynomial (Fin 2) ℝ) (L Λ : Matrix (Fin (m + 2)) (Fin (m + 3)) ℝ)
        (C Γ : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ) (D Υ : Matrix (Fin (m + 2)) (Fin (m + 1)) ℝ)
        (hΛ : Λ = G (m + 1) * L * (G (m + 2))⁻¹) (hΓ : Γ = G (m + 1) * C * (G (m + 1))⁻¹)
        (hΥ : Υ = G (m + 1) * D * (G m)⁻¹)
        (hz : (fun k ↦ z * Q (m + 1) k) = L.map MvPolynomial.C *ᵥ Q (m + 2) +
          C.map MvPolynomial.C *ᵥ Q (m + 1) + D.map MvPolynomial.C *ᵥ prevVec Q (m + 1)) :
        (fun k ↦ z * P (m + 1) k) = Λ.map MvPolynomial.C *ᵥ P (m + 2) +
          Γ.map MvPolynomial.C *ᵥ P (m + 1) + Υ.map MvPolynomial.C *ᵥ prevVec P (m + 1) := by
      rw [hmul z, hz, Matrix.mulVec_add, Matrix.mulVec_add, hQP (m + 2), hQP (m + 1),
        prevVec_succ, prevVec_succ, hQP m, hΛ, hΓ, hΥ]
      simp only [map_C_mul_local, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    exact ⟨hstepS varX _ _ _ _ _ _ rfl rfl rfl hm3'.1,
      hstepS varY _ _ _ _ _ _ rfl rfl rfl hm3'.2⟩

/-- Degree-parity of any OPS for a centrally symmetric `u`: `(P n k).coeff s = 0` whenever
`Odd (n + s.degree)`. -/
theorem IsOPS.coeff_eq_zero_of_odd_add_degree {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {P : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hP : IsOPS u P)
    (hcs : IsCentrallySymmetricFunctional u) {n : ℕ} (k : Fin (n + 1)) {s : Fin 2 →₀ ℕ}
    (hodd : Odd (n + s.degree)) : (P n k).coeff s = 0 := by
  have hQ : IsMOPS u (detConstructedPoly u) := prop_construction_of_pol hP.isPosDefFunctional
  rw [hP.eq_leading_mulVec_mops hQ n]; simp only [Matrix.mulVec, dotProduct, Matrix.map_apply,
    MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hQ.coeff_eq_zero_of_odd_add_degree hcs j hodd, mul_zero]

/-- Central symmetry characterization for any OPS (`main.tex` line 138): `u` is centrally
symmetric iff `Γ₁ n = 0 ∧ Γ₂ n = 0` for all `n` in `\eqref{TTR-Intro}`. -/
theorem isCentrallySymmetricFunctional_iff_general3TR_Gamma_eq_zero
    {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ} {P : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ}
    (hP : IsOPS u P) {Λ₁ Λ₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ}
    {Γ₁ Γ₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {Υ₁ Υ₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ}
    (hg3 : SatisfiesGeneral3TR P Λ₁ Λ₂ Γ₁ Γ₂ Υ₁ Υ₂) :
    IsCentrallySymmetricFunctional u ↔ ∀ n : ℕ, Γ₁ n = 0 ∧ Γ₂ n = 0 := by
  let Q := detConstructedPoly u
  have hQ : IsMOPS u Q := prop_construction_of_pol hP.isPosDefFunctional
  obtain ⟨C₁, C₂, D₁, D₂, hm3⟩ := hQ.exists_M3TR
  rw [isCentrallySymmetricFunctional_iff_M3TR_C_eq_zero hQ hm3]
  refine forall_congr' fun n ↦ ?_
  let G := coeffMatrixOfPolyVec (P n) n
  have hGu := hP.isUnit_det_leadingMatrix n
  have hGuT : IsUnit Gᵀ.det := by rwa [Matrix.det_transpose]
  have hHu := isUnit_iff_ne_zero.mpr (hQ.posDef_gramMatrix n).det_pos.ne'
  have hPQ : P n = G.map MvPolynomial.C *ᵥ Q n := hP.eq_leading_mulVec_mops hQ n
  have hGram : gramMatrix u P n n = G * gramMatrix u Q n n * Gᵀ := by
    rw [gramMatrix_def]; conv_lhs => simp only [hPQ]
    exact gramMatrix_mulVec_both u Q G G
  have hmul_var (z : MvPolynomial (Fin 2) ℝ) (Λ : Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ)
      (Γ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Υ : Matrix (Fin (n + 1)) (Fin n) ℝ)
      (hz : (fun k ↦ z * P n k) = Λ.map MvPolynomial.C *ᵥ P (n + 1) +
        Γ.map MvPolynomial.C *ᵥ P n + Υ.map MvPolynomial.C *ᵥ prevVec P n) :
      Matrix.of (fun i j ↦ u (z * P n i * P n j)) = Γ * gramMatrix u P n n := by
    have hPoff := ((isOPS_def u P).mp hP).2.2
    ext i j; rw [Matrix.of_apply, congrFun hz i, Matrix.mul_apply]
    simp only [Pi.add_apply, add_mul, map_add, gramMatrix_mulVec_left]
    have h1 : ∑ l, Λ i l * u (P (n + 1) l * P n j) = 0 := Finset.sum_eq_zero fun l _ ↦ by
      have hgm : gramMatrix u P (n + 1) n l j = 0 := by rw [hPoff (n + 1) n (by omega)]; rfl
      rw [← gramMatrix_apply, hgm, mul_zero]
    have h3 : ∑ l : Fin n, Υ i l * u (prevVec P n l * P n j) = 0 := by
      cases n with
      | zero => simp
      | succ m =>
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hgm : gramMatrix u P m (m + 1) l j = 0 := by rw [hPoff m (m + 1) (by omega)]; rfl
        rw [prevVec_succ, ← gramMatrix_apply, hgm, mul_zero]
    simp [h1, h3, gramMatrix_apply]
  have hconj (z : MvPolynomial (Fin 2) ℝ) (Λ : Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ)
      (Γ C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Υ : Matrix (Fin (n + 1)) (Fin n) ℝ)
      (hz : (fun k ↦ z * P n k) = Λ.map MvPolynomial.C *ᵥ P (n + 1) +
        Γ.map MvPolynomial.C *ᵥ P n + Υ.map MvPolynomial.C *ᵥ prevVec P n)
      (hC : C = Matrix.of (fun i j ↦ u (z * Q n i * Q n j)) * (gramMatrix u Q n n)⁻¹) :
      Γ * G = G * C := by
    let uz : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ :=
      { toFun := fun p ↦ u (z * p)
        map_add' := fun p q ↦ by rw [mul_add, map_add]
        map_smul' := fun r p ↦ by rw [mul_smul_comm, map_smul, RingHom.id_apply] }
    have hlhs : Matrix.of (fun i j ↦ u (z * P n i * P n j)) =
        G * Matrix.of (fun i j ↦ u (z * Q n i * Q n j)) * Gᵀ := by
      have h1 : Matrix.of (fun i j ↦ u (z * P n i * P n j)) =
          Matrix.of (fun i j ↦ uz (P n i * P n j)) := Matrix.ext fun i j ↦ by
        simp [uz, mul_assoc]
      have h2 : Matrix.of (fun i j ↦ u (z * Q n i * Q n j)) = gramMatrix uz Q n n :=
        Matrix.ext fun i j ↦ by simp [uz, gramMatrix_apply, mul_assoc]
      rw [h1, h2]; conv_lhs => simp only [hPQ]
      exact gramMatrix_mulVec_both uz Q G G
    have hmat : Matrix.of (fun i j ↦ u (z * Q n i * Q n j)) = C * gramMatrix u Q n n := by
      rw [hC, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hHu, Matrix.mul_one]
    have heq : (Γ * G) * (gramMatrix u Q n n * Gᵀ) = (G * C) * (gramMatrix u Q n n * Gᵀ) := by
      calc (Γ * G) * (gramMatrix u Q n n * Gᵀ)
          = Γ * gramMatrix u P n n := by rw [hGram]; simp only [Matrix.mul_assoc]
        _ = Matrix.of (fun i j ↦ u (z * P n i * P n j)) := (hmul_var z Λ Γ Υ hz).symm
        _ = (G * C) * (gramMatrix u Q n n * Gᵀ) := by
          rw [hlhs, hmat]; simp only [Matrix.mul_assoc]
    have h1 := congrArg (· * (Gᵀ)⁻¹) heq
    simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hGuT, Matrix.mul_one] at h1
    have h2 := congrArg (· * (gramMatrix u Q n n)⁻¹) h1
    simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hHu, Matrix.mul_one] using h2
  have hg3n := (satisfiesGeneral3TR_def P Λ₁ Λ₂ Γ₁ Γ₂ Υ₁ Υ₂).mp hg3 n
  have hm3n := hQ.m3tr_eq_explicit hm3 n
  have hc1 := hconj varX (Λ₁ n) (Γ₁ n) (C₁ n) (Υ₁ n) hg3n.1 hm3n.1
  have hc2 := hconj varY (Λ₂ n) (Γ₂ n) (C₂ n) (Υ₂ n) hg3n.2 hm3n.2.1
  have hiff (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (h : A * G = G * B) : B = 0 ↔ A = 0 := by
    constructor
    · intro hB; rw [hB, Matrix.mul_zero] at h
      calc A = (A * G) * G⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hGu, Matrix.mul_one]
        _ = 0 := by rw [h, Matrix.zero_mul]
    · intro hA; rw [hA, Matrix.zero_mul] at h
      calc B = G⁻¹ * (G * B) := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hGu, Matrix.one_mul]
        _ = 0 := by rw [← h, Matrix.mul_zero]
  exact and_congr (hiff _ _ hc1) (hiff _ _ hc2)

private theorem rev_castSucc_eq_rev_succ {n : ℕ} (k : Fin (n + 1)) :
    k.castSucc.rev = k.rev.succ := by
  ext; simp only [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega

private theorem rev_succ_rev_eq_castSucc {n : ℕ} (k : Fin (n + 1)) :
    k.rev.succ.rev = k.castSucc := by
  rw [← rev_castSucc_eq_rev_succ, Fin.rev_rev]

private theorem swapVars_mulVec_rev {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℝ)
    {V : Fin s → MvPolynomial (Fin 2) ℝ} (hV : ∀ j : Fin s, swapVars (V j) = V j.rev)
    (k : Fin r) :
    swapVars ((M.map MvPolynomial.C *ᵥ V) k.rev) = (M.rectReverse.map MvPolynomial.C *ᵥ V) k := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.rectReverse_apply,
    map_sum, map_mul, swapVars_C, hV]
  rw [← Equiv.sum_comp Fin.revPerm fun j ↦ MvPolynomial.C (M k.rev j) * V j.rev]
  exact Finset.sum_congr rfl fun j _ ↦ by simp

/-! ### 2. Section 4: Reflexive bivariate orthogonal polynomials -/

/-- Functional-level Theorem `\ref{prop_sim_pol}` (direct orthogonality and uniqueness proof):
if `u` is a reflexive moment functional and `Q` is the MOPS associated with `u`, then `Q` is a
reflexive polynomial system (`Q n k = swapVars (Q n k.rev)`). -/
theorem thm_reflexive_mops_of_reflexive_functional {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hu : IsReflexiveFunctional u) (hQ : IsMOPS u Q) :
    IsReflexivePS Q := by
  have hswap := (isReflexiveFunctional_iff_swapVars u).mp hu
  have hQmon := (isMonicPS_def Q).mp hQ.isMonicPS
  rw [isReflexivePS_def]; intro n
  let V : Fin (n + 1) → MvPolynomial (Fin 2) ℝ := fun k ↦ swapVars (Q n k.rev)
  have hVQ : V = Q n := by
    refine hQ.eq_of_monic_ortho_lt (fun k ↦ ?_) (fun k p hp ↦ ?_)
    · have hm := (hQmon n k.rev).map_swapVars; rwa [Fin.rev_rev] at hm
    · dsimp only [V]
      rw [show swapVars (Q n k.rev) * p = swapVars (Q n k.rev * swapVars p) by
        rw [map_mul, swapVars_swapVars], hswap]
      exact hQ.isOPS.ortho_of_totalDegree_lt (by rwa [totalDegree_swapVars]) k.rev
  rw [isReflexivePolyVec_iff]; exact fun k ↦ (congrFun hVQ k).symm

/-- Determinantal form of Theorem `\ref{prop_sim_pol}` (matching lines 659–759 of `main.tex`):
for a reflexive moment functional `u`, any MOPS `Q` associated with `u` equals the determinantal
system `Q^n_{n-k,k}(x, y) = det(M_{(n-k,k)}(x, y)) / det(M_{n-1})` and is reflexive via row and
column permutation invariance of `borderedMomentMatrix`. -/
theorem thm_prop_sim_pol_det {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hu : IsReflexiveFunctional u) (hQ : IsMOPS u Q) :
    Q = detConstructedPoly u ∧ IsReflexivePS Q := by
  have hdet := hQ.eq_detConstructedPoly
  exact ⟨hdet, hdet ▸ isReflexivePS_detConstructedPoly hu⟩

/-- **Theorem 4.2**: the polynomial vectors of the MOPS `Q` associated
with a reflexive weight function `W` on a measurable region `Ω ⊆ ℝ × ℝ` are reflexive, i.e.
`Q^n_{n-k,k}(x, y) = Q^n_{k,n-k}(y, x)` for all `n` and `0 ≤ k ≤ n`. -/
theorem thm_prop_sim_pol {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    {W : ℝ × ℝ → ℝ} (hW : HasFiniteMoments Ω W) (href : IsReflexiveWeight Ω W)
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hQ : IsMOPS (weightMomentFunctional Ω W hW) Q) :
    IsReflexivePS Q :=
  thm_reflexive_mops_of_reflexive_functional (weightMomentFunctional_isReflexive hΩ hW href) hQ

/-- For a reflexive moment functional `u`, the Gram matrix `gramMatrix u P m n` between any two
reflexive polynomial vectors `P m` and `P n` is centrosymmetric. -/
theorem gramMatrix_isCentrosymmetric_of_isReflexive {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ} (hu : IsReflexiveFunctional u)
    {m n : ℕ} (hm : IsReflexivePolyVec (P m)) (hn : IsReflexivePolyVec (P n)) :
    (gramMatrix u P m n).IsRectCentrosymmetric := by
  have hswap := (isReflexiveFunctional_iff_swapVars u).mp hu
  have hm' := (isReflexivePolyVec_iff_swapVars (P m)).mp hm
  have hn' := (isReflexivePolyVec_iff_swapVars (P n)).mp hn
  rw [Matrix.isRectCentrosymmetric_iff_apply]; intro i j
  rw [gramMatrix_apply, gramMatrix_apply, ← hm' i, ← hn' j, ← map_mul, hswap]

/-- Functional-level Corollary `\ref{Hn is self}`: for a MOPS `Q` associated with a reflexive
moment functional `u`, every diagonal Gram matrix `H_n = gramMatrix u Q n n` is centrosymmetric. -/
theorem cor_gramMatrix_mops_isCentrosymmetric {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hu : IsReflexiveFunctional u) (hQ : IsMOPS u Q) (n : ℕ) :
    (gramMatrix u Q n n).IsCentrosymmetric := by
  have href := (isReflexivePS_def Q).mp (thm_reflexive_mops_of_reflexive_functional hu hQ) n
  exact (gramMatrix_isCentrosymmetric_of_isReflexive hu href href).isCentrosymmetric

/-- **Corollary 4.3**: for a MOPS `Q` associated with a reflexive weight
function `W` on `Ω`, the Gram matrix `H_n = ⟨u, Q_n Q_n^T⟩` is centrosymmetric for all `n : ℕ`. -/
theorem cor_Hn_isCentrosymmetric {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    {W : ℝ × ℝ → ℝ} (hW : HasFiniteMoments Ω W) (href : IsReflexiveWeight Ω W)
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hQ : IsMOPS (weightMomentFunctional Ω W hW) Q) (n : ℕ) :
    (gramMatrix (weightMomentFunctional Ω W hW) Q n n).IsCentrosymmetric :=
  cor_gramMatrix_mops_isCentrosymmetric (weightMomentFunctional_isReflexive hΩ hW href) hQ n

/-- Functional-level Corollary 4.4 in terms of the canonical leading coefficient matrix
`G_n = coeffMatrixOfPolyVec (P n) n` (`P_n = G_n Q_n`): for a reflexive moment functional `u` with
MOPS `Q` and any OPS `P` associated with `u`, `P n` is reflexive iff `G_n` is centrosymmetric. -/
theorem cor_ops_reflexive_iff_leading_centrosymmetric {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hu : IsReflexiveFunctional u) (hQ : IsMOPS u Q) (hP : IsOPS u P) (n : ℕ) :
    IsReflexivePolyVec (P n) ↔ (coeffMatrixOfPolyVec (P n) n).IsCentrosymmetric := by
  have hQref := (isReflexivePS_def Q).mp (thm_reflexive_mops_of_reflexive_functional hu hQ) n
  exact prop_change_of_basis_reflexive (T := fun d ↦ coeffMatrixOfPolyVec (P d) d)
    hQ.isMonicPS.isPolynomialSystem hQref (hP.eq_leading_mulVec_mops hQ n)

/-- Weight-function Corollary 4.4 in terms of the leading coefficient matrix `G_n`: if `Q` is the
MOPS and `P` is an OPS associated with a reflexive weight function `W` on `Ω` (`P_n = G_n Q_n`),
then `P n` is reflexive if and only if `coeffMatrixOfPolyVec (P n) n` is centrosymmetric. -/
theorem cor_ops_weight_reflexive_iff_leading_centrosymmetric {Ω : Set (ℝ × ℝ)}
    (hΩ : MeasurableSet Ω) {W : ℝ × ℝ → ℝ} (hW : HasFiniteMoments Ω W)
    (href : IsReflexiveWeight Ω W)
    {Q P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hQ : IsMOPS (weightMomentFunctional Ω W hW) Q)
    (hP : IsOPS (weightMomentFunctional Ω W hW) P) (n : ℕ) :
    IsReflexivePolyVec (P n) ↔ (coeffMatrixOfPolyVec (P n) n).IsCentrosymmetric :=
  cor_ops_reflexive_iff_leading_centrosymmetric
    (weightMomentFunctional_isReflexive hΩ hW href) hQ hP n

/-- Functional-level Corollary 4.4 for an explicit transition matrix `G`: if `Q` is the MOPS of a
reflexive functional `u` and `P n = G.map MvPolynomial.C *ᵥ Q n`, then `P n` is reflexive if and
only if `G` is centrosymmetric. -/
theorem cor_ops_reflexive_iff_centrosymmetric {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ} {n : ℕ}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hu : IsReflexiveFunctional u) (hQ : IsMOPS u Q)
    (hrel : P n = G.map MvPolynomial.C *ᵥ Q n) :
    IsReflexivePolyVec (P n) ↔ G.IsCentrosymmetric := by
  have hQref := (isReflexivePS_def Q).mp (thm_reflexive_mops_of_reflexive_functional hu hQ) n
  rw [hrel]
  exact (isReflexivePolyVec_mulVec_iff hQref
    (((isPolynomialSystem_def Q).mp hQ.isMonicPS.isPolynomialSystem).2 n) G).trans
    (Matrix.isRectCentrosymmetric_iff_isCentrosymmetric G)

/-- **Corollary 4.4** (explicit matrix form): if `Q` is the MOPS associated with a reflexive weight
function `W` on `Ω` and `P n = G.map MvPolynomial.C *ᵥ Q n`, then `P n` is reflexive if and only if
`G` is centrosymmetric. -/
theorem cor_ops_reflexive_iff_G_centrosymmetric {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    {W : ℝ × ℝ → ℝ} (hW : HasFiniteMoments Ω W) (href : IsReflexiveWeight Ω W)
    {Q P : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ} {n : ℕ}
    {G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hQ : IsMOPS (weightMomentFunctional Ω W hW) Q)
    (hrel : P n = G.map MvPolynomial.C *ᵥ Q n) :
    IsReflexivePolyVec (P n) ↔ G.IsCentrosymmetric :=
  cor_ops_reflexive_iff_centrosymmetric (weightMomentFunctional_isReflexive hΩ hW href) hQ hrel

/-! ### 3. Section 5 (Part I): Monic three-term relations, reverse matrices, and equivalence -/

/-- General OPS-level Theorem `\ref{sobre_E_1_E_2}`: if an OPS `Q` is reflexive and satisfies the
monic three-term relations with matrices `C₁, C₂, D₁, D₂`, then `(C₁ n).IsReverse (C₂ n)` and
`(D₁ n).IsReverse (D₂ n)` for all `n : ℕ`. -/
theorem thm_M3TR_isReverse_of_reflexive {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {C₁ C₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {D₁ D₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ}
    (hQ : IsOPS u Q) (href : IsReflexivePS Q) (hm3 : SatisfiesM3TR Q C₁ C₂ D₁ D₂) (n : ℕ) :
    (C₁ n).IsReverse (C₂ n) ∧ (D₁ n).IsReverse (D₂ n) := by
  have hm3' := ((satisfiesGeneral3TR_def Q L1Matrix L2Matrix C₁ C₂ D₁ D₂).mp
    ((satisfiesM3TR_def Q C₁ C₂ D₁ D₂).mp hm3)) n
  have hQ_swap : ∀ d : ℕ, ∀ j : Fin (d + 1), swapVars (Q d j) = Q d j.rev :=
    fun d ↦ (isReflexivePolyVec_iff_swapVars (Q d)).mp ((isReflexivePS_def Q).mp href d)
  have hprev_swap : ∀ s : Fin n, swapVars (prevVec Q n s) = prevVec Q n s.rev := by
    cases n with
    | zero => exact fun s ↦ Fin.elim0 s
    | succ m => intro s; rw [prevVec_succ]; exact hQ_swap m s
  have hsum_eq : (C₁ n).map MvPolynomial.C *ᵥ Q n + (D₁ n).map MvPolynomial.C *ᵥ prevVec Q n =
      (C₂ n).rectReverse.map MvPolynomial.C *ᵥ Q n +
        (D₂ n).rectReverse.map MvPolynomial.C *ᵥ prevVec Q n := by
    funext k
    have hx := congrFun hm3'.1 k
    have hy := congrArg swapVars (congrFun hm3'.2 k.rev)
    simp only [Pi.add_apply, L1Matrix_map_mulVec] at hx
    simp only [Pi.add_apply, L2Matrix_map_mulVec, map_mul, map_add, swapVars_varY, hQ_swap n k.rev,
      Fin.rev_rev, hQ_swap (n + 1) k.rev.succ, rev_succ_rev_eq_castSucc,
      swapVars_mulVec_rev (C₂ n) (hQ_swap n) k, swapVars_mulVec_rev (D₂ n) hprev_swap k] at hy
    have hcomb := hx.symm.trans hy
    simp only [add_assoc] at hcomb
    simpa only [Pi.add_apply] using add_left_cancel hcomb
  have hli := Fintype.linearIndependent_iff.mp (hQ.linearIndependent_curr_prev n)
  have hrow : ∀ i : Fin (n + 1),
      (∀ j : Fin (n + 1), C₁ n i j = (C₂ n).rectReverse i j) ∧
        (∀ s : Fin n, D₁ n i s = (D₂ n).rectReverse i s) := fun i ↦ by
    let g : Fin (n + 1) ⊕ Fin n → ℝ :=
      Sum.elim (fun j ↦ C₁ n i j - (C₂ n).rectReverse i j)
        (fun s ↦ D₁ n i s - (D₂ n).rectReverse i s)
    have hg0 : ∑ x : Fin (n + 1) ⊕ Fin n, g x • Sum.elim (Q n) (prevVec Q n) x = 0 := by
      have hi := sub_eq_zero.mpr (congrFun hsum_eq i)
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply] at hi
      rw [Fintype.sum_sum_type]
      simp only [g, Sum.elim_inl, Sum.elim_inr, sub_smul, Finset.sum_sub_distrib,
        MvPolynomial.smul_eq_C_mul]
      convert hi using 1; abel
    exact ⟨fun j ↦ sub_eq_zero.mp (hli g hg0 (Sum.inl j)),
      fun s ↦ sub_eq_zero.mp (hli g hg0 (Sum.inr s))⟩
  exact ⟨(Matrix.isReverse_def _ _).mpr
      (Matrix.rectReverse_eq_iff_eq_rectReverse.mpr (Matrix.ext fun i j ↦ (hrow i).1 j)),
    (Matrix.isReverse_def _ _).mpr
      (Matrix.rectReverse_eq_iff_eq_rectReverse.mpr (Matrix.ext fun i s ↦ (hrow i).2 s))⟩

/-- Functional-level Theorem `\ref{sobre_E_1_E_2}`: for a MOPS `Q` associated with a reflexive
moment functional `u`, the monic three-term relation matrices satisfy `C_{n,1} ⇋ C_{n,2}` and
`D_{n,1} ⇋ D_{n,2}` for all `n : ℕ`. -/
theorem thm_sobre_E1_E2_functional {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {C₁ C₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {D₁ D₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ}
    (hu : IsReflexiveFunctional u) (hQ : IsMOPS u Q)
    (hm3 : SatisfiesM3TR Q C₁ C₂ D₁ D₂) (n : ℕ) :
    (C₁ n).IsReverse (C₂ n) ∧ (D₁ n).IsReverse (D₂ n) :=
  thm_M3TR_isReverse_of_reflexive hQ.isOPS
    (thm_reflexive_mops_of_reflexive_functional hu hQ) hm3 n

/-- **Theorem 5.1**: for a MOPS `Q` associated with a reflexive weight
function `W` on `Ω` and satisfying the monic three-term relations with `C₁, C₂, D₁, D₂`, we have
`C_{n,1} ⇋ C_{n,2}` and `D_{n,1} ⇋ D_{n,2}` for all `n : ℕ`. -/
theorem thm_sobre_E1_E2 {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    {W : ℝ × ℝ → ℝ} (hW : HasFiniteMoments Ω W) (href : IsReflexiveWeight Ω W)
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {C₁ C₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {D₁ D₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ}
    (hQ : IsMOPS (weightMomentFunctional Ω W hW) Q)
    (hm3 : SatisfiesM3TR Q C₁ C₂ D₁ D₂) (n : ℕ) :
    (C₁ n).IsReverse (C₂ n) ∧ (D₁ n).IsReverse (D₂ n) :=
  thm_sobre_E1_E2_functional (weightMomentFunctional_isReflexive hΩ hW href) hQ hm3 n

/-- General monic-system converse (Theorem 5.2): if a monic polynomial system `Q` satisfies the
monic three-term relations with `C₁, C₂, D₁, D₂` such that `(C₁ n).IsReverse (C₂ n)` and
`(D₁ n).IsReverse (D₂ n)` for all `n : ℕ`, then `Q` is reflexive. -/
theorem thm_monicPS_isReflexive_of_M3TR_isReverse
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {C₁ C₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {D₁ D₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ}
    (hmon : IsMonicPS Q) (hm3 : SatisfiesM3TR Q C₁ C₂ D₁ D₂)
    (hrev : ∀ n : ℕ, (C₁ n).IsReverse (C₂ n) ∧ (D₁ n).IsReverse (D₂ n)) :
    IsReflexivePS Q := by
  have hm3' := (satisfiesGeneral3TR_def Q L1Matrix L2Matrix C₁ C₂ D₁ D₂).mp
    ((satisfiesM3TR_def Q C₁ C₂ D₁ D₂).mp hm3)
  have hQmon := (isMonicPS_def Q).mp hmon
  rw [isReflexivePS_def]; intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero =>
      rw [isReflexivePolyVec_iff]; intro k
      have h1 : Q 0 0 = 1 := (isMonicBivPoly_zero_iff 0 (Q 0 0)).mp (hQmon 0 0)
      rw [Fin.eq_zero k, Fin.eq_zero (0 : Fin (0 + 1)).rev, h1, map_one]
    | succ m =>
      have hQm_swap := (isReflexivePolyVec_iff_swapVars (Q m)).mp (ih m (Nat.lt_succ_self m))
      have hprev_swap : ∀ s : Fin m, swapVars (prevVec Q m s) = prevVec Q m s.rev := by
        cases m with
        | zero => exact fun s ↦ Fin.elim0 s
        | succ l =>
          intro s; rw [prevVec_succ]
          exact (isReflexivePolyVec_iff_swapVars (Q l)).mp (ih l (by omega)) s
      have hC_rev : (C₂ m).rectReverse = C₁ m := (Matrix.isReverse_def _ _).mp (hrev m).1.symm
      have hD_rev : (D₂ m).rectReverse = D₁ m := (Matrix.isReverse_def _ _).mp (hrev m).2.symm
      have hcast : ∀ k : Fin (m + 1), swapVars (Q (m + 1) k.rev.succ) = Q (m + 1) k.castSucc := by
        intro k
        have hx := congrFun (hm3' m).1 k
        have hy := congrFun (hm3' m).2 k.rev
        simp only [Pi.add_apply, L1Matrix_map_mulVec] at hx
        simp only [Pi.add_apply, L2Matrix_map_mulVec] at hy
        have hx_sub : Q (m + 1) k.castSucc = varX * Q m k -
            ((C₁ m).map MvPolynomial.C *ᵥ Q m) k -
            ((D₁ m).map MvPolynomial.C *ᵥ prevVec Q m) k := by linear_combination -hx
        have hy_sub : Q (m + 1) k.rev.succ = varY * Q m k.rev -
            ((C₂ m).map MvPolynomial.C *ᵥ Q m) k.rev -
            ((D₂ m).map MvPolynomial.C *ᵥ prevVec Q m) k.rev := by linear_combination -hy
        rw [hy_sub, map_sub, map_sub, map_mul, swapVars_varY, hQm_swap k.rev, Fin.rev_rev,
          swapVars_mulVec_rev (C₂ m) hQm_swap k, swapVars_mulVec_rev (D₂ m) hprev_swap k,
          hC_rev, hD_rev, ← hx_sub]
      rw [isReflexivePolyVec_iff]; intro j
      refine Fin.lastCases ?_ (fun k ↦ ?_) j
      · have h0 := congrArg swapVars (hcast 0)
        rw [swapVars_swapVars] at h0
        have hlast_eq : Fin.last (m + 1) = (0 : Fin (m + 1)).rev.succ := by ext; simp
        have hlast_rev : (Fin.last (m + 1)).rev = (0 : Fin (m + 1)).castSucc := by ext; simp
        rw [hlast_rev, hlast_eq, h0]
      · rw [rev_castSucc_eq_rev_succ, hcast k]

/-- **Theorem 5.2**: if the coefficient matrices `C₁, C₂, D₁, D₂` in the monic three-term relations
of a MOPS `Q` satisfy `C_{n,1} ⇋ C_{n,2}` and `D_{n,1} ⇋ D_{n,2}` for all `n : ℕ`, then `Q` is
reflexive. -/
theorem thm_mops_isReflexive_of_M3TR_isReverse {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {C₁ C₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {D₁ D₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ}
    (hQ : IsMOPS u Q) (hm3 : SatisfiesM3TR Q C₁ C₂ D₁ D₂)
    (hrev : ∀ n : ℕ, (C₁ n).IsReverse (C₂ n) ∧ (D₁ n).IsReverse (D₂ n)) :
    IsReflexivePS Q :=
  thm_monicPS_isReflexive_of_M3TR_isReverse hQ.isMonicPS hm3 hrev

/-- Equivalence between reflexivity of a moment functional `u` and reflexivity of its associated
MOPS `Q`. -/
theorem IsMOPS.isReflexiveFunctional_iff_isReflexivePS {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q) :
    IsReflexiveFunctional u ↔ IsReflexivePS Q := by
  constructor
  · exact fun hu ↦ thm_reflexive_mops_of_reflexive_functional hu hQ
  · intro href
    have hQmon := (isMonicPS_def Q).mp hQ.isMonicPS
    have hortho := ((isOPS_def u Q).mp hQ.isOPS).2.2
    have h1 : Q 0 0 = 1 := (isMonicBivPoly_zero_iff 0 (Q 0 0)).mp (hQmon 0 0)
    have hu_Q : ∀ (d : ℕ) (k : Fin (d + 1)), u (swapVars (Q d k)) = u (Q d k) := fun d k ↦ by
      cases d with
      | zero => rw [Fin.eq_zero k, h1, map_one]
      | succ m =>
        have hswapQ := (isReflexivePolyVec_iff_swapVars (Q (m + 1))).mp
          ((isReflexivePS_def Q).mp href (m + 1)) k
        have hu_zero : ∀ j : Fin (m + 2), u (Q (m + 1) j) = 0 := fun j ↦ by
          rw [← mul_one (Q (m + 1) j), ← h1]
          have hgm : gramMatrix u Q (m + 1) 0 j 0 = 0 := by
            rw [hortho (m + 1) 0 (by omega)]; rfl
          rwa [gramMatrix_apply] at hgm
        rw [hswapQ, hu_zero k.rev, hu_zero k]
    rw [isReflexiveFunctional_iff_swapVars]; intro p
    have hmem : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ p.totalDegree := by
      rw [MvPolynomial.mem_restrictTotalDegree]
    rw [← hQ.isOPS.span_eq_restrictTotalDegree p.totalDegree] at hmem
    exact Submodule.span_induction (p := fun x _ ↦ u (swapVars x) = u x)
      (by rintro _ ⟨⟨d, k⟩, rfl⟩; exact hu_Q d.val k)
      (by simp)
      (fun _ _ _ _ hp hq ↦ by rw [map_add, map_add, map_add, hp, hq])
      (fun _ _ _ hp ↦ by rw [map_smul, map_smul, map_smul, hp]) hmem

/-- **Introduction equivalence** (`main.tex` line 158): a moment functional `u` admitting a MOPS
`Q` with three-term relation matrices `C₁, C₂, D₁, D₂` has the reflexive property if and only if
`C_{n,1} ⇋ C_{n,2}` and `D_{n,1} ⇋ D_{n,2}` for all `n : ℕ`. -/
theorem isReflexiveFunctional_iff_M3TR_isReverse {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q)
    {C₁ C₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {D₁ D₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ} (hm3 : SatisfiesM3TR Q C₁ C₂ D₁ D₂) :
    IsReflexiveFunctional u ↔ ∀ n : ℕ, (C₁ n).IsReverse (C₂ n) ∧ (D₁ n).IsReverse (D₂ n) := by
  rw [hQ.isReflexiveFunctional_iff_isReflexivePS]
  exact ⟨fun href n ↦ thm_M3TR_isReverse_of_reflexive hQ.isOPS href hm3 n,
    thm_monicPS_isReflexive_of_M3TR_isReverse hQ.isMonicPS hm3⟩

/-- Functional-level Theorem `\ref{E_n centrosymmetric matrix}`: under the hypotheses of Theorem
`\ref{sobre_E_1_E_2}`, the block-diagonal matrices `twoBlockDiag (C₁ n) (C₂ n)` and
`twoBlockDiag (D₁ n) (D₂ n)` are centrosymmetric for all `n : ℕ`. -/
theorem thm_blockDiag_C_D_isCentrosymmetric {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {C₁ C₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {D₁ D₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ}
    (hu : IsReflexiveFunctional u) (hQ : IsMOPS u Q)
    (hm3 : SatisfiesM3TR Q C₁ C₂ D₁ D₂) (n : ℕ) :
    (Matrix.twoBlockDiag (C₁ n) (C₂ n)).IsCentrosymmetric ∧
      (Matrix.twoBlockDiag (D₁ n) (D₂ n)).IsRectCentrosymmetric := by
  rcases thm_sobre_E1_E2_functional hu hQ hm3 n with ⟨hC, hD⟩
  exact ⟨(Matrix.isCentrosymmetric_twoBlockDiag_iff _ _).mpr hC,
    (prop_blockDiag_centrosymmetric_iff _ _).mpr hD⟩

/-- Multiplicative-index (`2 * (n + 1)`) form of Theorem `\ref{E_n centrosymmetric matrix}` via
`Matrix.twoBlockDiagMul`. -/
theorem thm_blockDiagMul_C_D_isCentrosymmetric {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {C₁ C₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {D₁ D₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ}
    (hu : IsReflexiveFunctional u) (hQ : IsMOPS u Q)
    (hm3 : SatisfiesM3TR Q C₁ C₂ D₁ D₂) (n : ℕ) :
    (Matrix.twoBlockDiagMul (C₁ n) (C₂ n)).IsCentrosymmetric ∧
      (Matrix.twoBlockDiagMul (D₁ n) (D₂ n)).IsRectCentrosymmetric := by
  rcases thm_sobre_E1_E2_functional hu hQ hm3 n with ⟨hC, hD⟩
  exact ⟨(Matrix.isCentrosymmetric_twoBlockDiagMul_iff _ _).mpr hC,
    (prop_blockDiagMul_centrosymmetric_iff _ _).mpr hD⟩

/-- **Theorem 5.3**: for a MOPS `Q` associated with a
reflexive weight function `W` on `Ω` and satisfying the monic three-term relations with
`C₁, C₂, D₁, D₂`, the block-diagonal matrices `diag(C_{n,1}, C_{n,2})` and
`diag(D_{n,1}, D_{n,2})` are centrosymmetric for all `n : ℕ`. -/
theorem thm_En_centrosymmetric_matrix {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    {W : ℝ × ℝ → ℝ} (hW : HasFiniteMoments Ω W) (href : IsReflexiveWeight Ω W)
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {C₁ C₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {D₁ D₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ}
    (hQ : IsMOPS (weightMomentFunctional Ω W hW) Q)
    (hm3 : SatisfiesM3TR Q C₁ C₂ D₁ D₂) (n : ℕ) :
    (Matrix.twoBlockDiag (C₁ n) (C₂ n)).IsCentrosymmetric ∧
      (Matrix.twoBlockDiag (D₁ n) (D₂ n)).IsRectCentrosymmetric :=
  thm_blockDiag_C_D_isCentrosymmetric (weightMomentFunctional_isReflexive hΩ hW href) hQ hm3 n

/-! ### 4. Section 5 (Part II): Matrix square roots and orthonormal three-term relations -/

/-- Explicit Weaver parity-eigenbasis square-root decomposition (`\eqref{H_n}`–`\eqref{H_n^{1/2}}`,
`main.tex` lines 999–1042): every real symmetric centrosymmetric positive-definite matrix `X`
admits an orthogonal matrix `R` with symmetric/skew-symmetric columns and positive eigenvalues
`lam` such that `X = R * diagonal lam * Rᵀ`, `CFC.sqrt X = R * diagonal (Real.sqrt ∘ lam) * Rᵀ`,
and `CFC.sqrt X` is centrosymmetric via column-product parity invariance
`R i.rev k * R j.rev k = R i k * R j k`. -/
theorem lemma_sqrt_weaver_diag {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hCentro : X.IsCentrosymmetric) :
    ∃ (R : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Rᵀ * R = 1 ∧ R * Rᵀ = 1 ∧ (∀ k : Fin n, 0 < lam k) ∧
        (∀ k : Fin n,
          Matrix.IsRevSymmVec (fun i ↦ R i k) ∨ Matrix.IsRevSkewSymmVec (fun i ↦ R i k)) ∧
        X = R * Matrix.diagonal lam * Rᵀ ∧
        CFC.sqrt X = R * Matrix.diagonal (fun k ↦ Real.sqrt (lam k)) * Rᵀ ∧
        (CFC.sqrt X).IsCentrosymmetric := by
  classical
  obtain ⟨R, lam, hRtR, hRRt, hXfac, hpar⟩ :=
    prop_scpd_weaver_diag hX.isHermitian.isSymm hCentro
  have hlam_pos : ∀ k : Fin n, 0 < lam k := fun k ↦ by
    let vk : Fin n → ℝ := fun i ↦ R i k
    have hvk_norm : vk ⬝ᵥ vk = 1 := by
      simpa [dotProduct, Matrix.mul_apply, vk] using congrFun (congrFun hRtR k) k
    have hvk_ne : vk ≠ 0 := fun h0 ↦ by rw [h0, dotProduct_zero] at hvk_norm; norm_num at hvk_norm
    have hRtvk : Rᵀ *ᵥ vk = Pi.single k 1 := by
      ext j
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, vk, Pi.single_apply,
        eq_comm] using congrFun (congrFun hRtR j) k
    have hquad : vk ⬝ᵥ (X *ᵥ vk) = lam k := by
      rw [hXfac, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRtvk]
      simp only [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, Pi.single_apply,
        mul_one, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, vk]
      have hsum : ∑ x : Fin n, R x k * (R x k * lam k) = (vk ⬝ᵥ vk) * lam k := by
        simp only [dotProduct, vk, Finset.sum_mul, mul_assoc]
      rw [hsum, hvk_norm, one_mul]
    rw [← hquad]; exact hX.dotProduct_mulVec_pos hvk_ne
  let sLam : Fin n → ℝ := fun k ↦ Real.sqrt (lam k)
  let S : Matrix (Fin n) (Fin n) ℝ := R * Matrix.diagonal sLam * Rᵀ
  have hS_herm : S.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [S]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hS_pos : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hS_herm, fun x hx ↦ ?_⟩
    let y : Fin n → ℝ := Rᵀ *ᵥ x
    have hy_ne : y ≠ 0 := fun hy0 ↦ hx <| by
      calc x = (R * Rᵀ) *ᵥ x := by rw [hRRt, Matrix.one_mulVec]
        _ = R *ᵥ y := by rw [← Matrix.mulVec_mulVec]
        _ = 0 := by rw [hy0, Matrix.mulVec_zero]
    obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin n, y k₀ ≠ 0 := Function.ne_iff.mp hy_ne
    have hquad_S : star x ⬝ᵥ (S *ᵥ x) = ∑ k : Fin n, sLam k * (y k * y k) := by
      simp only [star_trivial, S]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      change x ⬝ᵥ (R *ᵥ (Matrix.diagonal sLam *ᵥ y)) = _
      have hadj : ∀ v : Fin n → ℝ, x ⬝ᵥ (R *ᵥ v) = y ⬝ᵥ v := fun v ↦ by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, y, Finset.mul_sum,
          Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hadj]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hquad_S]
    refine Finset.sum_pos' (fun k _ ↦ mul_nonneg (Real.sqrt_nonneg _) (mul_self_nonneg _))
      ⟨k₀, Finset.mem_univ k₀,
        mul_pos (Real.sqrt_pos.mpr (hlam_pos k₀)) (mul_self_pos.mpr hk₀)⟩
  have hS_sq : S * S = X := by
    have hsq_lam : (fun k ↦ sLam k * sLam k) = lam :=
      funext fun k ↦ Real.mul_self_sqrt (le_of_lt (hlam_pos k))
    dsimp only [S]
    calc (R * Matrix.diagonal sLam * Rᵀ) * (R * Matrix.diagonal sLam * Rᵀ)
        = R * Matrix.diagonal sLam * (Rᵀ * R) * Matrix.diagonal sLam * Rᵀ := by
            simp only [Matrix.mul_assoc]
      _ = R * (Matrix.diagonal sLam * Matrix.diagonal sLam) * Rᵀ := by
            rw [hRtR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = R * Matrix.diagonal lam * Rᵀ := by rw [Matrix.diagonal_mul_diagonal, hsq_lam]
      _ = X := hXfac.symm
  have hS_centro : S.IsCentrosymmetric := by
    rw [Matrix.isCentrosymmetric_def]; intro i j; dsimp only [S]
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases hpar k with hsym | hskew
    · rw [Matrix.isRevSymmVec_iff_apply] at hsym; rw [hsym i, hsym j]
    · rw [Matrix.isRevSkewSymmVec_iff_apply] at hskew; rw [hskew i, hskew j]; ring
  have hcfc : CFC.sqrt X = S :=
    (CFC.sqrt_eq_iff X S hX.posSemidef.nonneg hS_pos.posSemidef.nonneg).mpr hS_sq
  exact ⟨R, lam, hRtR, hRRt, hlam_pos, hpar, hXfac, hcfc, hcfc ▸ hS_centro⟩

/-- **Lemma 5.4**: for a real symmetric centrosymmetric positive-definite
matrix `X` (`X.PosDef` over `ℝ` bundles symmetry `X.IsSymm` and positive definiteness), the matrix
square root `CFC.sqrt X` is symmetric, centrosymmetric, and positive definite, and satisfies
`CFC.sqrt X * CFC.sqrt X = X`. -/
theorem lemma_sqrt_posDef_isCentrosymmetric {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hCentro : X.IsCentrosymmetric) :
    (CFC.sqrt X).IsSymm ∧ (CFC.sqrt X).IsCentrosymmetric ∧
      (CFC.sqrt X).PosDef ∧ CFC.sqrt X * CFC.sqrt X = X := by
  classical
  have hpos : (CFC.sqrt X).PosDef := hX.cfc_sqrt_posDef
  have hsymm : (CFC.sqrt X).IsSymm := hpos.isHermitian.isSymm
  have hsq : CFC.sqrt X * CFC.sqrt X = X := by
    have h := hX.posSemidef.sqrt_mul_transpose_sqrt; rwa [hsymm.eq] at h
  exact ⟨hsymm, hCentro.cfc_sqrt hX.posSemidef, hpos, hsq⟩

/-- Companion to Lemma `\ref{Lemmasquare}` for the inverse square root `hX.invSqrt = X^{-1/2}`:
if `X` is symmetric, centrosymmetric, and positive definite, then `hX.invSqrt` is symmetric,
centrosymmetric, and positive definite, with `hX.invSqrt * hX.invSqrt = X⁻¹`. -/
theorem lemma_invSqrt_posDef_isCentrosymmetric {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : X.PosDef) (hCentro : X.IsCentrosymmetric) :
    hX.invSqrt.IsSymm ∧ hX.invSqrt.IsCentrosymmetric ∧
      hX.invSqrt.PosDef ∧ hX.invSqrt * hX.invSqrt = X⁻¹ :=
  ⟨hX.isSymm_invSqrt, hCentro.invSqrt hX, hX.posDef_invSqrt, hX.invSqrt_mul_invSqrt⟩

/-- Explicit bridge (`main.tex` lines 1070–1072) expressing any orthonormal three-term relation
matrices `A₁, A₂, B₁, B₂` of `P_n = H_n^{-1/2} Q_n` in terms of the monic three-term relation
matrices `C₁, C₂, D₁, D₂` of `Q_n` and `H_n^{±1/2}`. -/
theorem orthonormalSystem_O3TR_eq_from_M3TR {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q)
    {C₁ C₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {D₁ D₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ} (hm3 : SatisfiesM3TR Q C₁ C₂ D₁ D₂)
    {A₁ A₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ}
    {B₁ B₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (ho3 : SatisfiesO3TR hQ.orthonormalSystem A₁ A₂ B₁ B₂) (n : ℕ) :
    A₁ n = CFC.sqrt (gramMatrix u Q n n) * (D₁ (n + 1))ᵀ *
        (hQ.posDef_gramMatrix (n + 1)).invSqrt ∧
      A₂ n = CFC.sqrt (gramMatrix u Q n n) * (D₂ (n + 1))ᵀ *
        (hQ.posDef_gramMatrix (n + 1)).invSqrt ∧
      B₁ n = (hQ.posDef_gramMatrix n).invSqrt * C₁ n * CFC.sqrt (gramMatrix u Q n n) ∧
      B₂ n = (hQ.posDef_gramMatrix n).invSqrt * C₂ n * CFC.sqrt (gramMatrix u Q n n) := by
  rcases hQ.isOrthonormalPS_orthonormalSystem.unique_O3TR ho3
    (hQ.orthonormalSystem_satisfiesO3TR hm3) with ⟨hA1, hA2, hB1, hB2⟩
  exact ⟨congrFun hA1 n, congrFun hA2 n, congrFun hB1 n, congrFun hB2 n⟩

/-- Functional-level Theorem `\ref{Teorema Self-Rev}` (following the three-block factorization on
lines 1086–1133 of `main.tex`): for a MOPS `Q` associated with a reflexive moment functional `u`,
any orthonormal three-term relation matrices `A₁, A₂, B₁, B₂` of `P_n = H_n^{-1/2} Q_n` have
centrosymmetric block-diagonal matrices `diag(A_{n,1}, A_{n,2})` and `diag(B_{n,1}, B_{n,2})`. -/
theorem thm_self_rev_functional {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {A₁ A₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ}
    {B₁ B₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hu : IsReflexiveFunctional u) (hQ : IsMOPS u Q)
    (ho3 : SatisfiesO3TR hQ.orthonormalSystem A₁ A₂ B₁ B₂) (n : ℕ) :
    (Matrix.twoBlockDiag (A₁ n) (A₂ n)).IsRectCentrosymmetric ∧
      (Matrix.twoBlockDiag (B₁ n) (B₂ n)).IsCentrosymmetric := by
  obtain ⟨C₁, C₂, D₁, D₂, hm3⟩ := hQ.exists_M3TR
  rcases orthonormalSystem_O3TR_eq_from_M3TR hQ hm3 ho3 n with ⟨hA1, hA2, hB1, hB2⟩
  let H := fun d ↦ gramMatrix u Q d d
  let hH := fun d ↦ hQ.posDef_gramMatrix d
  have hSqrt_centro : ∀ d : ℕ,
      (Matrix.twoBlockDiag (CFC.sqrt (H d)) (CFC.sqrt (H d))).IsCentrosymmetric := fun d ↦
    (Matrix.isCentrosymmetric_twoBlockDiag_iff _ _).mpr
      ((Matrix.isReverse_self_iff_isCentrosymmetric _).mpr
        (lemma_sqrt_posDef_isCentrosymmetric (hH d)
          (cor_gramMatrix_mops_isCentrosymmetric hu hQ d)).2.1)
  have hInvSqrt_centro : ∀ d : ℕ,
      (Matrix.twoBlockDiag (hH d).invSqrt (hH d).invSqrt).IsCentrosymmetric := fun d ↦
    (Matrix.isCentrosymmetric_twoBlockDiag_iff _ _).mpr
      ((Matrix.isReverse_self_iff_isCentrosymmetric _).mpr
        (lemma_invSqrt_posDef_isCentrosymmetric (hH d)
          (cor_gramMatrix_mops_isCentrosymmetric hu hQ d)).2.1)
  have hDt_centro : (Matrix.twoBlockDiag (D₁ (n + 1))ᵀ (D₂ (n + 1))ᵀ).IsRectCentrosymmetric :=
    (prop_blockDiag_centrosymmetric_iff _ _).mpr
      (prop_reverse_transpose (thm_sobre_E1_E2_functional hu hQ hm3 (n + 1)).2)
  have hC_centro : (Matrix.twoBlockDiag (C₁ n) (C₂ n)).IsCentrosymmetric :=
    (thm_blockDiag_C_D_isCentrosymmetric hu hQ hm3 n).1
  refine ⟨?_, ?_⟩
  · rw [hA1, hA2, ← Matrix.twoBlockDiag_mul, ← Matrix.twoBlockDiag_mul]
    exact ((hSqrt_centro n).isRectCentrosymmetric.mul hDt_centro).mul
      (hInvSqrt_centro (n + 1)).isRectCentrosymmetric
  · rw [hB1, hB2, ← Matrix.twoBlockDiag_mul, ← Matrix.twoBlockDiag_mul]
    exact ((hInvSqrt_centro n).mul hC_centro).mul (hSqrt_centro n)

/-- **Theorem 5.5**: for the orthonormal polynomial system
`P_n = H_n^{-1/2} Q_n` associated with a reflexive weight function `W` on `Ω` and any orthonormal
three-term relation matrices `A₁, A₂, B₁, B₂` of `P`, the block-diagonal matrices
`diag(A_{n,1}, A_{n,2})` and `diag(B_{n,1}, B_{n,2})` are centrosymmetric for all `n : ℕ`. -/
theorem thm_self_rev {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    {W : ℝ × ℝ → ℝ} (hW : HasFiniteMoments Ω W) (href : IsReflexiveWeight Ω W)
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {A₁ A₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ}
    {B₁ B₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hQ : IsMOPS (weightMomentFunctional Ω W hW) Q)
    (ho3 : SatisfiesO3TR hQ.orthonormalSystem A₁ A₂ B₁ B₂) (n : ℕ) :
    (Matrix.twoBlockDiag (A₁ n) (A₂ n)).IsRectCentrosymmetric ∧
      (Matrix.twoBlockDiag (B₁ n) (B₂ n)).IsCentrosymmetric :=
  thm_self_rev_functional (weightMomentFunctional_isReflexive hΩ hW href) hQ ho3 n

/-- Functional-level Corollary 5.6 (part 1): for a MOPS `Q` associated with a reflexive moment
functional `u`, the orthonormal polynomial system `P_n = H_n^{-1/2} Q_n` is reflexive. -/
theorem cor_orthonormalSystem_isReflexivePS {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hu : IsReflexiveFunctional u) (hQ : IsMOPS u Q) :
    IsReflexivePS hQ.orthonormalSystem := by
  rw [isReflexivePS_def]; intro n
  have hInvCentro := (lemma_invSqrt_posDef_isCentrosymmetric (hQ.posDef_gramMatrix n)
    (cor_gramMatrix_mops_isCentrosymmetric hu hQ n)).2.1
  exact (cor_ops_reflexive_iff_centrosymmetric hu hQ (hQ.orthonormalSystem_apply n)).mpr hInvCentro

/-- Functional-level Corollary 5.6 (part 2): for a MOPS `Q` associated with a reflexive moment
functional `u`, any orthonormal three-term relation matrices `A₁, A₂, B₁, B₂` of
`P_n = H_n^{-1/2} Q_n` satisfy `A_{n,1} ⇋ A_{n,2}` and `B_{n,1} ⇋ B_{n,2}` for all `n : ℕ`. -/
theorem cor_O3TR_A_B_isReverse {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {A₁ A₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ}
    {B₁ B₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hu : IsReflexiveFunctional u) (hQ : IsMOPS u Q)
    (ho3 : SatisfiesO3TR hQ.orthonormalSystem A₁ A₂ B₁ B₂) (n : ℕ) :
    (A₁ n).IsReverse (A₂ n) ∧ (B₁ n).IsReverse (B₂ n) := by
  rcases thm_self_rev_functional hu hQ ho3 n with ⟨hA, hB⟩
  exact ⟨(prop_blockDiag_centrosymmetric_iff _ _).mp hA,
    (Matrix.isCentrosymmetric_twoBlockDiag_iff _ _).mp hB⟩

/-- **Corollary 5.6** (part 1, weight-function statement): for a MOPS `Q` associated with a
reflexive weight function `W` on `Ω`, the orthonormal polynomial system `P_n = H_n^{-1/2} Q_n` is
reflexive. -/
theorem cor_orthonormalSystem_weight_isReflexivePS {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    {W : ℝ × ℝ → ℝ} (hW : HasFiniteMoments Ω W) (href : IsReflexiveWeight Ω W)
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    (hQ : IsMOPS (weightMomentFunctional Ω W hW) Q) :
    IsReflexivePS hQ.orthonormalSystem :=
  cor_orthonormalSystem_isReflexivePS (weightMomentFunctional_isReflexive hΩ hW href) hQ

/-- **Corollary 5.6** (part 2, weight-function statement): for a MOPS `Q` associated with a
reflexive weight function `W` on `Ω`, any orthonormal three-term relation matrices `A₁, A₂, B₁, B₂`
of `P_n = H_n^{-1/2} Q_n` satisfy `A_{n,1} ⇋ A_{n,2}` and `B_{n,1} ⇋ B_{n,2}` for all `n : ℕ`. -/
theorem cor_orthonormalSystem_weight_O3TR_isReverse {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    {W : ℝ × ℝ → ℝ} (hW : HasFiniteMoments Ω W) (href : IsReflexiveWeight Ω W)
    {Q : ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ}
    {A₁ A₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ}
    {B₁ B₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hQ : IsMOPS (weightMomentFunctional Ω W hW) Q)
    (ho3 : SatisfiesO3TR hQ.orthonormalSystem A₁ A₂ B₁ B₂) (n : ℕ) :
    (A₁ n).IsReverse (A₂ n) ∧ (B₁ n).IsReverse (B₂ n) :=
  cor_O3TR_A_B_isReverse (weightMomentFunctional_isReflexive hΩ hW href) hQ ho3 n

end Papers.arxiv_2310_08239
