module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Wong, Terry A. Loring, Alexander
   Cerjan, "Probing topology in nonlinear topological materials using numerical $K$-theory",
   arXiv:2307.08374 (v1), https://arxiv.org/abs/2307.08374v1, DOI:
   https://doi.org/10.1103/PhysRevB.108.195142. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08374.Localizer
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Perturbation Stability of the Nonlinear Spectral Localizer

This module formalizes the operator-norm perturbation analysis of the nonlinear spectral
localizer, establishing the exact Kronecker operator-norm invariance, Weyl's perturbation bound on
the localizer gap, topological invariance of the local Chern marker when the Hamiltonian
perturbation norm is strictly smaller than the localizer gap, and spatial Lipschitz continuity of
the localizer gap.

## Main declarations

* `Papers.arxiv_2307_08374.l2_opNorm_kronecker_right_of_hermitian_unitary`: invariance of the
  $L^2$ operator norm under right Kronecker product with a Hermitian unitary matrix.
* `Papers.arxiv_2307_08374.norm_spectralLocalizer_sub`: exact identity
  $\|L_{\lambda}(\mathbf{X}, H_1) - L_{\lambda}(\mathbf{X}, H_2)\| = \|H_1 - H_2\|$.
* `Papers.arxiv_2307_08374.abs_minAbsEigenvalue_sub_le_norm`: Weyl perturbation inequality for
  the minimum absolute eigenvalue of Hermitian matrices.
* `Papers.arxiv_2307_08374.abs_localizerGap_sub_le_norm_localizer_sub`,
  `Papers.arxiv_2307_08374.abs_localizerGap_sub_le_norm_deltaH`: perturbation bounds
  $|\mu^C_{\lambda}(\mathbf{X}, H_1) - \mu^C_{\lambda}(\mathbf{X}, H_2)| \le \|H_1 - H_2\|$.
* `Papers.arxiv_2307_08374.signature_eq_of_norm_sub_lt_minAbsEigenvalue`: signature invariance
  of Hermitian matrices under perturbations strictly smaller than `minAbsEigenvalue`.
* `Papers.arxiv_2307_08374.norm_chernLocalizer2D_sub`: exact operator-norm identity for the
  $2$-dimensional Pauli block localizer.
* `Papers.arxiv_2307_08374.localChernNumber_eq_of_norm_sub_lt`: invariance of the local Chern
  marker $C^L_{(x,y,E)}$ under Hamiltonian perturbations with
  $\|\Delta H\| < \mu^C_{(x,y,E)}(X, Y, H_0)$.
* `Papers.arxiv_2307_08374.perturbedNonlinearHamiltonian`,
  `Papers.arxiv_2307_08374.deltaNonlinearHamiltonian`: perturbed nonlinear Hamiltonian
  $H_{\mathrm{pert}}(w) = H_{\mathrm{NL}}(\boldsymbol{\psi}_w) + w \delta H$ and total change
  $\Delta H(w) = H_{\mathrm{pert}}(w) - H_{\mathrm{pert}}(0)$.
* `Papers.arxiv_2307_08374.abs_localizerGap_sub_spatial_le`,
  `Papers.arxiv_2307_08374.continuous_localizerGap_spatial`,
  `Papers.arxiv_2307_08374.chernLocalizerGap2D_eq_localizerGap`,
  `Papers.arxiv_2307_08374.continuous_chernLocalizerGap2D_spatial`: spatial Lipschitz bounds and
  continuity of the localizer gap.

## Source correspondence

* `manuscript_v0.tex`, `eq:H_pert` (lines 383–387),
  Eqs. (8)–(12) (lines 391–429), `arXiv:2307.08374v1`.

## Formalization Notes

* Replaces the non-strict inequality $\le$ in Eq. (12) with strict inequality $<$; see
  `Papers.arxiv_2307_08374.eq12_nonstrict_counterexample` in
  `Papers/arxiv_2307_08374/TopologicalProtection.lean` and `README.md#formalization-notes`.
-/

public section

open Matrix Complex
open scoped Kronecker Matrix.Norms.L2Operator

namespace Papers.arxiv_2307_08374

private lemma norm_sq_euclideanSpace {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) :
    ‖x‖ ^ 2 = ∑ i : ι, ‖x.ofLp i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma norm_sq_ofLp_eq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖(EuclideanSpace.equiv ι ℂ).symm v‖ ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 := by
  rw [norm_sq_euclideanSpace]
  rfl

private lemma mulVec_kronecker_one_apply {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℂ) (z : n × m → ℂ) (i : n) (b : m) :
    ((A ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ z) (i, b) = (A *ᵥ fun j ↦ z (j, b)) i := by
  change (∑ p : n × m, (A ⊗ₖ (1 : Matrix m m ℂ)) (i, b) p * z p) = ∑ j : n, A i j * z (j, b)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrow : (∑ c : m, (A ⊗ₖ (1 : Matrix m m ℂ)) (i, b) (j, c) * z (j, c)) =
      ∑ c : m, if b = c then A i j * z (j, c) else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change A i j * (1 : Matrix m m ℂ) b c * z (j, c) = if b = c then A i j * z (j, c) else 0
    simp [Matrix.one_apply]
  rw [hrow]
  simp

private lemma mulVec_one_kronecker_apply {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (Γ : Matrix m m ℂ) (z : n × m → ℂ) (i : n) (b : m) :
    (((1 : Matrix n n ℂ) ⊗ₖ Γ) *ᵥ z) (i, b) = (Γ *ᵥ fun c ↦ z (i, c)) b := by
  change (∑ p : n × m, ((1 : Matrix n n ℂ) ⊗ₖ Γ) (i, b) p * z p) = ∑ c : m, Γ b c * z (i, c)
  rw [Fintype.sum_prod_type,
    Finset.sum_comm (f := fun j c ↦ ((1 : Matrix n n ℂ) ⊗ₖ Γ) (i, b) (j, c) * z (j, c))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hrow : (∑ j : n, ((1 : Matrix n n ℂ) ⊗ₖ Γ) (i, b) (j, c) * z (j, c)) =
      ∑ j : n, if i = j then Γ b c * z (j, c) else 0 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (1 : Matrix n n ℂ) i j * Γ b c * z (j, c) = if i = j then Γ b c * z (j, c) else 0
    simp [Matrix.one_apply]
  rw [hrow]
  simp

private lemma norm_sq_mulVec_unitary_eq {m : Type*} [Fintype m] [DecidableEq m]
    {Γ : Matrix m m ℂ} (hΓ_herm : Γ.IsHermitian) (hΓ_sq : Γ * Γ = 1) (w : m → ℂ) :
    ∑ b : m, ‖(Γ *ᵥ w) b‖ ^ 2 = ∑ b : m, ‖w b‖ ^ 2 := by
  have hunit : Γᴴ * Γ = 1 := by
    rw [hΓ_herm.eq, hΓ_sq]
  have hsum : (∑ b : m, star ((Γ *ᵥ w) b) * (Γ *ᵥ w) b) = ∑ b : m, star (w b) * w b := by
    have hdot : ∑ b : m, star ((Γ *ᵥ w) b) * (Γ *ᵥ w) b =
        star (Γ *ᵥ w) ⬝ᵥ (Γ *ᵥ w) := rfl
    rw [hdot, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hunit,
      Matrix.vecMul_one]
    rfl
  have hre := congrArg Complex.re hsum
  have hconj_norm : ∀ z : ℂ, ((starRingEnd ℂ) z * z).re = ‖z‖ ^ 2 := by
    intro z
    rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [Complex.re_sum, Complex.star_def, hconj_norm] at hre
  exact hre

private lemma norm_mulVec_kronecker_one_le {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (A : Matrix n n ℂ) (z : EuclideanSpace ℂ (n × m)) :
    ‖(EuclideanSpace.equiv (n × m) ℂ).symm ((A ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ z.ofLp)‖ ≤
      ‖A‖ * ‖z‖ := by
  have hnonneg_l : 0 ≤ ‖(EuclideanSpace.equiv (n × m) ℂ).symm
      ((A ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ z.ofLp)‖ := norm_nonneg _
  have hnonneg_r : 0 ≤ ‖A‖ * ‖z‖ := mul_nonneg (norm_nonneg A) (norm_nonneg z)
  rw [← sq_le_sq₀ hnonneg_l hnonneg_r]
  rw [norm_sq_ofLp_eq, mul_pow, norm_sq_euclideanSpace, Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  rw [Finset.sum_comm
    (f := fun i b ↦ ‖((A ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ z.ofLp) (i, b)‖ ^ 2)]
  rw [Finset.sum_comm (f := fun i b ↦ ‖z.ofLp (i, b)‖ ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  let zb : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm (fun i ↦ z.ofLp (i, b))
  have hslice : ∑ i : n, ‖((A ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ z.ofLp) (i, b)‖ ^ 2 =
      ‖(EuclideanSpace.equiv n ℂ).symm (A *ᵥ zb.ofLp)‖ ^ 2 := by
    rw [norm_sq_ofLp_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mulVec_kronecker_one_apply]
    rfl
  rw [hslice]
  have hzb : ∑ i : n, ‖z.ofLp (i, b)‖ ^ 2 = ‖zb‖ ^ 2 := (norm_sq_ofLp_eq _).symm
  rw [hzb, ← mul_pow]
  have h0 : 0 ≤ ‖(EuclideanSpace.equiv n ℂ).symm (A *ᵥ zb.ofLp)‖ := norm_nonneg _
  have h1 : 0 ≤ ‖A‖ * ‖zb‖ := mul_nonneg (norm_nonneg A) (norm_nonneg zb)
  exact (sq_le_sq₀ h0 h1).mpr (A.l2_opNorm_mulVec zb)

private lemma norm_mulVec_one_kronecker_eq {n m : Type*} [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] {Γ : Matrix m m ℂ} (hΓ_herm : Γ.IsHermitian)
    (hΓ_sq : Γ * Γ = 1) (z : EuclideanSpace ℂ (n × m)) :
    ‖(EuclideanSpace.equiv (n × m) ℂ).symm (((1 : Matrix n n ℂ) ⊗ₖ Γ) *ᵥ z.ofLp)‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_ofLp_eq, norm_sq_euclideanSpace,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : ∑ b : m, ‖(((1 : Matrix n n ℂ) ⊗ₖ Γ) *ᵥ z.ofLp) (i, b)‖ ^ 2 =
      ∑ b : m, ‖(Γ *ᵥ fun c ↦ z.ofLp (i, c)) b‖ ^ 2 := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [mulVec_one_kronecker_apply]
  rw [hrow, norm_sq_mulVec_unitary_eq hΓ_herm hΓ_sq]

/-- Right Kronecker product with a Hermitian involutory matrix `Γ` preserves the `L^2` operator
norm: `‖A ⊗ Γ‖ = ‖A‖`. -/
theorem l2_opNorm_kronecker_right_of_hermitian_unitary {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] [Nonempty m] (A : Matrix n n ℂ)
    {Γ : Matrix m m ℂ} (hΓ_herm : Γ.IsHermitian) (hΓ_sq : Γ * Γ = 1) :
    ‖A ⊗ₖ Γ‖ = ‖A‖ := by
  have hdecomp : A ⊗ₖ Γ = (A ⊗ₖ (1 : Matrix m m ℂ)) * ((1 : Matrix n n ℂ) ⊗ₖ Γ) := by
    rw [← mul_kronecker_mul, mul_one, one_mul]
  apply le_antisymm
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun z ↦ ?_
    change ‖(EuclideanSpace.equiv (n × m) ℂ).symm ((A ⊗ₖ Γ) *ᵥ z.ofLp)‖ ≤ ‖A‖ * ‖z‖
    rw [hdecomp, ← mulVec_mulVec]
    let w : EuclideanSpace ℂ (n × m) :=
      (EuclideanSpace.equiv (n × m) ℂ).symm (((1 : Matrix n n ℂ) ⊗ₖ Γ) *ᵥ z.ofLp)
    calc
      ‖(EuclideanSpace.equiv (n × m) ℂ).symm ((A ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ w.ofLp)‖
          ≤ ‖A‖ * ‖w‖ := norm_mulVec_kronecker_one_le A w
      _ = ‖A‖ * ‖z‖ := by rw [norm_mulVec_one_kronecker_eq hΓ_herm hΓ_sq z]
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (A ⊗ₖ Γ)) fun x ↦ ?_
    let b₀ : m := Classical.arbitrary m
    let z : EuclideanSpace ℂ (n × m) :=
      (EuclideanSpace.equiv (n × m) ℂ).symm (fun p ↦ if p.2 = b₀ then x.ofLp p.1 else 0)
    have hz_norm : ‖z‖ = ‖x‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_ofLp_eq, norm_sq_euclideanSpace,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (∑ b : m, ‖if b = b₀ then x.ofLp i else 0‖ ^ 2) = ‖x.ofLp i‖ ^ 2
      have hsplit : ∀ b : m, ‖if b = b₀ then x.ofLp i else 0‖ ^ 2 =
          if b = b₀ then ‖x.ofLp i‖ ^ 2 else 0 := by
        intro b; split_ifs <;> simp
      simp_rw [hsplit]
      simp [Finset.sum_ite_eq']
    have hAz_norm :
        ‖(EuclideanSpace.equiv (n × m) ℂ).symm ((A ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ z.ofLp)‖ =
          ‖(EuclideanSpace.equiv n ℂ).symm (A *ᵥ x.ofLp)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_ofLp_eq, norm_sq_ofLp_eq,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsum_b :
          (∑ b : m, ‖((A ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ z.ofLp) (i, b)‖ ^ 2) =
            ∑ b : m, if b = b₀ then ‖(A *ᵥ x.ofLp) i‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [mulVec_kronecker_one_apply]
        by_cases hb : b = b₀
        · subst hb
          simp [z]
        · have hzero_vec : (fun j ↦ z.ofLp (j, b)) = 0 := by
            ext j; simp [z, hb]
          simp [hb, hzero_vec]
      rw [hsum_b]
      simp
    let y : EuclideanSpace ℂ (n × m) :=
      (EuclideanSpace.equiv (n × m) ℂ).symm (((1 : Matrix n n ℂ) ⊗ₖ Γ) *ᵥ z.ofLp)
    have hy_norm : ‖y‖ = ‖x‖ := by
      rw [norm_mulVec_one_kronecker_eq hΓ_herm hΓ_sq z, hz_norm]
    have hAy_eq : (A ⊗ₖ Γ) *ᵥ y.ofLp = (A ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ z.ofLp := by
      change (A ⊗ₖ Γ) *ᵥ (((1 : Matrix n n ℂ) ⊗ₖ Γ) *ᵥ z.ofLp) = _
      rw [mulVec_mulVec, hdecomp, Matrix.mul_assoc, ← mul_kronecker_mul, one_mul, hΓ_sq,
        one_kronecker_one, Matrix.mul_one]
    change ‖(EuclideanSpace.equiv n ℂ).symm (A *ᵥ x.ofLp)‖ ≤ ‖A ⊗ₖ Γ‖ * ‖x‖
    rw [← hAz_norm, ← hy_norm]
    have hvec :
        (EuclideanSpace.equiv (n × m) ℂ).symm ((A ⊗ₖ (1 : Matrix m m ℂ)) *ᵥ z.ofLp) =
          (EuclideanSpace.equiv (n × m) ℂ).symm ((A ⊗ₖ Γ) *ᵥ y.ofLp) := by
      rw [hAy_eq]
    rw [hvec]
    exact (A ⊗ₖ Γ).l2_opNorm_mulVec y

/-- The operator norm of the change in the spectral localizer equals the operator norm of the
change in the Hamiltonian: `‖L_λ(X, H₁) - L_λ(X, H₂)‖ = ‖H₁ - H₂‖`. -/
theorem norm_spectralLocalizer_sub {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]
    [DecidableEq m] [Nonempty m] {d : ℕ} (κ : ℝ) (X : Fin d → Matrix ι ι ℂ)
    (H₁ H₂ : Matrix ι ι ℂ) {Γ : Fin (d + 1) → Matrix m m ℂ} (hΓ : IsCliffordMatrices Γ)
    (x : Fin d → ℝ) (E : ℝ) :
    ‖spectralLocalizer κ X H₁ Γ x E - spectralLocalizer κ X H₂ Γ x E‖ = ‖H₁ - H₂‖ := by
  rw [spectralLocalizer_sub_hamiltonian]
  exact l2_opNorm_kronecker_right_of_hermitian_unitary (H₁ - H₂)
    (hΓ.isHermitian (Fin.last d)) (hΓ.mul_self (Fin.last d))

/-- Weyl perturbation inequality for the minimum absolute eigenvalue of Hermitian matrices:
`|minAbsEigenvalue hA - minAbsEigenvalue hB| ≤ ‖A - B‖`. -/
theorem abs_minAbsEigenvalue_sub_le_norm {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    |minAbsEigenvalue hA - minAbsEigenvalue hB| ≤ ‖A - B‖ := by
  have heig : ∀ i : n, |hA.eigenvalues i - hB.eigenvalues i| ≤ ‖A - B‖ := by
    intro i
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
    have hi : e (e.symm i) = i := e.apply_symm_apply i
    rw [← hi, hA.eigenvalues_apply_equivOfCardEq, hB.eigenvalues_apply_equivOfCardEq]
    exact hA.abs_eigenvalues₀_sub_le_norm hB (e.symm i)
  have h1 : minAbsEigenvalue hA ≤ minAbsEigenvalue hB + ‖A - B‖ := by
    obtain ⟨i, _, hi⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ |hB.eigenvalues i|)
    have htri :
        |hA.eigenvalues i| ≤ |hB.eigenvalues i| + |hA.eigenvalues i - hB.eigenvalues i| := by
      have hsub : hA.eigenvalues i = hB.eigenvalues i + (hA.eigenvalues i - hB.eigenvalues i) := by
        ring
      calc |hA.eigenvalues i|
          = |hB.eigenvalues i + (hA.eigenvalues i - hB.eigenvalues i)| := by
              conv_lhs => rw [hsub]
        _ ≤ |hB.eigenvalues i| + |hA.eigenvalues i - hB.eigenvalues i| := abs_add_le _ _
    have hB_eq : minAbsEigenvalue hB = |hB.eigenvalues i| := hi
    linarith [minAbsEigenvalue_le_abs_eigenvalues hA i, heig i]
  have h2 : minAbsEigenvalue hB ≤ minAbsEigenvalue hA + ‖A - B‖ := by
    obtain ⟨i, _, hi⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i ↦ |hA.eigenvalues i|)
    have htri :
        |hB.eigenvalues i| ≤ |hA.eigenvalues i| + |hA.eigenvalues i - hB.eigenvalues i| := by
      have hsub : hB.eigenvalues i = hA.eigenvalues i - (hA.eigenvalues i - hB.eigenvalues i) := by
        ring
      calc |hB.eigenvalues i|
          = |hA.eigenvalues i - (hA.eigenvalues i - hB.eigenvalues i)| := by
              conv_lhs => rw [hsub]
        _ ≤ |hA.eigenvalues i| + |hA.eigenvalues i - hB.eigenvalues i| := abs_sub _ _
    have hA_eq : minAbsEigenvalue hA = |hA.eigenvalues i| := hi
    linarith [minAbsEigenvalue_le_abs_eigenvalues hB i, heig i]
  rw [abs_le]
  constructor <;> linarith

/-- Perturbation bound on the localizer gap in terms of the spectral localizer perturbation:
`|μ^C_λ(X, H₁) - μ^C_λ(X, H₂)| ≤ ‖L_λ(X, H₁) - L_λ(X, H₂)‖`. -/
theorem abs_localizerGap_sub_le_norm_localizer_sub {ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype m] [DecidableEq m] [Nonempty m] {d : ℕ} (κ : ℝ)
    {X : Fin d → Matrix ι ι ℂ} {H₁ H₂ : Matrix ι ι ℂ} {Γ : Fin (d + 1) → Matrix m m ℂ}
    (hX : ∀ j, (X j).IsHermitian) (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hΓ : IsCliffordMatrices Γ) (x : Fin d → ℝ) (E : ℝ) :
    |localizerGap κ hX hH₁ hΓ x E - localizerGap κ hX hH₂ hΓ x E| ≤
      ‖spectralLocalizer κ X H₁ Γ x E - spectralLocalizer κ X H₂ Γ x E‖ :=
  abs_minAbsEigenvalue_sub_le_norm
    (isHermitian_spectralLocalizer κ hX hH₁ hΓ x E)
    (isHermitian_spectralLocalizer κ hX hH₂ hΓ x E)

/-- Perturbation bound on the localizer gap in terms of the Hamiltonian perturbation `ΔH = H₁ - H₂`:
`|μ^C_λ(X, H₁) - μ^C_λ(X, H₂)| ≤ ‖H₁ - H₂‖`. -/
theorem abs_localizerGap_sub_le_norm_deltaH {ι m : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] [Fintype m] [DecidableEq m] [Nonempty m] {d : ℕ} (κ : ℝ)
    {X : Fin d → Matrix ι ι ℂ} {H₁ H₂ : Matrix ι ι ℂ} {Γ : Fin (d + 1) → Matrix m m ℂ}
    (hX : ∀ j, (X j).IsHermitian) (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian)
    (hΓ : IsCliffordMatrices Γ) (x : Fin d → ℝ) (E : ℝ) :
    |localizerGap κ hX hH₁ hΓ x E - localizerGap κ hX hH₂ hΓ x E| ≤ ‖H₁ - H₂‖ := by
  calc
    |localizerGap κ hX hH₁ hΓ x E - localizerGap κ hX hH₂ hΓ x E|
        ≤ ‖spectralLocalizer κ X H₁ Γ x E - spectralLocalizer κ X H₂ Γ x E‖ :=
          abs_localizerGap_sub_le_norm_localizer_sub κ hX hH₁ hH₂ hΓ x E
    _ = ‖H₁ - H₂‖ := norm_spectralLocalizer_sub κ X H₁ H₂ hΓ x E

/-- If the operator norm of a Hermitian perturbation `B - A` is strictly less than
`minAbsEigenvalue hA`, then `A` and `B` have identical matrix signatures. -/
theorem signature_eq_of_norm_sub_lt_minAbsEigenvalue {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A B : Matrix n n ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hpert : ‖B - A‖ < minAbsEigenvalue hA) :
    hB.signature = hA.signature := by
  rw [hB.signature_def, hA.signature_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hi : e (e.symm i) = i := e.apply_symm_apply i
  have hdiff : |hB.eigenvalues i - hA.eigenvalues i| ≤ ‖B - A‖ := by
    rw [← hi, hB.eigenvalues_apply_equivOfCardEq, hA.eigenvalues_apply_equivOfCardEq]
    exact hB.abs_eigenvalues₀_sub_le_norm hA (e.symm i)
  have hgap : ‖B - A‖ < |hA.eigenvalues i| :=
    lt_of_lt_of_le hpert (minAbsEigenvalue_le_abs_eigenvalues hA i)
  have habs := abs_lt.mp (lt_of_le_of_lt hdiff hgap)
  rcases lt_trichotomy (hA.eigenvalues i) 0 with hlt | heq | hgt
  · rw [abs_of_neg hlt] at habs
    have hBi_neg : hB.eigenvalues i < 0 := by linarith
    have hnotA : ¬ 0 < hA.eigenvalues i := not_lt.mpr hlt.le
    have hnotB : ¬ 0 < hB.eigenvalues i := not_lt.mpr hBi_neg.le
    simp [hnotA, hnotB, hlt, hBi_neg]
  · rw [heq, abs_zero] at hgap
    linarith [norm_nonneg (B - A)]
  · rw [abs_of_pos hgt] at habs
    have hBi_pos : 0 < hB.eigenvalues i := by linarith
    simp [hgt, hBi_pos]

private lemma norm_submatrix_equiv {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] (M : Matrix m m ℂ) (e : n ≃ m) :
    ‖M.submatrix e e‖ = ‖M‖ := by
  have heq : ∀ x : EuclideanSpace ℂ n,
      ‖(EuclideanSpace.equiv n ℂ).symm ((M.submatrix e e) *ᵥ x.ofLp)‖ =
        ‖(EuclideanSpace.equiv m ℂ).symm
          (M *ᵥ ((EuclideanSpace.equiv m ℂ).symm (fun j ↦ x.ofLp (e.symm j))).ofLp)‖ := by
    intro x
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_ofLp_eq, norm_sq_ofLp_eq]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    simp only [mulVec, dotProduct, submatrix_apply]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp
  have hnorm_in : ∀ x : EuclideanSpace ℂ n,
      ‖(EuclideanSpace.equiv m ℂ).symm (fun j ↦ x.ofLp (e.symm j))‖ = ‖x‖ := by
    intro x
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_ofLp_eq, norm_sq_euclideanSpace]
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  apply le_antisymm
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun x ↦ ?_
    change ‖(EuclideanSpace.equiv n ℂ).symm ((M.submatrix e e) *ᵥ x.ofLp)‖ ≤ ‖M‖ * ‖x‖
    rw [heq x, ← hnorm_in x]
    exact M.l2_opNorm_mulVec _
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (M.submatrix e e)) fun y ↦ ?_
    let x : EuclideanSpace ℂ n := (EuclideanSpace.equiv n ℂ).symm (fun i ↦ y.ofLp (e i))
    have hx_norm : ‖x‖ = ‖y‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_ofLp_eq, norm_sq_euclideanSpace]
      rw [← e.sum_comp]
    have hy_in :
        (EuclideanSpace.equiv m ℂ).symm (fun j ↦ x.ofLp (e.symm j)) = y := by
      ext j
      simp [x]
    change ‖(EuclideanSpace.equiv m ℂ).symm (M *ᵥ y.ofLp)‖ ≤ ‖M.submatrix e e‖ * ‖y‖
    have hstep := (M.submatrix e e).l2_opNorm_mulVec x
    rw [heq x, hy_in, hx_norm] at hstep
    exact hstep

/-- Operator norm of the difference between two `2`-dimensional block spectral localizers equals
`‖H₁ - H₂‖`. -/
theorem norm_chernLocalizer2D_sub {ι : Type*} [Fintype ι] [DecidableEq ι] (κ : ℝ)
    (X Y H₁ H₂ : Matrix ι ι ℂ) (x y E : ℝ) :
    ‖chernLocalizer2D κ X Y H₁ x y E - chernLocalizer2D κ X Y H₂ x y E‖ = ‖H₁ - H₂‖ := by
  have hsub : chernLocalizer2D κ X Y H₁ x y E - chernLocalizer2D κ X Y H₂ x y E =
      (spectralLocalizer κ ![X, Y] H₁ pauliClifford ![x, y] E -
        spectralLocalizer κ ![X, Y] H₂ pauliClifford ![x, y] E).submatrix
        (sumEquivProdFinTwo ι) (sumEquivProdFinTwo ι) := by
    rw [chernLocalizer2D_eq_reindex_spectralLocalizer,
      chernLocalizer2D_eq_reindex_spectralLocalizer]
    ext u v
    simp [submatrix_apply]
  rw [hsub, norm_submatrix_equiv]
  exact norm_spectralLocalizer_sub κ ![X, Y] H₁ H₂ isCliffordMatrices_pauli ![x, y] E

/-- Topological protection of the local Chern marker: if `‖H_pert - H₀‖` is strictly smaller than
the unperturbed localizer gap `μ^C_{(x,y,E)}(X, Y, H₀)`, then `C^L_{(x,y,E)}` is unchanged. -/
theorem localChernNumber_eq_of_norm_sub_lt {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (κ : ℝ) {X Y H₀ H_pert : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hH₀ : H₀.IsHermitian) (hH_pert : H_pert.IsHermitian) (x y E : ℝ)
    (hpert : ‖H_pert - H₀‖ < minAbsEigenvalue (isHermitian_chernLocalizer2D κ hX hY hH₀ x y E)) :
    localChernNumber κ hX hY hH_pert x y E = localChernNumber κ hX hY hH₀ x y E := by
  rw [localChernNumber_def, localChernNumber_def]
  congr 2
  refine signature_eq_of_norm_sub_lt_minAbsEigenvalue
    (isHermitian_chernLocalizer2D κ hX hY hH₀ x y E)
    (isHermitian_chernLocalizer2D κ hX hY hH_pert x y E) ?_
  rw [norm_chernLocalizer2D_sub]
  exact hpert

/-- Perturbed nonlinear Hamiltonian `H_pert(w) = H_NL(ψ_w) + w • δH` for perturbation strength
`w : ℝ` and Hermitian perturbation matrix `δH`. -/
def perturbedNonlinearHamiltonian {ι : Type*} (H_NL : (ι → ℂ) → Matrix ι ι ℂ)
    (ψ : ℝ → ι → ℂ) (δH : Matrix ι ι ℂ) (w : ℝ) : Matrix ι ι ℂ :=
  H_NL (ψ w) + (w : ℂ) • δH

/-- Change in the nonlinear Hamiltonian `ΔH(w) = H_pert(w) - H_pert(0)`. -/
def deltaNonlinearHamiltonian {ι : Type*} (H_NL : (ι → ℂ) → Matrix ι ι ℂ)
    (ψ : ℝ → ι → ℂ) (δH : Matrix ι ι ℂ) (w : ℝ) : Matrix ι ι ℂ :=
  perturbedNonlinearHamiltonian H_NL ψ δH w - perturbedNonlinearHamiltonian H_NL ψ δH 0

/-- At `w = 0`, `perturbedNonlinearHamiltonian` reduces to `H_NL (ψ 0)`. -/
@[simp]
theorem perturbedNonlinearHamiltonian_zero {ι : Type*} (H_NL : (ι → ℂ) → Matrix ι ι ℂ)
    (ψ : ℝ → ι → ℂ) (δH : Matrix ι ι ℂ) :
    perturbedNonlinearHamiltonian H_NL ψ δH 0 = H_NL (ψ 0) := by
  simp [perturbedNonlinearHamiltonian]

/-- Unfolding lemma for `deltaNonlinearHamiltonian`. -/
@[simp]
theorem deltaNonlinearHamiltonian_eq {ι : Type*} (H_NL : (ι → ℂ) → Matrix ι ι ℂ)
    (ψ : ℝ → ι → ℂ) (δH : Matrix ι ι ℂ) (w : ℝ) :
    deltaNonlinearHamiltonian H_NL ψ δH w = H_NL (ψ w) + (w : ℂ) • δH - H_NL (ψ 0) := by
  simp [deltaNonlinearHamiltonian, perturbedNonlinearHamiltonian]

/-- Hermiticity of `perturbedNonlinearHamiltonian` when `H_NL (ψ w)` and `δH` are Hermitian. -/
theorem isHermitian_perturbedNonlinearHamiltonian {ι : Type*}
    {H_NL : (ι → ℂ) → Matrix ι ι ℂ} {ψ : ℝ → ι → ℂ} {δH : Matrix ι ι ℂ} {w : ℝ}
    (hH : (H_NL (ψ w)).IsHermitian) (hδH : δH.IsHermitian) :
    (perturbedNonlinearHamiltonian H_NL ψ δH w).IsHermitian := by
  refine hH.add ?_
  ext i j
  simp only [conjTranspose_apply]
  change star ((w : ℂ) * δH j i) = (w : ℂ) * δH i j
  have h1 : star (δH j i) = δH i j := congrFun₂ hδH i j
  rw [star_mul', h1, Complex.star_def, Complex.conj_ofReal]

/-- Spatial perturbation bound for the `d`-dimensional localizer gap:
`|μ^C_{(x, E)}(X, H) - μ^C_{(x', E)}(X, H)| ≤ |κ| * ∑ j, |x j - x' j|`. -/
theorem abs_localizerGap_sub_spatial_le {ι m : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype m] [DecidableEq m] [Nonempty m] {d : ℕ} (κ : ℝ) {X : Fin d → Matrix ι ι ℂ}
    {H : Matrix ι ι ℂ} {Γ : Fin (d + 1) → Matrix m m ℂ} (hX : ∀ j, (X j).IsHermitian)
    (hH : H.IsHermitian) (hΓ : IsCliffordMatrices Γ) (x x' : Fin d → ℝ) (E : ℝ) :
    |localizerGap κ hX hH hΓ x E - localizerGap κ hX hH hΓ x' E| ≤
      |κ| * ∑ j : Fin d, |x j - x' j| := by
  have hdiff : spectralLocalizer κ X H Γ x E - spectralLocalizer κ X H Γ x' E =
      ∑ j : Fin d,
        ((((κ * (x' j - x j) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) ⊗ₖ Γ j.castSucc) := by
    rw [spectralLocalizer_def, spectralLocalizer_def, add_sub_add_right_eq_sub,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ext ⟨i₁, b₁⟩ ⟨i₂, b₂⟩
    simp [kroneckerMap_apply]
    ring
  calc
    |localizerGap κ hX hH hΓ x E - localizerGap κ hX hH hΓ x' E|
        ≤ ‖spectralLocalizer κ X H Γ x E - spectralLocalizer κ X H Γ x' E‖ :=
          abs_minAbsEigenvalue_sub_le_norm
            (isHermitian_spectralLocalizer κ hX hH hΓ x E)
            (isHermitian_spectralLocalizer κ hX hH hΓ x' E)
    _ = ‖∑ j : Fin d,
          ((((κ * (x' j - x j) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) ⊗ₖ Γ j.castSucc)‖ := by
          rw [hdiff]
    _ ≤ ∑ j : Fin d,
          ‖(((κ * (x' j - x j) : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) ⊗ₖ Γ j.castSucc‖ :=
          norm_sum_le _ _
    _ = ∑ j : Fin d, |κ| * |x j - x' j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [l2_opNorm_kronecker_right_of_hermitian_unitary _
            (hΓ.isHermitian j.castSucc) (hΓ.mul_self j.castSucc),
            norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            abs_sub_comm]
    _ = |κ| * ∑ j : Fin d, |x j - x' j| := (Finset.mul_sum _ _ _).symm

/-- Continuity of the `d`-dimensional `localizerGap` with respect to the spatial probe coordinate
`x : Fin d → ℝ`. -/
theorem continuous_localizerGap_spatial {ι m : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype m] [DecidableEq m] [Nonempty m] {d : ℕ} (κ : ℝ) {X : Fin d → Matrix ι ι ℂ}
    {H : Matrix ι ι ℂ} {Γ : Fin (d + 1) → Matrix m m ℂ} (hX : ∀ j, (X j).IsHermitian)
    (hH : H.IsHermitian) (hΓ : IsCliffordMatrices Γ) (E : ℝ) :
    Continuous fun x : Fin d → ℝ ↦ localizerGap κ hX hH hΓ x E := by
  let L : NNReal := ⟨|κ| * (d : ℝ), mul_nonneg (abs_nonneg κ) (Nat.cast_nonneg d)⟩
  have hlip : LipschitzWith L (fun x : Fin d → ℝ ↦ localizerGap κ hX hH hΓ x E) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro x x'
    rw [Real.norm_eq_abs]
    calc
      |localizerGap κ hX hH hΓ x E - localizerGap κ hX hH hΓ x' E|
          ≤ |κ| * ∑ j : Fin d, |x j - x' j| :=
            abs_localizerGap_sub_spatial_le κ hX hH hΓ x x' E
      _ ≤ |κ| * ∑ _j : Fin d, ‖x - x'‖ := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (abs_nonneg κ)
            simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - x') j
      _ = (L : ℝ) * ‖x - x'‖ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            change |κ| * ((d : ℝ) * ‖x - x'‖) = (|κ| * (d : ℝ)) * ‖x - x'‖
            ring
  exact hlip.continuous

/-- The `2`-dimensional `chernLocalizerGap2D` agrees with the `d = 2` Pauli `localizerGap`. -/
theorem chernLocalizerGap2D_eq_localizerGap {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (κ : ℝ) {X Y H : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (x y E : ℝ) :
    chernLocalizerGap2D κ hX hY hH x y E =
      localizerGap κ (X := ![X, Y])
        (fun j ↦ by
          fin_cases j
          · exact hX
          · exact hY)
        hH isCliffordMatrices_pauli ![x, y] E := by
  have hXY : ∀ j : Fin 2, (![X, Y] j).IsHermitian := fun j ↦ by
    fin_cases j
    · exact hX
    · exact hY
  let hL_chern := isHermitian_chernLocalizer2D κ hX hY hH x y E
  let hL_spec := isHermitian_spectralLocalizer κ hXY hH isCliffordMatrices_pauli ![x, y] E
  let eqv := Matrix.reindexAlgEquiv ℝ ℂ (sumEquivProdFinTwo ι).symm
  have hspec_eq : spectrum ℝ (chernLocalizer2D κ X Y H x y E) =
      spectrum ℝ (spectralLocalizer κ ![X, Y] H pauliClifford ![x, y] E) := by
    have hunit_conj :
        chernLocalizer2D κ X Y H x y E =
          eqv (spectralLocalizer κ ![X, Y] H pauliClifford ![x, y] E) := by
      rw [chernLocalizer2D_eq_reindex_spectralLocalizer]
      ext a b
      simp [eqv, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply]
    rw [hunit_conj, AlgEquiv.spectrum_eq eqv]
  rw [chernLocalizerGap2D_def, localizerGap_def, minAbsEigenvalue_def, minAbsEigenvalue_def]
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro p _
    have hmem : hL_spec.eigenvalues p ∈ spectrum ℝ (chernLocalizer2D κ X Y H x y E) := by
      rw [hspec_eq, hL_spec.spectrum_real_eq_range_eigenvalues]
      exact ⟨p, rfl⟩
    rw [hL_chern.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨v, hv⟩ := hmem
    rw [← hv]
    exact Finset.inf'_le _ (Finset.mem_univ v)
  · rw [Finset.le_inf'_iff]
    intro v _
    have hmem :
        hL_chern.eigenvalues v ∈
          spectrum ℝ (spectralLocalizer κ ![X, Y] H pauliClifford ![x, y] E) := by
      rw [← hspec_eq, hL_chern.spectrum_real_eq_range_eigenvalues]
      exact ⟨v, rfl⟩
    rw [hL_spec.spectrum_real_eq_range_eigenvalues] at hmem
    obtain ⟨p, hp⟩ := hmem
    rw [← hp]
    exact Finset.inf'_le _ (Finset.mem_univ p)

/-- Continuity of `chernLocalizerGap2D` in the spatial coordinates `x : Fin 2 → ℝ`. -/
theorem continuous_chernLocalizerGap2D_spatial {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (κ : ℝ) {X Y H : Matrix ι ι ℂ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hH : H.IsHermitian)
    (E : ℝ) :
    Continuous fun x : Fin 2 → ℝ ↦ chernLocalizerGap2D κ hX hY hH (x 0) (x 1) E := by
  have hXY : ∀ j : Fin 2, (![X, Y] j).IsHermitian := fun j ↦ by
    fin_cases j
    · exact hX
    · exact hY
  have heq : (fun x : Fin 2 → ℝ ↦ chernLocalizerGap2D κ hX hY hH (x 0) (x 1) E) =
      fun x : Fin 2 → ℝ ↦ localizerGap κ hXY hH isCliffordMatrices_pauli x E := by
    ext x
    have hx : ![x 0, x 1] = x := by
      ext j; fin_cases j <;> rfl
    rw [chernLocalizerGap2D_eq_localizerGap κ hX hY hH (x 0) (x 1) E, hx]
  rw [heq]
  exact continuous_localizerGap_spatial κ hXY hH isCliffordMatrices_pauli E

end Papers.arxiv_2307_08374
