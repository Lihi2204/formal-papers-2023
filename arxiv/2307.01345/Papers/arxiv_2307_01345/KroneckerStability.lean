module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Fekete, Lajos Lóczi, "Linear multistep
   methods with repeated global Richardson extrapolation", arXiv:2307.01345 (v2),
   https://arxiv.org/abs/2307.01345. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Adams
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import PaperLib.Algebra.CentralSimple.ReducedCharpoly
import PaperLib.LinearAlgebra.Matrix.CompanionMatrix
import PaperLib.LinearAlgebra.Charpoly.Minpoly
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Companion Matrix, Kronecker Minimal Polynomial, and Strict Stability

Formalization of the linear-algebraic and spectral results in Section 2 of `arXiv:2307.01345v2`
under standard Lean axioms: the backward-ordered companion matrix $A \in \mathbb{R}^{k \times k}$,
its similarity to the normalized Frobenius companion matrix and exact characteristic polynomial
$\chi_A(\zeta) = \alpha_k^{-1} \rho(\zeta)$, the eigenvalue $1$ of $A$ under consistency, the
strict root condition on $A$ and its equivalence with the root-and-simple-unity condition on
$\rho$, invariance of the minimal polynomial under Kronecker product with the identity matrix
$\mathfrak{M}_{M \otimes I_m} = \mathfrak{M}_M$, the full eigenvalue, algebraic-multiplicity,
minimal-polynomial, and power-boundedness properties of $S = A \otimes I_m$, and verification of
the strict root condition on canonical Adams methods.

## Main declarations

- `Papers.arxiv_2307_01345.paperCompanionMatrix`, `Papers.arxiv_2307_01345.normalizeLMM`,
  `Papers.arxiv_2307_01345.charpoly_companionMatrix`,
  `Papers.arxiv_2307_01345.charpoly_paperCompanionMatrix`: companion matrix $A$, normalized
  rescaling, and exact characteristic polynomial $\chi_A = \alpha_k^{-1} \rho$.
- `Papers.arxiv_2307_01345.paperCompanionMatrix_mulVec_ones_of_isConsistent`,
  `Papers.arxiv_2307_01345.aeval_one_charpoly_paperCompanionMatrix_of_isConsistent`:
  eigenvector $A \mathbf{1} = \mathbf{1}$ and characteristic root $\chi_A(1) = 0$ under
  consistency and $\alpha_k \ne 0$.
- `Papers.arxiv_2307_01345.SatisfiesPaperStrictRootCondition`,
  `Papers.arxiv_2307_01345.satisfiesPaperStrictRootCondition_iff_rhoPoly`,
  `Papers.arxiv_2307_01345.paperCompanionMatrix_powerBounded_of_strictRootCondition`:
  spectral strict root condition on $A$, equivalence with $\rho$, Dahlquist root condition,
  zero-stability, and companion power-boundedness.
- `Papers.arxiv_2307_01345.minpoly_kroneckerMap_one`,
  `Papers.arxiv_2307_01345.eigenvalues_paperCompanionMatrix_kronecker_one_of_strictRootCondition`,
  `Papers.arxiv_2307_01345.rootMultiplicity_one_charpoly_paperCompanionMatrix_kronecker_one`,
  `Papers.arxiv_2307_01345.minpoly_paperCompanionMatrix_kronecker_one_of_strictRootCondition`,
  `Papers.arxiv_2307_01345.kroneckerMap_one_powerBounded_of_strictRootCondition`:
  minimal polynomial invariance $\mathfrak{M}_{M \otimes I_m} = \mathfrak{M}_M$ and spectral /
  power-boundedness properties of $S = A \otimes I_m$.
- `Papers.arxiv_2307_01345.adamsMethod_root_structure`,
  `Papers.arxiv_2307_01345.satisfiesPaperStrictRootCondition_adamsMethod`:
  root structure and strict stability on canonical `LinearMultistep.adamsMethod`.

## Source correspondence

- `FL_ArXiv.tex` (`arXiv:2307.01345v2`):
  - Equation `\eqref{Amatrixdef}` (`FL_ArXiv.tex:167-178`): `paperCompanionMatrix`,
    `paperCompanionMatrix_apply`, `charpoly_paperCompanionMatrix`.
  - Assumption `\boxed{a4}` (`FL_ArXiv.tex:186`): `SatisfiesPaperStrictRootCondition`,
    `satisfiesPaperStrictRootCondition_iff_rhoPoly`, `one_le_steps_of_strictRootCondition`,
    `satisfiesDahlquistRootCondition_of_strictRootCondition`,
    `paperCompanionMatrix_powerBounded_of_strictRootCondition`.
  - Remark 2.1 (`FL_ArXiv.tex:188-190`): `paperCompanionMatrix_mulVec_ones_of_isConsistent`,
    `aeval_one_charpoly_paperCompanionMatrix_of_isConsistent`.
  - Theorem `\label{convergencethm}`, Step 4 (`FL_ArXiv.tex:220-232`):
    `aeval_charpoly_kronecker_one_eq_zero_iff`,
    `eigenvalues_paperCompanionMatrix_kronecker_one_of_strictRootCondition`,
    `rootMultiplicity_one_charpoly_paperCompanionMatrix_kronecker_one`,
    `minpoly_paperCompanionMatrix_kronecker_one_of_strictRootCondition`,
    `satisfiesDahlquistRootCondition_minpoly_paperCompanionMatrix_kronecker_one`,
    `kroneckerMap_one_pow`, `kroneckerMap_one_powerBounded_of_isZeroStable`,
    `kroneckerMap_one_powerBounded_of_strictRootCondition`.
  - Lemma `\label{kroneckerminimal}` (`FL_ArXiv.tex:234-254`): `aeval_kroneckerMap_one`,
    `kroneckerMap_one_eq_zero_iff`, `minpoly_kroneckerMap_one`.
  - Section 2 Adams root condition (`FL_ArXiv.tex:263-272`, Corollary `\label{maincorollary}`):
    `adamsMethod_root_structure`, `satisfiesPaperStrictRootCondition_adamsMethod`,
    `satisfiesPaperStrictRootCondition_adamsBashforth`,
    `satisfiesPaperStrictRootCondition_ab2`, `satisfiesPaperStrictRootCondition_ab3`,
    `satisfiesPaperStrictRootCondition_am2`.

## Formalization notes

None.
-/

public section

open Polynomial LinearMultistep
open scoped Kronecker

namespace Papers.arxiv_2307_01345

section CompanionMatrix

variable {k : ℕ}

/-- Backward-ordered companion matrix $A \in \mathbb{R}^{k \times k}$ of a $k$-step linear
multistep method: top row $(-\alpha_{k-1}/\alpha_k, \dots, -\alpha_0/\alpha_k)$ and lower-left
$(k-1) \times (k-1)$ identity block. -/
noncomputable def paperCompanionMatrix (M : LinearMultistep k) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun r s ↦
    if (r : ℕ) = 0 then -M.alpha (Fin.castSucc (Fin.rev s)) / M.alpha (Fin.last k)
    else if (s : ℕ) + 1 = (r : ℕ) then 1 else 0

/-- Definitional unfolding of `paperCompanionMatrix`. -/
lemma paperCompanionMatrix_def (M : LinearMultistep k) :
    paperCompanionMatrix M = Matrix.of (fun r s : Fin k ↦
      if (r : ℕ) = 0 then -M.alpha (Fin.castSucc (Fin.rev s)) / M.alpha (Fin.last k)
      else if (s : ℕ) + 1 = (r : ℕ) then 1 else 0) := by rfl

/-- Entrywise evaluation of `paperCompanionMatrix`. -/
@[simp, grind =] lemma paperCompanionMatrix_apply (M : LinearMultistep k) (r s : Fin k) :
    paperCompanionMatrix M r s =
      if (r : ℕ) = 0 then -M.alpha (Fin.castSucc (Fin.rev s)) / M.alpha (Fin.last k)
      else if (s : ℕ) + 1 = (r : ℕ) then 1 else 0 := by rfl

/-- Rescaling of a $k$-step linear multistep method by its leading coefficient $\alpha_k$,
dividing both $\alpha_j$ and $\beta_j$ by $\alpha_k$. -/
noncomputable def normalizeLMM (M : LinearMultistep k) : LinearMultistep k :=
  ⟨fun j ↦ M.alpha j / M.alpha (Fin.last k), fun j ↦ M.beta j / M.alpha (Fin.last k)⟩

/-- Definitional unfolding of `normalizeLMM`. -/
lemma normalizeLMM_def (M : LinearMultistep k) :
    normalizeLMM M =
      ⟨fun j ↦ M.alpha j / M.alpha (Fin.last k), fun j ↦ M.beta j / M.alpha (Fin.last k)⟩ := by
  rfl

/-- Leading-rescaled $\alpha$-coefficients of `normalizeLMM M`. -/
@[simp, grind =] lemma normalizeLMM_alpha (M : LinearMultistep k) (j : Fin (k + 1)) :
    (normalizeLMM M).alpha j = M.alpha j / M.alpha (Fin.last k) := by rfl

/-- Leading-rescaled $\beta$-coefficients of `normalizeLMM M`. -/
@[simp, grind =] lemma normalizeLMM_beta (M : LinearMultistep k) (j : Fin (k + 1)) :
    (normalizeLMM M).beta j = M.beta j / M.alpha (Fin.last k) := by rfl

/-- When $\alpha_k \ne 0$, the rescaled method `normalizeLMM M` is normalized. -/
theorem isNormalized_normalizeLMM {M : LinearMultistep k} (hαk : M.alpha (Fin.last k) ≠ 0) :
    (normalizeLMM M).IsNormalized := by
  rw [isNormalized_iff, normalizeLMM_alpha, div_self hαk]

/-- Any already-normalized linear multistep method is fixed by `normalizeLMM`. -/
theorem normalizeLMM_eq_self_of_isNormalized {M : LinearMultistep k}
    (hnorm : M.IsNormalized) : normalizeLMM M = M := by
  have h1 : M.alpha (Fin.last k) = 1 := isNormalized_iff.mp hnorm
  cases M; simp_all [normalizeLMM_def]

/-- First generating polynomial of `normalizeLMM M`:
$\rho_{\mathrm{norm}}(\zeta) = \alpha_k^{-1} \rho(\zeta)$. -/
theorem rhoPoly_normalizeLMM (M : LinearMultistep k) :
    (normalizeLMM M).rhoPoly = C (M.alpha (Fin.last k))⁻¹ * M.rhoPoly := by
  rw [rhoPoly_def, rhoPoly_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [normalizeLMM_alpha, div_eq_inv_mul, map_mul, mul_assoc]

/-- The companion matrix `paperCompanionMatrix` is invariant under `normalizeLMM` when
$\alpha_k \ne 0$. -/
theorem paperCompanionMatrix_normalizeLMM {M : LinearMultistep k}
    (hαk : M.alpha (Fin.last k) ≠ 0) :
    paperCompanionMatrix (normalizeLMM M) = paperCompanionMatrix M := by
  ext r s; simp [paperCompanionMatrix_apply, div_self hαk, neg_div]

/-- For any consistent linear multistep method ($\sum_{j=0}^k \alpha_j = 0$) with
$\alpha_k \ne 0$, the all-ones vector is an eigenvector of $A$ with eigenvalue $1$. -/
theorem paperCompanionMatrix_mulVec_ones_of_isConsistent {M : LinearMultistep k}
    (hcons : M.IsConsistent) (hαk : M.alpha (Fin.last k) ≠ 0) :
    Matrix.mulVec (paperCompanionMatrix M) (fun _ : Fin k ↦ (1 : ℝ)) = fun _ : Fin k ↦ (1 : ℝ) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, paperCompanionMatrix_apply, mul_one]
  by_cases hr : (r : ℕ) = 0
  · simp only [hr, ↓reduceIte]
    have hsum0 : ∑ j : Fin (k + 1), M.alpha j = 0 := by
      simpa [errorConstant_zero] using (isConsistent_def M ▸ hcons).1
    rw [Fin.sum_univ_castSucc] at hsum0
    have hrev : (∑ s : Fin k, -M.alpha (Fin.castSucc (Fin.rev s)) / M.alpha (Fin.last k)) =
        -(∑ s : Fin k, M.alpha (Fin.castSucc s)) / M.alpha (Fin.last k) := by
      rw [← Finset.sum_div, Finset.sum_neg_distrib]; congr 2
      exact Equiv.sum_comp Fin.revPerm (fun s ↦ M.alpha (Fin.castSucc s))
    rw [hrev, eq_neg_of_add_eq_zero_left hsum0, neg_neg, div_self hαk]
  · simp only [hr, ↓reduceIte]
    have hlt : (r : ℕ) - 1 < k := by have := r.isLt; omega
    rw [Finset.sum_eq_single ⟨(r : ℕ) - 1, hlt⟩]
    · simp only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr), ↓reduceIte]
    · intro s _ hs
      have hne : (s : ℕ) + 1 ≠ (r : ℕ) := fun heq ↦ hs (by ext; dsimp; omega)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))

private def revPermMatrix (k : ℕ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun r s ↦ if s = Fin.rev r then 1 else 0

private lemma revPermMatrix_mul_revPermMatrix (k : ℕ) :
    revPermMatrix k * revPermMatrix k = 1 := by
  ext r s
  simp only [Matrix.mul_apply, revPermMatrix, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.rev r)]
  · simp only [↓reduceIte, one_mul, Fin.rev_rev]
    by_cases hs : s = r <;> simp [hs, Ne.symm]
  · intro b _ hb; simp [hb]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma revPermMatrix_conj_apply (B : Matrix (Fin k) (Fin k) ℝ) (r s : Fin k) :
    (revPermMatrix k * B * revPermMatrix k) r s = B (Fin.rev r) (Fin.rev s) := by
  have h1 : (revPermMatrix k * B) r (Fin.rev s) = B (Fin.rev r) (Fin.rev s) := by
    simp only [Matrix.mul_apply, revPermMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single (Fin.rev r)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have h2 : (revPermMatrix k * B * revPermMatrix k) r s =
      (revPermMatrix k * B) r (Fin.rev s) := by
    simp only [Matrix.mul_apply, revPermMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single (Fin.rev s)]
    · simp
    · intro b _ hb; simp [show s ≠ Fin.rev b from fun h ↦ hb (by rw [h, Fin.rev_rev])]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [h2, h1]

private lemma revPermMatrix_mul_normalizeCompanion_mul_revPermMatrix (M : LinearMultistep k) :
    revPermMatrix k * (normalizeLMM M).companionMatrix * revPermMatrix k =
      paperCompanionMatrix M := by
  ext r s
  rw [revPermMatrix_conj_apply, companionMatrix_apply, paperCompanionMatrix_apply,
    normalizeLMM_alpha, neg_div]
  have hrev_r : (Fin.rev r : ℕ) = k - ((r : ℕ) + 1) := Fin.val_rev r
  have hrev_s : (Fin.rev s : ℕ) = k - ((s : ℕ) + 1) := Fin.val_rev s
  have hr_lt : (r : ℕ) < k := r.isLt
  have hs_lt : (s : ℕ) < k := s.isLt
  split_ifs <;> first | rfl | omega

private lemma companionMatrix_eq_transpose_companion (M : LinearMultistep k) :
    M.companionMatrix = (PaperLib.Matrix.companion k M.rhoPoly).transpose := by
  ext r s
  rw [companionMatrix_apply, Matrix.transpose_apply, PaperLib.Matrix.companion_apply,
    ← Fin.val_castSucc s, coeff_rhoPoly]

/-- For any normalized $k$-step linear multistep method, the characteristic polynomial of its
Frobenius companion matrix `M.companionMatrix` equals `M.rhoPoly`. -/
theorem charpoly_companionMatrix {M : LinearMultistep k} (hnorm : M.IsNormalized) :
    M.companionMatrix.charpoly = M.rhoPoly := by
  rw [companionMatrix_eq_transpose_companion, Matrix.charpoly_transpose]
  exact PaperLib.Matrix.charpoly_companion hnorm.monic_rhoPoly hnorm.degree_rhoPoly

/-- When $\alpha_k \ne 0$, the characteristic polynomial of `paperCompanionMatrix M` is
$\alpha_k^{-1} \rho(\zeta)$. -/
theorem charpoly_paperCompanionMatrix {M : LinearMultistep k}
    (hαk : M.alpha (Fin.last k) ≠ 0) :
    (paperCompanionMatrix M).charpoly = C (M.alpha (Fin.last k))⁻¹ * M.rhoPoly := by
  rw [← revPermMatrix_mul_normalizeCompanion_mul_revPermMatrix M, Matrix.mul_assoc,
    Matrix.charpoly_mul_comm, Matrix.mul_assoc, revPermMatrix_mul_revPermMatrix,
    Matrix.mul_one, charpoly_companionMatrix (isNormalized_normalizeLMM hαk),
    rhoPoly_normalizeLMM]

/-- For a normalized linear multistep method, the characteristic polynomial of
`paperCompanionMatrix M` equals `M.rhoPoly`. -/
theorem charpoly_paperCompanionMatrix_of_isNormalized {M : LinearMultistep k}
    (hnorm : M.IsNormalized) :
    (paperCompanionMatrix M).charpoly = M.rhoPoly := by
  have hαk : M.alpha (Fin.last k) ≠ 0 := by rw [isNormalized_iff.mp hnorm]; exact one_ne_zero
  rw [charpoly_paperCompanionMatrix hαk, isNormalized_iff.mp hnorm, inv_one, map_one, one_mul]

/-- Consistency of a linear multistep method with $\alpha_k \ne 0$ implies that $1$ is an
eigenvalue (complex root of the characteristic polynomial) of `paperCompanionMatrix M`. -/
theorem aeval_one_charpoly_paperCompanionMatrix_of_isConsistent {M : LinearMultistep k}
    (hcons : M.IsConsistent) (hαk : M.alpha (Fin.last k) ≠ 0) :
    Polynomial.aeval (1 : ℂ) (paperCompanionMatrix M).charpoly = 0 := by
  rw [charpoly_paperCompanionMatrix hαk, map_mul]
  have hrho1 : M.rhoPoly.eval 1 = 0 := (isConsistent_iff.mp hcons).1
  have haeval1 : Polynomial.aeval (1 : ℂ) M.rhoPoly = 0 := by
    rw [← map_one (algebraMap ℝ ℂ), aeval_algebraMap_apply, coe_aeval_eq_eval, hrho1, map_zero]
  rw [haeval1, mul_zero]

/-- Power-boundedness of `paperCompanionMatrix M` follows from `M.IsZeroStable` when `M` is
normalized (`M.IsNormalized`). -/
theorem paperCompanionMatrix_powerBounded_of_isZeroStable {M : LinearMultistep k}
    (hnorm : M.IsNormalized) (hzs : M.IsZeroStable) :
    ∃ K ≥ (1 : ℝ), ∀ n : ℕ, matrixInfNorm (paperCompanionMatrix M ^ n) ≤ K := by
  obtain ⟨K, hK1, hK⟩ := isZeroStable_iff.mp hzs
  refine ⟨K, hK1, fun n ↦ ?_⟩
  have hsim : revPermMatrix k * M.companionMatrix * revPermMatrix k = paperCompanionMatrix M := by
    simpa [normalizeLMM_eq_self_of_isNormalized hnorm] using
      revPermMatrix_mul_normalizeCompanion_mul_revPermMatrix M
  have hpow : paperCompanionMatrix M ^ n =
      revPermMatrix k * M.companionMatrix ^ n * revPermMatrix k := by
    rw [← hsim]
    induction n with
    | zero => simp [revPermMatrix_mul_revPermMatrix]
    | succ n ih =>
        rw [pow_succ, ih]
        calc revPermMatrix k * M.companionMatrix ^ n * revPermMatrix k *
              (revPermMatrix k * M.companionMatrix * revPermMatrix k)
            = revPermMatrix k * M.companionMatrix ^ n *
                (revPermMatrix k * revPermMatrix k) * M.companionMatrix * revPermMatrix k := by
              simp only [Matrix.mul_assoc]
          _ = revPermMatrix k * (M.companionMatrix ^ n * M.companionMatrix) *
                revPermMatrix k := by
              rw [revPermMatrix_mul_revPermMatrix, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = revPermMatrix k * M.companionMatrix ^ (n + 1) * revPermMatrix k := by rw [← pow_succ]
  rw [hpow, matrixInfNorm_le_iff (by linarith)]
  intro r
  simp only [revPermMatrix_conj_apply]
  have hrev_sum : (∑ s : Fin k, |(M.companionMatrix ^ n) (Fin.rev r) (Fin.rev s)|) =
      ∑ s : Fin k, |(M.companionMatrix ^ n) (Fin.rev r) s| :=
    Equiv.sum_comp Fin.revPerm (fun s : Fin k ↦ |(M.companionMatrix ^ n) (Fin.rev r) s|)
  rw [hrev_sum]
  exact (row_sum_le_matrixInfNorm (M.companionMatrix ^ n) (Fin.rev r)).trans (hK n)

end CompanionMatrix

section StrictRootCondition

variable {k : ℕ}

/-- Spectral strict root condition on the companion matrix $A = \mathrm{paperCompanionMatrix}(M)$:
every complex eigenvalue of $A$ lies in the closed unit disk, the only eigenvalue of $A$ with
modulus $1$ is $1$, and $1$ has algebraic multiplicity $1$ in the characteristic polynomial of
$A$. -/
def SatisfiesPaperStrictRootCondition (M : LinearMultistep k) : Prop :=
  (∀ ζ : ℂ, Polynomial.aeval ζ (paperCompanionMatrix M).charpoly = 0 →
    ‖ζ‖ ≤ 1 ∧ (‖ζ‖ = 1 → ζ = 1)) ∧
  ((paperCompanionMatrix M).charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity 1 = 1

/-- Definitional unfolding of `SatisfiesPaperStrictRootCondition`. -/
lemma satisfiesPaperStrictRootCondition_def (M : LinearMultistep k) :
    SatisfiesPaperStrictRootCondition M =
      ((∀ ζ : ℂ, Polynomial.aeval ζ (paperCompanionMatrix M).charpoly = 0 →
        ‖ζ‖ ≤ 1 ∧ (‖ζ‖ = 1 → ζ = 1)) ∧
      ((paperCompanionMatrix M).charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity 1 = 1) := by rfl

/-- Logical characterization of `SatisfiesPaperStrictRootCondition`. -/
@[simp, grind =] lemma satisfiesPaperStrictRootCondition_iff {M : LinearMultistep k} :
    SatisfiesPaperStrictRootCondition M ↔
      (∀ ζ : ℂ, Polynomial.aeval ζ (paperCompanionMatrix M).charpoly = 0 →
        ‖ζ‖ ≤ 1 ∧ (‖ζ‖ = 1 → ζ = 1)) ∧
      ((paperCompanionMatrix M).charpoly.map (algebraMap ℝ ℂ)).rootMultiplicity 1 = 1 := by rfl

private lemma rootMultiplicity_eq_one_iff_eval_and_deriv (P : ℂ[X]) (a : ℂ) :
    P.rootMultiplicity a = 1 ↔ P.eval a = 0 ∧ P.derivative.eval a ≠ 0 := by
  by_cases hP : P = 0
  · subst hP; simp
  · by_cases hroot : P.IsRoot a
    · have hpos : 0 < P.rootMultiplicity a := (Polynomial.rootMultiplicity_pos hP).mpr hroot
      have hd_ne : P.derivative ≠ 0 := fun hd ↦ by
        have hC := Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.derivative_eq_zero.mp hd)
        have hc0 : P.coeff 0 = 0 := by have hev : P.eval a = 0 := hroot; rwa [hC, eval_C] at hev
        exact hP (by rw [hC, hc0, map_zero])
      have hd_mult := Polynomial.derivative_rootMultiplicity_of_root hroot
      have hd0 : P.derivative.eval a ≠ 0 ↔ P.derivative.rootMultiplicity a = 0 := by
        rw [← not_iff_not, not_not, ← Polynomial.IsRoot.def,
          ← Polynomial.rootMultiplicity_pos hd_ne, Nat.pos_iff_ne_zero]
      rw [IsRoot.def.mp hroot, eq_self, true_and, hd0]; omega
    · rw [Polynomial.rootMultiplicity_eq_zero hroot]
      have hne : P.eval a ≠ 0 := hroot; simp [hne]

/-- When $\alpha_k \ne 0$, `SatisfiesPaperStrictRootCondition M` is equivalent to requiring that
all complex roots of $\rho$ lie in the closed unit disk, the only unit-modulus root of $\rho$ is
$1$, and $1$ is a simple root of $\rho$ ($\rho(1) = 0$ and $\rho'(1) \ne 0$). -/
theorem satisfiesPaperStrictRootCondition_iff_rhoPoly {M : LinearMultistep k}
    (hαk : M.alpha (Fin.last k) ≠ 0) :
    SatisfiesPaperStrictRootCondition M ↔
      (∀ ζ : ℂ, aeval ζ M.rhoPoly = 0 → ‖ζ‖ ≤ 1 ∧ (‖ζ‖ = 1 → ζ = 1)) ∧
      aeval (1 : ℂ) M.rhoPoly = 0 ∧
      aeval (1 : ℂ) M.rhoPoly.derivative ≠ 0 := by
  rw [satisfiesPaperStrictRootCondition_iff, charpoly_paperCompanionMatrix hαk]
  have hc_cplx : algebraMap ℝ ℂ (M.alpha (Fin.last k))⁻¹ ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors (algebraMap ℝ ℂ) (RingHom.injective _)
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hαk))
  have haeval_iff : ∀ ζ : ℂ,
      aeval ζ (C (M.alpha (Fin.last k))⁻¹ * M.rhoPoly) = 0 ↔ aeval ζ M.rhoPoly = 0 := fun ζ ↦ by
    rw [map_mul, aeval_C, mul_eq_zero]; exact or_iff_right hc_cplx
  have hmult : ((C (M.alpha (Fin.last k))⁻¹ * M.rhoPoly).map (algebraMap ℝ ℂ)).rootMultiplicity 1
      = (M.rhoPoly.map (algebraMap ℝ ℂ)).rootMultiplicity 1 := by
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.rootMultiplicity_C_mul hc_cplx]
  rw [hmult, rootMultiplicity_eq_one_iff_eval_and_deriv, Polynomial.derivative_map]
  simp only [haeval_iff]; rw [eval_map, ← aeval_def, eval_map, ← aeval_def]

/-- Any $k$-step method satisfying `SatisfiesPaperStrictRootCondition` has at least one step
($1 \le k$), since the characteristic polynomial of `paperCompanionMatrix M` has $1$ as a root of
multiplicity $1$. -/
theorem one_le_steps_of_strictRootCondition {M : LinearMultistep k}
    (ha4 : SatisfiesPaperStrictRootCondition M) : 1 ≤ k := by
  by_contra hk
  have hk0 : k = 0 := by omega
  subst hk0
  have h1 := ha4.2
  have hchar1 : (paperCompanionMatrix M).charpoly = 1 :=
    Polynomial.eq_one_of_monic_natDegree_zero (Matrix.charpoly_monic _) (by simp)
  rw [hchar1, Polynomial.map_one, ← Polynomial.C_1, Polynomial.rootMultiplicity_C] at h1
  norm_num at h1

/-- When $\alpha_k \ne 0$, `SatisfiesPaperStrictRootCondition M` implies the Dahlquist root
condition for `M.rhoPoly`. -/
theorem satisfiesDahlquistRootCondition_of_strictRootCondition {M : LinearMultistep k}
    (hαk : M.alpha (Fin.last k) ≠ 0) (ha4 : SatisfiesPaperStrictRootCondition M) :
    SatisfiesDahlquistRootCondition M.rhoPoly := by
  obtain ⟨hroots, _, hderiv1⟩ := (satisfiesPaperStrictRootCondition_iff_rhoPoly hαk).mp ha4
  rw [satisfiesDahlquistRootCondition_iff]
  exact fun ζ hζ ↦ ⟨(hroots ζ hζ).1, fun hmod1 ↦ by rw [(hroots ζ hζ).2 hmod1]; exact hderiv1⟩

/-- When $\alpha_k \ne 0$, `SatisfiesPaperStrictRootCondition M` implies that the normalized
method `normalizeLMM M` is zero-stable. -/
theorem isZeroStable_normalizeLMM_of_strictRootCondition {M : LinearMultistep k}
    (hαk : M.alpha (Fin.last k) ≠ 0) (ha4 : SatisfiesPaperStrictRootCondition M) :
    (normalizeLMM M).IsZeroStable := by
  have hk : 1 ≤ k := one_le_steps_of_strictRootCondition ha4
  have hnorm : (normalizeLMM M).IsNormalized := isNormalized_normalizeLMM hαk
  rw [isZeroStable_iff_satisfiesDahlquistRootCondition hk hnorm,
    satisfiesDahlquistRootCondition_iff]
  have hdahl := (satisfiesDahlquistRootCondition_iff).mp
    (satisfiesDahlquistRootCondition_of_strictRootCondition hαk ha4)
  have hc_cplx : algebraMap ℝ ℂ (M.alpha (Fin.last k))⁻¹ ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors (algebraMap ℝ ℂ) (RingHom.injective _)
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero hαk))
  intro ζ hζ
  rw [rhoPoly_normalizeLMM, map_mul, aeval_C, mul_eq_zero] at hζ
  have hζ' : aeval ζ M.rhoPoly = 0 := hζ.resolve_left hc_cplx
  refine ⟨(hdahl ζ hζ').1, fun hmod1 ↦ ?_⟩
  rw [rhoPoly_normalizeLMM, derivative_C_mul, map_mul, aeval_C]
  exact mul_ne_zero hc_cplx ((hdahl ζ hζ').2 hmod1)

/-- For a normalized method, `SatisfiesPaperStrictRootCondition M` implies `M.IsZeroStable`. -/
theorem isZeroStable_of_strictRootCondition {M : LinearMultistep k}
    (hnorm : M.IsNormalized) (ha4 : SatisfiesPaperStrictRootCondition M) :
    M.IsZeroStable := by
  have hαk : M.alpha (Fin.last k) ≠ 0 := by rw [isNormalized_iff.mp hnorm]; exact one_ne_zero
  simpa [normalizeLMM_eq_self_of_isNormalized hnorm] using
    isZeroStable_normalizeLMM_of_strictRootCondition hαk ha4

/-- When $\alpha_k \ne 0$ and `SatisfiesPaperStrictRootCondition M` holds, `paperCompanionMatrix M`
is power bounded in $\ell^\infty$ row-sum matrix norm. -/
theorem paperCompanionMatrix_powerBounded_of_strictRootCondition {M : LinearMultistep k}
    (hαk : M.alpha (Fin.last k) ≠ 0) (ha4 : SatisfiesPaperStrictRootCondition M) :
    ∃ K ≥ (1 : ℝ), ∀ n : ℕ, matrixInfNorm (paperCompanionMatrix M ^ n) ≤ K := by
  rw [← paperCompanionMatrix_normalizeLMM hαk]
  exact paperCompanionMatrix_powerBounded_of_isZeroStable (isNormalized_normalizeLMM hαk)
    (isZeroStable_normalizeLMM_of_strictRootCondition hαk ha4)

end StrictRootCondition

section KroneckerStability

variable {k : ℕ}

/-- Kronecker product with the identity matrix commutes with matrix powers:
$(M \otimes I_m)^n = M^n \otimes I_m$. -/
theorem kroneckerMap_one_pow {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin k) (Fin k) R) (n : ℕ) :
    (M ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) ^ n = (M ^ n) ⊗ₖ (1 : Matrix (Fin m) (Fin m) R) := by
  induction n with
  | zero =>
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [Matrix.one_apply, Prod.mk.injEq]; aesop
  | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
      rw [Fintype.sum_prod_type]
      simp only [ite_mul, zero_mul, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      by_cases hj : j₁ = j₂ <;> simp [hj]

/-- Polynomial evaluation commutes with Kronecker product with the identity matrix:
$P(M \otimes I_m) = P(M) \otimes I_m$. -/
theorem aeval_kroneckerMap_one {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin k) (Fin k) R) (P : R[X]) :
    Polynomial.aeval (M ⊗ₖ (1 : Matrix (Fin m) (Fin m) R)) P =
      (Polynomial.aeval M P) ⊗ₖ (1 : Matrix (Fin m) (Fin m) R) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
      rw [map_add, ihP, ihQ, map_add]; ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [add_mul]
  | monomial n c =>
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        kroneckerMap_one_pow]
      ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩; simp [mul_assoc]

/-- For $m \ge 1$ over any commutative ring, $B \otimes I_m = 0 \iff B = 0$. -/
theorem kroneckerMap_one_eq_zero_iff {R : Type*} [CommRing R] {m : ℕ}
    (hm : 0 < m) (B : Matrix (Fin k) (Fin k) R) :
    B ⊗ₖ (1 : Matrix (Fin m) (Fin m) R) = 0 ↔ B = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; ext; simp⟩
  ext i j
  simpa using congr_fun (congr_fun h (i, ⟨0, hm⟩)) (j, ⟨0, hm⟩)

/-- Over any field $K$ and for any $m \ge 1$, the minimal polynomials of $M \in K^{k \times k}$
and $M \otimes I_m$ coincide: $\mathfrak{M}_{M \otimes I_m} = \mathfrak{M}_M$. -/
theorem minpoly_kroneckerMap_one {K : Type*} [Field K] {m : ℕ}
    (hm : 0 < m) (M : Matrix (Fin k) (Fin k) K) :
    minpoly K (M ⊗ₖ (1 : Matrix (Fin m) (Fin m) K)) = minpoly K M := by
  have h_int1 : IsIntegral K (M ⊗ₖ (1 : Matrix (Fin m) (Fin m) K)) :=
    Algebra.IsIntegral.isIntegral _
  have h_int2 : IsIntegral K M := Algebra.IsIntegral.isIntegral _
  have hdvd1 : minpoly K (M ⊗ₖ (1 : Matrix (Fin m) (Fin m) K)) ∣ minpoly K M :=
    minpoly.dvd K _ (by
      rw [aeval_kroneckerMap_one, kroneckerMap_one_eq_zero_iff hm]; exact minpoly.aeval K M)
  have hdvd2 : minpoly K M ∣ minpoly K (M ⊗ₖ (1 : Matrix (Fin m) (Fin m) K)) :=
    minpoly.dvd K _ (by
      rw [← kroneckerMap_one_eq_zero_iff hm, ← aeval_kroneckerMap_one]; exact minpoly.aeval K _)
  exact Polynomial.eq_of_monic_of_associated (minpoly.monic h_int1) (minpoly.monic h_int2)
    (associated_of_dvd_dvd hdvd1 hdvd2)

/-- For $m \ge 1$, the complex eigenvalues of $B \otimes I_m$ coincide with the complex
eigenvalues of $B$. -/
theorem aeval_charpoly_kronecker_one_eq_zero_iff {m : ℕ} (hm : 0 < m)
    (B : Matrix (Fin k) (Fin k) ℝ) (ζ : ℂ) :
    Polynomial.aeval ζ (B ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)).charpoly = 0 ↔
      Polynomial.aeval ζ B.charpoly = 0 := by
  rw [Matrix.charpoly_kronecker_one, Fintype.card_fin, map_pow,
    pow_eq_zero_iff (Nat.pos_iff_ne_zero.mp hm)]

/-- Under `SatisfiesPaperStrictRootCondition M` and $m \ge 1$, every complex eigenvalue of
$S = A \otimes I_m$ lies in the closed unit disk, $1$ is an eigenvalue of $S$, and $1$ is the
unique eigenvalue of $S$ with modulus $1$. -/
theorem eigenvalues_paperCompanionMatrix_kronecker_one_of_strictRootCondition
    {M : LinearMultistep k} (ha4 : SatisfiesPaperStrictRootCondition M) {m : ℕ} (hm : 0 < m) :
    (∀ ζ : ℂ, Polynomial.aeval ζ
        (paperCompanionMatrix M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)).charpoly = 0 →
      ‖ζ‖ ≤ 1 ∧ (‖ζ‖ = 1 → ζ = 1)) ∧
    Polynomial.aeval (1 : ℂ)
      (paperCompanionMatrix M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)).charpoly = 0 := by
  obtain ⟨hroots, hmult1⟩ := satisfiesPaperStrictRootCondition_iff.mp ha4
  have hev1 : Polynomial.aeval (1 : ℂ) (paperCompanionMatrix M).charpoly = 0 := by
    have heval := ((rootMultiplicity_eq_one_iff_eval_and_deriv _ 1).mp hmult1).1
    rwa [eval_map, ← aeval_def] at heval
  exact ⟨fun ζ hζ ↦ hroots ζ
    ((aeval_charpoly_kronecker_one_eq_zero_iff hm (paperCompanionMatrix M) ζ).mp hζ),
    (aeval_charpoly_kronecker_one_eq_zero_iff hm (paperCompanionMatrix M) 1).mpr hev1⟩

/-- Under `SatisfiesPaperStrictRootCondition M`, the algebraic multiplicity of the eigenvalue $1$
in the characteristic polynomial of $S = A \otimes I_m$ is $m$. -/
theorem rootMultiplicity_one_charpoly_paperCompanionMatrix_kronecker_one
    {M : LinearMultistep k} (ha4 : SatisfiesPaperStrictRootCondition M) (m : ℕ) :
    ((paperCompanionMatrix M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)).charpoly.map
      (algebraMap ℝ ℂ)).rootMultiplicity 1 = m := by
  rw [Matrix.charpoly_kronecker_one, Fintype.card_fin, Polynomial.map_pow]
  set P : ℂ[X] := (paperCompanionMatrix M).charpoly.map (algebraMap ℝ ℂ)
  have hPmon : P.Monic := (Matrix.charpoly_monic (paperCompanionMatrix M)).map (algebraMap ℝ ℂ)
  have hP1 : P.rootMultiplicity 1 = 1 := ha4.2
  induction m with
  | zero => simp
  | succ m ih =>
      rw [pow_succ, Polynomial.rootMultiplicity_mul (hPmon.pow m |>.mul hPmon).ne_zero, ih, hP1]

/-- Under `SatisfiesPaperStrictRootCondition M` and $m \ge 1$, every complex root of the minimal
polynomial of $S = A \otimes I_m$ lies in the closed unit disk, the only unit-modulus root is $1$,
and $1$ has multiplicity $1$ in the minimal polynomial of $S$. -/
theorem minpoly_paperCompanionMatrix_kronecker_one_of_strictRootCondition
    {M : LinearMultistep k} (ha4 : SatisfiesPaperStrictRootCondition M) {m : ℕ} (hm : 0 < m) :
    (∀ ζ : ℂ, Polynomial.aeval ζ
        (minpoly ℝ (paperCompanionMatrix M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))) = 0 →
      ‖ζ‖ ≤ 1 ∧ (‖ζ‖ = 1 → ζ = 1)) ∧
    ((minpoly ℝ (paperCompanionMatrix M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))).map
      (algebraMap ℝ ℂ)).rootMultiplicity 1 = 1 := by
  rw [minpoly_kroneckerMap_one hm (paperCompanionMatrix M)]
  obtain ⟨hroots, hmult1⟩ := satisfiesPaperStrictRootCondition_iff.mp ha4
  refine ⟨fun ζ hζ ↦ hroots ζ
    ((Matrix.aeval_charpoly_eq_zero_iff_aeval_minpoly_eq_zero (paperCompanionMatrix M) ζ).mpr hζ),
    ?_⟩
  obtain ⟨Q, hQ⟩ := Matrix.minpoly_dvd_charpoly (paperCompanionMatrix M)
  have hmap_eq : (paperCompanionMatrix M).charpoly.map (algebraMap ℝ ℂ) =
      (minpoly ℝ (paperCompanionMatrix M)).map (algebraMap ℝ ℂ) * Q.map (algebraMap ℝ ℂ) := by
    rw [hQ, Polynomial.map_mul]
  have hchar_ne : (paperCompanionMatrix M).charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
    ((Matrix.charpoly_monic (paperCompanionMatrix M)).map (algebraMap ℝ ℂ)).ne_zero
  have hsum : ((minpoly ℝ (paperCompanionMatrix M)).map (algebraMap ℝ ℂ)).rootMultiplicity 1 +
      (Q.map (algebraMap ℝ ℂ)).rootMultiplicity 1 = 1 := by
    rw [← Polynomial.rootMultiplicity_mul (hmap_eq ▸ hchar_ne), ← hmap_eq, hmult1]
  have hev1 : Polynomial.aeval (1 : ℂ) (paperCompanionMatrix M).charpoly = 0 := by
    have heval := ((rootMultiplicity_eq_one_iff_eval_and_deriv _ 1).mp hmult1).1
    rwa [eval_map, ← aeval_def] at heval
  have hmin1 : Polynomial.aeval (1 : ℂ) (minpoly ℝ (paperCompanionMatrix M)) = 0 :=
    (Matrix.aeval_charpoly_eq_zero_iff_aeval_minpoly_eq_zero (paperCompanionMatrix M) 1).mp hev1
  have hmin_root : ((minpoly ℝ (paperCompanionMatrix M)).map (algebraMap ℝ ℂ)).IsRoot 1 := by
    rw [IsRoot.def, eval_map, ← aeval_def]; exact hmin1
  have hmin_ne : (minpoly ℝ (paperCompanionMatrix M)).map (algebraMap ℝ ℂ) ≠ 0 :=
    ((minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℝ) (paperCompanionMatrix M))).map
      (algebraMap ℝ ℂ)).ne_zero
  have hpos : 0 < ((minpoly ℝ (paperCompanionMatrix M)).map (algebraMap ℝ ℂ)).rootMultiplicity 1 :=
    (Polynomial.rootMultiplicity_pos hmin_ne).mpr hmin_root
  omega

/-- Under `SatisfiesPaperStrictRootCondition M` and $m \ge 1$, the minimal polynomial of
$S = A \otimes I_m$ satisfies the Dahlquist root condition (every complex root lies in the closed
unit disk and every root on the unit circle is simple). -/
theorem satisfiesDahlquistRootCondition_minpoly_paperCompanionMatrix_kronecker_one
    {M : LinearMultistep k} (ha4 : SatisfiesPaperStrictRootCondition M) {m : ℕ} (hm : 0 < m) :
    SatisfiesDahlquistRootCondition
      (minpoly ℝ (paperCompanionMatrix M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))) := by
  obtain ⟨hroots, hmult1⟩ :=
    minpoly_paperCompanionMatrix_kronecker_one_of_strictRootCondition ha4 hm
  have hderiv1 : aeval (1 : ℂ)
      (minpoly ℝ (paperCompanionMatrix M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ))).derivative ≠ 0 := by
    have hd := ((rootMultiplicity_eq_one_iff_eval_and_deriv _ 1).mp hmult1).2
    rwa [Polynomial.derivative_map, eval_map, ← aeval_def] at hd
  rw [satisfiesDahlquistRootCondition_iff]
  exact fun ζ hζ ↦ ⟨(hroots ζ hζ).1, fun hmod1 ↦ by rw [(hroots ζ hζ).2 hmod1]; exact hderiv1⟩

/-- If `M` is normalized and zero-stable, then the Kronecker companion matrix
$S = A \otimes I_m$ is power bounded in $\ell^\infty$ row-sum norm for every $m$. -/
theorem kroneckerMap_one_powerBounded_of_isZeroStable {M : LinearMultistep k}
    (hnorm : M.IsNormalized) (hzs : M.IsZeroStable) (m : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ n : ℕ, ∀ r : Fin k × Fin m,
      ∑ s : Fin k × Fin m,
        |((paperCompanionMatrix M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) ^ n) r s| ≤ K := by
  obtain ⟨K, hK1, hK⟩ := paperCompanionMatrix_powerBounded_of_isZeroStable hnorm hzs
  refine ⟨K, hK1, fun n ⟨i, j⟩ ↦ ?_⟩
  rw [kroneckerMap_one_pow, Fintype.sum_prod_type]
  have hsum : (∑ i' : Fin k, ∑ j' : Fin m,
      |((paperCompanionMatrix M ^ n) ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) (i, j) (i', j')|) =
      ∑ i' : Fin k, |(paperCompanionMatrix M ^ n) i i'| := by
    refine Finset.sum_congr rfl fun i' _ ↦ ?_
    simp only [Matrix.kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [Ne.symm hj']
    · intro h; exact False.elim (h (Finset.mem_univ j))
  rw [hsum]
  exact (row_sum_le_matrixInfNorm (paperCompanionMatrix M ^ n) i).trans (hK n)

/-- When $\alpha_k \ne 0$ and `SatisfiesPaperStrictRootCondition M` holds, the Kronecker companion
matrix $S = A \otimes I_m$ is power bounded in $\ell^\infty$ row-sum norm for every $m$. -/
theorem kroneckerMap_one_powerBounded_of_strictRootCondition {M : LinearMultistep k}
    (hαk : M.alpha (Fin.last k) ≠ 0) (ha4 : SatisfiesPaperStrictRootCondition M) (m : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ n : ℕ, ∀ r : Fin k × Fin m,
      ∑ s : Fin k × Fin m,
        |((paperCompanionMatrix M ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℝ)) ^ n) r s| ≤ K := by
  rw [← paperCompanionMatrix_normalizeLMM hαk]
  exact kroneckerMap_one_powerBounded_of_isZeroStable (isNormalized_normalizeLMM hαk)
    (isZeroStable_normalizeLMM_of_strictRootCondition hαk ha4) m

end KroneckerStability

section AdamsMethods

/-- Root structure of any $k$-step Adams method (`LinearMultistep.adamsMethod k beta`, $k \ge 1$):
every complex root $\zeta$ of $\rho(\zeta) = \zeta^k - \zeta^{k-1}$ is either $0$ or $1$, and $1$
is a simple root ($\rho(1) = 0$ and $\rho'(1) = 1 \ne 0$). -/
theorem adamsMethod_root_structure {k : ℕ} (hk : 1 ≤ k) (beta : Fin (k + 1) → ℝ) :
    (∀ ζ : ℂ, aeval ζ (adamsMethod k beta).rhoPoly = 0 → ζ = 0 ∨ ζ = 1) ∧
    aeval (1 : ℂ) (adamsMethod k beta).rhoPoly = 0 ∧
    aeval (1 : ℂ) (adamsMethod k beta).rhoPoly.derivative ≠ 0 := by
  rw [rhoPoly_adamsMethod hk beta]
  refine ⟨fun ζ hζ ↦ ?_, by simp, ?_⟩
  · simp only [map_sub, map_pow, aeval_X] at hζ
    have hfac : ζ ^ (k - 1) * (ζ - 1) = 0 := by
      calc ζ ^ (k - 1) * (ζ - 1) = ζ ^ (k - 1 + 1) - ζ ^ (k - 1) := by rw [pow_succ]; ring
        _ = ζ ^ k - ζ ^ (k - 1) := by rw [Nat.sub_add_cancel hk]
        _ = 0 := hζ
    rcases mul_eq_zero.mp hfac with hp | h1
    · exact Or.inl (eq_zero_of_pow_eq_zero hp)
    · exact Or.inr (sub_eq_zero.mp h1)
  · simp only [derivative_X_pow, map_sub, map_mul, map_natCast, map_pow, aeval_X, one_pow, mul_one]
    have hkcast : ((k : ℂ) - ((k - 1 : ℕ) : ℂ)) = 1 := by rw [Nat.cast_sub hk]; ring
    rw [hkcast]; exact one_ne_zero

/-- Every $k$-step Adams method (`LinearMultistep.adamsMethod k beta`, $k \ge 1$) satisfies
`SatisfiesPaperStrictRootCondition`. -/
theorem satisfiesPaperStrictRootCondition_adamsMethod {k : ℕ} (hk : 1 ≤ k)
    (beta : Fin (k + 1) → ℝ) :
    SatisfiesPaperStrictRootCondition (adamsMethod k beta) := by
  have hαk : (adamsMethod k beta).alpha (Fin.last k) ≠ 0 := by
    rw [isNormalized_iff.mp (isNormalized_adamsMethod k beta)]; exact one_ne_zero
  rw [satisfiesPaperStrictRootCondition_iff_rhoPoly hαk]
  obtain ⟨hroots, h1, hderiv1⟩ := adamsMethod_root_structure hk beta
  refine ⟨fun ζ hζ ↦ ?_, h1, hderiv1⟩
  rcases hroots ζ hζ with rfl | rfl <;> simp

/-- Every $k$-step explicit Adams--Bashforth method (`LinearMultistep.adamsBashforth k bLag`,
$k \ge 1$) satisfies `SatisfiesPaperStrictRootCondition`. -/
theorem satisfiesPaperStrictRootCondition_adamsBashforth {k : ℕ} (hk : 1 ≤ k)
    (bLag : Fin k → ℝ) : SatisfiesPaperStrictRootCondition (adamsBashforth k bLag) := by
  rw [adamsBashforth_def]; exact satisfiesPaperStrictRootCondition_adamsMethod hk _

/-- The canonical two-step Adams--Bashforth method `LinearMultistep.ab2` satisfies
`SatisfiesPaperStrictRootCondition`. -/
theorem satisfiesPaperStrictRootCondition_ab2 : SatisfiesPaperStrictRootCondition ab2 := by
  rw [ab2_def]; exact satisfiesPaperStrictRootCondition_adamsBashforth (by decide) _

/-- The canonical three-step Adams--Bashforth method `LinearMultistep.ab3` satisfies
`SatisfiesPaperStrictRootCondition`. -/
theorem satisfiesPaperStrictRootCondition_ab3 : SatisfiesPaperStrictRootCondition ab3 := by
  rw [ab3_def]; exact satisfiesPaperStrictRootCondition_adamsBashforth (by decide) _

/-- The canonical implicit Adams--Moulton trapezoidal method `LinearMultistep.am2` satisfies
`SatisfiesPaperStrictRootCondition`. -/
theorem satisfiesPaperStrictRootCondition_am2 : SatisfiesPaperStrictRootCondition am2 := by
  rw [am2_def]; exact satisfiesPaperStrictRootCondition_adamsMethod (by decide) _

end AdamsMethods

end Papers.arxiv_2307_01345
