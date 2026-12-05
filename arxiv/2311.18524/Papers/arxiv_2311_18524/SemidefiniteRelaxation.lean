module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benny Sudakov, István Tomon, "Matrix
   discrepancy and the log-rank conjecture", arXiv:2311.18524, https://arxiv.org/abs/2311.18524,
   DOI: https://doi.org/10.1007/s10107-024-02117-9. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18524.BipartiteSpectrum
public import Papers.arxiv_2311_18524.Defs

import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Vector and Semidefinite Discrepancy Relaxations, and Kronecker Blow-Up Scaling

This module formalizes the vector and semidefinite programming relaxations of matrix discrepancy
and the density and discrepancy scaling laws under Kronecker blow-up, following Section 2 of Benny
Sudakov and István Tomon, *Matrix discrepancy and the log-rank conjecture* (`arXiv:2311.18524`).

1. **Vector discrepancy (`vecDisc`)**: Relaxation of `boxDisc` from scalars in `[-1, 1]` to unit
   vectors in `EuclideanSpace ℝ (Fin (m + n))`, together with Grothendieck's inequality relating
   `boxDisc M ≤ vecDisc M ≤ 8 * boxDisc M` and constant-factor equivalences with `disc`, `posDisc`,
   and `negDisc` (`claim_vecDisc`, `claim_vecDisc_theta`).
2. **Frobenius inner product, SDP discrepancy (`sdpDisc`), and `pdisc`**: The entrywise Frobenius
   pairing `frobInner`, the SDP objective `sdpDisc M X`, perturbation stability
   `abs_sdpDisc_sub_le`, compactness and attainment on the feasible set `sdpFeasibleSet m n`,
   the identity `pdisc M = 2 * vecDisc M` (`pdisc_eq_two_mul_vecDisc`), and constant-factor
   equivalences with `disc`, `posDisc`, and `negDisc` (`claim_pdisc`, `claim_pdisc_theta`).
3. **Kronecker blow-up (`tensorBlowupFin`) scaling**: Square `Fin (m * n) × Fin (m * n)`
   reindexing of `tensorBlowup M`, preservation of binary structure, rank, and density, exact
   scaling of `onesCount` and `boxDisc` by `m * n`, and two-sided bounds on
   `pdisc (tensorBlowupFin M)` in terms of `(m : ℝ) * (n : ℝ) * disc M`.

## Main declarations

- `Papers.arxiv_2311_18524.vecDisc`, `Papers.arxiv_2311_18524.vecDisc_def`,
  `Papers.arxiv_2311_18524.vecDisc_bddAbove`, `Papers.arxiv_2311_18524.vecDisc_nonneg`,
  `Papers.arxiv_2311_18524.sum_inner_le_vecDisc`,
  `Papers.arxiv_2311_18524.vecDisc_eq_sSup_sub`: vector
  discrepancy relaxation and its centered-vs-uncentered formulations.
- `Papers.arxiv_2311_18524.boxDisc_le_vecDisc`,
  `Papers.arxiv_2311_18524.vecDisc_le_eight_mul_boxDisc`,
  `Papers.arxiv_2311_18524.disc_le_vecDisc`, `Papers.arxiv_2311_18524.vecDisc_le_mul_disc`,
  `Papers.arxiv_2311_18524.claim_vecDisc`, `Papers.arxiv_2311_18524.claim_vecDisc_theta`:
  Grothendieck
  equivalence between `vecDisc`, `boxDisc`, `disc`, `posDisc`, and `negDisc`.
- `Papers.arxiv_2311_18524.frobInner`, `Papers.arxiv_2311_18524.frobInner_def`,
  `Papers.arxiv_2311_18524.frobInner_vecMulVec_left`,
  `Papers.arxiv_2311_18524.frobInner_vecMulVec_right`,
  `Papers.arxiv_2311_18524.frobInner_vecMulVec_self`,
  `Papers.arxiv_2311_18524.frobInner_nonneg_of_posSemidef`:
  Frobenius inner product on square real matrices.
- `Papers.arxiv_2311_18524.sdpDisc`, `Papers.arxiv_2311_18524.sdpDisc_def`,
  `Papers.arxiv_2311_18524.abs_sdpDisc_sub_le`, `Papers.arxiv_2311_18524.sdpFeasibleSet`,
  `Papers.arxiv_2311_18524.isCompact_sdpFeasibleSet`, `Papers.arxiv_2311_18524.pdisc`,
  `Papers.arxiv_2311_18524.pdisc_def`,
  `Papers.arxiv_2311_18524.exists_posSemidef_diag_le_one_sdpDisc_eq_pdisc`:
  SDP objective, perturbation bound, feasible spectraplex compactness, and attainment.
- `Papers.arxiv_2311_18524.pdisc_eq_two_mul_vecDisc`,
  `Papers.arxiv_2311_18524.two_mul_disc_le_pdisc`,
  `Papers.arxiv_2311_18524.pdisc_le_mul_disc`, `Papers.arxiv_2311_18524.disc_pdisc_bounds`,
  `Papers.arxiv_2311_18524.claim_pdisc`, `Papers.arxiv_2311_18524.claim_pdisc_theta`: identity
  `pdisc M = 2 * vecDisc M` and equivalence with combinatorial discrepancies.
- `Papers.arxiv_2311_18524.tensorBlowupFin`, `Papers.arxiv_2311_18524.rank_tensorBlowupFin`,
  `Papers.arxiv_2311_18524.isBinaryMatrix_tensorBlowup`,
  `Papers.arxiv_2311_18524.onesCount_tensorBlowup`,
  `Papers.arxiv_2311_18524.density_tensorBlowup`,
  `Papers.arxiv_2311_18524.boxDisc_tensorBlowup`,
  `Papers.arxiv_2311_18524.pdisc_tensorBlowup_le_mul_disc`,
  `Papers.arxiv_2311_18524.mul_disc_le_pdisc_tensorBlowup`: Kronecker blow-up density and
  discrepancy
  scaling identities.

## Source correspondence

Corresponds to `main.tex`, Section 2 (lines 190–225):
- Definition of $\pdisc_0(M)$ (`main.tex` lines 190–192): `Papers.arxiv_2311_18524.vecDisc`,
  `Papers.arxiv_2311_18524.vecDisc_eq_sSup_sub`.
- Unlabelled claim $\pdisc_0(M) = \Theta(\disc^{+}(M)) = \Theta(\disc^{-}(M))$ (`main.tex`
  lines 202–208): `Papers.arxiv_2311_18524.boxDisc_le_vecDisc`,
  `Papers.arxiv_2311_18524.vecDisc_le_eight_mul_boxDisc`,
  `Papers.arxiv_2311_18524.claim_vecDisc`,
  `Papers.arxiv_2311_18524.claim_vecDisc_theta`.
- Definitions of $\disc_M(X)$ and $\pdisc(M)$, and identity $\pdisc(M) = 2 \pdisc_0(M)$ (`main.tex`
  lines 214–217): `Papers.arxiv_2311_18524.frobInner`, `Papers.arxiv_2311_18524.sdpDisc`,
  `Papers.arxiv_2311_18524.sdpFeasibleSet`, `Papers.arxiv_2311_18524.pdisc`,
  `Papers.arxiv_2311_18524.exists_posSemidef_diag_le_one_sdpDisc_eq_pdisc`,
  `Papers.arxiv_2311_18524.pdisc_eq_two_mul_vecDisc`.
- Unlabelled claim $\pdisc(M) = \Theta(\disc^{+}(M)) = \Theta(\disc^{-}(M))$ (`main.tex`
  lines 219–221): `Papers.arxiv_2311_18524.claim_pdisc`,
  `Papers.arxiv_2311_18524.claim_pdisc_theta`.
- Perturbation estimate for $\disc_M(X)$ (used in Section 3, `main.tex` lines 285–288):
  `Papers.arxiv_2311_18524.abs_sdpDisc_sub_le`.
- Kronecker blow-up $M^{\otimes}$ identities (`main.tex` lines 223–224):
  `Papers.arxiv_2311_18524.tensorBlowupFin`, `Papers.arxiv_2311_18524.rank_tensorBlowupFin`,
  `Papers.arxiv_2311_18524.isBinaryMatrix_tensorBlowup`,
  `Papers.arxiv_2311_18524.onesCount_tensorBlowup`,
  `Papers.arxiv_2311_18524.density_tensorBlowup`,
  `Papers.arxiv_2311_18524.boxDisc_tensorBlowup`,
  `Papers.arxiv_2311_18524.pdisc_tensorBlowup_le_mul_disc`,
  `Papers.arxiv_2311_18524.mul_disc_le_pdisc_tensorBlowup`.

-/

public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2311_18524

/-! ### 1. Vector Discrepancy -/

section VectorDiscrepancy

/-- Vector discrepancy relaxation `pdisc_0(M)` over unit-ball vectors in
`EuclideanSpace ℝ (Fin (m + n))`. -/
noncomputable def vecDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup {r : ℝ | ∃ (v : Fin m → EuclideanSpace ℝ (Fin (m + n)))
    (w : Fin n → EuclideanSpace ℝ (Fin (m + n))),
    (∀ i, ‖v i‖ ≤ 1) ∧ (∀ j, ‖w j‖ ≤ 1) ∧
    r = ∑ i : Fin m, ∑ j : Fin n, (M i j - density M) * ⟪v i, w j⟫_ℝ}

/-- Definitional formula for `vecDisc`. -/
lemma vecDisc_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    vecDisc M =
      sSup {r : ℝ | ∃ (v : Fin m → EuclideanSpace ℝ (Fin (m + n)))
        (w : Fin n → EuclideanSpace ℝ (Fin (m + n))),
        (∀ i, ‖v i‖ ≤ 1) ∧ (∀ j, ‖w j‖ ≤ 1) ∧
        r = ∑ i : Fin m, ∑ j : Fin n, (M i j - density M) * ⟪v i, w j⟫_ℝ} := by rfl

/-- The feasible value set defining `vecDisc M` is bounded above. -/
lemma vecDisc_bddAbove {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    BddAbove {r : ℝ | ∃ (v : Fin m → EuclideanSpace ℝ (Fin (m + n)))
      (w : Fin n → EuclideanSpace ℝ (Fin (m + n))),
      (∀ i, ‖v i‖ ≤ 1) ∧ (∀ j, ‖w j‖ ≤ 1) ∧
      r = ∑ i : Fin m, ∑ j : Fin n, (M i j - density M) * ⟪v i, w j⟫_ℝ} := by
  refine ⟨∑ i : Fin m, ∑ j : Fin n, |M i j - density M|, ?_⟩
  rintro r ⟨v, w, hv, hw, rfl⟩
  calc
    ∑ i : Fin m, ∑ j : Fin n, (M i j - density M) * ⟪v i, w j⟫_ℝ
        ≤ ∑ i : Fin m, ∑ j : Fin n, |(M i j - density M) * ⟪v i, w j⟫_ℝ| :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ le_abs_self _
    _ = ∑ i : Fin m, ∑ j : Fin n, |M i j - density M| * |⟪v i, w j⟫_ℝ| := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, |M i j - density M| * 1 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hinner : |⟪v i, w j⟫_ℝ| ≤ 1 := by
            refine (abs_real_inner_le_norm (v i) (w j)).trans ?_
            calc
              ‖v i‖ * ‖w j‖ ≤ 1 * 1 :=
                mul_le_mul (hv i) (hw j) (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          exact mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
    _ = ∑ i : Fin m, ∑ j : Fin n, |M i j - density M| := by simp

/-- Every unit-ball vector inner-product sum against `M - density M · J` is at most `vecDisc M`. -/
lemma sum_inner_le_vecDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {v : Fin m → EuclideanSpace ℝ (Fin (m + n))}
    {w : Fin n → EuclideanSpace ℝ (Fin (m + n))}
    (hv : ∀ i, ‖v i‖ ≤ 1) (hw : ∀ j, ‖w j‖ ≤ 1) :
    ∑ i : Fin m, ∑ j : Fin n, (M i j - density M) * ⟪v i, w j⟫_ℝ ≤ vecDisc M :=
  le_csSup (vecDisc_bddAbove M) ⟨v, w, hv, hw, rfl⟩

/-- `vecDisc M` is nonnegative. -/
lemma vecDisc_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ vecDisc M := by
  have h0 : ∑ i : Fin m, ∑ j : Fin n, (M i j - density M) *
      ⟪(0 : EuclideanSpace ℝ (Fin (m + n))), (0 : EuclideanSpace ℝ (Fin (m + n)))⟫_ℝ = 0 := by
    simp
  rw [← h0]
  exact sum_inner_le_vecDisc M (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Equivalence of `vecDisc M` with the uncentered difference form
`∑ i, ∑ j, M i j * ⟪v i, w j⟫_ℝ - density M * ∑ i, ∑ j, ⟪v i, w j⟫_ℝ`. -/
lemma vecDisc_eq_sSup_sub {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    vecDisc M =
      sSup {r : ℝ | ∃ (v : Fin m → EuclideanSpace ℝ (Fin (m + n)))
        (w : Fin n → EuclideanSpace ℝ (Fin (m + n))),
        (∀ i, ‖v i‖ ≤ 1) ∧ (∀ j, ‖w j‖ ≤ 1) ∧
        r = ∑ i : Fin m, ∑ j : Fin n, M i j * ⟪v i, w j⟫_ℝ -
          density M * ∑ i : Fin m, ∑ j : Fin n, ⟪v i, w j⟫_ℝ} := by
  rw [vecDisc_def]
  congr 1
  ext r
  constructor <;> rintro ⟨v, w, hv, hw, rfl⟩ <;> refine ⟨v, w, hv, hw, ?_⟩
  · simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  · simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]

private lemma groth_boxDisc_vecDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    boxDisc M ≤ vecDisc M ∧ vecDisc M ≤ 8 * boxDisc M := by
  let Q : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j ↦ M i j - density M
  have hgroth := groth_bound_real m n Q
  have hbox : sSup {r : ℝ | ∃ (x : Fin m → ℝ) (y : Fin n → ℝ),
      (∀ i, x i ∈ Set.Icc (-1) 1) ∧ (∀ j, y j ∈ Set.Icc (-1) 1) ∧
      r = ∑ i, ∑ j, Q i j * x i * y j} = boxDisc M := by
    rw [boxDisc_def]
    congr 1
    ext r
    constructor <;> rintro ⟨x, y, hx, hy, rfl⟩ <;> refine ⟨x, y, hx, hy, ?_⟩
    · rw [bilinearDisc_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Q, Matrix.of_apply]
      ring
    · rw [bilinearDisc_def]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Q, Matrix.of_apply]
      ring
  have hvec : sSup {r : ℝ | ∃ (v : Fin m → EuclideanSpace ℝ (Fin (m + n)))
      (w : Fin n → EuclideanSpace ℝ (Fin (m + n))),
      (∀ i, ‖v i‖ ≤ 1) ∧ (∀ j, ‖w j‖ ≤ 1) ∧
      r = ∑ i, ∑ j, Q i j * ⟪v i, w j⟫_ℝ} = vecDisc M := by
    rw [vecDisc_def]
    congr 1
  dsimp only at hgroth
  rwa [hbox, hvec] at hgroth

/-- `boxDisc M ≤ vecDisc M` for every real matrix `M`. -/
theorem boxDisc_le_vecDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    boxDisc M ≤ vecDisc M :=
  (groth_boxDisc_vecDisc M).1

/-- Grothendieck's inequality bound `vecDisc M ≤ 8 * boxDisc M`. -/
theorem vecDisc_le_eight_mul_boxDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    vecDisc M ≤ 8 * boxDisc M :=
  (groth_boxDisc_vecDisc M).2

/-- Global combinatorial discrepancy is at most vector discrepancy: `disc M ≤ vecDisc M`. -/
theorem disc_le_vecDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    disc M ≤ vecDisc M :=
  le_trans (disc_boxDisc_bounds M).1 (boxDisc_le_vecDisc M)

/-- Vector discrepancy is at most `32 * disc M`. -/
theorem vecDisc_le_mul_disc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    vecDisc M ≤ 32 * disc M := by
  have h1 := vecDisc_le_eight_mul_boxDisc M
  have h2 := (disc_boxDisc_bounds M).2
  linarith

/-- Equivalence of `vecDisc M` with `posDisc M` and `negDisc M` within explicit universal
constants. -/
theorem claim_vecDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    posDisc M ≤ vecDisc M ∧ vecDisc M ≤ 96 * posDisc M ∧
      (1 / 3 : ℝ) * negDisc M ≤ vecDisc M ∧ vecDisc M ≤ 288 * negDisc M := by
  have hbox := claim_boxDisc M
  have hposneg := claim_pos_neg M
  have hv1 := boxDisc_le_vecDisc M
  have hv2 := vecDisc_le_eight_mul_boxDisc M
  refine ⟨le_trans hbox.1 hv1, by linarith, ?_, ?_⟩
  · linarith
  · linarith

/-- Existential constant-factor formulation of `vecDisc M = Θ(posDisc M) = Θ(negDisc M)`. -/
theorem claim_vecDisc_theta :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ d₁ > 0, ∃ d₂ > 0, ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      c₁ * posDisc M ≤ vecDisc M ∧ vecDisc M ≤ c₂ * posDisc M ∧
      d₁ * negDisc M ≤ vecDisc M ∧ vecDisc M ≤ d₂ * negDisc M :=
  ⟨1, by norm_num, 96, by norm_num, 1 / 3, by norm_num, 288, by norm_num,
    fun _ _ M ↦ by simpa using claim_vecDisc M⟩

end VectorDiscrepancy

/-! ### 2. Frobenius Inner Product, SDP Discrepancy, and `pdisc` -/

section FrobeniusInner

variable {ι : Type*} [Fintype ι]

/-- Entrywise Frobenius inner product `∑ a, ∑ b, X a b * Y a b` on square real matrices. -/
def frobInner (X Y : Matrix ι ι ℝ) : ℝ :=
  ∑ a : ι, ∑ b : ι, X a b * Y a b

/-- Definitional formula for `frobInner`. -/
lemma frobInner_def (X Y : Matrix ι ι ℝ) :
    frobInner X Y = ∑ a : ι, ∑ b : ι, X a b * Y a b := by rfl

/-- Symmetry of `frobInner`. -/
lemma frobInner_symm (X Y : Matrix ι ι ℝ) :
    frobInner X Y = frobInner Y X := by
  simp only [frobInner_def, mul_comm]

@[simp]
lemma frobInner_zero_left (Y : Matrix ι ι ℝ) :
    frobInner (0 : Matrix ι ι ℝ) Y = 0 := by
  simp [frobInner_def]

@[simp]
lemma frobInner_zero_right (X : Matrix ι ι ℝ) :
    frobInner X (0 : Matrix ι ι ℝ) = 0 := by
  simp [frobInner_def]

/-- Left additivity of `frobInner`. -/
lemma frobInner_add_left (X Y Z : Matrix ι ι ℝ) :
    frobInner (X + Y) Z = frobInner X Z + frobInner Y Z := by
  simp only [frobInner_def, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Left subtraction linearity of `frobInner`. -/
lemma frobInner_sub_left (X Y Z : Matrix ι ι ℝ) :
    frobInner (X - Y) Z = frobInner X Z - frobInner Y Z := by
  simp only [frobInner_def, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

@[simp]
lemma frobInner_neg_left (X Y : Matrix ι ι ℝ) :
    frobInner (-X) Y = -frobInner X Y := by
  simp [frobInner_def]

@[simp]
lemma frobInner_smul_left (c : ℝ) (X Y : Matrix ι ι ℝ) :
    frobInner (c • X) Y = c * frobInner X Y := by
  simp [frobInner_def, mul_assoc, Finset.mul_sum]

/-- Right additivity of `frobInner`. -/
lemma frobInner_add_right (X Y Z : Matrix ι ι ℝ) :
    frobInner X (Y + Z) = frobInner X Y + frobInner X Z := by
  simp only [frobInner_def, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

/-- Right subtraction linearity of `frobInner`. -/
lemma frobInner_sub_right (X Y Z : Matrix ι ι ℝ) :
    frobInner X (Y - Z) = frobInner X Y - frobInner X Z := by
  simp only [frobInner_def, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

@[simp]
lemma frobInner_neg_right (X Y : Matrix ι ι ℝ) :
    frobInner X (-Y) = -frobInner X Y := by
  simp [frobInner_def]

@[simp]
lemma frobInner_smul_right (c : ℝ) (X Y : Matrix ι ι ℝ) :
    frobInner X (c • Y) = c * frobInner X Y := by
  simp only [frobInner_def, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Frobenius inner product with a rank-one outer product on the left:
`frobInner (vecMulVec u v) Y = u ⬝ᵥ (Y *ᵥ v)`. -/
lemma frobInner_vecMulVec_left (u v : ι → ℝ) (Y : Matrix ι ι ℝ) :
    frobInner (Matrix.vecMulVec u v) Y = u ⬝ᵥ (Y *ᵥ v) := by
  simp only [frobInner_def, Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Frobenius inner product with a rank-one outer product on the right:
`frobInner X (vecMulVec u v) = u ⬝ᵥ (X *ᵥ v)`. -/
lemma frobInner_vecMulVec_right (X : Matrix ι ι ℝ) (u v : ι → ℝ) :
    frobInner X (Matrix.vecMulVec u v) = u ⬝ᵥ (X *ᵥ v) := by
  rw [frobInner_symm, frobInner_vecMulVec_left]

/-- Frobenius inner product of two symmetric rank-one outer products equals the squared dot
product: `frobInner (vecMulVec u u) (vecMulVec v v) = (u ⬝ᵥ v) ^ 2`. -/
lemma frobInner_vecMulVec_self (u v : ι → ℝ) :
    frobInner (Matrix.vecMulVec u u) (Matrix.vecMulVec v v) = (u ⬝ᵥ v) ^ 2 := by
  simp only [frobInner_def, Matrix.vecMulVec_apply, dotProduct, sq, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- The Frobenius inner product of two positive semidefinite real matrices is nonnegative. -/
theorem frobInner_nonneg_of_posSemidef {X Y : Matrix ι ι ℝ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ frobInner X Y := by
  classical
  let R := CFC.sqrt Y
  have hR : R * Rᵀ = Y := hY.sqrt_mul_transpose_sqrt
  have heq : frobInner X Y = ∑ k : ι, (fun a ↦ R a k) ⬝ᵥ (X *ᵥ fun b ↦ R b k) := by
    calc
      frobInner X Y = ∑ a : ι, ∑ b : ι, X a b * (R * Rᵀ) a b := by rw [frobInner_def, hR]
      _ = ∑ a : ι, ∑ b : ι, ∑ k : ι, R a k * X a b * R b k := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Matrix.mul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Matrix.transpose_apply]
            ring
      _ = ∑ a : ι, ∑ k : ι, ∑ b : ι, R a k * X a b * R b k :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : ι, ∑ a : ι, ∑ b : ι, R a k * X a b * R b k := Finset.sum_comm
      _ = ∑ k : ι, (fun a ↦ R a k) ⬝ᵥ (X *ᵥ fun b ↦ R b k) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
            ring
  rw [heq]
  refine Finset.sum_nonneg fun k _ ↦ ?_
  simpa using hX.dotProduct_mulVec_nonneg (fun a ↦ R a k)

end FrobeniusInner

section SemidefiniteDiscrepancy

/-- Semidefinite discrepancy objective `disc_M(X) = ⟨X, A⟩ - p ⟨X, L⟩`, where `A = bipartiteSymm M`
and `L = completeBipartiteMatrix m n`. -/
noncomputable def sdpDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) : ℝ :=
  frobInner X (bipartiteSymm M) - density M * frobInner X (completeBipartiteMatrix m n)

/-- Definitional formula for `sdpDisc`. -/
lemma sdpDisc_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :
    sdpDisc M X =
      frobInner X (bipartiteSymm M) - density M * frobInner X (completeBipartiteMatrix m n) := by
  rfl

@[simp]
lemma sdpDisc_zero {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    sdpDisc M 0 = 0 := by
  simp [sdpDisc_def]

/-- Additivity of `sdpDisc M` in the matrix argument `X`. -/
lemma sdpDisc_add {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (X Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :
    sdpDisc M (X + Y) = sdpDisc M X + sdpDisc M Y := by
  simp only [sdpDisc_def, frobInner_add_left]
  ring

/-- Scalar homogeneity of `sdpDisc M` in the matrix argument `X`. -/
lemma sdpDisc_smul {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (c : ℝ)
    (X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :
    sdpDisc M (c • X) = c * sdpDisc M X := by
  simp only [sdpDisc_def, frobInner_smul_left]
  ring

/-- For any symmetric matrix `X`, `sdpDisc M X` equals
`2 * ∑ i, ∑ j, (M i j - density M) * X (Sum.inl i) (Sum.inr j)`. -/
lemma sdpDisc_eq_two_mul_sum_of_isSymm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hX : X.IsSymm) :
    sdpDisc M X =
      2 * ∑ i : Fin m, ∑ j : Fin n, (M i j - density M) * X (Sum.inl i) (Sum.inr j) := by
  have hsymm : ∀ i : Fin m, ∀ j : Fin n, X (Sum.inr j) (Sum.inl i) = X (Sum.inl i) (Sum.inr j) :=
    fun i j ↦ by
      have h := congrFun (congrFun hX (Sum.inl i)) (Sum.inr j)
      simpa using h
  have hA : frobInner X (bipartiteSymm M) =
      2 * ∑ i : Fin m, ∑ j : Fin n, M i j * X (Sum.inl i) (Sum.inr j) := by
    simp only [frobInner_def, Fintype.sum_sum_type, bipartiteSymm_apply_inl_inl,
      bipartiteSymm_apply_inl_inr, bipartiteSymm_apply_inr_inl, bipartiteSymm_apply_inr_inr,
      mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i ↦ X (Sum.inr j) (Sum.inl i) * M i j)]
    simp_rw [hsymm, mul_comm (X _ _) (M _ _)]
    rw [← two_mul]
  have hL : frobInner X (completeBipartiteMatrix m n) =
      2 * ∑ i : Fin m, ∑ j : Fin n, X (Sum.inl i) (Sum.inr j) := by
    simp only [frobInner_def, Fintype.sum_sum_type, completeBipartiteMatrix_apply_inl_inl,
      completeBipartiteMatrix_apply_inl_inr, completeBipartiteMatrix_apply_inr_inl,
      completeBipartiteMatrix_apply_inr_inr, mul_zero, mul_one, Finset.sum_const_zero,
      add_zero, zero_add]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun j i ↦ X (Sum.inr j) (Sum.inl i))]
    simp_rw [hsymm]
    rw [← two_mul]
  rw [sdpDisc_def, hA, hL]
  calc
    2 * ∑ i : Fin m, ∑ j : Fin n, M i j * X (Sum.inl i) (Sum.inr j) -
        density M * (2 * ∑ i : Fin m, ∑ j : Fin n, X (Sum.inl i) (Sum.inr j))
        = ∑ i : Fin m, ∑ j : Fin n,
            (2 * (M i j * X (Sum.inl i) (Sum.inr j)) -
              density M * (2 * X (Sum.inl i) (Sum.inr j))) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ = 2 * ∑ i : Fin m, ∑ j : Fin n, (M i j - density M) * X (Sum.inl i) (Sum.inr j) := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring

/-- Perturbation stability of `sdpDisc`: if every entry of `X` has absolute value at most `1`,
then `|sdpDisc M X - sdpDisc M' X| ≤ 4 * ∑ i, ∑ j, |M i j - M' i j|`. -/
theorem abs_sdpDisc_sub_le {m n : ℕ} (M M' : Matrix (Fin m) (Fin n) ℝ)
    {X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hX : ∀ a b, |X a b| ≤ 1) :
    |sdpDisc M X - sdpDisc M' X| ≤ 4 * ∑ i : Fin m, ∑ j : Fin n, |M i j - M' i j| := by
  have hdiff : sdpDisc M X - sdpDisc M' X =
      frobInner X (bipartiteSymm M - bipartiteSymm M') -
        (density M - density M') * frobInner X (completeBipartiteMatrix m n) := by
    simp only [sdpDisc_def, frobInner_sub_right]
    ring
  have h1 : |frobInner X (bipartiteSymm M - bipartiteSymm M')| ≤
      2 * ∑ i : Fin m, ∑ j : Fin n, |M i j - M' i j| := by
    simp only [frobInner_def, Matrix.sub_apply, Fintype.sum_sum_type,
      bipartiteSymm_apply_inl_inl, bipartiteSymm_apply_inl_inr, bipartiteSymm_apply_inr_inl,
      bipartiteSymm_apply_inr_inr, sub_self, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    refine (abs_add_le _ _).trans ?_
    have hL1 : |∑ i : Fin m, ∑ j : Fin n, X (Sum.inl i) (Sum.inr j) * (M i j - M' i j)| ≤
        ∑ i : Fin m, ∑ j : Fin n, |M i j - M' i j| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hX _ _)
    have hL2 : |∑ j : Fin n, ∑ i : Fin m, X (Sum.inr j) (Sum.inl i) * (M i j - M' i j)| ≤
        ∑ i : Fin m, ∑ j : Fin n, |M i j - M' i j| := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j i ↦ X (Sum.inr j) (Sum.inl i) * (M i j - M' i j))]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hX _ _)
    linarith
  have h2 : |(density M - density M') * frobInner X (completeBipartiteMatrix m n)| ≤
      2 * ∑ i : Fin m, ∑ j : Fin n, |M i j - M' i j| := by
    by_cases hmn : (m : ℝ) * (n : ℝ) = 0
    · rcases mul_eq_zero.mp hmn with hm | hn
      · have hm0 : m = 0 := Nat.cast_eq_zero.mp hm
        subst hm0
        simp [frobInner_def]
      · have hn0 : n = 0 := Nat.cast_eq_zero.mp hn
        subst hn0
        simp [frobInner_def]
    · have hL : |frobInner X (completeBipartiteMatrix m n)| ≤ 2 * ((m : ℝ) * (n : ℝ)) := by
        simp only [frobInner_def, Fintype.sum_sum_type, completeBipartiteMatrix_apply_inl_inl,
          completeBipartiteMatrix_apply_inl_inr, completeBipartiteMatrix_apply_inr_inl,
          completeBipartiteMatrix_apply_inr_inr, mul_zero, mul_one, Finset.sum_const_zero,
          add_zero, zero_add]
        refine (abs_add_le _ _).trans ?_
        have hA : |∑ i : Fin m, ∑ j : Fin n, X (Sum.inl i) (Sum.inr j)| ≤ (m : ℝ) * (n : ℝ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc
            ∑ i : Fin m, |∑ j : Fin n, X (Sum.inl i) (Sum.inr j)|
                ≤ ∑ i : Fin m, ∑ j : Fin n, |X (Sum.inl i) (Sum.inr j)| :=
                  Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin m, ∑ _j : Fin n, (1 : ℝ) :=
                  Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hX _ _
            _ = (m : ℝ) * (n : ℝ) := by simp
        have hB : |∑ j : Fin n, ∑ i : Fin m, X (Sum.inr j) (Sum.inl i)| ≤ (m : ℝ) * (n : ℝ) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc
            ∑ j : Fin n, |∑ i : Fin m, X (Sum.inr j) (Sum.inl i)|
                ≤ ∑ j : Fin n, ∑ i : Fin m, |X (Sum.inr j) (Sum.inl i)| :=
                  Finset.sum_le_sum fun j _ ↦ Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin n, ∑ _i : Fin m, (1 : ℝ) :=
                  Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hX _ _
            _ = (m : ℝ) * (n : ℝ) := by simp [mul_comm]
        linarith
      have hdens : |density M - density M'| * ((m : ℝ) * (n : ℝ)) ≤
          ∑ i : Fin m, ∑ j : Fin n, |M i j - M' i j| := by
        have hmn_pos : 0 < (m : ℝ) * (n : ℝ) :=
          lt_of_le_of_ne (by positivity) (Ne.symm hmn)
        rw [density_def, density_def, ← sub_div, abs_div, abs_of_pos hmn_pos, div_mul_cancel₀ _ hmn,
          onesCount_def, onesCount_def, ← Finset.sum_sub_distrib]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
      calc
        |(density M - density M') * frobInner X (completeBipartiteMatrix m n)|
            = |density M - density M'| * |frobInner X (completeBipartiteMatrix m n)| := abs_mul _ _
        _ ≤ |density M - density M'| * (2 * ((m : ℝ) * (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hL (abs_nonneg _)
        _ = 2 * (|density M - density M'| * ((m : ℝ) * (n : ℝ))) := by ring
        _ ≤ 2 * ∑ i : Fin m, ∑ j : Fin n, |M i j - M' i j| :=
              mul_le_mul_of_nonneg_left hdens (by norm_num)
  rw [hdiff]
  exact (abs_sub _ _).trans (by linarith)

/-- Feasible set for the semidefinite discrepancy relaxation `pdisc`: positive semidefinite
`(m + n) × (m + n)` real matrices with diagonal entries at most `1`. -/
def sdpFeasibleSet (m n : ℕ) : Set (Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) :=
  {X | X.PosSemidef ∧ ∀ a, X a a ≤ 1}

/-- Definitional formula for `sdpFeasibleSet`. -/
lemma sdpFeasibleSet_def (m n : ℕ) :
    sdpFeasibleSet m n = {X | X.PosSemidef ∧ ∀ a, X a a ≤ 1} := by rfl

@[simp, grind =]
lemma mem_sdpFeasibleSet_iff {m n : ℕ} {X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} :
    X ∈ sdpFeasibleSet m n ↔ X.PosSemidef ∧ ∀ a, X a a ≤ 1 := by rfl

/-- The zero matrix belongs to `sdpFeasibleSet m n`. -/
lemma zero_mem_sdpFeasibleSet (m n : ℕ) :
    (0 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) ∈ sdpFeasibleSet m n :=
  ⟨Matrix.PosSemidef.zero, fun _ ↦ by norm_num⟩

/-- The feasible SDP set `sdpFeasibleSet m n` is nonempty. -/
lemma sdpFeasibleSet_nonempty (m n : ℕ) : (sdpFeasibleSet m n).Nonempty :=
  ⟨0, zero_mem_sdpFeasibleSet m n⟩

/-- The feasible SDP set `sdpFeasibleSet m n` is closed in
`Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ`. -/
theorem isClosed_sdpFeasibleSet (m n : ℕ) : IsClosed (sdpFeasibleSet m n) := by
  have h1 : IsClosed {X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ | X.PosSemidef} :=
    isClosed_setOfPred_posSemidef
  have h2 : IsClosed {X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ | ∀ a, X a a ≤ 1} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a ↦ isClosed_le (continuous_id.matrix_elem a a) continuous_const
  exact h1.inter h2

/-- Every entry of a matrix in `sdpFeasibleSet m n` has absolute value at most `1`. -/
theorem abs_apply_le_one_of_mem_sdpFeasibleSet {m n : ℕ}
    {X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hX : X ∈ sdpFeasibleSet m n)
    (a b : Fin m ⊕ Fin n) : |X a b| ≤ 1 := by
  rcases hX with ⟨hpsd, hdiag⟩
  have hdiag_nonneg : ∀ i : Fin m ⊕ Fin n, 0 ≤ X i i := fun i ↦ hpsd.diag_nonneg
  have hnorm_diag : ∀ i : Fin m ⊕ Fin n, ‖X i i‖ ≤ 1 := fun i ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hdiag_nonneg i)]
    exact hdiag i
  simpa [Real.norm_eq_abs] using hpsd.norm_le_of_norm_apply_self_le hnorm_diag a b

/-- The feasible SDP set `sdpFeasibleSet m n` is compact. -/
theorem isCompact_sdpFeasibleSet (m n : ℕ) : IsCompact (sdpFeasibleSet m n) := by
  refine (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).matrix.of_isClosed_subset
    (isClosed_sdpFeasibleSet m n) fun X hX ↦ Set.mem_matrix.mpr fun a b ↦ ?_
  exact abs_le.mp (abs_apply_le_one_of_mem_sdpFeasibleSet hX a b)

/-- Semidefinite discrepancy `pdisc(M)`, defined as the supremum of `sdpDisc M X` over all
positive semidefinite matrices `X` with diagonal entries at most `1`. -/
noncomputable def pdisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  sSup (sdpDisc M '' sdpFeasibleSet m n)

/-- Definitional formula for `pdisc`. -/
lemma pdisc_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    pdisc M = sSup (sdpDisc M '' sdpFeasibleSet m n) := by rfl

private lemma continuous_sdpDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Continuous (sdpDisc M) := by
  have hfrob : ∀ Y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ,
      Continuous fun X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ ↦ frobInner X Y := fun Y ↦ by
    simp only [frobInner_def]
    exact continuous_finsetSum _ fun a _ ↦ continuous_finsetSum _ fun b _ ↦
      (continuous_id.matrix_elem a b).mul continuous_const
  have h1 : Continuous fun X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ ↦
      frobInner X (bipartiteSymm M) := hfrob _
  have h2 : Continuous fun X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ ↦
      density M * frobInner X (completeBipartiteMatrix m n) := continuous_const.mul (hfrob _)
  rw [show sdpDisc M = fun X ↦
      frobInner X (bipartiteSymm M) - density M * frobInner X (completeBipartiteMatrix m n)
    from funext (sdpDisc_def M)]
  exact h1.sub h2

/-- The image of `sdpFeasibleSet m n` under `sdpDisc M` is bounded above. -/
lemma bddAbove_image_sdpFeasibleSet {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    BddAbove (sdpDisc M '' sdpFeasibleSet m n) :=
  (isCompact_sdpFeasibleSet m n).bddAbove_image (continuous_sdpDisc M).continuousOn

/-- Every feasible matrix `X ∈ sdpFeasibleSet m n` satisfies `sdpDisc M X ≤ pdisc M`. -/
lemma sdpDisc_le_pdisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ} (hX : X ∈ sdpFeasibleSet m n) :
    sdpDisc M X ≤ pdisc M :=
  le_csSup (bddAbove_image_sdpFeasibleSet M) ⟨X, hX, rfl⟩

/-- `pdisc M` is nonnegative. -/
lemma pdisc_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ pdisc M := by
  simpa using sdpDisc_le_pdisc M (zero_mem_sdpFeasibleSet m n)

/-- **Attainment of `pdisc M`**: by compactness of `sdpFeasibleSet m n`, there exists a positive
semidefinite matrix `X` with `∀ a, X a a ≤ 1` achieving `sdpDisc M X = pdisc M`. -/
theorem exists_posSemidef_diag_le_one_sdpDisc_eq_pdisc {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) ℝ) :
    ∃ X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ,
      X.PosSemidef ∧ (∀ a, X a a ≤ 1) ∧ sdpDisc M X = pdisc M := by
  obtain ⟨X, hX, hmax⟩ := (isCompact_sdpFeasibleSet m n).exists_isMaxOn
    (sdpFeasibleSet_nonempty m n) (continuous_sdpDisc M).continuousOn
  have heq : sdpDisc M X = pdisc M := by
    refine le_antisymm (sdpDisc_le_pdisc M hX) ?_
    exact csSup_le ((sdpFeasibleSet_nonempty m n).image _)
      (by rintro _ ⟨Y, hY, rfl⟩; exact hmax hY)
  exact ⟨X, hX.1, hX.2, heq⟩

/-- **Exact identity `pdisc M = 2 * vecDisc M`**: every feasible SDP matrix is the Gram matrix of
unit-ball vectors in `EuclideanSpace ℝ (Fin (m + n))`, and conversely. -/
theorem pdisc_eq_two_mul_vecDisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    pdisc M = 2 * vecDisc M := by
  classical
  refine le_antisymm ?_ ?_
  · rw [pdisc_def]
    refine csSup_le ((sdpFeasibleSet_nonempty m n).image _) ?_
    rintro _ ⟨X, ⟨hX_psd, hX_diag⟩, rfl⟩
    let R := CFC.sqrt X
    have hR : R * Rᵀ = X := hX_psd.sqrt_mul_transpose_sqrt
    let u : Fin m ⊕ Fin n → EuclideanSpace ℝ (Fin (m + n)) := fun a ↦
      WithLp.toLp 2 (fun k : Fin (m + n) ↦ R a (finSumFinEquiv.symm k))
    have hu_inner : ∀ a b, ⟪u a, u b⟫_ℝ = X a b := fun a b ↦ by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [u, star_trivial, dotProduct]
      have hcomm :
          ∑ k : Fin (m + n), R b (finSumFinEquiv.symm k) * R a (finSumFinEquiv.symm k) =
            ∑ k : Fin (m + n), R a (finSumFinEquiv.symm k) * R b (finSumFinEquiv.symm k) :=
        Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      have hsum :
          ∑ k : Fin (m + n), R a (finSumFinEquiv.symm k) * R b (finSumFinEquiv.symm k) =
            ∑ c : Fin m ⊕ Fin n, R a c * R b c :=
        Equiv.sum_comp finSumFinEquiv.symm (fun c ↦ R a c * R b c)
      rw [hcomm, hsum]
      have hab := congrFun (congrFun hR a) b
      simpa [Matrix.mul_apply, Matrix.transpose_apply] using hab
    have hu_norm : ∀ a, ‖u a‖ ≤ 1 := fun a ↦ by
      have hsq : ‖u a‖ ^ 2 ≤ 1 := by
        rw [← real_inner_self_eq_norm_sq, hu_inner a a]
        exact hX_diag a
      nlinarith [norm_nonneg (u a)]
    let v : Fin m → EuclideanSpace ℝ (Fin (m + n)) := fun i ↦ u (Sum.inl i)
    let w : Fin n → EuclideanSpace ℝ (Fin (m + n)) := fun j ↦ u (Sum.inr j)
    have hsymm : X.IsSymm := hX_psd.isHermitian
    rw [sdpDisc_eq_two_mul_sum_of_isSymm M hsymm]
    have hsum_eq :
        ∑ i : Fin m, ∑ j : Fin n, (M i j - density M) * X (Sum.inl i) (Sum.inr j) =
          ∑ i : Fin m, ∑ j : Fin n, (M i j - density M) * ⟪v i, w j⟫_ℝ := by
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hu_inner (Sum.inl i) (Sum.inr j)]
    rw [hsum_eq]
    exact mul_le_mul_of_nonneg_left
      (sum_inner_le_vecDisc M (fun i ↦ hu_norm (Sum.inl i)) (fun j ↦ hu_norm (Sum.inr j)))
      (by norm_num)
  · have hhalf : vecDisc M ≤ pdisc M / 2 := by
      rw [vecDisc_def]
      have hne : {r : ℝ | ∃ (v : Fin m → EuclideanSpace ℝ (Fin (m + n)))
          (w : Fin n → EuclideanSpace ℝ (Fin (m + n))),
          (∀ i, ‖v i‖ ≤ 1) ∧ (∀ j, ‖w j‖ ≤ 1) ∧
          r = ∑ i : Fin m, ∑ j : Fin n, (M i j - density M) * ⟪v i, w j⟫_ℝ}.Nonempty :=
        ⟨0, 0, 0, fun _ ↦ by simp, fun _ ↦ by simp, by simp⟩
      refine csSup_le hne ?_
      rintro r ⟨v, w, hv, hw, rfl⟩
      let u : Fin m ⊕ Fin n → EuclideanSpace ℝ (Fin (m + n)) := Sum.elim v w
      let A : Matrix (Fin (m + n)) (Fin m ⊕ Fin n) ℝ := Matrix.of fun k a ↦ u a k
      let X : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := Aᵀ * A
      have hX_psd : X.PosSemidef := by
        simpa [X] using Matrix.posSemidef_conjTranspose_mul_self A
      have hX_entry : ∀ a b, X a b = ⟪u a, u b⟫_ℝ := fun a b ↦ by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [X, A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
          star_trivial, dotProduct]
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      have hX_diag : ∀ a, X a a ≤ 1 := fun a ↦ by
        rw [hX_entry a a, real_inner_self_eq_norm_sq]
        have hu : ‖u a‖ ≤ 1 := by
          rcases a with i | j
          · exact hv i
          · exact hw j
        nlinarith [norm_nonneg (u a)]
      have hX_mem : X ∈ sdpFeasibleSet m n := ⟨hX_psd, hX_diag⟩
      have hsdp_eq : sdpDisc M X =
          2 * ∑ i : Fin m, ∑ j : Fin n, (M i j - density M) * ⟪v i, w j⟫_ℝ := by
        have hsymm : X.IsSymm := Matrix.isHermitian_iff_isSymm.mp hX_psd.isHermitian
        rw [sdpDisc_eq_two_mul_sum_of_isSymm M hsymm]
        refine congrArg (2 * ·) (Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ ?_)
        rw [hX_entry (Sum.inl i) (Sum.inr j)]
        rfl
      have hle := sdpDisc_le_pdisc M hX_mem
      rw [hsdp_eq] at hle
      linarith
    linarith

/-- Lower bound `2 * disc M ≤ pdisc M`. -/
theorem two_mul_disc_le_pdisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    2 * disc M ≤ pdisc M := by
  rw [pdisc_eq_two_mul_vecDisc]
  linarith [disc_le_vecDisc M]

/-- Upper bound `pdisc M ≤ 64 * disc M`. -/
theorem pdisc_le_mul_disc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    pdisc M ≤ 64 * disc M := by
  rw [pdisc_eq_two_mul_vecDisc]
  linarith [vecDisc_le_mul_disc M]

/-- Two-sided equivalence of `disc M` and `pdisc M`: `2 * disc M ≤ pdisc M ≤ 64 * disc M`. -/
theorem disc_pdisc_bounds {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    2 * disc M ≤ pdisc M ∧ pdisc M ≤ 64 * disc M :=
  ⟨two_mul_disc_le_pdisc M, pdisc_le_mul_disc M⟩

/-- Equivalence of `pdisc M` with `posDisc M` and `negDisc M` within explicit universal
constants. -/
theorem claim_pdisc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    2 * posDisc M ≤ pdisc M ∧ pdisc M ≤ 192 * posDisc M ∧
      (2 / 3 : ℝ) * negDisc M ≤ pdisc M ∧ pdisc M ≤ 576 * negDisc M := by
  rw [pdisc_eq_two_mul_vecDisc]
  obtain ⟨h1, h2, h3, h4⟩ := claim_vecDisc M
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Existential constant-factor formulation of `pdisc M = Θ(posDisc M) = Θ(negDisc M)`. -/
theorem claim_pdisc_theta :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ d₁ > 0, ∃ d₂ > 0, ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ),
      c₁ * posDisc M ≤ pdisc M ∧ pdisc M ≤ c₂ * posDisc M ∧
      d₁ * negDisc M ≤ pdisc M ∧ pdisc M ≤ d₂ * negDisc M :=
  ⟨2, by norm_num, 192, by norm_num, 2 / 3, by norm_num, 576, by norm_num,
    fun _ _ M ↦ claim_pdisc M⟩

end SemidefiniteDiscrepancy

/-! ### 3. Kronecker Blow-Up Scaling -/

section TensorBlowupScaling

/-- Square `(m * n) × (m * n)` `Fin`-indexed representation of `tensorBlowup M`, obtained by
reindexing rows via `finProdFinEquiv.symm` and columns via
`finProdFinEquiv.symm ∘ Fin.cast (Nat.mul_comm m n)`. -/
def tensorBlowupFin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (m * n)) (Fin (m * n)) ℝ :=
  (tensorBlowup M).submatrix finProdFinEquiv.symm
    (finProdFinEquiv.symm ∘ Fin.cast (Nat.mul_comm m n))

/-- Definitional formula for `tensorBlowupFin`. -/
lemma tensorBlowupFin_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    tensorBlowupFin M =
      (tensorBlowup M).submatrix finProdFinEquiv.symm
        (finProdFinEquiv.symm ∘ Fin.cast (Nat.mul_comm m n)) := by rfl

@[simp, grind =]
lemma tensorBlowupFin_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (p q : Fin (m * n)) :
    tensorBlowupFin M p q =
      M (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m n) q)).1 := by
  rw [tensorBlowupFin_def, Matrix.submatrix_apply, Function.comp_apply, tensorBlowup_apply]

/-- The square Kronecker blow-up `tensorBlowupFin M` preserves matrix rank. -/
theorem rank_tensorBlowupFin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (tensorBlowupFin M).rank = M.rank := by
  let e₁ : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  let e₂ : Fin (m * n) ≃ Fin n × Fin m :=
    (finCongr (Nat.mul_comm m n)).trans finProdFinEquiv.symm
  have heq : tensorBlowupFin M = (tensorBlowup M).submatrix e₁ e₂ := by
    ext p q
    rfl
  have h1 : (tensorBlowupFin M).rank ≤ (tensorBlowup M).rank := by
    rw [heq]
    exact Matrix.rank_submatrix_le (tensorBlowup M) e₁ e₂
  have h2 : (tensorBlowup M).rank ≤ (tensorBlowupFin M).rank := by
    have hback : tensorBlowup M = (tensorBlowupFin M).submatrix e₁.symm e₂.symm := by
      ext p q
      simp [heq]
    conv_lhs => rw [hback]
    exact Matrix.rank_submatrix_le (tensorBlowupFin M) e₁.symm e₂.symm
  exact (le_antisymm h1 h2).trans (rank_tensorBlowup M)

/-- The Kronecker blow-up `tensorBlowupFin M` of a binary matrix is binary. -/
lemma isBinaryMatrix_tensorBlowup {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsBinaryMatrix M) : IsBinaryMatrix (tensorBlowupFin M) :=
  isBinaryMatrix_iff.mpr fun p q ↦ by
    rw [tensorBlowupFin_apply]
    exact isBinaryMatrix_iff.mp hM _ _

/-- `onesCount (tensorBlowupFin M) = (m : ℝ) * (n : ℝ) * onesCount M`. -/
theorem onesCount_tensorBlowup {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    onesCount (tensorBlowupFin M) = (m : ℝ) * (n : ℝ) * onesCount M := by
  rw [onesCount_def, onesCount_def]
  let e₁ : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
  let e₂ : Fin (m * n) ≃ Fin n × Fin m :=
    (finCongr (Nat.mul_comm m n)).trans finProdFinEquiv.symm
  have hreidx :
      ∑ p : Fin (m * n), ∑ q : Fin (m * n), tensorBlowupFin M p q =
        ∑ p' : Fin m × Fin n, ∑ q' : Fin n × Fin m, M p'.1 q'.1 := by
    calc
      ∑ p : Fin (m * n), ∑ q : Fin (m * n), tensorBlowupFin M p q
          = ∑ p : Fin (m * n), ∑ q : Fin (m * n), M (e₁ p).1 (e₂ q).1 := by
            refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
            rw [tensorBlowupFin_apply]
            rfl
      _ = ∑ p : Fin (m * n), ∑ q' : Fin n × Fin m, M (e₁ p).1 q'.1 := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            exact Equiv.sum_comp e₂ (fun q' : Fin n × Fin m ↦ M (e₁ p).1 q'.1)
      _ = ∑ p' : Fin m × Fin n, ∑ q' : Fin n × Fin m, M p'.1 q'.1 :=
            Equiv.sum_comp e₁ (fun p' : Fin m × Fin n ↦
              ∑ q' : Fin n × Fin m, M p'.1 q'.1)
  rw [hreidx, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  calc
    ∑ i : Fin m, (n : ℝ) * ∑ j : Fin n, (m : ℝ) * M i j
        = ∑ i : Fin m, (m : ℝ) * (n : ℝ) * ∑ j : Fin n, M i j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum]
          ring
    _ = (m : ℝ) * (n : ℝ) * ∑ i : Fin m, ∑ j : Fin n, M i j := by
          rw [← Finset.mul_sum]

/-- The Kronecker blow-up preserves entry density:
`density (tensorBlowupFin M) = density M`. -/
theorem density_tensorBlowup {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    density (tensorBlowupFin M) = density M := by
  rw [density_def, density_def, onesCount_tensorBlowup]
  by_cases hmn : (m : ℝ) * (n : ℝ) = 0
  · have hcast : ((m * n : ℕ) : ℝ) = 0 := by
      push_cast
      exact hmn
    simp [hmn, hcast]
  · push_cast
    field_simp

/-- Scaling of `boxDisc` under Kronecker blow-up:
`boxDisc (tensorBlowupFin M) = (m : ℝ) * (n : ℝ) * boxDisc M`. -/
theorem boxDisc_tensorBlowup {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    boxDisc (tensorBlowupFin M) = (m : ℝ) * (n : ℝ) * boxDisc M := by
  by_cases hmn : m = 0 ∨ n = 0
  · have hmn0 : m * n = 0 := by rcases hmn with rfl | rfl <;> simp
    have hmnR : (m : ℝ) * (n : ℝ) = 0 := by rcases hmn with rfl | rfl <;> simp
    have hL : boxDisc (tensorBlowupFin M) = 0 := by
      rw [boxDisc_def]
      have hset : {r : ℝ | ∃ (x : Fin (m * n) → ℝ) (y : Fin (m * n) → ℝ),
          (∀ p, x p ∈ Set.Icc (-1) 1) ∧ (∀ q, y q ∈ Set.Icc (-1) 1) ∧
          r = bilinearDisc (tensorBlowupFin M) x y} = {0} := by
        ext r
        constructor
        · rintro ⟨x, y, _, _, rfl⟩
          simp [bilinearDisc_def, hmn0]
        · rintro rfl
          refine ⟨0, 0, fun _ ↦ ⟨by norm_num, by norm_num⟩,
            fun _ ↦ ⟨by norm_num, by norm_num⟩, ?_⟩
          simp [bilinearDisc_def, hmn0]
      rw [hset, csSup_singleton]
    rw [hL, hmnR, zero_mul]
  · push Not at hmn
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmn.1)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hmn.2)
    have hmn_pos : (0 : ℝ) < (m : ℝ) * (n : ℝ) := mul_pos hm_pos hn_pos
    let e₁ : Fin (m * n) ≃ Fin m × Fin n := finProdFinEquiv.symm
    let e₂ : Fin (m * n) ≃ Fin n × Fin m :=
      (finCongr (Nat.mul_comm m n)).trans finProdFinEquiv.symm
    have hbil : ∀ (u v : Fin (m * n) → ℝ),
        bilinearDisc (tensorBlowupFin M) u v =
          (m : ℝ) * (n : ℝ) * bilinearDisc M
            (fun i ↦ (∑ a : Fin n, u (e₁.symm (i, a))) / n)
            (fun j ↦ (∑ b : Fin m, v (e₂.symm (j, b))) / m) := by
      intro u v
      rw [bilinearDisc_def, bilinearDisc_def]
      have hreidx :
          ∑ p : Fin (m * n), ∑ q : Fin (m * n),
              u p * (tensorBlowupFin M p q - density (tensorBlowupFin M)) * v q =
            ∑ p' : Fin m × Fin n, ∑ q' : Fin n × Fin m,
              u (e₁.symm p') * (M p'.1 q'.1 - density M) * v (e₂.symm q') := by
        calc
          ∑ p : Fin (m * n), ∑ q : Fin (m * n),
              u p * (tensorBlowupFin M p q - density (tensorBlowupFin M)) * v q
              = ∑ p : Fin (m * n), ∑ q' : Fin n × Fin m,
                  u p * (M (e₁ p).1 q'.1 - density M) * v (e₂.symm q') := by
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                refine (Equiv.sum_comp e₂.symm fun q ↦
                  u p * (tensorBlowupFin M p q - density (tensorBlowupFin M)) * v q).symm.trans ?_
                refine Finset.sum_congr rfl fun q' _ ↦ ?_
                rw [tensorBlowupFin_apply, density_tensorBlowup]
                have hcast :
                    finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m n) (e₂.symm q')) = q' := by
                  simp [e₂]
                rw [hcast]
          _ = ∑ p' : Fin m × Fin n, ∑ q' : Fin n × Fin m,
                u (e₁.symm p') * (M p'.1 q'.1 - density M) * v (e₂.symm q') := by
              refine (Equiv.sum_comp e₁.symm fun p ↦
                ∑ q' : Fin n × Fin m, u p * (M (e₁ p).1 q'.1 - density M) *
                  v (e₂.symm q')).symm.trans ?_
              refine Finset.sum_congr rfl fun p' _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
              simp
      rw [hreidx, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      calc
        ∑ i : Fin m, ∑ a : Fin n, ∑ j : Fin n, ∑ b : Fin m,
            u (e₁.symm (i, a)) * (M i j - density M) * v (e₂.symm (j, b))
            = ∑ i : Fin m, ∑ j : Fin n,
                (∑ a : Fin n, u (e₁.symm (i, a))) * (M i j - density M) *
                  (∑ b : Fin m, v (e₂.symm (j, b))) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_comm]
              simp only [Finset.sum_mul, Finset.mul_sum]
        _ = (m : ℝ) * (n : ℝ) * ∑ i : Fin m, ∑ j : Fin n,
              ((∑ a : Fin n, u (e₁.symm (i, a))) / n) * (M i j - density M) *
                ((∑ b : Fin m, v (e₂.symm (j, b))) / m) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            field_simp
    refine le_antisymm ?_ ?_
    · rw [boxDisc_def]
      refine csSup_le ⟨0, 0, 0, fun _ ↦ ⟨by norm_num, by norm_num⟩,
        fun _ ↦ ⟨by norm_num, by norm_num⟩, by simp [bilinearDisc_def]⟩ ?_
      rintro r ⟨u, v, hu, hv, rfl⟩
      rw [hbil u v]
      have hx : ∀ i : Fin m, (∑ a : Fin n, u (e₁.symm (i, a))) / n ∈ Set.Icc (-1) 1 := by
        intro i
        rw [Set.mem_Icc, le_div_iff₀ hn_pos, div_le_iff₀ hn_pos]
        constructor
        · calc
            (-1 : ℝ) * n = ∑ _a : Fin n, (-1 : ℝ) := by simp
            _ ≤ ∑ a : Fin n, u (e₁.symm (i, a)) :=
              Finset.sum_le_sum fun a _ ↦ (hu _).1
        · calc
            ∑ a : Fin n, u (e₁.symm (i, a)) ≤ ∑ _a : Fin n, (1 : ℝ) :=
              Finset.sum_le_sum fun a _ ↦ (hu _).2
            _ = 1 * n := by simp
      have hy : ∀ j : Fin n, (∑ b : Fin m, v (e₂.symm (j, b))) / m ∈ Set.Icc (-1) 1 := by
        intro j
        rw [Set.mem_Icc, le_div_iff₀ hm_pos, div_le_iff₀ hm_pos]
        constructor
        · calc
            (-1 : ℝ) * m = ∑ _b : Fin m, (-1 : ℝ) := by simp
            _ ≤ ∑ b : Fin m, v (e₂.symm (j, b)) :=
              Finset.sum_le_sum fun b _ ↦ (hv _).1
        · calc
            ∑ b : Fin m, v (e₂.symm (j, b)) ≤ ∑ _b : Fin m, (1 : ℝ) :=
              Finset.sum_le_sum fun b _ ↦ (hv _).2
            _ = 1 * m := by simp
      exact mul_le_mul_of_nonneg_left (bilinearDisc_le_boxDisc M hx hy) hmn_pos.le
    · rw [← le_div_iff₀' hmn_pos, boxDisc_def]
      refine csSup_le ⟨0, 0, 0, fun _ ↦ ⟨by norm_num, by norm_num⟩,
        fun _ ↦ ⟨by norm_num, by norm_num⟩, by simp [bilinearDisc_def]⟩ ?_
      rintro r ⟨x, y, hx, hy, rfl⟩
      rw [le_div_iff₀' hmn_pos]
      let u : Fin (m * n) → ℝ := fun p ↦ x (e₁ p).1
      let v : Fin (m * n) → ℝ := fun q ↦ y (e₂ q).1
      have hu : ∀ p, u p ∈ Set.Icc (-1) 1 := fun p ↦ hx (e₁ p).1
      have hv : ∀ q, v q ∈ Set.Icc (-1) 1 := fun q ↦ hy (e₂ q).1
      have huv := hbil u v
      have hxavg : (fun i ↦ (∑ a : Fin n, u (e₁.symm (i, a))) / n) = x := funext fun i ↦ by
        simp only [u, Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp
      have hyavg : (fun j ↦ (∑ b : Fin m, v (e₂.symm (j, b))) / m) = y := funext fun j ↦ by
        simp only [v, Equiv.apply_symm_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        field_simp
      rw [hxavg, hyavg] at huv
      rw [← huv]
      exact bilinearDisc_le_boxDisc (tensorBlowupFin M) hu hv

/-- Upper bound `pdisc (tensorBlowupFin M) ≤ 64 * m * n * disc M`. -/
theorem pdisc_tensorBlowup_le_mul_disc {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    pdisc (tensorBlowupFin M) ≤ 64 * (m : ℝ) * (n : ℝ) * disc M := by
  have hp : pdisc (tensorBlowupFin M) = 2 * vecDisc (tensorBlowupFin M) :=
    pdisc_eq_two_mul_vecDisc (tensorBlowupFin M)
  have hv := vecDisc_le_eight_mul_boxDisc (tensorBlowupFin M)
  have hb := boxDisc_tensorBlowup M
  have hd := (disc_boxDisc_bounds M).2
  have hmn : 0 ≤ (m : ℝ) * (n : ℝ) := by positivity
  calc
    pdisc (tensorBlowupFin M) = 2 * vecDisc (tensorBlowupFin M) := hp
    _ ≤ 2 * (8 * boxDisc (tensorBlowupFin M)) := by linarith
    _ = 16 * ((m : ℝ) * (n : ℝ) * boxDisc M) := by rw [hb]; ring
    _ ≤ 16 * ((m : ℝ) * (n : ℝ) * (4 * disc M)) := by
          gcongr
    _ = 64 * (m : ℝ) * (n : ℝ) * disc M := by ring

/-- Lower bound `(m : ℝ) * (n : ℝ) * disc M / 2 ≤ pdisc (tensorBlowupFin M)`. -/
theorem mul_disc_le_pdisc_tensorBlowup {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (m : ℝ) * (n : ℝ) * disc M / 2 ≤ pdisc (tensorBlowupFin M) := by
  have hp : pdisc (tensorBlowupFin M) = 2 * vecDisc (tensorBlowupFin M) :=
    pdisc_eq_two_mul_vecDisc (tensorBlowupFin M)
  have hv := boxDisc_le_vecDisc (tensorBlowupFin M)
  have hb := boxDisc_tensorBlowup M
  have hd := (disc_boxDisc_bounds M).1
  have hmn : 0 ≤ (m : ℝ) * (n : ℝ) := by positivity
  have hd_nn : 0 ≤ disc M := disc_nonneg M
  have htwo : 2 * ((m : ℝ) * (n : ℝ) * disc M) ≤ pdisc (tensorBlowupFin M) := by
    calc
      2 * ((m : ℝ) * (n : ℝ) * disc M)
          ≤ 2 * ((m : ℝ) * (n : ℝ) * boxDisc M) := by gcongr
      _ = 2 * boxDisc (tensorBlowupFin M) := by rw [← hb]
      _ ≤ 2 * vecDisc (tensorBlowupFin M) := by linarith
      _ = pdisc (tensorBlowupFin M) := hp.symm
  have hhalf : (m : ℝ) * (n : ℝ) * disc M / 2 ≤ 2 * ((m : ℝ) * (n : ℝ) * disc M) := by
    have hnonneg : 0 ≤ (m : ℝ) * (n : ℝ) * disc M := mul_nonneg hmn hd_nn
    linarith
  exact hhalf.trans htwo

end TensorBlowupScaling

end Papers.arxiv_2311_18524
