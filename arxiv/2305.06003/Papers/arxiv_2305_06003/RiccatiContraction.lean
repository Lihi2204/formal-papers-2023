module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Sun, Michael Cantoni, "On Riccati
   contraction in time-varying linear-quadratic control", arXiv:2305.06003 (v1),
   https://arxiv.org/abs/2305.06003. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.Matrix.MetricEquivalence
public import PaperLib.Optimization.Control.Riccati.Basic
public import PaperLib.Optimization.Control.TimeVaryingLQR
public import Papers.arxiv_2305_06003.RiemannianMetric

import PaperLib.LinearAlgebra.Matrix.Woodbury

/-!
# Time-Varying Riccati Operator and Contraction in the Riemannian Metric

This module formalizes Section 1 and Section 2 (`\label{sec:contraction}`) of `arXiv:2305.06003v1`:

- Infinite-horizon time-varying linear-quadratic cost built directly on canonical
  `Matrix.ltvTrajectory` and `Matrix.ltvLqrCost`, discrete-time Riccati operator
  $\mathcal{R}_k(P)$ built directly on `Matrix.riccatiStep`, and backward Riccati composition
  $\mathcal{R}_a \circ \mathcal{R}_{a+1} \circ \cdots \circ \mathcal{R}_{a+d-1}$ built directly on
  `Matrix.ltvRiccatiValue`.
- Standing Assumption 1 (`IsStateMatrixInvertible`: $A_k$ non-singular for all
  $k \in \mathbb{N}_0$).
- Lemma 1 (`riccatiOp_eq_lft`): linear fractional transformation representation
  $\mathcal{R}_k(P) = (E_k P + F_k)(G_k P + H_k)^{-1}$ via the Woodbury matrix identity,
  invertibility of $E_k$, and explicit expressions for $F_k E_k^\top$ and $E_k^\top G_k$.
- Proposition 1 (`bougerol_riccati_nonexpansive`, `bougerol_riccati_strict_contraction`): Bougerol's
  non-expansiveness and strict contraction bounds for $\mathcal{R}_k$ with respect to
  `riemannianDist`, proved from the 3-step decomposition
  $\mathcal{R}_k(P) = E_k ((P + E_k^{-1} F_k)^{-1} + E_k^\top G_k E_k)^{-1} E_k^\top$.
- Proposition 2 (`riccatiOp_strict_contraction_of_posDef_surjective`): sufficient condition
  $Q_k \in \mathbb{S}_{++}^n$ and $\mathrm{rank}(B_k) = n$ for strict contraction with explicit
  Woodbury-simplified rate parameters $\zeta_k$ and $\epsilon_k$ using `Matrix.minEig`, together
  with a concrete non-degenerate `2 × 2` witness (`example_prop2_strict_contraction_fin_two`).

## Main declarations

- `lqrTimeVaryingInfiniteCost`, `lqrTimeVaryingInfiniteCost_def`,
  `lqrTimeVaryingInfiniteCost_eq_iSup_finiteCost`, `riccatiOp`, `riccatiOp_def`,
  `riccatiOp_posSemidef`, `riccatiOp_posDef`, `riccatiCompose`, `riccatiCompose_def`,
  `riccatiCompose_zero`, `riccatiCompose_succ`, `riccatiCompose_posSemidef`,
  `rank_eq_card_iff_surjective_mulVec`, `rank_eq_card_iff_injective_mulVec`.
- `IsStateMatrixInvertible`, `isStateMatrixInvertible_def`, `isStateMatrixInvertible_iff`.
- `riccatiLftE`, `riccatiLftE_def`, `riccatiLftF`, `riccatiLftF_def`, `riccatiLftG`,
  `riccatiLftG_def`, `riccatiLftH`, `riccatiLftH_def`, `riccatiOp_eq_lft`,
  `isUnit_riccatiLftE`, `riccatiLftF_mul_transpose_eq`, `transpose_riccatiLftE_mul_G_eq`.
- `riccatiContractionZeta`, `riccatiContractionZeta_def`, `minEig_eq_inf'_eigenvalues`,
  `riccatiContractionEps`, `riccatiContractionEps_def`, `riccatiContractionRate`,
  `riccatiContractionRate_def`, `bougerol_riccati_nonexpansive`,
  `bougerol_riccati_strict_contraction`.
- `riccatiContractionZeta_eq`, `riccatiContractionEps_eq`, `riccatiContractionRate_eq`,
  `riccatiOp_strict_contraction_of_posDef_surjective`,
  `example_prop2_strict_contraction_fin_two`.

## Source correspondence

- `root.tex`, Section 1 (`\eqref{eq:opt_problem}`,
  `\eqref{eq:ricc_1}`) and Section 2 (`\label{sec:contraction}`):
  - Assumption 1 (`\label{asm:a_invertible}`): `IsStateMatrixInvertible`.
  - Lemma 1 (`\label{lemma:rewrite_r}`): `riccatiOp_eq_lft`.
  - Proposition 1 (`\label{prop:contraction}`): `bougerol_riccati_nonexpansive`,
    `bougerol_riccati_strict_contraction`.
  - Proposition 2 (`\label{prop:sufficient_contraction}`):
    `riccatiOp_strict_contraction_of_posDef_surjective`,
    `example_prop2_strict_contraction_fin_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_06003

open Finset Set
open scoped BigOperators Matrix MatrixOrder Matrix.Norms.L2Operator InnerProductSpace
  RealInnerProductSpace

/-! ### Private Woodbury and Positive-Definite Matrix Helpers -/

section Helpers

private lemma posSemidef_conj {n m : Type*} [Finite n] [Fintype m]
    {P : Matrix m m ℝ} (hP : P.PosSemidef) (C : Matrix n m ℝ) :
    (C * P * Cᵀ).PosSemidef := by
  have := Fintype.ofFinite n
  have heq : C * P * Cᵀ = (Cᵀ)ᴴ * P * Cᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  rw [heq]
  exact hP.conjTranspose_mul_mul_same Cᵀ

private lemma posDef_conj_of_surjective {n m : Type*} [Finite n] [Fintype m]
    {P : Matrix m m ℝ} (hP : P.PosDef) {B : Matrix n m ℝ}
    (hB : Function.Surjective B.mulVec) : (B * P * Bᵀ).PosDef := by
  classical
  have := Fintype.ofFinite n
  have hinj : Function.Injective Bᵀ.mulVec := by
    change Function.Injective (Matrix.mulVecLin Bᵀ)
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    ext i
    obtain ⟨v, hv⟩ := hB (Pi.single i 1)
    have h1 : (Pi.single i (1 : ℝ)) ⬝ᵥ x = (B.mulVec v) ⬝ᵥ x := by rw [hv]
    rw [dotProduct_comm (B.mulVec v), Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hx,
      zero_dotProduct, single_dotProduct, one_mul] at h1
    exact h1
  have heq : B * P * Bᵀ = (Bᵀ)ᴴ * P * Bᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  rw [heq]
  exact hP.conjTranspose_mul_mul_same hinj

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

private lemma isUnit_transpose_of_isUnit {A : Matrix n n ℝ} (hA : IsUnit A) : IsUnit Aᵀ := by
  rcases hA with ⟨u, rfl⟩
  exact ⟨⟨(u : Matrix n n ℝ)ᵀ, (↑u⁻¹ : Matrix n n ℝ)ᵀ,
    by rw [← Matrix.transpose_mul, Units.inv_mul, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one]⟩, rfl⟩

private lemma isUnit_nonsing_inv {A : Matrix n n ℝ} (hA : IsUnit A) : IsUnit A⁻¹ := by
  have hdet : IsUnit A⁻¹.det := by
    have h1 := congrArg Matrix.det
      (Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA))
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_ne_zero.mpr fun h0 : A⁻¹.det = 0 ↦ by simp [h0] at h1
  exact (Matrix.isUnit_iff_isUnit_det A⁻¹).mpr hdet

private lemma transpose_nonsing_inv_eq {A : Matrix n n ℝ} (hA : IsUnit A) :
    (Aᵀ)⁻¹ = (A⁻¹)ᵀ := by
  have h : Aᵀ * (A⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA),
      Matrix.transpose_one]
  exact Matrix.inv_eq_right_inv h

private lemma posDef_conj_of_isUnit {P C : Matrix n n ℝ} (hP : P.PosDef) (hC : IsUnit C) :
    (C * P * Cᵀ).PosDef := by
  have hCt : IsUnit Cᵀ := isUnit_transpose_of_isUnit hC
  have heq : C * P * Cᵀ = (Cᵀ)ᴴ * P * Cᵀ := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  rw [heq]
  exact hP.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hCt)

private lemma posDef_transpose_conj_of_isUnit {P C : Matrix n n ℝ} (hP : P.PosDef)
    (hC : IsUnit C) : (Cᵀ * P * C).PosDef := by
  simpa only [Matrix.transpose_transpose] using
    posDef_conj_of_isUnit hP (isUnit_transpose_of_isUnit hC)

end Helpers

/-! ### Section 1: Time-Varying Riccati Operator and Infinite-Horizon LQ Cost -/

section TimeVaryingRiccati

variable {n m : Type*} [Fintype n] [Fintype m]

/-- The time-varying discrete-time Riccati operator (`\eqref{eq:ricc_1}`):
$\mathcal{R}_k(P) = Q_k + A_k^\top (P - P B_k (R_k + B_k^\top P B_k)^{-1} B_k^\top P) A_k$,
defined directly via the canonical `Matrix.riccatiStep (A k) (B k) (Q k) (R k) P`. -/
def riccatiOp [DecidableEq m] (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.riccatiStep (A k) (B k) (Q k) (R k) P

/-- Definitional unfolding of `riccatiOp`. -/
theorem riccatiOp_def [DecidableEq m] (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ) (P : Matrix n n ℝ) :
    riccatiOp A B Q R k P = Matrix.riccatiStep (A k) (B k) (Q k) (R k) P := by rfl

/-- `riccatiOp` preserves positive semidefiniteness when $Q_k \succeq 0$, $R_k \succ 0$, and
$P \succeq 0$. -/
theorem riccatiOp_posSemidef [DecidableEq m] (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ) {P : Matrix n n ℝ}
    (hQ : (Q k).PosSemidef) (hR : (R k).PosDef) (hP : P.PosSemidef) :
    (riccatiOp A B Q R k P).PosSemidef :=
  Matrix.posSemidef_riccatiStep (A k) (B k) hQ hR hP

/-- `riccatiOp` preserves positive definiteness when $A_k$ is invertible, $Q_k \succeq 0$,
$R_k \succ 0$, and $P \succ 0$. -/
theorem riccatiOp_posDef [DecidableEq n] [DecidableEq m]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ) {P : Matrix n n ℝ}
    (hA : IsUnit (A k)) (hQ : (Q k).PosSemidef) (hR : (R k).PosDef) (hP : P.PosDef) :
    (riccatiOp A B Q R k P).PosDef := by
  have hmid_pd : (P⁻¹ + B k * (R k)⁻¹ * (B k)ᵀ).PosDef :=
    hP.inv.add_posSemidef (posSemidef_conj hR.inv.posSemidef (B k))
  have hPinv_inv : (P⁻¹)⁻¹ = P :=
    Matrix.nonsing_inv_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit)
  have hRinv_inv : ((R k)⁻¹)⁻¹ = R k :=
    Matrix.nonsing_inv_nonsing_inv (R k) ((Matrix.isUnit_iff_isUnit_det (R k)).mp hR.isUnit)
  have hwood := hP.inv.woodbury_inv_eq_sub' hR.inv (B k)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hPinv_inv, hRinv_inv] at hwood
  have hricc_eq : riccatiOp A B Q R k P =
      Q k + (A k)ᵀ * (P⁻¹ + B k * (R k)⁻¹ * (B k)ᵀ)⁻¹ * A k := by
    rw [riccatiOp_def, Matrix.riccatiStep_def, Matrix.lqrControlHessian_def, hwood,
      Matrix.mul_sub, Matrix.sub_mul]
    simp only [Matrix.mul_assoc]
    rw [add_sub_assoc]
  rw [hricc_eq, add_comm]
  exact (posDef_transpose_conj_of_isUnit hmid_pd.inv hA).add_posSemidef hQ

/-- Backward $d$-step composition of the time-varying Riccati operator (`\eqref{eq:composition}`):
`riccatiCompose A B Q R a d P = (R_a ∘ R_{a+1} ∘ ⋯ ∘ R_{a+d-1})(P)`, defined directly via
`Matrix.ltvRiccatiValue`. -/
def riccatiCompose [DecidableEq m] (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (a d : ℕ) (P : Matrix n n ℝ) :
    Matrix n n ℝ :=
  Matrix.ltvRiccatiValue A B Q R P (a + d) a

/-- Definitional unfolding of `riccatiCompose`. -/
theorem riccatiCompose_def [DecidableEq m] (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (a d : ℕ) (P : Matrix n n ℝ) :
    riccatiCompose A B Q R a d P = Matrix.ltvRiccatiValue A B Q R P (a + d) a := by rfl

/-- At `d = 0`, `riccatiCompose A B Q R a 0 P = P`. -/
@[simp, grind =]
lemma riccatiCompose_zero [DecidableEq m] (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (a : ℕ) (P : Matrix n n ℝ) :
    riccatiCompose A B Q R a 0 P = P := by
  rw [riccatiCompose_def, add_zero, Matrix.ltvRiccatiValue_self _ _ _ _ _ le_rfl]

/-- Backward step identity
`riccatiCompose A B Q R a (d + 1) P = riccatiOp A B Q R a (riccatiCompose A B Q R (a + 1) d P)`.
-/
@[simp, grind =]
lemma riccatiCompose_succ [DecidableEq m] (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (a d : ℕ) (P : Matrix n n ℝ) :
    riccatiCompose A B Q R a (d + 1) P =
      riccatiOp A B Q R a (riccatiCompose A B Q R (a + 1) d P) := by
  rw [riccatiCompose_def, riccatiCompose_def, riccatiOp_def,
    Matrix.ltvRiccatiValue_lt _ _ _ _ _ (by omega : a < a + (d + 1)),
    show a + (d + 1) = (a + 1) + d by omega]

/-- `riccatiCompose` preserves positive semidefiniteness. -/
theorem riccatiCompose_posSemidef [DecidableEq m] (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (hQ : ∀ k, (Q k).PosSemidef) (hR : ∀ k, (R k).PosDef)
    (a d : ℕ) {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    (riccatiCompose A B Q R a d P).PosSemidef :=
  Matrix.posSemidef_ltvRiccatiValue A B (fun k _ ↦ hQ k) (fun k _ ↦ hR k) hP a

/-- Full row rank (`B.rank = Fintype.card n`) is equivalent to surjectivity of `B.mulVec`. -/
theorem rank_eq_card_iff_surjective_mulVec (B : Matrix n m ℝ) :
    B.rank = Fintype.card n ↔ Function.Surjective B.mulVec := by
  change Module.finrank ℝ B.mulVecLin.range = Fintype.card n ↔ Function.Surjective B.mulVecLin
  rw [← LinearMap.range_eq_top, ← Module.finrank_pi (ι := n) ℝ]
  constructor
  · exact Submodule.eq_top_of_finrank_eq
  · intro htop
    rw [htop, finrank_top]

omit [Fintype m] in
/-- Full column rank (`C.rank = Fintype.card n`) is equivalent to injectivity of `C.mulVec`. -/
theorem rank_eq_card_iff_injective_mulVec (C : Matrix m n ℝ) :
    C.rank = Fintype.card n ↔ Function.Injective C.mulVec := by
  have hrk := LinearMap.finrank_range_add_finrank_ker C.mulVecLin
  rw [Module.finrank_pi ℝ] at hrk
  change C.rank + Module.finrank ℝ C.mulVecLin.ker = Fintype.card n at hrk
  have hiff : C.rank = Fintype.card n ↔ Module.finrank ℝ C.mulVecLin.ker = 0 := by omega
  rw [hiff, Submodule.finrank_eq_zero, LinearMap.ker_eq_bot]
  rfl

/-- Infinite-horizon time-varying linear-quadratic cost
$\sum_{k=0}^{\infty} (x_k^\top Q_k x_k + u_k^\top R_k u_k)$ valued in `ENNReal`, built on
`Matrix.ltvTrajectory`. -/
def lqrTimeVaryingInfiniteCost (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (ξ : n → ℝ) (u : ℕ → m → ℝ) : ENNReal :=
  ∑' k : ℕ, ENNReal.ofReal
    (Matrix.ltvTrajectory A B ξ u k ⬝ᵥ (Q k *ᵥ Matrix.ltvTrajectory A B ξ u k) +
      u k ⬝ᵥ (R k *ᵥ u k))

/-- Definitional series formula for `lqrTimeVaryingInfiniteCost`. -/
theorem lqrTimeVaryingInfiniteCost_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (ξ : n → ℝ) (u : ℕ → m → ℝ) :
    lqrTimeVaryingInfiniteCost A B Q R ξ u =
      ∑' k : ℕ, ENNReal.ofReal
        (Matrix.ltvTrajectory A B ξ u k ⬝ᵥ (Q k *ᵥ Matrix.ltvTrajectory A B ξ u k) +
          u k ⬝ᵥ (R k *ᵥ u k)) := by rfl

/-- When $Q_k \succeq 0$ and $R_k \succ 0$, the infinite-horizon LQ cost equals the supremum of
the zero-terminal-cost finite-horizon LQ costs `Matrix.ltvLqrCost` over all horizons
$N \in \mathbb{N}_0$. -/
theorem lqrTimeVaryingInfiniteCost_eq_iSup_finiteCost
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ)
    (hQ : ∀ k, (Q k).PosSemidef) (hR : ∀ k, (R k).PosDef)
    (ξ : n → ℝ) (u : ℕ → m → ℝ) :
    lqrTimeVaryingInfiniteCost A B Q R ξ u =
      ⨆ N : ℕ, ENNReal.ofReal (Matrix.ltvLqrCost A B Q R 0 N ξ u) := by
  rw [lqrTimeVaryingInfiniteCost_def, ENNReal.tsum_eq_iSup_nat]
  refine iSup_congr fun N ↦ ?_
  rw [Matrix.ltvLqrCost_def, Matrix.zero_mulVec, dotProduct_zero, add_zero,
    ENNReal.ofReal_sum_of_nonneg]
  intro k _
  exact add_nonneg ((hQ k).dotProduct_mulVec_nonneg _)
    ((hR k).posSemidef.dotProduct_mulVec_nonneg _)

end TimeVaryingRiccati

/-! ### Section 2: Linear Fractional Representation and Bougerol Contraction -/

section RiccatiLFTAndContraction

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- Standing Assumption 1 (`\label{asm:a_invertible}`): the state transition matrix $A_k$ is
non-singular for every $k \in \mathbb{N}_0$. -/
def IsStateMatrixInvertible (A : ℕ → Matrix n n ℝ) : Prop :=
  ∀ k : ℕ, IsUnit (A k)

/-- Definitional unfolding of `IsStateMatrixInvertible`. -/
theorem isStateMatrixInvertible_def (A : ℕ → Matrix n n ℝ) :
    IsStateMatrixInvertible A = (∀ k : ℕ, IsUnit (A k)) := by rfl

/-- Characterization of `IsStateMatrixInvertible`. -/
@[simp, grind =]
lemma isStateMatrixInvertible_iff {A : ℕ → Matrix n n ℝ} :
    IsStateMatrixInvertible A ↔ ∀ k : ℕ, IsUnit (A k) := by
  rw [isStateMatrixInvertible_def]

/-- Matrix $E_k := A_k^\top + Q_k A_k^{-1} B_k R_k^{-1} B_k^\top$ in `\eqref{eq:e_k}`. -/
def riccatiLftE (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ) : Matrix n n ℝ :=
  (A k)ᵀ + Q k * (A k)⁻¹ * B k * (R k)⁻¹ * (B k)ᵀ

/-- Definitional unfolding of `riccatiLftE`. -/
theorem riccatiLftE_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ) :
    riccatiLftE A B Q R k = (A k)ᵀ + Q k * (A k)⁻¹ * B k * (R k)⁻¹ * (B k)ᵀ := by rfl

/-- Matrix $F_k := Q_k A_k^{-1}$ in `\eqref{eq:efgh}`. -/
def riccatiLftF (A : ℕ → Matrix n n ℝ) (Q : ℕ → Matrix n n ℝ) (k : ℕ) : Matrix n n ℝ :=
  Q k * (A k)⁻¹

/-- Definitional unfolding of `riccatiLftF`. -/
theorem riccatiLftF_def (A : ℕ → Matrix n n ℝ) (Q : ℕ → Matrix n n ℝ) (k : ℕ) :
    riccatiLftF A Q k = Q k * (A k)⁻¹ := by rfl

/-- Matrix $G_k := A_k^{-1} B_k R_k^{-1} B_k^\top$ in `\eqref{eq:efgh}`. -/
def riccatiLftG (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (R : ℕ → Matrix m m ℝ) (k : ℕ) : Matrix n n ℝ :=
  (A k)⁻¹ * B k * (R k)⁻¹ * (B k)ᵀ

/-- Definitional unfolding of `riccatiLftG`. -/
theorem riccatiLftG_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (R : ℕ → Matrix m m ℝ) (k : ℕ) :
    riccatiLftG A B R k = (A k)⁻¹ * B k * (R k)⁻¹ * (B k)ᵀ := by rfl

/-- Matrix $H_k := A_k^{-1}$ in `\eqref{eq:efgh}`. -/
def riccatiLftH (A : ℕ → Matrix n n ℝ) (k : ℕ) : Matrix n n ℝ :=
  (A k)⁻¹

/-- Definitional unfolding of `riccatiLftH`. -/
theorem riccatiLftH_def (A : ℕ → Matrix n n ℝ) (k : ℕ) :
    riccatiLftH A k = (A k)⁻¹ := by rfl

/-- **Lemma 1 (`\label{lemma:rewrite_r}`)**: under $A_k$ non-singular, $R_k \succ 0$, and
$P \succ 0$, $G_k P + H_k$ is invertible and
$\mathcal{R}_k(P) = (E_k P + F_k)(G_k P + H_k)^{-1}$. -/
theorem riccatiOp_eq_lft (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ) {P : Matrix n n ℝ}
    (hA : IsUnit (A k)) (hR : (R k).PosDef) (hP : P.PosDef) :
    IsUnit (riccatiLftG A B R k * P + riccatiLftH A k) ∧
      riccatiOp A B Q R k P =
        (riccatiLftE A B Q R k * P + riccatiLftF A Q k) *
          (riccatiLftG A B R k * P + riccatiLftH A k)⁻¹ := by
  have hA_inv : IsUnit (A k)⁻¹ := isUnit_nonsing_inv hA
  have hRinv_inv : ((R k)⁻¹)⁻¹ = R k :=
    Matrix.nonsing_inv_nonsing_inv (R k) ((Matrix.isUnit_iff_isUnit_det (R k)).mp hR.isUnit)
  have hS : IsUnit (Matrix.lqrControlHessian (B k) (R k) P) :=
    (Matrix.posDef_lqrControlHessian (B k) hR hP.posSemidef).isUnit
  have hS_eq : ((R k)⁻¹)⁻¹ + ((B k)ᵀ * P) * (1 : Matrix n n ℝ)⁻¹ * B k =
      Matrix.lqrControlHessian (B k) (R k) P := by
    rw [hRinv_inv, inv_one, Matrix.mul_one, Matrix.lqrControlHessian_def]
  have hwood_unit : IsUnit ((1 : Matrix n n ℝ) + B k * (R k)⁻¹ * ((B k)ᵀ * P)) :=
    (Matrix.isUnit_add_mul_mul_iff (B k) ((B k)ᵀ * P) isUnit_one hR.inv.isUnit).mpr
      (hS_eq.symm ▸ hS)
  have hwood_inv := Matrix.woodbury_inv_eq_sub_of_isUnit (A₁ := (1 : Matrix n n ℝ))
    (A₂ := B k) (A₃ := (R k)⁻¹) (A₄ := (B k)ᵀ * P) isUnit_one hR.inv.isUnit hwood_unit
  rw [hS_eq, inv_one, Matrix.one_mul, Matrix.mul_one] at hwood_inv
  let M : Matrix n n ℝ := 1 + B k * (R k)⁻¹ * (B k)ᵀ * P
  have hM_unit : IsUnit M := by simpa only [M, Matrix.mul_assoc] using hwood_unit
  have hMinv : M⁻¹ = 1 - B k * (Matrix.lqrControlHessian (B k) (R k) P)⁻¹ * (B k)ᵀ * P := by
    simpa only [M, Matrix.mul_assoc] using hwood_inv
  have hGH_eq : riccatiLftG A B R k * P + riccatiLftH A k = (A k)⁻¹ * M := by
    dsimp [riccatiLftG, riccatiLftH, M]
    rw [Matrix.mul_add, Matrix.mul_one, add_comm]
    simp only [Matrix.mul_assoc]
  have hGH_unit : IsUnit (riccatiLftG A B R k * P + riccatiLftH A k) := by
    rw [hGH_eq]; exact hA_inv.mul hM_unit
  have hGH_inv : (riccatiLftG A B R k * P + riccatiLftH A k)⁻¹ = M⁻¹ * A k := by
    rw [hGH_eq, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv (A k) ((Matrix.isUnit_iff_isUnit_det (A k)).mp hA)]
  have hEPF_eq : riccatiLftE A B Q R k * P + riccatiLftF A Q k =
      (A k)ᵀ * P + Q k * (A k)⁻¹ * M := by
    dsimp [riccatiLftE, riccatiLftF, M]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
    abel
  refine ⟨hGH_unit, ?_⟩
  rw [hEPF_eq, hGH_inv, Matrix.add_mul, Matrix.mul_assoc (Q k * (A k)⁻¹) M (M⁻¹ * A k),
    ← Matrix.mul_assoc M M⁻¹ (A k),
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM_unit), Matrix.one_mul,
    hMinv, riccatiOp_def, Matrix.riccatiStep_def, add_comm]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul (A k) ((Matrix.isUnit_iff_isUnit_det (A k)).mp hA), Matrix.mul_one]
  abel_nf

/-- Invertibility of $E_k$ under Assumption 1 via the Woodbury matrix identity (Section 2). -/
theorem isUnit_riccatiLftE (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ)
    (hA : IsUnit (A k)) (hQ : (Q k).PosSemidef) (hR : (R k).PosDef) :
    IsUnit (riccatiLftE A B Q R k) := by
  have hAt : IsUnit (A k)ᵀ := isUnit_transpose_of_isUnit hA
  have hRinv_inv : ((R k)⁻¹)⁻¹ = R k :=
    Matrix.nonsing_inv_nonsing_inv (R k) ((Matrix.isUnit_iff_isUnit_det (R k)).mp hR.isUnit)
  have hinner : (R k + (B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k * (A k)⁻¹ * B k).PosDef := by
    have hconj : ((B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k * (A k)⁻¹ * B k).PosSemidef := by
      have h1 : (((A k)⁻¹ * B k)ᵀ * Q k * ((A k)⁻¹ * B k)).PosSemidef := by
        have heq : ((A k)⁻¹ * B k)ᵀ * Q k * ((A k)⁻¹ * B k) =
            ((A k)⁻¹ * B k)ᴴ * Q k * ((A k)⁻¹ * B k) := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial]
        rw [heq]; exact hQ.conjTranspose_mul_mul_same _
      simpa only [Matrix.transpose_mul, transpose_nonsing_inv_eq hA, Matrix.mul_assoc] using h1
    exact hR.add_posSemidef hconj
  have hS_eq : ((R k)⁻¹)⁻¹ + (B k)ᵀ * ((A k)ᵀ)⁻¹ * (Q k * (A k)⁻¹ * B k) =
      R k + (B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k * (A k)⁻¹ * B k := by
    rw [hRinv_inv]; simp only [Matrix.mul_assoc]
  have hunit := (Matrix.isUnit_add_mul_mul_iff (Q k * (A k)⁻¹ * B k) (B k)ᵀ hAt
    hR.inv.isUnit).mpr (hS_eq.symm ▸ hinner.isUnit)
  simpa only [riccatiLftE, Matrix.mul_assoc] using hunit

/-- Explicit symmetric representation `\eqref{eq:fet}`:
$F_k E_k^\top = Q_k + Q_k A_k^{-1} B_k R_k^{-1} B_k^\top (A_k^\top)^{-1} Q_k$. -/
theorem riccatiLftF_mul_transpose_eq (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ)
    (hA : IsUnit (A k)) (hQ : (Q k).IsSymm) (hR : (R k).IsSymm) :
    riccatiLftF A Q k * (riccatiLftE A B Q R k)ᵀ =
      Q k + Q k * (A k)⁻¹ * B k * (R k)⁻¹ * (B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k := by
  dsimp [riccatiLftF, riccatiLftE]
  rw [Matrix.transpose_add, Matrix.transpose_transpose, Matrix.mul_add,
    Matrix.mul_assoc (Q k) (A k)⁻¹ (A k),
    Matrix.nonsing_inv_mul (A k) ((Matrix.isUnit_iff_isUnit_det (A k)).mp hA), Matrix.mul_one]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, transpose_nonsing_inv_eq hA,
    hQ.eq, hR.inv.eq, Matrix.mul_assoc]

/-- Explicit symmetric representation `\eqref{eq:etg}`:
$E_k^\top G_k =
B_k (R_k^{-1} + R_k^{-1} B_k^\top (A_k^\top)^{-1} Q_k A_k^{-1} B_k R_k^{-1}) B_k^\top$. -/
theorem transpose_riccatiLftE_mul_G_eq (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ)
    (hA : IsUnit (A k)) (hQ : (Q k).IsSymm) (hR : (R k).IsSymm) :
    (riccatiLftE A B Q R k)ᵀ * riccatiLftG A B R k =
      B k * ((R k)⁻¹ + (R k)⁻¹ * (B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k * (A k)⁻¹ * B k * (R k)⁻¹) *
        (B k)ᵀ := by
  dsimp [riccatiLftE, riccatiLftG]
  rw [Matrix.transpose_add, Matrix.transpose_transpose, Matrix.add_mul]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_nonsing_inv (A k) ((Matrix.isUnit_iff_isUnit_det (A k)).mp hA), Matrix.one_mul]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, transpose_nonsing_inv_eq hA,
    hQ.eq, hR.inv.eq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- Positive semidefiniteness of $F_k E_k^\top$ under Assumption 1. -/
theorem posSemidef_riccatiLftF_mul_transpose (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ)
    (hA : IsUnit (A k)) (hQ : (Q k).PosSemidef) (hR : (R k).PosDef) :
    (riccatiLftF A Q k * (riccatiLftE A B Q R k)ᵀ).PosSemidef := by
  rw [riccatiLftF_mul_transpose_eq A B Q R k hA hQ.isHermitian.isSymm hR.isHermitian.isSymm]
  have h1 : ((Q k * (A k)⁻¹ * B k) * (R k)⁻¹ * (Q k * (A k)⁻¹ * B k)ᵀ).PosSemidef :=
    posSemidef_conj hR.inv.posSemidef _
  have h2 : (Q k * (A k)⁻¹ * B k) * (R k)⁻¹ * (Q k * (A k)⁻¹ * B k)ᵀ =
      Q k * (A k)⁻¹ * B k * (R k)⁻¹ * (B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k := by
    simp only [Matrix.transpose_mul, transpose_nonsing_inv_eq hA, hQ.isHermitian.isSymm.eq,
      Matrix.mul_assoc]
  rw [← h2]
  exact hQ.add h1

/-- Positive semidefiniteness of $E_k^\top G_k$ under Assumption 1. -/
theorem posSemidef_transpose_riccatiLftE_mul_G (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ)
    (hA : IsUnit (A k)) (hQ : (Q k).PosSemidef) (hR : (R k).PosDef) :
    ((riccatiLftE A B Q R k)ᵀ * riccatiLftG A B R k).PosSemidef := by
  rw [transpose_riccatiLftE_mul_G_eq A B Q R k hA hQ.isHermitian.isSymm hR.isHermitian.isSymm]
  have hmid : ((R k)⁻¹ * (B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k * (A k)⁻¹ * B k * (R k)⁻¹).PosSemidef := by
    have h1 : (((A k)⁻¹ * B k * (R k)⁻¹)ᵀ * Q k * ((A k)⁻¹ * B k * (R k)⁻¹)).PosSemidef := by
      have heq : ((A k)⁻¹ * B k * (R k)⁻¹)ᵀ * Q k * ((A k)⁻¹ * B k * (R k)⁻¹) =
          ((A k)⁻¹ * B k * (R k)⁻¹)ᴴ * Q k * ((A k)⁻¹ * B k * (R k)⁻¹) := by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [heq]; exact hQ.conjTranspose_mul_mul_same _
    simpa only [Matrix.transpose_mul, transpose_nonsing_inv_eq hA, hR.inv.isHermitian.isSymm.eq,
      Matrix.mul_assoc] using h1
  exact posSemidef_conj (hR.inv.posSemidef.add hmid) (B k)

/-- Strict contraction factor parameter $\zeta_k := \|(F_k E_k^\top)^{-1}\|_2$
(`\eqref{eq:zeta_eps}`). -/
def riccatiContractionZeta (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ) : ℝ :=
  ‖(riccatiLftF A Q k * (riccatiLftE A B Q R k)ᵀ)⁻¹‖

/-- Definitional unfolding of `riccatiContractionZeta`. -/
theorem riccatiContractionZeta_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ) :
    riccatiContractionZeta A B Q R k =
      ‖(riccatiLftF A Q k * (riccatiLftE A B Q R k)ᵀ)⁻¹‖ := by rfl

/-- For a real symmetric matrix $M$ on a nonempty finite index type, the Rayleigh-quotient
minimum `Matrix.minEig M` equals the minimum eigenvalue `Finset.univ.inf' _ hM.eigenvalues`. -/
theorem minEig_eq_inf'_eigenvalues [Nonempty n] {M : Matrix n n ℝ} (hM : M.IsHermitian) :
    Matrix.minEig M = Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues := by
  let μ : ℝ := Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues
  apply le_antisymm
  · refine Finset.le_inf' Finset.univ_nonempty _ fun i _ ↦ ?_
    let v : EuclideanSpace ℝ n := hM.eigenvectorBasis i
    have hv : ‖v‖ = 1 := hM.eigenvectorBasis.orthonormal.1 i
    have hle := Matrix.minEig_mul_norm_sq_le_inner hM v
    rw [hv, one_pow, mul_one] at hle
    have hval : ⟪v, M.toEuclideanLin v⟫_ℝ = hM.eigenvalues i := by
      have hclm := Matrix.inner_toEuclideanCLM M v v
      rw [Matrix.toEuclideanCLM_apply] at hclm
      rw [hclm, hM.mulVec_eigenvectorBasis i, dotProduct_smul, smul_eq_mul]
      have hv_dot : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct,
          star_trivial, dotProduct_comm]
      rw [hv_dot, hv, one_pow, mul_one]
    exact hval ▸ hle
  · rw [Matrix.le_minEig_iff_smul_one_le hM, Matrix.le_iff]
    let W : Matrix n n ℝ := hM.eigenvectorUnitary
    have hWW : W * Wᴴ = 1 := by
      simpa [W, Matrix.star_eq_conjTranspose] using
        Unitary.coe_mul_star_self hM.eigenvectorUnitary
    have hM_spec : M = W * Matrix.diagonal hM.eigenvalues * Wᴴ := by
      have h0 := hM.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at h0
      simpa [W, Matrix.star_eq_conjTranspose] using h0
    have hsub : M - μ • (1 : Matrix n n ℝ) =
        W * Matrix.diagonal (fun i ↦ hM.eigenvalues i - μ) * Wᴴ := by
      have hdiag : Matrix.diagonal (fun i ↦ hM.eigenvalues i - μ) =
          Matrix.diagonal hM.eigenvalues - μ • (1 : Matrix n n ℝ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      conv_lhs => rw [hM_spec]
      rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_one, hWW]
    rw [hsub]
    have hD_psd : (Matrix.diagonal (fun i ↦ hM.eigenvalues i - μ)).PosSemidef :=
      Matrix.posSemidef_diagonal_iff.mpr fun i ↦
        sub_nonneg.mpr (Finset.inf'_le _ (Finset.mem_univ i))
    exact hD_psd.mul_mul_conjTranspose_same W

/-- Strict contraction factor parameter $\epsilon_k := \lambda_{\min}((E_k^\top)^{-1} G_k^\top)$
(`\eqref{eq:zeta_eps}`). -/
def riccatiContractionEps (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ) : ℝ :=
  Matrix.minEig (((riccatiLftE A B Q R k)ᵀ)⁻¹ * (riccatiLftG A B R k)ᵀ)

/-- Definitional unfolding of `riccatiContractionEps`. -/
theorem riccatiContractionEps_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ) :
    riccatiContractionEps A B Q R k =
      Matrix.minEig (((riccatiLftE A B Q R k)ᵀ)⁻¹ * (riccatiLftG A B R k)ᵀ) := by rfl

/-- Strict contraction rate $\rho_k := \zeta_k / (\zeta_k + \epsilon_k)$
(`\eqref{eq:strict_contraction}`). -/
def riccatiContractionRate (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ) : ℝ :=
  riccatiContractionZeta A B Q R k /
    (riccatiContractionZeta A B Q R k + riccatiContractionEps A B Q R k)

/-- Definitional unfolding of `riccatiContractionRate`. -/
theorem riccatiContractionRate_def (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ) :
    riccatiContractionRate A B Q R k =
      riccatiContractionZeta A B Q R k /
        (riccatiContractionZeta A B Q R k + riccatiContractionEps A B Q R k) := by rfl

/-- Three-step symplectic factorization of $\mathcal{R}_k(P)$:
$\mathcal{R}_k(P) = E_k ((P + E_k^{-1} F_k)^{-1} + E_k^\top G_k)^{-1} E_k^\top$. -/
private lemma riccatiOp_eq_three_step (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ) {P : Matrix n n ℝ}
    (hA : IsUnit (A k)) (hQ : (Q k).PosSemidef) (hR : (R k).PosDef) (hP : P.PosDef) :
    let E := riccatiLftE A B Q R k
    let F := riccatiLftF A Q k
    let G := riccatiLftG A B R k
    let P1 := P + E⁻¹ * F
    let P3 := P1⁻¹ + Eᵀ * G
    P1.PosDef ∧ P3.PosDef ∧ riccatiOp A B Q R k P = E * P3⁻¹ * Eᵀ := by
  intro E F G P1 P3
  have hAt : IsUnit (A k)ᵀ := isUnit_transpose_of_isUnit hA
  have hE : IsUnit E := isUnit_riccatiLftE A B Q R k hA hQ hR
  have hEt : IsUnit Eᵀ := isUnit_transpose_of_isUnit hE
  have hFEt_psd : (F * Eᵀ).PosSemidef := posSemidef_riccatiLftF_mul_transpose A B Q R k hA hQ hR
  have hEtG_psd : (Eᵀ * G).PosSemidef := posSemidef_transpose_riccatiLftE_mul_G A B Q R k hA hQ hR
  have hE_inv : E * E⁻¹ = 1 :=
    Matrix.mul_nonsing_inv E ((Matrix.isUnit_iff_isUnit_det E).mp hE)
  have hE_inv' : E⁻¹ * E = 1 :=
    Matrix.nonsing_inv_mul E ((Matrix.isUnit_iff_isUnit_det E).mp hE)
  have hEt_inv : Eᵀ * (Eᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Eᵀ ((Matrix.isUnit_iff_isUnit_det Eᵀ).mp hEt)
  have hEt_inv' : (Eᵀ)⁻¹ * Eᵀ = 1 :=
    Matrix.nonsing_inv_mul Eᵀ ((Matrix.isUnit_iff_isUnit_det Eᵀ).mp hEt)
  have hC1_eq : E⁻¹ * F = E⁻¹ * (F * Eᵀ) * (E⁻¹)ᵀ := by
    rw [← transpose_nonsing_inv_eq hE, ← Matrix.mul_one (E⁻¹ * F), ← hEt_inv]
    simp only [Matrix.mul_assoc]
  have hC1_psd : (E⁻¹ * F).PosSemidef := by
    rw [hC1_eq]; exact posSemidef_conj hFEt_psd E⁻¹
  have hP1 : P1.PosDef := hP.add_posSemidef hC1_psd
  have hP3 : P3.PosDef := hP1.inv.add_posSemidef hEtG_psd
  have hEHFG : E * (riccatiLftH A k)ᵀ - F * Gᵀ = 1 := by
    dsimp [E, F, G, riccatiLftE, riccatiLftF, riccatiLftG, riccatiLftH]
    rw [← transpose_nonsing_inv_eq hA, Matrix.add_mul,
      Matrix.mul_nonsing_inv (A k)ᵀ ((Matrix.isUnit_iff_isUnit_det _).mp hAt),
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, transpose_nonsing_inv_eq hA, hR.inv.isHermitian.isSymm.eq]
    simp only [Matrix.mul_assoc]
    abel
  have hHEt_GFt : riccatiLftH A k * Eᵀ - G * Fᵀ = 1 := by
    have htr := congrArg Matrix.transpose hEHFG
    simpa only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_one] using htr
  have hH_eq : riccatiLftH A k = (Eᵀ)⁻¹ + G * (E⁻¹ * F) := by
    have hEF_symm : E⁻¹ * F = Fᵀ * (Eᵀ)⁻¹ := by
      have hsym := hFEt_psd.isHermitian.isSymm.eq
      rw [Matrix.transpose_mul, Matrix.transpose_transpose] at hsym
      calc E⁻¹ * F = (E⁻¹ * F) * (Eᵀ * (Eᵀ)⁻¹) := by rw [hEt_inv, Matrix.mul_one]
        _ = E⁻¹ * (F * Eᵀ) * (Eᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
        _ = E⁻¹ * (E * Fᵀ) * (Eᵀ)⁻¹ := by rw [hsym]
        _ = Fᵀ * (Eᵀ)⁻¹ := by
              rw [← Matrix.mul_assoc E⁻¹ E, hE_inv', Matrix.one_mul]
    rw [hEF_symm]
    calc riccatiLftH A k = (riccatiLftH A k * Eᵀ) * (Eᵀ)⁻¹ := by
          rw [Matrix.mul_assoc, hEt_inv, Matrix.mul_one]
      _ = (1 + G * Fᵀ) * (Eᵀ)⁻¹ := by
          have : riccatiLftH A k * Eᵀ = 1 + G * Fᵀ := sub_eq_iff_eq_add.mp hHEt_GFt
          rw [this]
      _ = (Eᵀ)⁻¹ + G * (Fᵀ * (Eᵀ)⁻¹) := by rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
  obtain ⟨hGH_unit, hricc_lft⟩ := riccatiOp_eq_lft A B Q R k hA hR hP
  have hP3_inv_eq : (E * P3⁻¹ * Eᵀ)⁻¹ = (Eᵀ)⁻¹ * P3 * E⁻¹ := by
    have hP3_unit : IsUnit P3 := hP3.isUnit
    have hE_det : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det E).mp hE
    have hEt_det : IsUnit Eᵀ.det := (Matrix.isUnit_iff_isUnit_det Eᵀ).mp hEt
    have hP3_det : IsUnit P3.det := (Matrix.isUnit_iff_isUnit_det P3).mp hP3_unit
    have hEP3_det : IsUnit (E * P3⁻¹).det := by
      rw [Matrix.det_mul]; exact hE_det.mul
        ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_nonsing_inv hP3_unit))
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv P3 hP3_det, Matrix.mul_assoc]
  have hinv_match : (E * P3⁻¹ * Eᵀ)⁻¹ * (E * P + F) = G * P + riccatiLftH A k := by
    have hEPF : E * P + F = E * P1 := by
      dsimp [P1]; rw [Matrix.mul_add, ← Matrix.mul_assoc, hE_inv, Matrix.one_mul]
    rw [hP3_inv_eq, hEPF, hH_eq]
    calc (Eᵀ)⁻¹ * P3 * E⁻¹ * (E * P1)
        = (Eᵀ)⁻¹ * P3 * ((E⁻¹ * E) * P1) := by simp only [Matrix.mul_assoc]
      _ = (Eᵀ)⁻¹ * (P1⁻¹ + Eᵀ * G) * P1 := by rw [hE_inv', Matrix.one_mul]
      _ = (Eᵀ)⁻¹ * (P1⁻¹ * P1) + ((Eᵀ)⁻¹ * Eᵀ) * G * P1 := by
            rw [Matrix.mul_add (Eᵀ)⁻¹, Matrix.add_mul]; simp only [Matrix.mul_assoc]
      _ = (Eᵀ)⁻¹ + G * (P + E⁻¹ * F) := by
            rw [Matrix.nonsing_inv_mul P1 ((Matrix.isUnit_iff_isUnit_det P1).mp hP1.isUnit),
              Matrix.mul_one, hEt_inv', Matrix.one_mul]
      _ = G * P + ((Eᵀ)⁻¹ + G * (E⁻¹ * F)) := by rw [Matrix.mul_add]; abel
  have hfinal : riccatiOp A B Q R k P = E * P3⁻¹ * Eᵀ := by
    rw [hricc_lft]
    have hmul : (E * P3⁻¹ * Eᵀ) * (G * P + riccatiLftH A k) = E * P + F := by
      rw [← hinv_match, ← Matrix.mul_assoc]
      have hEP3Et_unit : IsUnit (E * P3⁻¹ * Eᵀ) :=
        (hE.mul (isUnit_nonsing_inv hP3.isUnit)).mul hEt
      rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hEP3Et_unit),
        Matrix.one_mul]
    rw [← hmul, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hGH_unit), Matrix.mul_one]
  exact ⟨hP1, hP3, hfinal⟩

/-- **Proposition 1 (`\label{prop:contraction}`, Part 1 — Bougerol non-expansiveness)**:
under Assumption 1 ($A_k$ invertible), $Q_k \succeq 0$, and $R_k \succ 0$, the Riccati operator
$\mathcal{R}_k$ is non-expansive on $\mathbb{S}_{++}^n$ with respect to `riemannianDist`:
$\delta(\mathcal{R}_k(X), \mathcal{R}_k(Y)) \le \delta(X, Y)$ for all $X, Y \in \mathbb{S}_{++}^n$.
-/
theorem bougerol_riccati_nonexpansive (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ) {X Y : Matrix n n ℝ}
    (hA : IsUnit (A k)) (hQ : (Q k).PosSemidef) (hR : (R k).PosDef)
    (hX : X.PosDef) (hY : Y.PosDef) :
    riemannianDist (riccatiOp A B Q R k X) (riccatiOp A B Q R k Y) ≤ riemannianDist X Y := by
  let E := riccatiLftE A B Q R k
  let F := riccatiLftF A Q k
  let G := riccatiLftG A B R k
  have hE : IsUnit E := isUnit_riccatiLftE A B Q R k hA hQ hR
  have hEt : IsUnit Eᵀ := isUnit_transpose_of_isUnit hE
  have hEt_inv : Eᵀ * (Eᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Eᵀ ((Matrix.isUnit_iff_isUnit_det Eᵀ).mp hEt)
  have hFEt_psd : (F * Eᵀ).PosSemidef := posSemidef_riccatiLftF_mul_transpose A B Q R k hA hQ hR
  have hEtG_psd : (Eᵀ * G).PosSemidef := posSemidef_transpose_riccatiLftE_mul_G A B Q R k hA hQ hR
  have hC1_psd : (E⁻¹ * F).PosSemidef := by
    have heq : E⁻¹ * F = E⁻¹ * (F * Eᵀ) * (E⁻¹)ᵀ := by
      rw [← transpose_nonsing_inv_eq hE, ← Matrix.mul_one (E⁻¹ * F), ← hEt_inv]
      simp only [Matrix.mul_assoc]
    rw [heq]; exact posSemidef_conj hFEt_psd E⁻¹
  obtain ⟨hX1, hX3, hRX⟩ := riccatiOp_eq_three_step A B Q R k hA hQ hR hX
  obtain ⟨hY1, hY3, hRY⟩ := riccatiOp_eq_three_step A B Q R k hA hQ hR hY
  rw [hRX, hRY, riemannianDist_conj_of_isUnit hX3.inv hY3.inv hE,
    riemannianDist_inv hX3 hY3]
  calc riemannianDist ((X + E⁻¹ * F)⁻¹ + Eᵀ * G) ((Y + E⁻¹ * F)⁻¹ + Eᵀ * G)
      ≤ riemannianDist (X + E⁻¹ * F)⁻¹ (Y + E⁻¹ * F)⁻¹ :=
        riemannianDist_add_le_of_posSemidef hX1.inv hY1.inv hEtG_psd
    _ = riemannianDist (X + E⁻¹ * F) (Y + E⁻¹ * F) := riemannianDist_inv hX1 hY1
    _ ≤ riemannianDist X Y := riemannianDist_add_le_of_posSemidef hX hY hC1_psd

/-- **Proposition 1 (`\label{prop:contraction}`, Part 2 — Bougerol strict contraction)**:
when $F_k E_k^\top, E_k^\top G_k \in \mathbb{S}_{++}^n$ (`[Nonempty n]`), $\mathcal{R}_k$ is a
strict contraction on $\mathbb{S}_{++}^n$:
$\delta(\mathcal{R}_k(X), \mathcal{R}_k(Y)) \le \rho_k \cdot \delta(X, Y)$ with
$\rho_k = \zeta_k / (\zeta_k + \epsilon_k) < 1$. -/
theorem bougerol_riccati_strict_contraction [Nonempty n]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ) {X Y : Matrix n n ℝ}
    (hA : IsUnit (A k)) (hQ : (Q k).PosSemidef) (hR : (R k).PosDef)
    (hFEt : (riccatiLftF A Q k * (riccatiLftE A B Q R k)ᵀ).PosDef)
    (hEtG : ((riccatiLftE A B Q R k)ᵀ * riccatiLftG A B R k).PosDef)
    (hX : X.PosDef) (hY : Y.PosDef) :
    riemannianDist (riccatiOp A B Q R k X) (riccatiOp A B Q R k Y) ≤
      riccatiContractionRate A B Q R k * riemannianDist X Y ∧
        riccatiContractionRate A B Q R k < 1 := by
  let E := riccatiLftE A B Q R k
  let F := riccatiLftF A Q k
  let G := riccatiLftG A B R k
  have hE : IsUnit E := isUnit_riccatiLftE A B Q R k hA hQ hR
  have hEt : IsUnit Eᵀ := isUnit_transpose_of_isUnit hE
  have hE_inv : E * E⁻¹ = 1 :=
    Matrix.mul_nonsing_inv E ((Matrix.isUnit_iff_isUnit_det E).mp hE)
  have hE_inv' : E⁻¹ * E = 1 :=
    Matrix.nonsing_inv_mul E ((Matrix.isUnit_iff_isUnit_det E).mp hE)
  have hEt_inv : Eᵀ * (Eᵀ)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Eᵀ ((Matrix.isUnit_iff_isUnit_det Eᵀ).mp hEt)
  have hC1_eq : E⁻¹ * F = E⁻¹ * (F * Eᵀ) * (E⁻¹)ᵀ := by
    rw [← transpose_nonsing_inv_eq hE, ← Matrix.mul_one (E⁻¹ * F), ← hEt_inv]
    simp only [Matrix.mul_assoc]
  have hC1_pd : (E⁻¹ * F).PosDef := by
    rw [hC1_eq]; exact posDef_conj_of_isUnit hFEt (isUnit_nonsing_inv hE)
  let B_dom : Matrix n n ℝ := Eᵀ * (F * Eᵀ)⁻¹ * E
  have hB_dom : B_dom.PosDef := posDef_transpose_conj_of_isUnit hFEt.inv hE
  have hC1_inv_eq : (E⁻¹ * F)⁻¹ = B_dom := by
    have hE_det : IsUnit E.det := (Matrix.isUnit_iff_isUnit_det E).mp hE
    have hEinv_inv : (E⁻¹)⁻¹ = E := Matrix.nonsing_inv_nonsing_inv E hE_det
    have hEinvt_inv : ((E⁻¹)ᵀ)⁻¹ = Eᵀ := by
      rw [← transpose_nonsing_inv_eq hE,
        Matrix.nonsing_inv_nonsing_inv Eᵀ ((Matrix.isUnit_iff_isUnit_det Eᵀ).mp hEt)]
    rw [hC1_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev, hEinvt_inv, hEinv_inv]
    simp only [B_dom, Matrix.mul_assoc]
  let D_add : Matrix n n ℝ := Eᵀ * G
  have hD_mid_eq : (Eᵀ)⁻¹ * Gᵀ = (Eᵀ)⁻¹ * (Eᵀ * G) * E⁻¹ := by
    have hsym : Gᵀ * E = Eᵀ * G := by
      have h1 := hEtG.isHermitian.isSymm.eq
      rw [Matrix.transpose_mul, Matrix.transpose_transpose] at h1
      exact h1
    calc (Eᵀ)⁻¹ * Gᵀ = ((Eᵀ)⁻¹ * Gᵀ) * (E * E⁻¹) := by rw [hE_inv, Matrix.mul_one]
      _ = (Eᵀ)⁻¹ * (Gᵀ * E) * E⁻¹ := by simp only [Matrix.mul_assoc]
      _ = (Eᵀ)⁻¹ * (Eᵀ * G) * E⁻¹ := by rw [hsym]
  have hD_mid_pd : ((Eᵀ)⁻¹ * Gᵀ).PosDef := by
    rw [hD_mid_eq, ← Matrix.transpose_transpose E⁻¹, ← transpose_nonsing_inv_eq hE]
    exact posDef_conj_of_isUnit hEtG (isUnit_nonsing_inv hEt)
  have hD_add_eq : D_add = Eᵀ * ((Eᵀ)⁻¹ * Gᵀ) * E := by
    rw [hD_mid_eq]
    calc Eᵀ * G = (Eᵀ * (Eᵀ)⁻¹) * (Eᵀ * G) * (E⁻¹ * E) := by
          rw [hEt_inv, hE_inv', Matrix.one_mul, Matrix.mul_one]
      _ = Eᵀ * ((Eᵀ)⁻¹ * (Eᵀ * G) * E⁻¹) * E := by simp only [Matrix.mul_assoc]
  have hD_add : D_add.PosDef := hEtG
  let ζ := riccatiContractionZeta A B Q R k
  let ε := riccatiContractionEps A B Q R k
  have hζ_pos : 0 < ζ := by
    dsimp [ζ, riccatiContractionZeta, F, E]
    have hmul : 1 ≤ ‖(F * Eᵀ)⁻¹‖ * ‖F * Eᵀ‖ := by
      have h1 : (1 : Matrix n n ℝ) = (F * Eᵀ)⁻¹ * (F * Eᵀ) :=
        (Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hFEt.isUnit)).symm
      calc (1 : ℝ) = ‖(1 : Matrix n n ℝ)‖ := norm_one.symm
        _ = ‖(F * Eᵀ)⁻¹ * (F * Eᵀ)‖ := by rw [← h1]
        _ ≤ ‖(F * Eᵀ)⁻¹‖ * ‖F * Eᵀ‖ := norm_mul_le _ _
    by_contra hle; push Not at hle
    have : ‖(F * Eᵀ)⁻¹‖ * ‖F * Eᵀ‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (norm_nonneg _)
    linarith
  have hε_pos : 0 < ε := by
    dsimp [ε, riccatiContractionEps, E, G]
    exact Matrix.minEig_pos hD_mid_pd
  let α : ℝ := ε / ζ
  have hα_pos : 0 < α := div_pos hε_pos hζ_pos
  have hMB_le : (F * Eᵀ)⁻¹ ≤ ζ • (1 : Matrix n n ℝ) := by
    have hsym_smul : (ζ • (1 : Matrix n n ℝ)).IsHermitian := by
      ext i j; simp [Matrix.one_apply, eq_comm]
    rw [Matrix.le_iff_forall_inner_toEuclideanLin_le hFEt.inv.isHermitian hsym_smul]
    intro x
    have hsmul : inner ℝ x ((ζ • (1 : Matrix n n ℝ)).toEuclideanLin x) = ζ * ‖x‖ ^ 2 := by
      rw [map_smul, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right, real_inner_self_eq_norm_sq]
    rw [hsmul]
    calc inner ℝ x (((F * Eᵀ)⁻¹).toEuclideanLin x)
        ≤ ‖x‖ * ‖((F * Eᵀ)⁻¹).toEuclideanLin x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (‖(F * Eᵀ)⁻¹‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (Matrix.norm_toEuclideanLin_le _ _) (norm_nonneg _)
      _ = ζ * ‖x‖ ^ 2 := by
            change ‖x‖ * (ζ * ‖x‖) = ζ * ‖x‖ ^ 2
            ring
  have hMD_ge : ε • (1 : Matrix n n ℝ) ≤ (Eᵀ)⁻¹ * Gᵀ := by
    dsimp [ε, riccatiContractionEps, E, G]
    exact Matrix.minEig_smul_one_le hD_mid_pd.isHermitian
  have hmid_le : α • (F * Eᵀ)⁻¹ ≤ (Eᵀ)⁻¹ * Gᵀ := by
    have h1 : α • (F * Eᵀ)⁻¹ ≤ α • (ζ • (1 : Matrix n n ℝ)) := by
      rw [Matrix.le_iff] at hMB_le ⊢
      have : α • (ζ • (1 : Matrix n n ℝ)) - α • (F * Eᵀ)⁻¹ =
          α • (ζ • (1 : Matrix n n ℝ) - (F * Eᵀ)⁻¹) := (smul_sub _ _ _).symm
      rw [this]; exact hMB_le.smul hα_pos.le
    have h2 : α • (ζ • (1 : Matrix n n ℝ)) = ε • (1 : Matrix n n ℝ) := by
      rw [smul_smul]; dsimp [α]; field_simp [hζ_pos.ne']
    exact (h2 ▸ h1).trans hMD_ge
  have hBD : α • B_dom ≤ D_add := by
    rw [hD_add_eq]; dsimp [B_dom]
    rw [Matrix.le_iff] at hmid_le ⊢
    have hsub : Eᵀ * ((Eᵀ)⁻¹ * Gᵀ) * E - α • (Eᵀ * (F * Eᵀ)⁻¹ * E) =
        Eᵀ * ((Eᵀ)⁻¹ * Gᵀ - α • (F * Eᵀ)⁻¹) * E := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hsub]
    have heq : Eᵀ * ((Eᵀ)⁻¹ * Gᵀ - α • (F * Eᵀ)⁻¹) * E =
        Eᴴ * ((Eᵀ)⁻¹ * Gᵀ - α • (F * Eᵀ)⁻¹) * E := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [heq]; exact hmid_le.conjTranspose_mul_mul_same E
  have hX1_inv_le : (X + E⁻¹ * F)⁻¹ ≤ B_dom := by
    rw [← hC1_inv_eq]
    have hle : E⁻¹ * F ≤ X + E⁻¹ * F := by
      rw [Matrix.le_iff]; simpa using hX.posSemidef
    exact hC1_pd.inv_le_inv hle
  have hY1_inv_le : (Y + E⁻¹ * F)⁻¹ ≤ B_dom := by
    rw [← hC1_inv_eq]
    have hle : E⁻¹ * F ≤ Y + E⁻¹ * F := by
      rw [Matrix.le_iff]; simpa using hY.posSemidef
    exact hC1_pd.inv_le_inv hle
  obtain ⟨hX1, hX3, hRX⟩ := riccatiOp_eq_three_step A B Q R k hA hQ hR hX
  obtain ⟨hY1, hY3, hRY⟩ := riccatiOp_eq_three_step A B Q R k hA hQ hR hY
  have hrate_eq : 1 / (1 + α) = riccatiContractionRate A B Q R k := by
    change 1 / (1 + ε / ζ) = ζ / (ζ + ε)
    field_simp [hζ_pos.ne', (show 0 < ζ + ε by linarith).ne']
  have hrate_lt1 : riccatiContractionRate A B Q R k < 1 := by
    dsimp [riccatiContractionRate, ζ, ε]
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨?_, hrate_lt1⟩
  rw [hRX, hRY, riemannianDist_conj_of_isUnit hX3.inv hY3.inv hE,
    riemannianDist_inv hX3 hY3]
  calc riemannianDist ((X + E⁻¹ * F)⁻¹ + D_add) ((Y + E⁻¹ * F)⁻¹ + D_add)
      ≤ (1 / (1 + α)) * riemannianDist (X + E⁻¹ * F)⁻¹ (Y + E⁻¹ * F)⁻¹ :=
        riemannianDist_add_le_of_le_of_smul_le hX1.inv hY1.inv hB_dom hD_add
          hX1_inv_le hY1_inv_le hα_pos hBD
    _ = riccatiContractionRate A B Q R k * riemannianDist (X + E⁻¹ * F) (Y + E⁻¹ * F) := by
        rw [hrate_eq, riemannianDist_inv hX1 hY1]
    _ ≤ riccatiContractionRate A B Q R k * riemannianDist X Y :=
        mul_le_mul_of_nonneg_left
          (riemannianDist_add_le_of_posSemidef hX hY hC1_pd.posSemidef)
          (div_nonneg hζ_pos.le (by linarith))

/-- Woodbury simplification of $\zeta_k$ (`\eqref{eq:new_zeta_eps}`). -/
theorem riccatiContractionZeta_eq (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ)
    (hA : IsUnit (A k)) (hQ : (Q k).IsSymm) (hR : (R k).IsSymm) :
    riccatiContractionZeta A B Q R k =
      ‖(Q k + Q k * (A k)⁻¹ * B k * (R k)⁻¹ * (B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k)⁻¹‖ := by
  rw [riccatiContractionZeta, riccatiLftF_mul_transpose_eq A B Q R k hA hQ hR]

/-- Woodbury simplification of $\epsilon_k$ (`\eqref{eq:new_eps}`). -/
theorem riccatiContractionEps_eq (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ)
    (hA : IsUnit (A k)) (hQ : (Q k).PosSemidef) (hR : (R k).PosDef) :
    riccatiContractionEps A B Q R k =
      Matrix.minEig ((A k)⁻¹ * B k *
        (R k + (B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k * (A k)⁻¹ * B k)⁻¹ *
          (B k)ᵀ * ((A k)ᵀ)⁻¹) := by
  rw [riccatiContractionEps]
  congr 1
  have hE : IsUnit (riccatiLftE A B Q R k) := isUnit_riccatiLftE A B Q R k hA hQ hR
  have hEt : IsUnit (riccatiLftE A B Q R k)ᵀ := isUnit_transpose_of_isUnit hE
  let M := R k + (B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k * (A k)⁻¹ * B k
  have hM_pd : M.PosDef := by
    have hconj : ((B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k * (A k)⁻¹ * B k).PosSemidef := by
      have h1 : (((A k)⁻¹ * B k)ᵀ * Q k * ((A k)⁻¹ * B k)).PosSemidef := by
        have heq : ((A k)⁻¹ * B k)ᵀ * Q k * ((A k)⁻¹ * B k) =
            ((A k)⁻¹ * B k)ᴴ * Q k * ((A k)⁻¹ * B k) := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial]
        rw [heq]; exact hQ.conjTranspose_mul_mul_same _
      simpa only [Matrix.transpose_mul, transpose_nonsing_inv_eq hA, Matrix.mul_assoc] using h1
    exact hR.add_posSemidef hconj
  have hM_inv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM_pd.isUnit)
  have hR_inv : (R k)⁻¹ * R k = 1 :=
    Matrix.nonsing_inv_mul (R k) ((Matrix.isUnit_iff_isUnit_det (R k)).mp hR.isUnit)
  have hEt_eq : (riccatiLftE A B Q R k)ᵀ =
      A k + B k * (R k)⁻¹ * (B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k := by
    dsimp [riccatiLftE]
    rw [Matrix.transpose_add, Matrix.transpose_transpose]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, transpose_nonsing_inv_eq hA,
      hQ.isHermitian.isSymm.eq, hR.inv.isHermitian.isSymm.eq, Matrix.mul_assoc]
  have hGt_eq : (riccatiLftG A B R k)ᵀ = B k * (R k)⁻¹ * (B k)ᵀ * ((A k)ᵀ)⁻¹ := by
    dsimp [riccatiLftG]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, transpose_nonsing_inv_eq hA,
      hR.inv.isHermitian.isSymm.eq, Matrix.mul_assoc]
  have hprod : (riccatiLftE A B Q R k)ᵀ *
      ((A k)⁻¹ * B k * M⁻¹ * (B k)ᵀ * ((A k)ᵀ)⁻¹) = (riccatiLftG A B R k)ᵀ := by
    rw [hEt_eq, hGt_eq, Matrix.add_mul]
    have hterm1 : A k * ((A k)⁻¹ * B k * M⁻¹ * (B k)ᵀ * ((A k)ᵀ)⁻¹) =
        B k * M⁻¹ * (B k)ᵀ * ((A k)ᵀ)⁻¹ := by
      rw [← Matrix.mul_assoc (A k), ← Matrix.mul_assoc (A k), ← Matrix.mul_assoc (A k),
        ← Matrix.mul_assoc (A k),
        Matrix.mul_nonsing_inv (A k) ((Matrix.isUnit_iff_isUnit_det (A k)).mp hA), Matrix.one_mul]
    have hterm2 : (B k * (R k)⁻¹ * (B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k) *
        ((A k)⁻¹ * B k * M⁻¹ * (B k)ᵀ * ((A k)ᵀ)⁻¹) =
        B k * (R k)⁻¹ * ((B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k * (A k)⁻¹ * B k) * M⁻¹ *
          (B k)ᵀ * ((A k)ᵀ)⁻¹ := by
      simp only [Matrix.mul_assoc]
    rw [hterm1, hterm2]
    have hsum : B k * M⁻¹ * (B k)ᵀ * ((A k)ᵀ)⁻¹ +
        B k * (R k)⁻¹ * ((B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k * (A k)⁻¹ * B k) * M⁻¹ *
          (B k)ᵀ * ((A k)ᵀ)⁻¹ =
        B k * (R k)⁻¹ * (R k + (B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k * (A k)⁻¹ * B k) * M⁻¹ *
          (B k)ᵀ * ((A k)ᵀ)⁻¹ := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul,
        Matrix.mul_assoc (B k) (R k)⁻¹ (R k), hR_inv, Matrix.mul_one]
    rw [hsum]
    change B k * (R k)⁻¹ * M * M⁻¹ * (B k)ᵀ * ((A k)ᵀ)⁻¹ = _
    rw [Matrix.mul_assoc (B k * (R k)⁻¹) M M⁻¹, hM_inv, Matrix.mul_one]
  calc ((riccatiLftE A B Q R k)ᵀ)⁻¹ * (riccatiLftG A B R k)ᵀ
      = ((riccatiLftE A B Q R k)ᵀ)⁻¹ *
          ((riccatiLftE A B Q R k)ᵀ * ((A k)⁻¹ * B k * M⁻¹ * (B k)ᵀ * ((A k)ᵀ)⁻¹)) := by
            rw [hprod]
    _ = (A k)⁻¹ * B k * M⁻¹ * (B k)ᵀ * ((A k)ᵀ)⁻¹ := by
          rw [← Matrix.mul_assoc,
            Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hEt), Matrix.one_mul]

/-- Explicit Woodbury formula for the strict contraction rate
$\rho_k = \zeta_k / (\zeta_k + \epsilon_k)$ in terms of $(A_k, B_k, Q_k, R_k)$. -/
theorem riccatiContractionRate_eq (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ)
    (hA : IsUnit (A k)) (hQ : (Q k).PosSemidef) (hR : (R k).PosDef) :
    riccatiContractionRate A B Q R k =
      ‖(Q k + Q k * (A k)⁻¹ * B k * (R k)⁻¹ * (B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k)⁻¹‖ /
        (‖(Q k + Q k * (A k)⁻¹ * B k * (R k)⁻¹ * (B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k)⁻¹‖ +
          Matrix.minEig ((A k)⁻¹ * B k *
            (R k + (B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k * (A k)⁻¹ * B k)⁻¹ *
              (B k)ᵀ * ((A k)ᵀ)⁻¹)) := by
  rw [riccatiContractionRate,
    riccatiContractionZeta_eq A B Q R k hA hQ.isHermitian.isSymm hR.isHermitian.isSymm,
    riccatiContractionEps_eq A B Q R k hA hQ hR]

/-- **Proposition 2 (`\label{prop:sufficient_contraction}`)**:
if $A_k$ is non-singular, $Q_k \in \mathbb{S}_{++}^n$, $R_k \in \mathbb{S}_{++}^m$, and $B_k$
has full row rank (`Function.Surjective (B k).mulVec`), then $\mathcal{R}_k$ is a strict
contraction on $\mathbb{S}_{++}^n$ (`[Nonempty n]`) with rate
$\rho_k = \zeta_k / (\zeta_k + \epsilon_k) < 1$ given by `\eqref{eq:new_zeta_eps}`. -/
theorem riccatiOp_strict_contraction_of_posDef_surjective [Nonempty n]
    (A : ℕ → Matrix n n ℝ) (B : ℕ → Matrix n m ℝ)
    (Q : ℕ → Matrix n n ℝ) (R : ℕ → Matrix m m ℝ) (k : ℕ) {X Y : Matrix n n ℝ}
    (hA : IsUnit (A k)) (hQ : (Q k).PosDef) (hR : (R k).PosDef)
    (hB : Function.Surjective (B k).mulVec)
    (hX : X.PosDef) (hY : Y.PosDef) :
    riemannianDist (riccatiOp A B Q R k X) (riccatiOp A B Q R k Y) ≤
      riccatiContractionRate A B Q R k * riemannianDist X Y ∧
        riccatiContractionRate A B Q R k < 1 := by
  have hFEt_le : Q k ≤ riccatiLftF A Q k * (riccatiLftE A B Q R k)ᵀ := by
    rw [riccatiLftF_mul_transpose_eq A B Q R k hA hQ.isHermitian.isSymm hR.isHermitian.isSymm,
      Matrix.le_iff, add_sub_cancel_left]
    have h1 : ((Q k * (A k)⁻¹ * B k) * (R k)⁻¹ * (Q k * (A k)⁻¹ * B k)ᵀ).PosSemidef :=
      posSemidef_conj hR.inv.posSemidef _
    have h2 : (Q k * (A k)⁻¹ * B k) * (R k)⁻¹ * (Q k * (A k)⁻¹ * B k)ᵀ =
        Q k * (A k)⁻¹ * B k * (R k)⁻¹ * (B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k := by
      simp only [Matrix.transpose_mul, hQ.isHermitian.isSymm.eq]
      rw [← transpose_nonsing_inv_eq hA]
      simp only [Matrix.mul_assoc]
    rw [← h2]; exact h1
  have hFEt_pd : (riccatiLftF A Q k * (riccatiLftE A B Q R k)ᵀ).PosDef := by
    have hsub : (riccatiLftF A Q k * (riccatiLftE A B Q R k)ᵀ - Q k).PosSemidef :=
      Matrix.le_iff.mp hFEt_le
    simpa only [add_sub_cancel] using hQ.add_posSemidef hsub
  have hEtG_pd : ((riccatiLftE A B Q R k)ᵀ * riccatiLftG A B R k).PosDef := by
    rw [transpose_riccatiLftE_mul_G_eq A B Q R k hA hQ.isHermitian.isSymm hR.isHermitian.isSymm]
    have hmid_sub :
        ((R k)⁻¹ * (B k)ᵀ * ((A k)ᵀ)⁻¹ * Q k * (A k)⁻¹ * B k * (R k)⁻¹).PosSemidef := by
      have h1 : (((A k)⁻¹ * B k * (R k)⁻¹)ᵀ * Q k * ((A k)⁻¹ * B k * (R k)⁻¹)).PosSemidef := by
        have heq : ((A k)⁻¹ * B k * (R k)⁻¹)ᵀ * Q k * ((A k)⁻¹ * B k * (R k)⁻¹) =
            ((A k)⁻¹ * B k * (R k)⁻¹)ᴴ * Q k * ((A k)⁻¹ * B k * (R k)⁻¹) := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial]
        rw [heq]; exact hQ.posSemidef.conjTranspose_mul_mul_same _
      simpa only [Matrix.transpose_mul, transpose_nonsing_inv_eq hA, hR.inv.isHermitian.isSymm.eq,
        Matrix.mul_assoc] using h1
    exact posDef_conj_of_surjective (hR.inv.add_posSemidef hmid_sub) hB
  exact bougerol_riccati_strict_contraction A B Q R k hA hQ.posSemidef hR hFEt_pd hEtG_pd hX hY

private lemma posDef_diag_fin_two {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (!![a, 0; 0, b] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add]
    have hv_ne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv (funext fun i ↦ by fin_cases i <;> simp [hall.1, hall.2])
    have h0_nn : 0 ≤ v 0 * (a * v 0) :=
      (mul_nonneg ha.le (sq_nonneg (v 0))).trans_eq (by ring)
    have h1_nn : 0 ≤ v 1 * (b * v 1) :=
      (mul_nonneg hb.le (sq_nonneg (v 1))).trans_eq (by ring)
    rcases hv_ne with h0 | h1
    · have h0_pos : 0 < v 0 * (a * v 0) :=
        (mul_pos ha (sq_pos_of_ne_zero h0)).trans_eq (by ring)
      linarith
    · have h1_pos : 0 < v 1 * (b * v 1) :=
        (mul_pos hb (sq_pos_of_ne_zero h1)).trans_eq (by ring)
      linarith

/-- Concrete non-degenerate `2 × 2` witness for Proposition 2
(`riccatiOp_strict_contraction_of_posDef_surjective`): for a non-identity `2 × 2` system with
$A_k = \begin{bmatrix} 2 & 1 \\ 0 & 3 \end{bmatrix}$,
$B_k = \begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$,
$Q_k = \begin{bmatrix} 2 & 0 \\ 0 & 3 \end{bmatrix} \in \mathbb{S}_{++}^2$,
$R_k = \begin{bmatrix} 1 & 0 \\ 0 & 2 \end{bmatrix} \in \mathbb{S}_{++}^2$, and non-scalar positive
definite matrices $X = \mathrm{diag}(1, 4)$ and $Y = \mathrm{diag}(4, 1)$ in $\mathbb{S}_{++}^2$,
we have $A_k, B_k, Q_k, R_k \neq I_2$, $\delta(X, Y) > 0$,
$\delta(\mathcal{R}_k(X), \mathcal{R}_k(Y)) \le \rho_k \cdot \delta(X, Y)$, and $\rho_k < 1$. -/
theorem example_prop2_strict_contraction_fin_two (k : ℕ) :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![2, 1; 0, 3]
    let B : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![1, 1; 0, 1]
    let Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![2, 0; 0, 3]
    let R : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![1, 0; 0, 2]
    let X : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 4]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := !![4, 0; 0, 1]
    A k ≠ 1 ∧ B k ≠ 1 ∧ Q k ≠ 1 ∧ R k ≠ 1 ∧
      X.PosDef ∧ Y.PosDef ∧ 0 < riemannianDist X Y ∧
      riemannianDist (riccatiOp A B Q R k X) (riccatiOp A B Q R k Y) ≤
        riccatiContractionRate A B Q R k * riemannianDist X Y ∧
      riccatiContractionRate A B Q R k < 1 := by
  intro A B Q R X Y
  have hA_ne : A k ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    norm_num [A] at h00
  have hB_ne : B k ≠ 1 := fun h ↦ by
    have h01 := congrFun (congrFun h 0) 1
    norm_num [B] at h01
  have hQ_ne : Q k ≠ 1 := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    norm_num [Q] at h00
  have hR_ne : R k ≠ 1 := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1
    norm_num [R] at h11
  have hA_det : IsUnit (A k).det :=
    isUnit_iff_ne_zero.mpr (by rw [Matrix.det_fin_two]; norm_num [A])
  have hA : IsUnit (A k) := (Matrix.isUnit_iff_isUnit_det _).mpr hA_det
  have hB_det : IsUnit (B k).det :=
    isUnit_iff_ne_zero.mpr (by rw [Matrix.det_fin_two]; norm_num [B])
  have hB : Function.Surjective (B k).mulVec := fun y ↦
    ⟨(B k)⁻¹.mulVec y, by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hB_det, Matrix.one_mulVec]⟩
  have hQ : (Q k).PosDef := posDef_diag_fin_two (by norm_num) (by norm_num)
  have hR : (R k).PosDef := posDef_diag_fin_two (by norm_num) (by norm_num)
  have hX : X.PosDef := posDef_diag_fin_two (by norm_num) (by norm_num)
  have hY : Y.PosDef := posDef_diag_fin_two (by norm_num) (by norm_num)
  have hXY_ne : X ≠ Y := fun h ↦ by
    have h00 := congrFun (congrFun h 0) 0
    norm_num [X, Y] at h00
  have hdist_pos : 0 < riemannianDist X Y :=
    lt_of_le_of_ne (riemannianDist_nonneg X Y)
      (Ne.symm (mt (riemannianDist_eq_zero_iff hX hY).mp hXY_ne))
  obtain ⟨hcontr, hrate⟩ :=
    riccatiOp_strict_contraction_of_posDef_surjective A B Q R k hA hQ hR hB hX hY
  exact ⟨hA_ne, hB_ne, hQ_ne, hR_ne, hX, hY, hdist_pos, hcontr, hrate⟩

end RiccatiLFTAndContraction

end Papers.arxiv_2305_06003
