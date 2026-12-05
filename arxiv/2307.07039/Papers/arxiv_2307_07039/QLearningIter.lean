module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Eleni Zavrakli, Andrew Parnell, Andrew Dickson, and Subhrakanti Dey, "Data-driven Linear Quadratic
Tracking based Temperature Control of a Big Area Additive Manufacturing System", arXiv:2307.07039,
https://arxiv.org/abs/2307.07039v1. Original paper copyright (c) 2023 the authors, licensed under CC
BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2307_07039/README.md. -/

public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
public import Papers.arxiv_2307_07039.QLearning

import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Sym.Card
import TauCeti.Analysis.Matrix.QuadraticBounds
import TauCeti.LinearAlgebra.Matrix.Symmetric
import TauCeti.Topology.Instances.Matrix

/-!
# Regularized Least-Squares Q-Learning (Algorithm 3) and Convergence

Formalization of Algorithm 3 (State Feedback Q-Learning) and its least-squares, persistent
excitation, zero-regularization limit, and global convergence properties in Section 5 of
E. Zavrakli, A. Parnell, A. Dickson, and S. Dey, *Data-driven Linear Quadratic Tracking based
Temperature Control of a Big Area Additive Manufacturing System* (`arXiv:2307.07039`,
`main.tex` lines 313–343, `\label{policy_eval_state}` and
`\label{alg_ql_state}`):

1. **Regularized least-squares Q-learning step and symmetry preservation**:
   `Papers.arxiv_2307_07039.qLearnRegressor`, `Papers.arxiv_2307_07039.qLearnTarget`,
   `Papers.arxiv_2307_07039.qLearnGramMat`, `Papers.arxiv_2307_07039.qLearnRhsVec`,
   `Papers.arxiv_2307_07039.qLearnRegGramMat`, `Papers.arxiv_2307_07039.qLearnRidgeCost`,
   `Papers.arxiv_2307_07039.qLearnRlsStep`, `Papers.arxiv_2307_07039.qLearnRlsIter`,
   ridge positivity and unique optimality (`Papers.arxiv_2307_07039.posDef_qLearnRegGramMat`,
   `Papers.arxiv_2307_07039.qLearnRidgeCost_le`,
   `Papers.arxiv_2307_07039.qLearnRidgeCost_eq_iff`), and symmetry preservation
   (`Papers.arxiv_2307_07039.isSymm_qLearnRlsStep`).
2. **Persistent excitation, model-free policy evaluation, and `μ → 0⁺` limit**:
   `Papers.arxiv_2307_07039.IsPersistentlyExcitingSymm`, Gram-positivity and exact
   `(2n + m)(2n + m + 1) / 2` sample-size threshold
   (`Papers.arxiv_2307_07039.isPersistentlyExcitingSymm_iff_pos_gram`,
   `Papers.arxiv_2307_07039.exists_isPersistentlyExcitingSymm_iff`), unique symmetric policy
   evaluation (`Papers.arxiv_2307_07039.qLearnPolicyEval_unique_symm`), and `μ → 0⁺` limit
   (`Papers.arxiv_2307_07039.tendsto_qLearnRlsStep_nhdsWithin_zero`).
3. **Global convergence of Q-learning value iteration**:
   `Papers.arxiv_2307_07039.tendsto_riccatiIter_of_posSemidef`,
   `Papers.arxiv_2307_07039.tendsto_qLearnExactIter`,
   `Papers.arxiv_2307_07039.tendsto_kernelGain_qLearnExactIter`, and end-to-end augmented LQT
   convergence from `H^0 = 1` (`Papers.arxiv_2307_07039.lqtAug_qLearnExactIter_one_convergence`).
-/

@[expose] public section

namespace Papers.arxiv_2307_07039

open Filter Matrix
open scoped Topology Matrix Kronecker

section PrivateHelpers
private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) (h : ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_iff_isSymm.mpr hS) fun x ↦ by simpa using h x
private lemma posDef_of_isSymm_of_forall_dotProduct_mulVec_pos {ι : Type*} [Fintype ι]
    {S : Matrix ι ι ℝ} (hS : S.IsSymm) (h : ∀ x : ι → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (S *ᵥ x)) : S.PosDef :=
  PosDef.of_dotProduct_mulVec_pos (isHermitian_iff_isSymm.mpr hS) fun x hx ↦ by simpa using h x hx
private lemma posSemidef_quad_nonneg {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (v : ι → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v
private lemma posDef_quad_eq_zero_iff {ι : Type*} [Fintype ι] {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (v : ι → ℝ) : v ⬝ᵥ (S *ᵥ v) = 0 ↔ v = 0 :=
  ⟨fun h ↦ hS.mulVec_injective
    (by simpa using hS.posSemidef.dotProduct_mulVec_zero_iff.mp (by simpa using h)),
    fun h ↦ by simp [h]⟩
private lemma posSemidef_transpose_mul_mul {d m : Type*} [Fintype d] [Finite m] (M : Matrix d m ℝ)
    {S : Matrix d d ℝ} (hS : S.PosSemidef) : (Mᵀ * S * M).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]; exact hS.conjTranspose_mul_mul_same M
private lemma posSemidef_transpose_mul_self {d p : Type*} [Finite d] [Fintype p]
    (C : Matrix p d ℝ) : (Cᵀ * C).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self C
private lemma tendsto_matrix_iff {ι d₁ d₂ R : Type*} [TopologicalSpace R]
    {l : Filter ι} {f : ι → Matrix d₁ d₂ R} {M : Matrix d₁ d₂ R} :
    Tendsto f l (𝓝 M) ↔ ∀ i j, Tendsto (fun k ↦ f k i j) l (𝓝 (M i j)) :=
  tendsto_pi_nhds.trans (forall_congr' fun _ ↦ tendsto_pi_nhds)
private lemma exists_pos_posSemidef_sub_smul_one {ι : Type*} [Finite ι] [DecidableEq ι]
    {R : Matrix ι ι ℝ} (hR : R.PosDef) :
    ∃ c : ℝ, 0 < c ∧ (R - c • (1 : Matrix ι ι ℝ)).PosSemidef := by
  have := Fintype.ofFinite ι
  obtain ⟨c, _, hc, _, hbds⟩ :=
    TauCeti.exists_uniform_quadratic_bounds (X := Unit) (fun _ ↦ R) continuous_const fun _ ↦ hR
  refine ⟨c, hc, posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
    (hR.isHermitian.isSymm.sub (isSymm_one.smul c)) fun x ↦ ?_⟩
  have hnorm_sq : ‖(WithLp.toLp 2 x : EuclideanSpace ℝ ι)‖ ^ 2 = x ⬝ᵥ x := by
    simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)
  have hlo : c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (R *ᵥ x) := by
    simpa [hnorm_sq, Matrix.toQuadraticForm'_apply] using (hbds () (WithLp.toLp 2 x)).1
  simpa [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg] using hlo
private lemma abs_apply_le_half_diag_add_of_posSemidef {d : Type*} [Finite d]
    {S : Matrix d d ℝ} (hS : S.PosSemidef) (i j : d) : |S i j| ≤ (S i i + S j j) / 2 := by
  classical
  have := Fintype.ofFinite d
  have hSymm : S.IsSymm := hS.isHermitian.isSymm
  have hsingle : ∀ a b : d, Pi.single a (1 : ℝ) ⬝ᵥ (S *ᵥ Pi.single b 1) = S a b := fun a b ↦ by
    simp [dotProduct, mulVec, Pi.single_apply]
  have hp := posSemidef_quad_nonneg hS (Pi.single i 1 + Pi.single j 1)
  have hm := posSemidef_quad_nonneg hS (Pi.single i 1 - Pi.single j 1)
  rw [hSymm.add_dotProduct_mulVec_add, hsingle i i, hsingle j j, hsingle i j] at hp
  rw [hSymm.sub_dotProduct_mulVec_sub, hsingle i i, hsingle j j, hsingle i j] at hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩
private lemma tendsto_of_loewner_sandwich {d : Type*} [Finite d]
    {L X U : ℕ → Matrix d d ℝ} {P : Matrix d d ℝ}
    (hXL : ∀ k, (X k - L k).PosSemidef) (hUX : ∀ k, (U k - X k).PosSemidef)
    (hL : Tendsto L atTop (𝓝 P)) (hU : Tendsto U atTop (𝓝 P)) : Tendsto X atTop (𝓝 P) := by
  have hDiff_lim : Tendsto (fun k ↦ U k - L k) atTop (𝓝 0) := by simpa using hU.sub hL
  have hS_lim : Tendsto (fun k ↦ X k - L k) atTop (𝓝 0) := by
    rw [tendsto_matrix_iff]; intro i j
    have hdiag : ∀ a : d, Tendsto (fun k ↦ (U k - L k) a a) atTop (𝓝 0) :=
      fun a ↦ tendsto_matrix_iff.mp hDiff_lim a a
    have hbound : ∀ k, |(X k - L k) i j| ≤ ((U k - L k) i i + (U k - L k) j j) / 2 := fun k ↦ by
      have hi : (X k - L k) i i ≤ (U k - L k) i i := by
        have h := (hUX k).diag_nonneg (i := i); simp only [Matrix.sub_apply] at h ⊢; linarith
      have hj : (X k - L k) j j ≤ (U k - L k) j j := by
        have h := (hUX k).diag_nonneg (i := j); simp only [Matrix.sub_apply] at h ⊢; linarith
      exact (abs_apply_le_half_diag_add_of_posSemidef (hXL k) i j).trans (by linarith)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa only [Real.norm_eq_abs] using hbound k) ?_)
    simpa using ((hdiag i).add (hdiag j)).div_const (2 : ℝ)
  rw [show X = fun k ↦ L k + (X k - L k) from funext fun k ↦ by abel]; simpa using hL.add hS_lim
end PrivateHelpers

/-! ### Section 1: Regularized Least-Squares Q-Learning (Algorithm 3) Definitions -/

section Algorithm3Defs
variable {d m : Type*}
/-- Step 2 Kronecker state-action regressor `K_Z(t) = Z(t)ᵀ ⊗ Z(t)ᵀ` of Algorithm 3. -/
def qLearnRegressor (X : d → ℝ) (u : m → ℝ) : (d ⊕ m) × (d ⊕ m) → ℝ :=
  kroneckerQuadVec (Sum.elim X u)
/-- Definitional formula for `Papers.arxiv_2307_07039.qLearnRegressor`. -/
theorem qLearnRegressor_def (X : d → ℝ) (u : m → ℝ) :
    qLearnRegressor X u = kroneckerQuadVec (Sum.elim X u) := rfl
@[simp, grind =] lemma qLearnRegressor_apply (X : d → ℝ) (u : m → ℝ) (ij : (d ⊕ m) × (d ⊕ m)) :
    qLearnRegressor X u ij = Sum.elim X u ij.1 * Sum.elim X u ij.2 := rfl
/-- Step 4(i)–(iii) one-step Bellman target `c(t)` of Algorithm 3. -/
noncomputable def qLearnTarget [Fintype d] [Fintype m] [DecidableEq m]
    (Q₁ : Matrix d d ℝ) (R : Matrix m m ℝ) (γ : ℝ) (H : Matrix (d ⊕ m) (d ⊕ m) ℝ)
    (X : d → ℝ) (u : m → ℝ) (X' : d → ℝ) : ℝ :=
  X ⬝ᵥ (Q₁ *ᵥ X) + u ⬝ᵥ (R *ᵥ u) +
    γ * (kroneckerQuadVec (Sum.elim X' (-(kernelGain H *ᵥ X'))) ⬝ᵥ H.vec)
/-- Definitional formula for `Papers.arxiv_2307_07039.qLearnTarget`. -/
theorem qLearnTarget_def [Fintype d] [Fintype m] [DecidableEq m]
    (Q₁ : Matrix d d ℝ) (R : Matrix m m ℝ) (γ : ℝ) (H : Matrix (d ⊕ m) (d ⊕ m) ℝ)
    (X : d → ℝ) (u : m → ℝ) (X' : d → ℝ) :
    qLearnTarget Q₁ R γ H X u X' = X ⬝ᵥ (Q₁ *ᵥ X) + u ⬝ᵥ (R *ᵥ u) +
      γ * (kroneckerQuadVec (Sum.elim X' (-(kernelGain H *ᵥ X'))) ⬝ᵥ H.vec) := rfl
/-- Quadratic form rewrite of `qLearnTarget` via `kroneckerQuadVec_dotProduct_vec`. -/
theorem qLearnTarget_eq_dotProduct_kernel [Fintype d] [Fintype m] [DecidableEq m]
    (Q₁ : Matrix d d ℝ) (R : Matrix m m ℝ) (γ : ℝ) (H : Matrix (d ⊕ m) (d ⊕ m) ℝ)
    (X : d → ℝ) (u : m → ℝ) (X' : d → ℝ) :
    qLearnTarget Q₁ R γ H X u X' = X ⬝ᵥ (Q₁ *ᵥ X) + u ⬝ᵥ (R *ᵥ u) +
      γ * (Sum.elim X' (-(kernelGain H *ᵥ X')) ⬝ᵥ
        (H *ᵥ Sum.elim X' (-(kernelGain H *ᵥ X')))) := by
  rw [qLearnTarget_def, kroneckerQuadVec_dotProduct_vec]
/-- Step 5 empirical Kronecker Gram matrix $L = \sum_{t=1}^N K_Z(t)^\top K_Z(t)$ of Algorithm 3. -/
def qLearnGramMat {N : ℕ} (Z : Fin N → d ⊕ m → ℝ) :
    Matrix ((d ⊕ m) × (d ⊕ m)) ((d ⊕ m) × (d ⊕ m)) ℝ :=
  ∑ t : Fin N, Matrix.of fun a b ↦ kroneckerQuadVec (Z t) a * kroneckerQuadVec (Z t) b
/-- Definitional formula for `Papers.arxiv_2307_07039.qLearnGramMat`. -/
theorem qLearnGramMat_def {N : ℕ} (Z : Fin N → d ⊕ m → ℝ) :
    qLearnGramMat Z =
      ∑ t : Fin N, Matrix.of fun a b ↦ kroneckerQuadVec (Z t) a * kroneckerQuadVec (Z t) b := rfl
@[simp, grind =] lemma qLearnGramMat_apply {N : ℕ} (Z : Fin N → d ⊕ m → ℝ)
    (a b : (d ⊕ m) × (d ⊕ m)) :
    qLearnGramMat Z a b = ∑ t : Fin N, kroneckerQuadVec (Z t) a * kroneckerQuadVec (Z t) b := by
  simp [qLearnGramMat_def, Matrix.sum_apply]
/-- Step 5 empirical right-hand-side vector $R_{\mathrm{rhs}} = \sum_{t=1}^N K_Z(t)^\top c(t)$. -/
def qLearnRhsVec {N : ℕ} (Z : Fin N → d ⊕ m → ℝ) (c : Fin N → ℝ) : (d ⊕ m) × (d ⊕ m) → ℝ :=
  ∑ t : Fin N, c t • kroneckerQuadVec (Z t)
/-- Definitional formula for `Papers.arxiv_2307_07039.qLearnRhsVec`. -/
theorem qLearnRhsVec_def {N : ℕ} (Z : Fin N → d ⊕ m → ℝ) (c : Fin N → ℝ) :
    qLearnRhsVec Z c = ∑ t : Fin N, c t • kroneckerQuadVec (Z t) := rfl
@[simp, grind =] lemma qLearnRhsVec_apply {N : ℕ} (Z : Fin N → d ⊕ m → ℝ) (c : Fin N → ℝ)
    (a : (d ⊕ m) × (d ⊕ m)) : qLearnRhsVec Z c a = ∑ t : Fin N, c t * kroneckerQuadVec (Z t) a := by
  simp [qLearnRhsVec_def]
/-- Step 6 Tikhonov-regularized Gram matrix $L_r = L + \mu I$ of Algorithm 3. -/
def qLearnRegGramMat [DecidableEq d] [DecidableEq m] {N : ℕ} (Z : Fin N → d ⊕ m → ℝ) (μ : ℝ) :
    Matrix ((d ⊕ m) × (d ⊕ m)) ((d ⊕ m) × (d ⊕ m)) ℝ := qLearnGramMat Z + μ • 1
/-- Definitional formula for `Papers.arxiv_2307_07039.qLearnRegGramMat`. -/
theorem qLearnRegGramMat_def [DecidableEq d] [DecidableEq m] {N : ℕ}
    (Z : Fin N → d ⊕ m → ℝ) (μ : ℝ) : qLearnRegGramMat Z μ = qLearnGramMat Z + μ • 1 := rfl
/-- Regularized ridge least-squares objective minimized in Steps 5–7 of Algorithm 3. -/
def qLearnRidgeCost [Fintype d] [Fintype m] {N : ℕ} (Z : Fin N → d ⊕ m → ℝ) (c : Fin N → ℝ)
    (μ : ℝ) (w : (d ⊕ m) × (d ⊕ m) → ℝ) : ℝ :=
  (∑ t : Fin N, (kroneckerQuadVec (Z t) ⬝ᵥ w - c t) ^ 2) + μ * (w ⬝ᵥ w)
/-- Definitional formula for `Papers.arxiv_2307_07039.qLearnRidgeCost`. -/
theorem qLearnRidgeCost_def [Fintype d] [Fintype m] {N : ℕ} (Z : Fin N → d ⊕ m → ℝ)
    (c : Fin N → ℝ) (μ : ℝ) (w : (d ⊕ m) × (d ⊕ m) → ℝ) :
    qLearnRidgeCost Z c μ w =
      (∑ t : Fin N, (kroneckerQuadVec (Z t) ⬝ᵥ w - c t) ^ 2) + μ * (w ⬝ᵥ w) := rfl
variable [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m] {N : ℕ}
  (Q₁ : Matrix d d ℝ) (R : Matrix m m ℝ) (γ μ : ℝ)
  (XData : Fin N → d → ℝ) (uData : Fin N → m → ℝ) (XNext : Fin N → d → ℝ)
/-- Step 7 regularized least-squares update of Algorithm 3, unvectorizing $L_r^{-1} R$. -/
noncomputable def qLearnRlsStep (H : Matrix (d ⊕ m) (d ⊕ m) ℝ) : Matrix (d ⊕ m) (d ⊕ m) ℝ :=
  let Z : Fin N → d ⊕ m → ℝ := fun t ↦ Sum.elim (XData t) (uData t)
  let c : Fin N → ℝ := fun t ↦ qLearnTarget Q₁ R γ H (XData t) (uData t) (XNext t)
  (vecLinearEquiv ℝ (d ⊕ m) (d ⊕ m)).symm ((qLearnRegGramMat Z μ)⁻¹ *ᵥ qLearnRhsVec Z c)
/-- Definitional formula for `Papers.arxiv_2307_07039.qLearnRlsStep`. -/
theorem qLearnRlsStep_def (H : Matrix (d ⊕ m) (d ⊕ m) ℝ) :
    qLearnRlsStep Q₁ R γ μ XData uData XNext H = (vecLinearEquiv ℝ (d ⊕ m) (d ⊕ m)).symm
      ((qLearnRegGramMat (fun t ↦ Sum.elim (XData t) (uData t)) μ)⁻¹ *ᵥ
        qLearnRhsVec (fun t ↦ Sum.elim (XData t) (uData t))
          (fun t ↦ qLearnTarget Q₁ R γ H (XData t) (uData t) (XNext t))) := rfl
/-- Multi-step iterate sequence $H^i$ of Algorithm 3 initialized at $H^0$. -/
noncomputable def qLearnRlsIter (H₀ : Matrix (d ⊕ m) (d ⊕ m) ℝ) : ℕ → Matrix (d ⊕ m) (d ⊕ m) ℝ
  | 0 => H₀
  | i + 1 => qLearnRlsStep Q₁ R γ μ XData uData XNext (qLearnRlsIter H₀ i)
/-- Structural recursion characterization of `Papers.arxiv_2307_07039.qLearnRlsIter`. -/
theorem qLearnRlsIter_def (H₀ : Matrix (d ⊕ m) (d ⊕ m) ℝ) :
    qLearnRlsIter Q₁ R γ μ XData uData XNext H₀ =
      Nat.rec H₀ (fun _ Hi ↦ qLearnRlsStep Q₁ R γ μ XData uData XNext Hi) := by
  funext i; induction i with
  | zero => rfl
  | succ i ih => exact congrArg (qLearnRlsStep Q₁ R γ μ XData uData XNext) ih
@[simp, grind =] lemma qLearnRlsIter_zero (H₀ : Matrix (d ⊕ m) (d ⊕ m) ℝ) :
    qLearnRlsIter Q₁ R γ μ XData uData XNext H₀ 0 = H₀ := rfl
@[simp, grind =] lemma qLearnRlsIter_succ (H₀ : Matrix (d ⊕ m) (d ⊕ m) ℝ) (i : ℕ) :
    qLearnRlsIter Q₁ R γ μ XData uData XNext H₀ (i + 1) =
      qLearnRlsStep Q₁ R γ μ XData uData XNext (qLearnRlsIter Q₁ R γ μ XData uData XNext H₀ i) :=
  rfl
end Algorithm3Defs

/-! ### Section 2: Ridge Optimality and Automatic Symmetry Preservation -/

section RidgeAndSymmetry
variable {d m : Type*} {N : ℕ}
/-- Action of `qLearnGramMat Z` on `w : (d ⊕ m) × (d ⊕ m) → ℝ`. -/
theorem qLearnGramMat_mulVec [Fintype d] [Fintype m] (Z : Fin N → d ⊕ m → ℝ)
    (w : (d ⊕ m) × (d ⊕ m) → ℝ) :
    qLearnGramMat Z *ᵥ w = ∑ t : Fin N, (kroneckerQuadVec (Z t) ⬝ᵥ w) • kroneckerQuadVec (Z t) := by
  ext a; simp only [mulVec, dotProduct, qLearnGramMat_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
/-- Quadratic form of `qLearnGramMat Z`: `w ⬝ᵥ (qLearnGramMat Z *ᵥ w) = ∑ t, (K_Z(t) ⬝ᵥ w) ^ 2`. -/
theorem dotProduct_qLearnGramMat_mulVec [Fintype d] [Fintype m] (Z : Fin N → d ⊕ m → ℝ)
    (w : (d ⊕ m) × (d ⊕ m) → ℝ) :
    w ⬝ᵥ (qLearnGramMat Z *ᵥ w) = ∑ t : Fin N, (kroneckerQuadVec (Z t) ⬝ᵥ w) ^ 2 := by
  rw [qLearnGramMat_mulVec, dotProduct_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [dotProduct_smul, smul_eq_mul, dotProduct_comm w, sq]
/-- `qLearnGramMat Z` is symmetric for every dataset `Z`. -/
theorem isSymm_qLearnGramMat (Z : Fin N → d ⊕ m → ℝ) : (qLearnGramMat Z).IsSymm := by
  ext a b; simp [mul_comm]
/-- `qLearnGramMat Z` is positive semidefinite for every dataset `Z`. -/
theorem posSemidef_qLearnGramMat [Finite d] [Finite m] (Z : Fin N → d ⊕ m → ℝ) :
    (qLearnGramMat Z).PosSemidef := by
  have := Fintype.ofFinite d; have := Fintype.ofFinite m
  refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg (isSymm_qLearnGramMat Z) fun w ↦ ?_
  rw [dotProduct_qLearnGramMat_mulVec]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
/-- `qLearnRegGramMat Z μ` is symmetric for every dataset `Z` and `μ : ℝ`. -/
theorem isSymm_qLearnRegGramMat [DecidableEq d] [DecidableEq m]
    (Z : Fin N → d ⊕ m → ℝ) (μ : ℝ) : (qLearnRegGramMat Z μ).IsSymm :=
  (isSymm_qLearnGramMat Z).add (isSymm_one.smul μ)
/-- **Unconditional positive definiteness of `qLearnRegGramMat Z μ`** for every `μ > 0`. -/
theorem posDef_qLearnRegGramMat [Finite d] [DecidableEq d] [Finite m] [DecidableEq m]
    (Z : Fin N → d ⊕ m → ℝ) {μ : ℝ} (hμ : 0 < μ) : (qLearnRegGramMat Z μ).PosDef := by
  rw [qLearnRegGramMat_def]
  exact PosDef.posSemidef_add (posSemidef_qLearnGramMat Z) (PosDef.one.smul hμ)
private lemma dotProduct_kroneckerQuadVec_comp_swap [Fintype d] [Fintype m]
    (z : d ⊕ m → ℝ) (w : (d ⊕ m) × (d ⊕ m) → ℝ) :
    kroneckerQuadVec z ⬝ᵥ (w ∘ Prod.swap) = kroneckerQuadVec z ⬝ᵥ w := by
  simp only [dotProduct, Function.comp_apply]
  calc ∑ ij, kroneckerQuadVec z ij * w ij.swap
    _ = ∑ ij, kroneckerQuadVec z ij.swap * w ij.swap :=
        Finset.sum_congr rfl fun ij _ ↦ by rw [kroneckerQuadVec_swap]
    _ = ∑ ij, kroneckerQuadVec z ij * w ij :=
        Equiv.sum_comp (Equiv.prodComm (d ⊕ m) (d ⊕ m)) (fun ij ↦ kroneckerQuadVec z ij * w ij)
variable [Fintype d] [DecidableEq d] [Fintype m] [DecidableEq m]
/-- **Invertibility of `qLearnRegGramMat Z μ` for `μ > 0`**. -/
theorem isUnit_qLearnRegGramMat (Z : Fin N → d ⊕ m → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    IsUnit (qLearnRegGramMat Z μ) := (posDef_qLearnRegGramMat Z hμ).isUnit
/-- **Exact completion of squares for the regularized Q-learning least-squares objective**. -/
theorem qLearnRidgeCost_eq_completion_of_squares
    (Z : Fin N → d ⊕ m → ℝ) (c : Fin N → ℝ) {μ : ℝ} (hμ : 0 < μ) (w : (d ⊕ m) × (d ⊕ m) → ℝ) :
    let wStar := (qLearnRegGramMat Z μ)⁻¹ *ᵥ qLearnRhsVec Z c
    qLearnRidgeCost Z c μ w =
      qLearnRidgeCost Z c μ wStar + (w - wStar) ⬝ᵥ (qLearnRegGramMat Z μ *ᵥ (w - wStar)) := by
  intro wStar; let Lr := qLearnRegGramMat Z μ
  have hLr_det : IsUnit Lr.det := (isUnit_iff_isUnit_det _).mp (isUnit_qLearnRegGramMat Z hμ)
  have hLr_wStar : Lr *ᵥ wStar = qLearnRhsVec Z c := by
    dsimp only [wStar, Lr]; rw [mulVec_mulVec, mul_nonsing_inv _ hLr_det, one_mulVec]
  have hexp : ∀ v : (d ⊕ m) × (d ⊕ m) → ℝ, qLearnRidgeCost Z c μ v =
      v ⬝ᵥ (Lr *ᵥ v) - 2 * (v ⬝ᵥ (Lr *ᵥ wStar)) + ∑ t : Fin N, c t ^ 2 := fun v ↦ by
    have h1 : v ⬝ᵥ (Lr *ᵥ v) =
        (∑ t : Fin N, (kroneckerQuadVec (Z t) ⬝ᵥ v) ^ 2) + μ * (v ⬝ᵥ v) := by
      dsimp only [Lr]; rw [qLearnRegGramMat_def, add_mulVec, dotProduct_add,
        dotProduct_qLearnGramMat_mulVec, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
    have h2 : v ⬝ᵥ (Lr *ᵥ wStar) = ∑ t : Fin N, c t * (kroneckerQuadVec (Z t) ⬝ᵥ v) := by
      rw [hLr_wStar, qLearnRhsVec_def, dotProduct_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [dotProduct_smul, smul_eq_mul, dotProduct_comm v]
    have hterm : ∀ t : Fin N, (kroneckerQuadVec (Z t) ⬝ᵥ v - c t) ^ 2 =
        (kroneckerQuadVec (Z t) ⬝ᵥ v) ^ 2 -
          2 * (c t * (kroneckerQuadVec (Z t) ⬝ᵥ v)) + c t ^ 2 := fun _ ↦ by ring
    rw [qLearnRidgeCost_def]; simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, h1, h2]; ring
  rw [hexp w, hexp wStar, (isSymm_qLearnRegGramMat Z μ).sub_dotProduct_mulVec_sub]; ring
/-- **Global optimality of the Algorithm 3 ridge estimator** for `μ > 0`. -/
theorem qLearnRidgeCost_le (Z : Fin N → d ⊕ m → ℝ) (c : Fin N → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (w : (d ⊕ m) × (d ⊕ m) → ℝ) :
    qLearnRidgeCost Z c μ ((qLearnRegGramMat Z μ)⁻¹ *ᵥ qLearnRhsVec Z c) ≤
      qLearnRidgeCost Z c μ w := by
  rw [qLearnRidgeCost_eq_completion_of_squares Z c hμ w]
  exact le_add_of_nonneg_right (posSemidef_quad_nonneg (posDef_qLearnRegGramMat Z hμ).posSemidef _)
/-- **Unique global minimality of the Algorithm 3 ridge estimator** for `μ > 0`. -/
theorem qLearnRidgeCost_eq_iff (Z : Fin N → d ⊕ m → ℝ) (c : Fin N → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (w : (d ⊕ m) × (d ⊕ m) → ℝ) :
    let wStar := (qLearnRegGramMat Z μ)⁻¹ *ᵥ qLearnRhsVec Z c
    qLearnRidgeCost Z c μ w = qLearnRidgeCost Z c μ wStar ↔ w = wStar := by
  intro wStar; rw [qLearnRidgeCost_eq_completion_of_squares Z c hμ w, add_eq_left,
    posDef_quad_eq_zero_iff (posDef_qLearnRegGramMat Z hμ), sub_eq_zero]
private lemma qLearnRegGramMat_mulVec_comp_swap
    (Z : Fin N → d ⊕ m → ℝ) (μ : ℝ) (w : (d ⊕ m) × (d ⊕ m) → ℝ) :
    (qLearnRegGramMat Z μ *ᵥ w) ∘ Prod.swap = qLearnRegGramMat Z μ *ᵥ (w ∘ Prod.swap) := by
  ext ij; rw [qLearnRegGramMat_def, add_mulVec, add_mulVec, Function.comp_apply, Pi.add_apply,
    Pi.add_apply, qLearnGramMat_mulVec, qLearnGramMat_mulVec]
  simp only [Finset.sum_apply, Pi.smul_apply, kroneckerQuadVec_swap,
    dotProduct_kroneckerQuadVec_comp_swap, smul_mulVec, one_mulVec, Function.comp_apply]
/-- Swap invariance of `(qLearnRegGramMat Z μ)⁻¹ *ᵥ qLearnRhsVec Z c` for `μ > 0`. -/
theorem qLearnRegGram_inv_mulVec_rhs_comp_swap
    (Z : Fin N → d ⊕ m → ℝ) (c : Fin N → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    ((qLearnRegGramMat Z μ)⁻¹ *ᵥ qLearnRhsVec Z c) ∘ Prod.swap =
      (qLearnRegGramMat Z μ)⁻¹ *ᵥ qLearnRhsVec Z c := by
  let Lr := qLearnRegGramMat Z μ
  have hdet : IsUnit Lr.det := (isUnit_iff_isUnit_det _).mp (isUnit_qLearnRegGramMat Z hμ)
  have hLr_wStar : Lr *ᵥ (Lr⁻¹ *ᵥ qLearnRhsVec Z c) = qLearnRhsVec Z c := by
    rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hrhs_swap : qLearnRhsVec Z c ∘ Prod.swap = qLearnRhsVec Z c := by
    ext ij; simp [qLearnRhsVec_apply, mul_comm]
  refine (posDef_qLearnRegGramMat Z hμ).mulVec_injective ?_
  rw [← qLearnRegGramMat_mulVec_comp_swap, hLr_wStar, hrhs_swap]
/-- **Automatic symmetry preservation of Algorithm 3**: for every dataset, target parameters, and
`μ > 0`, `qLearnRlsStep Q₁ R γ μ XData uData XNext H` is symmetric. -/
theorem isSymm_qLearnRlsStep (Q₁ : Matrix d d ℝ) (R : Matrix m m ℝ) (γ : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (XData : Fin N → d → ℝ) (uData : Fin N → m → ℝ) (XNext : Fin N → d → ℝ)
    (H : Matrix (d ⊕ m) (d ⊕ m) ℝ) :
    (qLearnRlsStep Q₁ R γ μ XData uData XNext H).IsSymm := by
  rw [qLearnRlsStep_def]
  have hswap := qLearnRegGram_inv_mulVec_rhs_comp_swap (fun t ↦ Sum.elim (XData t) (uData t))
    (fun t ↦ qLearnTarget Q₁ R γ H (XData t) (uData t) (XNext t)) hμ
  ext a b; simpa [vecLinearEquiv_symm_apply] using congr_fun hswap (b, a)
/-- Every iterate `qLearnRlsIter ... H₀ i` of Algorithm 3 is symmetric when `H₀.IsSymm` and
`μ > 0`. -/
theorem isSymm_qLearnRlsIter (Q₁ : Matrix d d ℝ) (R : Matrix m m ℝ) (γ : ℝ) {μ : ℝ} (hμ : 0 < μ)
    (XData : Fin N → d → ℝ) (uData : Fin N → m → ℝ) (XNext : Fin N → d → ℝ)
    {H₀ : Matrix (d ⊕ m) (d ⊕ m) ℝ} (hH₀ : H₀.IsSymm) (i : ℕ) :
    (qLearnRlsIter Q₁ R γ μ XData uData XNext H₀ i).IsSymm := by
  induction i with
  | zero => exact hH₀
  | succ i _ => exact isSymm_qLearnRlsStep Q₁ R γ hμ XData uData XNext _
end RidgeAndSymmetry

/-! ### Section 3: Persistent Excitation, `μ → 0⁺` Limit, and Global Convergence -/

section PersistentExcitationAndConvergence
variable {d m : Type*} [Fintype d] [Fintype m]
/-- **Persistent excitation on symmetric matrices**: `Z : Fin N → d ⊕ m → ℝ` separates symmetric
matrices via `(Z(t)ᵀ ⊗ Z(t)ᵀ) vec(S)`. -/
def IsPersistentlyExcitingSymm {N : ℕ} (Z : Fin N → d ⊕ m → ℝ) : Prop :=
  ∀ S : Matrix (d ⊕ m) (d ⊕ m) ℝ, S.IsSymm →
    (∀ t : Fin N, kroneckerQuadVec (Z t) ⬝ᵥ S.vec = 0) → S = 0
/-- Definitional unfolding of `Papers.arxiv_2307_07039.IsPersistentlyExcitingSymm`. -/
theorem isPersistentlyExcitingSymm_def {N : ℕ} (Z : Fin N → d ⊕ m → ℝ) :
    IsPersistentlyExcitingSymm Z = (∀ S : Matrix (d ⊕ m) (d ⊕ m) ℝ, S.IsSymm →
      (∀ t : Fin N, kroneckerQuadVec (Z t) ⬝ᵥ S.vec = 0) → S = 0) := rfl
@[simp, grind =] lemma isPersistentlyExcitingSymm_iff {N : ℕ} {Z : Fin N → d ⊕ m → ℝ} :
    IsPersistentlyExcitingSymm Z ↔ ∀ S : Matrix (d ⊕ m) (d ⊕ m) ℝ, S.IsSymm →
      (∀ t : Fin N, kroneckerQuadVec (Z t) ⬝ᵥ S.vec = 0) → S = 0 := Iff.rfl
/-- **Gram-positivity characterization**: `IsPersistentlyExcitingSymm Z` iff
`0 < S.vec ⬝ᵥ (qLearnGramMat Z *ᵥ S.vec)` for all nonzero symmetric `S`. -/
theorem isPersistentlyExcitingSymm_iff_pos_gram {N : ℕ} (Z : Fin N → d ⊕ m → ℝ) :
    IsPersistentlyExcitingSymm Z ↔ ∀ S : Matrix (d ⊕ m) (d ⊕ m) ℝ, S.IsSymm → S ≠ 0 →
      0 < S.vec ⬝ᵥ (qLearnGramMat Z *ᵥ S.vec) := by
  refine ⟨fun hPE S hS hSne ↦ ?_, fun hpos S hS hall ↦ ?_⟩
  · rw [dotProduct_qLearnGramMat_mulVec]
    refine lt_of_le_of_ne' (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) fun hzero ↦
      hSne (hPE S hS fun t ↦ sq_eq_zero_iff.mp <|
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero t (Finset.mem_univ t))
  · by_contra hSne; have hp := hpos S hS hSne
    rw [dotProduct_qLearnGramMat_mulVec] at hp; simp [hall] at hp
/-- **Exact sample-size threshold for persistent excitation**: a persistently exciting dataset of
`N` transitions exists iff `(|d| + |m|) * (|d| + |m| + 1) / 2 ≤ N`. -/
theorem exists_isPersistentlyExcitingSymm_iff (N : ℕ) :
    (∃ Z : Fin N → d ⊕ m → ℝ, IsPersistentlyExcitingSymm Z) ↔
      (Fintype.card d + Fintype.card m) * (Fintype.card d + Fintype.card m + 1) / 2 ≤ N := by
  classical
  rw [← Fintype.card_sum (α := d) (β := m), ← finrank_symmMatrixSubmodule_of_fintype (d ⊕ m) ℝ]
  refine ⟨?_, fun hN ↦ ?_⟩
  · rintro ⟨Z, hPE⟩
    let Φ : symmMatrixSubmodule (d ⊕ m) ℝ →ₗ[ℝ] (Fin N → ℝ) :=
      { toFun := fun S t ↦ kroneckerQuadVec (Z t) ⬝ᵥ S.1.vec
        map_add' := fun S₁ S₂ ↦ funext fun t ↦ by simp [Submodule.coe_add, vec_add, dotProduct_add]
        map_smul' := fun c S ↦ funext fun t ↦ by simp [vec_smul, dotProduct_smul] }
    have hinj : Function.Injective Φ := LinearMap.ker_eq_bot.mp <| (Submodule.eq_bot_iff _).mpr
      fun S hS ↦ Subtype.ext (hPE S.1 S.2 fun t ↦ congr_fun hS t)
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_le_finrank_of_injective hinj
  · rw [(symmMatrixSym2LinearEquiv (d ⊕ m) ℝ).finrank_eq, Module.finrank_fintype_fun_eq_card] at hN
    by_cases hemp : IsEmpty (Sym2 (d ⊕ m))
    · have : IsEmpty (d ⊕ m) := ⟨fun x ↦ hemp.false s(x, x)⟩
      exact ⟨0, fun S _ _ ↦ Subsingleton.elim S 0⟩
    · obtain ⟨p₀⟩ := not_isEmpty_iff.mp hemp
      let k := Fintype.card (Sym2 (d ⊕ m))
      let e : Sym2 (d ⊕ m) ≃ Fin k := Fintype.equivFin (Sym2 (d ⊕ m))
      let idxMap : Fin N → Sym2 (d ⊕ m) := fun t ↦ if ht : (t : ℕ) < k then e.symm ⟨t, ht⟩ else p₀
      let probe : Sym2 (d ⊕ m) → d ⊕ m → ℝ :=
        Sym2.lift ⟨fun a b ↦ if a = b then Pi.single a 1 else Pi.single a 1 + Pi.single b 1,
          fun a b ↦ by
            by_cases hab : a = b
            · subst hab; rfl
            · simp [hab, Ne.symm hab, add_comm]⟩
      refine ⟨fun t ↦ probe (idxMap t), fun S hS hall ↦ ?_⟩
      have hsingle : ∀ x y : d ⊕ m, Pi.single x (1 : ℝ) ⬝ᵥ (S *ᵥ Pi.single y 1) = S x y :=
        fun x y ↦ by simp [dotProduct, mulVec, Pi.single_apply]
      have hprobe : ∀ p : Sym2 (d ⊕ m), probe p ⬝ᵥ (S *ᵥ probe p) = 0 := fun p ↦ by
        let i : Fin k := e p
        let t : Fin N := ⟨i.1, lt_of_lt_of_le i.2 hN⟩
        have ht : idxMap t = p := by simp [idxMap, t, i.2, i]
        have h0 := hall t; dsimp only at h0; rwa [kroneckerQuadVec_dotProduct_vec, ht] at h0
      have hdiag : ∀ a : d ⊕ m, S a a = 0 := fun a ↦ by
        have ha := hprobe s(a, a); dsimp only [probe, Sym2.lift_mk] at ha; simpa [hsingle] using ha
      ext a b; rw [Matrix.zero_apply]
      by_cases hab : a = b
      · subst hab; exact hdiag a
      · have hab0 := hprobe s(a, b)
        have hp_eq : probe s(a, b) = Pi.single a 1 + Pi.single b 1 := by simp [probe, hab]
        rw [hp_eq, hS.add_dotProduct_mulVec_add, hsingle a a, hsingle b b, hsingle a b,
          hdiag a, hdiag b] at hab0
        linarith
private lemma exists_pos_gram_lower_bound_of_isPersistentlyExcitingSymm {N : ℕ}
    {Z : Fin N → d ⊕ m → ℝ} (hPE : IsPersistentlyExcitingSymm Z) :
    ∃ c > 0, ∀ S : Matrix (d ⊕ m) (d ⊕ m) ℝ, S.IsSymm → ∀ i j : d ⊕ m,
      c * (S i j) ^ 2 ≤ S.vec ⬝ᵥ (qLearnGramMat Z *ᵥ S.vec) := by
  classical
  let ι := d ⊕ m
  let Ψ : (Sym2 ι → ℝ) →ₗ[ℝ] (ι × ι → ℝ) :=
    (vecLinearEquiv ℝ ι ι).toLinearMap.comp
      ((symmMatrixSubmodule ι ℝ).subtype.comp (symmMatrixSym2LinearEquiv ι ℝ).symm.toLinearMap)
  have hΨ_vec : ∀ g : Sym2 ι → ℝ, Ψ g = (((symmMatrixSym2LinearEquiv ι ℝ).symm g).1).vec :=
    fun g ↦ by dsimp only [Ψ]; rw [LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, coe_vecLinearEquiv]; rfl
  let L := qLearnGramMat Z
  let b : Sym2 ι → Sym2 ι → ℝ := fun p q ↦ Ψ (Pi.single p 1) ⬝ᵥ (L *ᵥ Ψ (Pi.single q 1))
  let Msym : Matrix (Sym2 ι) (Sym2 ι) ℝ := Matrix.of b
  have hquad_eq : ∀ g : Sym2 ι → ℝ, g ⬝ᵥ (Msym *ᵥ g) = Ψ g ⬝ᵥ (L *ᵥ Ψ g) := fun g ↦ by
    have hg : g = ∑ p : Sym2 ι, g p • Pi.single p 1 := by
      ext q; simp [Finset.sum_apply, Pi.single_apply]
    have hΨsum : Ψ g = ∑ p : Sym2 ι, g p • Ψ (Pi.single p 1) := by
      conv_lhs => rw [hg]
      rw [map_sum]; exact Finset.sum_congr rfl fun p _ ↦ map_smul Ψ (g p) (Pi.single p 1)
    rw [hΨsum, mulVec_sum, sum_dotProduct]
    simp_rw [dotProduct_sum, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    change ∑ p, g p * ∑ q, b p q * g q = ∑ p, ∑ q, g p * (g q * b p q)
    exact Finset.sum_congr rfl fun p _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hMsym_pos : Msym.PosDef := by
    refine posDef_of_isSymm_of_forall_dotProduct_mulVec_pos
      (Matrix.ext fun p q ↦ (isSymm_qLearnGramMat Z).dotProduct_mulVec_comm) fun g hg ↦ ?_
    rw [hquad_eq g, hΨ_vec g]
    exact (isPersistentlyExcitingSymm_iff_pos_gram Z).mp hPE _
      ((symmMatrixSym2LinearEquiv ι ℝ).symm g).2
      (fun h0 ↦ hg ((symmMatrixSym2LinearEquiv ι ℝ).symm.injective (Subtype.ext h0)))
  obtain ⟨c, hc_pos, hc_psd⟩ := exists_pos_posSemidef_sub_smul_one hMsym_pos
  refine ⟨c, hc_pos, fun S hS i j ↦ ?_⟩
  let g : Sym2 ι → ℝ := symmMatrixSym2LinearEquiv ι ℝ ⟨S, hS⟩
  have hΨg : Ψ g = S.vec := by rw [hΨ_vec g]; dsimp only [g]; rw [LinearEquiv.symm_apply_apply]
  have hlo : c * (g ⬝ᵥ g) ≤ g ⬝ᵥ (Msym *ᵥ g) := by
    simpa [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, sub_nonneg] using
      posSemidef_quad_nonneg hc_psd g
  have hij_le : (S i j) ^ 2 ≤ g ⬝ᵥ g := by
    have hgs : g s(i, j) = S i j := rfl
    rw [← hgs, dotProduct]
    simpa [sq] using Finset.single_le_sum (fun p _ ↦ mul_self_nonneg (g p))
      (Finset.mem_univ s(i, j))
  calc c * (S i j) ^ 2 ≤ c * (g ⬝ᵥ g) := mul_le_mul_of_nonneg_left hij_le hc_pos.le
    _ ≤ g ⬝ᵥ (Msym *ᵥ g) := hlo
    _ = S.vec ⬝ᵥ (L *ᵥ S.vec) := by rw [hquad_eq g, hΨg]
section ExactIterDefs
variable [DecidableEq m] (T : Matrix d d ℝ) (B₁ : Matrix d m ℝ) (Q₁ : Matrix d d ℝ)
  (R : Matrix m m ℝ)
/-- Exact model-free Q-learning value-iteration operator
$H \mapsto \mathrm{lqtKernelMat}(T, B_1, Q_1, R, \gamma, S(H))$. -/
noncomputable def qLearnExactStep (γ : ℝ) (H : Matrix (d ⊕ m) (d ⊕ m) ℝ) :
    Matrix (d ⊕ m) (d ⊕ m) ℝ := lqtKernelMat T B₁ Q₁ R γ (kernelSchurComplement H)
/-- Definitional formula for `Papers.arxiv_2307_07039.qLearnExactStep`. -/
theorem qLearnExactStep_def (γ : ℝ) (H : Matrix (d ⊕ m) (d ⊕ m) ℝ) :
    qLearnExactStep T B₁ Q₁ R γ H = lqtKernelMat T B₁ Q₁ R γ (kernelSchurComplement H) := rfl
/-- Exact Q-learning value-iteration sequence $H^i$ starting from $H^0$. -/
noncomputable def qLearnExactIter (γ : ℝ) (H₀ : Matrix (d ⊕ m) (d ⊕ m) ℝ) :
    ℕ → Matrix (d ⊕ m) (d ⊕ m) ℝ
  | 0 => H₀
  | i + 1 => qLearnExactStep T B₁ Q₁ R γ (qLearnExactIter γ H₀ i)
/-- Structural recursion characterization of `Papers.arxiv_2307_07039.qLearnExactIter`. -/
theorem qLearnExactIter_def (γ : ℝ) (H₀ : Matrix (d ⊕ m) (d ⊕ m) ℝ) :
    qLearnExactIter T B₁ Q₁ R γ H₀ =
      Nat.rec H₀ (fun _ Hi ↦ qLearnExactStep T B₁ Q₁ R γ Hi) := by
  funext i; induction i with
  | zero => rfl
  | succ i ih => exact congrArg (qLearnExactStep T B₁ Q₁ R γ) ih
@[simp, grind =] lemma qLearnExactIter_zero (γ : ℝ) (H₀ : Matrix (d ⊕ m) (d ⊕ m) ℝ) :
    qLearnExactIter T B₁ Q₁ R γ H₀ 0 = H₀ := rfl
@[simp, grind =] lemma qLearnExactIter_succ (γ : ℝ) (H₀ : Matrix (d ⊕ m) (d ⊕ m) ℝ) (i : ℕ) :
    qLearnExactIter T B₁ Q₁ R γ H₀ (i + 1) =
      qLearnExactStep T B₁ Q₁ R γ (qLearnExactIter T B₁ Q₁ R γ H₀ i) := rfl
/-- **Data-driven target identity**: along `X' = T *ᵥ X + B₁ *ᵥ u` and symmetric `H` with
invertible `H.toBlocks₂₂`, `qLearnTarget` equals
`kroneckerQuadVec (Sum.elim X u) ⬝ᵥ (qLearnExactStep T B₁ Q₁ R γ H).vec`. -/
theorem qLearnTarget_eq_kroneckerQuadVec_qLearnExactStep (γ : ℝ)
    {H : Matrix (d ⊕ m) (d ⊕ m) ℝ} (hH : H.IsSymm) (hH₂₂ : IsUnit H.toBlocks₂₂)
    (X : d → ℝ) (u : m → ℝ) :
    qLearnTarget Q₁ R γ H X u (T *ᵥ X + B₁ *ᵥ u) =
      kroneckerQuadVec (Sum.elim X u) ⬝ᵥ (qLearnExactStep T B₁ Q₁ R γ H).vec := by
  rw [qLearnTarget_eq_dotProduct_kernel, dotProduct_kernel_greedy_eq hH hH₂₂,
    kroneckerQuadVec_dotProduct_vec, qLearnExactStep_def, dotProduct_lqtKernelMat_mulVec]
/-- **Exact bridge between `qLearnExactIter` and `Matrix.riccatiIter`** for `0 ≤ γ`. -/
theorem kernelSchurComplement_qLearnExactIter_eq_riccatiIter {γ : ℝ} (hγ : 0 ≤ γ)
    (H₀ : Matrix (d ⊕ m) (d ⊕ m) ℝ) (i : ℕ) :
    kernelSchurComplement (qLearnExactIter T B₁ Q₁ R γ H₀ i) =
      riccatiIter (√γ • T) (√γ • B₁) Q₁ R (kernelSchurComplement H₀) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [qLearnExactIter_succ, qLearnExactStep_def, kernelSchurComplement_lqtKernelMat,
      discRiccatiStep_eq_riccatiStep_sqrt T B₁ Q₁ R hγ, ih, riccatiIter_succ]
/-- Explicit formula for `qLearnExactIter ... (i + 1)` via `Matrix.riccatiIter`. -/
theorem qLearnExactIter_succ_eq_lqtKernelMat_riccatiIter {γ : ℝ} (hγ : 0 ≤ γ)
    (H₀ : Matrix (d ⊕ m) (d ⊕ m) ℝ) (i : ℕ) :
    qLearnExactIter T B₁ Q₁ R γ H₀ (i + 1) =
      lqtKernelMat T B₁ Q₁ R γ
        (riccatiIter (√γ • T) (√γ • B₁) Q₁ R (kernelSchurComplement H₀) i) := by
  rw [qLearnExactIter_succ, qLearnExactStep_def,
    kernelSchurComplement_qLearnExactIter_eq_riccatiIter T B₁ Q₁ R hγ H₀ i]
end ExactIterDefs

variable [DecidableEq m]

/-- **Exact model-free policy evaluation under persistent excitation**: when
`XNext t = T *ᵥ XData t + B₁ *ᵥ uData t` and `Z t = Sum.elim (XData t) (uData t)` is persistently
exciting on symmetric matrices, `qLearnExactStep T B₁ Q₁ R γ H` is the unique symmetric solution
to `(Z(t)ᵀ ⊗ Z(t)ᵀ) vec(S) = c(t)` across `t : Fin N`. -/
theorem qLearnPolicyEval_unique_symm {N : ℕ}
    {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ} {Q₁ : Matrix d d ℝ} {R : Matrix m m ℝ} {γ : ℝ}
    {XData : Fin N → d → ℝ} {uData : Fin N → m → ℝ} {XNext : Fin N → d → ℝ}
    {H : Matrix (d ⊕ m) (d ⊕ m) ℝ}
    (hQ₁ : Q₁.IsSymm) (hR : R.IsSymm) (hH : H.IsSymm) (hH₂₂ : IsUnit H.toBlocks₂₂)
    (hstep : ∀ t : Fin N, XNext t = T *ᵥ XData t + B₁ *ᵥ uData t)
    (hPE : IsPersistentlyExcitingSymm (fun t ↦ Sum.elim (XData t) (uData t)))
    (S : Matrix (d ⊕ m) (d ⊕ m) ℝ) (hS : S.IsSymm) :
    (∀ t : Fin N, kroneckerQuadVec (Sum.elim (XData t) (uData t)) ⬝ᵥ S.vec =
        qLearnTarget Q₁ R γ H (XData t) (uData t) (XNext t)) ↔
      S = qLearnExactStep T B₁ Q₁ R γ H := by
  have hExact_symm : (qLearnExactStep T B₁ Q₁ R γ H).IsSymm :=
    isSymm_lqtKernelMat T B₁ γ hQ₁ hR (isSymm_kernelSchurComplement hH)
  refine ⟨fun hall ↦ sub_eq_zero.mp <| hPE _ (hS.sub hExact_symm) fun t ↦ ?_, ?_⟩
  · rw [vec_sub, dotProduct_sub, hall t, hstep t,
      qLearnTarget_eq_kroneckerQuadVec_qLearnExactStep T B₁ Q₁ R γ hH hH₂₂, sub_self]
  · rintro rfl t; rw [hstep t, qLearnTarget_eq_kroneckerQuadVec_qLearnExactStep T B₁ Q₁ R γ hH hH₂₂]

variable [DecidableEq d]

/-- **Zero-regularization limit (`μ → 0⁺`) of Algorithm 3**: under persistent excitation,
`qLearnRlsStep Q₁ R γ μ XData uData XNext H → qLearnExactStep T B₁ Q₁ R γ H` as `μ → 0⁺`. -/
theorem tendsto_qLearnRlsStep_nhdsWithin_zero {N : ℕ}
    {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ} {Q₁ : Matrix d d ℝ} {R : Matrix m m ℝ} {γ : ℝ}
    {XData : Fin N → d → ℝ} {uData : Fin N → m → ℝ} {XNext : Fin N → d → ℝ}
    {H : Matrix (d ⊕ m) (d ⊕ m) ℝ}
    (hQ₁ : Q₁.IsSymm) (hR : R.IsSymm) (hH : H.IsSymm) (hH₂₂ : IsUnit H.toBlocks₂₂)
    (hstep : ∀ t : Fin N, XNext t = T *ᵥ XData t + B₁ *ᵥ uData t)
    (hPE : IsPersistentlyExcitingSymm (fun t ↦ Sum.elim (XData t) (uData t))) :
    Tendsto (fun μ ↦ qLearnRlsStep Q₁ R γ μ XData uData XNext H)
      (𝓝[>] 0) (𝓝 (qLearnExactStep T B₁ Q₁ R γ H)) := by
  let Z : Fin N → d ⊕ m → ℝ := fun t ↦ Sum.elim (XData t) (uData t)
  let cVec : Fin N → ℝ := fun t ↦ qLearnTarget Q₁ R γ H (XData t) (uData t) (XNext t)
  set Hnext := qLearnExactStep T B₁ Q₁ R γ H
  let L := qLearnGramMat Z
  have hHnext_symm : Hnext.IsSymm :=
    isSymm_lqtKernelMat T B₁ γ hQ₁ hR (isSymm_kernelSchurComplement hH)
  have hrhs : qLearnRhsVec Z cVec = L *ᵥ Hnext.vec := by
    rw [qLearnRhsVec_def, qLearnGramMat_mulVec]
    exact Finset.sum_congr rfl fun t _ ↦ by
      dsimp only [cVec, Z]
      rw [hstep t, qLearnTarget_eq_kroneckerQuadVec_qLearnExactStep _ _ _ _ _ hH hH₂₂]
  obtain ⟨c_lb, hc_pos, hgram_lb⟩ := exists_pos_gram_lower_bound_of_isPersistentlyExcitingSymm hPE
  have hsymm_vec : ∀ v : (d ⊕ m) × (d ⊕ m) → ℝ,
      ((vecLinearEquiv ℝ (d ⊕ m) (d ⊕ m)).symm v).vec = v :=
    fun v ↦ by rw [← coe_vecLinearEquiv, LinearEquiv.apply_symm_apply]
  have hdiff_lim : Tendsto
      (fun μ ↦ qLearnRlsStep Q₁ R γ μ XData uData XNext H - Hnext) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_matrix_iff]; intro i j
    have hbound : ∀ μ : ℝ, 0 < μ →
        |((qLearnRlsStep Q₁ R γ μ XData uData XNext H - Hnext) i j)| ≤
          √(c_lb⁻¹ * ((Hnext.vec ⬝ᵥ Hnext.vec) / 2) * μ) := by
      intro μ hμ
      let E := qLearnRlsStep Q₁ R γ μ XData uData XNext H - Hnext
      have hE_symm : E.IsSymm :=
        (isSymm_qLearnRlsStep Q₁ R γ hμ XData uData XNext H).sub hHnext_symm
      let Lr := qLearnRegGramMat Z μ
      have hdet : IsUnit Lr.det := (isUnit_iff_isUnit_det _).mp (isUnit_qLearnRegGramMat Z hμ)
      have hE_vec : E.vec = Lr⁻¹ *ᵥ (L *ᵥ Hnext.vec) - Hnext.vec := by
        dsimp only [E]; rw [vec_sub, qLearnRlsStep_def, hsymm_vec, ← hrhs]
      have hLr_E : Lr *ᵥ E.vec = -(μ • Hnext.vec) := by
        rw [hE_vec, mulVec_sub, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
        dsimp only [Lr]; rw [qLearnRegGramMat_def, add_mulVec, smul_mulVec, one_mulVec]; abel
      have hdot1 : E.vec ⬝ᵥ (L *ᵥ E.vec) + μ * (E.vec ⬝ᵥ E.vec) =
          -(μ * (E.vec ⬝ᵥ Hnext.vec)) := by
        have hd := congrArg (E.vec ⬝ᵥ ·) hLr_E
        dsimp only [Lr] at hd
        rwa [qLearnRegGramMat_def, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec,
          dotProduct_smul, dotProduct_neg, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hd
      have hsq_sum : 0 ≤ E.vec ⬝ᵥ E.vec + 2 * (E.vec ⬝ᵥ Hnext.vec) + Hnext.vec ⬝ᵥ Hnext.vec := by
        have hnn : 0 ≤ (E.vec + Hnext.vec) ⬝ᵥ (E.vec + Hnext.vec) := by
          simpa only [star_trivial] using dotProduct_self_star_nonneg (E.vec + Hnext.vec)
        rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm Hnext.vec E.vec] at hnn
        linarith
      have he_nn : 0 ≤ E.vec ⬝ᵥ E.vec := by
        simpa only [star_trivial] using dotProduct_self_star_nonneg E.vec
      have hgram_ub : E.vec ⬝ᵥ (L *ᵥ E.vec) ≤ (μ / 2) * (Hnext.vec ⬝ᵥ Hnext.vec) := by nlinarith
      have hsq_le : (E i j) ^ 2 ≤ c_lb⁻¹ * ((Hnext.vec ⬝ᵥ Hnext.vec) / 2) * μ := by
        calc (E i j) ^ 2 = c_lb⁻¹ * (c_lb * (E i j) ^ 2) := by
              rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
          _ ≤ c_lb⁻¹ * ((μ / 2) * (Hnext.vec ⬝ᵥ Hnext.vec)) :=
              mul_le_mul_of_nonneg_left ((hgram_lb E hE_symm i j).trans hgram_ub)
                (inv_nonneg.mpr hc_pos.le)
          _ = c_lb⁻¹ * ((Hnext.vec ⬝ᵥ Hnext.vec) / 2) * μ := by ring
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq_le
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun μ hμ ↦ by
        simpa only [Real.norm_eq_abs] using hbound μ hμ)) ?_)
    have hcont : Continuous (fun μ : ℝ ↦ c_lb⁻¹ * ((Hnext.vec ⬝ᵥ Hnext.vec) / 2) * μ) := by fun_prop
    have hlin : Tendsto (fun μ : ℝ ↦ c_lb⁻¹ * ((Hnext.vec ⬝ᵥ Hnext.vec) / 2) * μ)
        (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hlin
  simpa using hdiff_lim.add (tendsto_const_nhds (x := Hnext))

/-- **Global convergence of Riccati value iteration from ANY positive-semidefinite `P₀`** under
stabilizability of `(A, B)` and detectability of `(A, C)`. -/
theorem tendsto_riccatiIter_of_posSemidef {p : Type*} [Fintype p]
    {A : Matrix d d ℝ} {B : Matrix d m ℝ} {C : Matrix p d ℝ} {R : Matrix m m ℝ}
    {P₀ Pstar : Matrix d d ℝ}
    (hR : R.PosDef) (hstab : IsStabilizable A B) (hdet : IsDetectable A C)
    (hP₀ : P₀.PosSemidef) (hPstar : IsStabilizingDARE A B (Cᵀ * C) R Pstar) :
    Tendsto (riccatiIter A B (Cᵀ * C) R P₀) atTop (𝓝 Pstar) := by
  set Q := Cᵀ * C
  have hQ : Q.PosSemidef := posSemidef_transpose_mul_self C
  obtain ⟨hPstar_psd, hdare, hAstar_stab⟩ := isStabilizingDARE_iff.mp hPstar
  set Kstar := lqrGain A B R Pstar with hKstar_def
  set Astar := A - B * Kstar with hAstar_def
  have hlower : ∀ k : ℕ, (riccatiIter A B Q R P₀ k - riccatiIter A B Q R 0 k).PosSemidef := by
    intro k; induction k with
    | zero => simpa using hP₀
    | succ k ih =>
      rw [riccatiIter_succ, riccatiIter_succ]
      exact posSemidef_riccatiStep_sub_riccatiStep A B hQ hR
        (posSemidef_riccatiIter A B hQ hR PosSemidef.zero k) ih
  have hupper : ∀ k : ℕ,
      ((Pstar + (Astarᵀ ^ k) * P₀ * (Astar ^ k)) - riccatiIter A B Q R P₀ k).PosSemidef := by
    intro k; induction k with
    | zero => simpa using hPstar_psd
    | succ k ih =>
      let Pk := riccatiIter A B Q R P₀ k
      have hPk : Pk.PosSemidef := posSemidef_riccatiIter A B hQ hR hP₀ k
      have hj_k := lqr_matrix_joseph_completion_of_squares A B hQ hR hPk Kstar
      rw [← hAstar_def] at hj_k
      have hj_star := riccatiStep_eq_joseph A B hQ hR hPstar_psd
      rw [hdare, ← hKstar_def, ← hAstar_def] at hj_star
      let Wk := (Kstar - lqrGain A B R Pk)ᵀ * lqrControlHessian B R Pk * (Kstar - lqrGain A B R Pk)
      have hWk : Wk.PosSemidef := posSemidef_transpose_mul_mul _
        (posDef_lqrControlHessian B hR hPk).posSemidef
      have hpow : (Astarᵀ ^ (k + 1)) * P₀ * (Astar ^ (k + 1)) =
          Astarᵀ * ((Astarᵀ ^ k) * P₀ * (Astar ^ k)) * Astar := by
        rw [pow_succ', pow_succ]; simp only [Matrix.mul_assoc]
      have hsub_mul : Astarᵀ * ((Pstar + (Astarᵀ ^ k) * P₀ * (Astar ^ k)) - Pk) * Astar =
          Astarᵀ * Pstar * Astar + Astarᵀ * ((Astarᵀ ^ k) * P₀ * (Astar ^ k)) * Astar -
            Astarᵀ * Pk * Astar := by
        rw [Matrix.mul_sub Astarᵀ _ Pk, Matrix.sub_mul, Matrix.mul_add Astarᵀ Pstar _,
          Matrix.add_mul]
      rw [show (Pstar + (Astarᵀ ^ (k + 1)) * P₀ * (Astar ^ (k + 1))) -
          riccatiIter A B Q R P₀ (k + 1) =
          Astarᵀ * ((Pstar + (Astarᵀ ^ k) * P₀ * (Astar ^ k)) - Pk) * Astar + Wk by
        rw [riccatiIter_succ, hpow, hsub_mul,
          show riccatiStep A B Q R Pk = Q + Kstarᵀ * R * Kstar + Astarᵀ * Pk * Astar - Wk from
            eq_sub_of_add_eq hj_k.symm]
        (conv_lhs => rw [hj_star]); abel]
      exact (posSemidef_transpose_mul_mul Astar ih).add hWk
  have hL_lim : Tendsto (riccatiIter A B Q R 0) atTop (𝓝 Pstar) :=
    (eq_of_isStabilizingDARE hQ hR (isStabilizingDARE_loewnerLim_riccatiIter hR hstab hdet)
      hPstar) ▸ tendsto_riccatiIter_zero hQ hR hstab
  have hpow_lim : Tendsto (fun k : ℕ ↦ (Astarᵀ ^ k) * P₀ * (Astar ^ k)) atTop (𝓝 0) := by
    have hApow : Tendsto (fun k : ℕ ↦ Astar ^ k) atTop (𝓝 0) := isSchurStable_iff.mp hAstar_stab
    have htr_cont : Continuous (Matrix.transpose : Matrix d d ℝ → Matrix d d ℝ) := by fun_prop
    have hAtpow : Tendsto (fun k : ℕ ↦ Astarᵀ ^ k) atTop (𝓝 0) := by
      simp_rw [← transpose_pow]
      simpa only [Function.comp_def, transpose_zero] using (htr_cont.tendsto 0).comp hApow
    have hmul : Continuous (fun pq : Matrix d d ℝ × Matrix d d ℝ ↦ pq.1 * P₀ * pq.2) :=
      (continuous_fst.matrix_mul continuous_const).matrix_mul continuous_snd
    simpa only [Function.comp_def, Matrix.zero_mul] using
      (hmul.tendsto (0, 0)).comp (hAtpow.prodMk_nhds hApow)
  exact tendsto_of_loewner_sandwich hlower hupper hL_lim
    (by simpa using tendsto_const_nhds.add hpow_lim)

section ExactIterConvergence
variable {p : Type*} [Fintype p] {T : Matrix d d ℝ} {B₁ : Matrix d m ℝ} {C₁ : Matrix p d ℝ}
  {R : Matrix m m ℝ} {γ : ℝ} {H₀ : Matrix (d ⊕ m) (d ⊕ m) ℝ} {Pstar : Matrix d d ℝ}

/-- **Global convergence of exact Q-learning kernel iterates `H^i → H*`** from any `H₀` with
`(kernelSchurComplement H₀).PosSemidef` (including `H₀ = 1`). -/
theorem tendsto_qLearnExactIter (hγ : 0 ≤ γ) (hR : R.PosDef)
    (hstab : IsStabilizable (√γ • T) (√γ • B₁)) (hdet : IsDetectable (√γ • T) C₁)
    (hH₀_psd : (kernelSchurComplement H₀).PosSemidef)
    (hPstar : IsDiscStabilizingARE T B₁ (C₁ᵀ * C₁) R γ Pstar) :
    Tendsto (qLearnExactIter T B₁ (C₁ᵀ * C₁) R γ H₀) atTop
      (𝓝 (lqtKernelMat T B₁ (C₁ᵀ * C₁) R γ Pstar)) := by
  have hP_lim := tendsto_riccatiIter_of_posSemidef hR hstab hdet hH₀_psd
    ((isDiscStabilizingARE_iff_isStabilizingDARE_sqrt T B₁ (C₁ᵀ * C₁) R hγ Pstar).mp hPstar)
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  simp_rw [qLearnExactIter_succ_eq_lqtKernelMat_riccatiIter T B₁ (C₁ᵀ * C₁) R hγ H₀]
  rw [tendsto_matrix_iff]; rintro (a | a) (b | b) <;>
    simp only [lqtKernelMat_def, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂]
  · exact (((((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).const_smul
      γ).const_add _).matrix_elem a b).tendsto Pstar |>.comp hP_lim
  · exact ((((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).const_smul
      γ).matrix_elem a b).tendsto Pstar |>.comp hP_lim
  · exact ((((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).const_smul
      γ).matrix_elem a b).tendsto Pstar |>.comp hP_lim
  · exact (((((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).const_smul
      γ).const_add _).matrix_elem a b).tendsto Pstar |>.comp hP_lim
/-- **Global convergence of learned greedy policy gains `K(H^i) → K*`** along `qLearnExactIter`. -/
theorem tendsto_kernelGain_qLearnExactIter (hγ : 0 ≤ γ) (hR : R.PosDef)
    (hstab : IsStabilizable (√γ • T) (√γ • B₁)) (hdet : IsDetectable (√γ • T) C₁)
    (hH₀_psd : (kernelSchurComplement H₀).PosSemidef)
    (hPstar : IsDiscStabilizingARE T B₁ (C₁ᵀ * C₁) R γ Pstar) :
    Tendsto (fun i ↦ kernelGain (qLearnExactIter T B₁ (C₁ᵀ * C₁) R γ H₀ i)) atTop
      (𝓝 (discLqtGain T B₁ R γ Pstar)) := by
  have hH_lim := tendsto_qLearnExactIter hγ hR hstab hdet hH₀_psd hPstar
  let Hstar := lqtKernelMat T B₁ (C₁ᵀ * C₁) R γ Pstar
  have hH₂₂_pos : Hstar.toBlocks₂₂.PosDef := by
    dsimp only [Hstar]; rw [toBlocks₂₂_lqtKernelMat]
    exact posDef_discControlHessian B₁ hγ hR (isDiscStabilizingARE_iff.mp hPstar).1
  have h22 : Continuous (fun H : Matrix (d ⊕ m) (d ⊕ m) ℝ ↦ H.toBlocks₂₂) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (Sum.inr j)).comp (continuous_apply (Sum.inr i))
  have h21 : Continuous (fun H : Matrix (d ⊕ m) (d ⊕ m) ℝ ↦ H.toBlocks₂₁) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      (continuous_apply (Sum.inl j)).comp (continuous_apply (Sum.inr i))
  have hgain_cont : ContinuousAt (fun H : Matrix (d ⊕ m) (d ⊕ m) ℝ ↦ kernelGain H) Hstar := by
    simp only [kernelGain_def]
    exact (continuous_fst.matrix_mul continuous_snd).continuousAt.comp
      ((h22.continuousAt.matrix_inv hH₂₂_pos.det_pos.ne').prodMk h21.continuousAt)
  rw [← kernelGain_lqtKernelMat T B₁ (C₁ᵀ * C₁) R γ Pstar]
  exact hgain_cont.tendsto.comp hH_lim
end ExactIterConvergence
end PersistentExcitationAndConvergence

section AugmentedConvergence
/-- **End-to-end augmented LQT Q-learning convergence from identity initialization `H^0 = 1`**
(matching `H^0 = I_{2n+m}`): for `0 ≤ γ < 1`, `R.PosDef`, stabilizable `(A, B)`, and detectable
`(A, C)`, exact Q-learning value iteration initialized at `H^0 = 1` converges to the unique
stabilizing ARE kernel `H*` and optimal tracking gain `K*`. -/
theorem lqtAug_qLearnExactIter_one_convergence {n m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : R.PosDef)
    (hstab : IsStabilizable A B) (hdet : IsDetectable A C) :
    let T := lqtAugSysMat A 1
    let B₁ := lqtAugInputMat B
    let Q₁ := lqtAugWeightMat (Cᵀ * C)
    let H₀ : Matrix ((n ⊕ n) ⊕ m) ((n ⊕ n) ⊕ m) ℝ := 1
    ∃! Pstar : Matrix (n ⊕ n) (n ⊕ n) ℝ,
      IsDiscStabilizingARE T B₁ Q₁ R γ Pstar ∧
        Tendsto (qLearnExactIter T B₁ Q₁ R γ H₀) atTop (𝓝 (lqtKernelMat T B₁ Q₁ R γ Pstar)) ∧
        Tendsto (fun i ↦ kernelGain (qLearnExactIter T B₁ Q₁ R γ H₀ i)) atTop
          (𝓝 (discLqtGain T B₁ R γ Pstar)) := by
  intro T B₁ Q₁ H₀
  obtain ⟨Pstar, hPstar, huniq⟩ :=
    existsUnique_isDiscStabilizingARE_lqtAug_constRef hγ0 hγ1 hR hstab hdet
  have hstab_aug : IsStabilizable (√γ • T) (√γ • B₁) :=
    isStabilizable_lqtAug_sqrt hstab hγ1.le (isSchurStable_sqrt_one_of_lt_one hγ1)
  have hdet_aug : IsDetectable (√γ • T) (C * lqtDiffMat n) :=
    isDetectable_lqtAug_sqrt hdet hγ1.le (isSchurStable_sqrt_one_of_lt_one hγ1)
  have hQ₁ : Q₁ = (C * lqtDiffMat n)ᵀ * (C * lqtDiffMat n) := lqtAugWeightMat_eq_transpose_mul rfl
  have hPstar' : IsDiscStabilizingARE T B₁ ((C * lqtDiffMat n)ᵀ * (C * lqtDiffMat n)) R γ Pstar :=
    hQ₁ ▸ hPstar
  have hH₀_psd : (kernelSchurComplement H₀).PosSemidef := by
    dsimp only [H₀]; rw [kernelSchurComplement_one]; exact PosDef.one.posSemidef
  refine ⟨Pstar, ⟨hPstar, ?_, ?_⟩, fun P ⟨hP, _, _⟩ ↦ huniq P hP⟩
  · rw [hQ₁]; exact tendsto_qLearnExactIter hγ0 hR hstab_aug hdet_aug hH₀_psd hPstar'
  · rw [hQ₁]; exact tendsto_kernelGain_qLearnExactIter hγ0 hR hstab_aug hdet_aug hH₀_psd hPstar'
end AugmentedConvergence
end Papers.arxiv_2307_07039
