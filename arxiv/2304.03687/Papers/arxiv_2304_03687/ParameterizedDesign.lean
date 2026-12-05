module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Umar B. Niazi, Karl H. Johansson,
   "Parameterization-Free Observer Design for Nonlinear Systems: Application to the State
   Estimation of Networked SIR Epidemics", arXiv:2304.03687 (v1),
   https://arxiv.org/abs/2304.03687. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03687.ObserverForm

import PaperLib.Analysis.Matrix.SchurLoewner
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Parameterization-Based Observer Design: Lipschitz and Quadratically Bounded Nonlinearities

This module formalizes Section 4 of Muhammad Umar B. Niazi and
Karl H. Johansson, *"Parameterization-Free Observer Design for Nonlinear Systems: Application to
the State Estimation of Networked SIR Epidemics"* (`arXiv:2304.03687v1`):

1. **Assumption 1 and Theorem 2**:
   - `IsLipschitzOnX` (`\label{eq:lipschitz}`, eq. 7), `IsLipschitzNonlinearity`, and the Jacobian
     norm bound (`\label{eq:lip_compute}`, eq. 8, `isLipschitzOnX_of_hasFDerivAt_le`).
   - Completion-of-squares cross-term inequality
     $2 \xi^\top P N G \tilde{f} \le \xi^\top P N G G^\top N^\top P \xi + \|\tilde{f}\|_2^2$
     (`two_mul_dotProduct_mulVec_le`).
   - Algebraic Riccati Inequality (ARI) matrix `ariLipschitzMatrix` (`\label{eq:ari_lip}`, eq. 9)
     and Theorem 2 (`tendsto_error_zero_of_ari_lipschitz_onX`,
     `tendsto_observer_error_zero_of_ari_lipschitz_onX`, `tendsto_error_zero_of_ari_lipschitz`,
     `tendsto_observer_error_zero_of_ari_lipschitz`): under Assumption 1 and the ARI
     \eqref{eq:ari_lip} with $P > 0$, the estimation error $\xi(t)$ satisfies a canonical
     `ODE.IsClassKL` bound and $\lim_{t \to \infty} \|\xi(t)\|_2 = 0$.
   - Exponential Lipschitz ARI `ariLipschitzExpMatrix` (`\label{eq:ari_lip_exp}`, eq. 10) and
     exponential decay (`exp_decay_error_of_ari_lipschitz_exp_onX`,
     `exp_decay_error_of_ari_lipschitz_exp`).
2. **Assumption 2 and Theorem 3**:
   - `IsQuadraticallyBoundedOnX` (`\label{eq:qb}`, eq. 11), `IsQuadraticallyBounded`, and diagonal
     quadratic-boundedness synthesis (`\label{eq:qb_compute}`, eq. 12,
     `isQuadraticallyBounded_diagonal_of_coord_sq_le` and the $C^1$ partial-derivative bound
     `isQuadraticallyBoundedOnX_diagonal_of_fderiv_sq_le`).
   - Quadratically bounded ARI matrix `ariQuadBoundedMatrix` (`\label{eq:ari_qb}`, eq. 13) and
     Theorem 3 (`tendsto_error_zero_of_ari_quadBounded_onX`,
     `tendsto_observer_error_zero_of_ari_quadBounded_onX`,
     `tendsto_error_zero_of_ari_quadBounded`, `tendsto_observer_error_zero_of_ari_quadBounded`).
3. **Schur complement LMI reformulations (Section 4, lines 258 and 288–292)**:
   - Sign-adapted Schur complement equivalences (`neg_fromBlocks_posSemidef_iff`,
     `neg_fromBlocks_posDef_iff`) delegating to canonical
     `PaperLib.Analysis.Matrix.SchurLoewner`.
   - Symmetric part $\mathrm{sym}(X) = X^\top + X$ (`symPart`), gain substitution $R = P L$,
     $S = P J$ ($L = P^{-1} R$, $J = P^{-1} S$), and equivalent LMI characterizations for
     \eqref{eq:ari_qb} (`ari_quadBounded_of_schur_lmi`, `exists_schur_lmi_iff_ari_quadBounded`,
     `exists_schur_lmi_RS_iff_ari_quadBounded`), \eqref{eq:ari_lip}
     (`exists_schur_lmi_iff_ari_lipschitz`), and \eqref{eq:ari_lip_exp}
     (`exists_schur_lmi_iff_ari_lipschitz_exp`).

## Main declarations

- `Papers.arxiv_2304_03687.IsLipschitzOnX`,
  `Papers.arxiv_2304_03687.IsLipschitzNonlinearity`,
  `Papers.arxiv_2304_03687.isLipschitzOnX_of_isLipschitzNonlinearity`,
  `Papers.arxiv_2304_03687.isLipschitzOnX_of_hasFDerivAt_le`,
  `Papers.arxiv_2304_03687.two_mul_dotProduct_mulVec_le`.
- `Papers.arxiv_2304_03687.ariLipschitzMatrix`,
  `Papers.arxiv_2304_03687.ariLipschitz_lyapunov_deriv_le`,
  `Papers.arxiv_2304_03687.tendsto_error_zero_of_ari_lipschitz_onX`,
  `Papers.arxiv_2304_03687.tendsto_observer_error_zero_of_ari_lipschitz_onX`,
  `Papers.arxiv_2304_03687.tendsto_error_zero_of_ari_lipschitz`,
  `Papers.arxiv_2304_03687.tendsto_observer_error_zero_of_ari_lipschitz`,
  `Papers.arxiv_2304_03687.ariLipschitzExpMatrix`,
  `Papers.arxiv_2304_03687.ariLipschitzExpMatrix_eq_add`,
  `Papers.arxiv_2304_03687.exp_decay_error_of_ari_lipschitz_exp_onX`,
  `Papers.arxiv_2304_03687.exp_decay_error_of_ari_lipschitz_exp`.
- `Papers.arxiv_2304_03687.IsQuadraticallyBoundedOnX`,
  `Papers.arxiv_2304_03687.IsQuadraticallyBounded`,
  `Papers.arxiv_2304_03687.isQuadraticallyBoundedOnX_of_isQuadraticallyBounded`,
  `Papers.arxiv_2304_03687.isQuadraticallyBounded_diagonal_of_coord_sq_le`,
  `Papers.arxiv_2304_03687.isQuadraticallyBoundedOnX_diagonal_of_fderiv_sq_le`,
  `Papers.arxiv_2304_03687.ariQuadBoundedMatrix`,
  `Papers.arxiv_2304_03687.ariQuadBounded_lyapunov_deriv_le`,
  `Papers.arxiv_2304_03687.tendsto_error_zero_of_ari_quadBounded_onX`,
  `Papers.arxiv_2304_03687.tendsto_observer_error_zero_of_ari_quadBounded_onX`,
  `Papers.arxiv_2304_03687.tendsto_error_zero_of_ari_quadBounded`,
  `Papers.arxiv_2304_03687.tendsto_observer_error_zero_of_ari_quadBounded`.
- `Papers.arxiv_2304_03687.neg_fromBlocks_posSemidef_iff`,
  `Papers.arxiv_2304_03687.neg_fromBlocks_posDef_iff`,
  `Papers.arxiv_2304_03687.symPart`, `Papers.arxiv_2304_03687.symPart_def`,
  `Papers.arxiv_2304_03687.symPart_sub_eq_observerMatrixM`,
  `Papers.arxiv_2304_03687.ari_quadBounded_of_schur_lmi`,
  `Papers.arxiv_2304_03687.exists_schur_lmi_iff_ari_quadBounded`,
  `Papers.arxiv_2304_03687.exists_schur_lmi_RS_iff_ari_quadBounded`,
  `Papers.arxiv_2304_03687.exists_schur_lmi_iff_ari_lipschitz`,
  `Papers.arxiv_2304_03687.exists_schur_lmi_iff_ari_lipschitz_exp`.

## Source correspondence

- `main_31Mar23.tex` (`arXiv:2304.03687v1`), Section 4:
  - Assumption 1.
  - Theorem 2 and exponential ARI
    (`\label{eq:ari_lip_exp}`, line 258).
  - Assumption 2.
  - Theorem 3 (`\label{eq:ari_qb}`, lines 275–285) and Schur complement LMI equivalences
    (lines 258 and 288–292).

## Formalization Notes

None (minor dimensional/notational typos in Section 4—$P \in \mathbb{R}^{n_x \times n_x}$,
$Q \in \mathbb{R}^{n_h \times n_h}$, transpose on $(\hat{x} - x)^\top H^\top Q H(\hat{x} - x)$,
indices $n_h, n_f$ in eq. (12), and $-I_{n_f}$ in the Schur LMI block on line 289—are normalized
in the formal types without requiring an `README.md#formalization-notes` entry).
-/

public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2304_03687

/-! ### 1. Assumption 1, Young Completion of Squares, and Theorem 2 (Lipschitz ARI) -/

section Helpers

private lemma transpose_eq_of_isHermitian {n : Type*} {P : Matrix n n ℝ} (hP : P.IsHermitian) :
    Pᵀ = P := by
  ext i j
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hP i) j

private lemma mulVec_dotProduct_mulVec {α β : Type*} [Fintype α] [Fintype β]
    (H : Matrix α β ℝ) (Q : Matrix α α ℝ) (x : β → ℝ) :
    (H *ᵥ x) ⬝ᵥ (Q *ᵥ (H *ᵥ x)) = x ⬝ᵥ ((Hᵀ * Q * H) *ᵥ x) := by
  calc
    (H *ᵥ x) ⬝ᵥ (Q *ᵥ (H *ᵥ x)) = (x ᵥ* Hᵀ) ⬝ᵥ (Q *ᵥ (H *ᵥ x)) := by
      rw [Matrix.vecMul_transpose]
    _ = x ⬝ᵥ (Hᵀ *ᵥ (Q *ᵥ (H *ᵥ x))) := (Matrix.dotProduct_mulVec x Hᵀ _).symm
    _ = x ⬝ᵥ ((Hᵀ * Q * H) *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma sq_sum_le_card_mul_sum_sq' {ι : Type*} (s : Finset ι) (a : ι → ℝ) :
    (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) a
  simpa using h

private lemma sq_intervalIntegral_le_intervalIntegral_sq {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) :
    (∫ s in (0 : ℝ)..1, g s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, (g s) ^ 2 := by
  set m : ℝ := ∫ s in (0 : ℝ)..1, g s
  have h1 : IntervalIntegrable g MeasureTheory.volume 0 1 :=
    hg.intervalIntegrable_of_Icc zero_le_one
  have h2 : IntervalIntegrable (fun s ↦ (g s) ^ 2) MeasureTheory.volume 0 1 :=
    (hg.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hsq : IntervalIntegrable (fun s ↦ (g s - m) ^ 2) MeasureTheory.volume 0 1 :=
    ((hg.sub continuousOn_const).pow 2).intervalIntegrable_of_Icc zero_le_one
  have hnonneg : 0 ≤ ∫ s in (0 : ℝ)..1, (g s - m) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun s _ ↦ sq_nonneg _
  have hexpand : (fun s ↦ (g s - m) ^ 2) = fun s ↦ (g s) ^ 2 - 2 * m * g s + m ^ 2 := by
    ext s; ring
  have hcm : IntervalIntegrable (fun s ↦ 2 * m * g s) MeasureTheory.volume 0 1 := h1.const_mul _
  have hconst : IntervalIntegrable (fun _ : ℝ ↦ m ^ 2) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  rw [hexpand, intervalIntegral.integral_add (h2.sub hcm) hconst,
    intervalIntegral.integral_sub h2 hcm, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const] at hnonneg
  simp only [sub_zero, one_smul] at hnonneg
  nlinarith

private lemma sum_intervalIntegral_eq {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i ∈ s, IntervalIntegrable (g i) MeasureTheory.volume 0 1) :
    ∑ i ∈ s, ∫ t in (0 : ℝ)..1, g i t = ∫ t in (0 : ℝ)..1, ∑ i ∈ s, g i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have ha_int : IntervalIntegrable (g a) MeasureTheory.volume 0 1 :=
      hg a (Finset.mem_insert_self a t)
    have ht_int : ∀ i ∈ t, IntervalIntegrable (g i) MeasureTheory.volume 0 1 :=
      fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hsum_int : IntervalIntegrable (fun x ↦ ∑ i ∈ t, g i x) MeasureTheory.volume 0 1 := by
      convert IntervalIntegrable.sum t ht_int using 1
      ext x
      simp
    rw [Finset.sum_insert ha, ih ht_int, ← intervalIntegral.integral_add ha_int hsum_int]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [Finset.sum_insert ha]

end Helpers

section LipschitzObserverDesign

variable {n_x n_y n_f n_h : Type*}

/-- **Assumption 1 on $\mathcal{X}$** (`\label{assum:lipschitz}`, eq. 7):
there exists $\ell \ge 0$ such that $\|f(H \hat{x}) - f(H x)\|_2 \le \ell \|H(\hat{x} - x)\|_2$
for all $x, \hat{x} \in \mathcal{X}$. -/
def IsLipschitzOnX [Fintype n_x] [Fintype n_f] [Fintype n_h] (H : Matrix n_h n_x ℝ)
    (f : (n_h → ℝ) → (n_f → ℝ)) (Xset : Set (n_x → ℝ)) (ℓ : ℝ) : Prop :=
  0 ≤ ℓ ∧ ∀ x xHat : n_x → ℝ, x ∈ Xset → xHat ∈ Xset →
    euclidNorm (f (H *ᵥ xHat) - f (H *ᵥ x)) ≤ ℓ * euclidNorm (H *ᵥ (xHat - x))

/-- Definitional unfolding of `IsLipschitzOnX`. -/
theorem isLipschitzOnX_iff [Fintype n_x] [Fintype n_f] [Fintype n_h] {H : Matrix n_h n_x ℝ}
    {f : (n_h → ℝ) → (n_f → ℝ)} {Xset : Set (n_x → ℝ)} {ℓ : ℝ} :
    IsLipschitzOnX H f Xset ℓ ↔
      0 ≤ ℓ ∧ ∀ x xHat : n_x → ℝ, x ∈ Xset → xHat ∈ Xset →
        euclidNorm (f (H *ᵥ xHat) - f (H *ᵥ x)) ≤ ℓ * euclidNorm (H *ᵥ (xHat - x)) := Iff.rfl

/-- Global Lipschitz continuity of the nonlinearity $f : \mathbb{R}^{n_h} \to \mathbb{R}^{n_f}$
with constant $\ell \ge 0$. -/
def IsLipschitzNonlinearity [Fintype n_f] [Fintype n_h]
    (f : (n_h → ℝ) → (n_f → ℝ)) (ℓ : ℝ) : Prop :=
  0 ≤ ℓ ∧ ∀ u v : n_h → ℝ, euclidNorm (f u - f v) ≤ ℓ * euclidNorm (u - v)

/-- Definitional unfolding of `IsLipschitzNonlinearity`. -/
theorem isLipschitzNonlinearity_iff [Fintype n_f] [Fintype n_h]
    {f : (n_h → ℝ) → (n_f → ℝ)} {ℓ : ℝ} :
    IsLipschitzNonlinearity f ℓ ↔
      0 ≤ ℓ ∧ ∀ u v : n_h → ℝ, euclidNorm (f u - f v) ≤ ℓ * euclidNorm (u - v) := Iff.rfl

/-- Global Lipschitz continuity of $f$ with constant $\ell$ implies `IsLipschitzOnX H f Xset ℓ` on
every state subset $\mathcal{X}$. -/
theorem isLipschitzOnX_of_isLipschitzNonlinearity [Fintype n_x] [Fintype n_f] [Fintype n_h]
    (H : Matrix n_h n_x ℝ) {f : (n_h → ℝ) → (n_f → ℝ)} {ℓ : ℝ}
    (hf : IsLipschitzNonlinearity f ℓ) (Xset : Set (n_x → ℝ)) :
    IsLipschitzOnX H f Xset ℓ := by
  refine ⟨hf.1, fun x xHat _ _ ↦ ?_⟩
  simpa [Matrix.mulVec_sub] using hf.2 (H *ᵥ xHat) (H *ᵥ x)

/-- **Lipschitz constant from bounded Jacobian norm (`\label{eq:lip_compute}`, eq. 8, line 237)**:
if $U = H(\mathcal{X})$ is convex in $\mathrm{EuclideanSpace}\ \mathbb{R}\ n_h$ and the Euclidean
map $u \mapsto f(u)$ has Fréchet derivative $Df(u)$ with operator norm $\|Df(u)\| \le \ell$ on $U$,
then `IsLipschitzOnX H f Xset ℓ` holds. -/
theorem isLipschitzOnX_of_hasFDerivAt_le [Fintype n_x] [Fintype n_f] [Fintype n_h]
    {H : Matrix n_h n_x ℝ} {f : (n_h → ℝ) → (n_f → ℝ)} {Xset : Set (n_x → ℝ)} {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ)
    (hconv : Convex ℝ ((fun w : n_x → ℝ ↦ (WithLp.toLp 2 (H *ᵥ w) : EuclideanSpace ℝ n_h)) ''
      Xset))
    {f' : EuclideanSpace ℝ n_h → EuclideanSpace ℝ n_h →L[ℝ] EuclideanSpace ℝ n_f}
    (hderiv : ∀ u ∈ (fun w : n_x → ℝ ↦ (WithLp.toLp 2 (H *ᵥ w) : EuclideanSpace ℝ n_h)) '' Xset,
      HasFDerivAt (fun v : EuclideanSpace ℝ n_h ↦ (WithLp.toLp 2 (f v.ofLp) : EuclideanSpace ℝ n_f))
        (f' u) u)
    (hbound : ∀ u ∈ (fun w : n_x → ℝ ↦ (WithLp.toLp 2 (H *ᵥ w) : EuclideanSpace ℝ n_h)) '' Xset,
      ‖f' u‖ ≤ ℓ) :
    IsLipschitzOnX H f Xset ℓ := by
  refine ⟨hℓ, fun x xHat hx hxHat ↦ ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (f := fun v : EuclideanSpace ℝ n_h ↦ (WithLp.toLp 2 (f v.ofLp) : EuclideanSpace ℝ n_f))
    (fun u hu ↦ (hderiv u hu).hasFDerivWithinAt) hbound hconv ⟨x, hx, rfl⟩ ⟨xHat, hxHat, rfl⟩
  simpa only [euclidNorm_def, Matrix.mulVec_sub, ← WithLp.toLp_sub] using h

/-- Under `IsLipschitzNonlinearity f ℓ`, the nonlinear increment
$\tilde{f}(\eta, H x) = f(\eta) - f(H x)$ at $\eta = H x + (H - K C)\xi$ satisfies
$\|\tilde{f}(\eta, H x)\|_2 \le \ell \|(H - K C)\xi\|_2$. -/
theorem euclidNorm_tildeF_le_of_isLipschitzNonlinearity [Fintype n_x] [Fintype n_y]
    [Fintype n_f] [Fintype n_h] (H : Matrix n_h n_x ℝ) (C : Matrix n_y n_x ℝ)
    (K : Matrix n_h n_y ℝ) {f : (n_h → ℝ) → (n_f → ℝ)} {ℓ : ℝ}
    (hf : IsLipschitzNonlinearity f ℓ) (x ξ : n_x → ℝ) :
    euclidNorm (tildeF f (H *ᵥ x + (H - K * C) *ᵥ ξ) (H *ᵥ x)) ≤
      ℓ * euclidNorm ((H - K * C) *ᵥ ξ) := by
  have h := hf.2 (H *ᵥ x + (H - K * C) *ᵥ ξ) (H *ᵥ x)
  simpa [tildeF_def, add_sub_cancel_left] using h

/-- Quadratic form bound $\|\tilde{f}(\eta, H x)\|_2^2 \le \xi^\top (\ell^2 (H - K C)^\top
(H - K C)) \xi$ under `IsLipschitzNonlinearity f ℓ`. -/
theorem euclidNorm_tildeF_sq_le_of_isLipschitzNonlinearity [Fintype n_x] [Fintype n_y]
    [Fintype n_f] [Fintype n_h] (H : Matrix n_h n_x ℝ) (C : Matrix n_y n_x ℝ)
    (K : Matrix n_h n_y ℝ) {f : (n_h → ℝ) → (n_f → ℝ)} {ℓ : ℝ}
    (hf : IsLipschitzNonlinearity f ℓ) (x ξ : n_x → ℝ) :
    (euclidNorm (tildeF f (H *ᵥ x + (H - K * C) *ᵥ ξ) (H *ᵥ x))) ^ 2 ≤
      ξ ⬝ᵥ ((ℓ ^ 2 • ((H - K * C)ᵀ * (H - K * C))) *ᵥ ξ) := by
  have hle := euclidNorm_tildeF_le_of_isLipschitzNonlinearity H C K hf x ξ
  have hsq : (euclidNorm (tildeF f (H *ᵥ x + (H - K * C) *ᵥ ξ) (H *ᵥ x))) ^ 2 ≤
      (ℓ * euclidNorm ((H - K * C) *ᵥ ξ)) ^ 2 :=
    pow_le_pow_left₀ (euclidNorm_nonneg _) hle 2
  rw [mul_pow, euclidNorm_mulVec_sq] at hsq
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact hsq

/-- **Young completion-of-squares inequality for the observer cross term**: for any symmetric
matrix $P \in \mathbb{R}^{n_x \times n_x}$, matrices $N \in \mathbb{R}^{n_x \times n_x}$ and
$G \in \mathbb{R}^{n_x \times n_f}$, state error $\xi \in \mathbb{R}^{n_x}$, and nonlinearity
increment $\tilde{f} \in \mathbb{R}^{n_f}$,
$$2 \xi^\top P N G \tilde{f} \le \xi^\top (P N G G^\top N^\top P) \xi + \|\tilde{f}\|_2^2.$$ -/
theorem two_mul_dotProduct_mulVec_le [Fintype n_x] [Fintype n_f]
    {P N : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    (hP : P.IsHermitian) (ξ : n_x → ℝ) (fTilde : n_f → ℝ) :
    2 * (ξ ⬝ᵥ ((P * N * G) *ᵥ fTilde)) ≤
      ξ ⬝ᵥ ((P * N * G * Gᵀ * Nᵀ * P) *ᵥ ξ) + (euclidNorm fTilde) ^ 2 := by
  have hPt : Pᵀ = P := transpose_eq_of_isHermitian hP
  let u : n_f → ℝ := (Gᵀ * Nᵀ * P) *ᵥ ξ
  have hPNGt : (P * N * G)ᵀ = Gᵀ * Nᵀ * P := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hPt, Matrix.mul_assoc]
  have hu_sq : u ⬝ᵥ u = ξ ⬝ᵥ ((P * N * G * Gᵀ * Nᵀ * P) *ᵥ ξ) := by
    calc
      u ⬝ᵥ u = ((P * N * G)ᵀ *ᵥ ξ) ⬝ᵥ ((Gᵀ * Nᵀ * P) *ᵥ ξ) := by rw [hPNGt]
      _ = (ξ ᵥ* (P * N * G)) ⬝ᵥ ((Gᵀ * Nᵀ * P) *ᵥ ξ) := by rw [Matrix.mulVec_transpose]
      _ = ξ ⬝ᵥ ((P * N * G) *ᵥ ((Gᵀ * Nᵀ * P) *ᵥ ξ)) :=
        (Matrix.dotProduct_mulVec ξ (P * N * G) _).symm
      _ = ξ ⬝ᵥ ((P * N * G * Gᵀ * Nᵀ * P) *ᵥ ξ) := by
        rw [Matrix.mulVec_mulVec]
        simp only [Matrix.mul_assoc]
  have hcross : ξ ⬝ᵥ ((P * N * G) *ᵥ fTilde) = u ⬝ᵥ fTilde := by
    calc
      ξ ⬝ᵥ ((P * N * G) *ᵥ fTilde) = (ξ ᵥ* (P * N * G)) ⬝ᵥ fTilde :=
        Matrix.dotProduct_mulVec ξ (P * N * G) fTilde
      _ = ((P * N * G)ᵀ *ᵥ ξ) ⬝ᵥ fTilde := by rw [Matrix.mulVec_transpose]
      _ = u ⬝ᵥ fTilde := by rw [hPNGt]
  have hnonneg : 0 ≤ (u - fTilde) ⬝ᵥ (u - fTilde) := by
    rw [← euclidNorm_sq]
    exact sq_nonneg _
  have hexpand : (u - fTilde) ⬝ᵥ (u - fTilde) =
      u ⬝ᵥ u - 2 * (u ⬝ᵥ fTilde) + fTilde ⬝ᵥ fTilde := by
    rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_comm fTilde u]
    ring
  rw [euclidNorm_sq, ← hu_sq, hcross]
  linarith

/-- Algebraic Riccati Inequality (ARI) matrix for Lipschitz nonlinearities (`\label{eq:ari_lip}`,
eq. 9):
$$M^\top P + P M + P N G G^\top N^\top P + \ell^2 (H - K C)^\top (H - K C).$$ -/
def ariLipschitzMatrix [Fintype n_x] [DecidableEq n_x] [Fintype n_y] [Fintype n_f]
    [Fintype n_h] (A : Matrix n_x n_x ℝ) (G : Matrix n_x n_f ℝ) (H : Matrix n_h n_x ℝ)
    (C : Matrix n_y n_x ℝ) (J : Matrix n_x n_y ℝ) (K : Matrix n_h n_y ℝ)
    (L : Matrix n_x n_y ℝ) (P : Matrix n_x n_x ℝ) (ℓ : ℝ) : Matrix n_x n_x ℝ :=
  let M := observerMatrixM A C J L
  let N := observerMatrixN C L
  Mᵀ * P + P * M + P * N * G * Gᵀ * Nᵀ * P + ℓ ^ 2 • ((H - K * C)ᵀ * (H - K * C))

/-- Definitional unfolding of `ariLipschitzMatrix`. -/
theorem ariLipschitzMatrix_def [Fintype n_x] [DecidableEq n_x] [Fintype n_y] [Fintype n_f]
    [Fintype n_h] (A : Matrix n_x n_x ℝ) (G : Matrix n_x n_f ℝ)
    (H : Matrix n_h n_x ℝ) (C : Matrix n_y n_x ℝ) (J : Matrix n_x n_y ℝ)
    (K : Matrix n_h n_y ℝ) (L : Matrix n_x n_y ℝ) (P : Matrix n_x n_x ℝ) (ℓ : ℝ) :
    ariLipschitzMatrix A G H C J K L P ℓ =
      (observerMatrixM A C J L)ᵀ * P + P * observerMatrixM A C J L +
        P * observerMatrixN C L * G * Gᵀ * (observerMatrixN C L)ᵀ * P +
        ℓ ^ 2 • ((H - K * C)ᵀ * (H - K * C)) := by rfl

/-- Pointwise quadratic Lyapunov derivative bound under `IsLipschitzOnX` whenever
$x \in \mathcal{X}$ and $\eta = H x + (H - K C)\xi \in H(\mathcal{X})$. -/
theorem ariLipschitz_lyapunov_deriv_le_onX [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    [Fintype n_f] [Fintype n_h] {A : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ}
    {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ} {P : Matrix n_x n_x ℝ}
    {f : (n_h → ℝ) → (n_f → ℝ)} {Xset : Set (n_x → ℝ)} {ℓ : ℝ} (hP : P.IsHermitian)
    (hf : IsLipschitzOnX H f Xset ℓ) {x ξ : n_x → ℝ} (hx : x ∈ Xset)
    (hη : H *ᵥ x + (H - K * C) *ᵥ ξ ∈ (fun w ↦ H *ᵥ w) '' Xset) :
    ξ ⬝ᵥ (((observerMatrixM A C J L)ᵀ * P + P * observerMatrixM A C J L) *ᵥ ξ) +
      2 * (ξ ⬝ᵥ ((P * observerMatrixN C L * G) *ᵥ
        tildeF f (H *ᵥ x + (H - K * C) *ᵥ ξ) (H *ᵥ x))) ≤
      ξ ⬝ᵥ (ariLipschitzMatrix A G H C J K L P ℓ *ᵥ ξ) := by
  obtain ⟨w, hw, hwη⟩ := hη
  dsimp only at hwη
  have hyoung := two_mul_dotProduct_mulVec_le (N := observerMatrixN C L) (G := G) hP ξ
    (tildeF f (H *ᵥ x + (H - K * C) *ᵥ ξ) (H *ᵥ x))
  have hle : euclidNorm (tildeF f (H *ᵥ x + (H - K * C) *ᵥ ξ) (H *ᵥ x)) ≤
      ℓ * euclidNorm ((H - K * C) *ᵥ ξ) := by
    have hdiff : H *ᵥ (w - x) = (H - K * C) *ᵥ ξ := by
      rw [Matrix.mulVec_sub, hwη, add_sub_cancel_left]
    rw [tildeF_def, ← hwη, ← hdiff]
    exact hf.2 x w hx hw
  have hsq : (euclidNorm (tildeF f (H *ᵥ x + (H - K * C) *ᵥ ξ) (H *ᵥ x))) ^ 2 ≤
      ξ ⬝ᵥ ((ℓ ^ 2 • ((H - K * C)ᵀ * (H - K * C))) *ᵥ ξ) := by
    have h2 := pow_le_pow_left₀ (euclidNorm_nonneg _) hle 2
    rw [mul_pow, euclidNorm_mulVec_sq] at h2
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact h2
  have hrhs : ξ ⬝ᵥ (ariLipschitzMatrix A G H C J K L P ℓ *ᵥ ξ) =
      ξ ⬝ᵥ (((observerMatrixM A C J L)ᵀ * P + P * observerMatrixM A C J L) *ᵥ ξ) +
        ξ ⬝ᵥ ((P * observerMatrixN C L * G * Gᵀ * (observerMatrixN C L)ᵀ * P) *ᵥ ξ) +
        ξ ⬝ᵥ ((ℓ ^ 2 • ((H - K * C)ᵀ * (H - K * C))) *ᵥ ξ) := by
    rw [ariLipschitzMatrix_def, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add,
      dotProduct_add]
  rw [hrhs]
  linarith

/-- Pointwise quadratic Lyapunov derivative bound under global `IsLipschitzNonlinearity f ℓ`. -/
theorem ariLipschitz_lyapunov_deriv_le [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    [Fintype n_f] [Fintype n_h] {A : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ}
    {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ} {P : Matrix n_x n_x ℝ}
    {f : (n_h → ℝ) → (n_f → ℝ)} {ℓ : ℝ} (hP : P.IsHermitian)
    (hf : IsLipschitzNonlinearity f ℓ) (x ξ : n_x → ℝ) :
    ξ ⬝ᵥ (((observerMatrixM A C J L)ᵀ * P + P * observerMatrixM A C J L) *ᵥ ξ) +
      2 * (ξ ⬝ᵥ ((P * observerMatrixN C L * G) *ᵥ
        tildeF f (H *ᵥ x + (H - K * C) *ᵥ ξ) (H *ᵥ x))) ≤
      ξ ⬝ᵥ (ariLipschitzMatrix A G H C J K L P ℓ *ᵥ ξ) := by
  have hyoung := two_mul_dotProduct_mulVec_le (N := observerMatrixN C L) (G := G) hP ξ
    (tildeF f (H *ᵥ x + (H - K * C) *ᵥ ξ) (H *ᵥ x))
  have hlip := euclidNorm_tildeF_sq_le_of_isLipschitzNonlinearity H C K hf x ξ
  have hrhs : ξ ⬝ᵥ (ariLipschitzMatrix A G H C J K L P ℓ *ᵥ ξ) =
      ξ ⬝ᵥ (((observerMatrixM A C J L)ᵀ * P + P * observerMatrixM A C J L) *ᵥ ξ) +
        ξ ⬝ᵥ ((P * observerMatrixN C L * G * Gᵀ * (observerMatrixN C L)ᵀ * P) *ᵥ ξ) +
        ξ ⬝ᵥ ((ℓ ^ 2 • ((H - K * C)ᵀ * (H - K * C))) *ᵥ ξ) := by
    rw [ariLipschitzMatrix_def, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add,
      dotProduct_add]
  rw [hrhs]
  linarith

private lemma tendsto_error_zero_of_ari_posDef_on [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    [Fintype n_f] {A : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ}
    {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ} {P S : Matrix n_x n_x ℝ}
    {f : (n_h → ℝ) → (n_f → ℝ)} (hP : P.PosDef) (hS : (-S).PosDef)
    {x ξ : ℝ → n_x → ℝ} (hξ : IsErrorTrajectory A G H C J K L f x ξ)
    (hbound : ∀ t ≥ 0,
      ξ t ⬝ᵥ (((observerMatrixM A C J L)ᵀ * P + P * observerMatrixM A C J L) *ᵥ ξ t) +
        2 * (ξ t ⬝ᵥ ((P * observerMatrixN C L * G) *ᵥ
          tildeF f (H *ᵥ x t + (H - K * C) *ᵥ ξ t) (H *ᵥ x t))) ≤
        ξ t ⬝ᵥ (S *ᵥ ξ t)) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      (∀ t ≥ 0, euclidNorm (ξ t) ≤ β (euclidNorm (ξ 0)) t) ∧
      Tendsto (fun t ↦ euclidNorm (ξ t)) atTop (𝓝 0) := by
  obtain ⟨γ₁, γ₂, hγ₁, hγ₁₂, hPbounds⟩ := exists_rayleigh_bounds_of_posDef hP
  obtain ⟨γ₃, _, hγ₃, _, hSbounds⟩ := exists_rayleigh_bounds_of_posDef hS
  refine lyapunov_asymptotic_stability (V := quadLyapunov P) hγ₁ hγ₁₂ hγ₃
    (fun v ↦ by simpa only [quadLyapunov_def] using hPbounds v)
    (fun t ht ↦ hasDerivWithinAt_quadLyapunov_error hP.isHermitian
      (isErrorTrajectory_iff.mp hξ t ht)) (fun t ht ↦ ?_)
  have h1 := hbound t ht
  have h2 := (hSbounds (ξ t)).1
  rw [Matrix.neg_mulVec, dotProduct_neg] at h2
  linarith

/-- **Theorem 2 (`\label{thm:lip}`, on $\mathcal{X}$, error-trajectory form)**:
under Assumption 1 (`IsLipschitzOnX H f Xset ℓ`) and the ARI \eqref{eq:ari_lip} with $P > 0$,
every error trajectory $\xi(t)$ along which $x(t) \in \mathcal{X}$ and
$\eta(t) = H x(t) + (H - K C)\xi(t) \in H(\mathcal{X})$ satisfies a canonical `ODE.IsClassKL`
bound and $\lim_{t \to \infty} \|\xi(t)\|_2 = 0$. -/
theorem tendsto_error_zero_of_ari_lipschitz_onX [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    [Fintype n_f] [Fintype n_h] {A : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ}
    {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ} {P : Matrix n_x n_x ℝ}
    {f : (n_h → ℝ) → (n_f → ℝ)} {Xset : Set (n_x → ℝ)} {ℓ : ℝ}
    (hf : IsLipschitzOnX H f Xset ℓ) (hP : P.PosDef)
    (hARI : (-ariLipschitzMatrix A G H C J K L P ℓ).PosDef)
    {x ξ : ℝ → n_x → ℝ} (hξ : IsErrorTrajectory A G H C J K L f x ξ)
    (hxX : ∀ t ≥ 0, x t ∈ Xset)
    (hηX : ∀ t ≥ 0, H *ᵥ x t + (H - K * C) *ᵥ ξ t ∈ (fun w ↦ H *ᵥ w) '' Xset) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      (∀ t ≥ 0, euclidNorm (ξ t) ≤ β (euclidNorm (ξ 0)) t) ∧
      Tendsto (fun t ↦ euclidNorm (ξ t)) atTop (𝓝 0) :=
  tendsto_error_zero_of_ari_posDef_on hP hARI hξ fun t ht ↦
    ariLipschitz_lyapunov_deriv_le_onX hP.isHermitian hf (hxX t ht) (hηX t ht)

/-- **Theorem 2 (`\label{thm:lip}`, on $\mathcal{X}$, coupled system-and-observer form)**:
under Assumption 1 (`IsLipschitzOnX H f Xset ℓ`) and the ARI \eqref{eq:ari_lip} with $P > 0$,
for any system trajectory $(x, y)$ and observer trajectory $(z, \hat{x})$ on $[0, \infty)$ with
$x(t) \in \mathcal{X}$ and $\eta(t) \in H(\mathcal{X})$, $\lim_{t \to \infty} \|\hat{x}(t) -
x(t)\|_2 = 0$. -/
theorem tendsto_observer_error_zero_of_ari_lipschitz_onX [Fintype n_x] [DecidableEq n_x]
    [Fintype n_y] [Fintype n_f] [Fintype n_h] {A : Matrix n_x n_x ℝ}
    {G : Matrix n_x n_f ℝ} {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ}
    {J : Matrix n_x n_y ℝ} {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ}
    {P : Matrix n_x n_x ℝ} {f : (n_h → ℝ) → (n_f → ℝ)} {Xset : Set (n_x → ℝ)} {ℓ : ℝ}
    (hf : IsLipschitzOnX H f Xset ℓ) (hP : P.PosDef)
    (hARI : (-ariLipschitzMatrix A G H C J K L P ℓ).PosDef)
    {x z xHat : ℝ → n_x → ℝ} {y : ℝ → n_y → ℝ}
    (hsys : IsSystemTrajectory A G H C f x y)
    (hobs : IsObserverTrajectory A G H C J K L f y z xHat)
    (hxX : ∀ t ≥ 0, x t ∈ Xset)
    (hηX : ∀ t ≥ 0, observerEta H C K (xHat t) (y t) ∈ (fun w ↦ H *ᵥ w) '' Xset) :
    Tendsto (fun t ↦ euclidNorm (estimationError (xHat t) (x t))) atTop (𝓝 0) := by
  have hη' : ∀ t ≥ 0,
      H *ᵥ x t + (H - K * C) *ᵥ estimationError (xHat t) (x t) ∈ (fun w ↦ H *ᵥ w) '' Xset := by
    intro t ht
    have heta : H *ᵥ x t + (H - K * C) *ᵥ estimationError (xHat t) (x t) =
        observerEta H C K (xHat t) (y t) := by
      rw [(isSystemTrajectory_iff.mp hsys t ht).2, systemOutput_def,
        ← observerEta_sub_mulVec H C K (xHat t) (x t), add_sub_cancel]
    rw [heta]
    exact hηX t ht
  obtain ⟨_, _, _, hlim⟩ := tendsto_error_zero_of_ari_lipschitz_onX hf hP hARI
    (isErrorTrajectory_of_system_and_observer hsys hobs) hxX hη'
  exact hlim

/-- **Theorem 2 (`\label{thm:lip}`, global error-trajectory form)**:
under global Assumption 1 (`IsLipschitzNonlinearity f ℓ`), if $P > 0$ and $(J, K, L)$ satisfy
the ARI \eqref{eq:ari_lip}, then every error trajectory $\xi(t)$ of \eqref{eq:error} satisfies
an `ODE.IsClassKL` bound and $\lim_{t \to \infty} \|\xi(t)\|_2 = 0$. -/
theorem tendsto_error_zero_of_ari_lipschitz [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    [Fintype n_f] [Fintype n_h] {A : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ}
    {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ} {P : Matrix n_x n_x ℝ}
    {f : (n_h → ℝ) → (n_f → ℝ)} {ℓ : ℝ}
    (hf : IsLipschitzNonlinearity f ℓ) (hP : P.PosDef)
    (hARI : (-ariLipschitzMatrix A G H C J K L P ℓ).PosDef)
    {x ξ : ℝ → n_x → ℝ} (hξ : IsErrorTrajectory A G H C J K L f x ξ) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      (∀ t ≥ 0, euclidNorm (ξ t) ≤ β (euclidNorm (ξ 0)) t) ∧
      Tendsto (fun t ↦ euclidNorm (ξ t)) atTop (𝓝 0) :=
  tendsto_error_zero_of_ari_posDef_on hP hARI hξ fun t _ ↦
    ariLipschitz_lyapunov_deriv_le hP.isHermitian hf (x t) (ξ t)

/-- **Theorem 2 (`\label{thm:lip}`, global coupled system-and-observer form)**:
under global Assumption 1 and the ARI \eqref{eq:ari_lip} with $P > 0$, any system trajectory
$(x, y)$ of \eqref{eq:sys} and observer trajectory $(z, \hat{x})$ of \eqref{eq:obs} on
$[0, \infty)$ satisfy $\lim_{t \to \infty} \|\hat{x}(t) - x(t)\|_2 = 0$. -/
theorem tendsto_observer_error_zero_of_ari_lipschitz [Fintype n_x] [DecidableEq n_x]
    [Fintype n_y] [Fintype n_f] [Fintype n_h] {A : Matrix n_x n_x ℝ}
    {G : Matrix n_x n_f ℝ} {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ}
    {J : Matrix n_x n_y ℝ} {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ}
    {P : Matrix n_x n_x ℝ} {f : (n_h → ℝ) → (n_f → ℝ)} {ℓ : ℝ}
    (hf : IsLipschitzNonlinearity f ℓ) (hP : P.PosDef)
    (hARI : (-ariLipschitzMatrix A G H C J K L P ℓ).PosDef)
    {x z xHat : ℝ → n_x → ℝ} {y : ℝ → n_y → ℝ}
    (hsys : IsSystemTrajectory A G H C f x y)
    (hobs : IsObserverTrajectory A G H C J K L f y z xHat) :
    Tendsto (fun t ↦ euclidNorm (estimationError (xHat t) (x t))) atTop (𝓝 0) :=
  (tendsto_error_zero_of_ari_lipschitz hf hP hARI
    (isErrorTrajectory_of_system_and_observer hsys hobs)).choose_spec.2.2

/-- Exponential Algebraic Riccati Inequality matrix for Lipschitz nonlinearities
(`\label{eq:ari_lip_exp}`, eq. 10):
$$(M + \alpha I_{n_x})^\top P + P (M + \alpha I_{n_x}) + P N G G^\top N^\top P +
\ell^2 (H - K C)^\top (H - K C).$$ -/
def ariLipschitzExpMatrix [Fintype n_x] [DecidableEq n_x] [Fintype n_y] [Fintype n_f]
    [Fintype n_h] (A : Matrix n_x n_x ℝ) (G : Matrix n_x n_f ℝ)
    (H : Matrix n_h n_x ℝ) (C : Matrix n_y n_x ℝ) (J : Matrix n_x n_y ℝ)
    (K : Matrix n_h n_y ℝ) (L : Matrix n_x n_y ℝ) (P : Matrix n_x n_x ℝ)
    (ℓ α : ℝ) : Matrix n_x n_x ℝ :=
  let M := observerMatrixM A C J L
  let N := observerMatrixN C L
  (M + α • (1 : Matrix n_x n_x ℝ))ᵀ * P + P * (M + α • (1 : Matrix n_x n_x ℝ)) +
    P * N * G * Gᵀ * Nᵀ * P + ℓ ^ 2 • ((H - K * C)ᵀ * (H - K * C))

/-- Definitional unfolding of `ariLipschitzExpMatrix`. -/
theorem ariLipschitzExpMatrix_def [Fintype n_x] [DecidableEq n_x] [Fintype n_y] [Fintype n_f]
    [Fintype n_h] (A : Matrix n_x n_x ℝ) (G : Matrix n_x n_f ℝ)
    (H : Matrix n_h n_x ℝ) (C : Matrix n_y n_x ℝ) (J : Matrix n_x n_y ℝ)
    (K : Matrix n_h n_y ℝ) (L : Matrix n_x n_y ℝ) (P : Matrix n_x n_x ℝ) (ℓ α : ℝ) :
    ariLipschitzExpMatrix A G H C J K L P ℓ α =
      (observerMatrixM A C J L + α • (1 : Matrix n_x n_x ℝ))ᵀ * P +
        P * (observerMatrixM A C J L + α • (1 : Matrix n_x n_x ℝ)) +
        P * observerMatrixN C L * G * Gᵀ * (observerMatrixN C L)ᵀ * P +
        ℓ ^ 2 • ((H - K * C)ᵀ * (H - K * C)) := by rfl

/-- Decomposition of `ariLipschitzExpMatrix` into `ariLipschitzMatrix` plus $(2 \alpha) P$. -/
theorem ariLipschitzExpMatrix_eq_add [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    [Fintype n_f] [Fintype n_h] (A : Matrix n_x n_x ℝ) (G : Matrix n_x n_f ℝ)
    (H : Matrix n_h n_x ℝ) (C : Matrix n_y n_x ℝ) (J : Matrix n_x n_y ℝ)
    (K : Matrix n_h n_y ℝ) (L : Matrix n_x n_y ℝ) (P : Matrix n_x n_x ℝ) (ℓ α : ℝ) :
    ariLipschitzExpMatrix A G H C J K L P ℓ α =
      ariLipschitzMatrix A G H C J K L P ℓ + (2 * α) • P := by
  rw [ariLipschitzExpMatrix_def, ariLipschitzMatrix_def, Matrix.transpose_add,
    Matrix.transpose_smul, Matrix.transpose_one, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, two_mul, add_smul]
  abel

/-- **Exponential convergence under the exponential Lipschitz ARI on $\mathcal{X}$**
(`\label{eq:ari_lip_exp}`, eq. 10, lines 252–258). -/
theorem exp_decay_error_of_ari_lipschitz_exp_onX [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    [Fintype n_f] [Fintype n_h] {A : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ}
    {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ} {P : Matrix n_x n_x ℝ}
    {f : (n_h → ℝ) → (n_f → ℝ)} {Xset : Set (n_x → ℝ)} {ℓ α : ℝ}
    (hf : IsLipschitzOnX H f Xset ℓ) (hP : P.PosDef) (hα : 0 < α)
    (hARI : (-ariLipschitzExpMatrix A G H C J K L P ℓ α).PosDef)
    {x ξ : ℝ → n_x → ℝ} (hξ : IsErrorTrajectory A G H C J K L f x ξ)
    (hxX : ∀ t ≥ 0, x t ∈ Xset)
    (hηX : ∀ t ≥ 0, H *ᵥ x t + (H - K * C) *ᵥ ξ t ∈ (fun w ↦ H *ᵥ w) '' Xset) :
    ∃ c > 0, (∀ t ≥ 0, euclidNorm (ξ t) ≤ c * euclidNorm (ξ 0) * Real.exp (-α * t)) ∧
      Tendsto (fun t ↦ euclidNorm (ξ t)) atTop (𝓝 0) := by
  obtain ⟨γ₁, γ₂, hγ₁, hγ₁₂, hPbounds⟩ := exists_rayleigh_bounds_of_posDef hP
  have hdec : ∀ t ≥ 0,
      ξ t ⬝ᵥ (((observerMatrixM A C J L)ᵀ * P + P * observerMatrixM A C J L) *ᵥ ξ t) +
        2 * (ξ t ⬝ᵥ ((P * observerMatrixN C L * G) *ᵥ
          tildeF f (H *ᵥ x t + (H - K * C) *ᵥ ξ t) (H *ᵥ x t))) ≤
      -(2 * α) * quadLyapunov P (ξ t) := by
    intro t ht
    have h1 := ariLipschitz_lyapunov_deriv_le_onX (A := A) (G := G) (H := H) (C := C)
      (J := J) (K := K) (L := L) hP.isHermitian hf (hxX t ht) (hηX t ht)
    have hpsd : 0 ≤ ξ t ⬝ᵥ ((-ariLipschitzExpMatrix A G H C J K L P ℓ α) *ᵥ ξ t) := by
      simpa [star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hARI.posSemidef).2 (ξ t)
    rw [Matrix.neg_mulVec, dotProduct_neg, ariLipschitzExpMatrix_eq_add, Matrix.add_mulVec,
      dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hpsd
    rw [quadLyapunov_def]
    linarith
  have hexp := lyapunov_exponential_stability (V := quadLyapunov P) hγ₁ hγ₁₂
    (by positivity : 0 < 2 * α)
    (fun v ↦ by simpa only [quadLyapunov_def] using hPbounds v)
    (fun t ht ↦ hasDerivWithinAt_quadLyapunov_error hP.isHermitian
      (isErrorTrajectory_iff.mp hξ t ht)) hdec
  refine ⟨Real.sqrt (γ₂ / γ₁), Real.sqrt_pos.mpr (div_pos (hγ₁.trans hγ₁₂) hγ₁),
    fun t ht ↦ ?_, hexp.2.2⟩
  have h2 := hexp.2.1 t ht
  have hdiv : (2 * α) / 2 = α := by ring
  rwa [hdiv] at h2

/-- **Global exponential convergence under the exponential Lipschitz ARI**
(`\label{eq:ari_lip_exp}`, eq. 10, lines 252–258). -/
theorem exp_decay_error_of_ari_lipschitz_exp [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    [Fintype n_f] [Fintype n_h] {A : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ}
    {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ} {P : Matrix n_x n_x ℝ}
    {f : (n_h → ℝ) → (n_f → ℝ)} {ℓ α : ℝ}
    (hf : IsLipschitzNonlinearity f ℓ) (hP : P.PosDef) (hα : 0 < α)
    (hARI : (-ariLipschitzExpMatrix A G H C J K L P ℓ α).PosDef)
    {x ξ : ℝ → n_x → ℝ} (hξ : IsErrorTrajectory A G H C J K L f x ξ) :
    ∃ c > 0, (∀ t ≥ 0, euclidNorm (ξ t) ≤ c * euclidNorm (ξ 0) * Real.exp (-α * t)) ∧
      Tendsto (fun t ↦ euclidNorm (ξ t)) atTop (𝓝 0) := by
  obtain ⟨γ₁, γ₂, hγ₁, hγ₁₂, hPbounds⟩ := exists_rayleigh_bounds_of_posDef hP
  have hdec : ∀ t ≥ 0,
      ξ t ⬝ᵥ (((observerMatrixM A C J L)ᵀ * P + P * observerMatrixM A C J L) *ᵥ ξ t) +
        2 * (ξ t ⬝ᵥ ((P * observerMatrixN C L * G) *ᵥ
          tildeF f (H *ᵥ x t + (H - K * C) *ᵥ ξ t) (H *ᵥ x t))) ≤
      -(2 * α) * quadLyapunov P (ξ t) := by
    intro t _
    have h1 := ariLipschitz_lyapunov_deriv_le (A := A) (G := G) (H := H) (C := C)
      (J := J) (K := K) (L := L) hP.isHermitian hf (x t) (ξ t)
    have hpsd : 0 ≤ ξ t ⬝ᵥ ((-ariLipschitzExpMatrix A G H C J K L P ℓ α) *ᵥ ξ t) := by
      simpa [star_trivial] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hARI.posSemidef).2 (ξ t)
    rw [Matrix.neg_mulVec, dotProduct_neg, ariLipschitzExpMatrix_eq_add, Matrix.add_mulVec,
      dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hpsd
    rw [quadLyapunov_def]
    linarith
  have hexp := lyapunov_exponential_stability (V := quadLyapunov P) hγ₁ hγ₁₂
    (by positivity : 0 < 2 * α)
    (fun v ↦ by simpa only [quadLyapunov_def] using hPbounds v)
    (fun t ht ↦ hasDerivWithinAt_quadLyapunov_error hP.isHermitian
      (isErrorTrajectory_iff.mp hξ t ht)) hdec
  refine ⟨Real.sqrt (γ₂ / γ₁), Real.sqrt_pos.mpr (div_pos (hγ₁.trans hγ₁₂) hγ₁),
    fun t ht ↦ ?_, hexp.2.2⟩
  have h2 := hexp.2.1 t ht
  have hdiv : (2 * α) / 2 = α := by ring
  rwa [hdiv] at h2

end LipschitzObserverDesign

/-! ### 2. Assumption 2 and Theorem 3 (Quadratically Bounded Nonlinearities) -/

section QuadraticallyBoundedDesign

variable {n_x n_y n_f n_h : Type*}

/-- **Assumption 2 on $\mathcal{X}$** (`\label{assum:qb}`, eq. 11):
there exists a positive definite matrix $Q \in \mathbb{R}^{n_h \times n_h}$ such that
$\|f(H \hat{x}) - f(H x)\|_2^2 \le (\hat{x} - x)^\top H^\top Q H (\hat{x} - x)$ for all
$x, \hat{x} \in \mathcal{X}$. -/
def IsQuadraticallyBoundedOnX [Fintype n_x] [Fintype n_f] [Fintype n_h]
    (H : Matrix n_h n_x ℝ) (f : (n_h → ℝ) → (n_f → ℝ))
    (Xset : Set (n_x → ℝ)) (Q : Matrix n_h n_h ℝ) : Prop :=
  Q.PosDef ∧ ∀ x xHat : n_x → ℝ, x ∈ Xset → xHat ∈ Xset →
    (euclidNorm (f (H *ᵥ xHat) - f (H *ᵥ x))) ^ 2 ≤
      (xHat - x) ⬝ᵥ ((Hᵀ * Q * H) *ᵥ (xHat - x))

/-- Definitional unfolding of `IsQuadraticallyBoundedOnX`. -/
theorem isQuadraticallyBoundedOnX_iff [Fintype n_x] [Fintype n_f] [Fintype n_h]
    {H : Matrix n_h n_x ℝ} {f : (n_h → ℝ) → (n_f → ℝ)}
    {Xset : Set (n_x → ℝ)} {Q : Matrix n_h n_h ℝ} :
    IsQuadraticallyBoundedOnX H f Xset Q ↔
      Q.PosDef ∧ ∀ x xHat : n_x → ℝ, x ∈ Xset → xHat ∈ Xset →
        (euclidNorm (f (H *ᵥ xHat) - f (H *ᵥ x))) ^ 2 ≤
          (xHat - x) ⬝ᵥ ((Hᵀ * Q * H) *ᵥ (xHat - x)) := Iff.rfl

/-- Global quadratic boundedness of $f : \mathbb{R}^{n_h} \to \mathbb{R}^{n_f}$ with positive
definite weighting matrix $Q \in \mathbb{R}^{n_h \times n_h}$. -/
def IsQuadraticallyBounded [Fintype n_f] [Fintype n_h]
    (f : (n_h → ℝ) → (n_f → ℝ)) (Q : Matrix n_h n_h ℝ) : Prop :=
  Q.PosDef ∧ ∀ u v : n_h → ℝ, (euclidNorm (f u - f v)) ^ 2 ≤ (u - v) ⬝ᵥ (Q *ᵥ (u - v))

/-- Definitional unfolding of `IsQuadraticallyBounded`. -/
theorem isQuadraticallyBounded_iff [Fintype n_f] [Fintype n_h]
    {f : (n_h → ℝ) → (n_f → ℝ)} {Q : Matrix n_h n_h ℝ} :
    IsQuadraticallyBounded f Q ↔
      Q.PosDef ∧ ∀ u v : n_h → ℝ, (euclidNorm (f u - f v)) ^ 2 ≤ (u - v) ⬝ᵥ (Q *ᵥ (u - v)) :=
  Iff.rfl

/-- Global quadratic boundedness `IsQuadraticallyBounded f Q` implies
`IsQuadraticallyBoundedOnX H f Xset Q` on every state subset $\mathcal{X}$. -/
theorem isQuadraticallyBoundedOnX_of_isQuadraticallyBounded [Fintype n_x] [Fintype n_f]
    [Fintype n_h] (H : Matrix n_h n_x ℝ) {f : (n_h → ℝ) → (n_f → ℝ)} {Q : Matrix n_h n_h ℝ}
    (hf : IsQuadraticallyBounded f Q) (Xset : Set (n_x → ℝ)) :
    IsQuadraticallyBoundedOnX H f Xset Q := by
  refine ⟨hf.1, fun x xHat _ _ ↦ ?_⟩
  have h := hf.2 (H *ᵥ xHat) (H *ᵥ x)
  rw [← Matrix.mulVec_sub, mulVec_dotProduct_mulVec] at h
  exact h

/-- Diagonal quadratic-boundedness construction (`\label{eq:qb_compute}`, eq. 12): if
$q : n_h \to \mathbb{R}$ has strictly positive entries $q_i > 0$ and bounds the squared increment
$\sum_{j} (f_j(u) - f_j(v))^2 \le \sum_i q_i (u_i - v_i)^2$ for all $u, v \in \mathbb{R}^{n_h}$,
then $f$ is quadratically bounded with $Q = \mathrm{diag}(q)$. -/
theorem isQuadraticallyBounded_diagonal_of_coord_sq_le [Fintype n_f] [Fintype n_h]
    [DecidableEq n_h] {f : (n_h → ℝ) → (n_f → ℝ)} {q : n_h → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hbound : ∀ u v : n_h → ℝ,
      ∑ j : n_f, (f u j - f v j) ^ 2 ≤ ∑ i : n_h, q i * (u i - v i) ^ 2) :
    IsQuadraticallyBounded f (Matrix.diagonal q) := by
  refine ⟨Matrix.PosDef.diagonal hq_pos, fun u v ↦ ?_⟩
  rw [euclidNorm_sq]
  have h1 : (f u - f v) ⬝ᵥ (f u - f v) = ∑ j : n_f, (f u j - f v j) ^ 2 := by
    simp [dotProduct, sq]
  have h2 : (u - v) ⬝ᵥ (Matrix.diagonal q *ᵥ (u - v)) = ∑ i : n_h, q i * (u i - v i) ^ 2 := by
    simp [dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
  rw [h1, h2]
  exact hbound u v

/-- **Diagonal quadratic-boundedness synthesis from $C^1$ partial derivatives
(`\label{eq:qb_compute}`, eq. 12, line 272)**: if $U = H(\mathcal{X})$ is convex, $f$ is
continuously differentiable on $U$ with Jacobian matrix $Df(u)_{j,i} = (\mathrm{df}\ u\ e_i)_j$,
and $q_i > 0$ satisfies $|n_h| \sum_{j \in n_f} (Df(u)_{j,i})^2 \le q_i$ for all $u \in U$ and
$i \in n_h$, then `IsQuadraticallyBoundedOnX H f Xset (Matrix.diagonal q)` holds. -/
theorem isQuadraticallyBoundedOnX_diagonal_of_fderiv_sq_le [Fintype n_x] [Fintype n_f]
    [Fintype n_h] [DecidableEq n_h] {H : Matrix n_h n_x ℝ} {f : (n_h → ℝ) → (n_f → ℝ)}
    {Xset : Set (n_x → ℝ)} {q : n_h → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hconv : Convex ℝ ((fun w : n_x → ℝ ↦ H *ᵥ w) '' Xset))
    {df : (n_h → ℝ) → (n_h → ℝ) →L[ℝ] (n_f → ℝ)}
    (hderiv : ∀ u ∈ (fun w : n_x → ℝ ↦ H *ᵥ w) '' Xset, HasFDerivAt f (df u) u)
    (hcont : ContinuousOn df ((fun w : n_x → ℝ ↦ H *ᵥ w) '' Xset))
    (hbound : ∀ u ∈ (fun w : n_x → ℝ ↦ H *ᵥ w) '' Xset, ∀ i : n_h,
      (Fintype.card n_h : ℝ) * ∑ j : n_f, (df u (Pi.single i 1) j) ^ 2 ≤ q i) :
    IsQuadraticallyBoundedOnX H f Xset (Matrix.diagonal q) := by
  refine ⟨Matrix.PosDef.diagonal hq_pos, fun x xHat hx hxHat ↦ ?_⟩
  set U := (fun w : n_x → ℝ ↦ H *ᵥ w) '' Xset
  set u := H *ᵥ xHat
  set v := H *ᵥ x
  have huU : u ∈ U := ⟨xHat, hxHat, rfl⟩
  have hvU : v ∈ U := ⟨x, hx, rfl⟩
  let γ : ℝ → n_h → ℝ := fun s ↦ v + s • (u - v)
  have hγ_mem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U := by
    intro s hs
    have hcomb : γ s = (1 - s) • v + s • u := by
      ext i; simp [γ]; ring
    rw [hcomb]
    exact hconv hvU huU (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (u - v) s := by
    intro s
    simpa [γ] using ((hasDerivAt_id s).smul_const (u - v)).const_add v
  have hcoord : ∀ j : n_f,
      (f u j - f v j) ^ 2 ≤
        ∫ s in (0 : ℝ)..1, (df (γ s) (u - v) j) ^ 2 := by
    intro j
    have hcomp : ∀ s ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t ↦ f (γ t) j) (df (γ s) (u - v) j) s := by
      intro s hs
      rw [uIcc_of_le zero_le_one] at hs
      have hd := (hderiv (γ s) (hγ_mem s hs)).comp_hasDerivAt s (hγ_deriv s)
      exact (hasDerivAt_pi.mp hd) j
    have hg_cont : ContinuousOn (fun s ↦ df (γ s) (u - v) j) (Icc 0 1) := by
      have hdf_cont : ContinuousOn (fun s ↦ df (γ s)) (Icc 0 1) :=
        hcont.comp hγ_cont.continuousOn fun s hs ↦ hγ_mem s hs
      exact (continuous_apply j).comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (n_f → ℝ) (u - v)).continuous.comp_continuousOn hdf_cont)
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp
      (hg_cont.intervalIntegrable_of_Icc zero_le_one)
    have h0 : γ 0 = v := by simp [γ]
    have h1 : γ 1 = u := by simp [γ]
    rw [h0, h1] at hint
    rw [← hint]
    exact sq_intervalIntegral_le_intervalIntegral_sq hg_cont
  have hsum_le : ∑ j : n_f, (f u j - f v j) ^ 2 ≤
      ∑ j : n_f, ∫ s in (0 : ℝ)..1, (df (γ s) (u - v) j) ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ hcoord j
  have hint_j : ∀ j : n_f, IntervalIntegrable (fun s ↦ (df (γ s) (u - v) j) ^ 2)
      MeasureTheory.volume 0 1 := by
    intro j
    have hdf_cont : ContinuousOn (fun s ↦ df (γ s)) (Icc 0 1) :=
      hcont.comp hγ_cont.continuousOn fun s hs ↦ hγ_mem s hs
    have hg_cont : ContinuousOn (fun s ↦ df (γ s) (u - v) j) (Icc 0 1) :=
      (continuous_apply j).comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (n_f → ℝ) (u - v)).continuous.comp_continuousOn hdf_cont)
    exact (hg_cont.pow 2).intervalIntegrable_of_Icc zero_le_one
  rw [sum_intervalIntegral_eq Finset.univ _ fun j _ ↦ hint_j j] at hsum_le
  have hpointwise : ∀ s ∈ Icc (0 : ℝ) 1,
      ∑ j : n_f, (df (γ s) (u - v) j) ^ 2 ≤ ∑ i : n_h, q i * (u i - v i) ^ 2 := by
    intro s hs
    have hde : ∀ j : n_f, df (γ s) (u - v) j =
        ∑ i : n_h, (u i - v i) * df (γ s) (Pi.single i 1) j := by
      intro j
      have hvec : u - v = ∑ i : n_h, (u i - v i) • Pi.single i (1 : ℝ) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hvec, map_sum]
      simp [Finset.sum_apply, map_smul]
    have hcs : ∀ j : n_f, (df (γ s) (u - v) j) ^ 2 ≤
        (Fintype.card n_h : ℝ) * ∑ i : n_h, (u i - v i) ^ 2 * (df (γ s) (Pi.single i 1) j) ^ 2 := by
      intro j
      rw [hde j]
      have h := sq_sum_le_card_mul_sum_sq' Finset.univ
        (fun i : n_h ↦ (u i - v i) * df (γ s) (Pi.single i 1) j)
      simpa [Finset.card_univ, mul_pow] using h
    calc
      ∑ j : n_f, (df (γ s) (u - v) j) ^ 2 ≤
          ∑ j : n_f, ((Fintype.card n_h : ℝ) *
            ∑ i : n_h, (u i - v i) ^ 2 * (df (γ s) (Pi.single i 1) j) ^ 2) :=
        Finset.sum_le_sum fun j _ ↦ hcs j
      _ = ∑ i : n_h, ((Fintype.card n_h : ℝ) *
            ∑ j : n_f, (df (γ s) (Pi.single i 1) j) ^ 2) * (u i - v i) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ i : n_h, q i * (u i - v i) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (hbound (γ s) (hγ_mem s hs) i) (sq_nonneg _)
  have hint_sum : IntervalIntegrable (fun s ↦ ∑ j : n_f, (df (γ s) (u - v) j) ^ 2)
      MeasureTheory.volume 0 1 := by
    convert IntervalIntegrable.sum Finset.univ (fun j _ ↦ hint_j j) using 1
    ext s
    simp
  have hint_le : ∫ s in (0 : ℝ)..1, (∑ j : n_f, (df (γ s) (u - v) j) ^ 2) ≤
      ∑ i : n_h, q i * (u i - v i) ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on zero_le_one hint_sum
      intervalIntegrable_const hpointwise
    simpa using h1
  have hlhs : (euclidNorm (f u - f v)) ^ 2 = ∑ j : n_f, (f u j - f v j) ^ 2 := by
    rw [euclidNorm_sq]
    simp [dotProduct, sq]
  have hrhs : (xHat - x) ⬝ᵥ ((Hᵀ * Matrix.diagonal q * H) *ᵥ (xHat - x)) =
      ∑ i : n_h, q i * (u i - v i) ^ 2 := by
    rw [← mulVec_dotProduct_mulVec, Matrix.mulVec_sub]
    simp [u, v, dotProduct, Matrix.mulVec_diagonal, sq, mul_left_comm]
  rw [hlhs, hrhs]
  exact hsum_le.trans hint_le

/-- Quadratic form bound
$\|\tilde{f}(\eta, H x)\|_2^2 \le \xi^\top ((H - K C)^\top Q (H - K C)) \xi$
under `IsQuadraticallyBounded f Q`. -/
theorem euclidNorm_tildeF_sq_le_of_isQuadraticallyBounded [Fintype n_x] [Fintype n_y]
    [Fintype n_f] [Fintype n_h] (H : Matrix n_h n_x ℝ)
    (C : Matrix n_y n_x ℝ) (K : Matrix n_h n_y ℝ) {f : (n_h → ℝ) → (n_f → ℝ)}
    {Q : Matrix n_h n_h ℝ} (hf : IsQuadraticallyBounded f Q) (x ξ : n_x → ℝ) :
    (euclidNorm (tildeF f (H *ᵥ x + (H - K * C) *ᵥ ξ) (H *ᵥ x))) ^ 2 ≤
      ξ ⬝ᵥ (((H - K * C)ᵀ * Q * (H - K * C)) *ᵥ ξ) := by
  have h := hf.2 (H *ᵥ x + (H - K * C) *ᵥ ξ) (H *ᵥ x)
  rw [add_sub_cancel_left, mulVec_dotProduct_mulVec] at h
  rw [tildeF_def]
  exact h

/-- Algebraic Riccati Inequality (ARI) matrix for quadratically bounded nonlinearities
(`\label{eq:ari_qb}`, eq. 13):
$$M^\top P + P M + P N G G^\top N^\top P + (H - K C)^\top Q (H - K C).$$ -/
def ariQuadBoundedMatrix [Fintype n_x] [DecidableEq n_x] [Fintype n_y] [Fintype n_f]
    [Fintype n_h] (A : Matrix n_x n_x ℝ) (G : Matrix n_x n_f ℝ) (H : Matrix n_h n_x ℝ)
    (C : Matrix n_y n_x ℝ) (J : Matrix n_x n_y ℝ) (K : Matrix n_h n_y ℝ)
    (L : Matrix n_x n_y ℝ) (P : Matrix n_x n_x ℝ) (Q : Matrix n_h n_h ℝ) : Matrix n_x n_x ℝ :=
  let M := observerMatrixM A C J L
  let N := observerMatrixN C L
  Mᵀ * P + P * M + P * N * G * Gᵀ * Nᵀ * P + (H - K * C)ᵀ * Q * (H - K * C)

/-- Definitional unfolding of `ariQuadBoundedMatrix`. -/
theorem ariQuadBoundedMatrix_def [Fintype n_x] [DecidableEq n_x] [Fintype n_y] [Fintype n_f]
    [Fintype n_h] (A : Matrix n_x n_x ℝ) (G : Matrix n_x n_f ℝ)
    (H : Matrix n_h n_x ℝ) (C : Matrix n_y n_x ℝ) (J : Matrix n_x n_y ℝ)
    (K : Matrix n_h n_y ℝ) (L : Matrix n_x n_y ℝ) (P : Matrix n_x n_x ℝ)
    (Q : Matrix n_h n_h ℝ) :
    ariQuadBoundedMatrix A G H C J K L P Q =
      (observerMatrixM A C J L)ᵀ * P + P * observerMatrixM A C J L +
        P * observerMatrixN C L * G * Gᵀ * (observerMatrixN C L)ᵀ * P +
        (H - K * C)ᵀ * Q * (H - K * C) := by rfl

/-- Pointwise quadratic Lyapunov derivative bound under `IsQuadraticallyBoundedOnX` whenever
$x \in \mathcal{X}$ and $\eta = H x + (H - K C)\xi \in H(\mathcal{X})$. -/
theorem ariQuadBounded_lyapunov_deriv_le_onX [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    [Fintype n_f] [Fintype n_h] {A : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ}
    {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ} {P : Matrix n_x n_x ℝ}
    {Q : Matrix n_h n_h ℝ} {f : (n_h → ℝ) → (n_f → ℝ)} {Xset : Set (n_x → ℝ)}
    (hP : P.IsHermitian) (hf : IsQuadraticallyBoundedOnX H f Xset Q) {x ξ : n_x → ℝ}
    (hx : x ∈ Xset) (hη : H *ᵥ x + (H - K * C) *ᵥ ξ ∈ (fun w ↦ H *ᵥ w) '' Xset) :
    ξ ⬝ᵥ (((observerMatrixM A C J L)ᵀ * P + P * observerMatrixM A C J L) *ᵥ ξ) +
      2 * (ξ ⬝ᵥ ((P * observerMatrixN C L * G) *ᵥ
        tildeF f (H *ᵥ x + (H - K * C) *ᵥ ξ) (H *ᵥ x))) ≤
      ξ ⬝ᵥ (ariQuadBoundedMatrix A G H C J K L P Q *ᵥ ξ) := by
  obtain ⟨w, hw, hwη⟩ := hη
  dsimp only at hwη
  have hyoung := two_mul_dotProduct_mulVec_le (N := observerMatrixN C L) (G := G) hP ξ
    (tildeF f (H *ᵥ x + (H - K * C) *ᵥ ξ) (H *ᵥ x))
  have hqb : (euclidNorm (tildeF f (H *ᵥ x + (H - K * C) *ᵥ ξ) (H *ᵥ x))) ^ 2 ≤
      ξ ⬝ᵥ (((H - K * C)ᵀ * Q * (H - K * C)) *ᵥ ξ) := by
    have hdiff : H *ᵥ (w - x) = (H - K * C) *ᵥ ξ := by
      rw [Matrix.mulVec_sub, hwη, add_sub_cancel_left]
    have h2 := hf.2 x w hx hw
    rw [← mulVec_dotProduct_mulVec, hdiff, mulVec_dotProduct_mulVec] at h2
    rwa [tildeF_def, ← hwη]
  have hrhs : ξ ⬝ᵥ (ariQuadBoundedMatrix A G H C J K L P Q *ᵥ ξ) =
      ξ ⬝ᵥ (((observerMatrixM A C J L)ᵀ * P + P * observerMatrixM A C J L) *ᵥ ξ) +
        ξ ⬝ᵥ ((P * observerMatrixN C L * G * Gᵀ * (observerMatrixN C L)ᵀ * P) *ᵥ ξ) +
        ξ ⬝ᵥ (((H - K * C)ᵀ * Q * (H - K * C)) *ᵥ ξ) := by
    rw [ariQuadBoundedMatrix_def, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add,
      dotProduct_add]
  rw [hrhs]
  linarith

/-- Pointwise quadratic Lyapunov derivative bound under global `IsQuadraticallyBounded f Q`. -/
theorem ariQuadBounded_lyapunov_deriv_le [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    [Fintype n_f] [Fintype n_h] {A : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ}
    {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ} {P : Matrix n_x n_x ℝ}
    {Q : Matrix n_h n_h ℝ} {f : (n_h → ℝ) → (n_f → ℝ)} (hP : P.IsHermitian)
    (hf : IsQuadraticallyBounded f Q) (x ξ : n_x → ℝ) :
    ξ ⬝ᵥ (((observerMatrixM A C J L)ᵀ * P + P * observerMatrixM A C J L) *ᵥ ξ) +
      2 * (ξ ⬝ᵥ ((P * observerMatrixN C L * G) *ᵥ
        tildeF f (H *ᵥ x + (H - K * C) *ᵥ ξ) (H *ᵥ x))) ≤
      ξ ⬝ᵥ (ariQuadBoundedMatrix A G H C J K L P Q *ᵥ ξ) := by
  have hyoung := two_mul_dotProduct_mulVec_le (N := observerMatrixN C L) (G := G) hP ξ
    (tildeF f (H *ᵥ x + (H - K * C) *ᵥ ξ) (H *ᵥ x))
  have hqb := euclidNorm_tildeF_sq_le_of_isQuadraticallyBounded H C K hf x ξ
  have hrhs : ξ ⬝ᵥ (ariQuadBoundedMatrix A G H C J K L P Q *ᵥ ξ) =
      ξ ⬝ᵥ (((observerMatrixM A C J L)ᵀ * P + P * observerMatrixM A C J L) *ᵥ ξ) +
        ξ ⬝ᵥ ((P * observerMatrixN C L * G * Gᵀ * (observerMatrixN C L)ᵀ * P) *ᵥ ξ) +
        ξ ⬝ᵥ (((H - K * C)ᵀ * Q * (H - K * C)) *ᵥ ξ) := by
    rw [ariQuadBoundedMatrix_def, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add,
      dotProduct_add]
  rw [hrhs]
  linarith

/-- **Theorem 3 (`\label{eq:ari_qb}`, on $\mathcal{X}$, error-trajectory form)**:
under Assumption 2 (`IsQuadraticallyBoundedOnX H f Xset Q`) and the ARI \eqref{eq:ari_qb} with
$P > 0$, every error trajectory $\xi(t)$ along which $x(t) \in \mathcal{X}$ and
$\eta(t) \in H(\mathcal{X})$ satisfies an `ODE.IsClassKL` bound and
$\lim_{t \to \infty} \|\xi(t)\|_2 = 0$. -/
theorem tendsto_error_zero_of_ari_quadBounded_onX [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    [Fintype n_f] [Fintype n_h] {A : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ}
    {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ} {P : Matrix n_x n_x ℝ}
    {Q : Matrix n_h n_h ℝ} {f : (n_h → ℝ) → (n_f → ℝ)} {Xset : Set (n_x → ℝ)}
    (hf : IsQuadraticallyBoundedOnX H f Xset Q) (hP : P.PosDef)
    (hARI : (-ariQuadBoundedMatrix A G H C J K L P Q).PosDef)
    {x ξ : ℝ → n_x → ℝ} (hξ : IsErrorTrajectory A G H C J K L f x ξ)
    (hxX : ∀ t ≥ 0, x t ∈ Xset)
    (hηX : ∀ t ≥ 0, H *ᵥ x t + (H - K * C) *ᵥ ξ t ∈ (fun w ↦ H *ᵥ w) '' Xset) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      (∀ t ≥ 0, euclidNorm (ξ t) ≤ β (euclidNorm (ξ 0)) t) ∧
      Tendsto (fun t ↦ euclidNorm (ξ t)) atTop (𝓝 0) :=
  tendsto_error_zero_of_ari_posDef_on hP hARI hξ fun t ht ↦
    ariQuadBounded_lyapunov_deriv_le_onX hP.isHermitian hf (hxX t ht) (hηX t ht)

/-- **Theorem 3 (`\label{eq:ari_qb}`, on $\mathcal{X}$, coupled system-and-observer form)**. -/
theorem tendsto_observer_error_zero_of_ari_quadBounded_onX [Fintype n_x] [DecidableEq n_x]
    [Fintype n_y] [Fintype n_f] [Fintype n_h] {A : Matrix n_x n_x ℝ}
    {G : Matrix n_x n_f ℝ} {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ}
    {J : Matrix n_x n_y ℝ} {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ}
    {P : Matrix n_x n_x ℝ} {Q : Matrix n_h n_h ℝ} {f : (n_h → ℝ) → (n_f → ℝ)}
    {Xset : Set (n_x → ℝ)}
    (hf : IsQuadraticallyBoundedOnX H f Xset Q) (hP : P.PosDef)
    (hARI : (-ariQuadBoundedMatrix A G H C J K L P Q).PosDef)
    {x z xHat : ℝ → n_x → ℝ} {y : ℝ → n_y → ℝ}
    (hsys : IsSystemTrajectory A G H C f x y)
    (hobs : IsObserverTrajectory A G H C J K L f y z xHat)
    (hxX : ∀ t ≥ 0, x t ∈ Xset)
    (hηX : ∀ t ≥ 0, observerEta H C K (xHat t) (y t) ∈ (fun w ↦ H *ᵥ w) '' Xset) :
    Tendsto (fun t ↦ euclidNorm (estimationError (xHat t) (x t))) atTop (𝓝 0) := by
  have hη' : ∀ t ≥ 0,
      H *ᵥ x t + (H - K * C) *ᵥ estimationError (xHat t) (x t) ∈ (fun w ↦ H *ᵥ w) '' Xset := by
    intro t ht
    have heta : H *ᵥ x t + (H - K * C) *ᵥ estimationError (xHat t) (x t) =
        observerEta H C K (xHat t) (y t) := by
      rw [(isSystemTrajectory_iff.mp hsys t ht).2, systemOutput_def,
        ← observerEta_sub_mulVec H C K (xHat t) (x t), add_sub_cancel]
    rw [heta]
    exact hηX t ht
  exact (tendsto_error_zero_of_ari_quadBounded_onX hf hP hARI
    (isErrorTrajectory_of_system_and_observer hsys hobs) hxX hη').choose_spec.2.2

/-- **Theorem 3 (`\label{eq:ari_qb}`, global error-trajectory form)**:
under global Assumption 2 (`IsQuadraticallyBounded f Q`) and the ARI \eqref{eq:ari_qb} with
$P > 0$, every error trajectory $\xi(t)$ of \eqref{eq:error} satisfies an `ODE.IsClassKL` bound
and $\lim_{t \to \infty} \|\xi(t)\|_2 = 0$. -/
theorem tendsto_error_zero_of_ari_quadBounded [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    [Fintype n_f] [Fintype n_h] {A : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ}
    {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ} {P : Matrix n_x n_x ℝ}
    {Q : Matrix n_h n_h ℝ} {f : (n_h → ℝ) → (n_f → ℝ)}
    (hf : IsQuadraticallyBounded f Q) (hP : P.PosDef)
    (hARI : (-ariQuadBoundedMatrix A G H C J K L P Q).PosDef)
    {x ξ : ℝ → n_x → ℝ} (hξ : IsErrorTrajectory A G H C J K L f x ξ) :
    ∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      (∀ t ≥ 0, euclidNorm (ξ t) ≤ β (euclidNorm (ξ 0)) t) ∧
      Tendsto (fun t ↦ euclidNorm (ξ t)) atTop (𝓝 0) :=
  tendsto_error_zero_of_ari_posDef_on hP hARI hξ fun t _ ↦
    ariQuadBounded_lyapunov_deriv_le hP.isHermitian hf (x t) (ξ t)

/-- **Theorem 3 (`\label{eq:ari_qb}`, global coupled system-and-observer form)**:
under global Assumption 2 and the ARI \eqref{eq:ari_qb} with $P > 0$, any system trajectory
$(x, y)$ of \eqref{eq:sys} and observer trajectory $(z, \hat{x})$ of \eqref{eq:obs} on
$[0, \infty)$ satisfy $\lim_{t \to \infty} \|\hat{x}(t) - x(t)\|_2 = 0$. -/
theorem tendsto_observer_error_zero_of_ari_quadBounded [Fintype n_x] [DecidableEq n_x]
    [Fintype n_y] [Fintype n_f] [Fintype n_h] {A : Matrix n_x n_x ℝ}
    {G : Matrix n_x n_f ℝ} {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ}
    {J : Matrix n_x n_y ℝ} {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ}
    {P : Matrix n_x n_x ℝ} {Q : Matrix n_h n_h ℝ} {f : (n_h → ℝ) → (n_f → ℝ)}
    (hf : IsQuadraticallyBounded f Q) (hP : P.PosDef)
    (hARI : (-ariQuadBoundedMatrix A G H C J K L P Q).PosDef)
    {x z xHat : ℝ → n_x → ℝ} {y : ℝ → n_y → ℝ}
    (hsys : IsSystemTrajectory A G H C f x y)
    (hobs : IsObserverTrajectory A G H C J K L f y z xHat) :
    Tendsto (fun t ↦ euclidNorm (estimationError (xHat t) (x t))) atTop (𝓝 0) :=
  (tendsto_error_zero_of_ari_quadBounded hf hP hARI
    (isErrorTrajectory_of_system_and_observer hsys hobs)).choose_spec.2.2

end QuadraticallyBoundedDesign

/-! ### 3. Schur Complement LMI Reformulations (Section 4, lines 258 and 288–292) -/

section SchurComplementLMI

variable {m n : Type*}

/-- **Non-strict Schur complement equivalence** (derived from
`Matrix.fromBlocks_posSemidef_iff_posDef_schurComplement`): for $A \in \mathbb{R}^{m \times m}$,
$B \in \mathbb{R}^{n \times m}$, and positive definite $D \in \mathbb{R}^{n \times n}$,
$$\begin{bmatrix} A & B^\top \\ B & -D \end{bmatrix} \le 0 \iff A + B^\top D^{-1} B \le 0.$$ -/
theorem neg_fromBlocks_posSemidef_iff [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix n m ℝ} {D : Matrix n n ℝ} (hD : D.PosDef) :
    (-Matrix.fromBlocks A Bᵀ B (-D)).PosSemidef ↔
      (-(A + Bᵀ * D⁻¹ * B)).PosSemidef := by
  classical
  cases nonempty_fintype m
  have hneg : -Matrix.fromBlocks A Bᵀ B (-D) = Matrix.fromBlocks (-A) (-Bᵀ) (-Bᵀ)ᴴ D := by
    rw [Matrix.fromBlocks_neg, neg_neg]
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hschur : Matrix.schurComplement (-A) (-Bᵀ) D = -(A + Bᵀ * D⁻¹ * B) := by
    rw [Matrix.schurComplement_eq_sub_transpose]
    simp only [Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg]
    abel
  rw [hneg, Matrix.fromBlocks_posSemidef_iff_posDef_schurComplement (-A) (-Bᵀ) hD, hschur]

/-- **Strict Schur complement equivalence** (derived from
`Matrix.fromBlocks_posDef_iff_posDef_schurComplement`): for $A \in \mathbb{R}^{m \times m}$,
$B \in \mathbb{R}^{n \times m}$, and positive definite $D \in \mathbb{R}^{n \times n}$,
$$\begin{bmatrix} A & B^\top \\ B & -D \end{bmatrix} < 0 \iff A + B^\top D^{-1} B < 0.$$ -/
theorem neg_fromBlocks_posDef_iff [Finite m] [Fintype n] [DecidableEq n]
    {A : Matrix m m ℝ} {B : Matrix n m ℝ} {D : Matrix n n ℝ} (hD : D.PosDef) :
    (-Matrix.fromBlocks A Bᵀ B (-D)).PosDef ↔
      (-(A + Bᵀ * D⁻¹ * B)).PosDef := by
  classical
  cases nonempty_fintype m
  have hneg : -Matrix.fromBlocks A Bᵀ B (-D) = Matrix.fromBlocks (-A) (-Bᵀ) (-Bᵀ)ᴴ D := by
    rw [Matrix.fromBlocks_neg, neg_neg]
    simp [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hschur : Matrix.schurComplement (-A) (-Bᵀ) D = -(A + Bᵀ * D⁻¹ * B) := by
    rw [Matrix.schurComplement_eq_sub_transpose]
    simp only [Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_neg,
      neg_neg]
    abel
  rw [hneg, Matrix.fromBlocks_posDef_iff_posDef_schurComplement (-A) (-Bᵀ) D, hschur]
  exact and_iff_right hD

end SchurComplementLMI

section QuadBoundedLMIEquivalence

variable {n_x n_y n_f n_h : Type*}

/-- Symmetric matrix sum $\mathrm{sym}(X) = X^\top + X$ (Section 4, line 289). -/
def symPart (X : Matrix n_x n_x ℝ) : Matrix n_x n_x ℝ :=
  Xᵀ + X

/-- Definitional unfolding of `symPart`. -/
theorem symPart_def (X : Matrix n_x n_x ℝ) : symPart X = Xᵀ + X := by rfl

/-- When $P^\top = P$, $R = P L$, and $S = P J$, $\mathrm{sym}(P A - R C A - S C) = M^\top P + P M$
and $P - R C = P N$ (Section 4, lines 289–292, and Section 5, line 372). -/
theorem symPart_sub_eq_observerMatrixM [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    {A P : Matrix n_x n_x ℝ} {C : Matrix n_y n_x ℝ}
    {J L : Matrix n_x n_y ℝ} (hP : P.IsHermitian) :
    symPart (P * A - P * L * C * A - P * J * C) =
      (observerMatrixM A C J L)ᵀ * P + P * observerMatrixM A C J L ∧
      P - P * L * C = P * observerMatrixN C L := by
  have hPt : Pᵀ = P := transpose_eq_of_isHermitian hP
  constructor
  · rw [symPart_def, observerMatrixM_def]
    have hmul : P * (A - L * C * A - J * C) = P * A - P * L * C * A - P * J * C := by
      rw [Matrix.mul_sub, Matrix.mul_sub]
      simp only [Matrix.mul_assoc]
    rw [← hmul, Matrix.transpose_mul, hPt]
  · rw [observerMatrixN_def, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]

/-- **Sufficiency of the two-block Schur LMI system for the quadratically bounded ARI**
(Section 4, lines 288–292): if $P > 0$, $Q > 0$, $R = P L$, $S = P J$, and
$$\begin{bmatrix} \mathrm{sym}(P A - R C A - S C) + T & (P - R C) G \\
G^\top (P - R C)^\top & -I_{n_f} \end{bmatrix} < 0, \quad
\begin{bmatrix} -T & (H - K C)^\top \\ H - K C & -Q^{-1} \end{bmatrix} \le 0,$$
then $(J, K, L)$ satisfy the ARI \eqref{eq:ari_qb}:
`(-ariQuadBoundedMatrix A G H C J K L P Q).PosDef`. -/
theorem ari_quadBounded_of_schur_lmi [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    [Fintype n_f] [DecidableEq n_f] [Fintype n_h] [DecidableEq n_h]
    {A P T : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ}
    {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ} {Q : Matrix n_h n_h ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef)
    (hLMI₁ : (-Matrix.fromBlocks (symPart (P * A - P * L * C * A - P * J * C) + T)
      ((P - P * L * C) * G) (Gᵀ * (P - P * L * C)ᵀ) (-1)).PosDef)
    (hLMI₂ : (-Matrix.fromBlocks (-T) (H - K * C)ᵀ (H - K * C) (-Q⁻¹)).PosSemidef) :
    (-ariQuadBoundedMatrix A G H C J K L P Q).PosDef := by
  have hPt : Pᵀ = P := transpose_eq_of_isHermitian hP.isHermitian
  have hQt : Qᵀ = Q := transpose_eq_of_isHermitian hQ.isHermitian
  have hsym := symPart_sub_eq_observerMatrixM (A := A) (C := C) (J := J) (L := L) hP.isHermitian
  set M := observerMatrixM A C J L
  set N := observerMatrixN C L
  have hB1t : (Gᵀ * (P - P * L * C)ᵀ)ᵀ = (P - P * L * C) * G := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  have hLMI₁' : (-Matrix.fromBlocks (symPart (P * A - P * L * C * A - P * J * C) + T)
      (Gᵀ * (P - P * L * C)ᵀ)ᵀ (Gᵀ * (P - P * L * C)ᵀ) (-1)).PosDef := by
    rwa [hB1t]
  have hschur₁ := (neg_fromBlocks_posDef_iff Matrix.PosDef.one).mp hLMI₁'
  rw [inv_one, Matrix.mul_one, hB1t, hsym.1, hsym.2] at hschur₁
  have hPNt : (P * N * G) * (Gᵀ * (P * N)ᵀ) = P * N * G * Gᵀ * Nᵀ * P := by
    rw [Matrix.transpose_mul, hPt]
    simp only [Matrix.mul_assoc]
  rw [hPNt] at hschur₁
  have hschur₂ := (neg_fromBlocks_posSemidef_iff hQ.inv).mp hLMI₂
  rw [Matrix.nonsing_inv_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit)] at hschur₂
  have hHerm_ari : (-ariQuadBoundedMatrix A G H C J K L P Q).IsHermitian := by
    change (-ariQuadBoundedMatrix A G H C J K L P Q)ᵀ = -ariQuadBoundedMatrix A G H C J K L P Q
    rw [Matrix.transpose_neg, ariQuadBoundedMatrix_def]
    simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose, hPt, hQt,
      Matrix.mul_assoc]
    rw [add_comm (P * observerMatrixM A C J L)]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hHerm_ari, fun x hx ↦ ?_⟩
  have hx1 := (Matrix.posDef_iff_dotProduct_mulVec.mp hschur₁).2 hx
  have hx2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hschur₂).2 x
  simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add,
    ariQuadBoundedMatrix_def] at hx1 hx2 ⊢
  dsimp [M, N] at hx1
  linarith

/-- **Equivalence between the ARI \eqref{eq:ari_qb} and the two-block Schur LMI feasibility
problem** (Section 4, lines 288–292). -/
theorem exists_schur_lmi_iff_ari_quadBounded [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    [Fintype n_f] [DecidableEq n_f] [Fintype n_h] [DecidableEq n_h]
    {A P : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ}
    {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ} {Q : Matrix n_h n_h ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    (∃ T : Matrix n_x n_x ℝ, T.IsHermitian ∧
      (-Matrix.fromBlocks (symPart (P * A - P * L * C * A - P * J * C) + T)
        ((P - P * L * C) * G) (Gᵀ * (P - P * L * C)ᵀ) (-1)).PosDef ∧
      (-Matrix.fromBlocks (-T) (H - K * C)ᵀ (H - K * C) (-Q⁻¹)).PosSemidef) ↔
      (-ariQuadBoundedMatrix A G H C J K L P Q).PosDef := by
  refine ⟨fun ⟨_, _, h1, h2⟩ ↦ ari_quadBounded_of_schur_lmi hP hQ h1 h2, fun hARI ↦ ?_⟩
  have hPt : Pᵀ = P := transpose_eq_of_isHermitian hP.isHermitian
  have hQt : Qᵀ = Q := transpose_eq_of_isHermitian hQ.isHermitian
  let T : Matrix n_x n_x ℝ := (H - K * C)ᵀ * Q * (H - K * C)
  have hT : T.IsHermitian := by
    change Tᵀ = T
    dsimp [T]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hQt,
      Matrix.mul_assoc]
  have hsym := symPart_sub_eq_observerMatrixM (A := A) (C := C) (J := J) (L := L) hP.isHermitian
  have hB1t : (Gᵀ * (P - P * L * C)ᵀ)ᵀ = (P - P * L * C) * G := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  refine ⟨T, hT, ?_, ?_⟩
  · rw [← hB1t, neg_fromBlocks_posDef_iff Matrix.PosDef.one, inv_one,
      Matrix.mul_one, hB1t, hsym.1, hsym.2]
    have heq : (observerMatrixM A C J L)ᵀ * P + P * observerMatrixM A C J L + T +
        P * observerMatrixN C L * G * (Gᵀ * (P * observerMatrixN C L)ᵀ) =
        ariQuadBoundedMatrix A G H C J K L P Q := by
      dsimp [T]
      rw [ariQuadBoundedMatrix_def, Matrix.transpose_mul, hPt]
      have hmul : P * observerMatrixN C L * G * (Gᵀ * ((observerMatrixN C L)ᵀ * P)) =
          P * observerMatrixN C L * G * Gᵀ * (observerMatrixN C L)ᵀ * P := by
        simp [Matrix.mul_assoc]
      rw [hmul]
      abel
    rwa [heq]
  · rw [neg_fromBlocks_posSemidef_iff hQ.inv,
      Matrix.nonsing_inv_nonsing_inv Q ((Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit)]
    dsimp [T]
    rw [neg_add_cancel, neg_zero]
    exact Matrix.PosSemidef.zero

/-- **Explicit $(R, S)$ gain-recovery form of the Section 4 Schur LMI** (lines 289–292):
solving the two-block LMI in decision variables $(R, S, T)$ and setting $J = P^{-1} S$,
$L = P^{-1} R$ is equivalent to solving the ARI \eqref{eq:ari_qb} for $(J, L)$. -/
theorem exists_schur_lmi_RS_iff_ari_quadBounded [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    [Fintype n_f] [DecidableEq n_f] [Fintype n_h] [DecidableEq n_h]
    {A P : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {K : Matrix n_h n_y ℝ}
    {Q : Matrix n_h n_h ℝ} (hP : P.PosDef) (hQ : Q.PosDef) :
    (∃ R S : Matrix n_x n_y ℝ, ∃ T : Matrix n_x n_x ℝ, T.IsHermitian ∧
      (-Matrix.fromBlocks (symPart (P * A - R * C * A - S * C) + T)
        ((P - R * C) * G) (Gᵀ * (P - R * C)ᵀ) (-1)).PosDef ∧
      (-Matrix.fromBlocks (-T) (H - K * C)ᵀ (H - K * C) (-Q⁻¹)).PosSemidef) ↔
      ∃ J L : Matrix n_x n_y ℝ, (-ariQuadBoundedMatrix A G H C J K L P Q).PosDef := by
  have hPinv : P * P⁻¹ = 1 :=
    Matrix.mul_nonsing_inv P ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit)
  constructor
  · rintro ⟨R, S, T, hT, h1, h2⟩
    refine ⟨P⁻¹ * S, P⁻¹ * R, ?_⟩
    have hPR : P * (P⁻¹ * R) = R := by rw [← Matrix.mul_assoc, hPinv, Matrix.one_mul]
    have hPS : P * (P⁻¹ * S) = S := by rw [← Matrix.mul_assoc, hPinv, Matrix.one_mul]
    exact (exists_schur_lmi_iff_ari_quadBounded hP hQ).mp ⟨T, hT, by rwa [hPR, hPS], h2⟩
  · rintro ⟨J, L, hARI⟩
    obtain ⟨T, hT, h1, h2⟩ := (exists_schur_lmi_iff_ari_quadBounded hP hQ).mpr hARI
    exact ⟨P * L, P * J, T, hT, h1, h2⟩

/-- **Schur complement LMI equivalence for the Lipschitz ARI \eqref{eq:ari_lip}** (Section 4,
line 258): for $P > 0$ and $\ell > 0$, the ARI \eqref{eq:ari_lip} is equivalent to a two-block
Schur LMI with $Q = \ell^2 I_{n_h}$ (and $Q^{-1} = \ell^{-2} I_{n_h}$). -/
theorem exists_schur_lmi_iff_ari_lipschitz [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    [Fintype n_f] [DecidableEq n_f] [Fintype n_h] [DecidableEq n_h]
    {A P : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ}
    {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ} {ℓ : ℝ}
    (hP : P.PosDef) (hℓ : 0 < ℓ) :
    (∃ T : Matrix n_x n_x ℝ, T.IsHermitian ∧
      (-Matrix.fromBlocks (symPart (P * A - P * L * C * A - P * J * C) + T)
        ((P - P * L * C) * G) (Gᵀ * (P - P * L * C)ᵀ) (-1)).PosDef ∧
      (-Matrix.fromBlocks (-T) (H - K * C)ᵀ (H - K * C)
        (-(ℓ ^ 2)⁻¹ • (1 : Matrix n_h n_h ℝ))).PosSemidef) ↔
      (-ariLipschitzMatrix A G H C J K L P ℓ).PosDef := by
  have hQ : (ℓ ^ 2 • (1 : Matrix n_h n_h ℝ)).PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hℓ)
  have hQinv : (ℓ ^ 2 • (1 : Matrix n_h n_h ℝ))⁻¹ = (ℓ ^ 2)⁻¹ • (1 : Matrix n_h n_h ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ (sq_pos_of_pos hℓ).ne', one_smul]
  have hari_eq : ariQuadBoundedMatrix A G H C J K L P (ℓ ^ 2 • (1 : Matrix n_h n_h ℝ)) =
      ariLipschitzMatrix A G H C J K L P ℓ := by
    rw [ariQuadBoundedMatrix_def, ariLipschitzMatrix_def]
    simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [← hari_eq, ← exists_schur_lmi_iff_ari_quadBounded hP hQ]
  simp [hQinv]

/-- **Schur complement LMI equivalence for the exponential Lipschitz ARI \eqref{eq:ari_lip_exp}**
(Section 4, line 258): for $P > 0$, $\ell > 0$, and any $\alpha \in \mathbb{R}$,
\eqref{eq:ari_lip_exp} is equivalent to adding $(2 \alpha) P$ to the $(1,1)$ block of the
Lipschitz Schur LMI. -/
theorem exists_schur_lmi_iff_ari_lipschitz_exp [Fintype n_x] [DecidableEq n_x] [Fintype n_y]
    [Fintype n_f] [DecidableEq n_f] [Fintype n_h] [DecidableEq n_h]
    {A P : Matrix n_x n_x ℝ} {G : Matrix n_x n_f ℝ}
    {H : Matrix n_h n_x ℝ} {C : Matrix n_y n_x ℝ} {J : Matrix n_x n_y ℝ}
    {K : Matrix n_h n_y ℝ} {L : Matrix n_x n_y ℝ} {ℓ α : ℝ}
    (hP : P.PosDef) (hℓ : 0 < ℓ) :
    (∃ T : Matrix n_x n_x ℝ, T.IsHermitian ∧
      (-Matrix.fromBlocks (symPart (P * A - P * L * C * A - P * J * C) + (2 * α) • P + T)
        ((P - P * L * C) * G) (Gᵀ * (P - P * L * C)ᵀ) (-1)).PosDef ∧
      (-Matrix.fromBlocks (-T) (H - K * C)ᵀ (H - K * C)
        (-(ℓ ^ 2)⁻¹ • (1 : Matrix n_h n_h ℝ))).PosSemidef) ↔
      (-ariLipschitzExpMatrix A G H C J K L P ℓ α).PosDef := by
  have hQ : (ℓ ^ 2 • (1 : Matrix n_h n_h ℝ)).PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hℓ)
  have hQinv : (ℓ ^ 2 • (1 : Matrix n_h n_h ℝ))⁻¹ = (ℓ ^ 2)⁻¹ • (1 : Matrix n_h n_h ℝ) := by
    refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ (sq_pos_of_pos hℓ).ne', one_smul]
  have hPt : Pᵀ = P := transpose_eq_of_isHermitian hP.isHermitian
  have hsym := symPart_sub_eq_observerMatrixM (A := A) (C := C) (J := J) (L := L) hP.isHermitian
  have hB1t : (Gᵀ * (P - P * L * C)ᵀ)ᵀ = (P - P * L * C) * G := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  constructor
  · rintro ⟨T, _, h1, h2⟩
    have h1' : (-Matrix.fromBlocks
        (symPart (P * A - P * L * C * A - P * J * C) + (2 * α) • P + T)
        (Gᵀ * (P - P * L * C)ᵀ)ᵀ (Gᵀ * (P - P * L * C)ᵀ) (-1)).PosDef := by
      rwa [hB1t]
    have hschur₁ := (neg_fromBlocks_posDef_iff Matrix.PosDef.one).mp h1'
    rw [inv_one, Matrix.mul_one, hB1t, hsym.1, hsym.2] at hschur₁
    have hPNt : (P * observerMatrixN C L * G) * (Gᵀ * (P * observerMatrixN C L)ᵀ) =
        P * observerMatrixN C L * G * Gᵀ * (observerMatrixN C L)ᵀ * P := by
      rw [Matrix.transpose_mul, hPt]; simp only [Matrix.mul_assoc]
    rw [hPNt] at hschur₁
    have h2' : (-Matrix.fromBlocks (-T) (H - K * C)ᵀ (H - K * C)
        (-(ℓ ^ 2 • (1 : Matrix n_h n_h ℝ))⁻¹)).PosSemidef := by
      simpa [hQinv] using h2
    have hschur₂ := (neg_fromBlocks_posSemidef_iff hQ.inv).mp h2'
    rw [Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit)] at hschur₂
    have hHerm : (-ariLipschitzExpMatrix A G H C J K L P ℓ α).IsHermitian := by
      change (-ariLipschitzExpMatrix A G H C J K L P ℓ α)ᵀ = _
      rw [Matrix.transpose_neg, ariLipschitzExpMatrix_eq_add, ariLipschitzMatrix_def]
      simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hPt, Matrix.mul_assoc]
      rw [add_comm (P * observerMatrixM A C J L)]
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun x hx ↦ ?_⟩
    have hx1 := (Matrix.posDef_iff_dotProduct_mulVec.mp hschur₁).2 hx
    have hx2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hschur₂).2 x
    simp only [star_trivial, Matrix.neg_mulVec, dotProduct_neg, Matrix.add_mulVec, dotProduct_add,
      ariLipschitzExpMatrix_eq_add, ariLipschitzMatrix_def, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one] at hx1 hx2 ⊢
    linarith
  · intro hARI
    let T : Matrix n_x n_x ℝ := ℓ ^ 2 • ((H - K * C)ᵀ * (H - K * C))
    have hT : T.IsHermitian := by
      change Tᵀ = T
      dsimp [T]
      rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    refine ⟨T, hT, ?_, ?_⟩
    · rw [← hB1t, neg_fromBlocks_posDef_iff Matrix.PosDef.one, inv_one,
        Matrix.mul_one, hB1t, hsym.1, hsym.2]
      have heq : (observerMatrixM A C J L)ᵀ * P + P * observerMatrixM A C J L +
          (2 * α) • P + T +
          P * observerMatrixN C L * G * (Gᵀ * (P * observerMatrixN C L)ᵀ) =
          ariLipschitzExpMatrix A G H C J K L P ℓ α := by
        dsimp [T]
        rw [ariLipschitzExpMatrix_eq_add, ariLipschitzMatrix_def, Matrix.transpose_mul, hPt]
        have hmul : P * observerMatrixN C L * G * (Gᵀ * ((observerMatrixN C L)ᵀ * P)) =
            P * observerMatrixN C L * G * Gᵀ * (observerMatrixN C L)ᵀ * P := by
          simp [Matrix.mul_assoc]
        rw [hmul]
        abel
      rwa [heq]
    · have h2' : (-Matrix.fromBlocks (-T) (H - K * C)ᵀ (H - K * C)
          (-(ℓ ^ 2 • (1 : Matrix n_h n_h ℝ))⁻¹)).PosSemidef := by
        rw [neg_fromBlocks_posSemidef_iff hQ.inv,
          Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit)]
        dsimp [T]
        simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, neg_add_cancel, neg_zero]
        exact Matrix.PosSemidef.zero
      simpa [hQinv] using h2'

end QuadBoundedLMIEquivalence

end Papers.arxiv_2304_03687
