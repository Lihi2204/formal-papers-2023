module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun and Honghu Liu,
"Galerkin-Koornwinder approximations of delay differential equations for physicists",
arXiv:2304.02228, https://arxiv.org/abs/2304.02228.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Koornwinder.Basic
public import PaperLib.Analysis.OrthogonalPolynomials.Koornwinder.HilbertBasis
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Algebra.Polynomial

/-!
# Galerkin–Koornwinder Approximations of Scalar Delay Differential Equations

This module formalizes the general $N$-dimensional Galerkin–Koornwinder (GK) ODE approximation
theory for nonlinear scalar delay differential equations (DDEs) with discrete and distributed delay
$$\frac{\mathrm{d}x}{\mathrm{d}t} = a x(t) + b x(t - \tau) + c \int_{t - \tau}^t x(s)\,\mathrm{d}s
  + F\!\left(x(t), x(t - \tau), \int_{t - \tau}^t x(s)\,\mathrm{d}s\right)$$
from Mickaël D. Chekroun and Honghu Liu, *Galerkin-Koornwinder approximations of delay differential
equations for physicists* (`arXiv:2304.02228`):

1. **Left-endpoint evaluation and Koornwinder derivative system**: paper-level statements of
   $K_n(-1) = (n^2 + n + 1)(-1)^n$ (`Papers.arxiv_2304_02228.koornwinder_eval_neg_one_formula`)
   and the upper
   triangular derivative expansion for $K_n$ on $(-1, 1)$ and $K_n^\tau$ on $(-\tau, 0)$
   (`Papers.arxiv_2304_02228.koornwinder_deriv_prop`).
2. **GK matrices, nonlinear map, and analytic/compact ODE equivalence**: the parameter-independent
   transport matrix $P_N$ (`Papers.arxiv_2304_02228.gkTransportMatrix`), the parameter-dependent
   boundary matrix $Q_N$
   (`Papers.arxiv_2304_02228.gkParamMatrix`), the full GK linear matrix $A_N(\tau) =
   \frac{2}{\tau} P_N + Q_N$
   (`Papers.arxiv_2304_02228.gkLinearMatrix`,
   `Papers.arxiv_2304_02228.gkLinearMatrix_eq_smul_add`), the nonlinear map $F_N(\boldsymbol{y},
   \tau)$ (`Papers.arxiv_2304_02228.gkNonlinearMap`,
   `Papers.arxiv_2304_02228.gkNonlinearMap_succ_apply`), the GK vector field
   `Papers.arxiv_2304_02228.gkVectorField`, and the equivalence between componentwise analytic
   solutions
   (`Papers.arxiv_2304_02228.IsGkAnalyticSolution`) and compact vector solutions
   (`Papers.arxiv_2304_02228.IsGkCompactSolution`).
3. **Hilbert-space Galerkin projection on $\mathcal{H}_\tau$**: the linear transport-boundary mode
   action `Papers.arxiv_2304_02228.ddeBasisLinearAction` and nonlinear boundary operator
   `Papers.arxiv_2304_02228.ddeNonlinearAction` on
   `Polynomial.RescaledKoornwinderSpace τ` ($\tau > 0$), exact inner-product projection identities
   recovering $(A_N(\tau))_{i,j}$ (`Papers.arxiv_2304_02228.galerkin_inner_ddeBasisLinearAction`)
   and
   $F_N^j(\boldsymbol{y}, \tau)$ (`Papers.arxiv_2304_02228.galerkin_inner_ddeNonlinearAction`),
   and the variational
   Galerkin orthogonality equivalence
   (`Papers.arxiv_2304_02228.hasDerivAt_gkVectorField_iff_galerkin_orthogonality`).
4. **Smoothness and local ODE existence**: $C^k$ regularity of
   `Papers.arxiv_2304_02228.gkVectorField`
   (`Papers.arxiv_2304_02228.contDiff_gkVectorField`) and Picard–Lindelöf local existence of GK
   trajectories
   (`Papers.arxiv_2304_02228.exists_hasDerivAt_gkVectorField_Ioo`,
   `Papers.arxiv_2304_02228.exists_isGkAnalyticSolution_Ioo`).

## Main declarations

- Derivative system and endpoint formula:
  `Papers.arxiv_2304_02228.koornwinder_eval_neg_one_formula`,
  `Papers.arxiv_2304_02228.koornwinder_deriv_prop`.
- GK matrices, nonlinear map, and ODE formulations: `Papers.arxiv_2304_02228.gkTransportMatrix`,
  `Papers.arxiv_2304_02228.gkParamMatrix`,
  `Papers.arxiv_2304_02228.gkParamMatrix_zero_c`, `Papers.arxiv_2304_02228.gkLinearMatrix`,
  `Papers.arxiv_2304_02228.gkLinearMatrix_eq_smul_add`,
  `Papers.arxiv_2304_02228.gkNonlinearMap`, `Papers.arxiv_2304_02228.gkNonlinearMap_succ_apply`,
  `Papers.arxiv_2304_02228.gkVectorField`,
  `Papers.arxiv_2304_02228.IsGkAnalyticSolution`, `Papers.arxiv_2304_02228.IsGkCompactSolution`,
  `Papers.arxiv_2304_02228.isGkAnalyticSolution_iff_isGkCompactSolution`,
  `Papers.arxiv_2304_02228.isGkCompactSolution_iff_hasDerivAt_of_isOpen`,
  `Papers.arxiv_2304_02228.isGkAnalyticSolution_iff_hasDerivAt_of_isOpen`.
- Hilbert-space Galerkin projection on $\mathcal{H}_\tau$:
  `Papers.arxiv_2304_02228.ddeBasisLinearAction`,
  `Papers.arxiv_2304_02228.ddeNonlinearAction`, `Papers.arxiv_2304_02228.ddeNonlinearAction_eq`,
  `Papers.arxiv_2304_02228.galerkin_inner_ddeBasisLinearAction`,
  `Papers.arxiv_2304_02228.galerkin_inner_ddeNonlinearAction`,
  `Papers.arxiv_2304_02228.hasDerivAt_gkVectorField_iff_galerkin_orthogonality`.
- Regularity and local existence: `Papers.arxiv_2304_02228.contDiff_gkVectorField`,
  `Papers.arxiv_2304_02228.exists_hasDerivAt_gkVectorField_Ioo`,
  `Papers.arxiv_2304_02228.exists_isGkAnalyticSolution_Ioo`.

## Source correspondence

- `GK_Tutorial_v2.tex` (`arXiv:2304.02228v2`):
  - Section I.A (Eqs. (I.7)–(I.9)) and Section I.B space-time representation (Eqs. (I.10)–(I.13)):
    `Papers.arxiv_2304_02228.ddeBasisLinearAction`,
    `Papers.arxiv_2304_02228.ddeNonlinearAction`.
  - Section I.C (Eqs. (I.14)–(I.17), $A_N(\tau) = \frac{2}{\tau} P_N + Q_N$):
    `Papers.arxiv_2304_02228.gkTransportMatrix` through
    `Papers.arxiv_2304_02228.exists_isGkAnalyticSolution_Ioo`, and
    `Papers.arxiv_2304_02228.galerkin_inner_ddeBasisLinearAction` through
    `Papers.arxiv_2304_02228.hasDerivAt_gkVectorField_iff_galerkin_orthogonality`.
  - Appendix A (Eq. (A.1), Proposition A.1, Eqs. (A.2)–(A.5)):
    `Papers.arxiv_2304_02228.koornwinder_eval_neg_one_formula`,
    `Papers.arxiv_2304_02228.koornwinder_deriv_prop`.
-/

public section

namespace Papers.arxiv_2304_02228

open Matrix MeasureTheory
open scoped ENNReal InnerProductSpace

/-! ### 1. Left-Endpoint Formula and Koornwinder Derivative System -/

section KoornwinderDerivSummary

/-- Left-endpoint value of the $n$-th real Koornwinder polynomial:
$K_n(-1) = (n^2 + n + 1)(-1)^n$. -/
theorem koornwinder_eval_neg_one_formula (n : ℕ) :
    (Polynomial.koornwinderReal n).eval (-1) = ((n : ℝ) ^ 2 + n + 1) * (-1 : ℝ) ^ n :=
  Polynomial.eval_neg_one_koornwinderReal n

/-- Complete derivative expansion summary for Koornwinder and rescaled Koornwinder polynomials:
(i) `a = Polynomial.koornwinderDerivCoeff n` is the unique solution of the upper triangular linear
relation `Polynomial.koornwinderTransMatrix n *ᵥ a = Polynomial.koornwinderDerivRhs n`,
(ii) on $(-1, 1)$, $\frac{\mathrm{d}K_n}{\mathrm{d}s}(s) = \sum_{k=0}^{n-1} a_{n,k} K_k(s)$, and
(iii) for $\tau > 0$ and $\theta \in (-\tau, 0)$,
$\frac{\mathrm{d}K_n^\tau}{\mathrm{d}\theta}(\theta) = \frac{2}{\tau}\sum_{k=0}^{n-1} a_{n,k}
K_k^\tau(\theta)$. -/
theorem koornwinder_deriv_prop (n : ℕ) :
    (∀ a : Fin n → ℝ,
      Polynomial.koornwinderTransMatrix n *ᵥ a = Polynomial.koornwinderDerivRhs n ↔
        a = Polynomial.koornwinderDerivCoeff n) ∧
    (∀ s ∈ Set.Ioo (-1 : ℝ) 1,
      deriv (fun t ↦ (Polynomial.koornwinderReal n).eval t) s =
        ∑ k : Fin n,
          Polynomial.koornwinderDerivCoeff n k *
            (Polynomial.koornwinderReal (k : ℕ)).eval s) ∧
    (∀ ⦃τ : ℝ⦄, 0 < τ → ∀ θ ∈ Set.Ioo (-τ) 0,
      deriv (Polynomial.rescaledKoornwinder τ n) θ =
        (2 / τ) *
          ∑ k : Fin n,
            Polynomial.koornwinderDerivCoeff n k *
              Polynomial.rescaledKoornwinder τ (k : ℕ) θ) :=
  ⟨fun _ ↦ ⟨Polynomial.eq_koornwinderDerivCoeff_of_mulVec,
      fun h ↦ h ▸ Polynomial.koornwinderTransMatrix_mulVec_koornwinderDerivCoeff n⟩,
    fun s _ ↦ Polynomial.deriv_eval_koornwinderReal n s,
    fun _ hτ θ _ ↦ Polynomial.deriv_rescaledKoornwinder hτ n θ⟩

end KoornwinderDerivSummary

/-! ### 2. GK Matrices, Nonlinear Map, and Analytic/Compact ODE Formulations -/

section GkFormulation

/-- Parameter-independent $N \times N$ Galerkin–Koornwinder transport matrix $P_N$ encoding the
interior transport derivative $\partial_\theta u$ and right-endpoint coupling:
$(P_N)_{i,j} = \frac{1}{\|\mathcal{K}_i\|_{\mathcal{E}}^2}\sum_{k=0}^{j-1} a_{j,k}
(\delta_{i,k}\|\mathcal{K}_i\|_{\mathcal{E}}^2 - 1)$. -/
noncomputable def gkTransportMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun (i j : Fin N) ↦
    (1 / Polynomial.koornwinderNormSq (i : ℕ)) *
      ∑ k : Fin (j : ℕ),
        Polynomial.koornwinderDerivCoeff (j : ℕ) k *
          ((if (i : ℕ) = (k : ℕ) then Polynomial.koornwinderNormSq (i : ℕ) else 0) - 1)

/-- Definitional equation for `Papers.arxiv_2304_02228.gkTransportMatrix`. -/
theorem gkTransportMatrix_def (N : ℕ) :
    gkTransportMatrix N =
      Matrix.of fun (i j : Fin N) ↦
        (1 / Polynomial.koornwinderNormSq (i : ℕ)) *
          ∑ k : Fin (j : ℕ),
            Polynomial.koornwinderDerivCoeff (j : ℕ) k *
              ((if (i : ℕ) = (k : ℕ) then Polynomial.koornwinderNormSq (i : ℕ) else 0) - 1) := by
  rfl

/-- Entrywise formula for `Papers.arxiv_2304_02228.gkTransportMatrix`. -/
@[simp, grind =]
theorem gkTransportMatrix_apply (N : ℕ) (i j : Fin N) :
    gkTransportMatrix N i j =
      (1 / Polynomial.koornwinderNormSq (i : ℕ)) *
        ∑ k : Fin (j : ℕ),
          Polynomial.koornwinderDerivCoeff (j : ℕ) k *
            ((if (i : ℕ) = (k : ℕ) then Polynomial.koornwinderNormSq (i : ℕ) else 0) - 1) := by
  rfl

/-- Parameter-dependent $N \times N$ Galerkin–Koornwinder linear boundary matrix $Q_N$ encoding the
linear DDE coefficients $(a, b, c)$:
$(Q_N)_{i,j} = \frac{1}{\|\mathcal{K}_i\|_{\mathcal{E}}^2}
\bigl(a + b K_j(-1) + c\tau(2\delta_{j,0} - 1)\bigr)$. -/
noncomputable def gkParamMatrix (a b c τ : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun (i j : Fin N) ↦
    (1 / Polynomial.koornwinderNormSq (i : ℕ)) *
      (a + b * (Polynomial.koornwinderReal (j : ℕ)).eval (-1) +
        c * τ * (2 * (if (j : ℕ) = 0 then (1 : ℝ) else 0) - 1))

/-- Definitional equation for `Papers.arxiv_2304_02228.gkParamMatrix`. -/
theorem gkParamMatrix_def (a b c τ : ℝ) (N : ℕ) :
    gkParamMatrix a b c τ N =
      Matrix.of fun (i j : Fin N) ↦
        (1 / Polynomial.koornwinderNormSq (i : ℕ)) *
          (a + b * (Polynomial.koornwinderReal (j : ℕ)).eval (-1) +
            c * τ * (2 * (if (j : ℕ) = 0 then (1 : ℝ) else 0) - 1)) := by
  rfl

/-- Entrywise formula for `Papers.arxiv_2304_02228.gkParamMatrix`. -/
@[simp, grind =]
theorem gkParamMatrix_apply (a b c τ : ℝ) (N : ℕ) (i j : Fin N) :
    gkParamMatrix a b c τ N i j =
      (1 / Polynomial.koornwinderNormSq (i : ℕ)) *
        (a + b * (Polynomial.koornwinderReal (j : ℕ)).eval (-1) +
          c * τ * (2 * (if (j : ℕ) = 0 then (1 : ℝ) else 0) - 1)) := by
  rfl

/-- When the distributed-delay coefficient $c$ vanishes, `gkParamMatrix a b 0 τ N` is independent
of the delay parameter $\tau$. -/
theorem gkParamMatrix_zero_c (a b τ₁ τ₂ : ℝ) (N : ℕ) :
    gkParamMatrix a b 0 τ₁ N = gkParamMatrix a b 0 τ₂ N := by
  ext i j; simp

/-- Full $N \times N$ Galerkin–Koornwinder linear operator matrix $A_N(\tau)$ combining linear
boundary terms and rescaled transport derivatives. -/
noncomputable def gkLinearMatrix (a b c τ : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun (i j : Fin N) ↦
    (1 / Polynomial.koornwinderNormSq (i : ℕ)) *
      (a + b * (Polynomial.koornwinderReal (j : ℕ)).eval (-1) +
        c * τ * (2 * (if (j : ℕ) = 0 then (1 : ℝ) else 0) - 1) +
        (2 / τ) *
          ∑ k : Fin (j : ℕ),
            Polynomial.koornwinderDerivCoeff (j : ℕ) k *
              ((if (i : ℕ) = (k : ℕ) then Polynomial.koornwinderNormSq (i : ℕ) else 0) - 1))

/-- Definitional equation for `Papers.arxiv_2304_02228.gkLinearMatrix`. -/
theorem gkLinearMatrix_def (a b c τ : ℝ) (N : ℕ) :
    gkLinearMatrix a b c τ N =
      Matrix.of fun (i j : Fin N) ↦
        (1 / Polynomial.koornwinderNormSq (i : ℕ)) *
          (a + b * (Polynomial.koornwinderReal (j : ℕ)).eval (-1) +
            c * τ * (2 * (if (j : ℕ) = 0 then (1 : ℝ) else 0) - 1) +
            (2 / τ) *
              ∑ k : Fin (j : ℕ),
                Polynomial.koornwinderDerivCoeff (j : ℕ) k *
                  ((if (i : ℕ) = (k : ℕ) then
                    Polynomial.koornwinderNormSq (i : ℕ) else 0) - 1)) := by
  rfl

/-- Entrywise formula for `Papers.arxiv_2304_02228.gkLinearMatrix`. -/
@[grind =]
theorem gkLinearMatrix_apply (a b c τ : ℝ) (N : ℕ) (i j : Fin N) :
    gkLinearMatrix a b c τ N i j =
      (1 / Polynomial.koornwinderNormSq (i : ℕ)) *
        (a + b * (Polynomial.koornwinderReal (j : ℕ)).eval (-1) +
          c * τ * (2 * (if (j : ℕ) = 0 then (1 : ℝ) else 0) - 1) +
          (2 / τ) *
            ∑ k : Fin (j : ℕ),
              Polynomial.koornwinderDerivCoeff (j : ℕ) k *
                ((if (i : ℕ) = (k : ℕ) then Polynomial.koornwinderNormSq (i : ℕ) else 0) - 1)) := by
  rfl

/-- Decomposition of the GK linear matrix into delay-scaled transport and model-parameter matrices:
$A_N(\tau) = \frac{2}{\tau} P_N + Q_N$. -/
theorem gkLinearMatrix_eq_smul_add (a b c τ : ℝ) (N : ℕ) :
    gkLinearMatrix a b c τ N = (2 / τ) • gkTransportMatrix N + gkParamMatrix a b c τ N := by
  ext i j
  simp only [gkLinearMatrix_apply, Matrix.add_apply, Matrix.smul_apply, gkTransportMatrix_apply,
    gkParamMatrix_apply, smul_eq_mul]
  ring

/-- Nonlinear Galerkin–Koornwinder mapping $F_N(\boldsymbol{y}, \tau) \in \mathbb{R}^N$ associated
with a scalar DDE nonlinearity $F(u_0, u_{-\tau}, I_\tau)$. -/
noncomputable def gkNonlinearMap (F : ℝ → ℝ → ℝ → ℝ) (τ : ℝ) {N : ℕ}
    (y : Fin N → ℝ) (j : Fin N) : ℝ :=
  (1 / Polynomial.koornwinderNormSq (j : ℕ)) *
    F (∑ n : Fin N, y n)
      (∑ n : Fin N, y n * (Polynomial.koornwinderReal (n : ℕ)).eval (-1))
      (∑ n : Fin N, (if (n : ℕ) = 0 then τ else -τ) * y n)

/-- Definitional equation for `Papers.arxiv_2304_02228.gkNonlinearMap`. -/
theorem gkNonlinearMap_def (F : ℝ → ℝ → ℝ → ℝ) (τ : ℝ) {N : ℕ} (y : Fin N → ℝ) :
    gkNonlinearMap F τ y = fun j : Fin N ↦
      (1 / Polynomial.koornwinderNormSq (j : ℕ)) *
        F (∑ n : Fin N, y n)
          (∑ n : Fin N, y n * (Polynomial.koornwinderReal (n : ℕ)).eval (-1))
          (∑ n : Fin N, (if (n : ℕ) = 0 then τ else -τ) * y n) := by
  rfl

/-- Componentwise evaluation of `Papers.arxiv_2304_02228.gkNonlinearMap`. -/
@[simp, grind =]
theorem gkNonlinearMap_apply (F : ℝ → ℝ → ℝ → ℝ) (τ : ℝ) {N : ℕ}
    (y : Fin N → ℝ) (j : Fin N) :
    gkNonlinearMap F τ y j =
      (1 / Polynomial.koornwinderNormSq (j : ℕ)) *
        F (∑ n : Fin N, y n)
          (∑ n : Fin N, y n * (Polynomial.koornwinderReal (n : ℕ)).eval (-1))
          (∑ n : Fin N, (if (n : ℕ) = 0 then τ else -τ) * y n) := by
  rfl

/-- For positive dimension $N = M + 1$, the distributed-delay argument of `gkNonlinearMap` splits
into $\tau y_0 - \tau \sum_{n \neq 0} y_n$. -/
theorem gkNonlinearMap_succ_apply (F : ℝ → ℝ → ℝ → ℝ) (τ : ℝ) {M : ℕ}
    (y : Fin (M + 1) → ℝ) (j : Fin (M + 1)) :
    gkNonlinearMap F τ y j =
      (1 / Polynomial.koornwinderNormSq (j : ℕ)) *
        F (∑ n : Fin (M + 1), y n)
          (∑ n : Fin (M + 1), y n * (Polynomial.koornwinderReal (n : ℕ)).eval (-1))
          (τ * y 0 - τ * ∑ n ∈ Finset.univ.erase (0 : Fin (M + 1)), y n) := by
  rw [gkNonlinearMap_apply]
  congr 2
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (M + 1)))]
  simp only [Fin.val_zero, ↓reduceIte]
  have herase :
      ∑ n ∈ Finset.univ.erase (0 : Fin (M + 1)), (if (n : ℕ) = 0 then τ else -τ) * y n =
        ∑ n ∈ Finset.univ.erase (0 : Fin (M + 1)), -(τ * y n) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hne : (n : ℕ) ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hn)
    simp only [hne, ↓reduceIte, neg_mul]
  rw [herase, Finset.sum_neg_distrib, ← Finset.mul_sum, sub_eq_add_neg]

/-- Full $N$-dimensional Galerkin–Koornwinder ODE vector field
$V_N(\boldsymbol{y}) = A_N(\tau)\boldsymbol{y} + F_N(\boldsymbol{y}, \tau)$. -/
noncomputable def gkVectorField (a b c τ : ℝ) (F : ℝ → ℝ → ℝ → ℝ) {N : ℕ}
    (y : Fin N → ℝ) : Fin N → ℝ :=
  gkLinearMatrix a b c τ N *ᵥ y + gkNonlinearMap F τ y

/-- Definitional equation for `Papers.arxiv_2304_02228.gkVectorField`. -/
theorem gkVectorField_def (a b c τ : ℝ) (F : ℝ → ℝ → ℝ → ℝ) {N : ℕ} (y : Fin N → ℝ) :
    gkVectorField a b c τ F y = gkLinearMatrix a b c τ N *ᵥ y + gkNonlinearMap F τ y := by
  rfl

/-- Componentwise evaluation of `Papers.arxiv_2304_02228.gkVectorField`. -/
@[simp, grind =]
theorem gkVectorField_apply (a b c τ : ℝ) (F : ℝ → ℝ → ℝ → ℝ) {N : ℕ}
    (y : Fin N → ℝ) (j : Fin N) :
    gkVectorField a b c τ F y j =
      (gkLinearMatrix a b c τ N *ᵥ y) j + gkNonlinearMap F τ y j := by
  rfl

/-- Componentwise analytic solution predicate for the $N$-dimensional GK ODE on a time domain
`s : Set ℝ`. -/
def IsGkAnalyticSolution (a b c τ : ℝ) (F : ℝ → ℝ → ℝ → ℝ) {N : ℕ}
    (s : Set ℝ) (y : ℝ → Fin N → ℝ) : Prop :=
  ∀ t ∈ s, ∀ j : Fin N,
    HasDerivWithinAt (fun r ↦ y r j)
      ((1 / Polynomial.koornwinderNormSq (j : ℕ)) *
          ∑ n : Fin N,
            (a + b * (Polynomial.koornwinderReal (n : ℕ)).eval (-1) +
              c * τ * (2 * (if (n : ℕ) = 0 then (1 : ℝ) else 0) - 1) +
              (2 / τ) *
                ∑ k : Fin (n : ℕ),
                  Polynomial.koornwinderDerivCoeff (n : ℕ) k *
                    ((if (j : ℕ) = (k : ℕ) then
                      Polynomial.koornwinderNormSq (j : ℕ) else 0) - 1)) * y t n +
        (1 / Polynomial.koornwinderNormSq (j : ℕ)) *
          F (∑ n : Fin N, y t n)
            (∑ n : Fin N, y t n * (Polynomial.koornwinderReal (n : ℕ)).eval (-1))
            (∑ n : Fin N, (if (n : ℕ) = 0 then τ else -τ) * y t n))
      s t

/-- Definitional equation for `Papers.arxiv_2304_02228.IsGkAnalyticSolution`. -/
theorem isGkAnalyticSolution_def (a b c τ : ℝ) (F : ℝ → ℝ → ℝ → ℝ) {N : ℕ}
    (s : Set ℝ) (y : ℝ → Fin N → ℝ) :
    IsGkAnalyticSolution a b c τ F s y =
      ∀ t ∈ s, ∀ j : Fin N,
        HasDerivWithinAt (fun r ↦ y r j)
          ((1 / Polynomial.koornwinderNormSq (j : ℕ)) *
              ∑ n : Fin N,
                (a + b * (Polynomial.koornwinderReal (n : ℕ)).eval (-1) +
                  c * τ * (2 * (if (n : ℕ) = 0 then (1 : ℝ) else 0) - 1) +
                  (2 / τ) *
                    ∑ k : Fin (n : ℕ),
                      Polynomial.koornwinderDerivCoeff (n : ℕ) k *
                        ((if (j : ℕ) = (k : ℕ) then
                          Polynomial.koornwinderNormSq (j : ℕ) else 0) - 1)) * y t n +
            (1 / Polynomial.koornwinderNormSq (j : ℕ)) *
              F (∑ n : Fin N, y t n)
                (∑ n : Fin N, y t n * (Polynomial.koornwinderReal (n : ℕ)).eval (-1))
                (∑ n : Fin N, (if (n : ℕ) = 0 then τ else -τ) * y t n))
          s t := by
  rfl

/-- Logical characterization of `Papers.arxiv_2304_02228.IsGkAnalyticSolution`. -/
@[simp, grind =]
theorem isGkAnalyticSolution_iff (a b c τ : ℝ) (F : ℝ → ℝ → ℝ → ℝ) {N : ℕ}
    (s : Set ℝ) (y : ℝ → Fin N → ℝ) :
    IsGkAnalyticSolution a b c τ F s y ↔
      ∀ t ∈ s, ∀ j : Fin N,
        HasDerivWithinAt (fun r ↦ y r j)
          ((1 / Polynomial.koornwinderNormSq (j : ℕ)) *
              ∑ n : Fin N,
                (a + b * (Polynomial.koornwinderReal (n : ℕ)).eval (-1) +
                  c * τ * (2 * (if (n : ℕ) = 0 then (1 : ℝ) else 0) - 1) +
                  (2 / τ) *
                    ∑ k : Fin (n : ℕ),
                      Polynomial.koornwinderDerivCoeff (n : ℕ) k *
                        ((if (j : ℕ) = (k : ℕ) then
                          Polynomial.koornwinderNormSq (j : ℕ) else 0) - 1)) * y t n +
            (1 / Polynomial.koornwinderNormSq (j : ℕ)) *
              F (∑ n : Fin N, y t n)
                (∑ n : Fin N, y t n * (Polynomial.koornwinderReal (n : ℕ)).eval (-1))
                (∑ n : Fin N, (if (n : ℕ) = 0 then τ else -τ) * y t n))
          s t :=
  Iff.rfl

/-- Compact matrix-vector solution predicate $\frac{\mathrm{d}\boldsymbol{y}}{\mathrm{d}t} =
A_N(\tau)\boldsymbol{y} + F_N(\boldsymbol{y}, \tau)$ on a time domain `s : Set ℝ`. -/
def IsGkCompactSolution (a b c τ : ℝ) (F : ℝ → ℝ → ℝ → ℝ) {N : ℕ}
    (s : Set ℝ) (y : ℝ → Fin N → ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt y (gkVectorField a b c τ F (y t)) s t

/-- Definitional equation for `Papers.arxiv_2304_02228.IsGkCompactSolution`. -/
theorem isGkCompactSolution_def (a b c τ : ℝ) (F : ℝ → ℝ → ℝ → ℝ) {N : ℕ}
    (s : Set ℝ) (y : ℝ → Fin N → ℝ) :
    IsGkCompactSolution a b c τ F s y =
      ∀ t ∈ s, HasDerivWithinAt y (gkVectorField a b c τ F (y t)) s t := by
  rfl

/-- Logical characterization of `Papers.arxiv_2304_02228.IsGkCompactSolution`. -/
@[simp, grind =]
theorem isGkCompactSolution_iff (a b c τ : ℝ) (F : ℝ → ℝ → ℝ → ℝ) {N : ℕ}
    (s : Set ℝ) (y : ℝ → Fin N → ℝ) :
    IsGkCompactSolution a b c τ F s y ↔
      ∀ t ∈ s, HasDerivWithinAt y (gkVectorField a b c τ F (y t)) s t :=
  Iff.rfl

private theorem gkVectorField_eq_analytic_rhs (a b c τ : ℝ) (F : ℝ → ℝ → ℝ → ℝ) {N : ℕ}
    (v : Fin N → ℝ) (j : Fin N) :
    gkVectorField a b c τ F v j =
      (1 / Polynomial.koornwinderNormSq (j : ℕ)) *
          ∑ n : Fin N,
            (a + b * (Polynomial.koornwinderReal (n : ℕ)).eval (-1) +
              c * τ * (2 * (if (n : ℕ) = 0 then (1 : ℝ) else 0) - 1) +
              (2 / τ) *
                ∑ k : Fin (n : ℕ),
                  Polynomial.koornwinderDerivCoeff (n : ℕ) k *
                    ((if (j : ℕ) = (k : ℕ) then
                      Polynomial.koornwinderNormSq (j : ℕ) else 0) - 1)) * v n +
        (1 / Polynomial.koornwinderNormSq (j : ℕ)) *
          F (∑ n : Fin N, v n)
            (∑ n : Fin N, v n * (Polynomial.koornwinderReal (n : ℕ)).eval (-1))
            (∑ n : Fin N, (if (n : ℕ) = 0 then τ else -τ) * v n) := by
  rw [gkVectorField_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, gkNonlinearMap_apply]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [gkLinearMatrix_apply, mul_assoc]

/-- Exact equivalence between the componentwise analytic GK ODE formulation
`IsGkAnalyticSolution` and the compact matrix-vector formulation `IsGkCompactSolution` on any
domain `s : Set ℝ`. -/
theorem isGkAnalyticSolution_iff_isGkCompactSolution (a b c τ : ℝ) (F : ℝ → ℝ → ℝ → ℝ) {N : ℕ}
    (s : Set ℝ) (y : ℝ → Fin N → ℝ) :
    IsGkAnalyticSolution a b c τ F s y ↔ IsGkCompactSolution a b c τ F s y := by
  rw [isGkAnalyticSolution_iff, isGkCompactSolution_iff]
  refine forall₂_congr fun t _ ↦ ?_
  rw [hasDerivWithinAt_pi]
  refine forall_congr' fun j ↦ ?_
  rw [gkVectorField_eq_analytic_rhs]

/-- On any open time domain `s`, `IsGkCompactSolution` is equivalent to two-sided `HasDerivAt`. -/
theorem isGkCompactSolution_iff_hasDerivAt_of_isOpen (a b c τ : ℝ) (F : ℝ → ℝ → ℝ → ℝ) {N : ℕ}
    {s : Set ℝ} (hs : IsOpen s) (y : ℝ → Fin N → ℝ) :
    IsGkCompactSolution a b c τ F s y ↔
      ∀ t ∈ s, HasDerivAt y (gkVectorField a b c τ F (y t)) t :=
  forall₂_congr fun _ ht ↦ ⟨fun h ↦ h.hasDerivAt (hs.mem_nhds ht), HasDerivAt.hasDerivWithinAt⟩

/-- On any open time domain `s`, `IsGkAnalyticSolution` is equivalent to two-sided `HasDerivAt`
against `gkVectorField`. -/
theorem isGkAnalyticSolution_iff_hasDerivAt_of_isOpen (a b c τ : ℝ) (F : ℝ → ℝ → ℝ → ℝ) {N : ℕ}
    {s : Set ℝ} (hs : IsOpen s) (y : ℝ → Fin N → ℝ) :
    IsGkAnalyticSolution a b c τ F s y ↔
      ∀ t ∈ s, HasDerivAt y (gkVectorField a b c τ F (y t)) t :=
  (isGkAnalyticSolution_iff_isGkCompactSolution a b c τ F s y).trans
    (isGkCompactSolution_iff_hasDerivAt_of_isOpen a b c τ F hs y)

end GkFormulation

/-! ### 3. Hilbert-Space Galerkin Projection on $\mathcal{H}_\tau$ -/

section GalerkinProjection

private theorem continuous_rescaledKoornwinder (τ : ℝ) (m : ℕ) :
    Continuous (Polynomial.rescaledKoornwinder τ m) := by
  have hfun : Polynomial.rescaledKoornwinder τ m =
      fun θ : ℝ ↦ (Polynomial.koornwinderReal m).eval (1 + 2 * θ / τ) :=
    funext (Polynomial.rescaledKoornwinder_def τ m)
  rw [hfun]
  exact (Polynomial.koornwinderReal m).continuous.comp (by fun_prop)

private theorem memLp_sum_fin {μ : Measure ℝ} {m : ℕ} {g : Fin m → ℝ → ℝ}
    (hg : ∀ k, MemLp (g k) 2 μ) :
    MemLp (fun θ ↦ ∑ k : Fin m, g k θ) 2 μ := by
  suffices ∀ s : Finset (Fin m), MemLp (fun θ ↦ ∑ k ∈ s, g k θ) 2 μ from this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s _ ih =>
    simp_rw [Finset.sum_cons]
    exact (hg k).add ih

private theorem memLp_deriv_rescaledKoornwinder {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    MemLp (deriv (Polynomial.rescaledKoornwinder τ n)) 2
      (Polynomial.rescaledDelayIcoMeasure τ) := by
  have hmem_mode (m : ℕ) :
      MemLp (Polynomial.rescaledKoornwinder τ m) 2 (Polynomial.rescaledDelayIcoMeasure τ) :=
    (Lp.memLp (Polynomial.rescaledKoornwinderAugmented hτ m).ofLp.1).ae_eq
      (Polynomial.coeFn_rescaledKoornwinderAugmented_fst hτ m)
  have hsum :
      MemLp (fun θ : ℝ ↦ ∑ k : Fin n,
          Polynomial.koornwinderDerivCoeff n k * Polynomial.rescaledKoornwinder τ (k : ℕ) θ)
        2 (Polynomial.rescaledDelayIcoMeasure τ) :=
    memLp_sum_fin fun k ↦ (hmem_mode (k : ℕ)).const_mul _
  have hfun : deriv (Polynomial.rescaledKoornwinder τ n) =
      fun θ : ℝ ↦ (2 / τ) * ∑ k : Fin n,
        Polynomial.koornwinderDerivCoeff n k * Polynomial.rescaledKoornwinder τ (k : ℕ) θ :=
    funext (Polynomial.deriv_rescaledKoornwinder hτ n)
  rw [hfun]
  exact hsum.const_mul (2 / τ)

/-- Action of the linear DDE transport-boundary operator on the $n$-th rescaled Koornwinder mode in
$\mathcal{H}_\tau = \text{RescaledKoornwinderSpace } \tau$ ($\tau > 0$):
$\bigl(\partial_\theta K_n^\tau,\; a K_n^\tau(0) + b K_n^\tau(-\tau)
+ c \int_{-\tau}^0 K_n^\tau(\theta)\,\mathrm{d}\theta\bigr)$. -/
noncomputable def ddeBasisLinearAction (a b c : ℝ) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    Polynomial.RescaledKoornwinderSpace τ :=
  WithLp.toLp 2
    ((memLp_deriv_rescaledKoornwinder hτ n).toLp (deriv (Polynomial.rescaledKoornwinder τ n)),
      a * Polynomial.rescaledKoornwinder τ n 0 +
        b * Polynomial.rescaledKoornwinder τ n (-τ) +
        c * (∫ θ in (-τ)..0, Polynomial.rescaledKoornwinder τ n θ))

/-- Almost-everywhere characterization of the transport component of `ddeBasisLinearAction`. -/
theorem coeFn_ddeBasisLinearAction_fst (a b c : ℝ) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    ((ddeBasisLinearAction a b c hτ n).ofLp.1 : ℝ → ℝ) =ᵐ[Polynomial.rescaledDelayIcoMeasure τ]
      deriv (Polynomial.rescaledKoornwinder τ n) := by
  rw [ddeBasisLinearAction]
  exact MemLp.coeFn_toLp (memLp_deriv_rescaledKoornwinder hτ n)

/-- Right-endpoint boundary component of `ddeBasisLinearAction`. -/
@[simp]
theorem ddeBasisLinearAction_snd (a b c : ℝ) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    (ddeBasisLinearAction a b c hτ n).snd =
      a * Polynomial.rescaledKoornwinder τ n 0 +
        b * Polynomial.rescaledKoornwinder τ n (-τ) +
        c * (∫ θ in (-τ)..0, Polynomial.rescaledKoornwinder τ n θ) := by
  rfl

/-- Action of the nonlinear DDE boundary operator in $\mathcal{H}_\tau$ ($\tau > 0$) on an
$N$-mode state $\sum_{n=0}^{N-1} y_n \mathcal{K}_n^\tau$, supported purely in the right-endpoint
component. -/
noncomputable def ddeNonlinearAction (F : ℝ → ℝ → ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    (y : Fin N → ℝ) : Polynomial.RescaledKoornwinderSpace τ :=
  WithLp.toLp 2
    (0, F (∑ n : Fin N, y n * (Polynomial.rescaledKoornwinderAugmented hτ (n : ℕ)).ofLp.2)
          (∑ n : Fin N, y n * Polynomial.rescaledKoornwinder τ (n : ℕ) (-τ))
          (∫ θ in (-τ)..0, ∑ n : Fin N, y n * Polynomial.rescaledKoornwinder τ (n : ℕ) θ))

/-- Explicit representation of `ddeNonlinearAction` directly in terms of
`Polynomial.rescaledKoornwinder` evaluations at $0$, $-\tau$, and $(-\tau, 0)$. -/
theorem ddeNonlinearAction_eq (F : ℝ → ℝ → ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    (y : Fin N → ℝ) :
    ddeNonlinearAction F hτ y =
      WithLp.toLp 2
        (0, F (∑ n : Fin N, y n * Polynomial.rescaledKoornwinder τ (n : ℕ) 0)
              (∑ n : Fin N, y n * Polynomial.rescaledKoornwinder τ (n : ℕ) (-τ))
              (∫ θ in (-τ)..0, ∑ n : Fin N, y n * Polynomial.rescaledKoornwinder τ (n : ℕ) θ)) := by
  rw [ddeNonlinearAction]
  simp only [WithLp.ofLp_snd, Polynomial.rescaledKoornwinderAugmented_snd,
    Polynomial.rescaledKoornwinder_zero_right]

/-- The interior function component of `ddeNonlinearAction` vanishes. -/
@[simp]
theorem ddeNonlinearAction_fst (F : ℝ → ℝ → ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    (y : Fin N → ℝ) :
    (ddeNonlinearAction F hτ y).fst = 0 := by
  rfl

/-- Right-endpoint scalar component of `ddeNonlinearAction`. -/
@[simp]
theorem ddeNonlinearAction_snd (F : ℝ → ℝ → ℝ → ℝ) {τ : ℝ} (hτ : 0 < τ) {N : ℕ}
    (y : Fin N → ℝ) :
    (ddeNonlinearAction F hτ y).snd =
      F (∑ n : Fin N, y n * Polynomial.rescaledKoornwinder τ (n : ℕ) 0)
        (∑ n : Fin N, y n * Polynomial.rescaledKoornwinder τ (n : ℕ) (-τ))
        (∫ θ in (-τ)..0, ∑ n : Fin N, y n * Polynomial.rescaledKoornwinder τ (n : ℕ) θ) := by
  rw [← WithLp.ofLp_snd, ddeNonlinearAction_eq]

private theorem intervalIntegral_sum_fin {a b : ℝ} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hf : ∀ k, IntervalIntegrable (f k) volume a b) :
    (∫ θ in a..b, ∑ k : Fin m, f k θ) = ∑ k : Fin m, ∫ θ in a..b, f k θ := by
  have hrec : ∀ s : Finset (Fin m),
      (∫ θ in a..b, ∑ k ∈ s, f k θ) = (∑ k ∈ s, ∫ θ in a..b, f k θ) ∧
        IntervalIntegrable (fun θ ↦ ∑ k ∈ s, f k θ) volume a b := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons k s hks ih =>
      simp_rw [Finset.sum_cons]
      exact ⟨by rw [intervalIntegral.integral_add (hf k) ih.2, ih.1], (hf k).add ih.2⟩
  exact (hrec Finset.univ).1

/-- **Galerkin Projection Identity for the Linear Operator**: projecting the linear DDE mode action
`ddeBasisLinearAction a b c hτ j` onto the $i$-th basis mode
`Polynomial.rescaledKoornwinderAugmented hτ i` in $\mathcal{H}_\tau$ recovers the exact matrix
entry `gkLinearMatrix a b c τ N i j`. -/
theorem galerkin_inner_ddeBasisLinearAction {τ : ℝ} (hτ : 0 < τ) (a b c : ℝ) {N : ℕ}
    (i j : Fin N) :
    (1 / ‖Polynomial.rescaledKoornwinderAugmented hτ (i : ℕ)‖ ^ 2) *
        ⟪ddeBasisLinearAction a b c hτ (j : ℕ),
          Polynomial.rescaledKoornwinderAugmented hτ (i : ℕ)⟫_ℝ =
      gkLinearMatrix a b c τ N i j := by
  rw [Polynomial.norm_sq_rescaledKoornwinderAugmented hτ (i : ℕ),
    Polynomial.inner_rescaledKoornwinderSpace_eq hτ]
  have hae :
      (fun θ ↦ (ddeBasisLinearAction a b c hτ (j : ℕ)).ofLp.1 θ *
          (Polynomial.rescaledKoornwinderAugmented hτ (i : ℕ)).ofLp.1 θ)
        =ᵐ[Polynomial.rescaledDelayIcoMeasure τ]
          fun θ ↦ deriv (Polynomial.rescaledKoornwinder τ (j : ℕ)) θ *
            Polynomial.rescaledKoornwinder τ (i : ℕ) θ := by
    filter_upwards [coeFn_ddeBasisLinearAction_fst a b c hτ (j : ℕ),
      Polynomial.coeFn_rescaledKoornwinderAugmented_fst hτ (i : ℕ)] with θ h1 h2
    rw [h1, h2]
  have hint_eq :
      (1 / τ) *
          (∫ θ in Set.Ico (-τ) 0,
            (ddeBasisLinearAction a b c hτ (j : ℕ)).ofLp.1 θ *
              (Polynomial.rescaledKoornwinderAugmented hτ (i : ℕ)).ofLp.1 θ) =
        (1 / τ) *
          (∫ θ in (-τ)..0,
            deriv (Polynomial.rescaledKoornwinder τ (j : ℕ)) θ *
              Polynomial.rescaledKoornwinder τ (i : ℕ) θ) := by
    have hsmul1 :
        ∫ θ, (ddeBasisLinearAction a b c hτ (j : ℕ)).ofLp.1 θ *
            (Polynomial.rescaledKoornwinderAugmented hτ (i : ℕ)).ofLp.1 θ
            ∂(Polynomial.rescaledDelayIcoMeasure τ) =
          (1 / τ) *
            ∫ θ in Set.Ico (-τ) 0,
              (ddeBasisLinearAction a b c hτ (j : ℕ)).ofLp.1 θ *
                (Polynomial.rescaledKoornwinderAugmented hτ (i : ℕ)).ofLp.1 θ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    have hsmul2 :
        ∫ θ, deriv (Polynomial.rescaledKoornwinder τ (j : ℕ)) θ *
            Polynomial.rescaledKoornwinder τ (i : ℕ) θ
            ∂(Polynomial.rescaledDelayIcoMeasure τ) =
          (1 / τ) *
            ∫ θ in (-τ)..0,
              deriv (Polynomial.rescaledKoornwinder τ (j : ℕ)) θ *
                Polynomial.rescaledKoornwinder τ (i : ℕ) θ := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
        integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -τ ≤ 0)]
    rw [← hsmul1, ← hsmul2]
    exact integral_congr_ae hae
  have htrans :
      (1 / τ) *
          (∫ θ in (-τ)..0,
            deriv (Polynomial.rescaledKoornwinder τ (j : ℕ)) θ *
              Polynomial.rescaledKoornwinder τ (i : ℕ) θ) =
        (2 / τ) *
          ∑ k : Fin (j : ℕ),
            Polynomial.koornwinderDerivCoeff (j : ℕ) k *
              ((if (i : ℕ) = (k : ℕ) then Polynomial.koornwinderNormSq (i : ℕ) else 0) - 1) := by
    have hpt (θ : ℝ) :
        deriv (Polynomial.rescaledKoornwinder τ (j : ℕ)) θ *
            Polynomial.rescaledKoornwinder τ (i : ℕ) θ =
          (2 / τ) *
            ∑ k : Fin (j : ℕ),
              Polynomial.koornwinderDerivCoeff (j : ℕ) k *
                (Polynomial.rescaledKoornwinder τ (i : ℕ) θ *
                  Polynomial.rescaledKoornwinder τ (k : ℕ) θ) := by
      rw [Polynomial.deriv_rescaledKoornwinder hτ (j : ℕ) θ, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral_sum_fin
        (f := fun k θ ↦ Polynomial.koornwinderDerivCoeff (j : ℕ) k *
          (Polynomial.rescaledKoornwinder τ (i : ℕ) θ *
            Polynomial.rescaledKoornwinder τ (k : ℕ) θ))
        (fun k ↦ (((continuous_rescaledKoornwinder τ (i : ℕ)).mul
          (continuous_rescaledKoornwinder τ (k : ℕ))).const_mul _).intervalIntegrable _ _),
      ← mul_assoc, mul_comm (1 / τ) (2 / τ), mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, ← mul_assoc,
      mul_comm (1 / τ) (Polynomial.koornwinderDerivCoeff (j : ℕ) k), mul_assoc,
      Polynomial.inv_mul_integral_rescaledKoornwinder_mul hτ (i : ℕ) (k : ℕ)]
  have hbnd :
      (ddeBasisLinearAction a b c hτ (j : ℕ)).ofLp.2 *
          (Polynomial.rescaledKoornwinderAugmented hτ (i : ℕ)).ofLp.2 =
        a + b * (Polynomial.koornwinderReal (j : ℕ)).eval (-1) +
          c * τ * (2 * (if (j : ℕ) = 0 then (1 : ℝ) else 0) - 1) := by
    rw [WithLp.ofLp_snd, ddeBasisLinearAction_snd, WithLp.ofLp_snd,
      Polynomial.rescaledKoornwinderAugmented_snd,
      mul_one, Polynomial.rescaledKoornwinder_zero_right, mul_one,
      Polynomial.rescaledKoornwinder_neg_self hτ.ne',
      Polynomial.integral_rescaledKoornwinder hτ]
    by_cases hj : (j : ℕ) = 0
    · simp [hj]; ring
    · simp [hj]
  rw [hint_eq, htrans, hbnd, gkLinearMatrix_apply]
  ring

/-- **Galerkin Projection Identity for the Nonlinear Operator**: projecting
`ddeNonlinearAction F hτ y` onto the $j$-th basis mode
`Polynomial.rescaledKoornwinderAugmented hτ j` in $\mathcal{H}_\tau$ recovers the exact nonlinear
component `gkNonlinearMap F τ y j`. -/
theorem galerkin_inner_ddeNonlinearAction {τ : ℝ} (hτ : 0 < τ) (F : ℝ → ℝ → ℝ → ℝ) {N : ℕ}
    (y : Fin N → ℝ) (j : Fin N) :
    (1 / ‖Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)‖ ^ 2) *
        ⟪ddeNonlinearAction F hτ y,
          Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)⟫_ℝ =
      gkNonlinearMap F τ y j := by
  rw [Polynomial.norm_sq_rescaledKoornwinderAugmented hτ (j : ℕ), WithLp.prod_inner_apply,
    WithLp.ofLp_fst, ddeNonlinearAction_fst, inner_zero_left, zero_add,
    WithLp.ofLp_snd, ddeNonlinearAction_snd,
    WithLp.ofLp_snd, Polynomial.rescaledKoornwinderAugmented_snd, RCLike.inner_apply,
    conj_trivial, one_mul, gkNonlinearMap_apply]
  congr 2
  · simp
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Polynomial.rescaledKoornwinder_neg_self hτ.ne']
  · rw [intervalIntegral_sum_fin fun n ↦
      ((continuous_rescaledKoornwinder τ (n : ℕ)).const_mul (y n)).intervalIntegrable _ _]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, Polynomial.integral_rescaledKoornwinder hτ, mul_comm]

/-- **Variational Galerkin Orthogonality Equivalence**: for $\tau > 0$, a trajectory
$y : \mathbb{R} \to \mathbb{R}^N$ satisfies the GK ODE
$\frac{\mathrm{d}y}{\mathrm{d}t}(t) = A_N(\tau) y(t) + F_N(y(t), \tau)$ at time $t$ if and only if
$y$ is differentiable at $t$ and the $\mathcal{H}_\tau$-residual of the $N$-mode ansatz is
orthogonal to every test mode $\mathcal{K}_j^\tau$ ($0 \le j < N$). -/
theorem hasDerivAt_gkVectorField_iff_galerkin_orthogonality {τ : ℝ} (hτ : 0 < τ)
    (a b c : ℝ) (F : ℝ → ℝ → ℝ → ℝ) {N : ℕ} (y : ℝ → Fin N → ℝ) (t : ℝ) :
    HasDerivAt y (gkVectorField a b c τ F (y t)) t ↔
      DifferentiableAt ℝ y t ∧
        ∀ j : Fin N,
          ⟪∑ n : Fin N,
              deriv (fun r ↦ y r n) t • Polynomial.rescaledKoornwinderAugmented hτ (n : ℕ) -
            (∑ n : Fin N, y t n • ddeBasisLinearAction a b c hτ (n : ℕ) +
              ddeNonlinearAction F hτ (y t)),
            Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)⟫_ℝ = 0 := by
  have hproj (j : Fin N) :
      ⟪∑ n : Fin N,
          deriv (fun r ↦ y r n) t • Polynomial.rescaledKoornwinderAugmented hτ (n : ℕ) -
        (∑ n : Fin N, y t n • ddeBasisLinearAction a b c hτ (n : ℕ) +
          ddeNonlinearAction F hτ (y t)),
        Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)⟫_ℝ =
        Polynomial.koornwinderNormSq (j : ℕ) *
          (deriv (fun r ↦ y r j) t - gkVectorField a b c τ F (y t) j) := by
    have hnorm_ne : Polynomial.koornwinderNormSq (j : ℕ) ≠ 0 :=
      (Polynomial.koornwinderNormSq_pos (j : ℕ)).ne'
    have h1 :
        ⟪∑ n : Fin N,
            deriv (fun r ↦ y r n) t • Polynomial.rescaledKoornwinderAugmented hτ (n : ℕ),
          Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)⟫_ℝ =
          Polynomial.koornwinderNormSq (j : ℕ) * deriv (fun r ↦ y r j) t := by
      rw [sum_inner]
      have hterm (n : Fin N) :
          ⟪deriv (fun r ↦ y r n) t • Polynomial.rescaledKoornwinderAugmented hτ (n : ℕ),
            Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)⟫_ℝ =
            if n = j then
              Polynomial.koornwinderNormSq (j : ℕ) * deriv (fun r ↦ y r j) t
            else 0 := by
        rw [real_inner_smul_left, Polynomial.inner_rescaledKoornwinderAugmented hτ (n : ℕ) (j : ℕ)]
        by_cases hnj : n = j
        · subst hnj; simp [mul_comm]
        · have hval : (n : ℕ) ≠ (j : ℕ) := Fin.val_ne_of_ne hnj
          simp [hnj, hval]
      simp_rw [hterm]
      simp
    have h2 :
        ⟪∑ n : Fin N, y t n • ddeBasisLinearAction a b c hτ (n : ℕ),
          Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)⟫_ℝ =
          Polynomial.koornwinderNormSq (j : ℕ) * (gkLinearMatrix a b c τ N *ᵥ y t) j := by
      rw [sum_inner, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hlin := galerkin_inner_ddeBasisLinearAction hτ a b c j n
      rw [Polynomial.norm_sq_rescaledKoornwinderAugmented hτ (j : ℕ)] at hlin
      have hlin' :
          ⟪ddeBasisLinearAction a b c hτ (n : ℕ),
            Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)⟫_ℝ =
            Polynomial.koornwinderNormSq (j : ℕ) * gkLinearMatrix a b c τ N j n := by
        rw [← hlin, ← mul_assoc, mul_one_div_cancel hnorm_ne, one_mul]
      rw [real_inner_smul_left, hlin']
      ring
    have h3 :
        ⟪ddeNonlinearAction F hτ (y t),
          Polynomial.rescaledKoornwinderAugmented hτ (j : ℕ)⟫_ℝ =
          Polynomial.koornwinderNormSq (j : ℕ) * gkNonlinearMap F τ (y t) j := by
      have hnl := galerkin_inner_ddeNonlinearAction hτ F (y t) j
      rw [Polynomial.norm_sq_rescaledKoornwinderAugmented hτ (j : ℕ)] at hnl
      rw [← hnl, ← mul_assoc, mul_one_div_cancel hnorm_ne, one_mul]
    rw [inner_sub_left, inner_add_left, h1, h2, h3, gkVectorField_apply]
    ring
  simp_rw [hproj]
  constructor
  · intro hy
    refine ⟨hy.differentiableAt, fun j ↦ ?_⟩
    rw [(hasDerivAt_pi.mp hy j).deriv, sub_self, mul_zero]
  · rintro ⟨hd, horth⟩
    rw [hasDerivAt_pi]
    intro j
    have hzero := (mul_eq_zero.mp (horth j)).resolve_left
      (Polynomial.koornwinderNormSq_pos (j : ℕ)).ne'
    rw [← sub_eq_zero.mp hzero]
    exact (differentiableAt_pi.mp hd j).hasDerivAt

end GalerkinProjection

/-! ### 4. Smoothness and Local ODE Existence (Picard–Lindelöf) -/

section LocalExistence

/-- If the scalar DDE nonlinearity $F : \mathbb{R}^3 \to \mathbb{R}$ is $C^k$, then the
$N$-dimensional GK vector field `gkVectorField a b c τ F` is $C^k$ on `Fin N → ℝ`. -/
theorem contDiff_gkVectorField (a b c τ : ℝ) {F : ℝ → ℝ → ℝ → ℝ} {k : WithTop ℕ∞}
    (hF : ContDiff ℝ k (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)) {N : ℕ} :
    ContDiff ℝ k (gkVectorField a b c τ F (N := N)) := by
  rw [contDiff_pi]
  intro j
  have hproj (n : Fin N) : ContDiff ℝ k (fun y : Fin N → ℝ ↦ y n) :=
    contDiff_apply ℝ (fun _ : Fin N ↦ ℝ) n
  have hlin : ContDiff ℝ k (fun y : Fin N → ℝ ↦ (gkLinearMatrix a b c τ N *ᵥ y) j) := by
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiff.sum fun n _ ↦ contDiff_const.mul (hproj n)
  have hu1 : ContDiff ℝ k (fun y : Fin N → ℝ ↦ ∑ n : Fin N, y n) :=
    ContDiff.sum fun n _ ↦ hproj n
  have hu2 : ContDiff ℝ k
      (fun y : Fin N → ℝ ↦
        ∑ n : Fin N, y n * (Polynomial.koornwinderReal (n : ℕ)).eval (-1)) :=
    ContDiff.sum fun n _ ↦ (hproj n).mul contDiff_const
  have hu3 : ContDiff ℝ k
      (fun y : Fin N → ℝ ↦ ∑ n : Fin N, (if (n : ℕ) = 0 then τ else -τ) * y n) :=
    ContDiff.sum fun n _ ↦ contDiff_const.mul (hproj n)
  have hnl : ContDiff ℝ k (fun y : Fin N → ℝ ↦ gkNonlinearMap F τ y j) := by
    simp only [gkNonlinearMap_apply]
    exact contDiff_const.mul (hF.comp (hu1.prodMk (hu2.prodMk hu3)))
  exact hlin.add hnl

/-- **Picard–Lindelöf Local Existence for the GK ODE**: if the scalar DDE nonlinearity $F$ is
$C^1$, then for every initial time $t_0 \in \mathbb{R}$ and initial modal state
$y_0 \in \mathbb{R}^N$, there exist $\varepsilon > 0$ and a trajectory
$y : \mathbb{R} \to \mathbb{R}^N$ with $y(t_0) = y_0$ solving
$\frac{\mathrm{d}y}{\mathrm{d}t}(t) = A_N(\tau) y(t) + F_N(y(t), \tau)$ on
$(t_0 - \varepsilon, t_0 + \varepsilon)$. -/
theorem exists_hasDerivAt_gkVectorField_Ioo (a b c τ : ℝ) {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)) {N : ℕ}
    (t₀ : ℝ) (y₀ : Fin N → ℝ) :
    ∃ ε > 0, ∃ y : ℝ → Fin N → ℝ,
      y t₀ = y₀ ∧
        ∀ t ∈ Set.Ioo (t₀ - ε) (t₀ + ε), HasDerivAt y (gkVectorField a b c τ F (y t)) t := by
  obtain ⟨y, hy0, ε, hε, hy⟩ :=
    ((contDiff_gkVectorField a b c τ hF).contDiffAt (x := y₀))
      |>.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀
  exact ⟨ε, hε, y, hy0, hy⟩

/-- Local existence of simultaneous compact and analytic GK solutions on an open neighborhood
$(t_0 - \varepsilon, t_0 + \varepsilon)$ of any initial condition $(t_0, y_0)$ when $F$ is $C^1$. -/
theorem exists_isGkAnalyticSolution_Ioo (a b c τ : ℝ) {F : ℝ → ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 1 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)) {N : ℕ}
    (t₀ : ℝ) (y₀ : Fin N → ℝ) :
    ∃ ε > 0, ∃ y : ℝ → Fin N → ℝ,
      y t₀ = y₀ ∧
        IsGkCompactSolution a b c τ F (Set.Ioo (t₀ - ε) (t₀ + ε)) y ∧
        IsGkAnalyticSolution a b c τ F (Set.Ioo (t₀ - ε) (t₀ + ε)) y := by
  obtain ⟨ε, hε, y, hy0, hy⟩ := exists_hasDerivAt_gkVectorField_Ioo a b c τ hF t₀ y₀
  have hcomp : IsGkCompactSolution a b c τ F (Set.Ioo (t₀ - ε) (t₀ + ε)) y :=
    (isGkCompactSolution_iff_hasDerivAt_of_isOpen a b c τ F isOpen_Ioo y).mpr hy
  exact ⟨ε, hε, y, hy0, hcomp,
    (isGkAnalyticSolution_iff_isGkCompactSolution a b c τ F _ y).mpr hcomp⟩

end LocalExistence

end Papers.arxiv_2304_02228
