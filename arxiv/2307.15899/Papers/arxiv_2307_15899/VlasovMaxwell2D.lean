module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Crouseilles, Xue Hong, "Exponential
   DG methods for Vlasov equations", arXiv:2307.15899, https://arxiv.org/abs/2307.15899.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_15899.DGMatrix
public import Papers.arxiv_2307_15899.LawsonCore

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# 2dx-2dv Vlasov–Maxwell Schemes: DG and Fourier Discretizations (Section 4)

Formalization of Section 4 of Nicolas Crouseilles and Xue Hong, *Exponential DG methods for
Vlasov equations* (`arXiv:2307.15899`):

1. **Section 4.1 (2dx-2dv DG Vlasov–Maxwell)**:
   - Tensor-product 2D DG differentiation operators `dg2DOpX` ($I_y \otimes A^x$),
     `dg2DOpY` ($A^y \otimes I_x$), and kernel-complement projection
     `dg2DProj` ($\mathbf{P} = (I_y - \Pi_y) \otimes (I_x - \Pi_x)$), with commutation laws.
   - Semi-discrete 2dx-2dv DG ODE system `IsSemiDiscreteDG2DSol` (eq. (1360)) and
     **Proposition 6** (`proposition6_dg2D_poisson`, L1391–1420): preservation of the discrete
     2D Poisson equation
     $(I_y \otimes A^x)\mathbf{E}_1(t) + (A^y \otimes I_x)\mathbf{E}_2(t)
       = -\Delta v_1 \Delta v_2 \sum_{j_1, j_2} \mathbf{P}\mathbf{f}_{j_1,j_2}(t)$.
   - Kronecker-sum transport exponential (`dg2D_transport_eq_kroneckerSum`,
     `exp_dg2D_transport_eq_kronecker`) and vectorization formulas
     (`exp_dg2D_transport_mulVec_vec`, `exp_dg2D_transport_mulVec_vec_transpose`, eq. `vec_kron`).
2. **Section 4.2 (2dx-2dv Fourier Vlasov–Maxwell)**:
   - Semi-discrete 2dx-2dv Fourier ODE system `IsSemiDiscreteFourier2DSol` (eq. (1490)) and
     **Proposition 7** (`proposition7_fourier2D_poisson`, L1505–1525): preservation of the
     semi-discrete Fourier Poisson equation
     $i k_x \hat{E}_1(t) + i k_y \hat{E}_2(t)
       = \Delta v_1 \Delta v_2 \sum_{j_1,j_2} \hat{f}_{j_1,j_2}(t)$.
   - Explicit $3 \times 3$ homogeneous 2D Maxwell exponential `exp_maxwell2DMatrix` (L1615–1630)
     and its discrete divergence invariance `maxwell2DExp_divergence_invariant` (L1703–1705).
   - Full linear block operator `fourier2DLinearMatrix` ($L$, eq. `def_L_2Dfourier`, L1535–1549),
     explicit Duhamel-integral block characterization of $\exp(\Delta t\, L)$ (L1634–1706), and
     **Proposition 8** (`proposition8_fourier2D_lawsonEuler`, `proposition8_fourier2D_lawsonRK`,
     `proposition8_fourier2D_lawsonRK_CD4`, L1588–1723): preservation of the discrete 2D Fourier
     Poisson equation by Lawson Euler and every explicit $s$-stage Lawson Runge–Kutta scheme.

## Main declarations

- `DG2DIdx`, `dg2DOpX`, `dg2DOpY`, `dg2DProj`, `commute_dg2DOpX_dg2DOpY`,
  `dg2DOpX_mul_dg2DProj`, `dg2DOpY_mul_dg2DProj`
- `IsSemiDiscreteDG2DSol`, `proposition6_dg2D_poisson`
- `dg2D_transport_eq_kroneckerSum`, `exp_dg2D_transport_eq_kronecker`,
  `exp_dg2D_transport_mulVec_vec`, `exp_dg2D_transport_mulVec_vec_transpose`
- `IsSemiDiscreteFourier2DSol`, `proposition7_fourier2D_poisson`
- `maxwell2DMatrix`, `maxwell2DExp`, `exp_maxwell2DMatrix`, `maxwell2DExp_divergence_invariant`
- `Fourier2DIdx`, `fourier2DLinearMatrix`, `fourier2DPoissonResidual`,
  `fourier2DPoissonResidual_linear_eq_zero`, `exp_fourier2DLinearMatrix_dist`,
  `exp_fourier2DLinearMatrix_fieldVec_duhamel`, `fourier2D_duhamel_poisson_identity`
- `fourier2DNonlinear`, `proposition8_fourier2D_lawsonEuler`,
  `proposition8_fourier2D_lawsonRK`, `proposition8_fourier2D_lawsonRK_CD4`

## Source correspondence

`exponentialDG.tex` (`arXiv:2307.15899`):
- Section 4.1: eq. `\eqref{fDG2D}`–`\eqref{eq:model_DG2Dx}` (L1352–1374), Proposition 6
  `\label{pro_DG2D_poisson}` (L1391–1420), Kronecker-sum transport and eq. `\eqref{vec_kron}`
  (L1421–1461).
- Section 4.2: eq. `\eqref{eq:model_fourier2dx}` and Proposition 7 (L1485–1525), eq.
  `\eqref{ULU2d}`–`\eqref{def_L_2Dfourier}` (L1527–1575), eq. `\eqref{lawson_fourier2D}` and
  Proposition 8 with $\exp(t \mathcal{J})$ and Duhamel block analysis (L1577–1723).
-/

namespace Papers.arxiv_2307_15899

open Matrix MeasureTheory
open scoped Kronecker

public section

noncomputable section

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) : P i := by
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma hasDerivAt_mulVec_real {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) {g : ℝ → ι → ℝ} {g' : ι → ℝ} {t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ M *ᵥ g s) (M *ᵥ g') t := by
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
    ⟨Matrix.mulVecLin M, LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin M)⟩
  exact L.hasFDerivAt.comp_hasDerivAt t hg

private lemma hasDerivAt_ofReal_cos_mul (r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.cos (s * r) : ℂ)) (-(r : ℂ) * (Real.sin (t * r) : ℂ)) t := by
  have hmul : HasDerivAt (fun s : ℝ ↦ s * r) r t := by simpa using (hasDerivAt_id t).mul_const r
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.cos (s * r)) (-Real.sin (t * r) * r) t := hmul.cos
  have h2 : HasDerivAt (fun s : ℝ ↦ (Real.cos (s * r) : ℂ)) ((-Real.sin (t * r) * r : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
  refine h2.congr_deriv ?_
  rw [Complex.ofReal_mul, Complex.ofReal_neg]; ring

private lemma hasDerivAt_ofReal_sin_mul (r t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (Real.sin (s * r) : ℂ)) ((r : ℂ) * (Real.cos (t * r) : ℂ)) t := by
  have hmul : HasDerivAt (fun s : ℝ ↦ s * r) r t := by simpa using (hasDerivAt_id t).mul_const r
  have h1 : HasDerivAt (fun s : ℝ ↦ Real.sin (s * r)) (Real.cos (t * r) * r) t := hmul.sin
  have h2 : HasDerivAt (fun s : ℝ ↦ (Real.sin (s * r) : ℂ)) ((Real.cos (t * r) * r : ℝ) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t h1
  refine h2.congr_deriv ?_
  rw [Complex.ofReal_mul]; ring

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun z : ℂ ↦ Complex.exp (c * z))
      (Complex.exp (c * (t : ℂ)) * c) (t : ℂ) := by
    have hmul : HasDerivAt (fun z : ℂ ↦ c * z) c (t : ℂ) := by
      simpa using (hasDerivAt_id (t : ℂ)).const_mul c
    exact (Complex.hasDerivAt_exp (c * (t : ℂ))).comp (t : ℂ) hmul
  convert h1.comp_ofReal using 1
  ring

/-! ### Part A: Section 4.1 — 2dx-2dv DG Vlasov–Maxwell (Proposition 6 and `vec_kron`) -/

/-! #### 1. 2D Tensor-Product DG Operators and Algebraic Identities -/

/-- Spatial index for the 2dx modal DG discretization ($y$-outer, $x$-inner Kronecker order
matching eq. `\eqref{fDG2D}` and `\eqref{eq:model_DG2Dx}`). -/
abbrev DG2DIdx (k Nx Ny : ℕ) :=
  (Fin Ny × Fin (k + 1)) × (Fin Nx × Fin (k + 1))

/-- 2D DG differentiation operator in $x$: $I_y \otimes A^x$. -/
def dg2DOpX (k Nx Ny : ℕ) [NeZero Nx] (dx : ℝ) :
    Matrix (DG2DIdx k Nx Ny) (DG2DIdx k Nx Ny) ℝ :=
  (1 : Matrix (Fin Ny × Fin (k + 1)) (Fin Ny × Fin (k + 1)) ℝ) ⊗ₖ dgMatrix k Nx dx

/-- Definitional unfolding of `dg2DOpX`. -/
lemma dg2DOpX_def (k Nx Ny : ℕ) [NeZero Nx] (dx : ℝ) :
    dg2DOpX k Nx Ny dx =
      (1 : Matrix (Fin Ny × Fin (k + 1)) (Fin Ny × Fin (k + 1)) ℝ) ⊗ₖ dgMatrix k Nx dx := by
  rfl

/-- 2D DG differentiation operator in $y$: $A^y \otimes I_x$. -/
def dg2DOpY (k Nx Ny : ℕ) [NeZero Ny] (dy : ℝ) :
    Matrix (DG2DIdx k Nx Ny) (DG2DIdx k Nx Ny) ℝ :=
  dgMatrix k Ny dy ⊗ₖ (1 : Matrix (Fin Nx × Fin (k + 1)) (Fin Nx × Fin (k + 1)) ℝ)

/-- Definitional unfolding of `dg2DOpY`. -/
lemma dg2DOpY_def (k Nx Ny : ℕ) [NeZero Ny] (dy : ℝ) :
    dg2DOpY k Nx Ny dy =
      dgMatrix k Ny dy ⊗ₖ (1 : Matrix (Fin Nx × Fin (k + 1)) (Fin Nx × Fin (k + 1)) ℝ) := by
  rfl

/-- 2D kernel-complement projection $\mathbf{P} = (I_y - \Pi_y) \otimes (I_x - \Pi_x)$. -/
def dg2DProj (k Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] :
    Matrix (DG2DIdx k Nx Ny) (DG2DIdx k Nx Ny) ℝ :=
  (1 - dgProjection k Ny) ⊗ₖ (1 - dgProjection k Nx)

/-- Definitional unfolding of `dg2DProj`. -/
lemma dg2DProj_def (k Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] :
    dg2DProj k Nx Ny = (1 - dgProjection k Ny) ⊗ₖ (1 - dgProjection k Nx) := by
  rfl

/-- Mixed product identity (L1413): $(A^y \otimes I_x)(I_y \otimes A^x) = A^y \otimes A^x$. -/
theorem dg2DOpY_mul_dg2DOpX_eq (k Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy : ℝ) :
    dg2DOpY k Nx Ny dy * dg2DOpX k Nx Ny dx = dgMatrix k Ny dy ⊗ₖ dgMatrix k Nx dx := by
  rw [dg2DOpY_def, dg2DOpX_def, ← Matrix.mul_kronecker_mul, mul_one, one_mul]

/-- Mixed product identity (L1414): $(I_y \otimes A^x)(A^y \otimes I_x) = A^y \otimes A^x$. -/
theorem dg2DOpX_mul_dg2DOpY_eq (k Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy : ℝ) :
    dg2DOpX k Nx Ny dx * dg2DOpY k Nx Ny dy = dgMatrix k Ny dy ⊗ₖ dgMatrix k Nx dx := by
  rw [dg2DOpX_def, dg2DOpY_def, ← Matrix.mul_kronecker_mul, one_mul, mul_one]

/-- Commutation of the 2D DG directional operators:
$(I_y \otimes A^x)(A^y \otimes I_x) = (A^y \otimes I_x)(I_y \otimes A^x)$. -/
theorem commute_dg2DOpX_dg2DOpY (k Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx dy : ℝ) :
    Commute (dg2DOpX k Nx Ny dx) (dg2DOpY k Nx Ny dy) :=
  (dg2DOpX_mul_dg2DOpY_eq k Nx Ny dx dy).trans (dg2DOpY_mul_dg2DOpX_eq k Nx Ny dx dy).symm

/-- Idempotence of the 2D projection: $\mathbf{P}^2 = \mathbf{P}$. -/
theorem dg2DProj_mul_self (k Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] :
    dg2DProj k Nx Ny * dg2DProj k Nx Ny = dg2DProj k Nx Ny := by
  have hidem : ∀ (N : ℕ) [NeZero N],
      (1 - dgProjection k N) * (1 - dgProjection k N) = 1 - dgProjection k N := fun N _ ↦ by
    simp only [Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, dgProjection_mul_self]
    abel
  rw [dg2DProj_def, ← Matrix.mul_kronecker_mul, hidem Ny, hidem Nx]

/-- Left product of `dg2DOpX` with `dg2DProj`:
$(I_y \otimes A^x)\mathbf{P} = (I_y - \Pi_y) \otimes A^x$. -/
theorem dg2DOpX_mul_dg2DProj_eq (k Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx : ℝ) :
    dg2DOpX k Nx Ny dx * dg2DProj k Nx Ny = (1 - dgProjection k Ny) ⊗ₖ dgMatrix k Nx dx := by
  rw [dg2DOpX_def, dg2DProj_def, ← Matrix.mul_kronecker_mul, one_mul, Matrix.mul_sub, mul_one,
    dgMatrix_mul_dgProjection, sub_zero]

/-- Right product of `dg2DProj` with `dg2DOpX`:
$\mathbf{P}(I_y \otimes A^x) = (I_y - \Pi_y) \otimes A^x$. -/
theorem dg2DProj_mul_dg2DOpX_eq (k Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx : ℝ) :
    dg2DProj k Nx Ny * dg2DOpX k Nx Ny dx = (1 - dgProjection k Ny) ⊗ₖ dgMatrix k Nx dx := by
  rw [dg2DProj_def, dg2DOpX_def, ← Matrix.mul_kronecker_mul, mul_one, Matrix.sub_mul, one_mul,
    dgProjection_mul_dgMatrix, sub_zero]

/-- Commutation of `dg2DOpX` with `dg2DProj`:
$(I_y \otimes A^x)\mathbf{P} = \mathbf{P}(I_y \otimes A^x)$. -/
theorem dg2DOpX_mul_dg2DProj (k Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dx : ℝ) :
    dg2DOpX k Nx Ny dx * dg2DProj k Nx Ny = dg2DProj k Nx Ny * dg2DOpX k Nx Ny dx :=
  (dg2DOpX_mul_dg2DProj_eq k Nx Ny dx).trans (dg2DProj_mul_dg2DOpX_eq k Nx Ny dx).symm

/-- Left product of `dg2DOpY` with `dg2DProj`:
$(A^y \otimes I_x)\mathbf{P} = A^y \otimes (I_x - \Pi_x)$. -/
theorem dg2DOpY_mul_dg2DProj_eq (k Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dy : ℝ) :
    dg2DOpY k Nx Ny dy * dg2DProj k Nx Ny = dgMatrix k Ny dy ⊗ₖ (1 - dgProjection k Nx) := by
  rw [dg2DOpY_def, dg2DProj_def, ← Matrix.mul_kronecker_mul, one_mul, Matrix.mul_sub, mul_one,
    dgMatrix_mul_dgProjection, sub_zero]

/-- Right product of `dg2DProj` with `dg2DOpY`:
$\mathbf{P}(A^y \otimes I_x) = A^y \otimes (I_x - \Pi_x)$. -/
theorem dg2DProj_mul_dg2DOpY_eq (k Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dy : ℝ) :
    dg2DProj k Nx Ny * dg2DOpY k Nx Ny dy = dgMatrix k Ny dy ⊗ₖ (1 - dgProjection k Nx) := by
  rw [dg2DProj_def, dg2DOpY_def, ← Matrix.mul_kronecker_mul, mul_one, Matrix.sub_mul, one_mul,
    dgProjection_mul_dgMatrix, sub_zero]

/-- Commutation of `dg2DOpY` with `dg2DProj`:
$(A^y \otimes I_x)\mathbf{P} = \mathbf{P}(A^y \otimes I_x)$. -/
theorem dg2DOpY_mul_dg2DProj (k Nx Ny : ℕ) [NeZero Nx] [NeZero Ny] (dy : ℝ) :
    dg2DOpY k Nx Ny dy * dg2DProj k Nx Ny = dg2DProj k Nx Ny * dg2DOpY k Nx Ny dy :=
  (dg2DOpY_mul_dg2DProj_eq k Nx Ny dy).trans (dg2DProj_mul_dg2DOpY_eq k Nx Ny dy).symm

/-! #### 2. Semi-Discrete 2dx-2dv DG System and Proposition 6 -/

/-- Semi-discrete 2dx-2dv DG Vlasov–Maxwell ODE system (eq. `\eqref{eq:model_DG2Dx}`, L1359–1371)
for time-dependent modal coefficient curves $(\mathbf{f}_{j_1,j_2}, \mathbf{B}, \mathbf{E}_1,
\mathbf{E}_2)$ and discrete nonlinear forcing `nonlin`. -/
structure IsSemiDiscreteDG2DSol {k Nx Ny Nv1 Nv2 : ℕ} [NeZero Nx] [NeZero Ny]
    (dx dy dv1 dv2 : ℝ) (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (f : ℝ → Fin Nv1 → Fin Nv2 → DG2DIdx k Nx Ny → ℝ)
    (B E1 E2 : ℝ → DG2DIdx k Nx Ny → ℝ)
    (nonlin : ℝ → Fin Nv1 → Fin Nv2 → DG2DIdx k Nx Ny → ℝ) : Prop where
  /-- Vlasov transport-acceleration equation for each velocity node $(j_1, j_2)$. -/
  deriv_f : ∀ (t : ℝ) (j1 : Fin Nv1) (j2 : Fin Nv2),
    HasDerivAt (fun s ↦ f s j1 j2)
      (v1 j1 • (dg2DOpX k Nx Ny dx *ᵥ f t j1 j2) +
        v2 j2 • (dg2DOpY k Nx Ny dy *ᵥ f t j1 j2) - nonlin t j1 j2) t
  /-- Faraday law for $\mathbf{B}$. -/
  deriv_B : ∀ t : ℝ,
    HasDerivAt B (-(dg2DOpY k Nx Ny dy *ᵥ E1 t) + dg2DOpX k Nx Ny dx *ᵥ E2 t) t
  /-- First Ampère–Maxwell equation for $\mathbf{E}_1$. -/
  deriv_E1 : ∀ t : ℝ,
    HasDerivAt E1
      (-(dg2DOpY k Nx Ny dy *ᵥ B t) -
        (dv1 * dv2) • ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
          v1 j1 • (dg2DProj k Nx Ny *ᵥ f t j1 j2)) t
  /-- Second Ampère–Maxwell equation for $\mathbf{E}_2$. -/
  deriv_E2 : ∀ t : ℝ,
    HasDerivAt E2
      (dg2DOpX k Nx Ny dx *ᵥ B t -
        (dv1 * dv2) • ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
          v2 j2 • (dg2DProj k Nx Ny *ᵥ f t j1 j2)) t

/-- **Proposition 6** (`\label{pro_DG2D_poisson}`, L1391–1420): the semi-discrete 2dx-2dv DG
Vlasov–Maxwell system with conservative nonlinear forcing ($\sum_{j_1,j_2} \mathrm{nonlin} = 0$)
preserves the discrete 2D Poisson equation
$(I_y \otimes A^x)\mathbf{E}_1(t) + (A^y \otimes I_x)\mathbf{E}_2(t)
  = -\Delta v_1 \Delta v_2 \sum_{j_1,j_2} \mathbf{P}\mathbf{f}_{j_1,j_2}(t)$
for all $t \in \mathbb{R}$ whenever it holds at $t = 0$. -/
theorem proposition6_dg2D_poisson {k Nx Ny Nv1 Nv2 : ℕ} [NeZero Nx] [NeZero Ny]
    (dx dy dv1 dv2 : ℝ) (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (f : ℝ → Fin Nv1 → Fin Nv2 → DG2DIdx k Nx Ny → ℝ)
    (B E1 E2 : ℝ → DG2DIdx k Nx Ny → ℝ)
    (nonlin : ℝ → Fin Nv1 → Fin Nv2 → DG2DIdx k Nx Ny → ℝ)
    (hsol : IsSemiDiscreteDG2DSol dx dy dv1 dv2 v1 v2 f B E1 E2 nonlin)
    (hcons : ∀ t : ℝ, ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, nonlin t j1 j2 = 0)
    (hinit : dg2DOpX k Nx Ny dx *ᵥ E1 0 + dg2DOpY k Nx Ny dy *ᵥ E2 0 =
      -((dv1 * dv2) • ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, dg2DProj k Nx Ny *ᵥ f 0 j1 j2))
    (t : ℝ) :
    dg2DOpX k Nx Ny dx *ᵥ E1 t + dg2DOpY k Nx Ny dy *ᵥ E2 t =
      -((dv1 * dv2) • ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, dg2DProj k Nx Ny *ᵥ f t j1 j2) := by
  let G : ℝ → DG2DIdx k Nx Ny → ℝ := fun s ↦
    dg2DOpX k Nx Ny dx *ᵥ E1 s + dg2DOpY k Nx Ny dy *ᵥ E2 s +
      (dv1 * dv2) • ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, dg2DProj k Nx Ny *ᵥ f s j1 j2
  have hGderiv : ∀ s : ℝ, HasDerivAt G 0 s := by
    intro s
    have hE1 : HasDerivAt (fun u ↦ dg2DOpX k Nx Ny dx *ᵥ E1 u)
        (dg2DOpX k Nx Ny dx *ᵥ
          (-(dg2DOpY k Nx Ny dy *ᵥ B s) -
            (dv1 * dv2) • ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
              v1 j1 • (dg2DProj k Nx Ny *ᵥ f s j1 j2))) s :=
      hasDerivAt_mulVec_real (dg2DOpX k Nx Ny dx) (hsol.deriv_E1 s)
    have hE2 : HasDerivAt (fun u ↦ dg2DOpY k Nx Ny dy *ᵥ E2 u)
        (dg2DOpY k Nx Ny dy *ᵥ
          (dg2DOpX k Nx Ny dx *ᵥ B s -
            (dv1 * dv2) • ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
              v2 j2 • (dg2DProj k Nx Ny *ᵥ f s j1 j2))) s :=
      hasDerivAt_mulVec_real (dg2DOpY k Nx Ny dy) (hsol.deriv_E2 s)
    have hf : HasDerivAt
        (fun u ↦ (dv1 * dv2) • ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, dg2DProj k Nx Ny *ᵥ f u j1 j2)
        ((dv1 * dv2) • ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
          dg2DProj k Nx Ny *ᵥ
            (v1 j1 • (dg2DOpX k Nx Ny dx *ᵥ f s j1 j2) +
              v2 j2 • (dg2DOpY k Nx Ny dy *ᵥ f s j1 j2) - nonlin s j1 j2)) s := by
      refine HasDerivAt.const_smul (dv1 * dv2) ?_
      refine HasDerivAt.fun_sum fun j1 _ ↦ HasDerivAt.fun_sum fun j2 _ ↦ ?_
      exact hasDerivAt_mulVec_real (dg2DProj k Nx Ny) (hsol.deriv_f s j1 j2)
    have htot := (hE1.add hE2).add hf
    have hzero :
        dg2DOpX k Nx Ny dx *ᵥ
            (-(dg2DOpY k Nx Ny dy *ᵥ B s) -
              (dv1 * dv2) • ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
                v1 j1 • (dg2DProj k Nx Ny *ᵥ f s j1 j2)) +
          dg2DOpY k Nx Ny dy *ᵥ
            (dg2DOpX k Nx Ny dx *ᵥ B s -
              (dv1 * dv2) • ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
                v2 j2 • (dg2DProj k Nx Ny *ᵥ f s j1 j2)) +
          (dv1 * dv2) • ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
            dg2DProj k Nx Ny *ᵥ
              (v1 j1 • (dg2DOpX k Nx Ny dx *ᵥ f s j1 j2) +
                v2 j2 • (dg2DOpY k Nx Ny dy *ᵥ f s j1 j2) - nonlin s j1 j2) = 0 := by
      have hB : dg2DOpX k Nx Ny dx *ᵥ (-(dg2DOpY k Nx Ny dy *ᵥ B s)) +
          dg2DOpY k Nx Ny dy *ᵥ (dg2DOpX k Nx Ny dx *ᵥ B s) = 0 := by
        rw [Matrix.mulVec_neg, mulVec_mulVec, mulVec_mulVec,
          (commute_dg2DOpX_dg2DOpY k Nx Ny dx dy).eq, neg_add_cancel]
      have hXsum : dg2DOpX k Nx Ny dx *ᵥ
          ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, v1 j1 • (dg2DProj k Nx Ny *ᵥ f s j1 j2) =
          ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
            v1 j1 • (dg2DProj k Nx Ny *ᵥ (dg2DOpX k Nx Ny dx *ᵥ f s j1 j2)) := by
        calc dg2DOpX k Nx Ny dx *ᵥ
              ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, v1 j1 • (dg2DProj k Nx Ny *ᵥ f s j1 j2)
            = ∑ j1 : Fin Nv1, dg2DOpX k Nx Ny dx *ᵥ
                ∑ j2 : Fin Nv2, v1 j1 • (dg2DProj k Nx Ny *ᵥ f s j1 j2) :=
              map_sum (Matrix.mulVecLin (dg2DOpX k Nx Ny dx)) _ _
          _ = ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
                dg2DOpX k Nx Ny dx *ᵥ (v1 j1 • (dg2DProj k Nx Ny *ᵥ f s j1 j2)) :=
              Finset.sum_congr rfl fun j1 _ ↦
                map_sum (Matrix.mulVecLin (dg2DOpX k Nx Ny dx)) _ _
          _ = ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
                v1 j1 • (dg2DProj k Nx Ny *ᵥ (dg2DOpX k Nx Ny dx *ᵥ f s j1 j2)) := by
              refine Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ ?_
              rw [Matrix.mulVec_smul, mulVec_mulVec, dg2DOpX_mul_dg2DProj, ← mulVec_mulVec]
      have hYsum : dg2DOpY k Nx Ny dy *ᵥ
          ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, v2 j2 • (dg2DProj k Nx Ny *ᵥ f s j1 j2) =
          ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
            v2 j2 • (dg2DProj k Nx Ny *ᵥ (dg2DOpY k Nx Ny dy *ᵥ f s j1 j2)) := by
        calc dg2DOpY k Nx Ny dy *ᵥ
              ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, v2 j2 • (dg2DProj k Nx Ny *ᵥ f s j1 j2)
            = ∑ j1 : Fin Nv1, dg2DOpY k Nx Ny dy *ᵥ
                ∑ j2 : Fin Nv2, v2 j2 • (dg2DProj k Nx Ny *ᵥ f s j1 j2) :=
              map_sum (Matrix.mulVecLin (dg2DOpY k Nx Ny dy)) _ _
          _ = ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
                dg2DOpY k Nx Ny dy *ᵥ (v2 j2 • (dg2DProj k Nx Ny *ᵥ f s j1 j2)) :=
              Finset.sum_congr rfl fun j1 _ ↦
                map_sum (Matrix.mulVecLin (dg2DOpY k Nx Ny dy)) _ _
          _ = ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
                v2 j2 • (dg2DProj k Nx Ny *ᵥ (dg2DOpY k Nx Ny dy *ᵥ f s j1 j2)) := by
              refine Finset.sum_congr rfl fun j1 _ ↦ Finset.sum_congr rfl fun j2 _ ↦ ?_
              rw [Matrix.mulVec_smul, mulVec_mulVec, dg2DOpY_mul_dg2DProj, ← mulVec_mulVec]
      have hNsum : ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, dg2DProj k Nx Ny *ᵥ nonlin s j1 j2 = 0 := by
        have hlin : dg2DProj k Nx Ny *ᵥ ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, nonlin s j1 j2 =
            ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, dg2DProj k Nx Ny *ᵥ nonlin s j1 j2 := by
          calc dg2DProj k Nx Ny *ᵥ ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, nonlin s j1 j2
              = ∑ j1 : Fin Nv1, dg2DProj k Nx Ny *ᵥ ∑ j2 : Fin Nv2, nonlin s j1 j2 :=
                map_sum (Matrix.mulVecLin (dg2DProj k Nx Ny)) _ _
            _ = ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, dg2DProj k Nx Ny *ᵥ nonlin s j1 j2 :=
                Finset.sum_congr rfl fun j1 _ ↦
                  map_sum (Matrix.mulVecLin (dg2DProj k Nx Ny)) _ _
        rw [← hlin, hcons s, Matrix.mulVec_zero]
      have hFsum :
          ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
            dg2DProj k Nx Ny *ᵥ
              (v1 j1 • (dg2DOpX k Nx Ny dx *ᵥ f s j1 j2) +
                v2 j2 • (dg2DOpY k Nx Ny dy *ᵥ f s j1 j2) - nonlin s j1 j2) =
          (∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
              v1 j1 • (dg2DProj k Nx Ny *ᵥ (dg2DOpX k Nx Ny dx *ᵥ f s j1 j2))) +
          (∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
              v2 j2 • (dg2DProj k Nx Ny *ᵥ (dg2DOpY k Nx Ny dy *ᵥ f s j1 j2))) := by
        simp_rw [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, Finset.sum_sub_distrib,
          Finset.sum_add_distrib]
        rw [hNsum, sub_zero]
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hXsum,
        hYsum, hFsum, smul_add]
      calc (dg2DOpX k Nx Ny dx *ᵥ -(dg2DOpY k Nx Ny dy *ᵥ B s) -
              (dv1 * dv2) • ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
                v1 j1 • (dg2DProj k Nx Ny *ᵥ (dg2DOpX k Nx Ny dx *ᵥ f s j1 j2))) +
            (dg2DOpY k Nx Ny dy *ᵥ (dg2DOpX k Nx Ny dx *ᵥ B s) -
              (dv1 * dv2) • ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
                v2 j2 • (dg2DProj k Nx Ny *ᵥ (dg2DOpY k Nx Ny dy *ᵥ f s j1 j2))) +
            ((dv1 * dv2) • ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
                v1 j1 • (dg2DProj k Nx Ny *ᵥ (dg2DOpX k Nx Ny dx *ᵥ f s j1 j2)) +
              (dv1 * dv2) • ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
                v2 j2 • (dg2DProj k Nx Ny *ᵥ (dg2DOpY k Nx Ny dy *ᵥ f s j1 j2)))
          = dg2DOpX k Nx Ny dx *ᵥ -(dg2DOpY k Nx Ny dy *ᵥ B s) +
              dg2DOpY k Nx Ny dy *ᵥ (dg2DOpX k Nx Ny dx *ᵥ B s) := by abel
        _ = 0 := hB
    rwa [hzero] at htot
  have hconst : G t = G 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hGderiv s).differentiableAt)
      (fun s ↦ (hGderiv s).deriv) t 0
  have hG0 : G 0 = 0 := by
    simp [G, hinit]
  have hGt : G t = 0 := hconst.trans hG0
  exact eq_neg_of_add_eq_zero_left hGt

/-! #### 3. Kronecker-Sum Transport Exponential and `vec` Identity (eq. `vec_kron`) -/

/-- Kronecker-sum representation of the 2D DG transport generator (L1426):
$v_1 (I_y \otimes A^x) + v_2 (A^y \otimes I_x) = (v_2 A^y) \oplus (v_1 A^x)$. -/
theorem dg2D_transport_eq_kroneckerSum (k Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (dx dy v1 v2 : ℝ) :
    v1 • dg2DOpX k Nx Ny dx + v2 • dg2DOpY k Nx Ny dy =
      Matrix.kroneckerSum (v2 • dgMatrix k Ny dy) (v1 • dgMatrix k Nx dx) := by
  rw [Matrix.kroneckerSum_def, dg2DOpX_def, dg2DOpY_def, Matrix.kronecker_smul,
    Matrix.smul_kronecker, add_comm]

/-- Kronecker-product factorization of the 2D DG transport exponential (L1435):
$\exp(t (v_1 (I_y \otimes A^x) + v_2 (A^y \otimes I_x)))
  = \exp((t v_2) A^y) \otimes \exp((t v_1) A^x)$. -/
theorem exp_dg2D_transport_eq_kronecker (k Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (dx dy v1 v2 t : ℝ) :
    NormedSpace.exp (t • (v1 • dg2DOpX k Nx Ny dx + v2 • dg2DOpY k Nx Ny dy)) =
      NormedSpace.exp ((t * v2) • dgMatrix k Ny dy) ⊗ₖ
        NormedSpace.exp ((t * v1) • dgMatrix k Nx dx) := by
  rw [dg2D_transport_eq_kroneckerSum, Matrix.exp_smul_kroneckerSum, smul_smul, smul_smul]

/-- Column-stacking `vec` form of the 2D transport exponential (eq. `\eqref{vec_kron}`, L1438–1444):
for $F_0 \in \mathbb{M}_{(k+1)N_x, (k+1)N_y}(\mathbb{R})$,
$\exp(t(v_1(I_y \otimes A^x) + v_2(A^y \otimes I_x)))\,\mathrm{vec}(F_0)
  = \mathrm{vec}(\exp(t v_1 A^x) F_0 \exp(t v_2 A^y)^T)$. -/
theorem exp_dg2D_transport_mulVec_vec (k Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (dx dy v1 v2 t : ℝ)
    (F0 : Matrix (Fin Nx × Fin (k + 1)) (Fin Ny × Fin (k + 1)) ℝ) :
    NormedSpace.exp (t • (v1 • dg2DOpX k Nx Ny dx + v2 • dg2DOpY k Nx Ny dy)) *ᵥ
        Matrix.vec F0 =
      Matrix.vec (NormedSpace.exp ((t * v1) • dgMatrix k Nx dx) * F0 *
        (NormedSpace.exp ((t * v2) • dgMatrix k Ny dy))ᵀ) := by
  rw [exp_dg2D_transport_eq_kronecker, Matrix.kronecker_mulVec_vec]

/-- Transpose-convention `vec` form matching eq. `\eqref{vec_kron}` (L1440):
for $G_0 = F_0^T \in \mathbb{M}_{(k+1)N_y, (k+1)N_x}(\mathbb{R})$,
$\exp(t(v_1(I_y \otimes A^x) + v_2(A^y \otimes I_x)))\,\mathrm{vec}(G_0^T)
  = \mathrm{vec}((\exp(t v_2 A^y) G_0 \exp(t v_1 (A^x)^T))^T)$. -/
theorem exp_dg2D_transport_mulVec_vec_transpose (k Nx Ny : ℕ) [NeZero Nx] [NeZero Ny]
    (dx dy v1 v2 t : ℝ)
    (G0 : Matrix (Fin Ny × Fin (k + 1)) (Fin Nx × Fin (k + 1)) ℝ) :
    NormedSpace.exp (t • (v1 • dg2DOpX k Nx Ny dx + v2 • dg2DOpY k Nx Ny dy)) *ᵥ
        Matrix.vec G0ᵀ =
      Matrix.vec (NormedSpace.exp ((t * v2) • dgMatrix k Ny dy) * G0 *
        NormedSpace.exp ((t * v1) • (dgMatrix k Nx dx)ᵀ))ᵀ := by
  rw [exp_dg2D_transport_mulVec_vec]
  congr 1
  rw [transpose_mul, transpose_mul, ← Matrix.exp_transpose ((t * v1) • (dgMatrix k Nx dx)ᵀ),
    transpose_smul, transpose_transpose, Matrix.mul_assoc]

/-! ### Part B: Section 4.2 — 2dx-2dv Fourier Vlasov–Maxwell (Propositions 7 and 8) -/

/-! #### 4. Semi-Discrete 2dx-2dv Fourier System and Proposition 7 -/

/-- Semi-discrete 2dx-2dv Fourier Vlasov–Maxwell ODE system (eq. `\eqref{eq:model_fourier2dx}`,
L1490–1499) at Fourier wave vector $(k_x, k_y)$ (with vanishing spatial-mean currents
$\bar{J}_1 = \bar{J}_2 = 0$, as holds for every nonzero mode $(k_x, k_y) \neq (0, 0)$). -/
structure IsSemiDiscreteFourier2DSol {Nv1 Nv2 : ℕ}
    (kx ky dv1 dv2 : ℝ) (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (fHat : ℝ → Fin Nv1 → Fin Nv2 → ℂ)
    (BHat E1Hat E2Hat : ℝ → ℂ)
    (nonlinHat : ℝ → Fin Nv1 → Fin Nv2 → ℂ) : Prop where
  /-- Fourier-mode Vlasov ODE for each velocity grid point $(j_1, j_2)$. -/
  deriv_fHat : ∀ (t : ℝ) (j1 : Fin Nv1) (j2 : Fin Nv2),
    HasDerivAt (fun s ↦ fHat s j1 j2)
      (-(Complex.I * ((kx * v1 j1 + ky * v2 j2 : ℝ) : ℂ)) * fHat t j1 j2 -
        nonlinHat t j1 j2) t
  /-- Fourier-mode Faraday law for $\hat{B}_{k_x, k_y}$. -/
  deriv_BHat : ∀ t : ℝ,
    HasDerivAt BHat (Complex.I * (ky : ℂ) * E1Hat t - Complex.I * (kx : ℂ) * E2Hat t) t
  /-- Fourier-mode Ampère–Maxwell law for $\hat{E}_{1, k_x, k_y}$. -/
  deriv_E1Hat : ∀ t : ℝ,
    HasDerivAt E1Hat
      (Complex.I * (ky : ℂ) * BHat t -
        ((dv1 * dv2 : ℝ) : ℂ) * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
          (v1 j1 : ℂ) * fHat t j1 j2) t
  /-- Fourier-mode Ampère–Maxwell law for $\hat{E}_{2, k_x, k_y}$. -/
  deriv_E2Hat : ∀ t : ℝ,
    HasDerivAt E2Hat
      (-(Complex.I * (kx : ℂ)) * BHat t -
        ((dv1 * dv2 : ℝ) : ℂ) * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
          (v2 j2 : ℂ) * fHat t j1 j2) t

/-- **Proposition 7** (L1505–1525): the semi-discrete 2dx-2dv Fourier Vlasov–Maxwell system with
conservative nonlinear forcing ($\sum_{j_1, j_2} \mathrm{nonlinHat} = 0$) preserves the discrete
Fourier Poisson equation
$i k_x \hat{E}_{1,k_x,k_y}(t) + i k_y \hat{E}_{2,k_x,k_y}(t)
  = \Delta v_1 \Delta v_2 \sum_{j_1, j_2} \hat{f}_{k_x,k_y,j_1,j_2}(t)$
for all $t \in \mathbb{R}$ whenever it holds at $t = 0$. -/
theorem proposition7_fourier2D_poisson {Nv1 Nv2 : ℕ}
    (kx ky dv1 dv2 : ℝ) (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (fHat : ℝ → Fin Nv1 → Fin Nv2 → ℂ)
    (BHat E1Hat E2Hat : ℝ → ℂ)
    (nonlinHat : ℝ → Fin Nv1 → Fin Nv2 → ℂ)
    (hsol : IsSemiDiscreteFourier2DSol kx ky dv1 dv2 v1 v2 fHat BHat E1Hat E2Hat nonlinHat)
    (hcons : ∀ t : ℝ, ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, nonlinHat t j1 j2 = 0)
    (hinit : Complex.I * (kx : ℂ) * E1Hat 0 + Complex.I * (ky : ℂ) * E2Hat 0 =
      ((dv1 * dv2 : ℝ) : ℂ) * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, fHat 0 j1 j2)
    (t : ℝ) :
    Complex.I * (kx : ℂ) * E1Hat t + Complex.I * (ky : ℂ) * E2Hat t =
      ((dv1 * dv2 : ℝ) : ℂ) * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, fHat t j1 j2 := by
  let G : ℝ → ℂ := fun s ↦
    Complex.I * (kx : ℂ) * E1Hat s + Complex.I * (ky : ℂ) * E2Hat s -
      ((dv1 * dv2 : ℝ) : ℂ) * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, fHat s j1 j2
  have hGderiv : ∀ s : ℝ, HasDerivAt G 0 s := by
    intro s
    have h1 := (hsol.deriv_E1Hat s).const_mul (Complex.I * (kx : ℂ))
    have h2 := (hsol.deriv_E2Hat s).const_mul (Complex.I * (ky : ℂ))
    have h3 : HasDerivAt
        (fun u ↦ ((dv1 * dv2 : ℝ) : ℂ) * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, fHat u j1 j2)
        (((dv1 * dv2 : ℝ) : ℂ) * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
          (-(Complex.I * ((kx * v1 j1 + ky * v2 j2 : ℝ) : ℂ)) * fHat s j1 j2 -
            nonlinHat s j1 j2)) s := by
      refine HasDerivAt.const_mul _ ?_
      exact HasDerivAt.fun_sum fun j1 _ ↦ HasDerivAt.fun_sum fun j2 _ ↦ hsol.deriv_fHat s j1 j2
    have htot := (h1.add h2).sub h3
    have hzero :
        Complex.I * (kx : ℂ) *
            (Complex.I * (ky : ℂ) * BHat s -
              ((dv1 * dv2 : ℝ) : ℂ) * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
                (v1 j1 : ℂ) * fHat s j1 j2) +
          Complex.I * (ky : ℂ) *
            (-(Complex.I * (kx : ℂ)) * BHat s -
              ((dv1 * dv2 : ℝ) : ℂ) * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
                (v2 j2 : ℂ) * fHat s j1 j2) -
          ((dv1 * dv2 : ℝ) : ℂ) * ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
            (-(Complex.I * ((kx * v1 j1 + ky * v2 j2 : ℝ) : ℂ)) * fHat s j1 j2 -
              nonlinHat s j1 j2) = 0 := by
      have hsplit :
          ∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2,
            (-(Complex.I * ((kx * v1 j1 + ky * v2 j2 : ℝ) : ℂ)) * fHat s j1 j2 -
              nonlinHat s j1 j2) =
          -(Complex.I * (kx : ℂ)) *
              (∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, (v1 j1 : ℂ) * fHat s j1 j2) -
            Complex.I * (ky : ℂ) *
              (∑ j1 : Fin Nv1, ∑ j2 : Fin Nv2, (v2 j2 : ℂ) * fHat s j1 j2) := by
        simp_rw [Finset.sum_sub_distrib, hcons s, sub_zero, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j1 _ ↦ ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j2 _ ↦ ?_
        push_cast
        ring
      rw [hsplit]
      ring
    rwa [hzero] at htot
  have hconst : G t = G 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hGderiv s).differentiableAt)
      (fun s ↦ (hGderiv s).deriv) t 0
  have hG0 : G 0 = 0 := by
    simp [G, hinit]
  exact sub_eq_zero.mp (hconst.trans hG0)

/-! #### 5. Explicit $3 \times 3$ Homogeneous 2D Maxwell Exponential `exp(t J)` (L1615–1630) -/

/-- Homogeneous 2D Fourier Maxwell $3 \times 3$ matrix $\mathcal{J}$ (L1615–1620, L1657–1663)
acting on $V = (\hat{B}, \hat{E}_2, \hat{E}_1)^T$. -/
def maxwell2DMatrix (kx ky : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![![0, -(Complex.I * (kx : ℂ)), Complex.I * (ky : ℂ)],
    ![-(Complex.I * (kx : ℂ)), 0, 0],
    ![Complex.I * (ky : ℂ), 0, 0]]

/-- Explicit closed-form $3 \times 3$ exponential matrix $\exp(t \mathcal{J})$ (L1624–1630)
for nonzero wave vector $(k_x, k_y) \neq (0, 0)$ with $|k| = \sqrt{k_x^2 + k_y^2}$. -/
def maxwell2DExp (kx ky t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let r : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2)
  let c : ℂ := (Real.cos (t * r) : ℂ)
  let s : ℂ := (Real.sin (t * r) : ℂ)
  let rc : ℂ := (r : ℂ)
  let r2 : ℂ := ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ)
  ![![c, -(Complex.I * (kx : ℂ) * s) / rc, Complex.I * (ky : ℂ) * s / rc],
    ![-(Complex.I * (kx : ℂ) * s) / rc,
      ((kx : ℂ) ^ 2 * c + (ky : ℂ) ^ 2) / r2,
      (kx : ℂ) * (ky : ℂ) * (1 - c) / r2],
    ![Complex.I * (ky : ℂ) * s / rc,
      (kx : ℂ) * (ky : ℂ) * (1 - c) / r2,
      ((ky : ℂ) ^ 2 * c + (kx : ℂ) ^ 2) / r2]]

/-- Initial value `maxwell2DExp kx ky 0 = 1` whenever $(k_x, k_y) \neq (0, 0)$. -/
theorem maxwell2DExp_zero {kx ky : ℝ} (hknz : kx ≠ 0 ∨ ky ≠ 0) :
    maxwell2DExp kx ky 0 = 1 := by
  have hsq_pos : 0 < kx ^ 2 + ky ^ 2 := by
    rcases hknz with hx | hy
    · linarith [sq_pos_of_ne_zero hx, sq_nonneg ky]
    · linarith [sq_nonneg kx, sq_pos_of_ne_zero hy]
  have hsq_ne : ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsq_pos.ne'
  ext i j
  induction i using fin3_cases <;> induction j using fin3_cases
  · simp [maxwell2DExp]
  · simp [maxwell2DExp]
  · simp [maxwell2DExp]
  · simp [maxwell2DExp]
  · change ((kx : ℂ) ^ 2 * (Real.cos (0 * Real.sqrt (kx ^ 2 + ky ^ 2)) : ℂ) + (ky : ℂ) ^ 2) /
        ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ) = 1
    rw [zero_mul, Real.cos_zero, Complex.ofReal_one, mul_one]
    have hnum : (kx : ℂ) ^ 2 + (ky : ℂ) ^ 2 = ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]
    rw [hnum, div_self hsq_ne]
  · simp [maxwell2DExp]
  · simp [maxwell2DExp]
  · simp [maxwell2DExp]
  · change ((ky : ℂ) ^ 2 * (Real.cos (0 * Real.sqrt (kx ^ 2 + ky ^ 2)) : ℂ) + (kx : ℂ) ^ 2) /
        ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ) = 1
    rw [zero_mul, Real.cos_zero, Complex.ofReal_one, mul_one]
    have hnum : (ky : ℂ) ^ 2 + (kx : ℂ) ^ 2 = ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow, add_comm]
    rw [hnum, div_self hsq_ne]

/-- Exact matrix ODE derivative $\frac{d}{dt} \mathrm{maxwell2DExp}(t)
= \mathcal{J} \cdot \mathrm{maxwell2DExp}(t)$ for $(k_x, k_y) \neq (0, 0)$. -/
theorem hasDerivAt_maxwell2DExp {kx ky : ℝ} (hknz : kx ≠ 0 ∨ ky ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ maxwell2DExp kx ky s)
      (maxwell2DMatrix kx ky * maxwell2DExp kx ky t) t := by
  have hsq_pos : 0 < kx ^ 2 + ky ^ 2 := by
    rcases hknz with hx | hy
    · linarith [sq_pos_of_ne_zero hx, sq_nonneg ky]
    · linarith [sq_nonneg kx, sq_pos_of_ne_zero hy]
  set r : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hsq_pos
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hr_sq : (r : ℂ) ^ 2 = (kx : ℂ) ^ 2 + (ky : ℂ) ^ 2 := by
    have hreal : r ^ 2 = kx ^ 2 + ky ^ 2 := Real.sq_sqrt hsq_pos.le
    exact_mod_cast hreal
  have hsq_eq : ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ) = (kx : ℂ) ^ 2 + (ky : ℂ) ^ 2 := by
    rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]
  have hsq_ne : (kx : ℂ) ^ 2 + (ky : ℂ) ^ 2 ≠ 0 := by
    rw [← hr_sq]
    exact pow_ne_zero 2 hr_ne
  have hcos := hasDerivAt_ofReal_cos_mul r t
  have hsin := hasDerivAt_ofReal_sin_mul r t
  apply hasDerivAt_matrix_of_entries (E := fun s ↦ maxwell2DExp kx ky s)
    (E' := fun s ↦ maxwell2DMatrix kx ky * maxwell2DExp kx ky s)
  intro i j
  induction i using fin3_cases <;> induction j using fin3_cases
  · refine hcos.congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    change -(r : ℂ) * (Real.sin (t * r) : ℂ) = 0 * _ +
      -(Complex.I * (kx : ℂ)) * (-(Complex.I * (kx : ℂ) * (Real.sin (t * r) : ℂ)) / (r : ℂ)) +
      Complex.I * (ky : ℂ) * (Complex.I * (ky : ℂ) * (Real.sin (t * r) : ℂ) / (r : ℂ))
    field_simp [hr_ne]; rw [Complex.I_sq]
    linear_combination -((Real.sin (t * r) : ℂ) * hr_sq)
  · have h := (hsin.const_mul (-(Complex.I * (kx : ℂ)))).div_const (r : ℂ)
    convert h using 1
    · funext s
      change -(Complex.I * (kx : ℂ) * (Real.sin (s * r) : ℂ)) / (r : ℂ) = _
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_three]
      change 0 * _ +
          -(Complex.I * (kx : ℂ)) *
            (((kx : ℂ) ^ 2 * (Real.cos (t * r) : ℂ) + (ky : ℂ) ^ 2) /
              ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ)) +
          Complex.I * (ky : ℂ) *
            ((kx : ℂ) * (ky : ℂ) * (1 - (Real.cos (t * r) : ℂ)) /
              ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ)) = _
      rw [hsq_eq]; field_simp [hr_ne, hsq_ne]; ring
  · refine ((hsin.const_mul (Complex.I * (ky : ℂ))).div_const (r : ℂ)).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    change _ = 0 * _ +
        -(Complex.I * (kx : ℂ)) *
          ((kx : ℂ) * (ky : ℂ) * (1 - (Real.cos (t * r) : ℂ)) /
            ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ)) +
        Complex.I * (ky : ℂ) *
          (((ky : ℂ) ^ 2 * (Real.cos (t * r) : ℂ) + (kx : ℂ) ^ 2) /
            ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ))
    rw [hsq_eq]; field_simp [hr_ne, hsq_ne]; ring
  · have h := (hsin.const_mul (-(Complex.I * (kx : ℂ)))).div_const (r : ℂ)
    convert h using 1
    · funext s
      change -(Complex.I * (kx : ℂ) * (Real.sin (s * r) : ℂ)) / (r : ℂ) = _
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_three]
      change -(Complex.I * (kx : ℂ)) * (Real.cos (t * r) : ℂ) + 0 * _ + 0 * _ = _
      field_simp [hr_ne]; ring
  · refine (((hcos.const_mul ((kx : ℂ) ^ 2)).add_const ((ky : ℂ) ^ 2)).div_const
        ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ)).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    change _ = -(Complex.I * (kx : ℂ)) *
      (-(Complex.I * (kx : ℂ) * (Real.sin (t * r) : ℂ)) / (r : ℂ)) + 0 * _ + 0 * _
    rw [hsq_eq]; field_simp [hr_ne, hsq_ne]; rw [Complex.I_sq]
    linear_combination -((kx : ℂ) ^ 2 * (Real.sin (t * r) : ℂ) * hr_sq)
  · refine (((hcos.const_sub (1 : ℂ)).const_mul ((kx : ℂ) * (ky : ℂ))).div_const
        ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ)).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    change _ = -(Complex.I * (kx : ℂ)) *
      (Complex.I * (ky : ℂ) * (Real.sin (t * r) : ℂ) / (r : ℂ)) + 0 * _ + 0 * _
    rw [hsq_eq]; field_simp [hr_ne, hsq_ne]; rw [Complex.I_sq]
    linear_combination (kx : ℂ) * (ky : ℂ) * (Real.sin (t * r) : ℂ) * hr_sq
  · refine ((hsin.const_mul (Complex.I * (ky : ℂ))).div_const (r : ℂ)).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    change _ = Complex.I * (ky : ℂ) * (Real.cos (t * r) : ℂ) + 0 * _ + 0 * _
    field_simp [hr_ne]; ring
  · refine (((hcos.const_sub (1 : ℂ)).const_mul ((kx : ℂ) * (ky : ℂ))).div_const
        ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ)).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    change _ = Complex.I * (ky : ℂ) *
      (-(Complex.I * (kx : ℂ) * (Real.sin (t * r) : ℂ)) / (r : ℂ)) + 0 * _ + 0 * _
    rw [hsq_eq]; field_simp [hr_ne, hsq_ne]; rw [Complex.I_sq]
    linear_combination (kx : ℂ) * (ky : ℂ) * (Real.sin (t * r) : ℂ) * hr_sq
  · refine (((hcos.const_mul ((ky : ℂ) ^ 2)).add_const ((kx : ℂ) ^ 2)).div_const
        ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ)).congr_deriv ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    change _ = Complex.I * (ky : ℂ) *
      (Complex.I * (ky : ℂ) * (Real.sin (t * r) : ℂ) / (r : ℂ)) + 0 * _ + 0 * _
    rw [hsq_eq]; field_simp [hr_ne, hsq_ne]; rw [Complex.I_sq]
    linear_combination -((ky : ℂ) ^ 2 * (Real.sin (t * r) : ℂ) * hr_sq)

/-- Exact $3 \times 3$ homogeneous 2D Maxwell exponential (L1615–1630):
$\exp(t \mathcal{J}) = \mathrm{maxwell2DExp}(k_x, k_y, t)$ for every $(k_x, k_y) \neq (0, 0)$
and $t \in \mathbb{R}$. -/
theorem exp_maxwell2DMatrix {kx ky : ℝ} (hknz : kx ≠ 0 ∨ ky ≠ 0) (t : ℝ) :
    NormedSpace.exp (t • maxwell2DMatrix kx ky) = maxwell2DExp kx ky t :=
  (eq_exp_smul_of_hasDerivAt (maxwell2DMatrix kx ky) (maxwell2DExp kx ky)
    (maxwell2DExp_zero hknz) (hasDerivAt_maxwell2DExp hknz) t).symm

/-- Discrete divergence invariance of the homogeneous 2D Maxwell exponential (L1703–1705):
$i k_y (\exp(t \mathcal{J}) V)_1 + i k_x (\exp(t \mathcal{J}) V)_2 = i k_y V_1 + i k_x V_2$
for all $V = (\hat{B}, \hat{E}_2, \hat{E}_1)^T \in \mathbb{C}^3$. -/
theorem maxwell2DExp_divergence_invariant {kx ky : ℝ} (hknz : kx ≠ 0 ∨ ky ≠ 0) (t : ℝ)
    (V : Fin 3 → ℂ) :
    Complex.I * (ky : ℂ) * (maxwell2DExp kx ky t *ᵥ V) 1 +
      Complex.I * (kx : ℂ) * (maxwell2DExp kx ky t *ᵥ V) 2 =
      Complex.I * (ky : ℂ) * V 1 + Complex.I * (kx : ℂ) * V 2 := by
  have hsq_pos : 0 < kx ^ 2 + ky ^ 2 := by
    rcases hknz with hx | hy
    · linarith [sq_pos_of_ne_zero hx, sq_nonneg ky]
    · linarith [sq_nonneg kx, sq_pos_of_ne_zero hy]
  set r : ℝ := Real.sqrt (kx ^ 2 + ky ^ 2)
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hsq_pos).ne'
  have hsq_eq : ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ) = (kx : ℂ) ^ 2 + (ky : ℂ) ^ 2 := by
    rw [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_pow]
  have hsq_ne : (kx : ℂ) ^ 2 + (ky : ℂ) ^ 2 ≠ 0 := by
    rw [← hsq_eq]
    exact Complex.ofReal_ne_zero.mpr hsq_pos.ne'
  have h1 : (maxwell2DExp kx ky t *ᵥ V) 1 =
      -(Complex.I * (kx : ℂ) * (Real.sin (t * r) : ℂ)) / (r : ℂ) * V 0 +
      ((kx : ℂ) ^ 2 * (Real.cos (t * r) : ℂ) + (ky : ℂ) ^ 2) /
        ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ) * V 1 +
      (kx : ℂ) * (ky : ℂ) * (1 - (Real.cos (t * r) : ℂ)) /
        ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ) * V 2 := by
    simp only [mulVec, dotProduct, Fin.sum_univ_three]
    rfl
  have h2 : (maxwell2DExp kx ky t *ᵥ V) 2 =
      Complex.I * (ky : ℂ) * (Real.sin (t * r) : ℂ) / (r : ℂ) * V 0 +
      (kx : ℂ) * (ky : ℂ) * (1 - (Real.cos (t * r) : ℂ)) /
        ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ) * V 1 +
      ((ky : ℂ) ^ 2 * (Real.cos (t * r) : ℂ) + (kx : ℂ) ^ 2) /
        ((kx ^ 2 + ky ^ 2 : ℝ) : ℂ) * V 2 := by
    simp only [mulVec, dotProduct, Fin.sum_univ_three]
    rfl
  rw [h1, h2, hsq_eq]
  field_simp [hr_ne, hsq_ne]
  ring

/-! #### 6. Full 2dx-2dv Fourier Linear Operator `L`, Duhamel Block Identity, and Proposition 8 -/

/-- State index for the 2dx-2dv Fourier Vlasov–Maxwell system (L1528, L1535–1569):
left indices `(j2, j1)` label $\hat{f}_{k_x, k_y, j_1, j_2}$, and right indices `0, 1, 2`
label $(\hat{B}, \hat{E}_2, \hat{E}_1)$. -/
abbrev Fourier2DIdx (Nv1 Nv2 : ℕ) := (Fin Nv2 × Fin Nv1) ⊕ Fin 3

/-- Distribution component $\hat{f}_{j_2, j_1}$ of a 2dx-2dv Fourier state. -/
def fourier2DDistPart {Nv1 Nv2 : ℕ} (U : Fourier2DIdx Nv1 Nv2 → ℂ) (j : Fin Nv2 × Fin Nv1) : ℂ :=
  U (Sum.inl j)

/-- Magnetic field $\hat{B}$ (field index `0`). -/
def fourier2DBPart {Nv1 Nv2 : ℕ} (U : Fourier2DIdx Nv1 Nv2 → ℂ) : ℂ := U (Sum.inr 0)

/-- Second electric-field component $\hat{E}_2$ (field index `1`). -/
def fourier2DE2Part {Nv1 Nv2 : ℕ} (U : Fourier2DIdx Nv1 Nv2 → ℂ) : ℂ := U (Sum.inr 1)

/-- First electric-field component $\hat{E}_1$ (field index `2`). -/
def fourier2DE1Part {Nv1 Nv2 : ℕ} (U : Fourier2DIdx Nv1 Nv2 → ℂ) : ℂ := U (Sum.inr 2)

/-- Electromagnetic field vector $V = (\hat{B}, \hat{E}_2, \hat{E}_1)^T \in \mathbb{C}^3$. -/
def fourier2DFieldVec {Nv1 Nv2 : ℕ} (U : Fourier2DIdx Nv1 Nv2 → ℂ) : Fin 3 → ℂ :=
  fun i ↦ U (Sum.inr i)

/-- Assemble a 2dx-2dv Fourier state $U = (\hat{\mathbf{f}}, \hat{B}, \hat{E}_2, \hat{E}_1)$. -/
def fourier2DState {Nv1 Nv2 : ℕ} (f : Fin Nv2 × Fin Nv1 → ℂ) (B E2 E1 : ℂ) :
    Fourier2DIdx Nv1 Nv2 → ℂ
  | Sum.inl j => f j
  | Sum.inr i =>
      match i.1 with
      | 0 => B
      | 1 => E2
      | _ => E1

/-- Entry evaluation of `fourier2DDistPart`. -/
@[simp]
lemma fourier2DDistPart_apply {Nv1 Nv2 : ℕ} (U : Fourier2DIdx Nv1 Nv2 → ℂ)
    (j : Fin Nv2 × Fin Nv1) :
    fourier2DDistPart U j = U (Sum.inl j) := by
  rfl

/-- Entry evaluation of `fourier2DFieldVec`. -/
@[simp]
lemma fourier2DFieldVec_apply {Nv1 Nv2 : ℕ} (U : Fourier2DIdx Nv1 Nv2 → ℂ) (i : Fin 3) :
    fourier2DFieldVec U i = U (Sum.inr i) := by
  rfl

/-- Full linear block matrix $L$ of the 2dx-2dv Fourier Vlasov–Maxwell system
(eq. `\eqref{def_L_2Dfourier}`, L1535–1549). -/
def fourier2DLinearMatrix {Nv1 Nv2 : ℕ} (kx ky dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) :
    Matrix (Fourier2DIdx Nv1 Nv2) (Fourier2DIdx Nv1 Nv2) ℂ :=
  Matrix.of fun r c ↦
    match r, c with
    | Sum.inl (j2, j1), Sum.inl (j2', j1') =>
        if j2 = j2' ∧ j1 = j1' then
          -(Complex.I * ((kx * v1 j1 + ky * v2 j2 : ℝ) : ℂ))
        else 0
    | Sum.inr i, Sum.inr j => maxwell2DMatrix kx ky i j
    | Sum.inr i, Sum.inl (j2, j1) =>
        match i.1 with
        | 1 => -((dv1 * dv2 * v2 j2 : ℝ) : ℂ)
        | 2 => -((dv1 * dv2 * v1 j1 : ℝ) : ℂ)
        | _ => 0
    | Sum.inl _, Sum.inr _ => 0

/-- Distribution row of `fourier2DLinearMatrix *ᵥ U`. -/
lemma fourier2DLinearMatrix_mulVec_inl {Nv1 Nv2 : ℕ} (kx ky dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (U : Fourier2DIdx Nv1 Nv2 → ℂ)
    (j2 : Fin Nv2) (j1 : Fin Nv1) :
    (fourier2DLinearMatrix kx ky dv1 dv2 v1 v2 *ᵥ U) (Sum.inl (j2, j1)) =
      -(Complex.I * ((kx * v1 j1 + ky * v2 j2 : ℝ) : ℂ)) * U (Sum.inl (j2, j1)) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    fourier2DLinearMatrix, Matrix.of_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single j2]
  · rw [Finset.sum_eq_single j1]
    · simp
    · intro i1 _ hi1; simp [Ne.symm hi1]
    · simp
  · intro i2 _ hi2
    refine Finset.sum_eq_zero fun i1 _ ↦ ?_
    simp [Ne.symm hi2]
  · simp

/-- Magnetic-field row (`inr 0`) of `fourier2DLinearMatrix *ᵥ U`. -/
lemma fourier2DLinearMatrix_mulVec_inr0 {Nv1 Nv2 : ℕ} (kx ky dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (U : Fourier2DIdx Nv1 Nv2 → ℂ) :
    (fourier2DLinearMatrix kx ky dv1 dv2 v1 v2 *ᵥ U) (Sum.inr 0) =
      -(Complex.I * (kx : ℂ)) * U (Sum.inr 1) + Complex.I * (ky : ℂ) * U (Sum.inr 2) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three]
  have hL0 : ∑ x : Fin Nv2 × Fin Nv1,
      fourier2DLinearMatrix kx ky dv1 dv2 v1 v2 (Sum.inr 0) (Sum.inl x) * U (Sum.inl x) = 0 := by
    refine Finset.sum_eq_zero fun ⟨j2, j1⟩ _ ↦ ?_
    change (0 : ℂ) * U (Sum.inl (j2, j1)) = 0
    exact zero_mul _
  rw [hL0, zero_add]
  change (0 : ℂ) * U (Sum.inr 0) + -(Complex.I * (kx : ℂ)) * U (Sum.inr 1) +
    Complex.I * (ky : ℂ) * U (Sum.inr 2) = _
  rw [zero_mul, zero_add]

/-- Second electric-field row (`inr 1`) of `fourier2DLinearMatrix *ᵥ U`. -/
lemma fourier2DLinearMatrix_mulVec_inr1 {Nv1 Nv2 : ℕ} (kx ky dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (U : Fourier2DIdx Nv1 Nv2 → ℂ) :
    (fourier2DLinearMatrix kx ky dv1 dv2 v1 v2 *ᵥ U) (Sum.inr 1) =
      -(Complex.I * (kx : ℂ)) * U (Sum.inr 0) -
        ((dv1 * dv2 : ℝ) : ℂ) *
          ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, (v2 j2 : ℂ) * U (Sum.inl (j2, j1)) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three]
  have hR : ∑ x : Fin Nv2, ∑ y : Fin Nv1,
      fourier2DLinearMatrix kx ky dv1 dv2 v1 v2 (Sum.inr 1) (Sum.inl (x, y)) *
        U (Sum.inl (x, y)) =
      -((dv1 * dv2 : ℝ) : ℂ) *
        ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, (v2 j2 : ℂ) * U (Sum.inl (j2, j1)) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j2 _ ↦ Finset.sum_congr rfl fun j1 _ ↦ ?_
    change -((dv1 * dv2 * v2 j2 : ℝ) : ℂ) * U (Sum.inl (j2, j1)) = _
    push_cast
    ring
  rw [hR]
  have hM : fourier2DLinearMatrix kx ky dv1 dv2 v1 v2 (Sum.inr 1) (Sum.inr 0) * U (Sum.inr 0) +
      fourier2DLinearMatrix kx ky dv1 dv2 v1 v2 (Sum.inr 1) (Sum.inr 1) * U (Sum.inr 1) +
      fourier2DLinearMatrix kx ky dv1 dv2 v1 v2 (Sum.inr 1) (Sum.inr 2) * U (Sum.inr 2) =
      -(Complex.I * (kx : ℂ)) * U (Sum.inr 0) := by
    change -(Complex.I * (kx : ℂ)) * U (Sum.inr 0) + 0 * U (Sum.inr 1) + 0 * U (Sum.inr 2) = _
    ring
  rw [hM]
  ring

/-- First electric-field row (`inr 2`) of `fourier2DLinearMatrix *ᵥ U`. -/
lemma fourier2DLinearMatrix_mulVec_inr2 {Nv1 Nv2 : ℕ} (kx ky dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (U : Fourier2DIdx Nv1 Nv2 → ℂ) :
    (fourier2DLinearMatrix kx ky dv1 dv2 v1 v2 *ᵥ U) (Sum.inr 2) =
      Complex.I * (ky : ℂ) * U (Sum.inr 0) -
        ((dv1 * dv2 : ℝ) : ℂ) *
          ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, (v1 j1 : ℂ) * U (Sum.inl (j2, j1)) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three]
  have hR : ∑ x : Fin Nv2, ∑ y : Fin Nv1,
      fourier2DLinearMatrix kx ky dv1 dv2 v1 v2 (Sum.inr 2) (Sum.inl (x, y)) *
        U (Sum.inl (x, y)) =
      -((dv1 * dv2 : ℝ) : ℂ) *
        ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, (v1 j1 : ℂ) * U (Sum.inl (j2, j1)) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j2 _ ↦ Finset.sum_congr rfl fun j1 _ ↦ ?_
    change -((dv1 * dv2 * v1 j1 : ℝ) : ℂ) * U (Sum.inl (j2, j1)) = _
    push_cast
    ring
  rw [hR]
  have hM : fourier2DLinearMatrix kx ky dv1 dv2 v1 v2 (Sum.inr 2) (Sum.inr 0) * U (Sum.inr 0) +
      fourier2DLinearMatrix kx ky dv1 dv2 v1 v2 (Sum.inr 2) (Sum.inr 1) * U (Sum.inr 1) +
      fourier2DLinearMatrix kx ky dv1 dv2 v1 v2 (Sum.inr 2) (Sum.inr 2) * U (Sum.inr 2) =
      Complex.I * (ky : ℂ) * U (Sum.inr 0) := by
    change Complex.I * (ky : ℂ) * U (Sum.inr 0) + 0 * U (Sum.inr 1) + 0 * U (Sum.inr 2) = _
    ring
  rw [hM]
  ring

/-- Discrete 2D Fourier Poisson residual functional
$\Phi(U) = i k_x \hat{E}_1 + i k_y \hat{E}_2
  - \Delta v_1 \Delta v_2 \sum_{j_2, j_1} \hat{f}_{j_2, j_1}$. -/
def fourier2DPoissonResidual (Nv1 Nv2 : ℕ) (kx ky dv1 dv2 : ℝ) :
    (Fourier2DIdx Nv1 Nv2 → ℂ) →ₗ[ℂ] ℂ where
  toFun U :=
    Complex.I * (kx : ℂ) * U (Sum.inr 2) + Complex.I * (ky : ℂ) * U (Sum.inr 1) -
      ((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, U (Sum.inl (j2, j1))
  map_add' U V := by
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' c U := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

/-- Evaluation of `fourier2DPoissonResidual`. -/
@[simp]
lemma fourier2DPoissonResidual_apply (Nv1 Nv2 : ℕ) (kx ky dv1 dv2 : ℝ)
    (U : Fourier2DIdx Nv1 Nv2 → ℂ) :
    fourier2DPoissonResidual Nv1 Nv2 kx ky dv1 dv2 U =
      Complex.I * (kx : ℂ) * U (Sum.inr 2) + Complex.I * (ky : ℂ) * U (Sum.inr 1) -
        ((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, U (Sum.inl (j2, j1)) := by
  rfl

/-- Characterization of vanishing discrete 2D Fourier Poisson residual. -/
lemma fourier2DPoissonResidual_eq_zero_iff (Nv1 Nv2 : ℕ) (kx ky dv1 dv2 : ℝ)
    (U : Fourier2DIdx Nv1 Nv2 → ℂ) :
    fourier2DPoissonResidual Nv1 Nv2 kx ky dv1 dv2 U = 0 ↔
      Complex.I * (kx : ℂ) * U (Sum.inr 2) + Complex.I * (ky : ℂ) * U (Sum.inr 1) =
        ((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, U (Sum.inl (j2, j1)) :=
  sub_eq_zero

/-- The 2dx-2dv Fourier linear operator $L$ annihilates `fourier2DPoissonResidual`:
$\Phi(L U) = 0$ for every state $U$. -/
theorem fourier2DPoissonResidual_linear_eq_zero {Nv1 Nv2 : ℕ} (kx ky dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (U : Fourier2DIdx Nv1 Nv2 → ℂ) :
    fourier2DPoissonResidual Nv1 Nv2 kx ky dv1 dv2
      (fourier2DLinearMatrix kx ky dv1 dv2 v1 v2 *ᵥ U) = 0 := by
  rw [fourier2DPoissonResidual_apply, fourier2DLinearMatrix_mulVec_inr2,
    fourier2DLinearMatrix_mulVec_inr1]
  have hsum :
      ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
        (fourier2DLinearMatrix kx ky dv1 dv2 v1 v2 *ᵥ U) (Sum.inl (j2, j1)) =
      -(Complex.I * (kx : ℂ)) *
          (∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, (v1 j1 : ℂ) * U (Sum.inl (j2, j1))) -
        Complex.I * (ky : ℂ) *
          (∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, (v2 j2 : ℂ) * U (Sum.inl (j2, j1))) := by
    simp_rw [fourier2DLinearMatrix_mulVec_inl, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j2 _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j1 _ ↦ ?_
    push_cast
    ring
  rw [hsum]
  ring

/-- Invariance of `fourier2DPoissonResidual` under the linear propagator $\exp(\Delta t\, L)$. -/
theorem fourier2DPoissonResidual_exp_eq {Nv1 Nv2 : ℕ} (kx ky dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (dt : ℝ) (U : Fourier2DIdx Nv1 Nv2 → ℂ) :
    fourier2DPoissonResidual Nv1 Nv2 kx ky dv1 dv2
      (NormedSpace.exp (dt • fourier2DLinearMatrix kx ky dv1 dv2 v1 v2) *ᵥ U) =
      fourier2DPoissonResidual Nv1 Nv2 kx ky dv1 dv2 U :=
  linear_invariant_exp_smul (fourier2DLinearMatrix kx ky dv1 dv2 v1 v2)
    (fourier2DPoissonResidual Nv1 Nv2 kx ky dv1 dv2)
    (fourier2DPoissonResidual_linear_eq_zero kx ky dv1 dv2 v1 v2) dt U

/-- Exact distribution block of $\exp(\Delta t\, L) U$ (eq. `\eqref{f2D_fourier}`, L1638):
$(\exp(\Delta t\, L) U)_{j_2, j_1}
  = e^{-i \Delta t (k_x v_{1, j_1} + k_y v_{2, j_2})} U_{j_2, j_1}$. -/
theorem exp_fourier2DLinearMatrix_dist {Nv1 Nv2 : ℕ} (kx ky dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (dt : ℝ)
    (U : Fourier2DIdx Nv1 Nv2 → ℂ) (j2 : Fin Nv2) (j1 : Fin Nv1) :
    fourier2DDistPart (NormedSpace.exp (dt • fourier2DLinearMatrix kx ky dv1 dv2 v1 v2) *ᵥ U)
        (j2, j1) =
      Complex.exp (-(Complex.I * ((dt * (kx * v1 j1 + ky * v2 j2) : ℝ) : ℂ))) *
        fourier2DDistPart U (j2, j1) := by
  let L := fourier2DLinearMatrix kx ky dv1 dv2 v1 v2
  let α : ℂ := -(Complex.I * ((kx * v1 j1 + ky * v2 j2 : ℝ) : ℂ))
  let x : ℝ → ℂ := fun t ↦ (NormedSpace.exp (t • L) *ᵥ U) (Sum.inl (j2, j1))
  have hxderiv : ∀ t : ℝ, HasDerivAt x (α * x t) t := by
    intro t
    open scoped Matrix.Norms.Operator in
    let φ : Matrix (Fourier2DIdx Nv1 Nv2) (Fourier2DIdx Nv1 Nv2) ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun M ↦ (M *ᵥ U) (Sum.inl (j2, j1))
        map_add' := fun A B ↦ by simp [Matrix.add_mulVec]
        map_smul' := fun r A ↦ by simp [Matrix.smul_mulVec] }
    open scoped Matrix.Norms.Operator in
    let φc : Matrix (Fourier2DIdx Nv1 Nv2) (Fourier2DIdx Nv1 Nv2) ℂ →L[ℝ] ℂ :=
      ⟨φ, LinearMap.continuous_of_finiteDimensional φ⟩
    open scoped Matrix.Norms.Operator in
    have hd := φc.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_real_smul_left L t)
    have hval : φc (L * NormedSpace.exp (t • L)) = α * x t := by
      change ((L * NormedSpace.exp (t • L)) *ᵥ U) (Sum.inl (j2, j1)) = α * x t
      rw [← mulVec_mulVec]
      exact fourier2DLinearMatrix_mulVec_inl kx ky dv1 dv2 v1 v2 _ j2 j1
    exact hval ▸ hd
  let g : ℝ → ℂ := fun t ↦ Complex.exp (-α * (t : ℂ)) * x t
  have hgderiv : ∀ t : ℝ, HasDerivAt g 0 t := by
    intro t
    have hmul := (hasDerivAt_cexp_const_mul (-α) t).mul (hxderiv t)
    have hzero : (-α) * Complex.exp (-α * (t : ℂ)) * x t +
        Complex.exp (-α * (t : ℂ)) * (α * x t) = 0 := by ring
    rwa [hzero] at hmul
  have hconst : g dt = g 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hgderiv t).differentiableAt)
      (fun t ↦ (hgderiv t).deriv) dt 0
  have hg0 : g 0 = U (Sum.inl (j2, j1)) := by
    simp [g, x, NormedSpace.exp_zero, one_mulVec]
  have hdt : Complex.exp (-α * (dt : ℂ)) * x dt = U (Sum.inl (j2, j1)) := hconst.trans hg0
  have harg : α * (dt : ℂ) = -(Complex.I * ((dt * (kx * v1 j1 + ky * v2 j2) : ℝ) : ℂ)) := by
    simp only [α]
    push_cast
    ring
  calc fourier2DDistPart (NormedSpace.exp (dt • L) *ᵥ U) (j2, j1)
      = Complex.exp (α * (dt : ℂ)) * (Complex.exp (-α * (dt : ℂ)) * x dt) := by
        rw [← mul_assoc, ← Complex.exp_add]
        have hadd : α * (dt : ℂ) + -α * (dt : ℂ) = 0 := by ring
        rw [hadd, Complex.exp_zero, one_mul]
        rfl
    _ = Complex.exp (-(Complex.I * ((dt * (kx * v1 j1 + ky * v2 j2) : ℝ) : ℂ))) *
          fourier2DDistPart U (j2, j1) := by
        rw [hdt, harg]
        rfl

/-- Current source vector $R(s) \in \mathbb{C}^3$ driving the homogeneous 2D Maxwell propagator
in the variation-of-constants representation of $\exp(\Delta t\, L) U$ (L1644–1668, with the exact
sign of eq. `\eqref{def_L_2Dfourier}`). -/
def fourier2DDuhamelSource {Nv1 Nv2 : ℕ} (kx ky dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (U : Fourier2DIdx Nv1 Nv2 → ℂ) (s : ℝ) : Fin 3 → ℂ :=
  ![0,
    -((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
      (v2 j2 : ℂ) *
        Complex.exp (-(Complex.I * ((s * (kx * v1 j1 + ky * v2 j2) : ℝ) : ℂ))) *
        fourier2DDistPart U (j2, j1),
    -((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
      (v1 j1 : ℂ) *
        Complex.exp (-(Complex.I * ((s * (kx * v1 j1 + ky * v2 j2) : ℝ) : ℂ))) *
        fourier2DDistPart U (j2, j1)]

/-- Time integral $\mathcal{B}_j(\Delta t) = \int_0^{\Delta t} e^{-i s (k \cdot v_j)}\, ds$
appearing in the Duhamel proof of Proposition 8 (L1690). -/
def fourier2DIntB (kx ky v1val v2val dt : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..dt, Complex.exp (-(Complex.I * ((s * (kx * v1val + ky * v2val) : ℝ) : ℂ)))

/-- Fundamental-theorem evaluation of $\mathcal{B}_j(\Delta t)$ (L1690), holding unconditionally
without dividing by $k \cdot v_j$:
$-i (k_x v_1 + k_y v_2) \mathcal{B}_j(\Delta t) = e^{-i \Delta t (k_x v_1 + k_y v_2)} - 1$. -/
theorem fourier2DIntB_mul_freq (kx ky v1val v2val dt : ℝ) :
    -(Complex.I * ((kx * v1val + ky * v2val : ℝ) : ℂ)) *
        fourier2DIntB kx ky v1val v2val dt =
      Complex.exp (-(Complex.I * ((dt * (kx * v1val + ky * v2val) : ℝ) : ℂ))) - 1 := by
  let c : ℂ := -(Complex.I * ((kx * v1val + ky * v2val : ℝ) : ℂ))
  have hfun : (fun s : ℝ ↦
      c * Complex.exp (-(Complex.I * ((s * (kx * v1val + ky * v2val) : ℝ) : ℂ)))) =
      (fun s : ℝ ↦ c * Complex.exp (c * (s : ℂ))) := by
    funext s
    congr 2
    simp only [c]; push_cast; ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ c * Complex.exp (c * (s : ℂ))) volume 0 dt :=
    (Continuous.intervalIntegrable (by fun_prop) 0 dt)
  calc c * fourier2DIntB kx ky v1val v2val dt
      = ∫ s in (0 : ℝ)..dt,
          c * Complex.exp (-(Complex.I * ((s * (kx * v1val + ky * v2val) : ℝ) : ℂ))) := by
        rw [fourier2DIntB, ← intervalIntegral.integral_const_mul]
    _ = ∫ s in (0 : ℝ)..dt, c * Complex.exp (c * (s : ℂ)) := by rw [hfun]
    _ = Complex.exp (c * (dt : ℂ)) - Complex.exp (c * ((0 : ℝ) : ℂ)) :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s _ ↦ hasDerivAt_cexp_const_mul c s) hint
    _ = Complex.exp (-(Complex.I * ((dt * (kx * v1val + ky * v2val) : ℝ) : ℂ))) - 1 := by
        simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, c]
        congr 2
        push_cast
        ring

/-- Explicit Duhamel / variation-of-constants block identity for the electromagnetic fields of
$\exp(\Delta t\, L) U$ (L1665–1693):
$V(\Delta t) = \exp(\Delta t\, \mathcal{J}) V(0) +
\int_0^{\Delta t} \exp((\Delta t - s)\mathcal{J}) R(s)\, ds$. -/
theorem exp_fourier2DLinearMatrix_fieldVec_duhamel {Nv1 Nv2 : ℕ} (kx ky dv1 dv2 : ℝ)
    (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (dt : ℝ) (U : Fourier2DIdx Nv1 Nv2 → ℂ) :
    fourier2DFieldVec (NormedSpace.exp (dt • fourier2DLinearMatrix kx ky dv1 dv2 v1 v2) *ᵥ U) =
      NormedSpace.exp (dt • maxwell2DMatrix kx ky) *ᵥ fourier2DFieldVec U +
        ∫ s in (0 : ℝ)..dt,
          NormedSpace.exp ((dt - s) • maxwell2DMatrix kx ky) *ᵥ
            fourier2DDuhamelSource kx ky dv1 dv2 v1 v2 U s := by
  let L := fourier2DLinearMatrix kx ky dv1 dv2 v1 v2
  let J := maxwell2DMatrix kx ky
  let V : ℝ → Fin 3 → ℂ := fun t ↦ fourier2DFieldVec (NormedSpace.exp (t • L) *ᵥ U)
  let R : ℝ → Fin 3 → ℂ := fourier2DDuhamelSource kx ky dv1 dv2 v1 v2 U
  have hVderiv : ∀ (t : ℝ) (i : Fin 3), HasDerivAt (fun s ↦ V s i) ((J *ᵥ V t + R t) i) t := by
    intro t i
    open scoped Matrix.Norms.Operator in
    let φ : Matrix (Fourier2DIdx Nv1 Nv2) (Fourier2DIdx Nv1 Nv2) ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun M ↦ (M *ᵥ U) (Sum.inr i)
        map_add' := fun A B ↦ by simp [Matrix.add_mulVec]
        map_smul' := fun r A ↦ by simp [Matrix.smul_mulVec] }
    open scoped Matrix.Norms.Operator in
    let φc : Matrix (Fourier2DIdx Nv1 Nv2) (Fourier2DIdx Nv1 Nv2) ℂ →L[ℝ] ℂ :=
      ⟨φ, LinearMap.continuous_of_finiteDimensional φ⟩
    open scoped Matrix.Norms.Operator in
    have hd := φc.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_real_smul_left L t)
    have hval : φc (L * NormedSpace.exp (t • L)) = (J *ᵥ V t + R t) i := by
      change ((L * NormedSpace.exp (t • L)) *ᵥ U) (Sum.inr i) = (J *ᵥ V t + R t) i
      rw [← mulVec_mulVec]
      induction i using fin3_cases
      · rw [fourier2DLinearMatrix_mulVec_inr0]
        have hRHS : (J *ᵥ V t + R t) 0 =
            -(Complex.I * (kx : ℂ)) * V t 1 + Complex.I * (ky : ℂ) * V t 2 := by
          simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_three]
          change (0 * V t 0 + -(Complex.I * (kx : ℂ)) * V t 1 +
            Complex.I * (ky : ℂ) * V t 2) + 0 = _
          ring
        rw [hRHS]
        simp [V]
      · rw [fourier2DLinearMatrix_mulVec_inr1]
        have hdist : ∀ (j2 : Fin Nv2) (j1 : Fin Nv1),
            (NormedSpace.exp (t • L) *ᵥ U) (Sum.inl (j2, j1)) =
              Complex.exp (-(Complex.I * ((t * (kx * v1 j1 + ky * v2 j2) : ℝ) : ℂ))) *
                fourier2DDistPart U (j2, j1) :=
          exp_fourier2DLinearMatrix_dist kx ky dv1 dv2 v1 v2 t U
        simp_rw [hdist, ← mul_assoc]
        have hRHS : (J *ᵥ V t + R t) 1 = -(Complex.I * (kx : ℂ)) * V t 0 + R t 1 := by
          simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_three]
          change (-(Complex.I * (kx : ℂ)) * V t 0 + 0 * V t 1 + 0 * V t 2) + R t 1 = _
          ring
        rw [hRHS]
        simp only [V, R, fourier2DFieldVec_apply, fourier2DDuhamelSource, Matrix.cons_val_one,
          Matrix.cons_val_zero, Fin.isValue]
        ring
      · rw [fourier2DLinearMatrix_mulVec_inr2]
        have hdist : ∀ (j2 : Fin Nv2) (j1 : Fin Nv1),
            (NormedSpace.exp (t • L) *ᵥ U) (Sum.inl (j2, j1)) =
              Complex.exp (-(Complex.I * ((t * (kx * v1 j1 + ky * v2 j2) : ℝ) : ℂ))) *
                fourier2DDistPart U (j2, j1) :=
          exp_fourier2DLinearMatrix_dist kx ky dv1 dv2 v1 v2 t U
        simp_rw [hdist, ← mul_assoc]
        have hRHS : (J *ᵥ V t + R t) 2 = Complex.I * (ky : ℂ) * V t 0 + R t 2 := by
          simp only [Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_three]
          change (Complex.I * (ky : ℂ) * V t 0 + 0 * V t 1 + 0 * V t 2) + R t 2 = _
          ring
        rw [hRHS]
        simp only [V, R, fourier2DFieldVec_apply, fourier2DDuhamelSource, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
        ring
    exact hval ▸ hd
  let W : ℝ → Fin 3 → ℂ := fun s ↦ NormedSpace.exp ((-s) • J) *ᵥ V s
  have hEderiv : ∀ (t : ℝ) (i j : Fin 3),
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • J) i j)
        ((NormedSpace.exp ((-t) • J) * (-J)) i j) t := by
    intro t i j
    open scoped Matrix.Norms.Operator in
    let e : Matrix (Fin 3) (Fin 3) ℂ →L[ℝ] ℂ :=
      ⟨(Matrix.entryLinearMap ℝ ℂ i j), continuous_id.matrix_elem i j⟩
    open scoped Matrix.Norms.Operator in
    have hneg : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-s) • J))
        (NormedSpace.exp ((-t) • J) * (-J)) t := by
      simpa [smul_neg, neg_smul] using hasDerivAt_exp_real_smul_right (-J) t
    exact e.hasFDerivAt.comp_hasDerivAt t hneg
  have hWderiv : ∀ (t : ℝ) (i : Fin 3),
      HasDerivAt (fun s ↦ W s i) ((NormedSpace.exp ((-t) • J) *ᵥ R t) i) t := by
    intro t i
    have hsum : HasDerivAt (fun s ↦ ∑ j : Fin 3, NormedSpace.exp ((-s) • J) i j * V s j)
        (∑ j : Fin 3,
          ((NormedSpace.exp ((-t) • J) * (-J)) i j * V t j +
            NormedSpace.exp ((-t) • J) i j * (J *ᵥ V t + R t) j)) t :=
      HasDerivAt.fun_sum fun j _ ↦ (hEderiv t i j).mul (hVderiv t j)
    have hval :
        ∑ j : Fin 3,
          ((NormedSpace.exp ((-t) • J) * (-J)) i j * V t j +
            NormedSpace.exp ((-t) • J) i j * (J *ᵥ V t + R t) j) =
          (NormedSpace.exp ((-t) • J) *ᵥ R t) i := by
      rw [Finset.sum_add_distrib]
      change ((NormedSpace.exp ((-t) • J) * (-J)) *ᵥ V t) i +
          (NormedSpace.exp ((-t) • J) *ᵥ (J *ᵥ V t + R t)) i = _
      rw [Matrix.mulVec_add, mulVec_mulVec, Matrix.mul_neg, Matrix.neg_mulVec,
        Pi.add_apply, Pi.neg_apply, neg_add_cancel_left]
    exact hval ▸ hsum
  have hWderiv_vec : ∀ t : ℝ, HasDerivAt W (NormedSpace.exp ((-t) • J) *ᵥ R t) t :=
    fun t ↦ hasDerivAt_pi.mpr (hWderiv t)
  have hcont_int : Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • J) *ᵥ R s) := by
    refine continuous_pi fun i ↦ ?_
    simp only [mulVec, dotProduct, Fin.sum_univ_three]
    have hE : ∀ j : Fin 3, Continuous (fun s : ℝ ↦ NormedSpace.exp ((-s) • J) i j) := fun j ↦
      continuous_iff_continuousAt.mpr fun t ↦ (hEderiv t i j).continuousAt
    have hR0 : Continuous (fun s : ℝ ↦ R s 0) := by
      change Continuous (fun _ : ℝ ↦ (0 : ℂ))
      exact continuous_const
    have hR1 : Continuous (fun s : ℝ ↦ R s 1) := by
      change Continuous (fun s : ℝ ↦
        -((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
          (v2 j2 : ℂ) *
            Complex.exp (-(Complex.I * ((s * (kx * v1 j1 + ky * v2 j2) : ℝ) : ℂ))) *
            fourier2DDistPart U (j2, j1))
      fun_prop
    have hR2 : Continuous (fun s : ℝ ↦ R s 2) := by
      change Continuous (fun s : ℝ ↦
        -((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
          (v1 j1 : ℂ) *
            Complex.exp (-(Complex.I * ((s * (kx * v1 j1 + ky * v2 j2) : ℝ) : ℂ))) *
            fourier2DDistPart U (j2, j1))
      fun_prop
    exact (((hE 0).mul hR0).add ((hE 1).mul hR1)).add ((hE 2).mul hR2)
  have hftc : ∫ s in (0 : ℝ)..dt, NormedSpace.exp ((-s) • J) *ᵥ R s = W dt - W 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hWderiv_vec t) (hcont_int.intervalIntegrable 0 dt)
  let M : (Fin 3 → ℂ) →L[ℝ] (Fin 3 → ℂ) :=
    let lin : (Fin 3 → ℂ) →ₗ[ℝ] (Fin 3 → ℂ) :=
      (Matrix.mulVecLin (NormedSpace.exp (dt • J))).restrictScalars ℝ
    ⟨lin, LinearMap.continuous_of_finiteDimensional lin⟩
  have hcomm := M.intervalIntegral_comp_comm (hcont_int.intervalIntegrable (μ := volume) 0 dt)
  rw [hftc] at hcomm
  have hM_sub : M (W dt - W 0) = V dt - NormedSpace.exp (dt • J) *ᵥ fourier2DFieldVec U := by
    change NormedSpace.exp (dt • J) *ᵥ (W dt - W 0) = _
    rw [Matrix.mulVec_sub]
    have h1 : NormedSpace.exp (dt • J) *ᵥ W dt = V dt := by
      simp only [W, mulVec_mulVec, neg_smul, Matrix.exp_mul_exp_neg, one_mulVec]
    have h2 : NormedSpace.exp (dt • J) *ᵥ W 0 =
        NormedSpace.exp (dt • J) *ᵥ fourier2DFieldVec U := by
      simp [W, V, NormedSpace.exp_zero, one_mulVec]
    rw [h1, h2]
  have hM_integrand : ∀ s : ℝ,
      M (NormedSpace.exp ((-s) • J) *ᵥ R s) = NormedSpace.exp ((dt - s) • J) *ᵥ R s := by
    intro s
    change NormedSpace.exp (dt • J) *ᵥ (NormedSpace.exp ((-s) • J) *ᵥ R s) = _
    rw [mulVec_mulVec]
    have hcomm_mat : Commute (dt • J) ((-s) • J) :=
      (Commute.refl J).smul_left dt |>.smul_right (-s)
    rw [← Matrix.exp_add_of_commute _ _ hcomm_mat, ← add_smul, ← sub_eq_add_neg]
  simp_rw [hM_integrand] at hcomm
  rw [hM_sub] at hcomm
  exact eq_add_of_sub_eq' hcomm.symm

/-- Direct Duhamel-based verification of the Poisson invariance identity (L1701–1720):
combining `exp_fourier2DLinearMatrix_fieldVec_duhamel`, `maxwell2DExp_divergence_invariant`,
and `fourier2DIntB_mul_freq` yields
$i k_x \hat{E}_1(\Delta t) + i k_y \hat{E}_2(\Delta t)
  = i k_x \hat{E}_1(0) + i k_y \hat{E}_2(0)
    + \Delta v_1 \Delta v_2 \sum_{j_2, j_1} (\hat{f}_{j_2, j_1}(\Delta t) - \hat{f}_{j_2, j_1}(0))$.
-/
theorem fourier2D_duhamel_poisson_identity {Nv1 Nv2 : ℕ} {kx ky : ℝ} (hknz : kx ≠ 0 ∨ ky ≠ 0)
    (dv1 dv2 : ℝ) (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ) (dt : ℝ)
    (U : Fourier2DIdx Nv1 Nv2 → ℂ) :
    let Udt := NormedSpace.exp (dt • fourier2DLinearMatrix kx ky dv1 dv2 v1 v2) *ᵥ U
    Complex.I * (kx : ℂ) * Udt (Sum.inr 2) + Complex.I * (ky : ℂ) * Udt (Sum.inr 1) =
      Complex.I * (kx : ℂ) * U (Sum.inr 2) + Complex.I * (ky : ℂ) * U (Sum.inr 1) +
        ((dv1 * dv2 : ℝ) : ℂ) *
          ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, (Udt (Sum.inl (j2, j1)) - U (Sum.inl (j2, j1))) := by
  intro Udt
  have hduh := exp_fourier2DLinearMatrix_fieldVec_duhamel kx ky dv1 dv2 v1 v2 dt U
  let divLin : (Fin 3 → ℂ) →L[ℝ] ℂ :=
    let lin : (Fin 3 → ℂ) →ₗ[ℝ] ℂ :=
      { toFun := fun V ↦ Complex.I * (ky : ℂ) * V 1 + Complex.I * (kx : ℂ) * V 2
        map_add' := fun V W ↦ by simp only [Pi.add_apply]; ring
        map_smul' := fun r V ↦ by
          simp only [Pi.smul_apply, Complex.real_smul, RingHom.id_apply]; ring }
    ⟨lin, LinearMap.continuous_of_finiteDimensional lin⟩
  have hcont_duh : Continuous (fun s : ℝ ↦
      NormedSpace.exp ((dt - s) • maxwell2DMatrix kx ky) *ᵥ
        fourier2DDuhamelSource kx ky dv1 dv2 v1 v2 U s) := by
    refine continuous_pi fun i ↦ ?_
    simp_rw [exp_maxwell2DMatrix hknz]
    simp only [mulVec, dotProduct, Fin.sum_univ_three]
    have h1 : Continuous (fun s : ℝ ↦ maxwell2DExp kx ky (dt - s) i 0 *
        fourier2DDuhamelSource kx ky dv1 dv2 v1 v2 U s 0) := by
      have h0 : ∀ s : ℝ, fourier2DDuhamelSource kx ky dv1 dv2 v1 v2 U s 0 = 0 := fun _ ↦ rfl
      simp_rw [h0, mul_zero]
      exact continuous_const
    have h2 : Continuous (fun s : ℝ ↦ maxwell2DExp kx ky (dt - s) i 1 *
        fourier2DDuhamelSource kx ky dv1 dv2 v1 v2 U s 1) := by
      induction i using fin3_cases <;>
        simp only [maxwell2DExp, fourier2DDuhamelSource, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] <;> fun_prop
    have h3 : Continuous (fun s : ℝ ↦ maxwell2DExp kx ky (dt - s) i 2 *
        fourier2DDuhamelSource kx ky dv1 dv2 v1 v2 U s 2) := by
      induction i using fin3_cases <;>
        simp only [maxwell2DExp, fourier2DDuhamelSource, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue] <;> fun_prop
    exact (h1.add h2).add h3
  have hdiv := congr_arg divLin hduh
  rw [map_add, ← divLin.intervalIntegral_comp_comm (hcont_duh.intervalIntegrable 0 dt)] at hdiv
  have hhom : divLin (NormedSpace.exp (dt • maxwell2DMatrix kx ky) *ᵥ fourier2DFieldVec U) =
      Complex.I * (ky : ℂ) * U (Sum.inr 1) + Complex.I * (kx : ℂ) * U (Sum.inr 2) := by
    change Complex.I * (ky : ℂ) * _ + Complex.I * (kx : ℂ) * _ = _
    rw [exp_maxwell2DMatrix hknz, maxwell2DExp_divergence_invariant hknz]; rfl
  have hint_eq : ∀ s : ℝ,
      divLin (NormedSpace.exp ((dt - s) • maxwell2DMatrix kx ky) *ᵥ
          fourier2DDuhamelSource kx ky dv1 dv2 v1 v2 U s) =
        ((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
          (-(Complex.I * ((kx * v1 j1 + ky * v2 j2 : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * ((s * (kx * v1 j1 + ky * v2 j2) : ℝ) : ℂ)))) *
            fourier2DDistPart U (j2, j1) := by
    intro s
    change Complex.I * (ky : ℂ) * _ + Complex.I * (kx : ℂ) * _ = _
    rw [exp_maxwell2DMatrix hknz, maxwell2DExp_divergence_invariant hknz]
    simp only [fourier2DDuhamelSource, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j2 _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j1 _ ↦ by push_cast; ring
  simp_rw [hint_eq] at hdiv
  have hint_eval :
      (∫ s in (0 : ℝ)..dt, ((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
          (-(Complex.I * ((kx * v1 j1 + ky * v2 j2 : ℝ) : ℂ)) *
            Complex.exp (-(Complex.I * ((s * (kx * v1 j1 + ky * v2 j2) : ℝ) : ℂ)))) *
            fourier2DDistPart U (j2, j1)) =
        ((dv1 * dv2 : ℝ) : ℂ) *
          ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, (Udt (Sum.inl (j2, j1)) - U (Sum.inl (j2, j1))) := by
    rw [intervalIntegral.integral_const_mul]; congr 1
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j2 _ ↦ ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun j1 _ ↦ ?_
        rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
        change (-(Complex.I * ((kx * v1 j1 + ky * v2 j2 : ℝ) : ℂ)) *
            fourier2DIntB kx ky (v1 j1) (v2 j2) dt) * fourier2DDistPart U (j2, j1) = _
        rw [fourier2DIntB_mul_freq, sub_mul, one_mul, ← exp_fourier2DLinearMatrix_dist]; rfl
      · exact fun j1 _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 dt
    · exact fun j2 _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 dt
  rw [hhom, hint_eval] at hdiv
  change Complex.I * (ky : ℂ) * Udt (Sum.inr 1) + Complex.I * (kx : ℂ) * Udt (Sum.inr 2) = _ at hdiv
  linear_combination hdiv

/-- Conservative velocity-difference nonlinearity in 2dx-2dv Fourier space, parameterized by
velocity-independent force multipliers `F1` (independent of $v_1$) and `F2` (independent of $v_2$)
and velocity finite-difference operators `velDiff1`, `velDiff2`. -/
def fourier2DNonlinear {Nv1 Nv2 : ℕ}
    (F1 : (Fourier2DIdx Nv1 Nv2 → ℂ) → Fin Nv2 → ℂ)
    (F2 : (Fourier2DIdx Nv1 Nv2 → ℂ) → Fin Nv1 → ℂ)
    (velDiff1 : (Fin Nv1 → ℂ) → Fin Nv1 → ℂ)
    (velDiff2 : (Fin Nv2 → ℂ) → Fin Nv2 → ℂ)
    (U : Fourier2DIdx Nv1 Nv2 → ℂ) : Fourier2DIdx Nv1 Nv2 → ℂ
  | Sum.inl (j2, j1) =>
      -(F1 U j2 * velDiff1 (fun i1 ↦ U (Sum.inl (j2, i1))) j1 +
        F2 U j1 * velDiff2 (fun i2 ↦ U (Sum.inl (i2, j1))) j2)
  | Sum.inr _ => 0

/-- Field components of `fourier2DNonlinear` vanish identically. -/
lemma fourier2DNonlinear_inr {Nv1 Nv2 : ℕ}
    (F1 : (Fourier2DIdx Nv1 Nv2 → ℂ) → Fin Nv2 → ℂ)
    (F2 : (Fourier2DIdx Nv1 Nv2 → ℂ) → Fin Nv1 → ℂ)
    (velDiff1 : (Fin Nv1 → ℂ) → Fin Nv1 → ℂ)
    (velDiff2 : (Fin Nv2 → ℂ) → Fin Nv2 → ℂ)
    (U : Fourier2DIdx Nv1 Nv2 → ℂ) (i : Fin 3) :
    fourier2DNonlinear F1 F2 velDiff1 velDiff2 U (Sum.inr i) = 0 := by
  rfl

/-- Zero-sum conservation of `fourier2DNonlinear` whenever `velDiff1` and `velDiff2` have
vanishing velocity sums. -/
theorem sum_fourier2DNonlinear_eq_zero {Nv1 Nv2 : ℕ}
    (F1 : (Fourier2DIdx Nv1 Nv2 → ℂ) → Fin Nv2 → ℂ)
    (F2 : (Fourier2DIdx Nv1 Nv2 → ℂ) → Fin Nv1 → ℂ)
    (velDiff1 : (Fin Nv1 → ℂ) → Fin Nv1 → ℂ)
    (velDiff2 : (Fin Nv2 → ℂ) → Fin Nv2 → ℂ)
    (hcons1 : ∀ g : Fin Nv1 → ℂ, ∑ j1 : Fin Nv1, velDiff1 g j1 = 0)
    (hcons2 : ∀ g : Fin Nv2 → ℂ, ∑ j2 : Fin Nv2, velDiff2 g j2 = 0)
    (U : Fourier2DIdx Nv1 Nv2 → ℂ) :
    ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
      fourier2DNonlinear F1 F2 velDiff1 velDiff2 U (Sum.inl (j2, j1)) = 0 := by
  simp only [fourier2DNonlinear, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  have h1 : ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
      F1 U j2 * velDiff1 (fun i1 ↦ U (Sum.inl (j2, i1))) j1 = 0 := by
    refine Finset.sum_eq_zero fun j2 _ ↦ ?_
    rw [← Finset.mul_sum, hcons1, mul_zero]
  have h2 : ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1,
      F2 U j1 * velDiff2 (fun i2 ↦ U (Sum.inl (i2, j1))) j2 = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j1 _ ↦ ?_
    rw [← Finset.mul_sum, hcons2, mul_zero]
  rw [h1, h2, add_zero, neg_zero]

/-- **Proposition 8** (first-order Lawson Euler, eq. `\eqref{lawson_fourier2D}`, L1588–1723):
for any conservative nonlinearity $N$, the 2dx-2dv Fourier Lawson Euler scheme preserves the
discrete Poisson equation
$i k_x \hat{E}_1^n + i k_y \hat{E}_2^n = \Delta v_1 \Delta v_2 \sum_{j_2, j_1} \hat{f}^n_{j_2, j_1}$
for all $n \in \mathbb{N}$ whenever it holds at $n = 0$. -/
theorem proposition8_fourier2D_lawsonEuler {Nv1 Nv2 : ℕ}
    (kx ky dv1 dv2 : ℝ) (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (N : (Fourier2DIdx Nv1 Nv2 → ℂ) → (Fourier2DIdx Nv1 Nv2 → ℂ))
    (hN_field : ∀ (U : Fourier2DIdx Nv1 Nv2 → ℂ) (i : Fin 3), N U (Sum.inr i) = 0)
    (hN_sum : ∀ U : Fourier2DIdx Nv1 Nv2 → ℂ,
      ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, N U (Sum.inl (j2, j1)) = 0)
    (dt : ℝ) (U₀ : Fourier2DIdx Nv1 Nv2 → ℂ)
    (hinit : Complex.I * (kx : ℂ) * U₀ (Sum.inr 2) + Complex.I * (ky : ℂ) * U₀ (Sum.inr 1) =
      ((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, U₀ (Sum.inl (j2, j1)))
    (n : ℕ) :
    let Un := lawsonEulerIter (fourier2DLinearMatrix kx ky dv1 dv2 v1 v2) N dt U₀ n
    Complex.I * (kx : ℂ) * Un (Sum.inr 2) + Complex.I * (ky : ℂ) * Un (Sum.inr 1) =
      ((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, Un (Sum.inl (j2, j1)) := by
  intro Un
  rw [← fourier2DPoissonResidual_eq_zero_iff]
  have hΦN : ∀ V, fourier2DPoissonResidual Nv1 Nv2 kx ky dv1 dv2 (N V) = 0 := fun V ↦ by
    simp [fourier2DPoissonResidual_apply, hN_field V 1, hN_field V 2, hN_sum V]
  rw [lawsonEulerIter_preserves_invariant (fourier2DLinearMatrix kx ky dv1 dv2 v1 v2) N
    (fourier2DPoissonResidual Nv1 Nv2 kx ky dv1 dv2)
    (fourier2DPoissonResidual_linear_eq_zero kx ky dv1 dv2 v1 v2) hΦN dt U₀ n]
  exact (fourier2DPoissonResidual_eq_zero_iff Nv1 Nv2 kx ky dv1 dv2 U₀).mpr hinit

/-- **Proposition 8** (general explicit $s$-stage Lawson Runge–Kutta, L1588–1723): for any
`ButcherTableau` $T$ and any conservative nonlinearity $N$, the explicit Lawson–RK scheme for the
2dx-2dv Fourier Vlasov–Maxwell system preserves the discrete Poisson equation for all
$n \in \mathbb{N}$. -/
theorem proposition8_fourier2D_lawsonRK {s Nv1 Nv2 : ℕ} (T : ButcherTableau s)
    (kx ky dv1 dv2 : ℝ) (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (N : (Fourier2DIdx Nv1 Nv2 → ℂ) → (Fourier2DIdx Nv1 Nv2 → ℂ))
    (hN_field : ∀ (U : Fourier2DIdx Nv1 Nv2 → ℂ) (i : Fin 3), N U (Sum.inr i) = 0)
    (hN_sum : ∀ U : Fourier2DIdx Nv1 Nv2 → ℂ,
      ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, N U (Sum.inl (j2, j1)) = 0)
    (dt : ℝ) (U₀ : Fourier2DIdx Nv1 Nv2 → ℂ)
    (hinit : Complex.I * (kx : ℂ) * U₀ (Sum.inr 2) + Complex.I * (ky : ℂ) * U₀ (Sum.inr 1) =
      ((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, U₀ (Sum.inl (j2, j1)))
    (n : ℕ) :
    let Un := lawsonRKIter T (fourier2DLinearMatrix kx ky dv1 dv2 v1 v2) N dt U₀ n
    Complex.I * (kx : ℂ) * Un (Sum.inr 2) + Complex.I * (ky : ℂ) * Un (Sum.inr 1) =
      ((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, Un (Sum.inl (j2, j1)) := by
  intro Un
  rw [← fourier2DPoissonResidual_eq_zero_iff]
  have hΦN : ∀ V, fourier2DPoissonResidual Nv1 Nv2 kx ky dv1 dv2 (N V) = 0 := fun V ↦ by
    simp [fourier2DPoissonResidual_apply, hN_field V 1, hN_field V 2, hN_sum V]
  rw [lawsonRKIter_preserves_invariant T (fourier2DLinearMatrix kx ky dv1 dv2 v1 v2) N
    (fourier2DPoissonResidual Nv1 Nv2 kx ky dv1 dv2)
    (fourier2DPoissonResidual_linear_eq_zero kx ky dv1 dv2 v1 v2) hΦN dt U₀ n]
  exact (fourier2DPoissonResidual_eq_zero_iff Nv1 Nv2 kx ky dv1 dv2 U₀).mpr hinit

/-- **Proposition 8** concretely instantiated with fourth-order centered finite differences
`centralDiff4` (CD4) in both $v_1$ and $v_2$ and the Lorentz-force multipliers
$(E_1 + v_2 B, E_2 - v_1 B)$ under any explicit Lawson Runge–Kutta `ButcherTableau`. -/
theorem proposition8_fourier2D_lawsonRK_CD4 {s Nv1 Nv2 : ℕ} [NeZero Nv1] [NeZero Nv2]
    (T : ButcherTableau s) (kx ky dv1 dv2 : ℝ) (v1 : Fin Nv1 → ℝ) (v2 : Fin Nv2 → ℝ)
    (dt : ℝ) (U₀ : Fourier2DIdx Nv1 Nv2 → ℂ)
    (hinit : Complex.I * (kx : ℂ) * U₀ (Sum.inr 2) + Complex.I * (ky : ℂ) * U₀ (Sum.inr 1) =
      ((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, U₀ (Sum.inl (j2, j1)))
    (n : ℕ) :
    let F1 : (Fourier2DIdx Nv1 Nv2 → ℂ) → Fin Nv2 → ℂ :=
      fun U j2 ↦ U (Sum.inr 2) + (v2 j2 : ℂ) * U (Sum.inr 0)
    let F2 : (Fourier2DIdx Nv1 Nv2 → ℂ) → Fin Nv1 → ℂ :=
      fun U j1 ↦ U (Sum.inr 1) - (v1 j1 : ℂ) * U (Sum.inr 0)
    let Un := lawsonRKIter T (fourier2DLinearMatrix kx ky dv1 dv2 v1 v2)
      (fourier2DNonlinear F1 F2 (centralDiff4 dv1) (centralDiff4 dv2)) dt U₀ n
    Complex.I * (kx : ℂ) * Un (Sum.inr 2) + Complex.I * (ky : ℂ) * Un (Sum.inr 1) =
      ((dv1 * dv2 : ℝ) : ℂ) * ∑ j2 : Fin Nv2, ∑ j1 : Fin Nv1, Un (Sum.inl (j2, j1)) := by
  intro F1 F2 Un
  exact proposition8_fourier2D_lawsonRK T kx ky dv1 dv2 v1 v2
    (fourier2DNonlinear F1 F2 (centralDiff4 dv1) (centralDiff4 dv2))
    (fourier2DNonlinear_inr F1 F2 (centralDiff4 dv1) (centralDiff4 dv2))
    (sum_fourier2DNonlinear_eq_zero F1 F2 (centralDiff4 dv1) (centralDiff4 dv2)
      (sum_centralDiff4 dv1) (sum_centralDiff4 dv2))
    dt U₀ hinit n

end

end

end Papers.arxiv_2307_15899
