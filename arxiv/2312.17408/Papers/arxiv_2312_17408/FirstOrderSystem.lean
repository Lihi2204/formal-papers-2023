module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yannis Angelopoulos, "Supersonic flow past
   an airfoil", arXiv:2312.17408, https://arxiv.org/abs/2312.17408. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17408.AcousticMetricAndNullFrame

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# First-Order $2 \times 2$ Quasilinear Hyperbolic System and Characteristic Eigenvalues

Formalization of Section 8 (`\label{eq:system2x2}`, lines 842–910) of Yannis Angelopoulos,
*Supersonic flow past an airfoil* (`arXiv:2312.17408`, `supersonic.tex`):
1. **First-order $2 \times 2$ Euler system** (`\eqref{eq:euler2x2}`): `euler2x2Matrix`,
   `euler2x2Residual`, `euler2x2Residual_eq_zero_iff`, `euler2x2CharPoly`,
   `det_sub_euler2x2Matrix_eq_charPoly`, eigenvalues `euler2x2EigenvaluePlus`/`Minus`, supersonic
   strict hyperbolicity, sonic coalescence, and `euler2x2_isLeftEigenvector`.
2. **Riemann-invariant diagonalization equivalence** (`\eqref{eq:system2x2}` $\leftrightarrow$
   `\eqref{eq:system2x2rm}`): `quasilinear2x2Residual`, `riemannInvariant2x2Residual`,
   `IsLeftEigenvector2x2`, `riemannInvariant_diagonalization_equivalence`,
   `riemannInvariant2x2Residual_eq_zero_iff`, and `riemannInvariant_diagonalization_hasDerivAt`.
3. **Kong's $2 \times 2$ Riemann-invariant system, non-vacuity, and Riccati blowup**
   (`Theorem \ref{thm:kong}`): `IsStrictlyHyperbolic2x2`, `IsGenuinelyNonlinear2x2`,
   `riccati_characteristic_blowup_bound`, `riccati_characteristic_blowup_bound_symm`,
   `riccati_two_family_blowup_bound`, `strictlyHyperbolic_genuinelyNonlinear_nonvacuous`, and
   `riemannInvariant_diagonalization_nonvacuous`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2312_17408

open Matrix Set

/-! ### 1. First-Order $2 \times 2$ Potential Euler System and Characteristic Eigenvalues -/

section FirstOrderEuler2x2

/-- First-order $2 \times 2$ quasilinear matrix $A_e(u)$ (`\eqref{eq:euler2x2}`, line 895). -/
def euler2x2Matrix (c u₁ u₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2 (-(2 * u₁ * u₂) / (c ^ 2 - u₁ ^ 2)) ((c ^ 2 - u₂ ^ 2) / (c ^ 2 - u₁ ^ 2)) (-1) 0

/-- First-order $2 \times 2$ system residual $\partial_y u + A_e(u)\partial_x u$ for a potential
flow $u = (\partial_y\varphi, \partial_x\varphi)$ (`\eqref{eq:euler2x2}`, line 891). -/
def euler2x2Residual (eos : BernoulliEOS) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let u₁ := partialY φ p; let u₂ := partialX φ p
  let A := euler2x2Matrix (eos.soundSpeed (potentialSpeed φ p)) u₁ u₂
  (partialYY φ p + A 0 0 * partialXY φ p + A 0 1 * partialXX φ p,
   partialYX φ p + A 1 0 * partialXY φ p + A 1 1 * partialXX φ p)

/-- **Equivalence between `\eqref{eq:euler2x2}` and `\eqref{eq:phi}`** for a $C^2$ potential
$\varphi$ at $p$ with $c \ne 0$ and $c^2 - (\partial_y\varphi)^2 \ne 0$. -/
theorem euler2x2Residual_eq_zero_iff {eos : BernoulliEOS} {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 2 φ p) (hc : eos.soundSpeed (potentialSpeed φ p) ≠ 0)
    (hy : eos.soundSpeed (potentialSpeed φ p) ^ 2 - partialY φ p ^ 2 ≠ 0) :
    euler2x2Residual eos φ p = 0 ↔ steadyPotentialOp eos φ p = 0 := by
  have hirr : partialYX φ p = partialXY φ p := partialYX_eq_partialXY hφ
  have h1 : (euler2x2Residual eos φ p).1 = (eos.soundSpeed (potentialSpeed φ p) ^ 2 /
      (eos.soundSpeed (potentialSpeed φ p) ^ 2 - partialY φ p ^ 2)) *
      steadyPotentialOp eos φ p := by
    dsimp only [euler2x2Residual, euler2x2Matrix]; rw [steadyPotentialOp_def]
    simp only [Fin.isValue, mat2_zero_zero, mat2_zero_one]; field_simp [hc, hy]; ring
  have h2 : (euler2x2Residual eos φ p).2 = 0 := by
    dsimp only [euler2x2Residual, euler2x2Matrix]
    simp only [Fin.isValue, mat2_one_zero, mat2_one_one]; linarith
  rw [Prod.ext_iff]; simp only [Prod.fst_zero, Prod.snd_zero, h2, and_true, h1, mul_eq_zero]
  have hfac : eos.soundSpeed (potentialSpeed φ p) ^ 2 /
      (eos.soundSpeed (potentialSpeed φ p) ^ 2 - partialY φ p ^ 2) ≠ 0 := by simp [hc, hy]
  tauto

/-- Characteristic polynomial $\det(\lambda I - A_e(u))$ of `euler2x2Matrix c u₁ u₂`. -/
def euler2x2CharPoly (c u₁ u₂ lam : ℝ) : ℝ :=
  lam ^ 2 + (2 * u₁ * u₂ / (c ^ 2 - u₁ ^ 2)) * lam + (c ^ 2 - u₂ ^ 2) / (c ^ 2 - u₁ ^ 2)

/-- Determinant formula
$\det(\lambda I - A_e(u)) = \mathrm{euler2x2CharPoly}(c, u_1, u_2, \lambda)$. -/
theorem det_sub_euler2x2Matrix_eq_charPoly (c u₁ u₂ lam : ℝ) :
    (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - euler2x2Matrix c u₁ u₂).det =
      euler2x2CharPoly c u₁ u₂ lam := by
  rw [Matrix.det_fin_two]; dsimp only [euler2x2Matrix, euler2x2CharPoly]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.isValue,
    Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, mat2_zero_zero, mat2_zero_one, mat2_one_zero,
    mat2_one_one]; ring

/-- Larger-branch characteristic eigenvalue $\lambda_+(u)$ of $A_e(u)$ (line 906). -/
def euler2x2EigenvaluePlus (c u₁ u₂ : ℝ) : ℝ :=
  (-u₁ * u₂ + Real.sqrt (c ^ 2 * (-c ^ 2 + u₁ ^ 2 + u₂ ^ 2))) / (c ^ 2 - u₁ ^ 2)

/-- Smaller-branch characteristic eigenvalue $\lambda_-(u)$ of $A_e(u)$ (line 906). -/
def euler2x2EigenvalueMinus (c u₁ u₂ : ℝ) : ℝ :=
  (-u₁ * u₂ - Real.sqrt (c ^ 2 * (-c ^ 2 + u₁ ^ 2 + u₂ ^ 2))) / (c ^ 2 - u₁ ^ 2)

/-- $\lambda_+(u)$ is a root of `euler2x2CharPoly c u₁ u₂` for $u_1^2 + u_2^2 \ge c^2$. -/
theorem euler2x2CharPoly_eigenvaluePlus_eq_zero {c u₁ u₂ : ℝ} (h1 : c ^ 2 - u₁ ^ 2 ≠ 0)
    (hsup : c ^ 2 ≤ u₁ ^ 2 + u₂ ^ 2) :
    euler2x2CharPoly c u₁ u₂ (euler2x2EigenvaluePlus c u₁ u₂) = 0 := by
  have hsq := Real.sq_sqrt (mul_nonneg (sq_nonneg c) (by linarith : 0 ≤ -c ^ 2 + u₁ ^ 2 + u₂ ^ 2))
  dsimp only [euler2x2CharPoly, euler2x2EigenvaluePlus]; field_simp [h1]; linear_combination hsq

/-- $\lambda_-(u)$ is a root of `euler2x2CharPoly c u₁ u₂` for $u_1^2 + u_2^2 \ge c^2$. -/
theorem euler2x2CharPoly_eigenvalueMinus_eq_zero {c u₁ u₂ : ℝ} (h1 : c ^ 2 - u₁ ^ 2 ≠ 0)
    (hsup : c ^ 2 ≤ u₁ ^ 2 + u₂ ^ 2) :
    euler2x2CharPoly c u₁ u₂ (euler2x2EigenvalueMinus c u₁ u₂) = 0 := by
  have hsq := Real.sq_sqrt (mul_nonneg (sq_nonneg c) (by linarith : 0 ≤ -c ^ 2 + u₁ ^ 2 + u₂ ^ 2))
  dsimp only [euler2x2CharPoly, euler2x2EigenvalueMinus]; field_simp [h1]; linear_combination hsq

/-- **Supersonic strict hyperbolicity** (line 906): $\lambda_-(u) < \lambda_+(u)$ when $c > 0$,
$0 < c^2 - u_1^2$, and $c^2 < u_1^2 + u_2^2$. -/
theorem euler2x2EigenvalueMinus_lt_plus_of_supersonic {c u₁ u₂ : ℝ} (hc : 0 < c)
    (h1 : 0 < c ^ 2 - u₁ ^ 2) (hsup : c ^ 2 < u₁ ^ 2 + u₂ ^ 2) :
    euler2x2EigenvalueMinus c u₁ u₂ < euler2x2EigenvaluePlus c u₁ u₂ := by
  have hsqrt_pos : 0 < Real.sqrt (c ^ 2 * (-c ^ 2 + u₁ ^ 2 + u₂ ^ 2)) :=
    Real.sqrt_pos.mpr (mul_pos (sq_pos_of_pos hc) (by linarith))
  dsimp only [euler2x2EigenvalueMinus, euler2x2EigenvaluePlus]
  rw [div_lt_div_iff_of_pos_right h1]; linarith

/-- **Sonic-line coalescence** (line 907): when $u_1^2 + u_2^2 = c^2$,
$\lambda_+(u) = \lambda_-(u) = -\frac{u_1 u_2}{c^2 - u_1^2}$. -/
theorem euler2x2EigenvaluePlus_eq_minus_of_sonic {c u₁ u₂ : ℝ} (hsonic : u₁ ^ 2 + u₂ ^ 2 = c ^ 2) :
    euler2x2EigenvaluePlus c u₁ u₂ = -u₁ * u₂ / (c ^ 2 - u₁ ^ 2) ∧
      euler2x2EigenvalueMinus c u₁ u₂ = -u₁ * u₂ / (c ^ 2 - u₁ ^ 2) := by
  have hzero : c ^ 2 * (-c ^ 2 + u₁ ^ 2 + u₂ ^ 2) = 0 := by linear_combination c ^ 2 * hsonic
  dsimp only [euler2x2EigenvaluePlus, euler2x2EigenvalueMinus]
  rw [hzero, Real.sqrt_zero]; exact ⟨by ring, by ring⟩

end FirstOrderEuler2x2

/-! ### 2. Riemann-Invariant Diagonalization of Quasilinear $2 \times 2$ Systems -/

section RiemannInvariantDiagonalization

/-- General quasilinear $2 \times 2$ hyperbolic system residual
$\partial_t u + A(u)\partial_x u$ at $p = (t, x)$ (`\eqref{eq:system2x2}`, line 849). -/
def quasilinear2x2Residual (A : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ)
    (u₁ u₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let M := A (u₁ p, u₂ p)
  (partialX u₁ p + M 0 0 * partialY u₁ p + M 0 1 * partialY u₂ p,
   partialX u₂ p + M 1 0 * partialY u₁ p + M 1 1 * partialY u₂ p)

@[simp, grind =] theorem quasilinear2x2Residual_fst
    (A : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (u₁ u₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (quasilinear2x2Residual A u₁ u₂ p).1 =
      partialX u₁ p + A (u₁ p, u₂ p) 0 0 * partialY u₁ p +
        A (u₁ p, u₂ p) 0 1 * partialY u₂ p := rfl

@[simp, grind =] theorem quasilinear2x2Residual_snd
    (A : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (u₁ u₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    (quasilinear2x2Residual A u₁ u₂ p).2 =
      partialX u₂ p + A (u₁ p, u₂ p) 1 0 * partialY u₁ p +
        A (u₁ p, u₂ p) 1 1 * partialY u₂ p := rfl

/-- Diagonalized $2 \times 2$ Riemann-invariant system residual
$\bigl(\partial_t w_1 + \lambda_1(w_1, w_2)\partial_x w_1,\;
\partial_t w_2 + \lambda_2(w_1, w_2)\partial_x w_2\bigr)$ at $p = (t, x)$
(`\eqref{eq:system2x2rm}`, lines 853–856). -/
def riemannInvariant2x2Residual (lam₁ lam₂ w₁ w₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (partialX w₁ p + lam₁ (w₁ p, w₂ p) * partialY w₁ p,
   partialX w₂ p + lam₂ (w₁ p, w₂ p) * partialY w₂ p)

@[simp, grind =] theorem riemannInvariant2x2Residual_fst
    (lam₁ lam₂ w₁ w₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : (riemannInvariant2x2Residual lam₁ lam₂ w₁ w₂ p).1 =
      partialX w₁ p + lam₁ (w₁ p, w₂ p) * partialY w₁ p := rfl

@[simp, grind =] theorem riemannInvariant2x2Residual_snd
    (lam₁ lam₂ w₁ w₂ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : (riemannInvariant2x2Residual lam₁ lam₂ w₁ w₂ p).2 =
      partialX w₂ p + lam₂ (w₁ p, w₂ p) * partialY w₂ p := rfl

/-- Left-eigenvector relation $l^\top M = \lambda l^\top$ for $l = (l_1, l_2) \in \mathbb{R}^2$. -/
def IsLeftEigenvector2x2 (l : ℝ × ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) : Prop :=
  l.1 * M 0 0 + l.2 * M 1 0 = lam * l.1 ∧ l.1 * M 0 1 + l.2 * M 1 1 = lam * l.2

@[simp] theorem isLeftEigenvector2x2_iff (l : ℝ × ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) :
    IsLeftEigenvector2x2 l M lam ↔
      l.1 * M 0 0 + l.2 * M 1 0 = lam * l.1 ∧ l.1 * M 0 1 + l.2 * M 1 1 = lam * l.2 := Iff.rfl

theorem isLeftEigenvector2x2_iff_vecMul (l : ℝ × ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) :
    IsLeftEigenvector2x2 l M lam ↔ Matrix.vecMul ![l.1, l.2] M = lam • ![l.1, l.2] := by
  rw [isLeftEigenvector2x2_iff, funext_iff, Fin.forall_fin_two]
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]

/-- Explicit left eigenvector $(1, -\lambda - \frac{2 u_1 u_2}{c^2 - u_1^2})$ of
`euler2x2Matrix c u₁ u₂` for any root $\lambda$ of `euler2x2CharPoly c u₁ u₂`. -/
theorem euler2x2_isLeftEigenvector {c u₁ u₂ lam : ℝ} (hchar : euler2x2CharPoly c u₁ u₂ lam = 0) :
    IsLeftEigenvector2x2 (1, -lam - 2 * u₁ * u₂ / (c ^ 2 - u₁ ^ 2))
      (euler2x2Matrix c u₁ u₂) lam := by
  rw [isLeftEigenvector2x2_iff, euler2x2Matrix]; rw [euler2x2CharPoly] at hchar
  simp only [mat2_zero_zero, mat2_zero_one, mat2_one_zero, mat2_one_one, mul_zero, add_zero]
  exact ⟨by ring, by linear_combination hchar⟩

private lemma hasDerivAt_comp_pair {v : ℝ × ℝ → ℝ} {γ₁ γ₂ : ℝ → ℝ} {l : ℝ × ℝ} {t d₁ d₂ : ℝ}
    (h₁ : HasDerivAt γ₁ d₁ t) (h₂ : HasDerivAt γ₂ d₂ t) (hv : DifferentiableAt ℝ v (γ₁ t, γ₂ t))
    (hl : l = (partialX v (γ₁ t, γ₂ t), partialY v (γ₁ t, γ₂ t))) :
    HasDerivAt (fun s ↦ v (γ₁ s, γ₂ s)) (l.1 * d₁ + l.2 * d₂) t := by
  set z : ℝ × ℝ := (γ₁ t, γ₂ t)
  have hcomp : HasDerivAt (fun s ↦ v (γ₁ s, γ₂ s)) (fderiv ℝ v z (d₁, d₂)) t := by
    simpa [Function.comp_def] using (hv.hasFDerivAt.comp t (h₁.prodMk h₂)).hasDerivAt
  have hdecomp : (d₁, d₂) = d₁ • ((1 : ℝ), (0 : ℝ)) + d₂ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have hx : fderiv ℝ v z (1, 0) = partialX v z := by
    simpa [partialX_def, Function.comp_def] using
      (hv.hasFDerivAt.comp z.1 (hasFDerivAt_prodMk_left z.1 z.2)).hasDerivAt.deriv.symm
  have hy : fderiv ℝ v z (0, 1) = partialY v z := by
    simpa [partialY_def, Function.comp_def] using
      (hv.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).hasDerivAt.deriv.symm
  refine hcomp.congr_deriv ?_
  rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hx, hy, hl]; ring

private lemma riemannInvariant_linear_equiv
    {M : Matrix (Fin 2) (Fin 2) ℝ} {l₁ l₂ : ℝ × ℝ} {μ₁ μ₂ dt₁ dx₁ dt₂ dx₂ : ℝ}
    (heig₁ : IsLeftEigenvector2x2 l₁ M μ₁) (heig₂ : IsLeftEigenvector2x2 l₂ M μ₂)
    (hdet : l₁.1 * l₂.2 - l₁.2 * l₂.1 ≠ 0) :
    ((l₁.1 * dt₁ + l₁.2 * dt₂) + μ₁ * (l₁.1 * dx₁ + l₁.2 * dx₂) =
      l₁.1 * (dt₁ + M 0 0 * dx₁ + M 0 1 * dx₂) + l₁.2 * (dt₂ + M 1 0 * dx₁ + M 1 1 * dx₂)) ∧
    ((l₂.1 * dt₁ + l₂.2 * dt₂) + μ₂ * (l₂.1 * dx₁ + l₂.2 * dx₂) =
      l₂.1 * (dt₁ + M 0 0 * dx₁ + M 0 1 * dx₂) + l₂.2 * (dt₂ + M 1 0 * dx₁ + M 1 1 * dx₂)) ∧
    ((dt₁ + M 0 0 * dx₁ + M 0 1 * dx₂ = 0 ∧ dt₂ + M 1 0 * dx₁ + M 1 1 * dx₂ = 0) ↔
     ((l₁.1 * dt₁ + l₁.2 * dt₂) + μ₁ * (l₁.1 * dx₁ + l₁.2 * dx₂) = 0 ∧
      (l₂.1 * dt₁ + l₂.2 * dt₂) + μ₂ * (l₂.1 * dx₁ + l₂.2 * dx₂) = 0)) := by
  have hid₁ : (l₁.1 * dt₁ + l₁.2 * dt₂) + μ₁ * (l₁.1 * dx₁ + l₁.2 * dx₂) =
      l₁.1 * (dt₁ + M 0 0 * dx₁ + M 0 1 * dx₂) + l₁.2 * (dt₂ + M 1 0 * dx₁ + M 1 1 * dx₂) := by
    obtain ⟨h0, h1⟩ := heig₁; linear_combination dx₁ * h0.symm + dx₂ * h1.symm
  have hid₂ : (l₂.1 * dt₁ + l₂.2 * dt₂) + μ₂ * (l₂.1 * dx₁ + l₂.2 * dx₂) =
      l₂.1 * (dt₁ + M 0 0 * dx₁ + M 0 1 * dx₂) + l₂.2 * (dt₂ + M 1 0 * dx₁ + M 1 1 * dx₂) := by
    obtain ⟨h0, h1⟩ := heig₂; linear_combination dx₁ * h0.symm + dx₂ * h1.symm
  refine ⟨hid₁, hid₂, ⟨by rintro ⟨hR₁, hR₂⟩; rw [hid₁, hid₂, hR₁, hR₂]; exact ⟨by ring, by ring⟩,
    fun ⟨hS₁, hS₂⟩ ↦ ?_⟩⟩
  have hmul₁ : (l₁.1 * l₂.2 - l₁.2 * l₂.1) * (dt₁ + M 0 0 * dx₁ + M 0 1 * dx₂) = 0 := by
    linear_combination -l₂.2 * hid₁ + l₁.2 * hid₂ + l₂.2 * hS₁ - l₁.2 * hS₂
  have hmul₂ : (l₁.1 * l₂.2 - l₁.2 * l₂.1) * (dt₂ + M 1 0 * dx₁ + M 1 1 * dx₂) = 0 := by
    linear_combination l₂.1 * hid₁ - l₁.1 * hid₂ - l₂.1 * hS₁ + l₁.1 * hS₂
  exact ⟨(mul_eq_zero.mp hmul₁).resolve_left hdet, (mul_eq_zero.mp hmul₂).resolve_left hdet⟩

/-- **Riemann-invariant diagonalization equivalence** (`\eqref{eq:system2x2}` $\leftrightarrow$
`\eqref{eq:system2x2rm}`, `supersonic.tex:848–858`):
given left eigenvectors $l_1(u), l_2(u)$ of $A(u)$ for eigenvalues $\lambda_1(v(u)),
\lambda_2(v(u))$ and a differentiable Riemann-invariant map $v = (v_1, v_2)$ with
$\nabla_u v_i(u) = l_i(u)$ and $\det Dv(u) \ne 0$, for any differentiable $u = (u_1, u_2)$ at
$p = (t, x)$, $w_i(t, x) = v_i(u(t, x))$ satisfies
$\partial_t w_i + \lambda_i(w_1, w_2)\partial_x w_i = l_{i,1}(u)(\partial_t u_1 + (A(u)\partial_x
u)_1) + l_{i,2}(u)(\partial_t u_2 + (A(u)\partial_x u)_2)$, and
$\partial_t u + A(u)\partial_x u = 0$ iff both diagonalized Riemann-invariant equations hold. -/
theorem riemannInvariant_diagonalization_equivalence
    {A : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ v₁ v₂ : ℝ × ℝ → ℝ}
    {l₁ l₂ : ℝ × ℝ → ℝ × ℝ} {u₁ u₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu₁ : DifferentiableAt ℝ u₁ p) (hu₂ : DifferentiableAt ℝ u₂ p)
    (hv₁ : DifferentiableAt ℝ v₁ (u₁ p, u₂ p)) (hv₂ : DifferentiableAt ℝ v₂ (u₁ p, u₂ p))
    (hl₁ : l₁ (u₁ p, u₂ p) = (partialX v₁ (u₁ p, u₂ p), partialY v₁ (u₁ p, u₂ p)))
    (hl₂ : l₂ (u₁ p, u₂ p) = (partialX v₂ (u₁ p, u₂ p), partialY v₂ (u₁ p, u₂ p)))
    (heig₁ : IsLeftEigenvector2x2 (l₁ (u₁ p, u₂ p)) (A (u₁ p, u₂ p))
      (lam₁ (v₁ (u₁ p, u₂ p), v₂ (u₁ p, u₂ p))))
    (heig₂ : IsLeftEigenvector2x2 (l₂ (u₁ p, u₂ p)) (A (u₁ p, u₂ p))
      (lam₂ (v₁ (u₁ p, u₂ p), v₂ (u₁ p, u₂ p))))
    (hdet : (l₁ (u₁ p, u₂ p)).1 * (l₂ (u₁ p, u₂ p)).2 -
      (l₁ (u₁ p, u₂ p)).2 * (l₂ (u₁ p, u₂ p)).1 ≠ 0) :
    let w₁ : ℝ × ℝ → ℝ := fun q ↦ v₁ (u₁ q, u₂ q); let w₂ : ℝ × ℝ → ℝ := fun q ↦ v₂ (u₁ q, u₂ q)
    (partialX w₁ p + lam₁ (w₁ p, w₂ p) * partialY w₁ p =
      (l₁ (u₁ p, u₂ p)).1 * (quasilinear2x2Residual A u₁ u₂ p).1 +
        (l₁ (u₁ p, u₂ p)).2 * (quasilinear2x2Residual A u₁ u₂ p).2) ∧
    (partialX w₂ p + lam₂ (w₁ p, w₂ p) * partialY w₂ p =
      (l₂ (u₁ p, u₂ p)).1 * (quasilinear2x2Residual A u₁ u₂ p).1 +
        (l₂ (u₁ p, u₂ p)).2 * (quasilinear2x2Residual A u₁ u₂ p).2) ∧
    (quasilinear2x2Residual A u₁ u₂ p = 0 ↔
      (partialX w₁ p + lam₁ (w₁ p, w₂ p) * partialY w₁ p = 0 ∧
       partialX w₂ p + lam₂ (w₁ p, w₂ p) * partialY w₂ p = 0)) := by
  intro w₁ w₂
  obtain ⟨h1, h2, heqv⟩ := riemannInvariant_linear_equiv heig₁ heig₂ hdet
    (dt₁ := partialX u₁ p) (dx₁ := partialY u₁ p) (dt₂ := partialX u₂ p) (dx₂ := partialY u₂ p)
  have hw₁t := (hasDerivAt_comp_pair (hasDerivAt_partialX_of_differentiableAt hu₁)
    (hasDerivAt_partialX_of_differentiableAt hu₂) hv₁ hl₁).deriv
  have hw₁x := (hasDerivAt_comp_pair (hasDerivAt_partialY_of_differentiableAt hu₁)
    (hasDerivAt_partialY_of_differentiableAt hu₂) hv₁ hl₁).deriv
  have hw₂t := (hasDerivAt_comp_pair (hasDerivAt_partialX_of_differentiableAt hu₁)
    (hasDerivAt_partialX_of_differentiableAt hu₂) hv₂ hl₂).deriv
  have hw₂x := (hasDerivAt_comp_pair (hasDerivAt_partialY_of_differentiableAt hu₁)
    (hasDerivAt_partialY_of_differentiableAt hu₂) hv₂ hl₂).deriv
  change partialX w₁ p = _ at hw₁t; change partialX w₂ p = _ at hw₂t
  change partialY w₁ p = _ at hw₁x; change partialY w₂ p = _ at hw₂x
  rw [← hw₁t, ← hw₁x] at h1 heqv; rw [← hw₂t, ← hw₂x] at h2 heqv
  rw [← quasilinear2x2Residual_fst, ← quasilinear2x2Residual_snd] at h1 h2 heqv
  exact ⟨h1, h2, by rw [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, heqv]⟩

/-- Equivalence between `riemannInvariant2x2Residual = 0` and `quasilinear2x2Residual = 0`. -/
theorem riemannInvariant2x2Residual_eq_zero_iff
    {A : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ v₁ v₂ : ℝ × ℝ → ℝ}
    {l₁ l₂ : ℝ × ℝ → ℝ × ℝ} {u₁ u₂ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hu₁ : DifferentiableAt ℝ u₁ p) (hu₂ : DifferentiableAt ℝ u₂ p)
    (hv₁ : DifferentiableAt ℝ v₁ (u₁ p, u₂ p)) (hv₂ : DifferentiableAt ℝ v₂ (u₁ p, u₂ p))
    (hl₁ : l₁ (u₁ p, u₂ p) = (partialX v₁ (u₁ p, u₂ p), partialY v₁ (u₁ p, u₂ p)))
    (hl₂ : l₂ (u₁ p, u₂ p) = (partialX v₂ (u₁ p, u₂ p), partialY v₂ (u₁ p, u₂ p)))
    (heig₁ : IsLeftEigenvector2x2 (l₁ (u₁ p, u₂ p)) (A (u₁ p, u₂ p))
      (lam₁ (v₁ (u₁ p, u₂ p), v₂ (u₁ p, u₂ p))))
    (heig₂ : IsLeftEigenvector2x2 (l₂ (u₁ p, u₂ p)) (A (u₁ p, u₂ p))
      (lam₂ (v₁ (u₁ p, u₂ p), v₂ (u₁ p, u₂ p))))
    (hdet : (l₁ (u₁ p, u₂ p)).1 * (l₂ (u₁ p, u₂ p)).2 -
      (l₁ (u₁ p, u₂ p)).2 * (l₂ (u₁ p, u₂ p)).1 ≠ 0) :
    riemannInvariant2x2Residual lam₁ lam₂ (fun q ↦ v₁ (u₁ q, u₂ q))
      (fun q ↦ v₂ (u₁ q, u₂ q)) p = 0 ↔ quasilinear2x2Residual A u₁ u₂ p = 0 := by
  rw [(riemannInvariant_diagonalization_equivalence hu₁ hu₂ hv₁ hv₂ hl₁ hl₂ heig₁ heig₂ hdet).2.2,
    Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, riemannInvariant2x2Residual_fst,
    riemannInvariant2x2Residual_snd]

/-- Curried `HasDerivAt` formulation of Riemann-invariant diagonalization for
$U_1, U_2 : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ at $(t, x)$. -/
theorem riemannInvariant_diagonalization_hasDerivAt
    {A : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ} {lam₁ lam₂ v₁ v₂ : ℝ × ℝ → ℝ}
    {l₁ l₂ : ℝ × ℝ → ℝ × ℝ} {U₁ U₂ : ℝ → ℝ → ℝ} {t x ut₁ ux₁ ut₂ ux₂ : ℝ}
    (ht₁ : HasDerivAt (fun s ↦ U₁ s x) ut₁ t) (hx₁ : HasDerivAt (fun y ↦ U₁ t y) ux₁ x)
    (ht₂ : HasDerivAt (fun s ↦ U₂ s x) ut₂ t) (hx₂ : HasDerivAt (fun y ↦ U₂ t y) ux₂ x)
    (hv₁ : DifferentiableAt ℝ v₁ (U₁ t x, U₂ t x)) (hv₂ : DifferentiableAt ℝ v₂ (U₁ t x, U₂ t x))
    (hl₁ : l₁ (U₁ t x, U₂ t x) = (partialX v₁ (U₁ t x, U₂ t x), partialY v₁ (U₁ t x, U₂ t x)))
    (hl₂ : l₂ (U₁ t x, U₂ t x) = (partialX v₂ (U₁ t x, U₂ t x), partialY v₂ (U₁ t x, U₂ t x)))
    (heig₁ : IsLeftEigenvector2x2 (l₁ (U₁ t x, U₂ t x)) (A (U₁ t x, U₂ t x))
      (lam₁ (v₁ (U₁ t x, U₂ t x), v₂ (U₁ t x, U₂ t x))))
    (heig₂ : IsLeftEigenvector2x2 (l₂ (U₁ t x, U₂ t x)) (A (U₁ t x, U₂ t x))
      (lam₂ (v₁ (U₁ t x, U₂ t x), v₂ (U₁ t x, U₂ t x))))
    (hdet : (l₁ (U₁ t x, U₂ t x)).1 * (l₂ (U₁ t x, U₂ t x)).2 -
      (l₁ (U₁ t x, U₂ t x)).2 * (l₂ (U₁ t x, U₂ t x)).1 ≠ 0) :
    let w₁ : ℝ → ℝ → ℝ := fun s y ↦ v₁ (U₁ s y, U₂ s y)
    let w₂ : ℝ → ℝ → ℝ := fun s y ↦ v₂ (U₁ s y, U₂ s y)
    let M := A (U₁ t x, U₂ t x)
    (ut₁ + M 0 0 * ux₁ + M 0 1 * ux₂ = 0 ∧ ut₂ + M 1 0 * ux₁ + M 1 1 * ux₂ = 0) ↔
      (HasDerivAt (fun s ↦ w₁ s x) (-lam₁ (w₁ t x, w₂ t x) * deriv (fun y ↦ w₁ t y) x) t ∧
       HasDerivAt (fun s ↦ w₂ s x) (-lam₂ (w₁ t x, w₂ t x) * deriv (fun y ↦ w₂ t y) x) t) := by
  intro w₁ w₂ M
  have hwt₁ := hasDerivAt_comp_pair ht₁ ht₂ hv₁ hl₁
  have hwt₂ := hasDerivAt_comp_pair ht₁ ht₂ hv₂ hl₂
  obtain ⟨_, _, heqv⟩ := riemannInvariant_linear_equiv heig₁ heig₂ hdet
    (dt₁ := ut₁) (dx₁ := ux₁) (dt₂ := ut₂) (dx₂ := ux₂)
  rw [← (hasDerivAt_comp_pair hx₁ hx₂ hv₁ hl₁).deriv,
    ← (hasDerivAt_comp_pair hx₁ hx₂ hv₂ hl₂).deriv] at heqv
  rw [heqv]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨hwt₁.congr_deriv (by linarith), hwt₂.congr_deriv (by linarith)⟩,
    fun ⟨hd₁, hd₂⟩ ↦ ⟨by linarith [hwt₁.unique hd₁], by linarith [hwt₂.unique hd₂]⟩⟩

end RiemannInvariantDiagonalization

/-! ### 3. Kong's $2 \times 2$ Riemann-Invariant System, Non-Vacuity, and Riccati Blowup -/

section KongRiemannInvariants

/-- Strict hyperbolicity predicate $\lambda_1(v_1, v_2) < \lambda_2(v_1, v_2)$
(`Theorem \ref{thm:kong}`, line 863). -/
def IsStrictlyHyperbolic2x2 (lam₁ lam₂ : ℝ × ℝ → ℝ) : Prop :=
  ∀ v : ℝ × ℝ, lam₁ v < lam₂ v

/-- Genuine nonlinearity predicate
$\partial_{v_1}\lambda_1 \ne 0 \land \partial_{v_2}\lambda_2 \ne 0$
(`Theorem \ref{thm:kong}`, line 865). -/
def IsGenuinelyNonlinear2x2 (lam₁ lam₂ : ℝ × ℝ → ℝ) : Prop :=
  ∀ v : ℝ × ℝ, partialX lam₁ v ≠ 0 ∧ partialY lam₂ v ≠ 0

/-- **Finite-time Riccati gradient blowup along a compressive characteristic** (lines 870–872,
887): if $w(0) < 0$ and $w'(t) \le -a_0 w(t)^2$ (`0 < a₀`) on $[0, T]$ (`0 ≤ T`), then
$w(t) < 0$ on $[0, T]$ and $T < \frac{1}{a_0 |w(0)|}$. -/
theorem riccati_characteristic_blowup_bound {w w' : ℝ → ℝ} {T a₀ : ℝ}
    (hT : 0 ≤ T) (ha₀ : 0 < a₀) (hw₀ : w 0 < 0)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt w (w' t) t)
    (hric : ∀ t ∈ Icc 0 T, w' t ≤ -a₀ * w t ^ 2) :
    (∀ t ∈ Icc 0 T, w t < 0) ∧ T < 1 / (a₀ * |w 0|) := by
  have hw_neg : ∀ t ∈ Icc 0 T, w t < 0 := by
    intro t ht; by_contra hnonneg; push Not at hnonneg
    have htpos : 0 < t := lt_of_le_of_ne ht.1 (by intro h0; subst h0; linarith)
    rcases exists_hasDerivAt_eq_slope w w' htpos
      (fun s hs ↦ (hderiv s (Icc_subset_Icc_right ht.2 hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ hderiv s (Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hs))) with ⟨c, hc, hsl⟩
    rw [sub_zero] at hsl
    have hcT : c ∈ Icc 0 T := Icc_subset_Icc_right ht.2 (Ioo_subset_Icc_self hc)
    have hdiff : w t - w 0 = w' c * t := (div_eq_iff htpos.ne').mp hsl.symm
    have hwc' : w' c ≤ 0 := by nlinarith [hric c hcT, sq_nonneg (w c)]
    linarith [mul_nonpos_of_nonpos_of_nonneg hwc' htpos.le]
  by_cases hT0 : T = 0
  · subst hT0; exact ⟨hw_neg, by have := abs_pos.mpr hw₀.ne; positivity⟩
  · have hTpos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
    have hinv : ∀ t ∈ Icc 0 T, HasDerivAt (fun s ↦ -(1 / w s)) (w' t / w t ^ 2) t := fun t ht ↦ by
      have hne : w t ≠ 0 := (hw_neg t ht).ne
      have h1 := ((hderiv t ht).inv hne).neg; simp only [← one_div] at h1
      exact h1.congr_deriv (by field_simp [hne])
    rcases exists_hasDerivAt_eq_slope (fun s ↦ -(1 / w s)) (fun s ↦ w' s / w s ^ 2) hTpos
      (fun s hs ↦ (hinv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hinv s (Ioo_subset_Icc_self hs)) with ⟨c, hc, hsl⟩
    rw [sub_zero] at hsl
    have hcIcc : c ∈ Icc 0 T := Ioo_subset_Icc_self hc
    have hquot : w' c / w c ^ 2 ≤ -a₀ := by
      rw [div_le_iff₀ (sq_pos_of_ne_zero (hw_neg c hcIcc).ne)]; nlinarith [hric c hcIcc]
    have hdiff : -(1 / w T) - -(1 / w 0) = (w' c / w c ^ 2) * T :=
      (div_eq_iff hTpos.ne').mp hsl.symm
    have hinv_le : -(1 / w T) - -(1 / w 0) ≤ -(a₀ * T) := by rw [hdiff]; nlinarith
    have hpos_invT : 0 < -(1 / w T) :=
      neg_pos.mpr (div_neg_of_pos_of_neg zero_lt_one (hw_neg T ⟨hT, le_rfl⟩))
    rw [abs_of_neg hw₀, lt_div_iff₀ (mul_pos ha₀ (neg_pos.mpr hw₀))]
    have hmul0 : -(1 / w 0) * (-w 0) = 1 := by field_simp [hw₀.ne]
    exact ⟨hw_neg, by nlinarith⟩

/-- **Symmetric opposite-sign compressive Riccati blowup bound**: when
$\partial_{v_i}\lambda_i < 0$ and $w(0) > 0$ so that $w'(t) \ge a_0 w(t)^2$ (`0 < a₀`) on
$[0, T]$, $w(t) > 0$ on $[0, T]$ and $T < \frac{1}{a_0 |w(0)|}$. -/
theorem riccati_characteristic_blowup_bound_symm {w w' : ℝ → ℝ} {T a₀ : ℝ}
    (hT : 0 ≤ T) (ha₀ : 0 < a₀) (hw₀ : 0 < w 0)
    (hderiv : ∀ t ∈ Icc 0 T, HasDerivAt w (w' t) t)
    (hric : ∀ t ∈ Icc 0 T, a₀ * w t ^ 2 ≤ w' t) :
    (∀ t ∈ Icc 0 T, 0 < w t) ∧ T < 1 / (a₀ * |w 0|) := by
  have hneg := riccati_characteristic_blowup_bound (w := fun t ↦ -w t) (w' := fun t ↦ -w' t)
    hT ha₀ (neg_lt_zero.mpr hw₀) (fun t ht ↦ (hderiv t ht).neg)
    (fun t ht ↦ by have := hric t ht; linarith [show (-w t) ^ 2 = w t ^ 2 by ring])
  exact ⟨fun t ht ↦ neg_lt_zero.mp (hneg.1 t ht), by simpa [abs_neg] using hneg.2⟩

/-- **Two-family characteristic Riccati blowup bound** (`Theorem \ref{thm:kong}`, lines
869–872): if $w_1, w_2$ satisfy compressive Riccati inequalities $w_i'(t) \le -a_i w_i(t)^2$
($a_i > 0$) and either $w_1(0) < 0$ or $w_2(0) < 0$, the corresponding family blows up before
$\frac{1}{a_i |w_i(0)|}$. -/
theorem riccati_two_family_blowup_bound {w₁ w₁' w₂ w₂' : ℝ → ℝ} {T a₁ a₂ : ℝ}
    (hT : 0 ≤ T) (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hcomp : w₁ 0 < 0 ∨ w₂ 0 < 0)
    (hderiv₁ : ∀ t ∈ Icc 0 T, HasDerivAt w₁ (w₁' t) t)
    (hderiv₂ : ∀ t ∈ Icc 0 T, HasDerivAt w₂ (w₂' t) t)
    (hric₁ : ∀ t ∈ Icc 0 T, w₁' t ≤ -a₁ * w₁ t ^ 2)
    (hric₂ : ∀ t ∈ Icc 0 T, w₂' t ≤ -a₂ * w₂ t ^ 2) :
    ((∀ t ∈ Icc 0 T, w₁ t < 0) ∧ T < 1 / (a₁ * |w₁ 0|)) ∨
      ((∀ t ∈ Icc 0 T, w₂ t < 0) ∧ T < 1 / (a₂ * |w₂ 0|)) :=
  hcomp.elim (fun h ↦ Or.inl (riccati_characteristic_blowup_bound hT ha₁ h hderiv₁ hric₁))
    (fun h ↦ Or.inr (riccati_characteristic_blowup_bound hT ha₂ h hderiv₂ hric₂))

private lemma arctan_system_props :
    let lam₁ : ℝ × ℝ → ℝ := fun v ↦ Real.arctan v.1 - 2
    let lam₂ : ℝ × ℝ → ℝ := fun v ↦ Real.arctan v.2 + 2
    IsStrictlyHyperbolic2x2 lam₁ lam₂ ∧ IsGenuinelyNonlinear2x2 lam₁ lam₂ ∧
      (∀ v : ℝ × ℝ, 0 < partialX lam₁ v ∧ 0 < partialY lam₂ v) := by
  intro lam₁ lam₂
  have hpos : ∀ v : ℝ × ℝ, 0 < partialX lam₁ v ∧ 0 < partialY lam₂ v := fun v ↦
    ⟨by rw [partialX_def, ((Real.hasDerivAt_arctan v.1).sub_const 2).deriv]; positivity,
     by rw [partialY_def, ((Real.hasDerivAt_arctan v.2).add_const 2).deriv]; positivity⟩
  refine ⟨fun v ↦ ?_, fun v ↦ ⟨(hpos v).1.ne', (hpos v).2.ne'⟩, hpos⟩
  dsimp only [lam₁, lam₂]
  linarith [Real.arctan_lt_pi_div_two v.1, Real.neg_pi_div_two_lt_arctan v.2, Real.pi_lt_four]

/-- **Non-vacuity witness for `IsStrictlyHyperbolic2x2` and `IsGenuinelyNonlinear2x2`**:
$\lambda_1(v_1, v_2) = \arctan v_1 - 2$ and $\lambda_2(v_1, v_2) = \arctan v_2 + 2$ are $C^\infty$
and satisfy $\lambda_1 < 0 < \lambda_2$ and $\partial_{v_1}\lambda_1, \partial_{v_2}\lambda_2 > 0$.
-/
theorem strictlyHyperbolic_genuinelyNonlinear_nonvacuous :
    ∃ lam₁ lam₂ : ℝ × ℝ → ℝ, ContDiff ℝ ⊤ lam₁ ∧ ContDiff ℝ ⊤ lam₂ ∧
      IsStrictlyHyperbolic2x2 lam₁ lam₂ ∧ IsGenuinelyNonlinear2x2 lam₁ lam₂ ∧
      (∀ v : ℝ × ℝ, 0 < partialX lam₁ v ∧ 0 < partialY lam₂ v) := by
  obtain ⟨hsh, hgn, hpos⟩ := arctan_system_props
  exact ⟨_, _, (Real.contDiff_arctan.comp contDiff_fst).sub contDiff_const,
    (Real.contDiff_arctan.comp contDiff_snd).add contDiff_const, hsh, hgn, hpos⟩

/-- **Non-vacuity witness for `riemannInvariant_diagonalization_equivalence`**:
an off-diagonally coupled strictly hyperbolic, genuinely nonlinear $2 \times 2$ system with
Riemann invariants $v_1(u) = u_1 + u_2$, $v_2(u) = u_1 - u_2$ ($\det Dv = -2 \ne 0$) and
non-constant state $(u_1(t, x), u_2(t, x)) = (x, 2t)$ solving both residuals at $(0, 0)$. -/
theorem riemannInvariant_diagonalization_nonvacuous :
    ∃ (A : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ) (lam₁ lam₂ v₁ v₂ : ℝ × ℝ → ℝ)
      (l₁ l₂ : ℝ × ℝ → ℝ × ℝ) (u₁ u₂ : ℝ × ℝ → ℝ),
      IsStrictlyHyperbolic2x2 lam₁ lam₂ ∧ IsGenuinelyNonlinear2x2 lam₁ lam₂ ∧ A (0, 0) 0 1 ≠ 0 ∧
      (∀ z : ℝ × ℝ,
        l₁ z = (partialX v₁ z, partialY v₁ z) ∧ l₂ z = (partialX v₂ z, partialY v₂ z) ∧
        IsLeftEigenvector2x2 (l₁ z) (A z) (lam₁ (v₁ z, v₂ z)) ∧
        IsLeftEigenvector2x2 (l₂ z) (A z) (lam₂ (v₁ z, v₂ z)) ∧
        (l₁ z).1 * (l₂ z).2 - (l₁ z).2 * (l₂ z).1 ≠ 0) ∧
      quasilinear2x2Residual A u₁ u₂ (0, 0) = 0 ∧
      riemannInvariant2x2Residual lam₁ lam₂
        (fun q ↦ v₁ (u₁ q, u₂ q)) (fun q ↦ v₂ (u₁ q, u₂ q)) (0, 0) = 0 := by
  let lam₁ : ℝ × ℝ → ℝ := fun v ↦ Real.arctan v.1 - 2
  let lam₂ : ℝ × ℝ → ℝ := fun v ↦ Real.arctan v.2 + 2
  obtain ⟨hsh, hgn, _⟩ := arctan_system_props
  let v₁ : ℝ × ℝ → ℝ := fun z ↦ z.1 + z.2; let v₂ : ℝ × ℝ → ℝ := fun z ↦ z.1 - z.2
  let l₁ : ℝ × ℝ → ℝ × ℝ := fun _ ↦ (1, 1); let l₂ : ℝ × ℝ → ℝ × ℝ := fun _ ↦ (1, -1)
  let A : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun z ↦
    let μ₁ := lam₁ (v₁ z, v₂ z); let μ₂ := lam₂ (v₁ z, v₂ z)
    mat2 ((μ₁ + μ₂) / 2) ((μ₁ - μ₂) / 2) ((μ₁ - μ₂) / 2) ((μ₁ + μ₂) / 2)
  let u₁ : ℝ × ℝ → ℝ := fun p ↦ p.2; let u₂ : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1
  have hpoint : ∀ z : ℝ × ℝ, l₁ z = (partialX v₁ z, partialY v₁ z) ∧
      l₂ z = (partialX v₂ z, partialY v₂ z) ∧
      IsLeftEigenvector2x2 (l₁ z) (A z) (lam₁ (v₁ z, v₂ z)) ∧
      IsLeftEigenvector2x2 (l₂ z) (A z) (lam₂ (v₁ z, v₂ z)) ∧
      (l₁ z).1 * (l₂ z).2 - (l₁ z).2 * (l₂ z).1 ≠ 0 := fun z ↦
    ⟨Prod.ext ((hasDerivAt_id z.1).add_const z.2).deriv.symm
        ((hasDerivAt_id z.2).const_add z.1).deriv.symm,
     Prod.ext ((hasDerivAt_id z.1).sub_const z.2).deriv.symm
        ((hasDerivAt_id z.2).const_sub z.1).deriv.symm,
     ⟨by dsimp [l₁, A]; ring, by dsimp [l₁, A]; ring⟩,
     ⟨by dsimp [l₂, A]; ring, by dsimp [l₂, A]; ring⟩, by norm_num⟩
  have hres : quasilinear2x2Residual A u₁ u₂ (0, 0) = 0 := by
    rw [Prod.ext_iff, quasilinear2x2Residual_fst, quasilinear2x2Residual_snd]
    simp only [A, lam₁, lam₂, v₁, v₂, u₁, u₂, partialX_def, partialY_def, mat2_zero_zero,
      mat2_zero_one, mat2_one_zero, mat2_one_one, deriv_const', deriv_id'', mul_zero, add_zero,
      zero_add, Real.arctan_zero, Prod.fst_zero, Prod.snd_zero]; norm_num
  obtain ⟨hl₁, hl₂, heig₁, heig₂, hdet⟩ := hpoint (u₁ (0, 0), u₂ (0, 0))
  exact ⟨A, lam₁, lam₂, v₁, v₂, l₁, l₂, u₁, u₂, hsh, hgn,
    by dsimp only [A, lam₁, lam₂, v₁, v₂]; rw [mat2_zero_one]; simp; norm_num, hpoint, hres,
    (riemannInvariant2x2Residual_eq_zero_iff differentiable_snd.differentiableAt
      ((differentiable_const 2).mul differentiable_fst).differentiableAt
      (differentiable_fst.add differentiable_snd).differentiableAt
      (differentiable_fst.sub differentiable_snd).differentiableAt
      hl₁ hl₂ heig₁ heig₂ hdet).mpr hres⟩

end KongRiemannInvariants

end Papers.arxiv_2312_17408
