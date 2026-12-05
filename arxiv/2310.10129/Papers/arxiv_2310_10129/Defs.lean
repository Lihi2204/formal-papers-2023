module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ognian Kassabov, Velichka Milousheva,
   "Minimal Timelike Surfaces in the Lorentz-Minkowski 3-space and Their Canonical Parameters",
   arXiv:2310.10129, https://arxiv.org/abs/2310.10129, DOI:
   https://doi.org/10.55630/serdica.2023.49.301-316. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuadraticAlgebra.SplitComplex
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions for Minimal Timelike Surfaces in $\mathbb{R}^3_1$

Shared carriers and definitions for Kassabov and Milousheva,
*Minimal Timelike Surfaces in the Lorentz-Minkowski 3-space and Their Canonical Parameters*
(`arXiv:2310.10129`, Serdica Math. J. 49 (2023), 301–316).
-/

@[expose] public section

namespace Papers.arxiv_2310_10129

/-! ### 1. Split-complex (double) numbers and holomorphicity -/

/-- The algebra of double (split-complex) numbers
$\mathbb{D} = \{a + \mathrm{j} b : \mathrm{j}^2 = 1\}$, reusing `SplitComplex ℝ` from
`PaperLib`. -/
abbrev Double : Type := SplitComplex ℝ

/-- The split-imaginary unit $\mathrm{j} \in \mathbb{D}$ satisfying $\mathrm{j}^2 = 1$. -/
def j : Double := QuadraticAlgebra.omega

/-- The hyperbolic quadratic norm $|z|^2 = z \bar{z} = a^2 - b^2$ on $\mathbb{D}$. -/
def doubleNorm (z : Double) : ℝ := QuadraticAlgebra.norm z

/-- First null coordinate $a - b$ of $z = a + \mathrm{j} b \in \mathbb{D}$. -/
def doubleNullMinus (z : Double) : ℝ := z.re - z.im

/-- Second null coordinate $a + b$ of $z = a + \mathrm{j} b \in \mathbb{D}$. -/
def doubleNullPlus (z : Double) : ℝ := z.re + z.im

/-- Coordinate conversion $\mathbb{D} \to \mathbb{R} \times \mathbb{R}$. -/
def doubleToPair (z : Double) : ℝ × ℝ := (z.re, z.im)

/-- Coordinate conversion $\mathbb{R} \times \mathbb{R} \to \mathbb{D}$. -/
def doubleOfPair (p : ℝ × ℝ) : Double := ⟨p.1, p.2⟩

/-- Hyperbolic exponential $e^{\varphi \mathrm{j}} = \cosh \varphi + \mathrm{j} \sinh \varphi$. -/
noncomputable def doubleExpJ (φ : ℝ) : Double := ⟨Real.cosh φ, Real.sinh φ⟩

/-- Split-complex exponential $e^{u + \mathrm{j} v} = e^u (\cosh v + \mathrm{j} \sinh v)$. -/
noncomputable def doubleExp (z : Double) : Double :=
  ⟨Real.exp z.re * Real.cosh z.im, Real.exp z.re * Real.sinh z.im⟩

/-- Totalized inverse $\bar{z} / |z|^2$ on $\mathbb{D}$; true multiplicative inverse when
`doubleNorm z ≠ 0`. -/
noncomputable def doubleInv (z : Double) : Double :=
  ⟨z.re / doubleNorm z, -z.im / doubleNorm z⟩

/-- Construct a split-complex map from two real functions on the null coordinates
$(u - v, u + v)$. -/
noncomputable def ofNullFuncs (fm fp : ℝ → ℝ) (z : Double) : Double :=
  SplitComplex.toNullCoordsFieldAlgEquiv.symm (fm (doubleNullMinus z), fp (doubleNullPlus z))

/-- Continuous $\mathbb{R}$-linear map corresponding to multiplication by `c : Double`
in coordinates $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def doubleMulCLM (c : Double) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ContinuousLinearMap.prod
    (c.re • ContinuousLinearMap.fst ℝ ℝ ℝ + c.im • ContinuousLinearMap.snd ℝ ℝ ℝ)
    (c.im • ContinuousLinearMap.fst ℝ ℝ ℝ + c.re • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Split-complex differentiability (holomorphicity): `f : Double → Double` has split-complex
derivative `f'` at `z` iff its coordinate representation has Fréchet derivative equal to
multiplication by `f'` (equivalently, differentiable and satisfying the split-Cauchy-Riemann
equations). -/
def HasSplitDerivAt (f : Double → Double) (f' z : Double) : Prop :=
  HasFDerivAt (fun p => doubleToPair (f (doubleOfPair p))) (doubleMulCLM f') (doubleToPair z)

/-- A 3-component split-complex curve `Ψ : Double → (Fin 3 → Double)` has split-complex
derivative `Ψ'` at `z`. -/
def HasSplitCurveDerivAt (Ψ : Double → (Fin 3 → Double)) (Ψ' : Fin 3 → Double) (z : Double) :
    Prop :=
  ∀ i : Fin 3, HasSplitDerivAt (fun w => Ψ w i) (Ψ' i) z

/-! ### 2. Lorentz-Minkowski 3-space $\mathbb{R}^3_1$ and Lorentz groups -/

/-- Ambient vector space $\mathbb{R}^3_1$ with signature $(-, +, +)$. -/
abbrev Vec3 : Type := Fin 3 → ℝ

/-- Standard Lorentz-Minkowski inner product $\langle x, y \rangle = -x_1 y_1 + x_2 y_2 + x_3 y_3$
(Section 2, eq. on p. 2). -/
def lorentzInner (x y : Vec3) : ℝ :=
  -x 0 * y 0 + x 1 * y 1 + x 2 * y 2

/-- Lorentzian cross product satisfying $\langle x \times_L y, z \rangle = \det(x, y, z)$. -/
def lorentzCross (x y : Vec3) : Vec3 :=
  ![-(x 1 * y 2 - x 2 * y 1), x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- Metric signature matrix $J = \mathrm{diag}(-1, 1, 1)$ of $\mathbb{R}^3_1$. -/
def lorentzJ : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![-1, 1, 1]

/-- The indefinite orthogonal group $O(1, 2) = \{A : A^T J A = J\}$. -/
def IsO12 (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  A.transpose * lorentzJ * A = lorentzJ

/-- The special indefinite orthogonal group $SO(1, 2) = \{A \in O(1, 2) : \det A = 1\}$. -/
def IsSO12 (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  IsO12 A ∧ A.det = 1

/-- The identity component $SO^+(1, 2) = \{A \in SO(1, 2) : A_{00} > 0\}$. -/
def IsSO12Plus (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  IsSO12 A ∧ 0 < A 0 0

/-! ### 3. Parametric surfaces, fundamental forms, curvatures, and canonical parameters -/

/-- First partial derivative $\mathbf{x}_u$ at `p = (u, v)`. -/
noncomputable def surfDu (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : Vec3 :=
  fderiv ℝ x p (1, 0)

/-- First partial derivative $\mathbf{x}_v$ at `p = (u, v)`. -/
noncomputable def surfDv (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : Vec3 :=
  fderiv ℝ x p (0, 1)

/-- Second partial derivative $\mathbf{x}_{uu}$ at `p = (u, v)`. -/
noncomputable def surfDuu (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : Vec3 :=
  fderiv ℝ (surfDu x) p (1, 0)

/-- Mixed partial derivative $\mathbf{x}_{uv}$ at `p = (u, v)`. -/
noncomputable def surfDuv (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : Vec3 :=
  fderiv ℝ (surfDu x) p (0, 1)

/-- Second partial derivative $\mathbf{x}_{vv}$ at `p = (u, v)`. -/
noncomputable def surfDvv (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : Vec3 :=
  fderiv ℝ (surfDv x) p (0, 1)

/-- First fundamental form coefficient $E = \langle \mathbf{x}_u, \mathbf{x}_u \rangle$. -/
noncomputable def fffE (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : ℝ :=
  lorentzInner (surfDu x p) (surfDu x p)

/-- First fundamental form coefficient $F = \langle \mathbf{x}_u, \mathbf{x}_v \rangle$. -/
noncomputable def fffF (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : ℝ :=
  lorentzInner (surfDu x p) (surfDv x p)

/-- First fundamental form coefficient $G = \langle \mathbf{x}_v, \mathbf{x}_v \rangle$. -/
noncomputable def fffG (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : ℝ :=
  lorentzInner (surfDv x p) (surfDv x p)

/-- Regular timelike condition $EG - F^2 < 0$ (indefinite induced metric). -/
def IsTimelikeAt (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : Prop :=
  fffE x p * fffG x p - (fffF x p) ^ 2 < 0

/-- Isothermal parameter condition $E = -G$ and $F = 0$. -/
def IsIsothermalAt (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : Prop :=
  fffE x p = -fffG x p ∧ fffF x p = 0

/-- Unnormalized Lorentzian normal vector $\mathbf{x}_u \times_L \mathbf{x}_v$. -/
noncomputable def normalCross (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : Vec3 :=
  lorentzCross (surfDu x p) (surfDv x p)

/-- Unit normal
$\mathbf{U} = (\mathbf{x}_u \times_L \mathbf{x}_v) / |\mathbf{x}_u \times_L \mathbf{x}_v|$. -/
noncomputable def unitNormal (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : Vec3 :=
  (Real.sqrt (lorentzInner (normalCross x p) (normalCross x p)))⁻¹ • normalCross x p

/-- Second fundamental form coefficient $L = \langle \mathbf{U}, \mathbf{x}_{uu} \rangle$. -/
noncomputable def sffL (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : ℝ :=
  lorentzInner (unitNormal x p) (surfDuu x p)

/-- Second fundamental form coefficient $M = \langle \mathbf{U}, \mathbf{x}_{uv} \rangle$. -/
noncomputable def sffM (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : ℝ :=
  lorentzInner (unitNormal x p) (surfDuv x p)

/-- Second fundamental form coefficient $N = \langle \mathbf{U}, \mathbf{x}_{vv} \rangle$. -/
noncomputable def sffN (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : ℝ :=
  lorentzInner (unitNormal x p) (surfDvv x p)

/-- Gauss curvature $K = (LN - M^2) / (EG - F^2)$. -/
noncomputable def gaussCurvature (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : ℝ :=
  (sffL x p * sffN x p - (sffM x p) ^ 2) / (fffE x p * fffG x p - (fffF x p) ^ 2)

/-- Mean curvature $H = (EN - 2FM + GL) / (2(EG - F^2))$. -/
noncomputable def meanCurvature (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : ℝ :=
  (fffE x p * sffN x p - 2 * fffF x p * sffM x p + fffG x p * sffL x p) /
    (2 * (fffE x p * fffG x p - (fffF x p) ^ 2))

/-- Minimal surface condition $H = 0$. -/
def IsMinimalAt (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : Prop :=
  meanCurvature x p = 0

/-- Canonical parameters for a minimal timelike surface with $K < 0$ (eq. `eq:principal`). -/
def IsCanonicalNegAt (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : Prop :=
  gaussCurvature x p < 0 ∧
  -fffE x p = fffG x p ∧
  fffG x p = (Real.sqrt (-gaussCurvature x p))⁻¹ ∧
  fffF x p = 0 ∧
  sffL x p = -1 ∧ sffM x p = 0 ∧ sffN x p = -1

/-- Canonical parameters for a minimal timelike surface with $K > 0$ (eq. `eq:asymptotic`). -/
def IsCanonicalPosAt (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : Prop :=
  0 < gaussCurvature x p ∧
  fffE x p = -fffG x p ∧
  fffE x p = (Real.sqrt (gaussCurvature x p))⁻¹ ∧
  fffF x p = 0 ∧
  sffL x p = 0 ∧ sffM x p = 1 ∧ sffN x p = 0

/-! ### 4. Weierstrass curves, Enneper surfaces, and intrinsic invariants -/

/-- General Weierstrass integrand $(-\frac{1}{2} f(1+g^2), \frac{\mathrm{j}}{2} f(1-g^2), fg)$. -/
noncomputable def weierstrassIntegrand (f g : Double) : Fin 3 → Double :=
  ![(-(1 / 2 : ℝ)) • (f * (1 + g ^ 2)), (1 / 2 : ℝ) • (j * f * (1 - g ^ 2)), f * g]

/-- Canonical Weierstrass integrand (eq. `eq:2.2`) with $f = 1 / g'$. -/
noncomputable def canonicalIntegrand (g g' : Double) : Fin 3 → Double :=
  weierstrassIntegrand (doubleInv g') g

/-- `Ψ` is a Weierstrass curve on `U` generated by `(f, g)` (eq. `eq:3.1`). -/
def IsWeierstrassCurveOn (U : Set Double) (Ψ : Double → (Fin 3 → Double))
    (f g : Double → Double) : Prop :=
  ∀ z ∈ U, HasSplitCurveDerivAt Ψ (weierstrassIntegrand (f z) (g z)) z

/-- `Φ` is a canonical Weierstrass curve on `U` generated by `g` with derivative `g'`
(eq. `eq:2.2`). -/
def IsCanonicalWeierstrassCurveOn (U : Set Double) (Φ : Double → (Fin 3 → Double))
    (g g' : Double → Double) : Prop :=
  ∀ z ∈ U, HasSplitDerivAt g (g' z) z ∧ IsUnit (g' z) ∧
    HasSplitCurveDerivAt Φ (canonicalIntegrand (g z) (g' z)) z

/-- Real part $\mathbf{x}(u, v) = \mathrm{Re}(\Psi(u + \mathrm{j} v))$ of a split-complex curve. -/
def curveRePart (Ψ : Double → (Fin 3 → Double)) (p : ℝ × ℝ) : Vec3 :=
  fun i => (Ψ (doubleOfPair p) i).re

/-- Split-imaginary part $\mathbf{y}(u, v) = \mathrm{Im}_{\mathrm{j}}(\Psi(u + \mathrm{j} v))$. -/
def curveImPart (Ψ : Double → (Fin 3 → Double)) (p : ℝ × ℝ) : Vec3 :=
  fun i => (Ψ (doubleOfPair p) i).im

/-- Classical timelike Enneper surface of negative Gauss curvature (Section 2, p. 3). -/
noncomputable def enneperNeg (p : ℝ × ℝ) : Vec3 :=
  ![-(p.1 / 6) * (p.1 ^ 2 + 3 * p.2 ^ 2 + 3),
    -(p.2 / 6) * (3 * p.1 ^ 2 + p.2 ^ 2 - 3),
    (1 / 2) * (p.1 ^ 2 + p.2 ^ 2)]

/-- Classical timelike Enneper surface of positive Gauss curvature (Section 2, p. 3). -/
noncomputable def enneperPos (p : ℝ × ℝ) : Vec3 :=
  ![-(p.2 / 6) * (3 * p.1 ^ 2 + p.2 ^ 2 + 3),
    -(p.1 / 6) * (p.1 ^ 2 + 3 * p.2 ^ 2 - 3),
    p.1 * p.2]

/-- A surface parametrization has polynomial components of total degree 3 in $(u, v)$. -/
def IsCubicPolynomialParam (x : ℝ × ℝ → Vec3) : Prop :=
  ∃ p : Fin 3 → MvPolynomial (Fin 2) ℝ,
    (∀ i q, x q i = MvPolynomial.eval ![q.1, q.2] (p i)) ∧
    (∀ i, (p i).totalDegree ≤ 3) ∧
    (∃ i, (p i).totalDegree = 3)

/-- Intrinsic squared norm $\|\nabla_I K\|_I^2 = g^{ij} K_i K_j$ of the gradient of $K$. -/
noncomputable def gradKNormSq (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : ℝ :=
  let Ku := fderiv ℝ (gaussCurvature x) p (1, 0)
  let Kv := fderiv ℝ (gaussCurvature x) p (0, 1)
  (fffG x p * Ku ^ 2 - 2 * fffF x p * Ku * Kv + fffE x p * Kv ^ 2) /
    (fffE x p * fffG x p - (fffF x p) ^ 2)

/-- Isometry-, homothety-, and reparametrization-invariant intrinsic scalar
$I_1 = \|\nabla_I K\|_I^2 / K^3$. -/
noncomputable def homothetyInvariantI1 (x : ℝ × ℝ → Vec3) (p : ℝ × ℝ) : ℝ :=
  gradKNormSq x p / (gaussCurvature x p) ^ 3

/-- Local congruence of two surfaces up to $O(1,2)$ motion, translation, nonzero homothety,
and $C^3$ local diffeomorphism reparametrization around `p₀ ↦ q₀`. -/
def IsLocallyCongruentUpToHomothetyAt (x y : ℝ × ℝ → Vec3) (p₀ q₀ : ℝ × ℝ) : Prop :=
  ∃ (lam : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Vec3) (φ : ℝ × ℝ → ℝ × ℝ),
    lam ≠ 0 ∧ IsO12 A ∧ φ p₀ = q₀ ∧ ContDiffAt ℝ 3 φ p₀ ∧
    (fderiv ℝ φ p₀ (1, 0)).1 * (fderiv ℝ φ p₀ (0, 1)).2 -
      (fderiv ℝ φ p₀ (1, 0)).2 * (fderiv ℝ φ p₀ (0, 1)).1 ≠ 0 ∧
    ∀ᶠ p in nhds p₀, x p = lam • A.mulVec (y (φ p)) + c

end Papers.arxiv_2310_10129
