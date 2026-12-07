module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Shreyas
   Sundaram, "The Minimizer of the Sum of Two Strongly Convex Functions", arXiv:2305.13134 (v2),
   https://arxiv.org/abs/2305.13134, DOI: https://doi.org/10.1080/02331934.2024.2402923.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

/-!
# Definitions for the Minimizer Region of Two Strongly Convex Functions

Core definitions and definitional API for `arXiv:2305.13134v2` (Kuwaranancharoen and Sundaram,
*The Minimizer of the Sum of Two Strongly Convex Functions*).

## Main declarations

* Function classes: `strongConvexClass` ($\mathcal{S}(x^*, \sigma)$), `quadFun`,
  `minEigenvalue`, `quadClass` ($\mathcal{Q}^{(n)}(x^*, \sigma)$), `satisfiesRSI`,
  `isRestrictedStronglyConvex`.
* Canonical coordinates: `unitVecE1`, `canonicalX1`, `canonicalX2`, `tailVec`.
* Potential solution region and approximations: `solutionRegion` ($\mathcal{M}$),
  `validDomain`, `phiTilde` ($\tilde{\phi}_i$), `alphaAngle` ($\alpha_i$),
  `psiAngle` ($\psi$), `varphiGap` ($\varphi$), `tangentSet` ($\mathcal{X}$),
  `outerApprox` ($\mathcal{M}^\uparrow$), `innerApprox` ($\mathcal{M}_\downarrow$).
* Geometric and algebraic boundary objects: `unitDir`, `gradAngle`, `gradLowerBound`,
  `signedAngle2D`, `algBoundarySet` ($\mathcal{T}$), `strictAngleSet` ($\widetilde{\mathcal{T}}$),
  `gammaParam`, `betaParam`, `lambda1`, `lambda2`, `nu1`, `nu2`, `halfSpacePlus`,
  `halfSpaceMinus`, `seamSet1`, `seamSet2`, `admissibleAngleSet` ($\Phi_i$).
* Correspondence and discussion objects: `funcPairs` ($\mathcal{F}_{\mathcal{S}}(x)$),
  `quadPairs` ($\mathcal{F}_{\mathcal{Q}}(x)$), `oneShotPoint` ($\mathbf{p}$).

## Source correspondence

* `contents/sec-preliminaries.tex`:
  `\eqref{def: angle func}`, `\eqref{def: ball B}`, `\eqref{def: strongly cvx}`,
  `\eqref{def: Quadratic Coll}`.
* `contents/sec-problem.tex`:
  `\eqref{def: set M}`, `\eqref{def: set B}`, `\eqref{def: phi tilde}`,
  `\eqref{def: alpha_i}`, `\eqref{def: psi}`, `\eqref{def: set X}`,
  `\eqref{def: set M up}`, `\eqref{def: set M down}`.
* `contents/sec-outer.tex`:
  `\eqref{def: unit vector}`, `\eqref{def: phi_i}`, `\eqref{eqn: L_lb}`,
  `\eqref{def: distance}`, `\eqref{def: set T}`, `\eqref{def: gamma beta}`,
  `\eqref{var: lambda}`, `\eqref{var: nu}`, `\eqref{def: set H_i}`,
  `\eqref{def: set T tilde}`, `\eqref{def: varphi}`.
* `contents/sec-inner.tex`:
  `\eqref{def: Phi}`, `\eqref{def: set C_i}`.
* `contents/sec-discussion.tex`:
  `\label{thm: correspondance}`, `\eqref{eqn: point p}`, `\eqref{def: RSI}`.

## Formalization Notes

None in this definitions module.
-/

@[expose] public section

namespace Papers.arxiv_2305_13134

open Set Metric InnerProductGeometry
open scoped InnerProductSpace

section FunctionClasses

/-- A real symmetric matrix is Hermitian. -/
theorem isSymm_to_isHermitian {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    Q.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hQ

/-- The class $\mathcal{S}(x^*, \sigma)$ of differentiable $\sigma$-strongly convex functions
on $\mathbb{R}^n$ attaining their global minimum at $x^*$. -/
def strongConvexClass {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {f | Differentiable ℝ f ∧ StrongConvexOn Set.univ σ f ∧ IsMinOn f Set.univ xStar}

@[simp]
theorem mem_strongConvexClass_iff {n : ℕ} {xStar : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    f ∈ strongConvexClass xStar σ ↔
      Differentiable ℝ f ∧ StrongConvexOn Set.univ σ f ∧ IsMinOn f Set.univ xStar :=
  Iff.rfl

/-- A quadratic function $f(x; Q, b, c) = \frac{1}{2} \langle Q x, x \rangle + \langle b, x \rangle
+ c$ on $\mathbb{R}^n$. -/
noncomputable def quadFun {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin Q x, x⟫_ℝ + ⟪b, x⟫_ℝ + c

theorem quadFun_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) :
    quadFun Q b c = fun x ↦ (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin Q x, x⟫_ℝ + ⟪b, x⟫_ℝ + c :=
  rfl

@[simp]
theorem quadFun_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadFun Q b c x = (1 / 2 : ℝ) * ⟪Matrix.toEuclideanLin Q x, x⟫_ℝ + ⟪b, x⟫_ℝ + c :=
  rfl

/-- The minimum real eigenvalue $\lambda_{\min}(Q)$ of a real symmetric $n \times n$ matrix
for $n \ge 1$. -/
noncomputable def minEigenvalue {n : ℕ} [NeZero n] (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.IsSymm) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (isSymm_to_isHermitian hQ).eigenvalues

theorem minEigenvalue_def {n : ℕ} [NeZero n] (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Q.IsSymm) :
    minEigenvalue Q hQ =
      Finset.univ.inf' Finset.univ_nonempty (isSymm_to_isHermitian hQ).eigenvalues :=
  rfl

/-- The class $\mathcal{Q}^{(n)}(x^*, \sigma)$ of quadratic functions
$f(x; Q, b, c)$ with symmetric $Q$ satisfying $\lambda_{\min}(Q) = \sigma$ and $Q x^* = -b$. -/
def quadClass {n : ℕ} [NeZero n] (xStar : EuclideanSpace ℝ (Fin n)) (σ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {f | ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsSymm) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ),
    f = quadFun Q b c ∧ minEigenvalue Q hQ = σ ∧ Matrix.toEuclideanLin Q xStar = -b}

@[simp]
theorem mem_quadClass_iff {n : ℕ} [NeZero n] {xStar : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    f ∈ quadClass xStar σ ↔
      ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : Q.IsSymm) (b : EuclideanSpace ℝ (Fin n)) (c : ℝ),
        f = quadFun Q b c ∧ minEigenvalue Q hQ = σ ∧ Matrix.toEuclideanLin Q xStar = -b :=
  Iff.rfl

/-- The potential solution region $\mathcal{M}(x_1^*, x_2^*, \sigma_1, \sigma_2, L)$ of
minimizers of $f_1 + f_2$ for $f_i \in \mathcal{S}(x_i^*, \sigma_i)$ with
$\|\nabla f_1(x)\| = \|\nabla f_2(x)\| \le L$. -/
def solutionRegion {n : ℕ} (x₁Star x₂Star : EuclideanSpace ℝ (Fin n))
    (σ₁ σ₂ L : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ f₁ ∈ strongConvexClass x₁Star σ₁, ∃ f₂ ∈ strongConvexClass x₂Star σ₂,
    gradient f₁ x = -gradient f₂ x ∧ ‖gradient f₁ x‖ = ‖gradient f₂ x‖ ∧ ‖gradient f₁ x‖ ≤ L}

@[simp]
theorem mem_solutionRegion_iff {n : ℕ} {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)}
    {σ₁ σ₂ L : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ solutionRegion x₁Star x₂Star σ₁ σ₂ L ↔
      ∃ f₁ ∈ strongConvexClass x₁Star σ₁, ∃ f₂ ∈ strongConvexClass x₂Star σ₂,
        gradient f₁ x = -gradient f₂ x ∧ ‖gradient f₁ x‖ = ‖gradient f₂ x‖ ∧
          ‖gradient f₁ x‖ ≤ L :=
  Iff.rfl

/-- The correspondence fiber $\mathcal{F}_{\mathcal{S}}(x)$ of strongly convex function pairs
realizing $x$ as a minimizer of $f_1 + f_2$ with gradient norm bounded by $L$. -/
def funcPairs {n : ℕ} (x₁Star x₂Star : EuclideanSpace ℝ (Fin n))
    (σ₁ σ₂ L : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set ((EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ)) :=
  {p | p.1 ∈ strongConvexClass x₁Star σ₁ ∧ p.2 ∈ strongConvexClass x₂Star σ₂ ∧
    gradient p.1 x = -gradient p.2 x ∧ ‖gradient p.1 x‖ = ‖gradient p.2 x‖ ∧
      ‖gradient p.1 x‖ ≤ L}

@[simp]
theorem mem_funcPairs_iff {n : ℕ} {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)}
    {σ₁ σ₂ L : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {p : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ)} :
    p ∈ funcPairs x₁Star x₂Star σ₁ σ₂ L x ↔
      p.1 ∈ strongConvexClass x₁Star σ₁ ∧ p.2 ∈ strongConvexClass x₂Star σ₂ ∧
        gradient p.1 x = -gradient p.2 x ∧ ‖gradient p.1 x‖ = ‖gradient p.2 x‖ ∧
          ‖gradient p.1 x‖ ≤ L :=
  Iff.rfl

/-- The quadratic correspondence fiber $\mathcal{F}_{\mathcal{Q}}(x)$ of strongly convex
quadratic function pairs with curvature at least $\sigma_i$ realizing $x$. -/
def quadPairs {n : ℕ} [NeZero n] (x₁Star x₂Star : EuclideanSpace ℝ (Fin n))
    (σ₁ σ₂ L : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Set ((EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ)) :=
  {p | (∃ s₁ ≥ σ₁, p.1 ∈ quadClass x₁Star s₁) ∧ (∃ s₂ ≥ σ₂, p.2 ∈ quadClass x₂Star s₂) ∧
    gradient p.1 x = -gradient p.2 x ∧ ‖gradient p.1 x‖ = ‖gradient p.2 x‖ ∧
      ‖gradient p.1 x‖ ≤ L}

@[simp]
theorem mem_quadPairs_iff {n : ℕ} [NeZero n] {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)}
    {σ₁ σ₂ L : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    {p : (EuclideanSpace ℝ (Fin n) → ℝ) × (EuclideanSpace ℝ (Fin n) → ℝ)} :
    p ∈ quadPairs x₁Star x₂Star σ₁ σ₂ L x ↔
      (∃ s₁ ≥ σ₁, p.1 ∈ quadClass x₁Star s₁) ∧ (∃ s₂ ≥ σ₂, p.2 ∈ quadClass x₂Star s₂) ∧
        gradient p.1 x = -gradient p.2 x ∧ ‖gradient p.1 x‖ = ‖gradient p.2 x‖ ∧
          ‖gradient p.1 x‖ ≤ L :=
  Iff.rfl

end FunctionClasses

section CanonicalCoordinates

/-- The first standard basis vector $\boldsymbol{e}_1 \in \mathbb{R}^n$ for $n \ge 1$. -/
noncomputable def unitVecE1 (n : ℕ) [NeZero n] : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single 0 1

theorem unitVecE1_def (n : ℕ) [NeZero n] :
    unitVecE1 n = EuclideanSpace.single (0 : Fin n) (1 : ℝ) :=
  rfl

@[simp]
theorem unitVecE1_apply (n : ℕ) [NeZero n] (i : Fin n) :
    unitVecE1 n i = if i = 0 then 1 else 0 := by
  simp [unitVecE1, PiLp.single_apply]

@[simp]
theorem norm_unitVecE1 (n : ℕ) [NeZero n] : ‖unitVecE1 n‖ = 1 := by
  simp [unitVecE1]

@[simp]
theorem inner_unitVecE1_right {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, unitVecE1 n⟫_ℝ = x 0 := by
  simp [unitVecE1, EuclideanSpace.inner_single_right]

@[simp]
theorem inner_unitVecE1_left {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ⟪unitVecE1 n, x⟫_ℝ = x 0 := by
  simp [unitVecE1, EuclideanSpace.inner_single_left]

/-- The first canonical minimizer $x_1^* = (-r, \mathbf{0}) \in \mathbb{R}^n$. -/
noncomputable def canonicalX1 {n : ℕ} [NeZero n] (r : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (-r) • unitVecE1 n

theorem canonicalX1_def {n : ℕ} [NeZero n] (r : ℝ) :
    canonicalX1 (n := n) r = (-r) • unitVecE1 n :=
  rfl

@[simp]
theorem canonicalX1_apply {n : ℕ} [NeZero n] (r : ℝ) (i : Fin n) :
    canonicalX1 (n := n) r i = if i = 0 then -r else 0 := by
  by_cases hi : i = 0 <;> simp [canonicalX1, hi]

/-- The second canonical minimizer $x_2^* = (r, \mathbf{0}) \in \mathbb{R}^n$. -/
noncomputable def canonicalX2 {n : ℕ} [NeZero n] (r : ℝ) : EuclideanSpace ℝ (Fin n) :=
  r • unitVecE1 n

theorem canonicalX2_def {n : ℕ} [NeZero n] (r : ℝ) :
    canonicalX2 (n := n) r = r • unitVecE1 n :=
  rfl

@[simp]
theorem canonicalX2_apply {n : ℕ} [NeZero n] (r : ℝ) (i : Fin n) :
    canonicalX2 (n := n) r i = if i = 0 then r else 0 := by
  by_cases hi : i = 0 <;> simp [canonicalX2, hi]

/-- The orthogonal complement component $\tilde{\mathbf{x}}$ of $x = (x_1, \tilde{\mathbf{x}})$
embedded in $\mathbb{R}^n$ as $x - x_1 \boldsymbol{e}_1$. -/
noncomputable def tailVec {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  x - (x 0) • unitVecE1 n

theorem tailVec_def {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    tailVec x = x - (x 0) • unitVecE1 n :=
  rfl

@[simp]
theorem tailVec_apply {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    tailVec x i = if i = 0 then 0 else x i := by
  by_cases hi : i = 0 <;> simp [tailVec, hi]

@[simp]
theorem tailVec_zero {n : ℕ} [NeZero n] : tailVec (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [tailVec]

theorem inner_tailVec_unitVecE1 {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ⟪tailVec x, unitVecE1 n⟫_ℝ = 0 := by
  simp [tailVec, inner_sub_left, inner_smul_left]

@[simp]
theorem tailVec_canonicalX1 {n : ℕ} [NeZero n] (r : ℝ) :
    tailVec (canonicalX1 (n := n) r) = 0 := by
  ext i
  by_cases hi : i = 0 <;> simp [hi]

@[simp]
theorem tailVec_canonicalX2 {n : ℕ} [NeZero n] (r : ℝ) :
    tailVec (canonicalX2 (n := n) r) = 0 := by
  ext i
  by_cases hi : i = 0 <;> simp [hi]

end CanonicalCoordinates

section AnglesAndApproximations

/-- The signed angle $\measuredangle(u, v) = \arcsin\big(\frac{u_2 v_1 - u_1 v_2}{\|u\|\|v\|}\big)$
for vectors in $\mathbb{R}^2$. -/
noncomputable def signedAngle2D (u v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arcsin ((u 1 * v 0 - u 0 * v 1) / (‖u‖ * ‖v‖))

theorem signedAngle2D_def (u v : EuclideanSpace ℝ (Fin 2)) :
    signedAngle2D u v = Real.arcsin ((u 1 * v 0 - u 0 * v 1) / (‖u‖ * ‖v‖)) :=
  rfl

/-- The unit direction vector $\mathbf{u}(x) = (x - x^*) / \|x - x^*\|$. -/
noncomputable def unitDir {n : ℕ} (xStar x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  (‖x - xStar‖⁻¹) • (x - xStar)

theorem unitDir_def {n : ℕ} (xStar x : EuclideanSpace ℝ (Fin n)) :
    unitDir xStar x = (‖x - xStar‖⁻¹) • (x - xStar) :=
  rfl

/-- The gradient angle $\phi(x) = \angle(\nabla f(x), \mathbf{u}(x))$. -/
noncomputable def gradAngle {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  angle (gradient f x) (unitDir xStar x)

theorem gradAngle_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (xStar x : EuclideanSpace ℝ (Fin n)) :
    gradAngle f xStar x = angle (gradient f x) (unitDir xStar x) :=
  rfl

/-- The strong-convexity gradient-norm lower bound $\underline{L}(x) = \sigma \|x - x^*\|$. -/
noncomputable def gradLowerBound {n : ℕ} (σ : ℝ) (xStar x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  σ * ‖x - xStar‖

theorem gradLowerBound_def {n : ℕ} (σ : ℝ) (xStar x : EuclideanSpace ℝ (Fin n)) :
    gradLowerBound σ xStar x = σ * ‖x - xStar‖ :=
  rfl

/-- The valid domain $(\overline{\mathcal{B}}_1 \cap \overline{\mathcal{B}}_2)
\setminus \{x_1^*, x_2^*\}$ where $\tilde{\phi}_1$, $\tilde{\phi}_2$, and $\psi$ are
simultaneously defined. -/
noncomputable def validDomain {n : ℕ} (x₁Star x₂Star : EuclideanSpace ℝ (Fin n))
    (σ₁ σ₂ L : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  (closedBall x₁Star (L / σ₁) ∩ closedBall x₂Star (L / σ₂)) \ {x₁Star, x₂Star}

@[simp]
theorem mem_validDomain_iff {n : ℕ} {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)}
    {σ₁ σ₂ L : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ validDomain x₁Star x₂Star σ₁ σ₂ L ↔
      (x ∈ closedBall x₁Star (L / σ₁) ∧ x ∈ closedBall x₂Star (L / σ₂)) ∧
        x ≠ x₁Star ∧ x ≠ x₂Star := by
  simp [validDomain, not_or]

/-- The maximum admissible gradient deviation angle
$\tilde{\phi}(x) = \arccos\big(\frac{\sigma}{L} \|x - x^*\|\big)$. -/
noncomputable def phiTilde {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) (σ L : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.arccos (σ / L * ‖x - xStar‖)

theorem phiTilde_def {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n)) (σ L : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    phiTilde xStar σ L x = Real.arccos (σ / L * ‖x - xStar‖) :=
  rfl

/-- The angle $\alpha(x) = \angle(x - x^*, x_2^* - x_1^*)$. -/
noncomputable def alphaAngle {n : ℕ} (xStar x₁Star x₂Star x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  angle (x - xStar) (x₂Star - x₁Star)

theorem alphaAngle_def {n : ℕ} (xStar x₁Star x₂Star x : EuclideanSpace ℝ (Fin n)) :
    alphaAngle xStar x₁Star x₂Star x = angle (x - xStar) (x₂Star - x₁Star) :=
  rfl

/-- The separation angle $\psi(x) = \pi - (\alpha_2(x) - \alpha_1(x))$. -/
noncomputable def psiAngle {n : ℕ} (x₁Star x₂Star x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.pi - (alphaAngle x₂Star x₁Star x₂Star x - alphaAngle x₁Star x₁Star x₂Star x)

theorem psiAngle_def {n : ℕ} (x₁Star x₂Star x : EuclideanSpace ℝ (Fin n)) :
    psiAngle x₁Star x₂Star x =
      Real.pi - (alphaAngle x₂Star x₁Star x₂Star x - alphaAngle x₁Star x₁Star x₂Star x) :=
  rfl

/-- The angle-gap function $\varphi(x) = \tilde{\phi}_1(x) + \tilde{\phi}_2(x) - \psi(x)$. -/
noncomputable def varphiGap {n : ℕ} (x₁Star x₂Star : EuclideanSpace ℝ (Fin n))
    (σ₁ σ₂ L : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  phiTilde x₁Star σ₁ L x + phiTilde x₂Star σ₂ L x - psiAngle x₁Star x₂Star x

theorem varphiGap_def {n : ℕ} (x₁Star x₂Star : EuclideanSpace ℝ (Fin n))
    (σ₁ σ₂ L : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    varphiGap x₁Star x₂Star σ₁ σ₂ L x =
      phiTilde x₁Star σ₁ L x + phiTilde x₂Star σ₂ L x - psiAngle x₁Star x₂Star x :=
  rfl

/-- The tangent-point set $\mathcal{X}$, nonempty precisely when
$\|x_2^* - x_1^*\| = L (1/\sigma_1 + 1/\sigma_2)$. -/
noncomputable def tangentSet {n : ℕ} (x₁Star x₂Star : EuclideanSpace ℝ (Fin n))
    (σ₁ σ₂ L : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  by
    classical
    exact if ‖x₂Star - x₁Star‖ = L * (1 / σ₁ + 1 / σ₂) then
      {x | ‖x - x₁Star‖ = L / σ₁ ∧ ‖x - x₂Star‖ = L / σ₂}
    else ∅

theorem mem_tangentSet_iff {n : ℕ} {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)}
    {σ₁ σ₂ L : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ tangentSet x₁Star x₂Star σ₁ σ₂ L ↔
      ‖x₂Star - x₁Star‖ = L * (1 / σ₁ + 1 / σ₂) ∧
        ‖x - x₁Star‖ = L / σ₁ ∧ ‖x - x₂Star‖ = L / σ₂ := by
  classical
  by_cases h : ‖x₂Star - x₁Star‖ = L * (1 / σ₁ + 1 / σ₂) <;> simp [tangentSet, h]

/-- The outer approximation $\mathcal{M}^\uparrow = \{x \in \mathrm{dom}(\varphi) :
\tilde{\phi}_1(x) + \tilde{\phi}_2(x) \ge \psi(x)\}$. -/
def outerApprox {n : ℕ} (x₁Star x₂Star : EuclideanSpace ℝ (Fin n))
    (σ₁ σ₂ L : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ validDomain x₁Star x₂Star σ₁ σ₂ L |
    phiTilde x₁Star σ₁ L x + phiTilde x₂Star σ₂ L x ≥ psiAngle x₁Star x₂Star x}

@[simp]
theorem mem_outerApprox_iff {n : ℕ} {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)}
    {σ₁ σ₂ L : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ outerApprox x₁Star x₂Star σ₁ σ₂ L ↔
      x ∈ validDomain x₁Star x₂Star σ₁ σ₂ L ∧
        psiAngle x₁Star x₂Star x ≤ phiTilde x₁Star σ₁ L x + phiTilde x₂Star σ₂ L x :=
  Iff.rfl

/-- The strict angle-inequality set $\widetilde{\mathcal{T}} = \{x \in \mathrm{dom}(\varphi) :
\tilde{\phi}_1(x) + \tilde{\phi}_2(x) > \psi(x)\}$. -/
def strictAngleSet {n : ℕ} (x₁Star x₂Star : EuclideanSpace ℝ (Fin n))
    (σ₁ σ₂ L : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ validDomain x₁Star x₂Star σ₁ σ₂ L |
    phiTilde x₁Star σ₁ L x + phiTilde x₂Star σ₂ L x > psiAngle x₁Star x₂Star x}

@[simp]
theorem mem_strictAngleSet_iff {n : ℕ} {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)}
    {σ₁ σ₂ L : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ strictAngleSet x₁Star x₂Star σ₁ σ₂ L ↔
      x ∈ validDomain x₁Star x₂Star σ₁ σ₂ L ∧
        psiAngle x₁Star x₂Star x < phiTilde x₁Star σ₁ L x + phiTilde x₂Star σ₂ L x :=
  Iff.rfl

/-- The inner approximation $\mathcal{M}_\downarrow = \widetilde{\mathcal{T}} \cup \mathcal{X}$. -/
noncomputable def innerApprox {n : ℕ} (x₁Star x₂Star : EuclideanSpace ℝ (Fin n))
    (σ₁ σ₂ L : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  strictAngleSet x₁Star x₂Star σ₁ σ₂ L ∪ tangentSet x₁Star x₂Star σ₁ σ₂ L

@[simp]
theorem mem_innerApprox_iff {n : ℕ} {x₁Star x₂Star : EuclideanSpace ℝ (Fin n)}
    {σ₁ σ₂ L : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ innerApprox x₁Star x₂Star σ₁ σ₂ L ↔
      x ∈ strictAngleSet x₁Star x₂Star σ₁ σ₂ L ∨ x ∈ tangentSet x₁Star x₂Star σ₁ σ₂ L :=
  Iff.rfl

/-- The admissible gradient-angle set $\Phi(x)$ from quadratic function synthesis. -/
noncomputable def admissibleAngleSet {n : ℕ} (xStar : EuclideanSpace ℝ (Fin n))
    (σ L : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  by
    classical
    exact if gradLowerBound σ xStar x < L then
      Set.Ico 0 (Real.arccos (gradLowerBound σ xStar x / L))
    else if gradLowerBound σ xStar x = L then
      {0}
    else ∅

theorem mem_admissibleAngleSet_of_lt {n : ℕ} {xStar x : EuclideanSpace ℝ (Fin n)}
    {σ L θ : ℝ} (h : gradLowerBound σ xStar x < L) :
    θ ∈ admissibleAngleSet xStar σ L x ↔
      0 ≤ θ ∧ θ < Real.arccos (gradLowerBound σ xStar x / L) := by
  classical
  simp [admissibleAngleSet, h]

theorem mem_admissibleAngleSet_of_eq {n : ℕ} {xStar x : EuclideanSpace ℝ (Fin n)}
    {σ L θ : ℝ} (h : gradLowerBound σ xStar x = L) :
    θ ∈ admissibleAngleSet xStar σ L x ↔ θ = 0 := by
  classical
  simp [admissibleAngleSet, h]

end AnglesAndApproximations

section BoundaryParameters

/-- The algebraic boundary surface $\mathcal{T}$ in canonical coordinates
$x_1^* = (-r, \mathbf{0})$, $x_2^* = (r, \mathbf{0})$. -/
def algBoundarySet {n : ℕ} [NeZero n] (r σ₁ σ₂ L : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L |
    (‖x‖ ^ 2 - r ^ 2) / (‖x - canonicalX1 r‖ ^ 2 * ‖x - canonicalX2 r‖ ^ 2) +
        σ₁ * σ₂ / L ^ 2 =
      Real.sqrt (1 / ‖x - canonicalX1 r‖ ^ 2 - σ₁ ^ 2 / L ^ 2) *
        Real.sqrt (1 / ‖x - canonicalX2 r‖ ^ 2 - σ₂ ^ 2 / L ^ 2)}

@[simp]
theorem mem_algBoundarySet_iff {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ algBoundarySet r σ₁ σ₂ L ↔
      x ∈ validDomain (canonicalX1 r) (canonicalX2 r) σ₁ σ₂ L ∧
        (‖x‖ ^ 2 - r ^ 2) / (‖x - canonicalX1 r‖ ^ 2 * ‖x - canonicalX2 r‖ ^ 2) +
            σ₁ * σ₂ / L ^ 2 =
          Real.sqrt (1 / ‖x - canonicalX1 r‖ ^ 2 - σ₁ ^ 2 / L ^ 2) *
            Real.sqrt (1 / ‖x - canonicalX2 r‖ ^ 2 - σ₂ ^ 2 / L ^ 2) :=
  Iff.rfl

/-- The squared ball radius parameter $\gamma = L^2 / \sigma^2$. -/
noncomputable def gammaParam (σ L : ℝ) : ℝ := L ^ 2 / σ ^ 2

theorem gammaParam_def (σ L : ℝ) : gammaParam σ L = L ^ 2 / σ ^ 2 := rfl

/-- The strong-convexity ratio $\beta = \sigma_2 / \sigma_1$. -/
noncomputable def betaParam (σ₁ σ₂ : ℝ) : ℝ := σ₂ / σ₁

theorem betaParam_def (σ₁ σ₂ : ℝ) : betaParam σ₁ σ₂ = σ₂ / σ₁ := rfl

/-- The first hyperplane coordinate $\lambda_1$ separating
$\partial \mathcal{B}_1 \cap \mathcal{M}^\uparrow$ from
$\partial \mathcal{B}_1 \setminus \mathcal{M}^\uparrow$. -/
noncomputable def lambda1 (r σ₁ σ₂ L : ℝ) : ℝ :=
  ((1 + betaParam σ₁ σ₂) / (1 + 2 * betaParam σ₁ σ₂)) * (gammaParam σ₁ L / (2 * r)) -
    r / (1 + 2 * betaParam σ₁ σ₂)

theorem lambda1_def (r σ₁ σ₂ L : ℝ) :
    lambda1 r σ₁ σ₂ L =
      ((1 + betaParam σ₁ σ₂) / (1 + 2 * betaParam σ₁ σ₂)) * (gammaParam σ₁ L / (2 * r)) -
        r / (1 + 2 * betaParam σ₁ σ₂) :=
  rfl

/-- The second hyperplane coordinate $\lambda_2$ separating
$\partial \mathcal{B}_2 \cap \mathcal{M}^\uparrow$ from
$\partial \mathcal{B}_2 \setminus \mathcal{M}^\uparrow$. -/
noncomputable def lambda2 (r σ₁ σ₂ L : ℝ) : ℝ :=
  -((1 + betaParam σ₁ σ₂) / (2 + betaParam σ₁ σ₂)) * (gammaParam σ₂ L / (2 * r)) +
    betaParam σ₁ σ₂ * r / (2 + betaParam σ₁ σ₂)

theorem lambda2_def (r σ₁ σ₂ L : ℝ) :
    lambda2 r σ₁ σ₂ L =
      -((1 + betaParam σ₁ σ₂) / (2 + betaParam σ₁ σ₂)) * (gammaParam σ₂ L / (2 * r)) +
        betaParam σ₁ σ₂ * r / (2 + betaParam σ₁ σ₂) :=
  rfl

/-- The transverse radius $\nu_1$ of the seam $\mathcal{T} \cap \partial \mathcal{B}_1$. -/
noncomputable def nu1 (r σ₁ σ₂ L : ℝ) : ℝ :=
  r / (2 * (1 + 2 * betaParam σ₁ σ₂)) *
    Real.sqrt (-((gammaParam σ₁ L / r ^ 2 - 4) *
      ((1 + betaParam σ₁ σ₂) ^ 2 * (gammaParam σ₁ L / r ^ 2) - 4 * betaParam σ₁ σ₂ ^ 2)))

theorem nu1_def (r σ₁ σ₂ L : ℝ) :
    nu1 r σ₁ σ₂ L =
      r / (2 * (1 + 2 * betaParam σ₁ σ₂)) *
        Real.sqrt (-((gammaParam σ₁ L / r ^ 2 - 4) *
          ((1 + betaParam σ₁ σ₂) ^ 2 * (gammaParam σ₁ L / r ^ 2) - 4 * betaParam σ₁ σ₂ ^ 2))) :=
  rfl

/-- The transverse radius $\nu_2$ of the seam $\mathcal{T} \cap \partial \mathcal{B}_2$. -/
noncomputable def nu2 (r σ₁ σ₂ L : ℝ) : ℝ :=
  r / (2 * (2 + betaParam σ₁ σ₂)) *
    Real.sqrt (-((gammaParam σ₂ L / r ^ 2 - 4) *
      ((1 + betaParam σ₁ σ₂) ^ 2 * (gammaParam σ₂ L / r ^ 2) - 4)))

theorem nu2_def (r σ₁ σ₂ L : ℝ) :
    nu2 r σ₁ σ₂ L =
      r / (2 * (2 + betaParam σ₁ σ₂)) *
        Real.sqrt (-((gammaParam σ₂ L / r ^ 2 - 4) *
          ((1 + betaParam σ₁ σ₂) ^ 2 * (gammaParam σ₂ L / r ^ 2) - 4))) :=
  rfl

/-- The closed half-space $\mathcal{H}^+(c) = \{x \in \mathbb{R}^n : x_1 \ge c\}$. -/
def halfSpacePlus {n : ℕ} [NeZero n] (c : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | c ≤ x 0}

@[simp]
theorem mem_halfSpacePlus_iff {n : ℕ} [NeZero n] {c : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ halfSpacePlus c ↔ c ≤ x 0 :=
  Iff.rfl

/-- The closed half-space $\mathcal{H}^-(c) = \{x \in \mathbb{R}^n : x_1 \le c\}$. -/
def halfSpaceMinus {n : ℕ} [NeZero n] (c : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x 0 ≤ c}

@[simp]
theorem mem_halfSpaceMinus_iff {n : ℕ} [NeZero n] {c : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ halfSpaceMinus c ↔ x 0 ≤ c :=
  Iff.rfl

/-- The seam sphere $\mathcal{C}_1 = \{x \in \mathbb{R}^n : x_1 = \lambda_1,
\|\tilde{\mathbf{x}}\| = \nu_1\}$. -/
def seamSet1 {n : ℕ} [NeZero n] (r σ₁ σ₂ L : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x 0 = lambda1 r σ₁ σ₂ L ∧ ‖tailVec x‖ = nu1 r σ₁ σ₂ L}

@[simp]
theorem mem_seamSet1_iff {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ seamSet1 r σ₁ σ₂ L ↔ x 0 = lambda1 r σ₁ σ₂ L ∧ ‖tailVec x‖ = nu1 r σ₁ σ₂ L :=
  Iff.rfl

/-- The seam sphere $\mathcal{C}_2 = \{x \in \mathbb{R}^n : x_1 = \lambda_2,
\|\tilde{\mathbf{x}}\| = \nu_2\}$. -/
def seamSet2 {n : ℕ} [NeZero n] (r σ₁ σ₂ L : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x 0 = lambda2 r σ₁ σ₂ L ∧ ‖tailVec x‖ = nu2 r σ₁ σ₂ L}

@[simp]
theorem mem_seamSet2_iff {n : ℕ} [NeZero n] {r σ₁ σ₂ L : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ seamSet2 r σ₁ σ₂ L ↔ x 0 = lambda2 r σ₁ σ₂ L ∧ ‖tailVec x‖ = nu2 r σ₁ σ₂ L :=
  Iff.rfl

end BoundaryParameters

section DiscussionDefs

/-- The one-shot federated learning middle point
$\mathbf{p} = \frac{\sigma_1}{\sigma_1 + \sigma_2} x_1^*
+ \frac{\sigma_2}{\sigma_1 + \sigma_2} x_2^*$. -/
noncomputable def oneShotPoint {n : ℕ} (x₁Star x₂Star : EuclideanSpace ℝ (Fin n))
    (σ₁ σ₂ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (σ₁ / (σ₁ + σ₂)) • x₁Star + (σ₂ / (σ₁ + σ₂)) • x₂Star

theorem oneShotPoint_def {n : ℕ} (x₁Star x₂Star : EuclideanSpace ℝ (Fin n)) (σ₁ σ₂ : ℝ) :
    oneShotPoint x₁Star x₂Star σ₁ σ₂ =
      (σ₁ / (σ₁ + σ₂)) • x₁Star + (σ₂ / (σ₁ + σ₂)) • x₂Star :=
  rfl

/-- The set of global minimizers of $f : \mathbb{R}^n \to \mathbb{R}$. -/
def minimizerSet {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | IsMinOn f Set.univ x}

@[simp]
theorem mem_minimizerSet_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ minimizerSet f ↔ IsMinOn f Set.univ x :=
  Iff.rfl

/-- A differentiable function $f : \mathbb{R}^n \to \mathbb{R}$ satisfies the restricted secant
inequality (RSI) with constant $\sigma > 0$ if every point $x$ has a metric projection
$x^*_{\mathrm{prj}}$ onto the minimizer set $\mathcal{X}^*$ such that
$\langle \nabla f(x) - \nabla f(x^*_{\mathrm{prj}}), x - x^*_{\mathrm{prj}} \rangle
\ge \sigma \|x - x^*_{\mathrm{prj}}\|^2$. -/
def satisfiesRSI {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (σ : ℝ) : Prop :=
  Differentiable ℝ f ∧ 0 < σ ∧
    ∀ x : EuclideanSpace ℝ (Fin n), ∃ xPrj ∈ minimizerSet f,
      IsMinOn (fun y ↦ ‖x - y‖) (minimizerSet f) xPrj ∧
      σ * ‖x - xPrj‖ ^ 2 ≤ ⟪gradient f x - gradient f xPrj, x - xPrj⟫_ℝ

theorem satisfiesRSI_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ} :
    satisfiesRSI f σ ↔
      Differentiable ℝ f ∧ 0 < σ ∧
        ∀ x : EuclideanSpace ℝ (Fin n), ∃ xPrj ∈ minimizerSet f,
          IsMinOn (fun y ↦ ‖x - y‖) (minimizerSet f) xPrj ∧
          σ * ‖x - xPrj‖ ^ 2 ≤ ⟪gradient f x - gradient f xPrj, x - xPrj⟫_ℝ :=
  Iff.rfl

/-- A function $f : \mathbb{R}^n \to \mathbb{R}$ is restricted strongly convex (RSC) with
constant $\sigma > 0$ if it is convex, has a finite minimizer, and satisfies the restricted
secant inequality with parameter $\sigma$. -/
def isRestrictedStronglyConvex {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (σ : ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧ (minimizerSet f).Nonempty ∧ satisfiesRSI f σ

theorem isRestrictedStronglyConvex_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {σ : ℝ} :
    isRestrictedStronglyConvex f σ ↔
      ConvexOn ℝ Set.univ f ∧ (minimizerSet f).Nonempty ∧ satisfiesRSI f σ :=
  Iff.rfl

end DiscussionDefs

end Papers.arxiv_2305_13134
