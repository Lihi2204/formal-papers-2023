module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingyang Chen, Yuncong Li, Miaowen Wen,
   Duoying Zhang, Bingli Jiao, Zhiguo Ding, Theodoros A. Tsiftsis, H. Vincent Poor,
   "Next-Generation Full Duplex Networking System Empowered by Reconfigurable Intelligent
   Surfaces", arXiv:2305.01341 (v1), https://arxiv.org/abs/2305.01341v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01341.PhaseQuadForm
public import PaperLib.Optimization.FirstOrder.WolfeLineSearch
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Complex Circle Manifold (CCM) Algorithm for RIS Phase Optimization

Riemannian gradient optimization on $\mathcal{S}^M$ for the quadratic RIS phase subproblem:
repaired tangent space, Euclidean and Riemannian gradients, KKT stationarity equivalence,
eqs. (40) and (45) counterexamples, Armijo line search, and Algorithm 1 (`CCM`) descent and
WMMSE ascent.

## Main declarations

* `complexCircleManifold`, `ccmTangentSpaceLit`, `ccmTangentSpace`: manifold $\mathcal{S}^M$,
  literal eq. (40) tangent space, and repaired tangent space.
* `phaseEucGrad`, `ccmNegEucGrad`, `phaseQuadObj_line_eq`, `hasDerivAt_phaseQuadObj_line`:
  Euclidean Wirtinger gradient, negative direction $\bm{\eta}^t$, and line expansion.
* `ccmRiemannianProj`, `ccmRiemannianProj_mem_tangentSpace`, `ccmRiemannianProj_eq_self_of_mem`,
  `re_star_dotProduct_ccmRiemannianProj_eq`, `re_star_dotProduct_self_ccmRiemannianProj`,
  `ccmRiemannianProj_negEucGrad_eq_zero_iff_kkt`: projection and KKT characterization.
* `ccmTangentSpaceLit_ne_true`, `ccmTangentSpaceLit_retraction_zero`: eq. (40) counterexamples.
* `ccmTangentUpdate`, `ccmRetract`, `norm_sq_ccmTangentUpdate_apply`,
  `one_le_norm_ccmTangentUpdate`, `isUnitModulusPhase_ccmRetract_tangentUpdate`,
  `hasDerivAt_phaseQuadObj_tangent`, `hasDerivAt_phaseQuadObj_retract`,
  `exists_armijo_tangent_step`, `exists_armijo_retract_step`,
  `ccmArmijoLit_not_retract_descent`: retraction, Armijo existence, and eq. (45) counterexample.
* `ccmStep`, `ccmIterates`, `ccmRun`, `phaseQuadObj_ccmIterates_antitone`,
  `wmmseObjective_ccmIterates_monotone`, `wmmseObjective_le_ccmRun`: Algorithm 1 and convergence.

## Source correspondence

Formalized from `arXiv:2305.01341v1` (`TWC.tex`), Section IV-A
(lines 538–609, eqs. (39)–(46), Algorithm 1 `\label{CCM}`).

## Formalization notes

* In `TWC.tex` line 545 (`arXiv:2305.01341v1`, eq. (40)), the tangent space is printed as
  $\{\mathbf{z} \in \mathbb{C}^M : \mathrm{Re}\{\mathbf{z} \odot \bm{\phi}\} =
  \mathbf{0}_M\}$ (`ccmTangentSpaceLit`), omitting conjugation on $\bm{\phi}$. At $M = 1$ and
  $\varphi_0 = e^{j\pi/4}$, `ccmTangentSpaceLit_ne_true` shows `ccmRiemannianProj φ ![1]` lies in
  `ccmTangentSpace φ` yet fails `ccmTangentSpaceLit φ`, and `ccmTangentSpaceLit_retraction_zero`
  shows `w := -φ ∈ ccmTangentSpaceLit φ` gives `(φ + (1 : ℂ) • w) 0 = 0` (zero denominator in
  eq. (46)).
* In `TWC.tex` line 599 (`arXiv:2305.01341v1`, eq. (45)), the Armijo sufficient-decrease check
  is written on the un-retracted tangent-space update $\bar{\bm{\phi}}^t = \bm{\phi}^t +
  \zeta^t P_{\mathcal{T}_{\bm{\phi}^t}\mathcal{S}^M}(\bm{\eta}^t)$ rather than the retracted
  iterate $\bm{\phi}^{t+1} = \bar{\bm{\phi}}^t \odot 1/|\bar{\bm{\phi}}^t|$ of eq. (46).
  `ccmArmijoLit_not_retract_descent` shows that even for strictly positive-definite Hermitian
  $\mathbf{\Xi} = [1]$, $\mathbf{c} = [-5 + j]$, $\bm{\phi} = [1] \in \mathcal{S}^1$, and
  $\tau = 1/4 \in (0, 1/2)$, the step size $\zeta = 1/2$ satisfies the literal eq. (45) Armijo
  inequality on $\bar{\bm{\phi}}$, yet retracting via eq. (46) strictly ascends `phaseQuadObj`
  from $-9$ to $-6\sqrt{2} + 1 > -9$. Accordingly, `exists_armijo_retract_step` and `ccmStep`
  evaluate the Armijo condition along the retracted curve.
* See `Papers/arxiv_2305_01341/README.md` (`## Formalization Notes`).
-/

public section

open scoped Matrix ComplexOrder BigOperators

namespace Papers.arxiv_2305_01341

/-! ### 1. Complex Circle Manifold and Tangent Space (eqs. 39–40) -/

section ManifoldAndTangentSpace

/-- The $M$-dimensional complex circle manifold $\mathcal{S}^M = \{\bm{\phi} \in \mathbb{C}^M :
|\varphi_m| = 1\ \forall m\}$. -/
def complexCircleManifold (M : ℕ) : Set (Fin M → ℂ) := {φ | IsUnitModulusPhase φ}

theorem complexCircleManifold_def (M : ℕ) :
    complexCircleManifold M = {φ | IsUnitModulusPhase φ} := by rfl

@[simp, grind =]
theorem mem_complexCircleManifold_iff (M : ℕ) (φ : Fin M → ℂ) :
    φ ∈ complexCircleManifold M ↔ ∀ m : Fin M, ‖φ m‖ = 1 := by
  rw [complexCircleManifold_def, Set.mem_ofPred_eq, isUnitModulusPhase_iff]

theorem mem_complexCircleManifold_iff_isUnitModulusPhase (M : ℕ) (φ : Fin M → ℂ) :
    φ ∈ complexCircleManifold M ↔ IsUnitModulusPhase φ := by
  rw [complexCircleManifold_def, Set.mem_ofPred_eq]

/-- Literal tangent space predicate from eq. (40):
$\{\mathbf{z} \in \mathbb{C}^M : \mathrm{Re}\{\mathbf{z} \odot \bm{\phi}\} = \mathbf{0}_M\}$. -/
def ccmTangentSpaceLit {M : ℕ} (φ : Fin M → ℂ) : Set (Fin M → ℂ) :=
  {z | ∀ m, Complex.re (z m * φ m) = 0}

theorem ccmTangentSpaceLit_def {M : ℕ} (φ : Fin M → ℂ) :
    ccmTangentSpaceLit φ = {z | ∀ m, Complex.re (z m * φ m) = 0} := by rfl

@[simp, grind =]
theorem mem_ccmTangentSpaceLit_iff {M : ℕ} (φ z : Fin M → ℂ) :
    z ∈ ccmTangentSpaceLit φ ↔ ∀ m, Complex.re (z m * φ m) = 0 := by rfl

/-- Repaired tangent space $\mathcal{T}_{\bm{\phi}} \mathcal{S}^M = \{\mathbf{z} \in
\mathbb{C}^M : \mathrm{Re}\{\mathbf{z} \odot \bm{\phi}^*\} = \mathbf{0}_M\}$. -/
def ccmTangentSpace {M : ℕ} (φ : Fin M → ℂ) : Set (Fin M → ℂ) :=
  {z | ∀ m, Complex.re (z m * star (φ m)) = 0}

theorem ccmTangentSpace_def {M : ℕ} (φ : Fin M → ℂ) :
    ccmTangentSpace φ = {z | ∀ m, Complex.re (z m * star (φ m)) = 0} := by rfl

@[simp, grind =]
theorem mem_ccmTangentSpace_iff {M : ℕ} (φ z : Fin M → ℂ) :
    z ∈ ccmTangentSpace φ ↔ ∀ m, Complex.re (z m * star (φ m)) = 0 := by rfl

theorem zero_mem_ccmTangentSpace {M : ℕ} (φ : Fin M → ℂ) :
    (0 : Fin M → ℂ) ∈ ccmTangentSpace φ := by
  simp [mem_ccmTangentSpace_iff]

theorem add_mem_ccmTangentSpace {M : ℕ} {φ z₁ z₂ : Fin M → ℂ}
    (hz₁ : z₁ ∈ ccmTangentSpace φ) (hz₂ : z₂ ∈ ccmTangentSpace φ) :
    z₁ + z₂ ∈ ccmTangentSpace φ := by
  rw [mem_ccmTangentSpace_iff] at hz₁ hz₂ ⊢
  exact fun m ↦ by simp only [Pi.add_apply, add_mul, Complex.add_re, hz₁ m, hz₂ m, add_zero]

theorem smul_mem_ccmTangentSpace {M : ℕ} {φ z : Fin M → ℂ} (r : ℝ)
    (hz : z ∈ ccmTangentSpace φ) : (r : ℂ) • z ∈ ccmTangentSpace φ := by
  rw [mem_ccmTangentSpace_iff] at hz ⊢
  exact fun m ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, Complex.re_ofReal_mul, hz m, mul_zero]

end ManifoldAndTangentSpace

/-! ### 2. Euclidean and Riemannian Gradients, KKT Stationarity, and Erratum 1 -/

section GradientsAndProjection

private lemma re_star_mul_eq_re_mul_star (a b : ℂ) :
    Complex.re (star a * b) = Complex.re (a * star b) := by
  rw [← Complex.conj_re (star a * b), ← RCLike.star_def, star_mul, star_star, mul_comm]

private lemma re_star_mul_self (w : ℂ) : Complex.re (star w * w) = ‖w‖ ^ 2 := by
  rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma star_dotProduct_star_eq {M : ℕ} (a b : Fin M → ℂ) :
    star (star a ⬝ᵥ b) = star b ⬝ᵥ a := by
  simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply, mul_comm]

private lemma star_dotProduct_mulVec_eq {M : ℕ} {Ξ : Matrix (Fin M) (Fin M) ℂ}
    (hΞ : Ξ.IsHermitian) (a b : Fin M → ℂ) :
    star (star a ⬝ᵥ (Ξ *ᵥ b)) = star b ⬝ᵥ (Ξ *ᵥ a) := by
  calc
    star (star a ⬝ᵥ (Ξ *ᵥ b)) = star (Ξ *ᵥ b) ⬝ᵥ a := star_dotProduct_star_eq a (Ξ *ᵥ b)
    _ = (star b ᵥ* Ξᴴ) ⬝ᵥ a := by rw [Matrix.star_mulVec]
    _ = (star b ᵥ* Ξ) ⬝ᵥ a := by rw [hΞ.eq]
    _ = star b ⬝ᵥ (Ξ *ᵥ a) := (Matrix.dotProduct_mulVec (star b) Ξ a).symm

private lemma re_star_dotProduct_comm {M : ℕ} (a b : Fin M → ℂ) :
    Complex.re (star a ⬝ᵥ b) = Complex.re (star b ⬝ᵥ a) := by
  rw [← star_dotProduct_star_eq a b, RCLike.star_def, Complex.conj_re]

private lemma re_star_dotProduct_self_eq_sum_norm_sq {M : ℕ} (v : Fin M → ℂ) :
    Complex.re (star v ⬝ᵥ v) = ∑ m : Fin M, ‖v m‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  exact Finset.sum_congr rfl fun m _ ↦ re_star_mul_self (v m)

private lemma star_mul_self_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) : star w * w = 1 := by
  rw [RCLike.star_def, Complex.conj_mul', hw, Complex.ofReal_one, one_pow]

/-- Euclidean Wirtinger gradient $\nabla f(\bm{\phi}) = 2(\mathbf{\Xi}\bm{\phi} + \mathbf{c})$
of `phaseQuadObj Ξ c`. -/
def phaseEucGrad {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c φ : Fin M → ℂ) : Fin M → ℂ :=
  fun m ↦ 2 * ((Ξ *ᵥ φ) m + c m)

theorem phaseEucGrad_def {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c φ : Fin M → ℂ) :
    phaseEucGrad Ξ c φ = fun m ↦ 2 * ((Ξ *ᵥ φ) m + c m) := by rfl

@[simp, grind =]
theorem phaseEucGrad_apply {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c φ : Fin M → ℂ)
    (m : Fin M) : phaseEucGrad Ξ c φ m = 2 * ((Ξ *ᵥ φ) m + c m) := by rfl

/-- Negative Euclidean gradient $\bm{\eta}^t = -\nabla f(\bm{\phi}^t) =
-2\mathbf{\Xi}\bm{\phi}^t - 2\mathbf{c}$ from eq. (42). -/
def ccmNegEucGrad {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c φ : Fin M → ℂ) : Fin M → ℂ :=
  -(2 : ℂ) • (Ξ *ᵥ φ) - (2 : ℂ) • c

theorem ccmNegEucGrad_def {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c φ : Fin M → ℂ) :
    ccmNegEucGrad Ξ c φ = -(2 : ℂ) • (Ξ *ᵥ φ) - (2 : ℂ) • c := by rfl

@[simp, grind =]
theorem ccmNegEucGrad_apply {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c φ : Fin M → ℂ)
    (m : Fin M) : ccmNegEucGrad Ξ c φ m = -(2 * (Ξ *ᵥ φ) m) - 2 * c m := by
  simp only [ccmNegEucGrad_def, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, neg_mul]

theorem ccmNegEucGrad_eq_neg_phaseEucGrad {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ)
    (c φ : Fin M → ℂ) : ccmNegEucGrad Ξ c φ = -phaseEucGrad Ξ c φ := by
  ext m; simp only [ccmNegEucGrad_apply, Pi.neg_apply, phaseEucGrad_apply]; ring

/-- Exact directional quadratic expansion of `phaseQuadObj Ξ c` along $\bm{\phi} + t\mathbf{z}$
for Hermitian $\mathbf{\Xi}$. -/
theorem phaseQuadObj_line_eq {M : ℕ} {Ξ : Matrix (Fin M) (Fin M) ℂ} (hΞ : Ξ.IsHermitian)
    (c φ z : Fin M → ℂ) (t : ℝ) :
    phaseQuadObj Ξ c (φ + (t : ℂ) • z) =
      phaseQuadObj Ξ c φ + t * Complex.re (star z ⬝ᵥ phaseEucGrad Ξ c φ) +
        t ^ 2 * Complex.re (star z ⬝ᵥ (Ξ *ᵥ z)) := by
  have hstar_smul : star ((t : ℂ) • z) = (t : ℂ) • star z := by
    ext m; simp [RCLike.star_def]
  have hre_Xi : Complex.re (star φ ⬝ᵥ (Ξ *ᵥ z)) = Complex.re (star z ⬝ᵥ (Ξ *ᵥ φ)) := by
    rw [← star_dotProduct_mulVec_eq hΞ z φ, RCLike.star_def, Complex.conj_re]
  have hgrad : Complex.re (star z ⬝ᵥ phaseEucGrad Ξ c φ) =
      2 * Complex.re (star z ⬝ᵥ (Ξ *ᵥ φ)) + 2 * Complex.re (star z ⬝ᵥ c) := by
    have hdot : star z ⬝ᵥ phaseEucGrad Ξ c φ = 2 * (star z ⬝ᵥ (Ξ *ᵥ φ) + star z ⬝ᵥ c) := by
      simp only [dotProduct, phaseEucGrad_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hdot, show (2 : ℂ) = ((2 : ℝ) : ℂ) from by norm_num, Complex.re_ofReal_mul,
      Complex.add_re]
    ring
  have hsum : star c ⬝ᵥ (φ + (t : ℂ) • z) + star (φ + (t : ℂ) • z) ⬝ᵥ c +
        star (φ + (t : ℂ) • z) ⬝ᵥ (Ξ *ᵥ (φ + (t : ℂ) • z)) =
      (star c ⬝ᵥ φ + star φ ⬝ᵥ c + star φ ⬝ᵥ (Ξ *ᵥ φ)) +
        (t : ℂ) * (star c ⬝ᵥ z + star z ⬝ᵥ c + (star z ⬝ᵥ (Ξ *ᵥ φ) + star φ ⬝ᵥ (Ξ *ᵥ z))) +
        ((t ^ 2 : ℝ) : ℂ) * (star z ⬝ᵥ (Ξ *ᵥ z)) := by
    simp only [star_add, hstar_smul, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
      add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, Complex.ofReal_pow]; ring
  rw [phaseQuadObj_def, phaseQuadObj_def, hsum]
  simp only [Complex.add_re, Complex.re_ofReal_mul]
  rw [re_star_dotProduct_comm c z, hre_Xi, hgrad]; ring

/-- Directional derivative of `phaseQuadObj Ξ c` at $\bm{\phi}$ along $\mathbf{z}$ equals
$\mathrm{Re}(\mathbf{z}^H \nabla f(\bm{\phi}))$. -/
theorem hasDerivAt_phaseQuadObj_line {M : ℕ} {Ξ : Matrix (Fin M) (Fin M) ℂ}
    (hΞ : Ξ.IsHermitian) (c φ z : Fin M → ℂ) :
    HasDerivAt (fun t : ℝ ↦ phaseQuadObj Ξ c (φ + (t : ℂ) • z))
      (Complex.re (star z ⬝ᵥ phaseEucGrad Ξ c φ)) 0 := by
  have heq : (fun t : ℝ ↦ phaseQuadObj Ξ c (φ + (t : ℂ) • z)) =
      fun t : ℝ ↦ phaseQuadObj Ξ c φ + t * Complex.re (star z ⬝ᵥ phaseEucGrad Ξ c φ) +
        t ^ 2 * Complex.re (star z ⬝ᵥ (Ξ *ᵥ z)) := funext (phaseQuadObj_line_eq hΞ c φ z)
  rw [heq]
  have hlin := (hasDerivAt_id (0 : ℝ)).mul_const (Complex.re (star z ⬝ᵥ phaseEucGrad Ξ c φ))
  have hsq := ((hasDerivAt_id (0 : ℝ)).fun_pow 2).mul_const (Complex.re (star z ⬝ᵥ (Ξ *ᵥ z)))
  simpa using (hlin.const_add (phaseQuadObj Ξ c φ)).fun_add hsq

/-- Orthogonal projection onto $\mathcal{T}_{\bm{\phi}} \mathcal{S}^M$ from eq. (43):
$P_{\mathcal{T}_{\bm{\phi}}\mathcal{S}^M}(\bm{\eta}) = \bm{\eta} -
\mathrm{Re}\{\bm{\eta}^* \odot \bm{\phi}\} \odot \bm{\phi}$. -/
def ccmRiemannianProj {M : ℕ} (φ η : Fin M → ℂ) : Fin M → ℂ :=
  fun m ↦ η m - (Complex.re (star (η m) * φ m) : ℂ) * φ m

theorem ccmRiemannianProj_def {M : ℕ} (φ η : Fin M → ℂ) :
    ccmRiemannianProj φ η = fun m ↦ η m - (Complex.re (star (η m) * φ m) : ℂ) * φ m := by rfl

@[simp, grind =]
theorem ccmRiemannianProj_apply {M : ℕ} (φ η : Fin M → ℂ) (m : Fin M) :
    ccmRiemannianProj φ η m = η m - (Complex.re (star (η m) * φ m) : ℂ) * φ m := by rfl

/-- Every Riemannian projection `ccmRiemannianProj φ η` belongs to `ccmTangentSpace φ` when
$\bm{\phi} \in \mathcal{S}^M$. -/
theorem ccmRiemannianProj_mem_tangentSpace {M : ℕ} {φ : Fin M → ℂ}
    (hφ : IsUnitModulusPhase φ) (η : Fin M → ℂ) :
    ccmRiemannianProj φ η ∈ ccmTangentSpace φ := by
  rw [mem_ccmTangentSpace_iff]; intro m
  have h1 : φ m * star (φ m) = 1 := by
    rw [mul_comm]; exact star_mul_self_of_norm_eq_one ((isUnitModulusPhase_iff φ).mp hφ m)
  rw [ccmRiemannianProj_apply, sub_mul, mul_assoc, h1, mul_one, Complex.sub_re,
    Complex.ofReal_re, re_star_mul_eq_re_mul_star, sub_self]

/-- On $\mathcal{S}^M$, `ccmRiemannianProj φ` fixes every tangent vector
$\mathbf{z} \in \mathcal{T}_{\bm{\phi}}\mathcal{S}^M$. -/
theorem ccmRiemannianProj_eq_self_of_mem {M : ℕ} {φ z : Fin M → ℂ}
    (_hφ : IsUnitModulusPhase φ) (hz : z ∈ ccmTangentSpace φ) :
    ccmRiemannianProj φ z = z := by
  rw [mem_ccmTangentSpace_iff] at hz; ext m
  rw [ccmRiemannianProj_apply, re_star_mul_eq_re_mul_star, hz m, Complex.ofReal_zero, zero_mul,
    sub_zero]

/-- Orthogonality of `ccmRiemannianProj φ` in $\mathrm{Re}(\mathbf{z}^H \cdot)$ for all
$\mathbf{z} \in \mathcal{T}_{\bm{\phi}}\mathcal{S}^M$. -/
theorem re_star_dotProduct_ccmRiemannianProj_eq {M : ℕ} {φ z : Fin M → ℂ}
    (_hφ : IsUnitModulusPhase φ) (hz : z ∈ ccmTangentSpace φ) (η : Fin M → ℂ) :
    Complex.re (star z ⬝ᵥ ccmRiemannianProj φ η) = Complex.re (star z ⬝ᵥ η) := by
  rw [mem_ccmTangentSpace_iff] at hz
  simp only [dotProduct, Pi.star_apply, ccmRiemannianProj_apply, mul_sub, Complex.re_sum,
    Complex.sub_re]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show star (z m) * ((Complex.re (star (η m) * φ m) : ℂ) * φ m) =
      (Complex.re (star (η m) * φ m) : ℂ) * (star (z m) * φ m) by ring,
    Complex.re_ofReal_mul, re_star_mul_eq_re_mul_star (z m) (φ m), hz m, mul_zero, sub_zero]

/-- Pythagorean projection identity $\mathrm{Re}(\bm{\eta}^H P_{\mathcal{T}_{\bm{\phi}}
\mathcal{S}^M}(\bm{\eta})) = \sum_m \|P_{\mathcal{T}_{\bm{\phi}}\mathcal{S}^M}(\bm{\eta})_m\|^2$
when $\bm{\phi} \in \mathcal{S}^M$. -/
theorem re_star_dotProduct_self_ccmRiemannianProj {M : ℕ} {φ : Fin M → ℂ}
    (hφ : IsUnitModulusPhase φ) (η : Fin M → ℂ) :
    Complex.re (star η ⬝ᵥ ccmRiemannianProj φ η) =
      ∑ m : Fin M, ‖ccmRiemannianProj φ η m‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  let r : ℝ := Complex.re (star (η m) * φ m)
  have hφ1 : star (φ m) * φ m = 1 :=
    star_mul_self_of_norm_eq_one ((isUnitModulusPhase_iff φ).mp hφ m)
  have h1 : Complex.re (star (η m) * ccmRiemannianProj φ η m) = ‖η m‖ ^ 2 - r ^ 2 := by
    rw [ccmRiemannianProj_apply, mul_sub, Complex.sub_re, re_star_mul_self,
      show star (η m) * ((Complex.re (star (η m) * φ m) : ℂ) * φ m) =
        (r : ℂ) * (star (η m) * φ m) by dsimp [r]; ring, Complex.re_ofReal_mul]
    change ‖η m‖ ^ 2 - r * r = ‖η m‖ ^ 2 - r ^ 2; ring
  have h2 : ‖ccmRiemannianProj φ η m‖ ^ 2 = ‖η m‖ ^ 2 - r ^ 2 := by
    rw [← re_star_mul_self, ccmRiemannianProj_apply]
    have hsr : star ((r : ℂ) * φ m) = (r : ℂ) * star (φ m) := by
      rw [star_mul, RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def, mul_comm]
    have hexp : star (η m - (r : ℂ) * φ m) * (η m - (r : ℂ) * φ m) =
        star (η m) * η m - (r : ℂ) * (star (η m) * φ m) - (r : ℂ) * (star (φ m) * η m) +
          ((r ^ 2 : ℝ) : ℂ) * (star (φ m) * φ m) := by
      rw [star_sub, hsr, Complex.ofReal_pow]; ring
    change Complex.re (star (η m - (r : ℂ) * φ m) * (η m - (r : ℂ) * φ m)) = ‖η m‖ ^ 2 - r ^ 2
    rw [hexp, hφ1, mul_one]
    simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.ofReal_re,
      re_star_mul_self]
    rw [re_star_mul_eq_re_mul_star (φ m) (η m), mul_comm (φ m)]
    change ‖η m‖ ^ 2 - r * r - r * r + r ^ 2 = ‖η m‖ ^ 2 - r ^ 2; ring
  rw [h1, h2]

/-- Equivalence between vanishing Riemannian gradient at $\bm{\phi} \in \mathcal{S}^M$ and KKT
stationarity $(\mathbf{\Xi}\bm{\phi} + \mathbf{c})_m = \mu_m \varphi_m$ with real multipliers
$\mu_m \in \mathbb{R}$. -/
theorem ccmRiemannianProj_negEucGrad_eq_zero_iff_kkt {M : ℕ}
    (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) {φ : Fin M → ℂ}
    (hφ : IsUnitModulusPhase φ) :
    ccmRiemannianProj φ (ccmNegEucGrad Ξ c φ) = 0 ↔
      ∀ m : Fin M, ∃ μ : ℝ, (Ξ *ᵥ φ + c) m = (μ : ℂ) * φ m := by
  have hpt : ∀ m, ccmRiemannianProj φ (ccmNegEucGrad Ξ c φ) m = -(2 : ℂ) *
      ((Ξ *ᵥ φ + c) m - (Complex.re (star ((Ξ *ᵥ φ + c) m) * φ m) : ℂ) * φ m) := fun m ↦ by
    rw [ccmRiemannianProj_apply, ccmNegEucGrad_apply, Pi.add_apply]
    have heq : star (-(2 * (Ξ *ᵥ φ) m) - 2 * c m) * φ m =
        ((-2 : ℝ) : ℂ) * (star ((Ξ *ᵥ φ) m + c m) * φ m) := by simp [RCLike.star_def]; ring
    rw [heq, Complex.re_ofReal_mul]; push_cast; ring
  constructor
  · intro h m
    have hm := congrFun h m
    rw [hpt m, Pi.zero_apply, mul_eq_zero] at hm
    rcases hm with h2 | hsub
    · norm_num at h2
    · exact ⟨Complex.re (star ((Ξ *ᵥ φ + c) m) * φ m), sub_eq_zero.mp hsub⟩
  · intro h; ext m; rcases h m with ⟨μ, hμ⟩
    rw [hpt m, Pi.zero_apply, hμ]
    have hsr : star ((μ : ℂ) * φ m) = (μ : ℂ) * star (φ m) := by
      rw [star_mul, RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def, mul_comm]
    rw [hsr, mul_assoc, star_mul_self_of_norm_eq_one ((isUnitModulusPhase_iff φ).mp hφ m),
      mul_one, Complex.ofReal_re, sub_self, mul_zero]

private lemma exp_pi_div_four_sq_re :
    let φ₀ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
    φ₀.re = Real.sqrt 2 / 2 ∧ Complex.re (φ₀ * φ₀) = 0 := by
  intro φ₀
  have hre : φ₀.re = Real.sqrt 2 / 2 := by
    rw [show φ₀ = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) from rfl,
      Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_four]
  have him : φ₀.im = Real.sqrt 2 / 2 := by
    rw [show φ₀ = Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) from rfl,
      Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_four]
  exact ⟨hre, by rw [Complex.mul_re, hre, him, sub_self]⟩

/-- **Eq. (40) counterexample (mismatch with true tangent space)**: at $M = 1$ and
$\varphi_0 = e^{j\pi/4}$, `φ` lies on $\mathcal{S}^1$ and `z := ccmRiemannianProj φ ![1]` lies in
`ccmTangentSpace φ`, yet `z ∉ ccmTangentSpaceLit φ`. -/
theorem ccmTangentSpaceLit_ne_true :
    let φ : Fin 1 → ℂ := ![Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)]
    let z : Fin 1 → ℂ := ccmRiemannianProj φ ![1]
    IsUnitModulusPhase φ ∧ z ∈ ccmTangentSpace φ ∧ z ∉ ccmTangentSpaceLit φ := by
  let φ₀ : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I)
  let φ : Fin 1 → ℂ := ![φ₀]; let z : Fin 1 → ℂ := ccmRiemannianProj φ ![1]
  have hφ : IsUnitModulusPhase φ := (isUnitModulusPhase_iff φ).mpr fun m ↦ by
    fin_cases m; exact Complex.norm_exp_ofReal_mul_I (Real.pi / 4)
  obtain ⟨hφ₀_re, hsq_re⟩ := exp_pi_div_four_sq_re
  refine ⟨hφ, ccmRiemannianProj_mem_tangentSpace hφ ![1], fun hlit ↦ ?_⟩
  have h0 := (mem_ccmTangentSpaceLit_iff φ z).mp hlit 0
  have hz0 : z 0 = 1 - (φ₀.re : ℂ) * φ₀ := by simp [z, φ, ccmRiemannianProj_apply]
  have hcalc : Complex.re (z 0 * φ 0) = Real.sqrt 2 / 2 := by
    change Complex.re (z 0 * φ₀) = Real.sqrt 2 / 2
    rw [hz0, sub_mul, one_mul, Complex.sub_re, mul_assoc, Complex.re_ofReal_mul, hsq_re, mul_zero,
      sub_zero, hφ₀_re]
  rw [hcalc] at h0; linarith [show (0 : ℝ) < Real.sqrt 2 / 2 by positivity]

/-- **Eq. (40) counterexample (zero retraction denominator)**: at $M = 1$ and
$\varphi_0 = e^{j\pi/4}$, `w := -φ ∈ ccmTangentSpaceLit φ` yet `(φ + (1 : ℂ) • w) 0 = 0`, where
the retraction `1 / |φ̄|` divides by zero. -/
theorem ccmTangentSpaceLit_retraction_zero :
    let φ : Fin 1 → ℂ := ![Complex.exp ((Real.pi / 4 : ℝ) * Complex.I)]
    let w : Fin 1 → ℂ := -φ
    IsUnitModulusPhase φ ∧ w ∈ ccmTangentSpaceLit φ ∧ (φ + (1 : ℂ) • w) 0 = 0 := by
  let φ₀ : ℂ := Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I); let φ : Fin 1 → ℂ := ![φ₀]
  have hφ : IsUnitModulusPhase φ := (isUnitModulusPhase_iff φ).mpr fun m ↦ by
    fin_cases m; exact Complex.norm_exp_ofReal_mul_I (Real.pi / 4)
  refine ⟨hφ, (mem_ccmTangentSpaceLit_iff φ (-φ)).mpr fun m ↦ ?_, by simp⟩
  fin_cases m; change Complex.re (-φ₀ * φ₀) = 0
  rw [neg_mul, Complex.neg_re, exp_pi_div_four_sq_re.2, neg_zero]

end GradientsAndProjection

/-! ### 3. Tangent Update, Retraction, and Armijo Line Search (eqs. 44–46) -/

section RetractionAndArmijo

/-- Tangent-space update $\bar{\bm{\phi}}^t = \bm{\phi}^t + \zeta^t
P_{\mathcal{T}_{\bm{\phi}^t}\mathcal{S}^M}(\bm{\eta}^t)$ from eq. (44). -/
def ccmTangentUpdate {M : ℕ} (φ η : Fin M → ℂ) (ζ : ℝ) : Fin M → ℂ :=
  φ + (ζ : ℂ) • ccmRiemannianProj φ η

theorem ccmTangentUpdate_def {M : ℕ} (φ η : Fin M → ℂ) (ζ : ℝ) :
    ccmTangentUpdate φ η ζ = φ + (ζ : ℂ) • ccmRiemannianProj φ η := by rfl

theorem ccmTangentUpdate_apply {M : ℕ} (φ η : Fin M → ℂ) (ζ : ℝ) (m : Fin M) :
    ccmTangentUpdate φ η ζ m = φ m + (ζ : ℂ) * ccmRiemannianProj φ η m := by rfl

/-- Entrywise unit-modulus retraction $\bm{\psi} \odot \frac{1}{|\bm{\psi}|}$ onto
$\mathcal{S}^M$ from eq. (46). -/
noncomputable def ccmRetract {M : ℕ} (ψ : Fin M → ℂ) : Fin M → ℂ :=
  fun m ↦ ψ m / (‖ψ m‖ : ℂ)

theorem ccmRetract_def {M : ℕ} (ψ : Fin M → ℂ) :
    ccmRetract ψ = fun m ↦ ψ m / (‖ψ m‖ : ℂ) := by rfl

@[simp, grind =]
theorem ccmRetract_apply {M : ℕ} (ψ : Fin M → ℂ) (m : Fin M) :
    ccmRetract ψ m = ψ m / (‖ψ m‖ : ℂ) := by rfl

/-- Exact Pythagoras identity for the tangent update: for $\bm{\phi} \in \mathcal{S}^M$,
$\|(\bm{\phi} + \zeta v)_m\|^2 = 1 + \zeta^2 \|v_m\|^2$ where $v = P_{\mathcal{T}_{\bm{\phi}}
\mathcal{S}^M}(\bm{\eta})$. -/
theorem norm_sq_ccmTangentUpdate_apply {M : ℕ} {φ : Fin M → ℂ} (hφ : IsUnitModulusPhase φ)
    (η : Fin M → ℂ) (ζ : ℝ) (m : Fin M) :
    ‖ccmTangentUpdate φ η ζ m‖ ^ 2 = 1 + ζ ^ 2 * ‖ccmRiemannianProj φ η m‖ ^ 2 := by
  let v := ccmRiemannianProj φ η
  have hv_re : Complex.re (v m * star (φ m)) = 0 :=
    (mem_ccmTangentSpace_iff φ v).mp (ccmRiemannianProj_mem_tangentSpace hφ η) m
  have hsr : star ((ζ : ℂ) * v m) = (ζ : ℂ) * star (v m) := by
    rw [star_mul, RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def, mul_comm]
  rw [ccmTangentUpdate_apply, ← re_star_mul_self, star_add, hsr]
  have hexp : (star (φ m) + (ζ : ℂ) * star (v m)) * (φ m + (ζ : ℂ) * v m) =
      star (φ m) * φ m + (ζ : ℂ) * (star (φ m) * v m + star (v m) * φ m) +
        ((ζ ^ 2 : ℝ) : ℂ) * (star (v m) * v m) := by rw [Complex.ofReal_pow]; ring
  change Complex.re ((star (φ m) + (ζ : ℂ) * star (v m)) * (φ m + (ζ : ℂ) * v m)) = _
  rw [hexp, star_mul_self_of_norm_eq_one ((isUnitModulusPhase_iff φ).mp hφ m)]
  simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, re_star_mul_self]
  rw [re_star_mul_eq_re_mul_star (φ m) (v m), mul_comm (φ m) (star (v m)),
    re_star_mul_eq_re_mul_star (v m) (φ m), hv_re, add_zero, mul_zero, add_zero]

/-- Every tangent-update coordinate from $\bm{\phi} \in \mathcal{S}^M$ has modulus at least `1`.
-/
theorem one_le_norm_ccmTangentUpdate {M : ℕ} {φ : Fin M → ℂ} (hφ : IsUnitModulusPhase φ)
    (η : Fin M → ℂ) (ζ : ℝ) (m : Fin M) : 1 ≤ ‖ccmTangentUpdate φ η ζ m‖ := by
  have hsq : 1 ≤ ‖ccmTangentUpdate φ η ζ m‖ ^ 2 := by
    rw [norm_sq_ccmTangentUpdate_apply hφ η ζ m]
    linarith [mul_nonneg (sq_nonneg ζ) (sq_nonneg ‖ccmRiemannianProj φ η m‖)]
  nlinarith [norm_nonneg (ccmTangentUpdate φ η ζ m)]

/-- Retracting a true tangent update always yields a unit-modulus vector in $\mathcal{S}^M$. -/
theorem isUnitModulusPhase_ccmRetract_tangentUpdate {M : ℕ} {φ : Fin M → ℂ}
    (hφ : IsUnitModulusPhase φ) (η : Fin M → ℂ) (ζ : ℝ) :
    IsUnitModulusPhase (ccmRetract (ccmTangentUpdate φ η ζ)) := by
  rw [isUnitModulusPhase_iff]; intro m
  have hpos : 0 < ‖ccmTangentUpdate φ η ζ m‖ :=
    lt_of_lt_of_le zero_lt_one (one_le_norm_ccmTangentUpdate hφ η ζ m)
  rw [ccmRetract_apply, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    div_self hpos.ne']

private lemma hasDerivAt_phaseQuadObj_comp {M : ℕ} {Ξ : Matrix (Fin M) (Fin M) ℂ}
    (hΞ : Ξ.IsHermitian) (c : Fin M → ℂ) {γ : ℝ → Fin M → ℂ} {γ' : Fin M → ℂ} {t₀ : ℝ}
    (hγ : ∀ m, HasDerivAt (fun t ↦ γ t m) (γ' m) t₀) :
    HasDerivAt (fun t ↦ phaseQuadObj Ξ c (γ t))
      (Complex.re (star γ' ⬝ᵥ phaseEucGrad Ξ c (γ t₀))) t₀ := by
  have h1 : HasDerivAt (fun t ↦ star c ⬝ᵥ γ t) (star c ⬝ᵥ γ') t₀ :=
    HasDerivAt.fun_sum fun m _ ↦ (hγ m).const_mul (star (c m))
  have h2 : HasDerivAt (fun t ↦ star (γ t) ⬝ᵥ c) (star γ' ⬝ᵥ c) t₀ :=
    HasDerivAt.fun_sum fun m _ ↦ (hγ m).star.mul_const (c m)
  have h3 : HasDerivAt (fun t ↦ star (γ t) ⬝ᵥ (Ξ *ᵥ γ t))
      (star γ' ⬝ᵥ (Ξ *ᵥ γ t₀) + star (γ t₀) ⬝ᵥ (Ξ *ᵥ γ')) t₀ := by
    have hinner : ∀ i : Fin M, HasDerivAt (fun t ↦ star (γ t i) * (Ξ *ᵥ γ t) i)
        (star (γ' i) * (Ξ *ᵥ γ t₀) i + star (γ t₀ i) * (Ξ *ᵥ γ') i) t₀ := fun i ↦ by
      have hmul : HasDerivAt (fun t ↦ (Ξ *ᵥ γ t) i) ((Ξ *ᵥ γ') i) t₀ := by
        simpa only [Matrix.mulVec, dotProduct] using
          HasDerivAt.fun_sum fun j _ ↦ (hγ j).const_mul (Ξ i j)
      exact (hγ i).star.fun_mul hmul
    simpa only [dotProduct, Pi.star_apply, Finset.sum_add_distrib] using
      HasDerivAt.fun_sum fun i _ ↦ hinner i
  have htot := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ ((h1.fun_add h2).fun_add h3)
  have hre : Complex.re (star c ⬝ᵥ γ' + star γ' ⬝ᵥ c +
        (star γ' ⬝ᵥ (Ξ *ᵥ γ t₀) + star (γ t₀) ⬝ᵥ (Ξ *ᵥ γ'))) =
      Complex.re (star γ' ⬝ᵥ phaseEucGrad Ξ c (γ t₀)) := by
    have hdot : star γ' ⬝ᵥ phaseEucGrad Ξ c (γ t₀) =
        2 * (star γ' ⬝ᵥ (Ξ *ᵥ γ t₀) + star γ' ⬝ᵥ c) := by
      simp only [dotProduct, phaseEucGrad_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hdot, show (2 : ℂ) = ((2 : ℝ) : ℂ) from by norm_num, Complex.re_ofReal_mul,
      Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re,
      re_star_dotProduct_comm c γ',
      show Complex.re (star (γ t₀) ⬝ᵥ (Ξ *ᵥ γ')) = Complex.re (star γ' ⬝ᵥ (Ξ *ᵥ γ t₀)) by
        rw [← star_dotProduct_mulVec_eq hΞ (γ t₀) γ', RCLike.star_def, Complex.conj_re]]
    ring
  have hfun : (fun t ↦ phaseQuadObj Ξ c (γ t)) =
      fun t ↦ Complex.reCLM (star c ⬝ᵥ γ t + star (γ t) ⬝ᵥ c + star (γ t) ⬝ᵥ (Ξ *ᵥ γ t)) :=
    funext fun t ↦ phaseQuadObj_def Ξ c (γ t)
  rw [hfun, ← hre]
  exact htot

private lemma hasDerivAt_ccmRetract_tangentUpdate_entry {M : ℕ} {φ : Fin M → ℂ}
    (hφ : IsUnitModulusPhase φ) (η : Fin M → ℂ) (m : Fin M) (ζ₀ : ℝ) :
    ∃ w : ℂ, HasDerivAt (fun ζ : ℝ ↦ ccmRetract (ccmTangentUpdate φ η ζ) m) w ζ₀ ∧
      (ζ₀ = 0 → w = ccmRiemannianProj φ η m) := by
  let v := ccmRiemannianProj φ η
  let g : ℝ → ℝ := fun ζ ↦ 1 + ζ ^ 2 * ‖v m‖ ^ 2
  have hg_pos : ∀ ζ : ℝ, 0 < g ζ := fun ζ ↦ by
    dsimp [g]; linarith [mul_nonneg (sq_nonneg ζ) (sq_nonneg ‖v m‖)]
  have hg_deriv : HasDerivAt g (2 * ζ₀ * ‖v m‖ ^ 2) ζ₀ := by
    simpa [g] using (((hasDerivAt_id' ζ₀).fun_pow 2).mul_const (‖v m‖ ^ 2)).const_add 1
  have hsqrt_ne : Real.sqrt (g ζ₀) ≠ 0 := (Real.sqrt_pos.mpr (hg_pos ζ₀)).ne'
  have hinv_deriv := HasDerivAt.ofReal_comp ((hg_deriv.sqrt (hg_pos ζ₀).ne').fun_inv hsqrt_ne)
  have hline_deriv : HasDerivAt (fun ζ : ℝ ↦ φ m + (ζ : ℂ) * v m) (v m) ζ₀ := by
    simpa using ((HasDerivAt.ofReal_comp (hasDerivAt_id' ζ₀)).mul_const (v m)).const_add (φ m)
  have hprod := hinv_deriv.fun_mul hline_deriv
  have hfun : (fun ζ : ℝ ↦ ccmRetract (ccmTangentUpdate φ η ζ) m) =
      fun ζ : ℝ ↦ (((Real.sqrt (g ζ))⁻¹ : ℝ) : ℂ) * (φ m + (ζ : ℂ) * v m) := by
    funext ζ
    have hnorm : ‖ccmTangentUpdate φ η ζ m‖ = Real.sqrt (g ζ) := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_ccmTangentUpdate_apply hφ η ζ m]
    change (φ m + (ζ : ℂ) * v m) / (‖ccmTangentUpdate φ η ζ m‖ : ℂ) = _
    rw [hnorm, div_eq_inv_mul, Complex.ofReal_inv]
  rw [hfun]; refine ⟨_, hprod, ?_⟩; rintro rfl; simp [g, v]

private lemma re_star_proj_dotProduct_phaseEucGrad {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ)
    (c : Fin M → ℂ) {φ : Fin M → ℂ} (hφ : IsUnitModulusPhase φ) :
    Complex.re (star (ccmRiemannianProj φ (ccmNegEucGrad Ξ c φ)) ⬝ᵥ phaseEucGrad Ξ c φ) =
      -∑ m : Fin M, ‖ccmRiemannianProj φ (ccmNegEucGrad Ξ c φ) m‖ ^ 2 := by
  rw [← neg_neg (phaseEucGrad Ξ c φ), ← ccmNegEucGrad_eq_neg_phaseEucGrad, dotProduct_neg,
    Complex.neg_re, re_star_dotProduct_comm, re_star_dotProduct_self_ccmRiemannianProj hφ]

private lemma sum_norm_sq_pos_of_ne_zero {M : ℕ} {v : Fin M → ℂ} (hv : v ≠ 0) :
    0 < ∑ m : Fin M, ‖v m‖ ^ 2 := by
  obtain ⟨m₀, hm₀⟩ := Function.ne_iff.mp hv
  exact lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hm₀))
    (Finset.single_le_sum (fun m _ ↦ sq_nonneg ‖v m‖) (Finset.mem_univ m₀))

private lemma ccmRetract_tangentUpdate_zero {M : ℕ} {φ : Fin M → ℂ}
    (hφ : IsUnitModulusPhase φ) (η : Fin M → ℂ) : ccmRetract (ccmTangentUpdate φ η 0) = φ := by
  ext m; simp [ccmRetract_apply, ccmTangentUpdate_apply, (isUnitModulusPhase_iff φ).mp hφ m]

/-- Derivative of `phaseQuadObj Ξ c` along the tangent update at $\zeta = 0$ equals
$-\|P_{\mathcal{T}_{\bm{\phi}}\mathcal{S}^M}(-\nabla f(\bm{\phi}))\|_2^2$. -/
theorem hasDerivAt_phaseQuadObj_tangent {M : ℕ} {Ξ : Matrix (Fin M) (Fin M) ℂ}
    (hΞ : Ξ.IsHermitian) (c : Fin M → ℂ) {φ : Fin M → ℂ} (hφ : IsUnitModulusPhase φ) :
    let v := ccmRiemannianProj φ (ccmNegEucGrad Ξ c φ)
    HasDerivAt (fun ζ : ℝ ↦ phaseQuadObj Ξ c (ccmTangentUpdate φ (ccmNegEucGrad Ξ c φ) ζ))
      (-∑ m : Fin M, ‖v m‖ ^ 2) 0 := by
  intro v
  have heq : (fun ζ : ℝ ↦ phaseQuadObj Ξ c (ccmTangentUpdate φ (ccmNegEucGrad Ξ c φ) ζ)) =
      fun ζ : ℝ ↦ phaseQuadObj Ξ c (φ + (ζ : ℂ) • v) :=
    funext fun ζ ↦ by rw [ccmTangentUpdate_def]
  rw [heq, ← re_star_proj_dotProduct_phaseEucGrad Ξ c hφ]
  exact hasDerivAt_phaseQuadObj_line hΞ c φ v

/-- Derivative of `phaseQuadObj Ξ c` along the retracted manifold curve at $\zeta = 0$ agrees with
$-\|P_{\mathcal{T}_{\bm{\phi}}\mathcal{S}^M}(-\nabla f(\bm{\phi}))\|_2^2$. -/
theorem hasDerivAt_phaseQuadObj_retract {M : ℕ} {Ξ : Matrix (Fin M) (Fin M) ℂ}
    (hΞ : Ξ.IsHermitian) (c : Fin M → ℂ) {φ : Fin M → ℂ} (hφ : IsUnitModulusPhase φ) :
    let v := ccmRiemannianProj φ (ccmNegEucGrad Ξ c φ)
    HasDerivAt
      (fun ζ : ℝ ↦ phaseQuadObj Ξ c (ccmRetract (ccmTangentUpdate φ (ccmNegEucGrad Ξ c φ) ζ)))
      (-∑ m : Fin M, ‖v m‖ ^ 2) 0 := by
  have hcomp : ∀ m, HasDerivAt
      (fun ζ : ℝ ↦ ccmRetract (ccmTangentUpdate φ (ccmNegEucGrad Ξ c φ) ζ) m)
      (ccmRiemannianProj φ (ccmNegEucGrad Ξ c φ) m) 0 := fun m ↦ by
    obtain ⟨w, hw, hw0⟩ :=
      hasDerivAt_ccmRetract_tangentUpdate_entry hφ (ccmNegEucGrad Ξ c φ) m 0
    rwa [hw0 rfl] at hw
  have hd := hasDerivAt_phaseQuadObj_comp hΞ c hcomp
  rw [ccmRetract_tangentUpdate_zero hφ, re_star_proj_dotProduct_phaseEucGrad Ξ c hφ] at hd
  exact hd

private lemma differentiable_phaseQuadObj_retract {M : ℕ} {Ξ : Matrix (Fin M) (Fin M) ℂ}
    (hΞ : Ξ.IsHermitian) (c : Fin M → ℂ) {φ : Fin M → ℂ} (hφ : IsUnitModulusPhase φ)
    (η : Fin M → ℂ) :
    Differentiable ℝ (fun ζ : ℝ ↦ phaseQuadObj Ξ c (ccmRetract (ccmTangentUpdate φ η ζ))) := by
  intro ζ₀
  have hpt : ∀ m, ∃ w : ℂ,
      HasDerivAt (fun ζ : ℝ ↦ ccmRetract (ccmTangentUpdate φ η ζ) m) w ζ₀ := fun m ↦
    ⟨_, (hasDerivAt_ccmRetract_tangentUpdate_entry hφ η m ζ₀).choose_spec.1⟩
  choose w hw using hpt
  exact (hasDerivAt_phaseQuadObj_comp hΞ c hw).differentiableAt

/-- Existence of a positive Armijo step size $\zeta > 0$ along the tangent update (eq. 45)
whenever the Riemannian gradient is nonzero and $\tau \in (0, 1)$. -/
theorem exists_armijo_tangent_step {M : ℕ} {Ξ : Matrix (Fin M) (Fin M) ℂ}
    (hΞ : Ξ.IsHermitian) (c : Fin M → ℂ) {φ : Fin M → ℂ} (hφ : IsUnitModulusPhase φ)
    (hv : ccmRiemannianProj φ (ccmNegEucGrad Ξ c φ) ≠ 0) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    ∃ ζ > 0, Optimization.SatisfiesArmijo
      (fun s ↦ phaseQuadObj Ξ c (ccmTangentUpdate φ (ccmNegEucGrad Ξ c φ) s)) τ ζ := by
  let v := ccmRiemannianProj φ (ccmNegEucGrad Ξ c φ)
  let a : ℝ := ∑ m : Fin M, ‖v m‖ ^ 2; have ha_pos : 0 < a := sum_norm_sq_pos_of_ne_zero hv
  let b : ℝ := Complex.re (star v ⬝ᵥ (Ξ *ᵥ v))
  let ζ : ℝ := (1 - τ) * a / (2 * (|b| + 1))
  have hζ_pos : 0 < ζ := div_pos (mul_pos (sub_pos.mpr hτ₁) ha_pos) (by positivity)
  have hd0 := hasDerivAt_phaseQuadObj_tangent hΞ c hφ; dsimp only at hd0
  refine ⟨ζ, hζ_pos, (Optimization.satisfiesArmijo_iff_of_hasDerivAt hd0).mpr ⟨hζ_pos, ?_⟩⟩
  have hline : phaseQuadObj Ξ c (ccmTangentUpdate φ (ccmNegEucGrad Ξ c φ) ζ) =
      phaseQuadObj Ξ c φ - ζ * a + ζ ^ 2 * b := by
    rw [ccmTangentUpdate_def]
    have hq := phaseQuadObj_line_eq hΞ c φ v ζ
    rw [show Complex.re (star v ⬝ᵥ phaseEucGrad Ξ c φ) = -a from
      re_star_proj_dotProduct_phaseEucGrad Ξ c hφ] at hq
    change _ = phaseQuadObj Ξ c φ - ζ * a + ζ ^ 2 * b; linarith
  have h0 : ccmTangentUpdate φ (ccmNegEucGrad Ξ c φ) 0 = φ := by simp [ccmTangentUpdate_def]
  rw [hline, h0]
  have hb_le : ζ * b ≤ (1 - τ) * a := by
    have hmul : ζ * b ≤ ζ * (|b| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self b]) hζ_pos.le
    have hhalf : ζ * (|b| + 1) = ((1 - τ) * a) / 2 := by
      dsimp [ζ]; field_simp [(by positivity : (|b| + 1 : ℝ) ≠ 0)]
    linarith [mul_pos (sub_pos.mpr hτ₁) ha_pos]
  have hsq_le : ζ ^ 2 * b ≤ ζ * ((1 - τ) * a) := by
    rw [show ζ ^ 2 * b = ζ * (ζ * b) by ring]; exact mul_le_mul_of_nonneg_left hb_le hζ_pos.le
  nlinarith

/-- Existence of a positive Armijo step size $\zeta > 0$ along the retracted manifold curve
satisfying both `Optimization.SatisfiesArmijo` and strict objective decrease whenever the
Riemannian gradient is nonzero and $\tau \in (0, 1)$. -/
theorem exists_armijo_retract_step {M : ℕ} {Ξ : Matrix (Fin M) (Fin M) ℂ}
    (hΞ : Ξ.IsHermitian) (c : Fin M → ℂ) {φ : Fin M → ℂ} (hφ : IsUnitModulusPhase φ)
    (hv : ccmRiemannianProj φ (ccmNegEucGrad Ξ c φ) ≠ 0) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) :
    ∃ ζ > 0, Optimization.SatisfiesArmijo
        (fun s ↦ phaseQuadObj Ξ c (ccmRetract (ccmTangentUpdate φ (ccmNegEucGrad Ξ c φ) s))) τ ζ ∧
      phaseQuadObj Ξ c (ccmRetract (ccmTangentUpdate φ (ccmNegEucGrad Ξ c φ) ζ)) <
        phaseQuadObj Ξ c φ := by
  let ψ : ℝ → ℝ := fun s ↦
    phaseQuadObj Ξ c (ccmRetract (ccmTangentUpdate φ (ccmNegEucGrad Ξ c φ) s))
  have hdiff := differentiable_phaseQuadObj_retract hΞ c hφ (ccmNegEucGrad Ξ c φ)
  have hd0 := hasDerivAt_phaseQuadObj_retract hΞ c hφ; dsimp only at hd0
  have hderiv_neg : deriv ψ 0 < 0 := by
    rw [hd0.deriv]; linarith [sum_norm_sq_pos_of_ne_zero hv]
  obtain ⟨φmin, _, hφmin_min⟩ := exists_isMinOn_phaseQuadObj Ξ c
  have hbdd : BddBelow (ψ '' Set.Ici 0) := ⟨phaseQuadObj Ξ c φmin, by
    rintro y ⟨s, _, rfl⟩
    exact hφmin_min (isUnitModulusPhase_ccmRetract_tangentUpdate hφ (ccmNegEucGrad Ξ c φ) s)⟩
  obtain ⟨ζ, hζ_pos, hsw⟩ :=
    Optimization.exists_satisfiesStrongWolfe_of_differentiable_of_bddBelow
      hdiff hbdd hderiv_neg hτ₀ hτ₁ le_rfl
  have harm := hsw.satisfiesArmijo
  have hlt : ψ ζ < ψ 0 := harm.lt_zero hτ₀ hderiv_neg
  dsimp only [ψ] at hlt
  rw [ccmRetract_tangentUpdate_zero hφ] at hlt
  exact ⟨ζ, hζ_pos, harm, hlt⟩

/-- **Eq. (45) counterexample (pre-retraction Armijo fails descent after retraction)**: at
$M = 1$ with strictly positive-definite Hermitian $\mathbf{\Xi} = [1]$, $\mathbf{c} = [-5 + j]$,
$\bm{\phi} = [1] \in \mathcal{S}^1$ (nonzero Riemannian gradient), and $\tau = 1/4 \in (0, 1/2)$,
the step size $\zeta = 1/2$ satisfies the literal tangent-space Armijo inequality (`TWC.tex`
line 599, eq. (45)) on $\bar{\bm{\phi}} = [1 - j]$, yet retracting via eq. (46) strictly ascends
`phaseQuadObj` from $-9$ to $-6\sqrt{2} + 1 > -9$. -/
theorem ccmArmijoLit_not_retract_descent :
    let Ξ : Matrix (Fin 1) (Fin 1) ℂ := !![(1 : ℂ)]
    let c : Fin 1 → ℂ := ![-5 + Complex.I]
    let φ : Fin 1 → ℂ := ![1]
    Ξ.PosDef ∧
      IsUnitModulusPhase φ ∧
      ccmRiemannianProj φ (ccmNegEucGrad Ξ c φ) ≠ 0 ∧
      Optimization.SatisfiesArmijo
        (fun s ↦ phaseQuadObj Ξ c (ccmTangentUpdate φ (ccmNegEucGrad Ξ c φ) s))
        (1 / 4) (1 / 2) ∧
      phaseQuadObj Ξ c φ <
        phaseQuadObj Ξ c (ccmRetract (ccmTangentUpdate φ (ccmNegEucGrad Ξ c φ) (1 / 2))) := by
  let Ξ : Matrix (Fin 1) (Fin 1) ℂ := !![(1 : ℂ)]
  let c : Fin 1 → ℂ := ![-5 + Complex.I]
  let φ : Fin 1 → ℂ := ![1]
  have hΞ_eq : Ξ = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Ξ]
  have hΞ_mul : ∀ v : Fin 1 → ℂ, Ξ *ᵥ v = v := fun v ↦ by rw [hΞ_eq, Matrix.one_mulVec]
  have hΞ_posDef : Ξ.PosDef := hΞ_eq ▸ Matrix.PosDef.one
  have hφ : IsUnitModulusPhase φ := (isUnitModulusPhase_iff φ).mpr fun m ↦ by
    fin_cases m
    simp [φ]
  have hv0 : ccmRiemannianProj φ (ccmNegEucGrad Ξ c φ) 0 = -2 * Complex.I := by
    rw [ccmRiemannianProj_apply, ccmNegEucGrad_apply, hΞ_mul]
    simp only [φ, c, Matrix.cons_val_zero, RCLike.star_def]
    have hre : Complex.re (starRingEnd ℂ (-(2 * 1) - 2 * (-5 + Complex.I)) * 1) = 8 := by
      simp [Complex.conj_re]
      norm_num
    rw [hre]
    push_cast
    ring
  have hv_ne : ccmRiemannianProj φ (ccmNegEucGrad Ξ c φ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    rw [hv0, Pi.zero_apply] at h0
    have him := congrArg Complex.im h0
    norm_num at him
  have hv_sq : ∑ m : Fin 1, ‖ccmRiemannianProj φ (ccmNegEucGrad Ξ c φ) m‖ ^ 2 = 4 := by
    rw [Fin.sum_univ_one, hv0, show (-2 : ℂ) * Complex.I = ((-2 : ℝ) : ℂ) * Complex.I by norm_num,
      norm_mul, Complex.norm_real, Complex.norm_I]
    norm_num
  have hf0 : phaseQuadObj Ξ c φ = -9 := by
    rw [phaseQuadObj_def, hΞ_mul]
    simp [dotProduct, φ, c, RCLike.star_def]
    norm_num
  have hu0 : ccmTangentUpdate φ (ccmNegEucGrad Ξ c φ) (1 / 2) 0 = 1 - Complex.I := by
    rw [ccmTangentUpdate_apply, hv0]
    simp only [φ, Matrix.cons_val_zero]
    push_cast
    ring
  have hf_tan : phaseQuadObj Ξ c (ccmTangentUpdate φ (ccmNegEucGrad Ξ c φ) (1 / 2)) = -10 := by
    rw [phaseQuadObj_def, hΞ_mul]
    simp only [dotProduct, Fin.sum_univ_one, Pi.star_apply, hu0, c, Matrix.cons_val_zero,
      RCLike.star_def]
    have hval :
        starRingEnd ℂ (-5 + Complex.I) * (1 - Complex.I) +
          starRingEnd ℂ (1 - Complex.I) * (-5 + Complex.I) +
          starRingEnd ℂ (1 - Complex.I) * (1 - Complex.I) = (-10 : ℂ) := by
      simp only [map_add, map_sub, map_neg, map_one, Complex.conj_I, map_ofNat]
      linear_combination Complex.I_sq
    rw [hval]
    norm_num
  have hd0 := hasDerivAt_phaseQuadObj_tangent hΞ_posDef.isHermitian c hφ
  have harm : Optimization.SatisfiesArmijo
      (fun s ↦ phaseQuadObj Ξ c (ccmTangentUpdate φ (ccmNegEucGrad Ξ c φ) s))
      (1 / 4) (1 / 2) := by
    rw [Optimization.satisfiesArmijo_iff_of_hasDerivAt hd0]
    have htan0 : ccmTangentUpdate φ (ccmNegEucGrad Ξ c φ) 0 = φ := by
      simp [ccmTangentUpdate_def]
    refine ⟨by norm_num, ?_⟩
    rw [htan0, hf_tan, hf0, hv_sq]
    norm_num
  have hnorm_u : ‖1 - Complex.I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp
    norm_num
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hf_ret :
      phaseQuadObj Ξ c (ccmRetract (ccmTangentUpdate φ (ccmNegEucGrad Ξ c φ) (1 / 2))) =
        -12 / Real.sqrt 2 + 1 := by
    rw [phaseQuadObj_def, hΞ_mul]
    simp only [dotProduct, Fin.sum_univ_one, Pi.star_apply, ccmRetract_apply, hu0, hnorm_u, c,
      Matrix.cons_val_zero, RCLike.star_def]
    have hs2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, hsqrt2_sq]
      norm_num
    have hs_ne : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt2_pos.ne'
    have hval :
        starRingEnd ℂ (-5 + Complex.I) * ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) +
          starRingEnd ℂ ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) * (-5 + Complex.I) +
          starRingEnd ℂ ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) *
            ((1 - Complex.I) / (Real.sqrt 2 : ℂ)) =
          (((-12 / Real.sqrt 2 + 1 : ℝ) : ℂ)) := by
      simp only [map_div₀, map_add, map_sub, map_neg, map_one, Complex.conj_I, map_ofNat,
        Complex.conj_ofReal]
      push_cast
      field_simp [hs_ne]
      linear_combination (2 * (Real.sqrt 2 : ℂ) - 1) * Complex.I_sq - hs2
    rw [hval, Complex.ofReal_re]
  have hlt : phaseQuadObj Ξ c φ <
      phaseQuadObj Ξ c (ccmRetract (ccmTangentUpdate φ (ccmNegEucGrad Ξ c φ) (1 / 2))) := by
    rw [hf0, hf_ret, neg_div]
    have hdiv : 12 / Real.sqrt 2 < 10 :=
      (div_lt_iff₀ hsqrt2_pos).mpr (by nlinarith [hsqrt2_pos, hsqrt2_sq])
    linarith
  exact ⟨hΞ_posDef, hφ, hv_ne, harm, hlt⟩

end RetractionAndArmijo

/-! ### 4. CCM Algorithm 1, Monotone Descent, and WMMSE Ascent -/

section Algorithm1

/-- Single iteration of CCM Algorithm 1 (`TWC.tex`, Algorithm `\label{CCM}`): when the inputs are
valid and the Riemannian gradient is nonzero, advances along a retracted Armijo step; otherwise
leaves $\bm{\phi}$ fixed. -/
noncomputable def ccmStep {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (τ : ℝ)
    (φ : Fin M → ℂ) : Fin M → ℂ :=
  @dite (Fin M → ℂ) (Ξ.IsHermitian ∧ IsUnitModulusPhase φ ∧ 0 < τ ∧ τ < 1 ∧
      ccmRiemannianProj φ (ccmNegEucGrad Ξ c φ) ≠ 0) (Classical.propDecidable _)
    (fun h ↦
      let ζ := Classical.choose
        (exists_armijo_retract_step h.1 c h.2.1 h.2.2.2.2 h.2.2.1 h.2.2.2.1)
      ccmRetract (ccmTangentUpdate φ (ccmNegEucGrad Ξ c φ) ζ))
    (fun _ ↦ φ)

theorem ccmStep_def {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (τ : ℝ)
    (φ : Fin M → ℂ) :
    ccmStep Ξ c τ φ =
      @dite (Fin M → ℂ) (Ξ.IsHermitian ∧ IsUnitModulusPhase φ ∧ 0 < τ ∧ τ < 1 ∧
          ccmRiemannianProj φ (ccmNegEucGrad Ξ c φ) ≠ 0) (Classical.propDecidable _)
        (fun h ↦
          let ζ := Classical.choose
            (exists_armijo_retract_step h.1 c h.2.1 h.2.2.2.2 h.2.2.1 h.2.2.2.1)
          ccmRetract (ccmTangentUpdate φ (ccmNegEucGrad Ξ c φ) ζ))
        (fun _ ↦ φ) := by rfl

/-- At any Riemannian stationary point, `ccmStep` leaves $\bm{\phi}$ unchanged. -/
theorem ccmStep_of_eq_zero {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (τ : ℝ)
    {φ : Fin M → ℂ} (hv : ccmRiemannianProj φ (ccmNegEucGrad Ξ c φ) = 0) :
    ccmStep Ξ c τ φ = φ := by
  rw [ccmStep_def]; split_ifs with h
  · exact absurd hv h.2.2.2.2
  · rfl

/-- Every CCM step preserves the unit-modulus manifold $\mathcal{S}^M$. -/
theorem isUnitModulusPhase_ccmStep {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)
    (τ : ℝ) {φ : Fin M → ℂ} (hφ : IsUnitModulusPhase φ) :
    IsUnitModulusPhase (ccmStep Ξ c τ φ) := by
  rw [ccmStep_def]; split_ifs with h
  · exact isUnitModulusPhase_ccmRetract_tangentUpdate hφ (ccmNegEucGrad Ξ c φ) _
  · exact hφ

/-- Strict decrease of `phaseQuadObj` under a single CCM step whenever the Riemannian gradient is
nonzero. -/
theorem phaseQuadObj_ccmStep_lt {M : ℕ} {Ξ : Matrix (Fin M) (Fin M) ℂ} (hΞ : Ξ.IsHermitian)
    (c : Fin M → ℂ) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) {φ : Fin M → ℂ}
    (hφ : IsUnitModulusPhase φ) (hv : ccmRiemannianProj φ (ccmNegEucGrad Ξ c φ) ≠ 0) :
    phaseQuadObj Ξ c (ccmStep Ξ c τ φ) < phaseQuadObj Ξ c φ := by
  rw [ccmStep_def]; split_ifs with h
  · exact (Classical.choose_spec
      (exists_armijo_retract_step h.1 c h.2.1 h.2.2.2.2 h.2.2.1 h.2.2.2.1)).2.2
  · exact absurd ⟨hΞ, hφ, hτ₀, hτ₁, hv⟩ h

/-- Monotone non-increase of `phaseQuadObj` under a single CCM step. -/
theorem phaseQuadObj_ccmStep_le {M : ℕ} {Ξ : Matrix (Fin M) (Fin M) ℂ} (hΞ : Ξ.IsHermitian)
    (c : Fin M → ℂ) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) {φ : Fin M → ℂ}
    (hφ : IsUnitModulusPhase φ) :
    phaseQuadObj Ξ c (ccmStep Ξ c τ φ) ≤ phaseQuadObj Ξ c φ := by
  by_cases hv : ccmRiemannianProj φ (ccmNegEucGrad Ξ c φ) = 0
  · rw [ccmStep_of_eq_zero Ξ c τ hv]
  · exact (phaseQuadObj_ccmStep_lt hΞ c hτ₀ hτ₁ hφ hv).le

/-- Infinite sequence of CCM Algorithm 1 iterates starting from $\bm{\phi}^0$. -/
noncomputable def ccmIterates {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (τ : ℝ)
    (φ₀ : Fin M → ℂ) : ℕ → Fin M → ℂ
  | 0 => φ₀
  | t + 1 => ccmStep Ξ c τ (ccmIterates Ξ c τ φ₀ t)

@[simp, grind =]
theorem ccmIterates_zero {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (τ : ℝ)
    (φ₀ : Fin M → ℂ) : ccmIterates Ξ c τ φ₀ 0 = φ₀ := by rfl

@[simp, grind =]
theorem ccmIterates_succ {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (τ : ℝ)
    (φ₀ : Fin M → ℂ) (t : ℕ) :
    ccmIterates Ξ c τ φ₀ (t + 1) = ccmStep Ξ c τ (ccmIterates Ξ c τ φ₀ t) := by rfl

theorem isUnitModulusPhase_ccmIterates {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)
    (τ : ℝ) {φ₀ : Fin M → ℂ} (hφ₀ : IsUnitModulusPhase φ₀) (t : ℕ) :
    IsUnitModulusPhase (ccmIterates Ξ c τ φ₀ t) := by
  induction t with
  | zero => exact hφ₀
  | succ t ih => exact isUnitModulusPhase_ccmStep Ξ c τ ih

/-- Monotone non-increase of `phaseQuadObj` along the full sequence `ccmIterates`. -/
theorem phaseQuadObj_ccmIterates_antitone {M : ℕ} {Ξ : Matrix (Fin M) (Fin M) ℂ}
    (hΞ : Ξ.IsHermitian) (c : Fin M → ℂ) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    {φ₀ : Fin M → ℂ} (hφ₀ : IsUnitModulusPhase φ₀) :
    Antitone (fun t ↦ phaseQuadObj Ξ c (ccmIterates Ξ c τ φ₀ t)) :=
  antitone_nat_of_succ_le fun t ↦
    phaseQuadObj_ccmStep_le hΞ c hτ₀ hτ₁ (isUnitModulusPhase_ccmIterates Ξ c τ hφ₀ t)

/-- Bounded execution of CCM Algorithm 1 (`TWC.tex`, Algorithm `\label{CCM}`) terminating when
either $|(f(\bm{\phi}^t) - f(\bm{\phi}^{t+1})) / f(\bm{\phi}^{t+1})| \le \varepsilon$ or `tMax`
iterations are reached. -/
noncomputable def ccmRun {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (τ : ℝ)
    (tMax : ℕ) (ε : ℝ) (φ₀ : Fin M → ℂ) : Fin M → ℂ :=
  match tMax with
  | 0 => φ₀
  | t + 1 =>
      let φ₁ := ccmStep Ξ c τ φ₀
      let f₀ := phaseQuadObj Ξ c φ₀
      let f₁ := phaseQuadObj Ξ c φ₁
      if |(f₀ - f₁) / f₁| ≤ ε then φ₁ else ccmRun Ξ c τ t ε φ₁

@[simp, grind =]
theorem ccmRun_zero {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (τ ε : ℝ)
    (φ₀ : Fin M → ℂ) : ccmRun Ξ c τ 0 ε φ₀ = φ₀ := by rfl

theorem ccmRun_succ {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ) (τ : ℝ)
    (t : ℕ) (ε : ℝ) (φ₀ : Fin M → ℂ) :
    ccmRun Ξ c τ (t + 1) ε φ₀ =
      let φ₁ := ccmStep Ξ c τ φ₀
      let f₀ := phaseQuadObj Ξ c φ₀
      let f₁ := phaseQuadObj Ξ c φ₁
      if |(f₀ - f₁) / f₁| ≤ ε then φ₁ else ccmRun Ξ c τ t ε φ₁ := by rfl

/-- Any output of `ccmRun` coincides with some iterate `ccmIterates ... t` with `t ≤ tMax`. -/
theorem exists_le_ccmRun_eq_ccmIterates {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)
    (τ ε : ℝ) (tMax : ℕ) (φ₀ : Fin M → ℂ) :
    ∃ t ≤ tMax, ccmRun Ξ c τ tMax ε φ₀ = ccmIterates Ξ c τ φ₀ t := by
  induction tMax generalizing φ₀ with
  | zero => exact ⟨0, le_rfl, rfl⟩
  | succ n ih =>
      rw [ccmRun_succ]; dsimp only
      split_ifs with hstop
      · exact ⟨1, Nat.succ_le_succ (Nat.zero_le n), rfl⟩
      · obtain ⟨t, ht_le, ht_eq⟩ := ih (ccmStep Ξ c τ φ₀)
        refine ⟨t + 1, Nat.succ_le_succ ht_le, ?_⟩
        rw [ht_eq]; clear ht_eq hstop ht_le ih
        induction t with
        | zero => rfl
        | succ k ihk => rw [ccmIterates_succ, ihk]; rfl

/-- Feasibility on $\mathcal{S}^M$ of the output of `ccmRun`. -/
theorem isUnitModulusPhase_ccmRun {M : ℕ} (Ξ : Matrix (Fin M) (Fin M) ℂ) (c : Fin M → ℂ)
    (τ : ℝ) (tMax : ℕ) (ε : ℝ) {φ₀ : Fin M → ℂ} (hφ₀ : IsUnitModulusPhase φ₀) :
    IsUnitModulusPhase (ccmRun Ξ c τ tMax ε φ₀) := by
  obtain ⟨t, _, ht⟩ := exists_le_ccmRun_eq_ccmIterates Ξ c τ ε tMax φ₀
  exact ht ▸ isUnitModulusPhase_ccmIterates Ξ c τ hφ₀ t

/-- Monotone descent guarantee `phaseQuadObj Ξ c (ccmRun ...) ≤ phaseQuadObj Ξ c φ₀`. -/
theorem phaseQuadObj_ccmRun_le {M : ℕ} {Ξ : Matrix (Fin M) (Fin M) ℂ} (hΞ : Ξ.IsHermitian)
    (c : Fin M → ℂ) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (tMax : ℕ) (ε : ℝ)
    {φ₀ : Fin M → ℂ} (hφ₀ : IsUnitModulusPhase φ₀) :
    phaseQuadObj Ξ c (ccmRun Ξ c τ tMax ε φ₀) ≤ phaseQuadObj Ξ c φ₀ := by
  obtain ⟨t, _, ht⟩ := exists_le_ccmRun_eq_ccmIterates Ξ c τ ε tMax φ₀
  exact ht ▸ phaseQuadObj_ccmIterates_antitone hΞ c hτ₀ hτ₁ hφ₀ (Nat.zero_le t)

section WmmseBridge

variable {d : NetworkDimensions}

/-- A single CCM step on `phaseQuadMatrix` and `phaseLinearVec` decreases `phaseWeightedMseSum`.
-/
theorem phaseWeightedMseSum_ccmStep_le (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) {W : WeightMatrices d}
    (hW : IsPosDefWeights W) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    {φ : Fin d.risElements → ℂ} (hφ : IsUnitModulusPhase φ) :
    let Ξ := phaseQuadMatrix ch p F U W; let c := phaseLinearVec ch p F U W
    phaseWeightedMseSum ch p F (ccmStep Ξ c τ φ) U W ≤ phaseWeightedMseSum ch p F φ U W :=
  (phaseQuadObj_le_iff_phaseWeightedMseSum_le ch p F _ φ U hW).mp
    (phaseQuadObj_ccmStep_le (phaseQuadMatrix_isHermitian ch p F U hW) _ hτ₀ hτ₁ hφ)

/-- A single CCM step on `phaseQuadMatrix` and `phaseLinearVec` ascends `wmmseObjective`. -/
theorem wmmseObjective_le_ccmStep (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) {W : WeightMatrices d}
    (hW : IsPosDefWeights W) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    {φ : Fin d.risElements → ℂ} (hφ : IsUnitModulusPhase φ) :
    let Ξ := phaseQuadMatrix ch p F U W; let c := phaseLinearVec ch p F U W
    wmmseObjective ch p F φ U W ≤ wmmseObjective ch p F (ccmStep Ξ c τ φ) U W :=
  (phaseQuadObj_le_iff_wmmseObjective_ge ch p F _ φ U hW).mp
    (phaseQuadObj_ccmStep_le (phaseQuadMatrix_isHermitian ch p F U hW) _ hτ₀ hτ₁ hφ)

/-- Strict ascent of `wmmseObjective` under a single CCM step at any non-stationary phase
vector. -/
theorem wmmseObjective_lt_ccmStep (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) {W : WeightMatrices d}
    (hW : IsPosDefWeights W) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    {φ : Fin d.risElements → ℂ} (hφ : IsUnitModulusPhase φ)
    (hv : ccmRiemannianProj φ
      (ccmNegEucGrad (phaseQuadMatrix ch p F U W) (phaseLinearVec ch p F U W) φ) ≠ 0) :
    let Ξ := phaseQuadMatrix ch p F U W; let c := phaseLinearVec ch p F U W
    wmmseObjective ch p F φ U W < wmmseObjective ch p F (ccmStep Ξ c τ φ) U W := by
  intro Ξ c
  rw [wmmseObjective_eq_sub_phaseQuadObj ch p F φ U hW,
    wmmseObjective_eq_sub_phaseQuadObj ch p F (ccmStep Ξ c τ φ) U hW]
  linarith [phaseQuadObj_ccmStep_lt (phaseQuadMatrix_isHermitian ch p F U hW) c hτ₀ hτ₁ hφ hv]

/-- Antitonicity of `phaseWeightedMseSum` along the CCM iteration sequence. -/
theorem phaseWeightedMseSum_ccmIterates_antitone (ch : NetworkChannels d)
    (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    {φ₀ : Fin d.risElements → ℂ} (hφ₀ : IsUnitModulusPhase φ₀) :
    Antitone (fun t ↦ phaseWeightedMseSum ch p F
      (ccmIterates (phaseQuadMatrix ch p F U W) (phaseLinearVec ch p F U W) τ φ₀ t) U W) :=
  fun _ _ hij ↦ (phaseQuadObj_le_iff_phaseWeightedMseSum_le ch p F _ _ U hW).mp
    (phaseQuadObj_ccmIterates_antitone (phaseQuadMatrix_isHermitian ch p F U hW)
      (phaseLinearVec ch p F U W) hτ₀ hτ₁ hφ₀ hij)

/-- Monotone ascent of `wmmseObjective` along the CCM iteration sequence. -/
theorem wmmseObjective_ccmIterates_monotone (ch : NetworkChannels d)
    (p : NetworkNoiseAndSic d) (F : PrecoderMatrices d) (U : DecoderMatrices d)
    {W : WeightMatrices d} (hW : IsPosDefWeights W) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1)
    {φ₀ : Fin d.risElements → ℂ} (hφ₀ : IsUnitModulusPhase φ₀) :
    Monotone (fun t ↦ wmmseObjective ch p F
      (ccmIterates (phaseQuadMatrix ch p F U W) (phaseLinearVec ch p F U W) τ φ₀ t) U W) :=
  fun _ _ hij ↦ (phaseQuadObj_le_iff_wmmseObjective_ge ch p F _ _ U hW).mp
    (phaseQuadObj_ccmIterates_antitone (phaseQuadMatrix_isHermitian ch p F U hW)
      (phaseLinearVec ch p F U W) hτ₀ hτ₁ hφ₀ hij)

/-- Decrease of `phaseWeightedMseSum` under `ccmRun`. -/
theorem phaseWeightedMseSum_ccmRun_le (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) {W : WeightMatrices d}
    (hW : IsPosDefWeights W) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (tMax : ℕ) (ε : ℝ)
    {φ₀ : Fin d.risElements → ℂ} (hφ₀ : IsUnitModulusPhase φ₀) :
    let Ξ := phaseQuadMatrix ch p F U W; let c := phaseLinearVec ch p F U W
    phaseWeightedMseSum ch p F (ccmRun Ξ c τ tMax ε φ₀) U W ≤
      phaseWeightedMseSum ch p F φ₀ U W :=
  (phaseQuadObj_le_iff_phaseWeightedMseSum_le ch p F _ φ₀ U hW).mp
    (phaseQuadObj_ccmRun_le (phaseQuadMatrix_isHermitian ch p F U hW) _ hτ₀ hτ₁ tMax ε hφ₀)

/-- Ascent of `wmmseObjective` under `ccmRun`. -/
theorem wmmseObjective_le_ccmRun (ch : NetworkChannels d) (p : NetworkNoiseAndSic d)
    (F : PrecoderMatrices d) (U : DecoderMatrices d) {W : WeightMatrices d}
    (hW : IsPosDefWeights W) {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (tMax : ℕ) (ε : ℝ)
    {φ₀ : Fin d.risElements → ℂ} (hφ₀ : IsUnitModulusPhase φ₀) :
    let Ξ := phaseQuadMatrix ch p F U W; let c := phaseLinearVec ch p F U W
    wmmseObjective ch p F φ₀ U W ≤ wmmseObjective ch p F (ccmRun Ξ c τ tMax ε φ₀) U W :=
  (phaseQuadObj_le_iff_wmmseObjective_ge ch p F _ φ₀ U hW).mp
    (phaseQuadObj_ccmRun_le (phaseQuadMatrix_isHermitian ch p F U hW) _ hτ₀ hτ₁ tMax ε hφ₀)

end WmmseBridge

end Algorithm1

end Papers.arxiv_2305_01341
