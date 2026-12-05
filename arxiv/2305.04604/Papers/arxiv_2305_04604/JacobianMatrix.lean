module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Serra, Photios A. Stavrou, Marios
   Kountouris, "Computation of Rate-Distortion-Perception Function under f-Divergence Perception
   Constraints", arXiv:2305.04604 (v1), https://arxiv.org/abs/2305.04604. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2305_04604.Defs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Jacobian Matrix Structure and Spectral Bounds for $M(q^*)$

Section IV (Theorem 5, Lemmas 4–5, Remark 2) of Serra, Stavrou, and Kountouris, *"Computation of
Rate-Distortion-Perception Function under $f$-Divergence Perception Constraints"*
(`arXiv:2305.04604v1`), under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_04604

open Matrix BigOperators Filter
open scoped Topology

variable {X : Type*}

/-! ### Section 1: Update Operator, Matrices $M$ and $\Gamma$, and $D_f$ Derivatives -/

/-- The $f$-divergence first-derivative term $g(p, q, i) = f(p_i/q_i) - (p_i/q_i) f'(p_i/q_i)$. -/
def gTerm (p q : X → ℝ) (f df : ℝ → ℝ) (i : X) : ℝ :=
  f (p i / q i) - (p i / q i) * df (p i / q i)

@[simp, grind =] theorem gTerm_apply (p q : X → ℝ) (f df : ℝ → ℝ) (i : X) :
    gTerm p q f df i = f (p i / q i) - (p i / q i) * df (p i / q i) := by rfl

theorem perceptionGradTerm_eq_gTerm (f df : ℝ → ℝ) (p v : PMF X) (i : X) :
    perceptionGradTerm f df p v i =
      gTerm (fun x ↦ (p x).toReal) (fun x ↦ (v x).toReal) f df i := by
  rw [perceptionGradTerm_def]; rfl

/-- The Boltzmann factor $A[q](x, i, s) = \exp(-s_1 d(x, i) - s_2 g(p, q, i))$. -/
def boltzmannFactor (p q : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (x i : X) : ℝ :=
  Real.exp (-s₁ * d x i - s₂ * gTerm p q f df i)

@[simp, grind =] theorem boltzmannFactor_apply (p q : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ)
    (f df : ℝ → ℝ) (x i : X) :
    boltzmannFactor p q d s₁ s₂ f df x i = Real.exp (-s₁ * d x i - s₂ * gTerm p q f df i) := by
  rfl

theorem boltzmannFactor_pos (p q : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (x i : X) :
    0 < boltzmannFactor p q d s₁ s₂ f df x i := Real.exp_pos _

theorem boltzmannKernel_eq_boltzmannFactor (f df : ℝ → ℝ) (p v : PMF X) (d : X → X → ℝ)
    (s₁ s₂ : ℝ) (x i : X) : boltzmannKernel f df p v d s₁ s₂ x i =
      boltzmannFactor (fun y ↦ (p y).toReal) (fun y ↦ (v y).toReal) d s₁ s₂ f df x i := by
  rw [boltzmannKernel_def, perceptionGradTerm_eq_gTerm]; rfl

/-- Partition sum $Z(x) = \sum_k q(k) A[q_{\mathrm{next}}](x, k, s)$. -/
def denomZ [Fintype X] (p q qNext : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (x : X) :
    ℝ := ∑ k : X, q k * boltzmannFactor p qNext d s₁ s₂ f df x k

@[simp, grind =] theorem denomZ_apply [Fintype X] (p q qNext : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ)
    (f df : ℝ → ℝ) (x : X) : denomZ p q qNext d s₁ s₂ f df x =
      ∑ k : X, q k * boltzmannFactor p qNext d s₁ s₂ f df x k := by rfl

theorem denomZ_pos [Fintype X] [Nonempty X] (p q qNext : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ)
    (f df : ℝ → ℝ) (hq : ∀ k, 0 < q k) (x : X) : 0 < denomZ p q qNext d s₁ s₂ f df x :=
  Finset.sum_pos (fun k _ ↦ mul_pos (hq k) (boltzmannFactor_pos ..)) Finset.univ_nonempty

theorem partitionSum_eq_denomZ [Fintype X] (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ)
    (s₁ s₂ : ℝ) (x : X) : partitionSum f df p q v d s₁ s₂ x =
      denomZ (fun y ↦ (p y).toReal) (fun y ↦ (q y).toReal)
        (fun y ↦ (v y).toReal) d s₁ s₂ f df x := by
  rw [partitionSum_def]; simp_rw [boltzmannKernel_eq_boltzmannFactor]; rfl

/-- Scaling factor $c(i) = \sum_x p(x) A(x, i) / Z(x)$. -/
def cFactor [Fintype X] (p q qNext : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (i : X) :
    ℝ := ∑ x : X, p x * boltzmannFactor p qNext d s₁ s₂ f df x i / denomZ p q qNext d s₁ s₂ f df x

@[simp, grind =] theorem cFactor_apply [Fintype X] (p q qNext : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ)
    (f df : ℝ → ℝ) (i : X) : cFactor p q qNext d s₁ s₂ f df i =
      ∑ x : X, p x * boltzmannFactor p qNext d s₁ s₂ f df x i /
        denomZ p q qNext d s₁ s₂ f df x := by rfl

theorem scalingFactor_eq_cFactor [Fintype X] (f df : ℝ → ℝ) (p q v : PMF X) (d : X → X → ℝ)
    (s₁ s₂ : ℝ) (i : X) : scalingFactor f df p q v d s₁ s₂ i =
      cFactor (fun y ↦ (p y).toReal) (fun y ↦ (q y).toReal)
        (fun y ↦ (v y).toReal) d s₁ s₂ f df i := by
  rw [scalingFactor_def]; simp_rw [boltzmannKernel_eq_boltzmannFactor, partitionSum_eq_denomZ]; rfl

/-- Multiplicative update map $F(q, q_{\mathrm{next}})(i) = q(i) c(q, q_{\mathrm{next}}, i)$. -/
def updateMap [Fintype X] (p q qNext : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (i : X) :
    ℝ := q i * cFactor p q qNext d s₁ s₂ f df i

@[simp, grind =] theorem updateMap_apply [Fintype X] (p q qNext : X → ℝ) (d : X → X → ℝ)
    (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (i : X) :
    updateMap p q qNext d s₁ s₂ f df i = q i * cFactor p q qNext d s₁ s₂ f df i := by rfl

/-- Matrix $M(q^*)$ with entries $M_{i,j} = q^*(i) \sum_x p(x) A(x,i) A(x,j) / Z(x)^2$. -/
def matrixM [Fintype X] (p qStar : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) :
    Matrix X X ℝ := Matrix.of fun i j ↦ qStar i * ∑ x : X, p x *
  (boltzmannFactor p qStar d s₁ s₂ f df x i * boltzmannFactor p qStar d s₁ s₂ f df x j) /
  (denomZ p qStar qStar d s₁ s₂ f df x) ^ 2

@[simp, grind =] theorem matrixM_apply [Fintype X] (p qStar : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ)
    (f df : ℝ → ℝ) (i j : X) : matrixM p qStar d s₁ s₂ f df i j = qStar i * ∑ x : X, p x *
      (boltzmannFactor p qStar d s₁ s₂ f df x i * boltzmannFactor p qStar d s₁ s₂ f df x j) /
      (denomZ p qStar qStar d s₁ s₂ f df x) ^ 2 := by rfl

/-- Second partial derivative $(p_i^2 / q_i^3) f''(p_i / q_i)$ of $q_i f(p_i / q_i)$. -/
def fDivSecondPartial (f'' : ℝ → ℝ) (p q : X → ℝ) (i : X) : ℝ :=
  (p i) ^ 2 / (q i) ^ 3 * f'' (p i / q i)

@[simp, grind =] theorem fDivSecondPartial_apply (f'' : ℝ → ℝ) (p q : X → ℝ) (i : X) :
    fDivSecondPartial f'' p q i = (p i) ^ 2 / (q i) ^ 3 * f'' (p i / q i) := by rfl

theorem fDivSecondPartial_nonneg (f'' : ℝ → ℝ) (p q : X → ℝ) (i : X)
    (hq : 0 < q i) (hf'' : 0 ≤ f'' (p i / q i)) : 0 ≤ fDivSecondPartial f'' p q i :=
  mul_nonneg (div_nonneg (sq_nonneg (p i)) (pow_nonneg hq.le 3)) hf''

/-- Diagonal matrix $\Gamma(q^*) = s_2 \mathrm{diag}[q^*(i) \partial_{q(i)}^2 D_f(p \Vert q)]$. -/
def matrixGamma [DecidableEq X] (s₂ : ℝ) (secDeriv qStar : X → ℝ) : Matrix X X ℝ :=
  Matrix.diagonal (fun i ↦ s₂ * (qStar i * secDeriv i))

theorem matrixGamma_def [DecidableEq X] (s₂ : ℝ) (secDeriv qStar : X → ℝ) :
    matrixGamma s₂ secDeriv qStar = Matrix.diagonal (fun i ↦ s₂ * (qStar i * secDeriv i)) := by rfl

@[simp, grind =] theorem matrixGamma_apply_same [DecidableEq X] (s₂ : ℝ) (secDeriv qStar : X → ℝ)
    (i : X) : matrixGamma s₂ secDeriv qStar i i = s₂ * (qStar i * secDeriv i) := by
  simp [matrixGamma]

@[simp] theorem matrixGamma_mulVec [Fintype X] [DecidableEq X] (s₂ : ℝ) (secDeriv qStar v : X → ℝ)
    (i : X) : (matrixGamma s₂ secDeriv qStar).mulVec v i = s₂ * (qStar i * secDeriv i) * v i := by
  simp [matrixGamma, Matrix.mulVec_diagonal]

private theorem hasDerivAt_const_div (c : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ c / t) (-c / x ^ 2) x :=
  (show (0 * x - c * 1) / x ^ 2 = -c / x ^ 2 by ring) ▸
    HasDerivAt.div (hasDerivAt_const x c) (hasDerivAt_id' x) hx

/-- First partial derivative of $t \mapsto t f(p_i / t)$ at $t = q_i \ne 0$: equals $g(p, q, i)$. -/
theorem hasDerivAt_fDivTerm (p q : X → ℝ) (f df : ℝ → ℝ) (i : X) (hq : q i ≠ 0)
    (hf : HasDerivAt f (df (p i / q i)) (p i / q i)) :
    HasDerivAt (fun t : ℝ ↦ t * f (p i / t)) (gTerm p q f df i) (q i) :=
  (show 1 * f (p i / q i) + q i * (df (p i / q i) * (-p i / (q i) ^ 2)) = gTerm p q f df i by
    rw [gTerm_apply]; field_simp [hq]; ring) ▸
    (hasDerivAt_id' (q i)).mul (hf.comp (q i) (hasDerivAt_const_div (p i) hq))

/-- Second partial derivative of $t \mapsto t f(p_i / t)$ at $t = q_i \ne 0$:
$\partial_{q(i)} g(p, q, i) = (p_i^2 / q_i^3) f''(p_i / q_i)$. -/
theorem hasDerivAt_gTerm_coord (p q : X → ℝ) (f df d2f : ℝ → ℝ) (i : X) (hq : q i ≠ 0)
    (hf : HasDerivAt f (df (p i / q i)) (p i / q i))
    (hdf : HasDerivAt df (d2f (p i / q i)) (p i / q i)) :
    HasDerivAt (fun t : ℝ ↦ f (p i / t) - (p i / t) * df (p i / t))
      (fDivSecondPartial d2f p q i) (q i) := by
  have hdiv := hasDerivAt_const_div (p i) hq
  exact (show df (p i / q i) * (-p i / (q i) ^ 2) - ((-p i / (q i) ^ 2) * df (p i / q i) +
      (p i / q i) * (d2f (p i / q i) * (-p i / (q i) ^ 2))) = fDivSecondPartial d2f p q i by
    rw [fDivSecondPartial_apply]; field_simp [hq]; ring) ▸
    (hf.comp (q i) hdiv).sub (hdiv.mul (hdf.comp (q i) hdiv))

/-! ### Section 2: Theorem 5 — Functional Form of $J(q^*)$ and $J_a(q^*)$ -/

/-- Approximate Jacobian $J_a(q^*) = (I - M(q^*))(I - \Gamma(q^*))$. -/
def jacobianApprox [Fintype X] [DecidableEq X] (p qStar : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ)
    (f df : ℝ → ℝ) (secDeriv : X → ℝ) : Matrix X X ℝ :=
  (1 - matrixM p qStar d s₁ s₂ f df) * (1 - matrixGamma s₂ secDeriv qStar)

theorem jacobianApprox_def [Fintype X] [DecidableEq X] (p qStar : X → ℝ) (d : X → X → ℝ)
    (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (secDeriv : X → ℝ) :
    jacobianApprox p qStar d s₁ s₂ f df secDeriv =
      (1 - matrixM p qStar d s₁ s₂ f df) * (1 - matrixGamma s₂ secDeriv qStar) := by rfl

private theorem hasDerivAt_finset_sum [Fintype X] {F : ℝ → X → ℝ} {F' : X → ℝ} {t₀ : ℝ}
    (h : ∀ k : X, HasDerivAt (fun t ↦ F t k) (F' k) t₀) :
    HasDerivAt (fun t ↦ ∑ k : X, F t k) (∑ k : X, F' k) t₀ := by
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset X)) (fun k _ ↦ h k)
  rwa [show (∑ k : X, fun t ↦ F t k) = (fun t ↦ ∑ k : X, F t k) by ext t; simp] at hsum

/-- Directional derivative of `updateMap` along differentiable curves $(q(t), u(t))$ through
$(q^*, q^*)$ with $c(q^*, q^*, i) = 1$. -/
theorem hasDerivAt_updateMap_curves [Fintype X] [DecidableEq X] (p qStar : X → ℝ)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (secDeriv : X → ℝ)
    (qCurve uCurve : ℝ → X → ℝ) (dq du : X → ℝ) (t₀ : ℝ) (i : X)
    (hq0 : qCurve t₀ = qStar) (hu0 : uCurve t₀ = qStar)
    (hdq : ∀ k, HasDerivAt (fun t ↦ qCurve t k) (dq k) t₀)
    (hdu : ∀ k, HasDerivAt (fun t ↦ uCurve t k) (du k) t₀)
    (hg : ∀ k, HasDerivAt (fun r : ℝ ↦ f (p k / r) - (p k / r) * df (p k / r))
      (secDeriv k) (qStar k))
    (hZ : ∀ x, denomZ p qStar qStar d s₁ s₂ f df x ≠ 0)
    (hc : cFactor p qStar qStar d s₁ s₂ f df i = 1) :
    HasDerivAt (fun t : ℝ ↦ updateMap p (qCurve t) (uCurve t) d s₁ s₂ f df i)
      (((1 - matrixM p qStar d s₁ s₂ f df).mulVec
        (dq - (matrixGamma s₂ secDeriv qStar).mulVec du)) i) t₀ := by
  have hg_curve : ∀ k, HasDerivAt (fun t ↦ gTerm p (uCurve t) f df k) (secDeriv k * du k) t₀ := by
    intro k; have hk0 : uCurve t₀ k = qStar k := by rw [hu0]
    exact (show HasDerivAt (fun r : ℝ ↦ f (p k / r) - (p k / r) * df (p k / r))
      (secDeriv k) (uCurve t₀ k) from hk0.symm ▸ hg k).comp t₀ (hdu k)
  let A := boltzmannFactor p qStar d s₁ s₂ f df; let Z := denomZ p qStar qStar d s₁ s₂ f df
  let v : X → ℝ := fun k ↦ dq k - s₂ * (qStar k * secDeriv k) * du k
  have hA_curve : ∀ x k, HasDerivAt (fun t ↦ boltzmannFactor p (uCurve t) d s₁ s₂ f df x k)
      (-s₂ * (secDeriv k * du k) * A x k) t₀ := fun x k ↦
    (show Real.exp (-s₁ * d x k - s₂ * gTerm p (uCurve t₀) f df k) *
      (0 - s₂ * (secDeriv k * du k)) = -s₂ * (secDeriv k * du k) * A x k by
      rw [hu0]; change A x k * _ = _; ring) ▸
      ((hasDerivAt_const t₀ (-s₁ * d x k)).sub ((hg_curve k).const_mul s₂)).exp
  have hZ_curve : ∀ x, HasDerivAt (fun t ↦ denomZ p (qCurve t) (uCurve t) d s₁ s₂ f df x)
      (∑ k : X, v k * A x k) t₀ := fun x ↦ hasDerivAt_finset_sum fun k ↦
    (show dq k * boltzmannFactor p (uCurve t₀) d s₁ s₂ f df x k +
      qCurve t₀ k * (-s₂ * (secDeriv k * du k) * A x k) = v k * A x k by
      rw [hq0, hu0]; change dq k * A x k + qStar k * _ = _; ring) ▸ (hdq k).mul (hA_curve x k)
  have hquot : ∀ x : X, HasDerivAt (fun t ↦ p x * boltzmannFactor p (uCurve t) d s₁ s₂ f df x i /
      denomZ p (qCurve t) (uCurve t) d s₁ s₂ f df x)
      (-s₂ * secDeriv i * du i * (p x * A x i / Z x) -
        ∑ k : X, v k * (p x * (A x i * A x k) / (Z x) ^ 2)) t₀ := fun x ↦ by
    have hdiv := HasDerivAt.div ((hA_curve x i).const_mul (p x)) (hZ_curve x)
      (by simpa [hq0, hu0] using hZ x)
    convert hdiv using 1; rw [hq0, hu0]; have hZx : Z x ≠ 0 := hZ x
    have hpull : ∑ k : X, v k * (p x * (A x i * A x k) / (Z x) ^ 2) =
        (p x * A x i) * (∑ k : X, v k * A x k) / (Z x) ^ 2 := by
      rw [show (p x * A x i) * (∑ k : X, v k * A x k) / (Z x) ^ 2 =
        ((p x * A x i) / (Z x) ^ 2) * ∑ k : X, v k * A x k by ring, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hpull]; change _ = (p x * (-s₂ * (secDeriv i * du i) * A x i) * Z x -
      p x * A x i * ∑ k, v k * A x k) / Z x ^ 2; field_simp [hZx]
  have hc_curve : HasDerivAt (fun t ↦ cFactor p (qCurve t) (uCurve t) d s₁ s₂ f df i)
      (-s₂ * secDeriv i * du i -
        ∑ k : X, v k * ∑ x : X, p x * (A x i * A x k) / (Z x) ^ 2) t₀ := by
    have hsum : HasDerivAt (fun t ↦ cFactor p (qCurve t) (uCurve t) d s₁ s₂ f df i) _ t₀ :=
      hasDerivAt_finset_sum hquot
    convert hsum using 1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm,
      show (∑ x : X, p x * A x i / Z x) = 1 from hc, mul_one]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
  have hupd : HasDerivAt (fun t ↦ updateMap p (qCurve t) (uCurve t) d s₁ s₂ f df i) _ t₀ :=
    (hdq i).mul hc_curve
  convert hupd using 1
  rw [hq0, hu0, hc, show dq - (matrixGamma s₂ secDeriv qStar).mulVec du = v by ext k; simp [v],
    Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
  simp only [Matrix.mulVec, dotProduct]
  have hM : ∑ k : X, matrixM p qStar d s₁ s₂ f df i k * v k =
      qStar i * ∑ k : X, v k * ∑ x : X, p x * (A x i * A x k) / (Z x) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    change (qStar i * ∑ x : X, p x * (A x i * A x k) / (Z x) ^ 2) * v k = _; ring
  rw [hM]; dsimp [v]; ring

private theorem hasDerivAt_updateMap_coord [Fintype X] [DecidableEq X] (p qStar : X → ℝ)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (secDeriv : X → ℝ)
    (S : (X → ℝ) → (X → ℝ)) (J : Matrix X X ℝ) (i j : X) (hS_fix : S qStar = qStar)
    (hJ : ∀ k, HasDerivAt (fun t : ℝ ↦ S (Function.update qStar j t) k) (J k j) (qStar j))
    (hg : ∀ k, HasDerivAt (fun r : ℝ ↦ f (p k / r) -
      (p k / r) * df (p k / r)) (secDeriv k) (qStar k))
    (hZ : ∀ x, denomZ p qStar qStar d s₁ s₂ f df x ≠ 0)
    (hc : cFactor p qStar qStar d s₁ s₂ f df i = 1) :
    HasDerivAt (fun t : ℝ ↦ updateMap p (Function.update qStar j t)
        (S (Function.update qStar j t)) d s₁ s₂ f df i)
      (((1 - matrixM p qStar d s₁ s₂ f df) * (1 - matrixGamma s₂ secDeriv qStar * J)) i j)
      (qStar j) := by
  have hcoord : ∀ k, HasDerivAt (fun t : ℝ ↦ Function.update qStar j t k)
      ((1 : Matrix X X ℝ) k j) (qStar j) := fun k ↦ by
    by_cases h : k = j
    · subst h; simpa [Function.update_self, Matrix.one_apply_eq] using hasDerivAt_id' (qStar k)
    · simpa [Function.update_of_ne h,
      Matrix.one_apply_ne h] using hasDerivAt_const (qStar j) (qStar k)
  have h := hasDerivAt_updateMap_curves p qStar d s₁ s₂ f df secDeriv
    (fun t ↦ Function.update qStar j t) (fun t ↦ S (Function.update qStar j t))
    (fun k ↦ (1 : Matrix X X ℝ) k j) (fun k ↦ J k j) (qStar j) i
    (Function.update_eq_self j qStar) (by rw [Function.update_eq_self, hS_fix]) hcoord hJ hg hZ hc
  have hcol : (fun k ↦ (1 : Matrix X X ℝ) k j) -
      (matrixGamma s₂ secDeriv qStar).mulVec (fun k ↦ J k j) =
      fun k ↦ (1 - matrixGamma s₂ secDeriv qStar * J) k j := by
    ext k; simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]
  convert h using 1; rw [hcol]; simp [Matrix.mulVec, Matrix.mul_apply, dotProduct]

/-- Theorem 5: $J(q^*) = (I - M(q^*))(I - \Gamma(q^*) J(q^*))$ for $S[q] = F(q, S[q])$ holding
locally near $q^*$. -/
theorem jacobian_fixedPoint_eq [Fintype X] [DecidableEq X] (p qStar : X → ℝ)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (secDeriv : X → ℝ)
    (S : (X → ℝ) → (X → ℝ)) (J : Matrix X X ℝ)
    (hS_fix : S qStar = qStar)
    (hS_eq : ∀ᶠ q in 𝓝 qStar, ∀ i, S q i = updateMap p q (S q) d s₁ s₂ f df i)
    (hJ : ∀ i j, HasDerivAt (fun t : ℝ ↦ S (Function.update qStar j t) i) (J i j) (qStar j))
    (hg : ∀ k, HasDerivAt (fun r : ℝ ↦ f (p k / r) -
      (p k / r) * df (p k / r)) (secDeriv k) (qStar k))
    (hZ : ∀ x, denomZ p qStar qStar d s₁ s₂ f df x ≠ 0)
    (hc : ∀ i, cFactor p qStar qStar d s₁ s₂ f df i = 1) :
    J = (1 - matrixM p qStar d s₁ s₂ f df) * (1 - matrixGamma s₂ secDeriv qStar * J) := by
  ext i j
  have h2 := hasDerivAt_updateMap_coord p qStar d s₁ s₂ f df secDeriv S J i j hS_fix
    (fun k ↦ hJ k j) hg hZ (hc i)
  have hupd_cont : Continuous (fun t : ℝ ↦ Function.update qStar j t) := by
    refine continuous_pi fun k ↦ ?_
    by_cases h : k = j
    · subst h; simpa [Function.update_self] using continuous_id'
    · simpa [Function.update_of_ne h] using continuous_const
  have hupd_tend : Tendsto (fun t : ℝ ↦ Function.update qStar j t) (𝓝 (qStar j)) (𝓝 qStar) := by
    simpa [Function.update_eq_self] using hupd_cont.tendsto (qStar j)
  have hev : (fun t : ℝ ↦ S (Function.update qStar j t) i) =ᶠ[𝓝 (qStar j)]
      (fun t : ℝ ↦ updateMap p (Function.update qStar j t)
        (S (Function.update qStar j t)) d s₁ s₂ f df i) :=
    Filter.Eventually.mono (hupd_tend.eventually hS_eq) fun _ h ↦ h i
  exact (hJ i j).unique (h2.congr_of_eventuallyEq hev)

/-- Canonical `PMF`-typed Theorem 5 with `secDeriv := fDivSecondPartial d2f`. -/
theorem jacobian_fixedPoint_eq_pmf [Fintype X] [DecidableEq X] (p qStar : PMF X)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df d2f : ℝ → ℝ) (hq : IsStrictlyPositive qStar)
    (hf : ∀ k, HasDerivAt f (df ((p k).toReal / (qStar k).toReal))
      ((p k).toReal / (qStar k).toReal))
    (hdf : ∀ k, HasDerivAt df (d2f ((p k).toReal / (qStar k).toReal))
      ((p k).toReal / (qStar k).toReal))
    (S : (X → ℝ) → (X → ℝ)) (J : Matrix X X ℝ)
    (hS_fix : S (fun k ↦ (qStar k).toReal) = fun k ↦ (qStar k).toReal)
    (hS_eq : ∀ᶠ q in 𝓝 (fun k ↦ (qStar k).toReal),
      ∀ i, S q i = updateMap (fun x ↦ (p x).toReal) q (S q) d s₁ s₂ f df i)
    (hJ : ∀ i j, HasDerivAt
      (fun t : ℝ ↦ S (Function.update (fun k ↦ (qStar k).toReal) j t) i) (J i j) (qStar j).toReal)
    (hc : ∀ i, scalingFactor f df p qStar qStar d s₁ s₂ i = 1) :
    J = (1 - matrixM (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal) d s₁ s₂ f df) *
      (1 - matrixGamma s₂
        (fDivSecondPartial d2f (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal))
        (fun i ↦ (qStar i).toReal) * J) :=
  jacobian_fixedPoint_eq (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal) d s₁ s₂ f df
    (fDivSecondPartial d2f (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal)) S J hS_fix hS_eq hJ
    (fun k ↦ hasDerivAt_gTerm_coord (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal)
      f df d2f k (hq.toReal_ne_zero k) (hf k) (hdf k))
    (fun x ↦ by
      rw [← partitionSum_eq_denomZ]; exact partitionSum_ne_zero f df p qStar qStar d s₁ s₂ x)
    (fun i ↦ by rw [← scalingFactor_eq_cFactor]; exact hc i)

/-- Linear system form: $J = (I - M)(I - \Gamma J) \iff (I + (I - M)\Gamma) J = I - M$. -/
theorem jacobian_fixedPoint_linear_eq [Fintype X] [DecidableEq X] (M Γ J : Matrix X X ℝ) :
    J = (1 - M) * (1 - Γ * J) ↔ (1 + (1 - M) * Γ) * J = 1 - M := by
  constructor <;> intro h
  · calc (1 + (1 - M) * Γ) * J = J + (1 - M) * (Γ * J) := by rw [add_mul, one_mul, Matrix.mul_assoc]
      _ = (1 - M) * (1 - Γ * J) + (1 - M) * (Γ * J) := by nth_rw 1 [h]
      _ = 1 - M := by rw [← mul_add, sub_add_cancel, mul_one]
  · calc J = (1 + (1 - M) * Γ) * J - (1 - M) * (Γ * J) := by
          rw [add_mul, one_mul, Matrix.mul_assoc, add_sub_cancel_right]
      _ = (1 - M) * (1 - Γ * J) := by rw [h, mul_sub, mul_one]

/-- Jacobian of the approximate update $q \mapsto F(q, q)$ at $q^*$ equals $J_a(q^*)$. -/
theorem jacobianApprox_partial_eq [Fintype X] [DecidableEq X] (p qStar : X → ℝ)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (secDeriv : X → ℝ) (Ja : Matrix X X ℝ)
    (hJa : ∀ i j, HasDerivAt (fun t : ℝ ↦ updateMap p (Function.update qStar j t)
        (Function.update qStar j t) d s₁ s₂ f df i) (Ja i j) (qStar j))
    (hg : ∀ k, HasDerivAt (fun r : ℝ ↦ f (p k / r) -
      (p k / r) * df (p k / r)) (secDeriv k) (qStar k))
    (hZ : ∀ x, denomZ p qStar qStar d s₁ s₂ f df x ≠ 0)
    (hc : ∀ i, cFactor p qStar qStar d s₁ s₂ f df i = 1) :
    Ja = jacobianApprox p qStar d s₁ s₂ f df secDeriv := by
  ext i j
  have hcoord : ∀ k, HasDerivAt (fun t : ℝ ↦ Function.update qStar j t k)
      ((1 : Matrix X X ℝ) k j) (qStar j) := fun k ↦ by
    by_cases h : k = j
    · subst h; simpa [Function.update_self, Matrix.one_apply_eq] using hasDerivAt_id' (qStar k)
    · simpa [Function.update_of_ne h,
      Matrix.one_apply_ne h] using hasDerivAt_const (qStar j) (qStar k)
  exact (hJa i j).unique (by
    simpa [jacobianApprox] using
      hasDerivAt_updateMap_coord p qStar d s₁ s₂ f df secDeriv id 1 i j rfl hcoord hg hZ (hc i))

/-- Canonical `PMF`-typed version of `jacobianApprox_partial_eq` with `fDivSecondPartial d2f`. -/
theorem jacobianApprox_partial_eq_pmf [Fintype X] [DecidableEq X] (p qStar : PMF X)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df d2f : ℝ → ℝ) (Ja : Matrix X X ℝ)
    (hq : IsStrictlyPositive qStar)
    (hf : ∀ k, HasDerivAt f (df ((p k).toReal / (qStar k).toReal))
      ((p k).toReal / (qStar k).toReal))
    (hdf : ∀ k, HasDerivAt df (d2f ((p k).toReal / (qStar k).toReal))
      ((p k).toReal / (qStar k).toReal))
    (hJa : ∀ i j, HasDerivAt (fun t : ℝ ↦ updateMap (fun x ↦ (p x).toReal)
        (Function.update (fun k ↦ (qStar k).toReal) j t)
        (Function.update (fun k ↦ (qStar k).toReal) j t) d s₁ s₂ f df i) (Ja i j) (qStar j).toReal)
    (hc : ∀ i, scalingFactor f df p qStar qStar d s₁ s₂ i = 1) :
    Ja = jacobianApprox (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal) d s₁ s₂ f df
      (fDivSecondPartial d2f (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal)) :=
  jacobianApprox_partial_eq (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal) d s₁ s₂ f df
    (fDivSecondPartial d2f (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal)) Ja hJa
    (fun k ↦ hasDerivAt_gTerm_coord (fun x ↦ (p x).toReal) (fun i ↦ (qStar i).toReal)
      f df d2f k (hq.toReal_ne_zero k) (hf k) (hdf k))
    (fun x ↦ by
      rw [← partitionSum_eq_denomZ]; exact partitionSum_ne_zero f df p qStar qStar d s₁ s₂ x)
    (fun i ↦ by rw [← scalingFactor_eq_cFactor]; exact hc i)

/-! ### Section 3: Lemmas 4–5 & Remark 2 — Spectral Bounds for $M(q^*)$ over $\mathbb{R},
  \mathbb{C}$ -/

/-- Symmetrized matrix $S_M = D_q^{-1/2} M(q^*) D_q^{1/2}$. -/
def symMatrixM [Fintype X] (p qStar : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) :
    Matrix X X ℝ := Matrix.of fun i j ↦ Real.sqrt (qStar i) * Real.sqrt (qStar j) * ∑ x : X, p x *
  (boltzmannFactor p qStar d s₁ s₂ f df x i * boltzmannFactor p qStar d s₁ s₂ f df x j) /
  (denomZ p qStar qStar d s₁ s₂ f df x) ^ 2

@[simp, grind =] theorem symMatrixM_apply [Fintype X] (p qStar : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ)
    (f df : ℝ → ℝ) (i j : X) : symMatrixM p qStar d s₁ s₂ f df i j =
      Real.sqrt (qStar i) * Real.sqrt (qStar j) * ∑ x : X, p x *
        (boltzmannFactor p qStar d s₁ s₂ f df x i * boltzmannFactor p qStar d s₁ s₂ f df x j) /
        (denomZ p qStar qStar d s₁ s₂ f df x) ^ 2 := by rfl

theorem symMatrixM_transpose [Fintype X] (p qStar : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ)
    (f df : ℝ → ℝ) : (symMatrixM p qStar d s₁ s₂ f df)ᵀ = symMatrixM p qStar d s₁ s₂ f df := by
  ext i j; simp only [Matrix.transpose_apply, symMatrixM_apply]
  rw [Finset.sum_congr rfl fun x _ ↦ show p x * (boltzmannFactor p qStar d s₁ s₂ f df x j *
      boltzmannFactor p qStar d s₁ s₂ f df x i) / (denomZ p qStar qStar d s₁ s₂ f df x) ^ 2 =
      p x * (boltzmannFactor p qStar d s₁ s₂ f df x i *
      boltzmannFactor p qStar d s₁ s₂ f df x j) / (denomZ p qStar qStar d s₁ s₂ f df x) ^ 2 by ring]
  ring

/-- Exponential distortion matrix $D = [e^{-s_1 d(i, j)}]$. -/
def distMatrix (d : X → X → ℝ) (s₁ : ℝ) : Matrix X X ℝ := Matrix.of fun i j ↦ Real.exp (-s₁ * d i j)

@[simp, grind =] theorem distMatrix_apply (d : X → X → ℝ) (s₁ : ℝ) (i j : X) :
    distMatrix d s₁ i j = Real.exp (-s₁ * d i j) := by rfl

/-- Similarity action $M (D_q^{1/2} w) = D_q^{1/2} (S_M w)$. -/
theorem matrixM_mulVec_scale [Fintype X] (p qStar : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ)
    (f df : ℝ → ℝ) (hq : ∀ i, 0 ≤ qStar i) (w : X → ℝ) (i : X) :
    (matrixM p qStar d s₁ s₂ f df).mulVec (fun j ↦ Real.sqrt (qStar j) * w j) i =
      Real.sqrt (qStar i) * (symMatrixM p qStar d s₁ s₂ f df).mulVec w i := by
  rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [matrixM_apply, symMatrixM_apply]; nth_rw 1 [← Real.mul_self_sqrt (hq i)]; ring

private def symLinearForm [Fintype X] (p qStar : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ)
    (f df : ℝ → ℝ) (x : X) (u : X → ℝ) : ℝ :=
  ∑ i : X, Real.sqrt (qStar i) * boltzmannFactor p qStar d s₁ s₂ f df x i * u i

private theorem dotProduct_symMatrixM_mulVec [Fintype X] (p qStar : X → ℝ) (d : X → X → ℝ)
    (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (u v : X → ℝ) :
    dotProduct u ((symMatrixM p qStar d s₁ s₂ f df).mulVec v) =
      ∑ x : X, (p x / (denomZ p qStar qStar d s₁ s₂ f df x) ^ 2) *
        (symLinearForm p qStar d s₁ s₂ f df x u * symLinearForm p qStar d s₁ s₂ f df x v) := by
  calc dotProduct u ((symMatrixM p qStar d s₁ s₂ f df).mulVec v)
      = ∑ i : X, ∑ j : X, ∑ x : X, (p x / (denomZ p qStar qStar d s₁ s₂ f df x) ^ 2) *
          ((Real.sqrt (qStar i) * boltzmannFactor p qStar d s₁ s₂ f df x i * u i) *
            (Real.sqrt (qStar j) * boltzmannFactor p qStar d s₁ s₂ f df x j * v j)) := by
        simp only [dotProduct, Matrix.mulVec, symMatrixM_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
          Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ x : X, ∑ i : X, ∑ j : X, (p x / (denomZ p qStar qStar d s₁ s₂ f df x) ^ 2) *
          ((Real.sqrt (qStar i) * boltzmannFactor p qStar d s₁ s₂ f df x i * u i) *
            (Real.sqrt (qStar j) * boltzmannFactor p qStar d s₁ s₂ f df x j * v j)) :=
        (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun x _ ↦ by
        unfold symLinearForm; rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]

/-- A nonzero real vector on a finite index set has strictly positive Euclidean norm squared. -/
theorem dotProduct_self_pos [Fintype X] {u : X → ℝ} (hu : u ≠ 0) : 0 < dotProduct u u := by
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)) (Ne.symm fun h0 ↦ hu ?_)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (u i)).mp h0
  ext i; exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

/-- Positive definiteness of $S_M = D_q^{-1/2} M(q^*) D_q^{1/2}$ when $D$ has trivial kernel. -/
theorem symMatrixM_posDef [Fintype X] [Nonempty X] (p qStar : X → ℝ) (d : X → X → ℝ)
    (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ i, 0 < qStar i)
    (hD : ∀ u, (distMatrix d s₁).mulVec u = 0 → u = 0) {w : X → ℝ} (hw : w ≠ 0) :
    0 < dotProduct w ((symMatrixM p qStar d s₁ s₂ f df).mulVec w) := by
  rw [dotProduct_symMatrixM_mulVec]
  have hterm : ∀ x ∈ (Finset.univ : Finset X), 0 ≤ p x / (denomZ p qStar qStar d s₁ s₂ f df x) ^ 2 *
      (symLinearForm p qStar d s₁ s₂ f df x w * symLinearForm p qStar d s₁ s₂ f df x w) :=
    fun x _ ↦ mul_nonneg (div_nonneg (hp x).le (sq_nonneg _)) (mul_self_nonneg _)
  refine lt_of_le_of_ne (Finset.sum_nonneg hterm) (Ne.symm fun hzero ↦ hw ?_)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp hzero
  have hsc := hD (fun i ↦ Real.exp (-s₂ * gTerm p qStar f df i) * Real.sqrt (qStar i) * w i) (by
    ext x; have hpos := div_pos (hp x) (sq_pos_of_pos (denomZ_pos p qStar qStar d s₁ s₂ f df hq x))
    have hLx := mul_self_eq_zero.mp
      ((mul_eq_zero.mp (hall x (Finset.mem_univ x))).resolve_left hpos.ne')
    have hEq : symLinearForm p qStar d s₁ s₂ f df x w = (distMatrix d s₁).mulVec
        (fun i ↦ Real.exp (-s₂ * gTerm p qStar f df i) * Real.sqrt (qStar i) * w i) x := by
      unfold symLinearForm; simp only [Matrix.mulVec, dotProduct, distMatrix_apply,
        boltzmannFactor_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show -s₁ * d x i - s₂ * gTerm p qStar f df i =
        (-s₁ * d x i) + (-s₂ * gTerm p qStar f df i) by ring, Real.exp_add]; ring
    rwa [hEq] at hLx)
  ext i; exact (mul_eq_zero.mp (congrFun hsc i)).resolve_left
    (mul_ne_zero (Real.exp_pos _).ne' (Real.sqrt_pos.mpr (hq i)).ne')

/-- An invertible real matrix (`IsUnit A.det`) has trivial kernel. -/
theorem mulVec_eq_zero_of_isUnit_det [Fintype X] [DecidableEq X]
    {A : Matrix X X ℝ} (hA : IsUnit A.det) {u : X → ℝ} (hu : A.mulVec u = 0) : u = 0 := by
  have hadj : (A.adjugate * A).mulVec u = 0 := by
    rw [← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
  ext i; exact (mul_eq_zero.mp (congrFun hadj i)).resolve_left hA.ne_zero

/-- Lemma 4 (real): when $D = [e^{-s_1 d(i,j)}]$ has full rank (`IsUnit D.det`), every real
eigenvalue $\lambda$ of $M(q^*)$ satisfies $\lambda > 0$. -/
theorem matrixM_eigenvalue_pos [Fintype X] [DecidableEq X] [Nonempty X] (p qStar : X → ℝ)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (hp : ∀ x, 0 < p x) (hq : ∀ i, 0 < qStar i)
    (hD : IsUnit (distMatrix d s₁).det)
    {μ : ℝ} (hμ : ∃ v ≠ 0, (matrixM p qStar d s₁ s₂ f df).mulVec v = μ • v) : 0 < μ := by
  obtain ⟨v, hv_ne, hv_eq⟩ := hμ
  let w : X → ℝ := fun i ↦ v i / Real.sqrt (qStar i)
  have hw_ne : w ≠ 0 := fun hw ↦ hv_ne (funext fun i ↦
    (div_eq_zero_iff.mp (congrFun hw i)).resolve_right (Real.sqrt_pos.mpr (hq i)).ne')
  have hSw : (symMatrixM p qStar d s₁ s₂ f df).mulVec w = μ • w := by
    ext i; have hne := (Real.sqrt_pos.mpr (hq i)).ne'; apply mul_left_cancel₀ hne
    have hm := matrixM_mulVec_scale p qStar d s₁ s₂ f df (fun k ↦ (hq k).le) w i
    rw [show (fun j ↦ Real.sqrt (qStar j) * w j) = v from
      funext fun j ↦ mul_div_cancel₀ (v j) (Real.sqrt_pos.mpr (hq j)).ne', hv_eq] at hm
    rw [← hm, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; dsimp [w]; field_simp [hne]
  have hpos := symMatrixM_posDef p qStar d s₁ s₂ f df hp hq
    (fun _ hu ↦ mulVec_eq_zero_of_isUnit_det hD hu) hw_ne
  rw [hSw, dotProduct_smul, smul_eq_mul] at hpos
  exact pos_of_mul_pos_left hpos (dotProduct_self_pos hw_ne).le

/-- Remark 2: For any $s_1 > 0$, the Hamming distortion matrix $D = [e^{-s_1 d_H(i,j)}]$ is
invertible (`IsUnit D.det`) on any finite alphabet $X$. -/
theorem hammingDistortion_distMatrix_isUnit_det [Fintype X] [DecidableEq X] {s₁ : ℝ}
    (hs₁ : 0 < s₁) : IsUnit (distMatrix (hammingDistortion : X → X → ℝ) s₁).det := by
  let α : ℝ := Real.exp (-s₁); let N : ℝ := (Fintype.card X : ℝ)
  have hα_lt : α < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα_lt).ne'
  have hdenom : 1 - α + N * α ≠ 0 :=
    (add_pos_of_pos_of_nonneg (sub_pos.mpr hα_lt)
      (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)).ne'
  let a : ℝ := 1 / (1 - α); let b : ℝ := -α / ((1 - α) * (1 - α + N * α))
  let B : Matrix X X ℝ := Matrix.of fun i j ↦ (if i = j then a else 0) + b
  have hmul : distMatrix (hammingDistortion : X → X → ℝ) s₁ * B = 1 := by
    ext i j; rw [Matrix.mul_apply]
    simp_rw [show ∀ k : X, distMatrix hammingDistortion s₁ i k * B k j =
      (if i = k then 1 - α else 0) * (if k = j then a else 0) + (if i = k then (1 - α) * b else 0) +
      (if k = j then α * a else 0) + α * b from fun k ↦ by
        simp only [distMatrix_apply, hammingDistortion_apply, B, Matrix.of_apply]
        split_ifs <;> simp [α] <;> ring, Finset.sum_add_distrib]
    rw [show (∑ k : X, (if i = k then 1 - α else 0) * (if k = j then a else 0)) =
        if i = j then (1 - α) * a else 0 by simp [ite_mul, mul_ite],
      show (∑ k : X, if i = k then (1 - α) * b else 0) = (1 - α) * b by simp,
      show (∑ k : X, if k = j then α * a else 0) = α * a by simp,
      show (∑ _k : X, α * b) = N * α * b by simp [N, mul_assoc]]
    have hb : (1 - α) * b + α * a + N * α * b = 0 := by
      apply mul_right_cancel₀ (mul_ne_zero h1α hdenom)
      calc ((1 - α) * b + α * a + N * α * b) * ((1 - α) * (1 - α + N * α))
          = (1 - α + N * α) * (b * ((1 - α) * (1 - α + N * α))) +
            α * (a * (1 - α)) * (1 - α + N * α) := by ring
        _ = 0 * ((1 - α) * (1 - α + N * α)) := by
          rw [div_mul_cancel₀ (-α) (mul_ne_zero h1α hdenom), div_mul_cancel₀ 1 h1α]; ring
    rw [show (if i = j then (1 - α) * a else 0) + (1 - α) * b + α * a + N * α * b =
      (if i = j then (1 - α) * a else 0) + ((1 - α) * b + α * a + N * α * b) by ring,
      mul_one_div_cancel h1α, hb, add_zero, Matrix.one_apply]
  exact isUnit_iff_exists_inv.mpr ⟨B.det, by rw [← Matrix.det_mul, hmul, Matrix.det_one]⟩

/-- Remark 2 + Lemma 4: for Hamming distortion $d_H$ and $s_1 > 0$, every real eigenvalue of
$M(q^*)$ is strictly positive. -/
theorem hammingDistortion_matrixM_eigenvalue_pos [Fintype X] [DecidableEq X] [Nonempty X]
    (p qStar : X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (hs₁ : 0 < s₁) (hp : ∀ x, 0 < p x)
    (hq : ∀ i, 0 < qStar i)
    {μ : ℝ} (hμ : ∃ v ≠ 0, (matrixM p qStar hammingDistortion s₁ s₂ f df).mulVec v = μ • v) :
    0 < μ :=
  matrixM_eigenvalue_pos p qStar hammingDistortion s₁ s₂ f df hp hq
    (hammingDistortion_distMatrix_isUnit_det hs₁) hμ

/-- Lemma 5 (real): at a fixed point (or $c \le 1$), every real eigenvalue $\lambda$ of $M(q^*)$
satisfies $\lambda \le 1$. -/
theorem matrixM_eigenvalue_le_one [Fintype X] (p qStar : X → ℝ) (d : X → X → ℝ)
    (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ i, 0 ≤ qStar i)
    (hZ : ∀ x, denomZ p qStar qStar d s₁ s₂ f df x ≠ 0)
    (hc : ∀ j, cFactor p qStar qStar d s₁ s₂ f df j ≤ 1)
    {μ : ℝ} (hμ : ∃ v ≠ 0, (matrixM p qStar d s₁ s₂ f df).mulVec v = μ • v) : μ ≤ 1 := by
  obtain ⟨v, hv_ne, hv_eq⟩ := hμ
  have hM_nn : ∀ i j, 0 ≤ matrixM p qStar d s₁ s₂ f df i j := fun i j ↦
    mul_nonneg (hq i) (Finset.sum_nonneg fun x _ ↦
      div_nonneg (mul_nonneg (hp x) (mul_nonneg (boltzmannFactor_pos ..).le
        (boltzmannFactor_pos ..).le)) (sq_nonneg _))
  have hcol : ∀ j, ∑ i : X, matrixM p qStar d s₁ s₂ f df i j =
      cFactor p qStar qStar d s₁ s₂ f df j := fun j ↦ by
    let A := boltzmannFactor p qStar d s₁ s₂ f df; let Z := denomZ p qStar qStar d s₁ s₂ f df
    calc ∑ i : X, matrixM p qStar d s₁ s₂ f df i j
        = ∑ x : X, ∑ i : X, qStar i * (p x * (A x i * A x j) / (Z x) ^ 2) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [matrixM_apply,
            Finset.mul_sum]
      _ = ∑ x : X, p x * A x j / Z x := Finset.sum_congr rfl fun x _ ↦ by
          have h1 : ∑ i : X, qStar i * (p x * (A x i * A x j) / (Z x) ^ 2) =
              ((p x * A x j) / (Z x) ^ 2) * ∑ i : X, qStar i * A x i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          rw [h1]; change (p x * A x j) / (Z x) ^ 2 * Z x = _; have hZx : Z x ≠ 0 := hZ x
          field_simp [hZx]
      _ = cFactor p qStar qStar d s₁ s₂ f df j := rfl
  have hsum_pos : 0 < ∑ i : X, |v i| := by
    refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ abs_nonneg (v i)) (Ne.symm fun h0 ↦ hv_ne ?_)
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (v i)).mp h0
    ext i; exact abs_eq_zero.mp (hall i (Finset.mem_univ i))
  have hbound : |μ| * (∑ i : X, |v i|) ≤ 1 * (∑ j : X, |v j|) := calc
    |μ| * (∑ i : X, |v i|) = ∑ i : X, |((matrixM p qStar d s₁ s₂ f df).mulVec v) i| := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← abs_mul, hv_eq]; rfl
    _ ≤ ∑ i : X, ∑ j : X, matrixM p qStar d s₁ s₂ f df i j * |v j| := Finset.sum_le_sum fun i _ ↦
        (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ by
          rw [abs_mul, abs_of_nonneg (hM_nn i j)])
    _ = ∑ j : X, (∑ i : X, matrixM p qStar d s₁ s₂ f df i j) * |v j| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ j : X, 1 * |v j| := Finset.sum_le_sum fun j _ ↦ by
        rw [hcol j]; exact mul_le_mul_of_nonneg_right (hc j) (abs_nonneg (v j))
    _ = 1 * (∑ j : X, |v j|) := (Finset.mul_sum _ _ _).symm
  exact (le_abs_self μ).trans (le_of_mul_le_mul_right hbound hsum_pos)

private theorem weighted_cs [Fintype X] (w a b : X → ℝ) (hw : ∀ i, 0 ≤ w i) :
    (∑ i : X, w i * a i * b i) ^ 2 ≤
      (∑ i : X, w i * (a i) ^ 2) * (∑ i : X, w i * (b i) ^ 2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset X)
    (fun i ↦ Real.sqrt (w i) * a i) (fun i ↦ Real.sqrt (w i) * b i)
  have h1 : ∀ i, Real.sqrt (w i) * a i * (Real.sqrt (w i) * b i) = w i * a i * b i := fun i ↦ by
    calc Real.sqrt (w i) * a i * (Real.sqrt (w i) * b i)
        = (Real.sqrt (w i) * Real.sqrt (w i)) * a i * b i := by ring
      _ = w i * a i * b i := by rw [Real.mul_self_sqrt (hw i)]
  simpa only [h1, fun i ↦ show (Real.sqrt (w i) * a i) ^ 2 = w i * (a i) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (hw i)],
    fun i ↦ show (Real.sqrt (w i) * b i) ^ 2 = w i * (b i) ^ 2 by
      rw [mul_pow, Real.sq_sqrt (hw i)]] using h

/-- Quadratic form dominance $\|(I - S_M) z\|_2^2 \le \langle z, (I - S_M) z \rangle$ when
$c \le 1$. -/
theorem one_sub_symMatrixM_norm_sq_le_quadForm [Fintype X] [DecidableEq X] (p qStar : X → ℝ)
    (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (hp : ∀ x, 0 ≤ p x) (hq : ∀ i, 0 ≤ qStar i)
    (hZ : ∀ x, 0 < denomZ p qStar qStar d s₁ s₂ f df x)
    (hc : ∀ i, cFactor p qStar qStar d s₁ s₂ f df i ≤ 1) (z : X → ℝ) :
    dotProduct ((1 - symMatrixM p qStar d s₁ s₂ f df).mulVec z)
      ((1 - symMatrixM p qStar d s₁ s₂ f df).mulVec z) ≤
      dotProduct z ((1 - symMatrixM p qStar d s₁ s₂ f df).mulVec z) := by
  let S := symMatrixM p qStar d s₁ s₂ f df; let A := boltzmannFactor p qStar d s₁ s₂ f df
  let Z := denomZ p qStar qStar d s₁ s₂ f df; let L := symLinearForm p qStar d s₁ s₂ f df
  have hS_le : ∀ u : X → ℝ, dotProduct u (S.mulVec u) ≤ dotProduct u u := fun u ↦ by
    rw [dotProduct_symMatrixM_mulVec]
    have hLsq : ∀ x, (L x u) ^ 2 ≤ Z x * ∑ i : X, A x i * (u i) ^ 2 := fun x ↦ by
      have hcs := weighted_cs (A x)
        (fun i ↦ Real.sqrt (qStar i)) u (fun _ ↦ (boltzmannFactor_pos ..).le)
      rwa [show (∑ i : X, A x i * Real.sqrt (qStar i) * u i) = L x u from
          Finset.sum_congr rfl fun _ _ ↦ by ring,
        show (∑ i : X, A x i * (Real.sqrt (qStar i)) ^ 2) = Z x from
          Finset.sum_congr rfl fun i _ ↦ by rw [Real.sq_sqrt (hq i), mul_comm]] at hcs
    calc ∑ x : X, p x / (Z x) ^ 2 * (L x u * L x u)
        ≤ ∑ x : X, p x / (Z x) ^ 2 * (Z x * ∑ i : X, A x i * (u i) ^ 2) :=
          Finset.sum_le_sum fun x _ ↦ by
            rw [← sq]; exact mul_le_mul_of_nonneg_left (hLsq x) (div_nonneg (hp x) (sq_nonneg _))
      _ = ∑ x : X, ∑ i : X, (p x * A x i / Z x) * (u i) ^ 2 := Finset.sum_congr rfl fun x _ ↦ by
          have hZx : Z x ≠ 0 := (hZ x).ne'
          rw [show p x / (Z x) ^ 2 * (Z x * ∑ i : X, A x i * (u i) ^ 2) =
            (p x / Z x) * ∑ i : X, A x i * (u i) ^ 2 by field_simp [hZx], Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ i : X, cFactor p qStar qStar d s₁ s₂ f df i * (u i) ^ 2 := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
      _ ≤ dotProduct u u := by
          simpa [dotProduct, sq] using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
            mul_le_mul_of_nonneg_right (hc i) (sq_nonneg (u i))
  have hSnorm : dotProduct (S.mulVec z) (S.mulVec z) ≤ dotProduct z (S.mulVec z) := by
    let y := S.mulVec z; let w : X → ℝ := fun x ↦ p x / (Z x) ^ 2
    have hcs := weighted_cs w (fun x ↦ L x y) (fun x ↦ L x z)
      (fun x ↦ div_nonneg (hp x) (sq_nonneg _))
    have hyy_eq : (∑ x : X, w x * L x y * L x z) = dotProduct y y := by
      change _ = dotProduct y (S.mulVec z); rw [dotProduct_symMatrixM_mulVec]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hq_eq : ∀ u, (∑ x : X, w x * (L x u) ^ 2) = dotProduct u (S.mulVec u) := fun u ↦ by
      rw [dotProduct_symMatrixM_mulVec]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hyy_eq, hq_eq y, hq_eq z] at hcs
    have hSz_nn : 0 ≤ dotProduct z (S.mulVec z) := by
      rw [← hq_eq z]; exact Finset.sum_nonneg fun x _ ↦
        mul_nonneg (div_nonneg (hp x) (sq_nonneg _)) (sq_nonneg _)
    have hyy_nn : 0 ≤ dotProduct y y := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y i)
    by_cases hy0 : dotProduct y y = 0
    · linarith
    · exact le_of_mul_le_mul_left (((sq (dotProduct y y)).symm ▸ hcs).trans
        (mul_le_mul_of_nonneg_right (hS_le y) hSz_nn)) (lt_of_le_of_ne hyy_nn (Ne.symm hy0))
  have h1 : dotProduct ((1 - S).mulVec z) ((1 - S).mulVec z) =
      dotProduct z z - 2 * dotProduct z (S.mulVec z) + dotProduct (S.mulVec z) (S.mulVec z) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      dotProduct_comm (S.mulVec z) z]; ring
  have h2 : dotProduct z ((1 - S).mulVec z) = dotProduct z z - dotProduct z (S.mulVec z) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
  linarith

/-! #### Complex-eigenvalue helpers and Lemmas 4–5 over $\mathbb{C}$ -/

/-- Entrywise `Complex.ofReal` preserves matrix multiplication. -/
theorem map_ofReal_mul [Fintype X] (A B : Matrix X X ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

/-- Entrywise `Complex.ofReal` preserves matrix subtraction. -/
theorem map_ofReal_sub (A B : Matrix X X ℝ) :
    (A - B).map Complex.ofReal = A.map Complex.ofReal - B.map Complex.ofReal := by ext i j; simp

/-- Entrywise `Complex.ofReal` preserves the identity matrix. -/
theorem map_ofReal_one [DecidableEq X] : (1 : Matrix X X ℝ).map Complex.ofReal = 1 := by
  ext i j; simp only [Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp

/-- For a real symmetric matrix $A$, the complex Rayleigh form $u^* A u$ has zero imaginary part. -/
theorem dotProduct_star_realSymm_im [Fintype X] {A : Matrix X X ℝ} (hA : Aᵀ = A)
    (u : X → ℂ) : (dotProduct (star u) ((A.map Complex.ofReal).mulVec u)).im = 0 := by
  have hconj : star (dotProduct (star u) ((A.map Complex.ofReal).mulVec u)) =
      dotProduct (star u) ((A.map Complex.ofReal).mulVec u) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, map_sum,
      map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hij : A j i = A i j := congrFun (congrFun hA i) j; rw [hij]; ring
  have := congrArg Complex.im hconj; simp only [Complex.star_def, Complex.conj_im] at this; linarith

/-- A nonzero complex vector $w$ satisfies $\mathrm{Re}(w^* w) > 0$ and $\mathrm{Im}(w^* w) = 0$. -/
theorem dotProduct_star_self_re_pos [Fintype X] {w : X → ℂ} (hw : w ≠ 0) :
    0 < (dotProduct (star w) w).re ∧ (dotProduct (star w) w).im = 0 := by
  have hre : (dotProduct (star w) w).re = ∑ i : X, ((w i).re ^ 2 + (w i).im ^ 2) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have him : (dotProduct (star w) w).im = 0 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.im_sum, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]; exact Finset.sum_eq_zero fun _ _ ↦ by ring
  refine ⟨?_, him⟩; rw [hre]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
    (Ne.symm fun h0 ↦ hw ?_)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    add_nonneg (sq_nonneg ((w i).re)) (sq_nonneg ((w i).im))).mp h0
  funext i; have hi := hall i (Finset.mem_univ i)
  exact Complex.ext (by simp; nlinarith [sq_nonneg (w i).re, sq_nonneg (w i).im])
    (by simp; nlinarith [sq_nonneg (w i).re, sq_nonneg (w i).im])

/-- A complex eigenvector of a real matrix $A$ for a real eigenvalue ($\mathrm{Im}\,\mu = 0$) yields
a nonzero real eigenvector for $\mathrm{Re}\,\mu$. -/
theorem exists_real_eigenvector_of_complex [Fintype X] {A : Matrix X X ℝ} {μ : ℂ}
    (hμ_im : μ.im = 0) (hv : ∃ v : X → ℂ, v ≠ 0 ∧ (A.map Complex.ofReal).mulVec v = μ • v) :
    ∃ v₀ : X → ℝ, v₀ ≠ 0 ∧ A.mulVec v₀ = μ.re • v₀ := by
  obtain ⟨v, hv_ne, hv_eq⟩ := hv
  have hμ_eq : μ = (μ.re : ℂ) := Complex.ext rfl (by simp [hμ_im])
  have hre : A.mulVec (fun i ↦ (v i).re) = μ.re • (fun i ↦ (v i).re) := by
    ext i; have hi := congrArg Complex.re (congrFun hv_eq i); rw [hμ_eq] at hi
    simpa [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re] using hi
  have him : A.mulVec (fun i ↦ (v i).im) = μ.re • (fun i ↦ (v i).im) := by
    ext i; have hi := congrArg Complex.im (congrFun hv_eq i); rw [hμ_eq] at hi
    simpa [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im] using hi
  by_cases hr : (fun i ↦ (v i).re) = 0
  · exact ⟨fun i ↦ (v i).im, fun hi ↦ hv_ne (funext fun i ↦
      Complex.ext (congrFun hr i) (congrFun hi i)), him⟩
  · exact ⟨fun i ↦ (v i).re, hr, hre⟩

/-- Any complex eigenvalue of a real matrix diagonally similar to a real symmetric matrix is
real. -/
theorem realSymm_similar_complex_im_zero [Fintype X] {A S : Matrix X X ℝ}
    (qStar : X → ℝ) (hq : ∀ i, 0 < qStar i) (hS : Sᵀ = S)
    (hsim : ∀ (w : X → ℂ) i, (A.map Complex.ofReal).mulVec
        (fun j ↦ (Real.sqrt (qStar j) : ℂ) * w j) i =
      (Real.sqrt (qStar i) : ℂ) * (S.map Complex.ofReal).mulVec w i)
    {μ : ℂ} (hμ : ∃ v ≠ 0, (A.map Complex.ofReal).mulVec v = μ • v) : μ.im = 0 := by
  obtain ⟨v, hv_ne, hv_eq⟩ := hμ
  let w : X → ℂ := fun i ↦ v i / (Real.sqrt (qStar i) : ℂ)
  have hsqrt_ne : ∀ i, (Real.sqrt (qStar i) : ℂ) ≠ 0 :=
    fun i ↦ Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (hq i)).ne'
  have hw_ne : w ≠ 0 := fun hw ↦ hv_ne (funext fun i ↦
    (div_eq_zero_iff.mp (congrFun hw i)).resolve_right (hsqrt_ne i))
  have hSw : (S.map Complex.ofReal).mulVec w = μ • w := by
    ext i; apply mul_left_cancel₀ (hsqrt_ne i); have hm := hsim w i
    rw [show (fun j ↦ (Real.sqrt (qStar j) : ℂ) * w j) = v from
      funext fun j ↦ mul_div_cancel₀ (v j) (hsqrt_ne j), hv_eq] at hm
    rw [← hm, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul]; dsimp [w]; field_simp [hsqrt_ne i]
  have him0 := dotProduct_star_realSymm_im hS w
  rw [hSw, dotProduct_smul, smul_eq_mul, Complex.mul_im] at him0
  obtain ⟨hww_pos, hww_im⟩ := dotProduct_star_self_re_pos hw_ne
  rw [hww_im, mul_zero, zero_add] at him0
  exact (mul_eq_zero.mp him0).resolve_right hww_pos.ne'

/-- Complex similarity action $M (D_q^{1/2} w) = D_q^{1/2} (S_M w)$. -/
theorem matrixM_complex_scale [Fintype X] (p qStar : X → ℝ) (d : X → X → ℝ)
    (s₁ s₂ : ℝ) (f df : ℝ → ℝ) (hq : ∀ i, 0 < qStar i) (w : X → ℂ) (i : X) :
    ((matrixM p qStar d s₁ s₂ f df).map Complex.ofReal).mulVec
      (fun j ↦ (Real.sqrt (qStar j) : ℂ) * w j) i =
      (Real.sqrt (qStar i) : ℂ) *
        ((symMatrixM p qStar d s₁ s₂ f df).map Complex.ofReal).mulVec w i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [matrixM_apply, symMatrixM_apply]; nth_rw 1 [← Real.mul_self_sqrt (hq i).le]
  push_cast; ring

/-- Lemmas 4 & 5 over $\mathbb{C}$: every complex eigenvalue $\mu \in \mathbb{C}$ of $M(q^*)$
is real and satisfies $0 < \mu \le 1$. -/
theorem matrixM_complex_eigenvalue_bounds [Fintype X] [DecidableEq X] [Nonempty X]
    (p qStar : X → ℝ) (d : X → X → ℝ) (s₁ s₂ : ℝ) (f df : ℝ → ℝ)
    (hp : ∀ x, 0 < p x) (hq : ∀ i, 0 < qStar i) (hD : IsUnit (distMatrix d s₁).det)
    (hc : ∀ j, cFactor p qStar qStar d s₁ s₂ f df j ≤ 1)
    {μ : ℂ} (hμ : ∃ v ≠ 0, ((matrixM p qStar d s₁ s₂ f df).map Complex.ofReal).mulVec v = μ • v) :
    μ.im = 0 ∧ 0 < μ.re ∧ μ.re ≤ 1 := by
  have hμ_im := realSymm_similar_complex_im_zero qStar hq
    (symMatrixM_transpose p qStar d s₁ s₂ f df) (matrixM_complex_scale p qStar d s₁ s₂ f df hq) hμ
  have hreal := exists_real_eigenvector_of_complex hμ_im hμ
  exact ⟨hμ_im, matrixM_eigenvalue_pos p qStar d s₁ s₂ f df hp hq hD hreal,
    matrixM_eigenvalue_le_one p qStar d s₁ s₂ f df (fun x ↦ (hp x).le) (fun i ↦ (hq i).le)
      (fun x ↦ (denomZ_pos p qStar qStar d s₁ s₂ f df hq x).ne') hc hreal⟩

end Papers.arxiv_2305_04604
end
