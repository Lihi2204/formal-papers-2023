module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans Munthe-Kaas, "Geometric integration on
   symmetric spaces", arXiv:2308.16012 (v1), https://arxiv.org/abs/2308.16012. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
public import PaperLib.Analysis.Matrix.LinearPerturbation
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2308_16012.SymmetricSpace

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Symmetric Space Structure and Canonical Spherical Integrator (CSI) on $S^n$

This module formalizes Section 3.2 (`sec:sphere`) of Hans Munthe-Kaas, *Geometric integration on
symmetric spaces* (`arXiv:2308.16012v1`):

1. **Pointed symmetric space $(S^n, \cdot, o)$**:
   - The unit sphere $S^n = \{x \in \mathbb{R}^{n+1} \mid x^T x = 1\}$ modeled on
     `Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` with symmetric product
     $x \cdot y = 2 x x^T y - y$ (`sphereSymMul`) and north pole $o = (0, \dots, 0, 1)$
     (`northPole`).
2. **Symmetries and quadratic representation**:
   - Householder reflections $\sigma_x = 2 x x^T - I \in O(n+1)$ (`sphereReflectionMatrix`)
     and rotations $Q_x = \sigma_x \sigma_o \in \mathrm{SO}(n+1)$ (`sphereQuadRepMatrix`).
3. **Tangent space $\mathfrak{m} = T_o S^n$, hat map, triple bracket, and $\mathrm{ad}^2_v$**:
   - The hat map $\hat{v} = v o^T - o v^T \in \mathfrak{so}(n+1)$ (`sphereHat`), triple bracket
     $[u, v, w] = [[\hat{u}, \hat{v}], \hat{w}] o = (v w^T - v^T w I) u$ (`sphereTripleBracket`),
     and $\mathrm{ad}^2_v w = (v v^T - v^T v I) w$ (`sphereAdSq`) satisfying
     $(\mathrm{ad}^2_v)^2 = -\varphi^2 \mathrm{ad}^2_v$ for $\varphi = \|v\|$.
4. **Inverse differential $\mathrm{dExp}_v^{-1}$ and Rodrigues formula for $\mathrm{Exp}(v)$**:
   - $\mathrm{dExp}_v^{-1} = I + (\frac{\varphi}{\sin \varphi} - 1) \pi_v^\perp$ (`sphereDExpInv`)
     and $\exp(\hat{v}) = I + \frac{\sin \varphi}{\varphi} \hat{v} +
     \frac{1 - \cos \varphi}{\varphi^2} \hat{v}^2$ (`sphereRodriguesMatrix_eq_exp`), yielding
     $\mathrm{Exp}(v) = \sin(\varphi) \frac{v}{\|v\|} + \cos(\varphi) o$ (`sphereExp`).
5. **Parallel transport and Canonical Spherical Integrator (`alg:CSI`, Algorithm 5)**:
   - $\Gamma_\theta^{-1} v = v - 2 s s^T v$ (`sphereParallelTransportInv`) for
     $s = \mathrm{Exp}(\theta/2) = (E_i + y_\ell)/\|E_i + y_\ell\|$, and exact unit-norm
     preservation (`csiStep_mem_unitSphere`).
-/

@[expose] public section

namespace Papers.arxiv_2308_16012

open scoped InnerProductSpace RealInnerProductSpace Matrix

section UnitSphereSymmetricSpace

variable {n : ℕ}

private lemma inner_eq_dotProduct (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪x, y⟫_ℝ = x.ofLp ⬝ᵥ y.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  simp [mul_comm]

/-- Membership in `Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1` is equivalent to
$x^T x = 1$. -/
theorem mem_unitSphere_iff_inner_self_eq_one (x : EuclideanSpace ℝ (Fin (n + 1))) :
    x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↔ ⟪x, x⟫_ℝ = 1 := by
  rw [Metric.mem_sphere, dist_zero_right, real_inner_self_eq_norm_sq]
  constructor
  · intro h
    rw [h, one_pow]
  · intro h
    have h0 : 0 ≤ ‖x‖ := norm_nonneg x
    nlinarith

/-- Symmetric product on $\mathbb{R}^{n+1}$ restricting to $S^n$ (Eq. (21)):
$x \cdot y := 2 x x^T y - y = 2\langle x, y\rangle x - y$. -/
noncomputable def sphereSymMul (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (2 * ⟪x, y⟫_ℝ) • x - y

theorem sphereSymMul_mem_unitSphere {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereSymMul x y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [mem_unitSphere_iff_inner_self_eq_one] at hx hy ⊢
  simp only [sphereSymMul, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_comm y x]
  rw [hx, hy]
  ring

theorem sphereSymMul_self {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereSymMul x x = x := by
  rw [mem_unitSphere_iff_inner_self_eq_one] at hx
  simp only [sphereSymMul, hx, mul_one]
  module

theorem sphereSymMul_left_involutive {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (y : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereSymMul x (sphereSymMul x y) = y := by
  rw [mem_unitSphere_iff_inner_self_eq_one] at hx
  simp only [sphereSymMul, inner_sub_right, inner_smul_right, hx, mul_one]
  module

theorem sphereSymMul_left_distrib {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (y z : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereSymMul x (sphereSymMul y z) =
      sphereSymMul (sphereSymMul x y) (sphereSymMul x z) := by
  rw [mem_unitSphere_iff_inner_self_eq_one] at hx
  simp only [sphereSymMul, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hx, real_inner_comm y x, real_inner_comm z x, real_inner_comm z y]
  module

/-- Pointed symmetric space structure on the unit sphere
$S^n = \mathrm{Metric.sphere}(0, 1) \subset \mathbb{R}^{n+1}$ (Section 3.2). -/
noncomputable instance instSymmetricSpaceUnitSphere (n : ℕ) :
    SymmetricSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) where
  symMul x y := ⟨sphereSymMul x.1 y.1, sphereSymMul_mem_unitSphere x.2 y.2⟩
  symMul_self x := Subtype.ext (sphereSymMul_self x.2)
  symMul_left_involutive x y := Subtype.ext (sphereSymMul_left_involutive x.2 y.1)
  symMul_left_distrib x y z := Subtype.ext (sphereSymMul_left_distrib x.2 y.1 z.1)
  exists_nhds_eq_of_symMul_eq x := by
    refine ⟨{y | 0 < ⟪x.1, y.1⟫_ℝ}, ?_, ?_⟩
    · have hcont : Continuous fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ↦
          ⟪x.1, y.1⟫_ℝ :=
        continuous_const.inner continuous_subtype_val
      have hx0 : 0 < ⟪x.1, x.1⟫_ℝ := by
        rw [(mem_unitSphere_iff_inner_self_eq_one x.1).mp x.2]
        norm_num
      exact (isOpen_lt continuous_const hcont).mem_nhds hx0
    · intro y hy_pos hfix
      have hvec : sphereSymMul x.1 y.1 = y.1 := congrArg Subtype.val hfix
      have hy_eq : y.1 = ⟪x.1, y.1⟫_ℝ • x.1 := by
        have h2 : (2 : ℝ) • y.1 = (2 : ℝ) • (⟪x.1, y.1⟫_ℝ • x.1) := by
          ext i
          have hi := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z.ofLp i) hvec
          change (2 * ⟪x.1, y.1⟫_ℝ) * x.1.ofLp i - y.1.ofLp i = y.1.ofLp i at hi
          change (2 : ℝ) * y.1.ofLp i = (2 : ℝ) * (⟪x.1, y.1⟫_ℝ * x.1.ofLp i)
          linarith
        exact smul_right_injective _ two_ne_zero h2
      have hx1 : ⟪x.1, x.1⟫_ℝ = 1 := (mem_unitSphere_iff_inner_self_eq_one x.1).mp x.2
      have hy1 : ⟪y.1, y.1⟫_ℝ = 1 := (mem_unitSphere_iff_inner_self_eq_one y.1).mp y.2
      have hsq : ⟪x.1, y.1⟫_ℝ ^ 2 = 1 := by
        have h := hy1
        rw [hy_eq, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hx1] at h
        linarith
      have hpos : 0 < ⟪x.1, y.1⟫_ℝ := hy_pos
      have hone : ⟪x.1, y.1⟫_ℝ = 1 := by nlinarith
      apply Subtype.ext
      rw [hy_eq, hone, one_smul]

/-- North pole base point $o = (0, \dots, 0, 1) \in S^n$. -/
noncomputable def northPole (n : ℕ) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  ⟨EuclideanSpace.single (Fin.last n) 1, by
    rw [mem_unitSphere_iff_inner_self_eq_one, EuclideanSpace.inner_single_left]
    simp⟩

/-- Pointed symmetric space $(S^n, \cdot, o)$ with base point $o = (0, \dots, 0, 1)$. -/
noncomputable instance instPointedSymmetricSpaceUnitSphere (n : ℕ) :
    PointedSymmetricSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) where
  basepoint := northPole n

/-- Symmetry matrix $\sigma_x = 2 x x^T - I \in O(n+1)$ (Eq. (22)). -/
def sphereReflectionMatrix (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (2 : ℝ) • Matrix.vecMulVec x.ofLp x.ofLp - 1

theorem sphereReflectionMatrix_mulVec (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    WithLp.toLp 2 (sphereReflectionMatrix x *ᵥ y.ofLp) = sphereSymMul x y := by
  ext i
  simp [sphereReflectionMatrix, sphereSymMul, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.vecMulVec_mulVec, inner_eq_dotProduct]
  ring

theorem sphereReflectionMatrix_transpose (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (sphereReflectionMatrix x)ᵀ = sphereReflectionMatrix x := by
  ext i j
  simp [sphereReflectionMatrix, Matrix.vecMulVec, Matrix.one_apply, eq_comm, mul_comm]

theorem sphereReflectionMatrix_mul_self {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereReflectionMatrix x * sphereReflectionMatrix x = 1 := by
  ext i j
  have hcol : sphereReflectionMatrix x *ᵥ (sphereReflectionMatrix x).col j =
      (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).col j := by
    have h1 := sphereReflectionMatrix_mulVec x (WithLp.toLp 2 ((sphereReflectionMatrix x).col j))
    have hcol_eq : WithLp.toLp 2 ((sphereReflectionMatrix x).col j) =
        sphereSymMul x (WithLp.toLp 2 ((1 : Matrix _ _ ℝ).col j)) := by
      ext k
      simp [sphereReflectionMatrix, sphereSymMul, inner_eq_dotProduct, dotProduct,
        Matrix.vecMulVec, Matrix.one_apply, mul_comm]
      ring
    have hinv := sphereSymMul_left_involutive hx (WithLp.toLp 2 ((1 : Matrix _ _ ℝ).col j))
    have hmul : WithLp.toLp 2 (sphereReflectionMatrix x *ᵥ (sphereReflectionMatrix x).col j) =
        WithLp.toLp 2 ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).col j) := by
      rw [h1, hcol_eq, hinv]
    exact congrArg WithLp.ofLp hmul
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hcol i

/-- Every symmetry $\sigma_x = 2 x x^T - I$ for $x \in S^n$ belongs to the orthogonal group
$O(n+1)$ (Eq. (22)). -/
theorem sphereReflectionMatrix_mem_orthogonalGroup {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereReflectionMatrix x ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, sphereReflectionMatrix_transpose,
    sphereReflectionMatrix_mul_self hx]

/-- Quadratic representation matrix $Q_x = \sigma_x \sigma_o \in \mathrm{SO}(n+1)$ (Eq. (23)). -/
noncomputable def sphereQuadRepMatrix (x : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  sphereReflectionMatrix x * sphereReflectionMatrix (northPole n).1

theorem sphereQuadRepMatrix_mem_orthogonalGroup {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereQuadRepMatrix x ∈ Matrix.orthogonalGroup (Fin (n + 1)) ℝ :=
  Submonoid.mul_mem _ (sphereReflectionMatrix_mem_orthogonalGroup hx)
    (sphereReflectionMatrix_mem_orthogonalGroup (northPole n).2)

theorem sphereReflectionMatrix_det {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (sphereReflectionMatrix x).det = (-1 : ℝ) ^ (n + 2) := by
  have hx1 : x.ofLp ⬝ᵥ x.ofLp = 1 := by
    rw [← inner_eq_dotProduct]
    exact (mem_unitSphere_iff_inner_self_eq_one x).mp hx
  have hrew : sphereReflectionMatrix x =
      -(1 + Matrix.vecMulVec ((-2 : ℝ) • x.ofLp) x.ofLp) := by
    ext i j
    simp only [sphereReflectionMatrix, Matrix.neg_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.vecMulVec, Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hrew, Matrix.det_neg, Fintype.card_fin, Matrix.det_one_add_vecMulVec]
  have hdot : ((-2 : ℝ) • x.ofLp) ⬝ᵥ x.ofLp = -2 := by
    rw [smul_dotProduct, hx1]
    ring
  rw [hdot]
  have hneg1 : (1 + (-2 : ℝ)) = -1 := by norm_num
  rw [hneg1, pow_succ]
  ring

/-- For every $x \in S^n$, $Q_x = \sigma_x \sigma_o$ belongs to the special orthogonal group
$\mathrm{SO}(n+1)$ (Section 3.2). -/
theorem sphereQuadRepMatrix_mem_specialOrthogonalGroup {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    sphereQuadRepMatrix x ∈ Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  refine ⟨sphereQuadRepMatrix_mem_orthogonalGroup hx, ?_⟩
  rw [sphereQuadRepMatrix, Matrix.det_mul, sphereReflectionMatrix_det hx,
    sphereReflectionMatrix_det (northPole n).2, ← pow_add]
  have heven : Even ((n + 2) + (n + 2)) := ⟨n + 2, by omega⟩
  exact heven.neg_one_pow

end UnitSphereSymmetricSpace

section SphereLieTripleAndExp

variable {n : ℕ}

/-- Tangent space $T_o S^n = \{v \in \mathbb{R}^{n+1} \mid v^T o = 0\}$ at $o \in S^n$. -/
def sphereTangentAt (o : EuclideanSpace ℝ (Fin (n + 1))) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (n + 1))) where
  carrier := {v | ⟪v, o⟫_ℝ = 0}
  zero_mem' := inner_zero_left o
  add_mem' {u v} hu hv := by
    change ⟪u + v, o⟫_ℝ = 0
    rw [inner_add_left, hu, hv, add_zero]
  smul_mem' c {v} hv := by
    change ⟪c • v, o⟫_ℝ = 0
    rw [inner_smul_left, hv, mul_zero]

/-- The spherical hat map $\hat{v} := v o^T - o v^T \in \mathfrak{so}(n+1)$ (Section 3.2). -/
def sphereHat (o v : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.vecMulVec v.ofLp o.ofLp - Matrix.vecMulVec o.ofLp v.ofLp

theorem sphereHat_skew (o v : EuclideanSpace ℝ (Fin (n + 1))) :
    (sphereHat o v)ᵀ = -sphereHat o v := by
  ext i j
  simp only [sphereHat, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sub_apply,
    Matrix.vecMulVec, Matrix.of_apply]
  ring

theorem sphereHat_mulVec (o v w : EuclideanSpace ℝ (Fin (n + 1))) :
    WithLp.toLp 2 (sphereHat o v *ᵥ w.ofLp) = ⟪o, w⟫_ℝ • v - ⟪v, w⟫_ℝ • o := by
  ext i
  simp [sphereHat, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec, inner_eq_dotProduct]

theorem sphereHat_apply_base {o v : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : ⟪o, o⟫_ℝ = 1) (hv : ⟪v, o⟫_ℝ = 0) :
    WithLp.toLp 2 (sphereHat o v *ᵥ o.ofLp) = v := by
  rw [sphereHat_mulVec, ho, hv, one_smul, zero_smul, sub_zero]

/-- Infinitesimal generator of the spherical quadratic representation (`CSI.tex` line 505): for
any curve $\gamma$ with $\gamma(0) = o \in S^n$ and $\gamma'(0) = \frac{1}{2} v$ ($v \in T_o S^n$),
$\left.\frac{d}{dt}\right|_{t=0} Q_{\gamma(t)}(p) = \hat{v} p$. -/
theorem isInfinitesimalGen_sphere {o v : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : ⟪o, o⟫_ℝ = 1) (hv : ⟪v, o⟫_ℝ = 0)
    {γ : ℝ → EuclideanSpace ℝ (Fin (n + 1))} (hγ0 : γ 0 = o)
    (hγ : HasDerivAt γ ((2 : ℝ)⁻¹ • v) 0) :
    IsInfinitesimalGen (fun x p ↦ sphereSymMul x (sphereSymMul o p)) γ v
      (fun p ↦ WithLp.toLp 2 (sphereHat o v *ᵥ p.ofLp)) := by
  refine ⟨hγ, fun p ↦ ?_⟩
  let q := sphereSymMul o p
  have hoq : ⟪o, q⟫_ℝ = ⟪o, p⟫_ℝ := by
    simp only [q, sphereSymMul, inner_sub_right, inner_smul_right, ho]
    ring
  have hvq : ⟪v, q⟫_ℝ = -⟪v, p⟫_ℝ := by
    simp only [q, sphereSymMul, inner_sub_right, inner_smul_right, hv]
    ring
  have hinner : HasDerivAt (fun t : ℝ ↦ 2 * ⟪γ t, q⟫_ℝ) (2 * ⟪(2 : ℝ)⁻¹ • v, q⟫_ℝ) 0 := by
    simpa using (hγ.inner ℝ (hasDerivAt_const (0 : ℝ) q)).const_mul 2
  have hprod := (hinner.smul hγ).sub (hasDerivAt_const (0 : ℝ) q)
  convert hprod using 1
  · ext t; rfl
  · dsimp only
    rw [hγ0, sphereHat_mulVec, inner_smul_left, RCLike.conj_to_real, hoq, hvq, sub_zero]
    module

/-- Triple bracket on $T_o S^n$ (Section 3.2): $[u, v, w] = (v w^T - v^T w I) u$. -/
noncomputable def sphereTripleBracket (u v w : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  ⟪u, w⟫_ℝ • v - ⟪v, w⟫_ℝ • u

/-- Bundled trilinear map for `sphereTripleBracket` on $\mathbb{R}^{n+1}$. -/
noncomputable def sphereTripleBracketLinear (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)) where
  toFun u :=
    { toFun v :=
        { toFun w := ⟪u, w⟫_ℝ • v - ⟪v, w⟫_ℝ • u
          map_add' w₁ w₂ := by simp only [inner_add_right]; module
          map_smul' c w := by simp only [inner_smul_right, RingHom.id_apply]; module }
      map_add' v₁ v₂ := by ext w i; simp [inner_add_left]; ring
      map_smul' c v := by ext w i; simp [inner_smul_left]; ring }
  map_add' u₁ u₂ := by ext v w i; simp [inner_add_left]; ring
  map_smul' c u := by ext v w i; simp [inner_smul_left]; ring

@[simp] theorem sphereTripleBracketLinear_apply (u v w : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereTripleBracketLinear n u v w = sphereTripleBracket u v w := rfl

/-- The spherical triple bracket $[u, v, w] = \langle u, w\rangle v - \langle v, w\rangle u$ forms
a Lie triple system (`CSI.tex` Section 3.2, Definition 2.5). -/
theorem isLieTripleSystem_sphereTripleBracket (n : ℕ) :
    IsLieTripleSystem (sphereTripleBracketLinear n) := by
  refine ⟨fun x z ↦ ?_, fun x y z ↦ ?_, fun u v x y z ↦ ?_⟩
  · simp [sphereTripleBracket]
  · simp only [sphereTripleBracketLinear_apply, sphereTripleBracket, real_inner_comm y x,
      real_inner_comm z x, real_inner_comm z y]
    module
  · simp only [sphereTripleBracketLinear_apply, sphereTripleBracket, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hux : ⟪x, u⟫_ℝ = ⟪u, x⟫_ℝ := real_inner_comm u x
    have huy : ⟪y, u⟫_ℝ = ⟪u, y⟫_ℝ := real_inner_comm u y
    have hvx : ⟪x, v⟫_ℝ = ⟪v, x⟫_ℝ := real_inner_comm v x
    have hvy : ⟪y, v⟫_ℝ = ⟪v, y⟫_ℝ := real_inner_comm v y
    rw [hux, huy, hvx, hvy]
    module

/-- Verification that $[[\hat{u}, \hat{v}], \hat{w}] o = [u, v, w] = (v w^T - v^T w I) u$ for
$o \in S^n$ and $u, v, w \in T_o S^n$ (Section 3.2). -/
theorem sphereTripleBracket_eq_commutator_apply {o u v w : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : ⟪o, o⟫_ℝ = 1) (hu : ⟪u, o⟫_ℝ = 0) (hv : ⟪v, o⟫_ℝ = 0) (hw : ⟪w, o⟫_ℝ = 0) :
    WithLp.toLp 2 ((⁅⁅sphereHat o u, sphereHat o v⁆, sphereHat o w⁆) *ᵥ o.ofLp) =
      sphereTripleBracket u v w := by
  have hvec : ∀ a z : EuclideanSpace ℝ (Fin (n + 1)),
      sphereHat o a *ᵥ z.ofLp = ⟪o, z⟫_ℝ • a.ofLp - ⟪a, z⟫_ℝ • o.ofLp := by
    intro a z
    exact congrArg WithLp.ofLp (sphereHat_mulVec o a z)
  have hou : ⟪o, u⟫_ℝ = 0 := by rw [real_inner_comm]; exact hu
  have hov : ⟪o, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact hv
  have how : ⟪o, w⟫_ℝ = 0 := by rw [real_inner_comm]; exact hw
  ext i
  rw [Ring.lie_def, Ring.lie_def]
  simp only [sub_mul, mul_sub, mul_assoc, Matrix.sub_mulVec, Pi.sub_apply]
  simp only [← Matrix.mulVec_mulVec, hvec, WithLp.toLp_sub, WithLp.toLp_smul, WithLp.toLp_ofLp]
  simp only [ho, hu, hv, hw, hou, hov, how, inner_sub_right, inner_smul_right,
    real_inner_comm v u, real_inner_comm w u, real_inner_comm w v, sphereTripleBracket,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sub, WithLp.ofLp_smul]
  ring

/-- The double adjoint operator $\mathrm{ad}^2_v w = [w, v, v] = (v v^T - v^T v I) w$ on
$T_o S^n$ (Section 3.2). -/
noncomputable def sphereAdSq (v : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) where
  toFun w := ⟪v, w⟫_ℝ • v - ⟪v, v⟫_ℝ • w
  map_add' w₁ w₂ := by
    simp only [inner_add_right]
    module
  map_smul' c w := by
    simp only [inner_smul_right, RingHom.id_apply]
    module

theorem sphereAdSq_apply (v w : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereAdSq v w = sphereTripleBracket w v v := by
  simp only [sphereAdSq, LinearMap.coe_mk, AddHom.coe_mk, sphereTripleBracket]
  rw [real_inner_comm w v]

/-- $(\mathrm{ad}^2_v)^2 = -\varphi^2 \mathrm{ad}^2_v$ where $\varphi^2 = v^T v = \|v\|^2$
(Section 3.2). -/
theorem sphereAdSq_sq (v : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereAdSq v ∘ₗ sphereAdSq v = (-⟪v, v⟫_ℝ) • sphereAdSq v := by
  ext w i
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, sphereAdSq, LinearMap.coe_mk,
    AddHom.coe_mk, inner_sub_right, inner_smul_right, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    WithLp.ofLp_sub, WithLp.ofLp_smul]
  ring

/-- Orthogonal projection $\pi_v^\perp w = w - \frac{\langle v, w\rangle}{v^T v} v$ onto $v^\perp$
(Eq. (25)). -/
noncomputable def sphereOrthProj (v w : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  w - (⟪v, w⟫_ℝ / ⟪v, v⟫_ℝ) • v

theorem sphereOrthProj_eq_adSq {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereOrthProj v w = (-(⟪v, v⟫_ℝ)⁻¹) • sphereAdSq v w := by
  have hvv : ⟪v, v⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hv
  simp only [sphereOrthProj, sphereAdSq, LinearMap.coe_mk, AddHom.coe_mk, smul_sub, smul_smul]
  have h1 : -(⟪v, v⟫_ℝ)⁻¹ * ⟪v, w⟫_ℝ = -(⟪v, w⟫_ℝ / ⟪v, v⟫_ℝ) := by field_simp
  have h2 : -(⟪v, v⟫_ℝ)⁻¹ * ⟪v, v⟫_ℝ = -1 := by field_simp
  rw [h1, h2]
  module

/-- Inverse differential of the exponential map on $S^n$ (Eq. (25)):
$\mathrm{dExp}_v^{-1} w = w + \left(\frac{\varphi}{\sin \varphi} - 1\right) \pi_v^\perp w$
for $\varphi = \|v\|$. -/
noncomputable def sphereDExpInv (v w : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  let φ := ‖v‖
  if φ = 0 then w
  else w + (φ / Real.sin φ - 1) • (w - (⟪v, w⟫_ℝ / φ ^ 2) • v)

theorem sphereDExpInv_apply_of_ne_zero {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereDExpInv v w =
      w + (‖v‖ / Real.sin ‖v‖ - 1) • sphereOrthProj v w := by
  have hφ : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  simp only [sphereDExpInv, hφ, ↓reduceIte, sphereOrthProj, real_inner_self_eq_norm_sq]

theorem sphereOrthProj_self {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0) :
    sphereOrthProj v v = 0 := by
  have hvv : ⟪v, v⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hv
  rw [sphereOrthProj, div_self hvv, one_smul, sub_self]

theorem sphereOrthProj_idem {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereOrthProj v (sphereOrthProj v w) = sphereOrthProj v w := by
  have hvv : ⟪v, v⟫_ℝ ≠ 0 := inner_self_ne_zero.mpr hv
  simp only [sphereOrthProj, inner_sub_right, inner_smul_right]
  have hcancel : (⟪v, w⟫_ℝ - ⟪v, w⟫_ℝ / ⟪v, v⟫_ℝ * ⟪v, v⟫_ℝ) / ⟪v, v⟫_ℝ = 0 := by
    rw [div_mul_cancel₀ _ hvv, sub_self, zero_div]
  rw [hcancel, zero_smul, sub_zero]

/-- Closed-form forward differential $\mathrm{dExp}_v w = w + (\frac{\sin \varphi}{\varphi} - 1)
\pi_v^\perp w$ on $S^n$ for $\varphi = \|v\|$ (Section 3.2, Proposition 2.1). -/
noncomputable def sphereDExp (v w : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  let φ := ‖v‖
  if φ = 0 then w
  else w + (Real.sin φ / φ - 1) • (w - (⟪v, w⟫_ℝ / φ ^ 2) • v)

theorem sphereDExp_apply_of_ne_zero {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0)
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereDExp v w =
      w + (Real.sin ‖v‖ / ‖v‖ - 1) • sphereOrthProj v w := by
  have hφ : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  simp only [sphereDExp, hφ, ↓reduceIte, sphereOrthProj, real_inner_self_eq_norm_sq]

/-- Exact left inverse property $\mathrm{dExp}_v^{-1}(\mathrm{dExp}_v w) = w$ whenever
$v = 0$ or $\sin \|v\| \ne 0$ (in particular for $\|v\| < \pi$, `CSI.tex` lines 513–527). -/
theorem sphereDExpInv_sphereDExp {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hsin : v = 0 ∨ Real.sin ‖v‖ ≠ 0) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereDExpInv v (sphereDExp v w) = w := by
  by_cases hv : v = 0
  · subst hv; simp [sphereDExp, sphereDExpInv]
  · have hs : Real.sin ‖v‖ ≠ 0 := hsin.resolve_left hv
    have hφ : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hproj_add : ∀ (c : ℝ) (z : EuclideanSpace ℝ (Fin (n + 1))),
        sphereOrthProj v (w + c • sphereOrthProj v z) =
          sphereOrthProj v w + c • sphereOrthProj v z := by
      intro c z
      have hlin : ∀ a b : EuclideanSpace ℝ (Fin (n + 1)),
          sphereOrthProj v (a + c • b) = sphereOrthProj v a + c • sphereOrthProj v b := by
        intro a b
        simp only [sphereOrthProj, inner_add_right, inner_smul_right, add_div]
        module
      rw [hlin, sphereOrthProj_idem hv]
    rw [sphereDExp_apply_of_ne_zero hv, sphereDExpInv_apply_of_ne_zero hv, hproj_add,
      smul_add, smul_smul]
    have hc : (Real.sin ‖v‖ / ‖v‖ - 1) +
        ((‖v‖ / Real.sin ‖v‖ - 1) + (‖v‖ / Real.sin ‖v‖ - 1) * (Real.sin ‖v‖ / ‖v‖ - 1)) = 0 := by
      field_simp
      ring
    calc (w + (Real.sin ‖v‖ / ‖v‖ - 1) • sphereOrthProj v w) +
          ((‖v‖ / Real.sin ‖v‖ - 1) • sphereOrthProj v w +
            ((‖v‖ / Real.sin ‖v‖ - 1) * (Real.sin ‖v‖ / ‖v‖ - 1)) • sphereOrthProj v w)
        = w + ((Real.sin ‖v‖ / ‖v‖ - 1) +
            ((‖v‖ / Real.sin ‖v‖ - 1) +
              (‖v‖ / Real.sin ‖v‖ - 1) * (Real.sin ‖v‖ / ‖v‖ - 1))) • sphereOrthProj v w := by
          module
      _ = w := by rw [hc, zero_smul, add_zero]

/-- Exact right inverse property $\mathrm{dExp}_v(\mathrm{dExp}_v^{-1} w) = w$ whenever
$v = 0$ or $\sin \|v\| \ne 0$ (Section 3.2). -/
theorem sphereDExp_sphereDExpInv {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hsin : v = 0 ∨ Real.sin ‖v‖ ≠ 0) (w : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereDExp v (sphereDExpInv v w) = w := by
  by_cases hv : v = 0
  · subst hv; simp [sphereDExp, sphereDExpInv]
  · have hs : Real.sin ‖v‖ ≠ 0 := hsin.resolve_left hv
    have hφ : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hproj_add : ∀ (c : ℝ) (z : EuclideanSpace ℝ (Fin (n + 1))),
        sphereOrthProj v (w + c • sphereOrthProj v z) =
          sphereOrthProj v w + c • sphereOrthProj v z := by
      intro c z
      have hlin : ∀ a b : EuclideanSpace ℝ (Fin (n + 1)),
          sphereOrthProj v (a + c • b) = sphereOrthProj v a + c • sphereOrthProj v b := by
        intro a b
        simp only [sphereOrthProj, inner_add_right, inner_smul_right, add_div]
        module
      rw [hlin, sphereOrthProj_idem hv]
    rw [sphereDExpInv_apply_of_ne_zero hv, sphereDExp_apply_of_ne_zero hv, hproj_add,
      smul_add, smul_smul]
    have hc : (‖v‖ / Real.sin ‖v‖ - 1) +
        ((Real.sin ‖v‖ / ‖v‖ - 1) + (Real.sin ‖v‖ / ‖v‖ - 1) * (‖v‖ / Real.sin ‖v‖ - 1)) = 0 := by
      field_simp
      ring
    calc (w + (‖v‖ / Real.sin ‖v‖ - 1) • sphereOrthProj v w) +
          ((Real.sin ‖v‖ / ‖v‖ - 1) • sphereOrthProj v w +
            ((Real.sin ‖v‖ / ‖v‖ - 1) * (‖v‖ / Real.sin ‖v‖ - 1)) • sphereOrthProj v w)
        = w + ((‖v‖ / Real.sin ‖v‖ - 1) +
            ((Real.sin ‖v‖ / ‖v‖ - 1) +
              (Real.sin ‖v‖ / ‖v‖ - 1) * (‖v‖ / Real.sin ‖v‖ - 1))) • sphereOrthProj v w := by
          module
      _ = w := by rw [hc, zero_smul, add_zero]

/-- Cube identity $\hat{v}^3 = -\varphi^2 \hat{v}$ for $o \in S^n$ and $v \in T_o S^n$
(Section 3.2). -/
theorem sphereHat_cube {o v : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : ⟪o, o⟫_ℝ = 1) (hv : ⟪v, o⟫_ℝ = 0) :
    sphereHat o v ^ 3 = (-⟪v, v⟫_ℝ) • sphereHat o v := by
  have hov : ⟪o, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact hv
  ext i j
  let e : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 ((1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).col j)
  have hpow3 : sphereHat o v ^ 3 = sphereHat o v * (sphereHat o v * sphereHat o v) := by
    rw [pow_three]
  have hmul : ∀ A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
      WithLp.toLp 2 ((A * B) *ᵥ z.ofLp) =
        WithLp.toLp 2 (A *ᵥ (WithLp.toLp 2 (B *ᵥ z.ofLp)).ofLp) := by
    intro A B z
    ext k
    simp [Matrix.mulVec_mulVec]
  have hcol : WithLp.toLp 2 ((sphereHat o v ^ 3) *ᵥ e.ofLp) =
      WithLp.toLp 2 (((-⟪v, v⟫_ℝ) • sphereHat o v) *ᵥ e.ofLp) := by
    rw [hpow3, hmul, hmul, sphereHat_mulVec, sphereHat_mulVec, sphereHat_mulVec]
    simp only [Matrix.smul_mulVec, WithLp.toLp_smul, sphereHat_mulVec, inner_sub_right,
      inner_smul_right, ho, hv, hov]
    module
  have hcol_i := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z.ofLp i) hcol
  simpa [e, Matrix.mulVec, dotProduct, Matrix.one_apply] using hcol_i

/-- Rodrigues matrix formula on $S^n$ (Eq. (27)):
$R(o, v) = I + \frac{\sin \varphi}{\varphi} \hat{v} +
\frac{1 - \cos \varphi}{\varphi^2} \hat{v}^2$. -/
noncomputable def sphereRodriguesMatrix (o v : EuclideanSpace ℝ (Fin (n + 1))) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let φ := ‖v‖
  if φ = 0 then 1
  else 1 + (Real.sin φ / φ) • sphereHat o v +
    ((1 - Real.cos φ) / φ ^ 2) • sphereHat o v ^ 2

/-- Half-angle form of the spherical Rodrigues formula (`CSI.tex` line 521):
$1 + \frac{\sin \varphi}{\varphi} \hat{v} + \frac{1}{2}\frac{\sin^2(\varphi/2)}{(\varphi/2)^2}
\hat{v}^2$. -/
theorem sphereRodriguesMatrix_eq_halfAngle (o v : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereRodriguesMatrix o v =
      let φ := ‖v‖
      if φ = 0 then 1
      else 1 + (Real.sin φ / φ) • sphereHat o v +
        ((2 : ℝ)⁻¹ * (Real.sin (φ / 2) / (φ / 2)) ^ 2) • sphereHat o v ^ 2 := by
  dsimp only [sphereRodriguesMatrix]
  split_ifs with hφ
  · rfl
  · congr 2
    have hcos : Real.cos ‖v‖ = 1 - 2 * Real.sin (‖v‖ / 2) ^ 2 := by
      have h1 := Real.cos_two_mul (‖v‖ / 2)
      have h2 := Real.sin_sq_add_cos_sq (‖v‖ / 2)
      rw [mul_div_cancel₀ _ two_ne_zero] at h1
      linarith
    rw [hcos]
    field_simp
    ring

/-- Proof of the spherical Rodrigues formula $\exp(\hat{v}) = I + \frac{\sin \varphi}{\varphi}
\hat{v} + \frac{1 - \cos \varphi}{\varphi^2} \hat{v}^2$ for $o \in S^n$ and $v \in T_o S^n$
(Eq. (27)). -/
theorem sphereRodriguesMatrix_eq_exp {o v : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : ⟪o, o⟫_ℝ = 1) (hv : ⟪v, o⟫_ℝ = 0) :
    NormedSpace.exp (sphereHat o v) = sphereRodriguesMatrix o v := by
  by_cases hv0 : v = 0
  · subst hv0
    have hhat0 : sphereHat o 0 = 0 := by
      ext i j
      simp [sphereHat]
    rw [hhat0, NormedSpace.exp_zero]
    simp [sphereRodriguesMatrix]
  · set φ := ‖v‖
    have hφ : φ ≠ 0 := norm_ne_zero_iff.mpr hv0
    have hcube : sphereHat o v ^ 3 = (-φ ^ 2) • sphereHat o v := by
      rw [sphereHat_cube ho hv, real_inner_self_eq_norm_sq]
    have hpow_odd : ∀ m : ℕ, sphereHat o v ^ (2 * m + 1) =
        ((-1 : ℝ) ^ m * φ ^ (2 * m)) • sphereHat o v := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        have hexp : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
        have h3 : sphereHat o v * sphereHat o v * sphereHat o v = sphereHat o v ^ 3 := by
          rw [pow_three, mul_assoc]
        rw [hexp, pow_add, ihm, Algebra.smul_mul_assoc, sq, ← mul_assoc, h3, hcube, smul_smul]
        congr 1
        ring
    have hpow_even : ∀ m : ℕ, sphereHat o v ^ (2 * m + 2) =
        ((-1 : ℝ) ^ m * φ ^ (2 * m)) • sphereHat o v ^ 2 := by
      intro m
      rw [show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ, hpow_odd, Algebra.smul_mul_assoc,
        sq]
    ext i j
    have hser := Matrix.exp_series_hasSum_exp_apply (sphereHat o v) i j
    simp only [Rat.smul_def, Rat.cast_inv, Rat.cast_natCast] at hser
    have hsin := ((Real.hasSum_sin φ).div_const φ).mul_right ((sphereHat o v) i j)
    have hcos_sub : HasSum (fun m : ℕ ↦
        (-1 : ℝ) ^ m * φ ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ)) (1 - Real.cos φ) := by
      have hcos0 : HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * φ ^ (2 * n) / ((2 * n).factorial : ℝ))
          ((Real.cos φ - 1) +
            ∑ k ∈ Finset.range 1, (-1 : ℝ) ^ k * φ ^ (2 * k) / ((2 * k).factorial : ℝ)) := by
        simpa using Real.hasSum_cos φ
      have hshift := (hasSum_nat_add_iff 1).mpr hcos0
      convert hshift.neg using 1
      · ext m
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_succ]
        ring
      · ring
    have hcos_term := (hcos_sub.div_const (φ ^ 2)).mul_right ((sphereHat o v ^ 2) i j)
    let g : ℕ → ℝ := fun k ↦ ((k.factorial : ℝ)⁻¹) * (sphereHat o v ^ k) i j
    have hg0 : g 0 = (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i j := by simp [g]
    have hg_odd : ∀ m : ℕ, g (2 * m + 1) =
        ((-1 : ℝ) ^ m * φ ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) / φ) *
          (sphereHat o v) i j := by
      intro m
      simp only [g, hpow_odd, Matrix.smul_apply, smul_eq_mul]
      have hpow_split : φ ^ (2 * m + 1) = φ ^ (2 * m) * φ := pow_succ _ _
      rw [hpow_split]
      field_simp
    have hg_even : ∀ m : ℕ, g (2 * m + 2) =
        ((-1 : ℝ) ^ m * φ ^ (2 * m + 2) / ((2 * m + 2).factorial : ℝ) / φ ^ 2) *
          (sphereHat o v ^ 2) i j := by
      intro m
      simp only [g, hpow_even, Matrix.smul_apply, smul_eq_mul]
      have hpow_split : φ ^ (2 * m + 2) = φ ^ (2 * m) * φ ^ 2 := pow_add _ _ _
      rw [hpow_split]
      field_simp
    have hser' : HasSum g ((NormedSpace.exp (sphereHat o v) i j - g 0) +
        ∑ k ∈ Finset.range 1, g k) := by
      simpa [g] using hser
    have htail : HasSum (fun k : ℕ ↦ g (k + 1))
        (NormedSpace.exp (sphereHat o v) i j - g 0) :=
      (hasSum_nat_add_iff 1).mpr hser'
    have htail_split : HasSum (fun k : ℕ ↦ g (k + 1))
        ((Real.sin φ / φ) * (sphereHat o v) i j +
          ((1 - Real.cos φ) / φ ^ 2) * (sphereHat o v ^ 2) i j) := by
      have hev : HasSum (fun m : ℕ ↦ g ((2 * m) + 1))
          ((Real.sin φ / φ) * (sphereHat o v) i j) := by
        convert hsin using 1
        ext m
        exact hg_odd m
      have hodd : HasSum (fun m : ℕ ↦ g ((2 * m + 1) + 1))
          (((1 - Real.cos φ) / φ ^ 2) * (sphereHat o v ^ 2) i j) := by
        convert hcos_term using 1
        ext m
        rw [show (2 * m + 1) + 1 = 2 * m + 2 by omega]
        exact hg_even m
      exact hev.even_add_odd hodd
    have hdiff_eq := htail.unique htail_split
    simp only [sphereRodriguesMatrix, φ, hφ, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul]
    linarith [hg0]

/-- Geodesic exponential on $S^n$ from base point $o \in S^n$ in direction $v \in T_o S^n$
(Eq. (28)): $\mathrm{Exp}_o(v) = \sin(\varphi) \frac{v}{\|v\|} + \cos(\varphi) o$. -/
noncomputable def sphereExp (o v : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  let φ := ‖v‖
  if φ = 0 then o
  else (Real.sin φ / φ) • v + Real.cos φ • o

@[simp] theorem sphereExp_zero (o : EuclideanSpace ℝ (Fin (n + 1))) :
    sphereExp o 0 = o := by
  simp [sphereExp]

/-- $\exp(\hat{v}) o = \mathrm{Exp}_o(v)$ for $o \in S^n$ and $v \in T_o S^n$ (Eqs. (26)–(28)). -/
theorem sphereRodriguesMatrix_mulVec_base {o v : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : ⟪o, o⟫_ℝ = 1) (hv : ⟪v, o⟫_ℝ = 0) :
    WithLp.toLp 2 (sphereRodriguesMatrix o v *ᵥ o.ofLp) = sphereExp o v := by
  by_cases hv0 : v = 0
  · subst hv0
    ext i
    simp [sphereRodriguesMatrix, sphereExp]
  · set φ := ‖v‖
    have hφ : φ ≠ 0 := norm_ne_zero_iff.mpr hv0
    have hov : ⟪o, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact hv
    have hvv : ⟪v, v⟫_ℝ = φ ^ 2 := real_inner_self_eq_norm_sq v
    have hhat1 : WithLp.toLp 2 (sphereHat o v *ᵥ o.ofLp) = v := sphereHat_apply_base ho hv
    have hhat2 : WithLp.toLp 2 ((sphereHat o v ^ 2) *ᵥ o.ofLp) = (-φ ^ 2) • o := by
      have hsq : sphereHat o v ^ 2 = sphereHat o v * sphereHat o v := sq _
      have hmul : WithLp.toLp 2 ((sphereHat o v * sphereHat o v) *ᵥ o.ofLp) =
          WithLp.toLp 2 (sphereHat o v *ᵥ (WithLp.toLp 2 (sphereHat o v *ᵥ o.ofLp)).ofLp) := by
        ext i; simp [Matrix.mulVec_mulVec]
      rw [hsq, hmul, hhat1, sphereHat_mulVec, hov, hvv]
      module
    have hrew : WithLp.toLp 2 (sphereRodriguesMatrix o v *ᵥ o.ofLp) =
        o + (Real.sin φ / φ) • WithLp.toLp 2 (sphereHat o v *ᵥ o.ofLp) +
          ((1 - Real.cos φ) / φ ^ 2) • WithLp.toLp 2 ((sphereHat o v ^ 2) *ᵥ o.ofLp) := by
      ext i
      simp [sphereRodriguesMatrix, φ, hφ, Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [hrew, hhat1, hhat2]
    simp only [sphereExp, φ, hφ, ↓reduceIte, smul_smul]
    have hc : ((1 - Real.cos φ) / φ ^ 2) * (-φ ^ 2) = Real.cos φ - 1 := by field_simp; ring
    rw [hc]
    module

/-- Geodesic exponential $\mathrm{Exp}_o(v)$ stays on the unit sphere $S^n$ whenever $o \in S^n$
and $v \in T_o S^n$. -/
theorem sphereExp_mem_unitSphere {o v : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : o ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hv : ⟪v, o⟫_ℝ = 0) :
    sphereExp o v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  rw [mem_unitSphere_iff_inner_self_eq_one] at ho ⊢
  by_cases hv0 : v = 0
  · subst hv0; simpa using ho
  · set φ := ‖v‖
    have hφ : φ ≠ 0 := norm_ne_zero_iff.mpr hv0
    have hov : ⟪o, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact hv
    have hvv : ⟪v, v⟫_ℝ = φ ^ 2 := real_inner_self_eq_norm_sq v
    simp only [sphereExp, φ, hφ, ↓reduceIte, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, ho, hv, hov, hvv]
    have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
    calc (Real.sin φ / φ) * ((Real.sin φ / φ) * φ ^ 2 + Real.cos φ * 0) +
          Real.cos φ * ((Real.sin φ / φ) * 0 + Real.cos φ * 1)
        = Real.sin φ ^ 2 + Real.cos φ ^ 2 := by field_simp; linarith [hsc]
      _ = 1 := hsc

/-- Scaled spherical geodesic exponential formula: for every $t \in \mathbb{R}$,
$\mathrm{Exp}_o(t v) = \frac{\sin(t \|v\|)}{\|v\|} v + \cos(t \|v\|) o$ (with the first term
$0$ when $v = 0$). -/
theorem sphereExp_smul_eq (o v : EuclideanSpace ℝ (Fin (n + 1))) (t : ℝ) :
    sphereExp o (t • v) =
      (if v = 0 then 0 else Real.sin (t * ‖v‖) / ‖v‖) • v + Real.cos (t * ‖v‖) • o := by
  by_cases hv : v = 0
  · subst hv; simp [sphereExp]
  · have hφ : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    by_cases ht : t = 0
    · subst ht; simp [sphereExp, hv]
    · have hnorm : ‖t • v‖ = |t| * ‖v‖ := norm_smul t v
      have hne : |t| * ‖v‖ ≠ 0 := mul_ne_zero (abs_ne_zero.mpr ht) hφ
      simp only [sphereExp, hnorm, hne, hv, ↓reduceIte, smul_smul]
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · have habs : |t| = -t := abs_of_neg hlt
        rw [habs, neg_mul, Real.sin_neg, Real.cos_neg]
        have hc : -Real.sin (t * ‖v‖) / -(t * ‖v‖) * t = Real.sin (t * ‖v‖) / ‖v‖ := by
          field_simp
        rw [hc]
      · exact (ht rfl).elim
      · have habs : |t| = t := abs_of_pos hgt
        rw [habs]
        have hc : (Real.sin (t * ‖v‖) / (t * ‖v‖)) * t = Real.sin (t * ‖v‖) / ‖v‖ := by
          field_simp
        rw [hc]

/-- Initial velocity of the spherical geodesic ray:
$\left.\frac{d}{dt}\right|_{t=0} \mathrm{Exp}_o(t v) = v$ (Proposition 2.3). -/
theorem hasDerivAt_sphereExp_smul (o v : EuclideanSpace ℝ (Fin (n + 1))) :
    HasDerivAt (fun t : ℝ ↦ sphereExp o (t • v)) v 0 := by
  have hfn : (fun t : ℝ ↦ sphereExp o (t • v)) =
      fun t : ℝ ↦
        (if v = 0 then 0 else Real.sin (t * ‖v‖) / ‖v‖) • v + Real.cos (t * ‖v‖) • o :=
    funext (sphereExp_smul_eq o v)
  rw [hfn]
  have hlin : HasDerivAt (fun t : ℝ ↦ t * ‖v‖) ‖v‖ 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const ‖v‖
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (t * ‖v‖)) ‖v‖ 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (0 * ‖v‖)).comp (0 : ℝ) hlin
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (t * ‖v‖)) 0 0 := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cos (0 * ‖v‖)).comp (0 : ℝ) hlin
  have hcoeff : HasDerivAt (fun t : ℝ ↦ if v = 0 then (0 : ℝ) else Real.sin (t * ‖v‖) / ‖v‖)
      (if v = 0 then 0 else ‖v‖ / ‖v‖) 0 := by
    by_cases hv : v = 0
    · subst hv; simpa using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    · simp only [hv, ↓reduceIte]
      exact hsin.div_const ‖v‖
  have htot := (hcoeff.smul_const v).add (hcos.smul_const o)
  convert htot using 1
  by_cases hv : v = 0
  · subst hv; simp
  · simp [hv]

/-- On $S^n$, $t \mapsto \mathrm{Exp}_o(t v)$ is a symmetric space homomorphism from
$(\mathbb{R}, \cdot)$ to $(S^n, \cdot)$ for every $o \in S^n$ and $v \in T_o S^n$
(Proposition 2.3). -/
theorem sphereExp_ray_isSymHom {o : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : o ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ⟪v, o⟫_ℝ = 0) :
    IsSymHom (fun t : ℝ ↦
      (⟨sphereExp o (t • v), sphereExp_mem_unitSphere ho
        (by rw [inner_smul_left, RCLike.conj_to_real, hv, mul_zero])⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) := by
  have ho1 : ⟪o, o⟫_ℝ = 1 := (mem_unitSphere_iff_inner_self_eq_one o).mp ho
  have hov : ⟪o, v⟫_ℝ = 0 := by rw [real_inner_comm]; exact hv
  intro s t
  apply Subtype.ext
  change sphereExp o ((2 * s - t) • v) =
    sphereSymMul (sphereExp o (s • v)) (sphereExp o (t • v))
  rw [sphereExp_smul_eq, sphereExp_smul_eq, sphereExp_smul_eq]
  by_cases hv0 : v = 0
  · subst hv0
    simp only [sphereSymMul, ↓reduceIte, norm_zero, mul_zero, Real.cos_zero, zero_smul, zero_add,
      one_smul, ho1]
    module
  · have hφ : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
    have hvv : ⟪v, v⟫_ℝ = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
    simp only [hv0, ↓reduceIte, sphereSymMul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, ho1, hv, hov, hvv]
    have hsin_sub : Real.sin ((2 * s - t) * ‖v‖) =
        Real.sin (s * ‖v‖) * Real.cos ((s - t) * ‖v‖) +
          Real.cos (s * ‖v‖) * Real.sin ((s - t) * ‖v‖) := by
      have h := Real.sin_add (s * ‖v‖) ((s - t) * ‖v‖)
      convert h using 2
      ring
    have hsin_b : Real.sin (t * ‖v‖) =
        Real.sin (s * ‖v‖) * Real.cos ((s - t) * ‖v‖) -
          Real.cos (s * ‖v‖) * Real.sin ((s - t) * ‖v‖) := by
      have h := Real.sin_sub (s * ‖v‖) ((s - t) * ‖v‖)
      convert h using 2
      ring
    have hcos_sub : Real.cos ((2 * s - t) * ‖v‖) =
        Real.cos (s * ‖v‖) * Real.cos ((s - t) * ‖v‖) -
          Real.sin (s * ‖v‖) * Real.sin ((s - t) * ‖v‖) := by
      have h := Real.cos_add (s * ‖v‖) ((s - t) * ‖v‖)
      convert h using 2
      ring
    have hcos_b : Real.cos (t * ‖v‖) =
        Real.cos (s * ‖v‖) * Real.cos ((s - t) * ‖v‖) +
          Real.sin (s * ‖v‖) * Real.sin ((s - t) * ‖v‖) := by
      have h := Real.cos_sub (s * ‖v‖) ((s - t) * ‖v‖)
      convert h using 2
      ring
    have hcos_diff : Real.cos ((s - t) * ‖v‖) =
        Real.cos (t * ‖v‖) * Real.cos (s * ‖v‖) +
          Real.sin (t * ‖v‖) * Real.sin (s * ‖v‖) := by
      have h := Real.cos_sub (s * ‖v‖) (t * ‖v‖)
      convert h using 2 <;> ring
    have hinner_eq :
        (Real.sin (t * ‖v‖) / ‖v‖) * ((Real.sin (s * ‖v‖) / ‖v‖) * ‖v‖ ^ 2 +
            Real.cos (s * ‖v‖) * 0) +
          Real.cos (t * ‖v‖) * ((Real.sin (s * ‖v‖) / ‖v‖) * 0 + Real.cos (s * ‖v‖) * 1) =
        Real.cos ((s - t) * ‖v‖) := by
      rw [hcos_diff]
      field_simp
      ring
    rw [hinner_eq]
    ext i
    simp only [WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [hsin_sub, hsin_b, hcos_sub, hcos_b]
    field_simp
    ring

/-- On $S^n$, $t \mapsto \mathrm{Exp}_o(t v)$ is a pointed symmetric space homomorphism from
$(\mathbb{R}, \cdot, 0)$ to $(S^n, \cdot, o)$ for every $v \in T_o S^n$ (Proposition 2.3). -/
theorem sphereExp_ray_isPointedSymHom {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hv : ⟪v, (northPole n).1⟫_ℝ = 0) :
    IsPointedSymHom (fun t : ℝ ↦
      (⟨sphereExp (northPole n).1 (t • v), sphereExp_mem_unitSphere (northPole n).2
        (by rw [inner_smul_left, RCLike.conj_to_real, hv, mul_zero])⟩ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
  ⟨sphereExp_ray_isSymHom (northPole n).2 hv,
    Subtype.ext (by simp [PointedSymmetricSpace.basepoint])⟩

/-- Concrete `GeodesicExpModel` on the unit sphere $(S^n, \cdot, o)$ given by
$\mathrm{Exp}_o(v) = \sin(\varphi) \frac{v}{\|v\|} + \cos(\varphi) o$
(Section 3.2, Proposition 2.3). -/
noncomputable def sphereGeodesicExpModel (n : ℕ) :
    GeodesicExpModel (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
      (sphereTangentAt (northPole n).1) Subtype.val Subtype.val where
  expMap v :=
    ⟨sphereExp (northPole n).1 v.1, sphereExp_mem_unitSphere (northPole n).2 v.2⟩
  exp_zero := Subtype.ext (sphereExp_zero _)
  ray_isPointedSymHom v := sphereExp_ray_isPointedSymHom v.2
  ray_hasDerivAt_zero v := hasDerivAt_sphereExp_smul (northPole n).1 v.1

private lemma dyadic_zero_of_bound {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : HasDerivAt f 0 0) (hbound : ∀ s : ℝ, |f (2 * s)| ≤ 2 * |f s|) :
    ∀ t : ℝ, f t = 0 := by
  have hpow : ∀ k : ℕ, ∀ u : ℝ, |f ((2 : ℝ) ^ k * u)| ≤ (2 : ℝ) ^ k * |f u| := by
    intro k
    induction k with
    | zero => intro u; simp
    | succ k ih =>
      intro u
      have hrew : (2 : ℝ) ^ (k + 1) * u = 2 * ((2 : ℝ) ^ k * u) := by ring
      rw [hrew]
      calc |f (2 * ((2 : ℝ) ^ k * u))|
          ≤ 2 * |f ((2 : ℝ) ^ k * u)| := hbound _
        _ ≤ 2 * ((2 : ℝ) ^ k * |f u|) := by gcongr; exact ih u
        _ = (2 : ℝ) ^ (k + 1) * |f u| := by ring
  intro t
  by_cases ht : t = 0
  · subst ht; exact hf0
  · have hlim : Filter.Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * |f (t / (2 : ℝ) ^ k)|) Filter.atTop
        (nhds 0) := by
      have hslope := hderiv.tendsto_slope_zero
      have hseq : Filter.Tendsto (fun k : ℕ ↦ t / (2 : ℝ) ^ k) Filter.atTop
          (nhdsWithin 0 {0}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, Filter.Eventually.of_forall fun k ↦ div_ne_zero ht (pow_ne_zero k two_ne_zero)⟩
        simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
      have hcomp := (hslope.comp hseq).norm
      have hmul := Filter.Tendsto.const_mul |t| hcomp
      simp only [norm_zero, mul_zero] at hmul
      refine hmul.congr fun k ↦ ?_
      simp only [Function.comp_apply, zero_add, hf0, sub_zero, smul_eq_mul, Real.norm_eq_abs,
        abs_mul, abs_inv, abs_div]
      have h2k : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos zero_lt_two k
      rw [abs_of_pos h2k]
      have ht_ne : |t| ≠ 0 := abs_ne_zero.mpr ht
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := ne_of_gt h2k
      field_simp
    have hle : ∀ k : ℕ, |f t| ≤ (2 : ℝ) ^ k * |f (t / (2 : ℝ) ^ k)| := by
      intro k
      have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
      have hrew : t = (2 : ℝ) ^ k * (t / (2 : ℝ) ^ k) := by field_simp
      conv_lhs => rw [hrew]
      exact hpow k (t / (2 : ℝ) ^ k)
    have habs0 : |f t| ≤ 0 := le_of_tendsto_of_tendsto tendsto_const_nhds hlim
      (Filter.Eventually.of_forall hle)
    exact abs_nonpos_iff.mp habs0

private lemma one_of_quad_doubling {p : ℝ → ℝ} (hp0 : p 0 = 1) (hp_cont : ContinuousAt p 0)
    (hp_sq : ∀ t : ℝ, p t ^ 2 = 1) (hp_dbl : ∀ s : ℝ, p (2 * s) = 2 * p s ^ 2 - 1) :
    ∀ t : ℝ, p t = 1 := by
  have hpow : ∀ k : ℕ, ∀ u : ℝ, p u = 1 → p ((2 : ℝ) ^ k * u) = 1 := by
    intro k
    induction k with
    | zero => intro u hu; simpa using hu
    | succ k ih =>
      intro u hu
      have hrew : (2 : ℝ) ^ (k + 1) * u = 2 * ((2 : ℝ) ^ k * u) := by ring
      rw [hrew, hp_dbl, ih u hu]
      ring
  intro t
  have hlim : Filter.Tendsto (fun k : ℕ ↦ p (t / (2 : ℝ) ^ k)) Filter.atTop (nhds 1) := by
    rw [← hp0]
    refine hp_cont.tendsto.comp ?_
    simpa using tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  have hev : ∀ᶠ k : ℕ in Filter.atTop, (1 / 2 : ℝ) < p (t / (2 : ℝ) ^ k) :=
    hlim.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨k, hk⟩ := hev.exists
  have hsqk := hp_sq (t / (2 : ℝ) ^ k)
  have hpk : p (t / (2 : ℝ) ^ k) = 1 := by nlinarith
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k two_ne_zero
  have hrew : t = (2 : ℝ) ^ k * (t / (2 : ℝ) ^ k) := by field_simp
  rw [hrew]
  exact hpow k (t / (2 : ℝ) ^ k) hpk

/-- Proposition 2.3 (Uniqueness on $S^n$): Any pointed symmetric space homomorphism
$\gamma : (\mathbb{R}, \cdot, 0) \to (S^n, \cdot, o)$ with initial velocity
$\left.\frac{d}{dt}\right|_{t=0} \gamma(t) = v$ coincides with the spherical geodesic
exponential $\gamma(t) = \mathrm{Exp}_o(t v)$ for all $t \in \mathbb{R}$. -/
theorem unique_sphere_pointedSymHom_of_deriv {n : ℕ}
    {γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1}
    {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hhom : IsPointedSymHom γ)
    (hderiv : HasDerivAt (fun t : ℝ ↦ (γ t).1) v 0) :
    ∀ t : ℝ, (γ t).1 = sphereExp (northPole n).1 (t • v) := by
  let o : EuclideanSpace ℝ (Fin (n + 1)) := (northPole n).1
  have ho : ⟪o, o⟫_ℝ = 1 := (mem_unitSphere_iff_inner_self_eq_one o).mp (northPole n).2
  have h0 : (γ 0).1 = o := congrArg Subtype.val hhom.2
  have hnorm_sq : ∀ t : ℝ, ⟪(γ t).1, (γ t).1⟫_ℝ = 1 := fun t ↦
    (mem_unitSphere_iff_inner_self_eq_one (γ t).1).mp (γ t).2
  have hderiv_inner : ∀ z : EuclideanSpace ℝ (Fin (n + 1)),
      HasDerivAt (fun t : ℝ ↦ ⟪(γ t).1, z⟫_ℝ) ⟪v, z⟫_ℝ 0 := fun z ↦ by
    simpa using hderiv.inner ℝ (hasDerivAt_const (0 : ℝ) z)
  have hcomm : ∀ x y : EuclideanSpace ℝ (Fin (n + 1)), ⟪x, y⟫_ℝ = ⟪y, x⟫_ℝ :=
    fun x y ↦ (real_inner_comm x y).symm
  have hv_orth : ⟪v, o⟫_ℝ = 0 := by
    have hinner_deriv : HasDerivAt (fun t : ℝ ↦ ⟪(γ t).1, (γ t).1⟫_ℝ) (⟪o, v⟫_ℝ + ⟪v, o⟫_ℝ) 0 := by
      simpa [h0] using hderiv.inner ℝ hderiv
    have hconst : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
    have hinner_eq : (fun t : ℝ ↦ ⟪(γ t).1, (γ t).1⟫_ℝ) = fun _ : ℝ ↦ (1 : ℝ) :=
      funext hnorm_sq
    rw [hinner_eq] at hinner_deriv
    have heq0 := hinner_deriv.unique hconst
    rw [hcomm o v] at heq0
    linarith
  have hdbl : ∀ s : ℝ, (γ (2 * s)).1 = (2 * ⟪(γ s).1, o⟫_ℝ) • (γ s).1 - o := fun s ↦ by
    have h := congrArg Subtype.val (hhom.1 s 0)
    rw [real_symMul_eq, sub_zero] at h
    change (γ (2 * s)).1 = sphereSymMul (γ s).1 (γ 0).1 at h
    rw [h, h0, sphereSymMul]
  have horth_vanish : ∀ w : EuclideanSpace ℝ (Fin (n + 1)),
      ⟪w, o⟫_ℝ = 0 → ⟪w, v⟫_ℝ = 0 → ∀ t : ℝ, ⟪(γ t).1, w⟫_ℝ = 0 := by
    intro w hwo hwv
    refine dyadic_zero_of_bound ?_ ?_ ?_
    · rw [h0, hcomm o w]
      exact hwo
    · have hd := hderiv_inner w
      rw [hcomm v w, hwv] at hd
      exact hd
    · intro s
      rw [hdbl s, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hcomm o w, hwo,
        sub_zero, abs_mul, abs_mul, Nat.abs_ofNat]
      have hcs : |⟪(γ s).1, o⟫_ℝ| ≤ 1 := by
        have hγs : ‖(γ s).1‖ = 1 := by simp
        have ho_norm : ‖o‖ = 1 := by simp [o]
        calc |⟪(γ s).1, o⟫_ℝ|
            ≤ ‖(γ s).1‖ * ‖o‖ := abs_real_inner_le_norm _ _
          _ = 1 * 1 := by rw [hγs, ho_norm]
          _ = 1 := one_mul 1
      calc 2 * |⟪(γ s).1, o⟫_ℝ| * |⟪(γ s).1, w⟫_ℝ|
          ≤ 2 * 1 * |⟪(γ s).1, w⟫_ℝ| := by gcongr
        _ = 2 * |⟪(γ s).1, w⟫_ℝ| := by ring
  by_cases hv0 : v = 0
  · subst hv0
    intro t
    rw [smul_zero, sphereExp_zero]
    let c : ℝ → ℝ := fun s ↦ ⟪(γ s).1, o⟫_ℝ
    have hc_decomp : ∀ s : ℝ, (γ s).1 = c s • o := by
      intro s
      let w := (γ s).1 - c s • o
      have hwo : ⟪w, o⟫_ℝ = 0 := by
        simp only [w, c, inner_sub_left, inner_smul_left, RCLike.conj_to_real, ho]
        ring
      have hw0 : ⟪(γ s).1, w⟫_ℝ = 0 := horth_vanish w hwo (inner_zero_right w) s
      have hww : ⟪w, w⟫_ℝ = 0 := by
        calc ⟪w, w⟫_ℝ
            = ⟪(γ s).1 - c s • o, w⟫_ℝ := rfl
          _ = ⟪(γ s).1, w⟫_ℝ - c s * ⟪o, w⟫_ℝ := by
            rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real]
          _ = 0 - c s * 0 := by rw [hw0, hcomm o w, hwo]
          _ = 0 := by ring
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hww)
    have hc1 : ∀ s : ℝ, c s = 1 := one_of_quad_doubling
      (by simp only [c, h0, ho])
      ((hderiv_inner o).continuousAt)
      (fun s ↦ by
        have hn := hnorm_sq s
        rw [hc_decomp s, inner_smul_left, inner_smul_right, RCLike.conj_to_real, ho] at hn
        linarith)
      (fun s ↦ by
        simp only [c]
        rw [hdbl s, inner_sub_left, inner_smul_left, RCLike.conj_to_real, ho]
        ring)
    rw [hc_decomp t, hc1 t, one_smul]
  · set φ := ‖v‖
    have hφ : 0 < φ := norm_pos_iff.mpr hv0
    have hφ_ne : φ ≠ 0 := ne_of_gt hφ
    let u : EuclideanSpace ℝ (Fin (n + 1)) := φ⁻¹ • v
    have hu_norm : ⟪u, u⟫_ℝ = 1 := by
      simp only [u, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, φ]
      field_simp
    have hu_orth : ⟪u, o⟫_ℝ = 0 := by
      simp only [u, inner_smul_left, RCLike.conj_to_real, hv_orth, mul_zero]
    have ho_u : ⟪o, u⟫_ℝ = 0 := by
      rw [hcomm o u]
      exact hu_orth
    let c : ℝ → ℝ := fun s ↦ ⟪(γ s).1, o⟫_ℝ
    let sn : ℝ → ℝ := fun s ↦ ⟪(γ s).1, u⟫_ℝ
    have hdecomp : ∀ s : ℝ, (γ s).1 = c s • o + sn s • u := by
      intro s
      let w := (γ s).1 - (c s • o + sn s • u)
      have hwo : ⟪w, o⟫_ℝ = 0 := by
        simp only [w, c, sn, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
          ho, hu_orth]
        ring
      have hwu : ⟪w, u⟫_ℝ = 0 := by
        simp only [w, c, sn, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
          ho_u, hu_norm]
        ring
      have hwv : ⟪w, v⟫_ℝ = 0 := by
        have hv_eq : v = φ • u := by
          simp only [u, smul_smul, mul_inv_cancel₀ hφ_ne, one_smul]
        rw [hv_eq, inner_smul_right, hwu, mul_zero]
      have hw0 : ⟪(γ s).1, w⟫_ℝ = 0 := horth_vanish w hwo hwv s
      have hww : ⟪w, w⟫_ℝ = 0 := by
        calc ⟪w, w⟫_ℝ
            = ⟪(γ s).1 - (c s • o + sn s • u), w⟫_ℝ := rfl
          _ = ⟪(γ s).1, w⟫_ℝ - (c s * ⟪o, w⟫_ℝ + sn s * ⟪u, w⟫_ℝ) := by
            rw [inner_sub_left, inner_add_left, inner_smul_left, inner_smul_left,
              RCLike.conj_to_real, RCLike.conj_to_real]
          _ = 0 - (c s * 0 + sn s * 0) := by rw [hw0, hcomm o w, hwo, hcomm u w, hwu]
          _ = 0 := by ring
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hww)
    have hcs_sq : ∀ s : ℝ, c s ^ 2 + sn s ^ 2 = 1 := fun s ↦ by
      have hn := hnorm_sq s
      rw [hdecomp s] at hn
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real] at hn
      rw [ho, hu_norm, hu_orth, ho_u] at hn
      linarith
    have hc_dbl : ∀ s : ℝ, c (2 * s) = c s ^ 2 - sn s ^ 2 := fun s ↦ by
      have h1 : c (2 * s) = 2 * c s ^ 2 - 1 := by
        simp only [c]
        rw [hdbl s, inner_sub_left, inner_smul_left, RCLike.conj_to_real, ho]
        ring
      linarith [hcs_sq s]
    have hsn_dbl : ∀ s : ℝ, sn (2 * s) = 2 * sn s * c s := fun s ↦ by
      simp only [sn, c]
      rw [hdbl s, inner_sub_left, inner_smul_left, RCLike.conj_to_real, ho_u]
      ring
    have hc0 : c 0 = 1 := by simp only [c, h0, ho]
    have hsn0 : sn 0 = 0 := by
      dsimp [sn]
      rw [h0, ho_u]
    have hc_deriv : HasDerivAt c 0 0 := by
      simpa [c, hv_orth] using hderiv_inner o
    have hsn_deriv : HasDerivAt sn φ 0 := by
      have hd := hderiv_inner u
      have hvu : ⟪v, u⟫_ℝ = φ := by
        simp only [u, inner_smul_right, real_inner_self_eq_norm_sq, φ]
        field_simp
      rwa [hvu] at hd
    let δ : ℝ → ℝ := fun s ↦ c s * Real.sin (s * φ) - sn s * Real.cos (s * φ)
    have hlin : HasDerivAt (fun s : ℝ ↦ s * φ) φ 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const φ
    have hsin_d : HasDerivAt (fun s : ℝ ↦ Real.sin (s * φ)) φ 0 := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (0 * φ)).comp (0 : ℝ) hlin
    have hcos_d : HasDerivAt (fun s : ℝ ↦ Real.cos (s * φ)) 0 0 := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (0 * φ)).comp (0 : ℝ) hlin
    have hδ0 : δ 0 = 0 := by simp [δ, hc0, hsn0]
    have hδ_deriv : HasDerivAt δ 0 0 := by
      have hd := (hc_deriv.mul hsin_d).sub (hsn_deriv.mul hcos_d)
      convert hd using 1
      simp [hc0, hsn0]
    have hδ_zero : ∀ t : ℝ, δ t = 0 := by
      refine dyadic_zero_of_bound hδ0 hδ_deriv fun s ↦ ?_
      have hsin2 : Real.sin (2 * s * φ) = 2 * Real.sin (s * φ) * Real.cos (s * φ) := by
        have h := Real.sin_two_mul (s * φ)
        convert h using 2
        ring
      have hcos2 : Real.cos (2 * s * φ) = Real.cos (s * φ) ^ 2 - Real.sin (s * φ) ^ 2 := by
        have h := Real.cos_two_mul (s * φ)
        have hsc := Real.cos_sq_add_sin_sq (s * φ)
        have harg : 2 * (s * φ) = 2 * s * φ := by ring
        rw [harg] at h
        linarith
      have hδ2 : δ (2 * s) =
          2 * (c s * Real.cos (s * φ) + sn s * Real.sin (s * φ)) * δ s := by
        simp only [δ, hc_dbl, hsn_dbl, hsin2, hcos2]
        ring
      rw [hδ2, abs_mul, abs_mul, Nat.abs_ofNat]
      have hrot_sq : (c s * Real.cos (s * φ) + sn s * Real.sin (s * φ)) ^ 2 ≤ 1 := by
        have h1 : (c s * Real.cos (s * φ) + sn s * Real.sin (s * φ)) ^ 2 + δ s ^ 2 = 1 := by
          simp only [δ]
          have hsc := Real.sin_sq_add_cos_sq (s * φ)
          calc (c s * Real.cos (s * φ) + sn s * Real.sin (s * φ)) ^ 2 +
                  (c s * Real.sin (s * φ) - sn s * Real.cos (s * φ)) ^ 2
              = (c s ^ 2 + sn s ^ 2) * (Real.sin (s * φ) ^ 2 + Real.cos (s * φ) ^ 2) := by ring
            _ = 1 * 1 := by rw [hcs_sq s, hsc]
            _ = 1 := one_mul 1
        nlinarith [sq_nonneg (δ s)]
      have hrot_abs : |c s * Real.cos (s * φ) + sn s * Real.sin (s * φ)| ≤ 1 := by
        nlinarith [sq_abs (c s * Real.cos (s * φ) + sn s * Real.sin (s * φ)),
          abs_nonneg (c s * Real.cos (s * φ) + sn s * Real.sin (s * φ))]
      calc 2 * |c s * Real.cos (s * φ) + sn s * Real.sin (s * φ)| * |δ s|
          ≤ 2 * 1 * |δ s| := by gcongr
        _ = 2 * |δ s| := by ring
    let p : ℝ → ℝ := fun s ↦ c s * Real.cos (s * φ) + sn s * Real.sin (s * φ)
    have hp1 : ∀ t : ℝ, p t = 1 := one_of_quad_doubling
      (by simp [p, hc0, hsn0])
      (((hc_deriv.mul hcos_d).add (hsn_deriv.mul hsin_d)).continuousAt)
      (fun s ↦ by
        have h1 : p s ^ 2 + δ s ^ 2 = 1 := by
          simp only [p, δ]
          have hsc := Real.sin_sq_add_cos_sq (s * φ)
          calc (c s * Real.cos (s * φ) + sn s * Real.sin (s * φ)) ^ 2 +
                  (c s * Real.sin (s * φ) - sn s * Real.cos (s * φ)) ^ 2
              = (c s ^ 2 + sn s ^ 2) * (Real.sin (s * φ) ^ 2 + Real.cos (s * φ) ^ 2) := by ring
            _ = 1 * 1 := by rw [hcs_sq s, hsc]
            _ = 1 := one_mul 1
        rw [hδ_zero s] at h1
        linarith)
      (fun s ↦ by
        have hsin2 : Real.sin (2 * s * φ) = 2 * Real.sin (s * φ) * Real.cos (s * φ) := by
          have h := Real.sin_two_mul (s * φ); convert h using 2; ring
        have hcos2 : Real.cos (2 * s * φ) = Real.cos (s * φ) ^ 2 - Real.sin (s * φ) ^ 2 := by
          have h := Real.cos_two_mul (s * φ)
          have hsc := Real.cos_sq_add_sin_sq (s * φ)
          have harg : 2 * (s * φ) = 2 * s * φ := by ring
          rw [harg] at h
          linarith
        have h1 : p (2 * s) = p s ^ 2 - δ s ^ 2 := by
          simp only [p, δ, hc_dbl, hsn_dbl, hsin2, hcos2]
          ring
        have h2 : p s ^ 2 + δ s ^ 2 = 1 := by
          simp only [p, δ]
          have hsc := Real.sin_sq_add_cos_sq (s * φ)
          calc (c s * Real.cos (s * φ) + sn s * Real.sin (s * φ)) ^ 2 +
                  (c s * Real.sin (s * φ) - sn s * Real.cos (s * φ)) ^ 2
              = (c s ^ 2 + sn s ^ 2) * (Real.sin (s * φ) ^ 2 + Real.cos (s * φ) ^ 2) := by ring
            _ = 1 * 1 := by rw [hcs_sq s, hsc]
            _ = 1 := one_mul 1
        linarith)
    intro t
    have hc_eq : c t = Real.cos (t * φ) := by
      have h1 := hp1 t
      have h2 := hδ_zero t
      have hsc := Real.sin_sq_add_cos_sq (t * φ)
      calc c t = c t * (Real.sin (t * φ) ^ 2 + Real.cos (t * φ) ^ 2) := by rw [hsc, mul_one]
        _ = p t * Real.cos (t * φ) + δ t * Real.sin (t * φ) := by dsimp [p, δ]; ring
        _ = 1 * Real.cos (t * φ) + 0 * Real.sin (t * φ) := by rw [h1, h2]
        _ = Real.cos (t * φ) := by ring
    have hsn_eq : sn t = Real.sin (t * φ) := by
      have h1 := hp1 t
      have h2 := hδ_zero t
      have hsc := Real.sin_sq_add_cos_sq (t * φ)
      calc sn t = sn t * (Real.sin (t * φ) ^ 2 + Real.cos (t * φ) ^ 2) := by rw [hsc, mul_one]
        _ = p t * Real.sin (t * φ) - δ t * Real.cos (t * φ) := by dsimp [p, δ]; ring
        _ = 1 * Real.sin (t * φ) - 0 * Real.cos (t * φ) := by rw [h1, h2]
        _ = Real.sin (t * φ) := by ring
    rw [hdecomp t, hc_eq, hsn_eq, sphereExp_smul_eq]
    simp only [hv0, ↓reduceIte, o, u, φ, smul_smul, add_comm, div_eq_mul_inv]

/-- Geodesic midpoint identity on $S^n$ (Algorithm 5, line 543): for $o \in S^n$,
$\theta \in T_o S^n$ with $0 < \|\theta\| < \pi$,
$\frac{\mathrm{Exp}_o(\theta) + o}{\|\mathrm{Exp}_o(\theta) + o\|} = \mathrm{Exp}_o(\theta / 2)$. -/
theorem sphereMidpoint_eq_exp_half {o θ : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : ⟪o, o⟫_ℝ = 1) (hθ : ⟪θ, o⟫_ℝ = 0) (hpos : 0 < ‖θ‖) (hlt : ‖θ‖ < Real.pi) :
    ‖sphereExp o θ + o‖⁻¹ • (sphereExp o θ + o) = sphereExp o ((2 : ℝ)⁻¹ • θ) := by
  have hφ : ‖θ‖ ≠ 0 := ne_of_gt hpos
  have hhalf_norm : ‖(2 : ℝ)⁻¹ • θ‖ = ‖θ‖ / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    ring
  have hhalf_ne : ‖θ‖ / 2 ≠ 0 := div_ne_zero hφ two_ne_zero
  have hoθ : ⟪o, θ⟫_ℝ = 0 := by rw [real_inner_comm]; exact hθ
  have hθθ : ⟪θ, θ⟫_ℝ = ‖θ‖ ^ 2 := real_inner_self_eq_norm_sq θ
  have hcos_pos : 0 < Real.cos (‖θ‖ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsum_norm_sq : ‖sphereExp o θ + o‖ ^ 2 = (2 * Real.cos (‖θ‖ / 2)) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sphereExp, hφ, ↓reduceIte, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, ho, hθ, hoθ, hθθ]
    have hcos_dbl : Real.cos ‖θ‖ = 2 * Real.cos (‖θ‖ / 2) ^ 2 - 1 := by
      have h := Real.cos_two_mul (‖θ‖ / 2)
      ring_nf at h ⊢
      linarith
    have hsc : Real.sin ‖θ‖ ^ 2 + Real.cos ‖θ‖ ^ 2 = 1 := Real.sin_sq_add_cos_sq ‖θ‖
    calc ((Real.sin ‖θ‖ / ‖θ‖) * ((Real.sin ‖θ‖ / ‖θ‖) * ‖θ‖ ^ 2 + Real.cos ‖θ‖ * 0 + 0) +
            Real.cos ‖θ‖ * (Real.sin ‖θ‖ / ‖θ‖ * 0 + Real.cos ‖θ‖ * 1 + 1)) +
          (Real.sin ‖θ‖ / ‖θ‖ * 0 + Real.cos ‖θ‖ * 1 + 1)
        = (Real.sin ‖θ‖ ^ 2 + Real.cos ‖θ‖ ^ 2) + 2 * Real.cos ‖θ‖ + 1 := by field_simp; ring
      _ = 1 + 2 * (2 * Real.cos (‖θ‖ / 2) ^ 2 - 1) + 1 := by rw [hsc, hcos_dbl]
      _ = (2 * Real.cos (‖θ‖ / 2)) ^ 2 := by ring
  have hsum_norm : ‖sphereExp o θ + o‖ = 2 * Real.cos (‖θ‖ / 2) := by
    have h1 : 0 ≤ ‖sphereExp o θ + o‖ := norm_nonneg _
    have h2 : 0 ≤ 2 * Real.cos (‖θ‖ / 2) := by linarith
    nlinarith
  rw [hsum_norm]
  simp only [sphereExp, hφ, hhalf_norm, hhalf_ne, ↓reduceIte, smul_add, smul_smul]
  have hsin_dbl : Real.sin ‖θ‖ = 2 * Real.sin (‖θ‖ / 2) * Real.cos (‖θ‖ / 2) := by
    have h := Real.sin_two_mul (‖θ‖ / 2)
    ring_nf at h ⊢
    linarith
  have hcos_dbl : Real.cos ‖θ‖ = 2 * Real.cos (‖θ‖ / 2) ^ 2 - 1 := by
    have h := Real.cos_two_mul (‖θ‖ / 2)
    ring_nf at h ⊢
    linarith
  have hc1 : (2 * Real.cos (‖θ‖ / 2))⁻¹ * (Real.sin ‖θ‖ / ‖θ‖) =
      Real.sin (‖θ‖ / 2) / (‖θ‖ / 2) * 2⁻¹ := by
    rw [hsin_dbl]
    have hc : Real.cos (‖θ‖ / 2) ≠ 0 := ne_of_gt hcos_pos
    field_simp
  have hc2 : (2 * Real.cos (‖θ‖ / 2))⁻¹ * Real.cos ‖θ‖ + (2 * Real.cos (‖θ‖ / 2))⁻¹ =
      Real.cos (‖θ‖ / 2) := by
    rw [hcos_dbl]
    have hc : Real.cos (‖θ‖ / 2) ≠ 0 := ne_of_gt hcos_pos
    field_simp
    ring
  rw [add_assoc, ← add_smul, hc1, hc2]

end SphereLieTripleAndExp

section CanonicalSphericalIntegrator

variable {n s : ℕ}

/-- Inverse parallel transport $\Gamma_\theta^{-1} v = v - 2 s s^T v$ along the geodesic from
$o$ to $\mathrm{Exp}_o(\theta)$ via midpoint $s = \mathrm{Exp}_o(\theta / 2)$ (Algorithm 5,
line 545). -/
noncomputable def sphereParallelTransportInv (mid v : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  v - (2 * ⟪mid, v⟫_ℝ) • mid

/-- $\Gamma_\theta^{-1}$ maps tangent vectors at $\mathrm{Exp}_o(\theta)$ into $T_o S^n$ when
$s = \mathrm{Exp}_o(\theta / 2)$ (Section 3.2). -/
theorem sphereParallelTransportInv_mem_tangent {o θ v : EuclideanSpace ℝ (Fin (n + 1))}
    (ho : ⟪o, o⟫_ℝ = 1) (hθ : ⟪θ, o⟫_ℝ = 0) (hv : ⟪v, sphereExp o θ⟫_ℝ = 0) :
    ⟪sphereParallelTransportInv (sphereExp o ((2 : ℝ)⁻¹ • θ)) v, o⟫_ℝ = 0 := by
  by_cases hθ0 : θ = 0
  · subst hθ0
    simp only [smul_zero, sphereExp_zero, sphereParallelTransportInv, inner_sub_left,
      inner_smul_left, RCLike.conj_to_real, ho]
    rw [sphereExp_zero] at hv
    rw [real_inner_comm] at hv
    rw [real_inner_comm]
    linarith
  · have hφ : ‖θ‖ ≠ 0 := norm_ne_zero_iff.mpr hθ0
    have hhalf_norm : ‖(2 : ℝ)⁻¹ • θ‖ = ‖θ‖ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      ring
    have hhalf_ne : ‖θ‖ / 2 ≠ 0 := div_ne_zero hφ two_ne_zero
    have hcomm_vo : ⟪v, o⟫_ℝ = ⟪o, v⟫_ℝ := (real_inner_comm v o).symm
    have hcomm_vθ : ⟪v, θ⟫_ℝ = ⟪θ, v⟫_ℝ := (real_inner_comm v θ).symm
    have hv_eq : (Real.sin ‖θ‖ / ‖θ‖) * ⟪θ, v⟫_ℝ + Real.cos ‖θ‖ * ⟪o, v⟫_ℝ = 0 := by
      have hv' := hv
      simp only [sphereExp, hφ, ↓reduceIte, inner_add_right, inner_smul_right] at hv'
      rw [hcomm_vθ, hcomm_vo] at hv'
      exact hv'
    have hs_inner_o : ⟪sphereExp o ((2 : ℝ)⁻¹ • θ), o⟫_ℝ = Real.cos (‖θ‖ / 2) := by
      simp only [sphereExp, hhalf_norm, hhalf_ne, ↓reduceIte, inner_add_left, inner_smul_left,
        RCLike.conj_to_real, ho, hθ]
      ring
    have hs_inner_v : ⟪sphereExp o ((2 : ℝ)⁻¹ • θ), v⟫_ℝ =
        (Real.sin (‖θ‖ / 2) / (‖θ‖ / 2) * 2⁻¹) * ⟪θ, v⟫_ℝ + Real.cos (‖θ‖ / 2) * ⟪o, v⟫_ℝ := by
      simp only [sphereExp, hhalf_norm, hhalf_ne, ↓reduceIte, inner_add_left, inner_smul_left,
        RCLike.conj_to_real]
      ring
    simp only [sphereParallelTransportInv, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      hs_inner_o, hs_inner_v, hcomm_vo]
    have hsin_dbl : Real.sin ‖θ‖ = 2 * Real.sin (‖θ‖ / 2) * Real.cos (‖θ‖ / 2) := by
      have h := Real.sin_two_mul (‖θ‖ / 2); ring_nf at h ⊢; linarith
    have hcos_dbl : Real.cos ‖θ‖ = 2 * Real.cos (‖θ‖ / 2) ^ 2 - 1 := by
      have h := Real.cos_two_mul (‖θ‖ / 2); ring_nf at h ⊢; linarith
    have hcoeff_sin : 2 * Real.cos (‖θ‖ / 2) * (Real.sin (‖θ‖ / 2) / (‖θ‖ / 2) * 2⁻¹) =
        Real.sin ‖θ‖ / ‖θ‖ := by
      rw [hsin_dbl]
      field_simp
    have hcoeff_cos : 1 - 2 * Real.cos (‖θ‖ / 2) * Real.cos (‖θ‖ / 2) = -Real.cos ‖θ‖ := by
      rw [hcos_dbl]
      ring
    calc ⟪o, v⟫_ℝ -
          2 * ((Real.sin (‖θ‖ / 2) / (‖θ‖ / 2) * 2⁻¹) * ⟪θ, v⟫_ℝ +
              Real.cos (‖θ‖ / 2) * ⟪o, v⟫_ℝ) * Real.cos (‖θ‖ / 2)
        = (1 - 2 * Real.cos (‖θ‖ / 2) * Real.cos (‖θ‖ / 2)) * ⟪o, v⟫_ℝ -
            (2 * Real.cos (‖θ‖ / 2) * (Real.sin (‖θ‖ / 2) / (‖θ‖ / 2) * 2⁻¹)) * ⟪θ, v⟫_ℝ := by ring
      _ = -((Real.sin ‖θ‖ / ‖θ‖) * ⟪θ, v⟫_ℝ + Real.cos ‖θ‖ * ⟪o, v⟫_ℝ) := by
          rw [hcoeff_sin, hcoeff_cos]; ring
      _ = 0 := by rw [hv_eq, neg_zero]

/-- Stage equations for Canonical Spherical Integrator (CSI, Algorithm 5, `alg:CSI`):
for each stage $i = 1, \dots, r$,
$\theta_i = \sum_{j=1}^r a_{i,j} \tilde{K}_j \in T_{y_\ell} S^n$,
$K_i = h F(y_\ell)$ if $\|\theta_i\| = 0$ else
$\Gamma_{\theta_i}^{-1}(h F(\mathrm{Exp}_{y_\ell}(\theta_i)))$ with
$s = \mathrm{Exp}_{y_\ell}(\theta_i / 2)$, and
$\tilde{K}_i = \mathrm{dExp}_{\theta_i}^{-1}(K_i)$. -/
def IsCSIStageSolution (B : ButcherTableau s) (h : ℝ)
    (F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)))
    (y : EuclideanSpace ℝ (Fin (n + 1)))
    (K_tilde : Fin s → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ∀ i : Fin s,
    let θ_i := ∑ j : Fin s, B.matrix i j • K_tilde j
    let s_i := sphereExp y ((2 : ℝ)⁻¹ • θ_i)
    let K_i := if ‖θ_i‖ = 0 then h • F y
      else sphereParallelTransportInv s_i (h • F (sphereExp y θ_i))
    K_tilde i = sphereDExpInv θ_i K_i

/-- Single step $y_\ell \mapsto y_{\ell+1}$ of Canonical Spherical Integrator (`alg:CSI`,
Algorithm 5, lines 548–550): $\theta = \sum_{j=1}^r b_j \tilde{K}_j$,
$y_{\ell+1} = \mathrm{Exp}_{y_\ell}(\theta)$. -/
noncomputable def csiStep (B : ButcherTableau s)
    (y : EuclideanSpace ℝ (Fin (n + 1)))
    (K_tilde : Fin s → EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  sphereExp y (∑ j : Fin s, B.weights j • K_tilde j)

/-- Exact manifold preservation of CSI (Algorithm 5, `alg:CSI`): if $y_\ell \in S^n$ and every
stage vector $\tilde{K}_j \in T_{y_\ell} S^n$, then $y_{\ell+1} = \mathrm{csiStep}(B, y_\ell,
\tilde{K}) \in S^n$, i.e. $\|y_{\ell+1}\| = 1$. -/
theorem csiStep_mem_unitSphere (B : ButcherTableau s)
    {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    {K_tilde : Fin s → EuclideanSpace ℝ (Fin (n + 1))}
    (hK : ∀ j : Fin s, ⟪K_tilde j, y⟫_ℝ = 0) :
    csiStep B y K_tilde ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := by
  refine sphereExp_mem_unitSphere hy ?_
  simp only [sum_inner, inner_smul_left, RCLike.conj_to_real]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [hK j, mul_zero]

/-- Tangent invariance of CSI stage updates: if $y_\ell \in S^n$ and $F$ is a tangent vector
field on $S^n$ ($\langle F(x), x\rangle = 0$ for all $x \in S^n$), then any stage solution
$\tilde{K}$ satisfies $\tilde{K}_i \in T_{y_\ell} S^n$ for all $i$. -/
theorem IsCSIStageSolution.mem_tangent {B : ButcherTableau s} {h : ℝ}
    {F : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))}
    (hF : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ⟪F x, x⟫_ℝ = 0)
    {y : EuclideanSpace ℝ (Fin (n + 1))}
    (hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    {K_tilde : Fin s → EuclideanSpace ℝ (Fin (n + 1))}
    (hsol : IsCSIStageSolution B h F y K_tilde)
    (hθ : ∀ i : Fin s, ⟪∑ j : Fin s, B.matrix i j • K_tilde j, y⟫_ℝ = 0) (i : Fin s) :
    ⟪K_tilde i, y⟫_ℝ = 0 := by
  have hy1 : ⟪y, y⟫_ℝ = 1 := (mem_unitSphere_iff_inner_self_eq_one y).mp hy
  have hi := hsol i
  dsimp only at hi
  set θ_i := ∑ j : Fin s, B.matrix i j • K_tilde j
  have hθ_i : ⟪θ_i, y⟫_ℝ = 0 := hθ i
  set K_i := if ‖θ_i‖ = 0 then h • F y
    else sphereParallelTransportInv (sphereExp y ((2 : ℝ)⁻¹ • θ_i)) (h • F (sphereExp y θ_i))
  have hK_i : ⟪K_i, y⟫_ℝ = 0 := by
    dsimp only [K_i]
    split_ifs with hnorm
    · rw [inner_smul_left, RCLike.conj_to_real, hF y hy, mul_zero]
    · refine sphereParallelTransportInv_mem_tangent hy1 hθ_i ?_
      rw [inner_smul_left, RCLike.conj_to_real,
        hF (sphereExp y θ_i) (sphereExp_mem_unitSphere hy hθ_i), mul_zero]
  rw [hi]
  dsimp only [sphereDExpInv]
  split_ifs with hnorm
  · exact hK_i
  · simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hK_i, hθ_i]
    ring

end CanonicalSphericalIntegrator

end Papers.arxiv_2308_16012
