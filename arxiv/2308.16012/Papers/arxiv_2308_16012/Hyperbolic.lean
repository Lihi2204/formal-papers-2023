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
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta
public import Papers.arxiv_2308_16012.LieGroup
public import Papers.arxiv_2308_16012.SymmetricSpace

import Mathlib.Basic.Real.Basic

/-!
# Symmetric Space Structure and Canonical Hyperbolic Integrator (CHI) on $H^n$

This module formalizes Section 3.3 (`sec:hyperbolic`) of Hans Munthe-Kaas, *Geometric integration
on symmetric spaces* (`arXiv:2308.16012v1`):

1. **Hyperboloid model $H^n \subset \mathbb{R}^{n+1}$ and Minkowski inner product** (Eq. (29)):
   - Signature matrix $J = \mathrm{diag}(-1, \dots, -1, +1)$ (`lorentzJ`), indefinite Minkowski
     inner product $\langle \mathbf{y}, \mathbf{z} \rangle = \mathbf{y}^T J \mathbf{z}$
     (`minkowskiInner`), and canonical equivalence `hyperbolicSpaceEquivTauCeti` with
     `TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n))`.
   - Symmetric product $\mathbf{x} \cdot \mathbf{y} = 2\langle \mathbf{x}, \mathbf{y}\rangle
     \mathbf{x} - \mathbf{y}$ (`hyperbolicSymMul`), base point $o = (\mathbf{0}; 1)$
     (`hyperbolicBasepoint`), and the `PointedSymmetricSpace (HyperbolicSpace n)` instance.
2. **Lorentz group $O(n, 1)$, involutions $\alpha, \beta$, and Proposition 3.1 (Polar
   decomposition)**:
   - $O(n, 1) = \{A \in \mathrm{GL}(n+1, \mathbb{R}) \mid J A J = A^{-T}\}$ (`lorentzGroup`),
     involutive automorphisms $\alpha(A) = A^{-T}$ and $\beta(A) = J A J$ (`lorentzConjEquiv`),
     orthochronous subgroup $O_0(n, 1)$, special Lorentz group $\mathrm{SO}(n, 1)$, and
     constructive polar decomposition $A = U S_{\mathbf{s}}$ (`lorentz_polar_decomposition`,
     Proposition 3.1).
3. **Isometric reflections $\sigma_{\mathbf{s}}$, quadratic representation $Q_{\mathbf{s}}$, hat
   map $\hat{\mathbf{v}}$, triple bracket, and double adjoint** (Eqs. (30)–(31)):
   - $\sigma_{\mathbf{s}} = 2\mathbf{s}\langle \mathbf{s}, \_ \rangle - I$
     (`hyperbolicReflectionMatrix`), $Q_{\mathbf{s}} = \sigma_{\mathbf{s}} \sigma_o =
     S_{\mathbf{s}}^2$ (`hyperbolicQuadRepMatrix`), hat map
     $\hat{\mathbf{v}} = \mathbf{v}\langle o, \_ \rangle - o\langle \mathbf{v}, \_ \rangle$
     (`hyperbolicHat`), triple bracket
     $[u, v, w] = [[\hat{u}, \hat{v}], \hat{w}] o = \langle u, w\rangle v - \langle v, w\rangle u$
     (`hyperbolicTripleBracket_eq_commutator_apply`), and
     $(\mathrm{ad}^2_v)^2 = \varphi^2 \mathrm{ad}^2_v$ (`hyperbolicAdSq_sq`).
4. **$\mathrm{dExp}_v^{-1}$, hyperbolic Rodrigues formula, geodesic exponential $\mathrm{Exp}_o$,
   parallel transport $\Gamma_\theta^{-1}$, and CHI (Algorithm 6)** (Eqs. (32)–(36),
   `alg:hyperbolic_integration`):
   - `hyperbolicOrthProj`, `hyperbolicDExpInv`, `hyperbolicHat_cube`,
     `hyperbolicRodriguesMatrix_eq_exp`, `hyperbolicExp`, `hyperbolicExp_mem_hyperbolicSpace`,
     `hyperbolicMidpoint_eq_exp_half`, `hyperbolicParallelTransportInv`,
     `hyperbolicParallelTransportInv_mem_tangent`, `IsCHIStageSolution`, `chiStep`, and
     `chiStep_mem_hyperbolicSpace`.
-/

@[expose] public section

open scoped InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2308_16012

/-! ### 1. Minkowski Space, Hyperboloid $H^n$, and Pointed Symmetric Space Structure -/

section HyperbolicModel

/-- Signature matrix $J = \mathrm{diag}(-1, \dots, -1, +1)$ on $\mathbb{R}^{n+1}$ (Eq. (29)). -/
def lorentzJ (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.diagonal (fun i : Fin (n + 1) ↦ if i = Fin.last n then (1 : ℝ) else -1)

theorem lorentzJ_def (n : ℕ) :
    lorentzJ n =
      Matrix.diagonal (fun i : Fin (n + 1) ↦ if i = Fin.last n then (1 : ℝ) else -1) := rfl

theorem lorentzJ_apply (n : ℕ) (i j : Fin (n + 1)) :
    lorentzJ n i j = if i = j then (if i = Fin.last n then 1 else -1) else 0 := by
  simp [lorentzJ, Matrix.diagonal_apply]

@[simp] theorem lorentzJ_transpose (n : ℕ) : (lorentzJ n)ᵀ = lorentzJ n := by
  simp [lorentzJ]

@[simp] theorem lorentzJ_sq (n : ℕ) : lorentzJ n * lorentzJ n = 1 := by
  ext i j
  simp only [lorentzJ, Matrix.diagonal_mul_diagonal, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hlast : i = Fin.last n <;> simp [hlast]
  · simp [hij]

/-- Indefinite Minkowski inner product $\langle \mathbf{y}, \mathbf{z} \rangle = \mathbf{y}^T J
\mathbf{z} = y_t z_t - \mathbf{y}_s^T \mathbf{z}_s$ (Eq. (29)). -/
noncomputable def minkowskiInner {n : ℕ} (y z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  dotProduct y.ofLp (lorentzJ n *ᵥ z.ofLp)

theorem minkowskiInner_apply {n : ℕ} (y z : EuclideanSpace ℝ (Fin (n + 1))) :
    minkowskiInner y z = dotProduct y.ofLp (lorentzJ n *ᵥ z.ofLp) := rfl

theorem minkowskiInner_eq_sum {n : ℕ} (y z : EuclideanSpace ℝ (Fin (n + 1))) :
    minkowskiInner y z =
      y.ofLp (Fin.last n) * z.ofLp (Fin.last n) -
        ∑ i : Fin n, y.ofLp i.castSucc * z.ofLp i.castSucc := by
  simp only [minkowskiInner, dotProduct, lorentzJ, Matrix.mulVec_diagonal, Fin.sum_univ_castSucc,
    Fin.castSucc_ne_last, ↓reduceIte, neg_one_mul, mul_neg, Finset.sum_neg_distrib]
  ring

theorem minkowskiInner_comm {n : ℕ} (y z : EuclideanSpace ℝ (Fin (n + 1))) :
    minkowskiInner y z = minkowskiInner z y := by
  simp only [minkowskiInner_eq_sum, mul_comm]

@[simp] theorem minkowskiInner_zero_left {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) :
    minkowskiInner 0 z = 0 := by
  simp [minkowskiInner]

@[simp] theorem minkowskiInner_zero_right {n : ℕ} (y : EuclideanSpace ℝ (Fin (n + 1))) :
    minkowskiInner y 0 = 0 := by
  simp [minkowskiInner]

theorem minkowskiInner_add_left {n : ℕ} (x y z : EuclideanSpace ℝ (Fin (n + 1))) :
    minkowskiInner (x + y) z = minkowskiInner x z + minkowskiInner y z := by
  simp only [minkowskiInner, WithLp.ofLp_add, add_dotProduct]

theorem minkowskiInner_add_right {n : ℕ} (x y z : EuclideanSpace ℝ (Fin (n + 1))) :
    minkowskiInner x (y + z) = minkowskiInner x y + minkowskiInner x z := by
  rw [minkowskiInner_comm, minkowskiInner_add_left, minkowskiInner_comm y x,
    minkowskiInner_comm z x]

theorem minkowskiInner_smul_left {n : ℕ} (c : ℝ) (y z : EuclideanSpace ℝ (Fin (n + 1))) :
    minkowskiInner (c • y) z = c * minkowskiInner y z := by
  simp only [minkowskiInner, WithLp.ofLp_smul, smul_dotProduct, smul_eq_mul]

theorem minkowskiInner_smul_right {n : ℕ} (c : ℝ) (y z : EuclideanSpace ℝ (Fin (n + 1))) :
    minkowskiInner y (c • z) = c * minkowskiInner y z := by
  rw [minkowskiInner_comm, minkowskiInner_smul_left, minkowskiInner_comm]

theorem minkowskiInner_sub_left {n : ℕ} (x y z : EuclideanSpace ℝ (Fin (n + 1))) :
    minkowskiInner (x - y) z = minkowskiInner x z - minkowskiInner y z := by
  rw [sub_eq_add_neg, minkowskiInner_add_left, ← neg_one_smul ℝ y, minkowskiInner_smul_left]
  ring

theorem minkowskiInner_sub_right {n : ℕ} (x y z : EuclideanSpace ℝ (Fin (n + 1))) :
    minkowskiInner x (y - z) = minkowskiInner x y - minkowskiInner x z := by
  rw [minkowskiInner_comm, minkowskiInner_sub_left, minkowskiInner_comm y x,
    minkowskiInner_comm z x]

/-- Embed `(t, x) ∈ ℝ × EuclideanSpace ℝ (Fin n)` into `(x; t) ∈ EuclideanSpace ℝ (Fin (n + 1))`
with time coordinate in the last entry (`Fin.last n`) as in `CSI.tex` Eq. (29). -/
noncomputable def minkowskiAmbient {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.lastCases p.1 (fun i : Fin n ↦ p.2.ofLp i))

theorem minkowskiAmbient_def {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    minkowskiAmbient p =
      WithLp.toLp 2 (Fin.lastCases p.1 (fun i : Fin n ↦ p.2.ofLp i)) := rfl

@[simp] theorem minkowskiAmbient_last {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    (minkowskiAmbient p).ofLp (Fin.last n) = p.1 := by
  simp [minkowskiAmbient]

@[simp] theorem minkowskiAmbient_castSucc {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    (minkowskiAmbient p).ofLp i.castSucc = p.2.ofLp i := by
  simp [minkowskiAmbient]

theorem minkowskiInner_self_minkowskiAmbient {n : ℕ} (p : ℝ × EuclideanSpace ℝ (Fin n)) :
    minkowskiInner (minkowskiAmbient p) (minkowskiAmbient p) = TauCeti.minkowskiNormSq p := by
  rw [minkowskiInner_eq_sum, TauCeti.minkowskiNormSq_def, PiLp.norm_sq_eq_of_L2]
  simp only [minkowskiAmbient_last, minkowskiAmbient_castSucc, Real.norm_eq_abs, sq_abs]
  simp only [sq]

/-- Upper sheet of the unit hyperboloid $H^n = \{\mathbf{z} \in \mathbb{R}^{n+1} \mid
\langle \mathbf{z}, \mathbf{z} \rangle = 1, z_t > 0\}$ (Section 3.3). -/
abbrev HyperbolicSpace (n : ℕ) :=
  {z : EuclideanSpace ℝ (Fin (n + 1)) // minkowskiInner z z = 1 ∧ 0 < z.ofLp (Fin.last n)}

/-- Canonical bijection between `HyperbolicSpace n` and `TauCeti.hyperboloid` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def hyperbolicSpaceEquivTauCeti (n : ℕ) :
    HyperbolicSpace n ≃ TauCeti.hyperboloid (EuclideanSpace ℝ (Fin n)) where
  toFun z := ⟨(z.1.ofLp (Fin.last n), WithLp.toLp 2 (fun i : Fin n ↦ z.1.ofLp i.castSucc)), by
    rw [TauCeti.mem_hyperboloid, TauCeti.minkowskiNormSq_def, PiLp.norm_sq_eq_of_L2]
    refine ⟨z.2.2, ?_⟩
    have hz := z.2.1
    rw [minkowskiInner_eq_sum] at hz
    simpa [Real.norm_eq_abs, sq_abs, sq] using hz⟩
  invFun p := ⟨minkowskiAmbient p.1, by
    have hp := TauCeti.mem_hyperboloid.mp p.2
    rw [minkowskiInner_self_minkowskiAmbient]
    exact ⟨hp.2, by simpa using hp.1⟩⟩
  left_inv z := by
    ext i
    refine Fin.lastCases ?_ ?_ i <;> simp
  right_inv p := by
    ext <;> simp

/-- Base point $o = (\mathbf{0}; 1) \in H^n$ (Section 3.3). -/
noncomputable def hyperbolicBasepoint (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Pi.single (Fin.last n) 1)

@[simp] theorem hyperbolicBasepoint_ofLp (n : ℕ) :
    (hyperbolicBasepoint n).ofLp = Pi.single (Fin.last n) 1 := rfl

@[simp] theorem minkowskiInner_hyperbolicBasepoint (n : ℕ) :
    minkowskiInner (hyperbolicBasepoint n) (hyperbolicBasepoint n) = 1 := by
  rw [minkowskiInner_eq_sum]
  simp [hyperbolicBasepoint, Fin.castSucc_ne_last]

theorem hyperbolicBasepoint_mem (n : ℕ) :
    minkowskiInner (hyperbolicBasepoint n) (hyperbolicBasepoint n) = 1 ∧
      0 < (hyperbolicBasepoint n).ofLp (Fin.last n) := by
  refine ⟨minkowskiInner_hyperbolicBasepoint n, ?_⟩
  simp [hyperbolicBasepoint]

/-- Spatial part of a vector in `EuclideanSpace ℝ (Fin (n + 1))`. -/
noncomputable def spatialPart {n : ℕ} (z : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp i.castSucc)

theorem minkowskiInner_eq_time_sub_spatial {n : ℕ} (y z : EuclideanSpace ℝ (Fin (n + 1))) :
    minkowskiInner y z =
      y.ofLp (Fin.last n) * z.ofLp (Fin.last n) - ⟪spatialPart y, spatialPart z⟫_ℝ := by
  rw [minkowskiInner_eq_sum, PiLp.inner_apply]
  simp [spatialPart, mul_comm]

/-- Reverse Cauchy-Schwarz bound on $H^n$: for $x, y \in H^n$, $\langle x, y \rangle \ge 1$. -/
theorem one_le_minkowskiInner_of_mem_hyperbolic {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : minkowskiInner x x = 1 ∧ 0 < x.ofLp (Fin.last n))
    (hy : minkowskiInner y y = 1 ∧ 0 < y.ofLp (Fin.last n)) :
    1 ≤ minkowskiInner x y := by
  have hx0 := hx.1
  have hy0 := hy.1
  rw [minkowskiInner_eq_time_sub_spatial, real_inner_self_eq_norm_sq] at hx0 hy0
  rw [minkowskiInner_eq_time_sub_spatial]
  have hcs : |⟪spatialPart x, spatialPart y⟫_ℝ| ≤ ‖spatialPart x‖ * ‖spatialPart y‖ :=
    abs_real_inner_le_norm _ _
  have hcs_sq : ⟪spatialPart x, spatialPart y⟫_ℝ ^ 2 ≤
      ‖spatialPart x‖ ^ 2 * ‖spatialPart y‖ ^ 2 := by
    calc ⟪spatialPart x, spatialPart y⟫_ℝ ^ 2
        = |⟪spatialPart x, spatialPart y⟫_ℝ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖spatialPart x‖ * ‖spatialPart y‖) ^ 2 := by gcongr
      _ = ‖spatialPart x‖ ^ 2 * ‖spatialPart y‖ ^ 2 := by ring
  set xt := x.ofLp (Fin.last n)
  set yt := y.ofLp (Fin.last n)
  have hxt_ge : 1 ≤ xt := by nlinarith [sq_nonneg ‖spatialPart x‖, hx.2]
  have hyt_ge : 1 ≤ yt := by nlinarith [sq_nonneg ‖spatialPart y‖, hy.2]
  have hdiff : ⟪spatialPart x, spatialPart y⟫_ℝ ^ 2 ≤ (xt * yt - 1) ^ 2 := by
    nlinarith [sq_nonneg (xt - yt)]
  have hle_abs : ⟪spatialPart x, spatialPart y⟫_ℝ ≤ xt * yt - 1 := by
    have habs : |⟪spatialPart x, spatialPart y⟫_ℝ| ≤ |xt * yt - 1| :=
      sq_le_sq.mp hdiff
    rw [abs_of_nonneg (a := xt * yt - 1) (by nlinarith)] at habs
    exact le_trans (le_abs_self _) habs
  linarith

/-- Symmetric product $\mathbf{x} \cdot \mathbf{y} = \sigma_{\mathbf{x}}(\mathbf{y}) =
2 \langle \mathbf{x}, \mathbf{y} \rangle \mathbf{x} - \mathbf{y}$ on $H^n$ (Section 3.3). -/
noncomputable def hyperbolicSymMul {n : ℕ} (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  (2 * minkowskiInner x y) • x - y

theorem hyperbolicSymMul_def {n : ℕ} (x y : EuclideanSpace ℝ (Fin (n + 1))) :
    hyperbolicSymMul x y = (2 * minkowskiInner x y) • x - y := rfl

theorem hyperbolicSymMul_mem_hyperbolic {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : minkowskiInner x x = 1 ∧ 0 < x.ofLp (Fin.last n))
    (hy : minkowskiInner y y = 1 ∧ 0 < y.ofLp (Fin.last n)) :
    minkowskiInner (hyperbolicSymMul x y) (hyperbolicSymMul x y) = 1 ∧
      0 < (hyperbolicSymMul x y).ofLp (Fin.last n) := by
  refine ⟨?_, ?_⟩
  · simp only [hyperbolicSymMul, minkowskiInner_sub_left, minkowskiInner_sub_right,
      minkowskiInner_smul_left, minkowskiInner_smul_right, hx.1, hy.1, minkowskiInner_comm y x]
    ring
  · have hx0 := hx.1
    have hy0 := hy.1
    rw [minkowskiInner_eq_time_sub_spatial, real_inner_self_eq_norm_sq] at hx0 hy0
    simp only [← sq] at hx0 hy0
    simp only [hyperbolicSymMul, WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, minkowskiInner_eq_time_sub_spatial]
    set xt := x.ofLp (Fin.last n)
    set yt := y.ofLp (Fin.last n)
    set sp := ⟪spatialPart x, spatialPart y⟫_ℝ
    have hcs : |sp| ≤ ‖spatialPart x‖ * ‖spatialPart y‖ := abs_real_inner_le_norm _ _
    have hcs_sq : sp ^ 2 ≤ ‖spatialPart x‖ ^ 2 * ‖spatialPart y‖ ^ 2 := by
      calc sp ^ 2 = |sp| ^ 2 := (sq_abs _).symm
        _ ≤ (‖spatialPart x‖ * ‖spatialPart y‖) ^ 2 := by gcongr
        _ = ‖spatialPart x‖ ^ 2 * ‖spatialPart y‖ ^ 2 := by ring
    have hxt_sq_ge : 1 ≤ xt ^ 2 := by nlinarith [sq_nonneg ‖spatialPart x‖]
    have hpos_lhs : 0 < (2 * xt ^ 2 - 1) * yt := by nlinarith [hy.2]
    have hsq_gap : (2 * xt * sp) ^ 2 < ((2 * xt ^ 2 - 1) * yt) ^ 2 := by
      have h1 : 4 * xt ^ 2 * sp ^ 2 ≤ 4 * xt ^ 2 * ((xt ^ 2 - 1) * (yt ^ 2 - 1)) := by
        have hsp : sp ^ 2 ≤ (xt ^ 2 - 1) * (yt ^ 2 - 1) := by nlinarith [hcs_sq, hx0, hy0]
        gcongr
      nlinarith [sq_nonneg yt, hy.2, mul_nonneg (sq_nonneg xt) (by linarith : 0 ≤ xt ^ 2 - 1)]
    have habs_lt : |2 * xt * sp| < |(2 * xt ^ 2 - 1) * yt| := sq_lt_sq.mp hsq_gap
    rw [abs_of_pos hpos_lhs] at habs_lt
    have hlt : 2 * xt * sp < (2 * xt ^ 2 - 1) * yt := lt_of_le_of_lt (le_abs_self _) habs_lt
    linarith

/-- Pointed symmetric space structure $(H^n, \cdot, o)$ on the upper hyperboloid (Section 3.3). -/
noncomputable instance instPointedSymmetricSpaceHyperbolicSpace (n : ℕ) :
    PointedSymmetricSpace (HyperbolicSpace n) where
  symMul x y := ⟨hyperbolicSymMul x.1 y.1, hyperbolicSymMul_mem_hyperbolic x.2 y.2⟩
  symMul_self x := by
    ext i
    simp [hyperbolicSymMul, x.2.1]
    ring
  symMul_left_involutive x y := by
    ext i
    simp only [hyperbolicSymMul, minkowskiInner_sub_right, minkowskiInner_smul_right, x.2.1,
      WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  symMul_left_distrib x y z := by
    ext i
    simp only [hyperbolicSymMul, minkowskiInner_sub_left, minkowskiInner_sub_right,
      minkowskiInner_smul_left, minkowskiInner_smul_right, x.2.1, minkowskiInner_comm y.1 x.1,
      WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  exists_nhds_eq_of_symMul_eq x := by
    let f : HyperbolicSpace n → ℝ := fun y ↦ minkowskiInner x.1 y.1
    have hf_cont : Continuous f := by
      have hdot : Continuous (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦
          dotProduct x.1.ofLp (lorentzJ n *ᵥ z.ofLp)) := by
        simp only [dotProduct, Matrix.mulVec]
        fun_prop
      exact hdot.comp continuous_subtype_val
    have hmem : {y : HyperbolicSpace n | 0 < f y} ∈ nhds x := by
      refine (isOpen_lt continuous_const hf_cont).mem_nhds ?_
      simp [f, x.2.1]
    refine ⟨{y : HyperbolicSpace n | 0 < f y}, hmem, fun y hy hsym ↦ ?_⟩
    have hval : hyperbolicSymMul x.1 y.1 = y.1 := congrArg Subtype.val hsym
    have hinner : minkowskiInner x.1 y.1 = 1 := by
      have h1 := congrArg (minkowskiInner y.1) hval
      simp only [hyperbolicSymMul, minkowskiInner_sub_right, minkowskiInner_smul_right,
        y.2.1, minkowskiInner_comm y.1 x.1] at h1
      have hsq : minkowskiInner x.1 y.1 ^ 2 = 1 := by linarith
      have hpos : 0 < minkowskiInner x.1 y.1 := hy
      nlinarith
    have h2y : (2 : ℝ) • y.1 = (2 : ℝ) • x.1 := by
      rw [hyperbolicSymMul, hinner] at hval
      calc (2 : ℝ) • y.1 = ((2 * 1 : ℝ) • x.1 - y.1) + y.1 := by rw [hval]; module
        _ = (2 : ℝ) • x.1 := by module
    exact Subtype.ext (smul_right_injective _ two_ne_zero h2y)
  basepoint := ⟨hyperbolicBasepoint n, hyperbolicBasepoint_mem n⟩

end HyperbolicModel

/-! ### 2. Lorentz Group $O(n, 1)$, Involutions $\alpha, \beta$, and Proposition 3.1 -/

section LorentzGroup

/-- Auxiliary unit conjugation $A \mapsto J A J$ on $\mathrm{GL}(n+1, \mathbb{R})$. -/
def lorentzConjUnit (n : ℕ) (A : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
    Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ where
  val := lorentzJ n * (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * lorentzJ n
  inv := lorentzJ n * ((A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * lorentzJ n
  val_inv := by
    calc (lorentzJ n * (A : Matrix _ _ ℝ) * lorentzJ n) *
            (lorentzJ n * ((A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
              Matrix _ _ ℝ) * lorentzJ n)
        = lorentzJ n * (A : Matrix _ _ ℝ) * (lorentzJ n * lorentzJ n) *
            ((A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) : Matrix _ _ ℝ) * lorentzJ n := by
          simp only [Matrix.mul_assoc]
      _ = lorentzJ n * ((A : Matrix _ _ ℝ) *
            ((A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) : Matrix _ _ ℝ)) * lorentzJ n := by
          rw [lorentzJ_sq]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one, lorentzJ_sq]
  inv_val := by
    calc (lorentzJ n * ((A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
              Matrix _ _ ℝ) * lorentzJ n) *
            (lorentzJ n * (A : Matrix _ _ ℝ) * lorentzJ n)
        = lorentzJ n * ((A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) : Matrix _ _ ℝ) *
            (lorentzJ n * lorentzJ n) * (A : Matrix _ _ ℝ) * lorentzJ n := by
          simp only [Matrix.mul_assoc]
      _ = lorentzJ n * (((A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) : Matrix _ _ ℝ) *
            (A : Matrix _ _ ℝ)) * lorentzJ n := by
          rw [lorentzJ_sq]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.mul_one, lorentzJ_sq]

/-- Conjugation involution $\beta(A) = J A J$ on $\mathrm{GL}(n+1, \mathbb{R})$
(Section 3.3). -/
def lorentzConjEquiv (n : ℕ) :
    Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ ≃*
      Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ where
  toFun := lorentzConjUnit n
  invFun := lorentzConjUnit n
  left_inv A := by
    ext i j
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := A
    change (lorentzJ n * (lorentzJ n * M * lorentzJ n) * lorentzJ n) i j = M i j
    calc (lorentzJ n * (lorentzJ n * M * lorentzJ n) * lorentzJ n) i j
        = ((lorentzJ n * lorentzJ n) * M * (lorentzJ n * lorentzJ n)) i j := by
          simp only [Matrix.mul_assoc]
      _ = M i j := by rw [lorentzJ_sq, Matrix.one_mul, Matrix.mul_one]
  right_inv A := by
    ext i j
    let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := A
    change (lorentzJ n * (lorentzJ n * M * lorentzJ n) * lorentzJ n) i j = M i j
    calc (lorentzJ n * (lorentzJ n * M * lorentzJ n) * lorentzJ n) i j
        = ((lorentzJ n * lorentzJ n) * M * (lorentzJ n * lorentzJ n)) i j := by
          simp only [Matrix.mul_assoc]
      _ = M i j := by rw [lorentzJ_sq, Matrix.one_mul, Matrix.mul_one]
  map_mul' A B := by
    ext i j
    simp only [Units.val_mul]
    calc (lorentzJ n * ((A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
              (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) * lorentzJ n) i j
        = ((lorentzJ n * (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * lorentzJ n) *
              (lorentzJ n * (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * lorentzJ n)) i j := by
          have h1 : lorentzJ n * (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * lorentzJ n *
                (lorentzJ n * (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * lorentzJ n) =
              lorentzJ n * (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
                (lorentzJ n * lorentzJ n) * (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
                lorentzJ n := by
            simp only [Matrix.mul_assoc]
          rw [h1, lorentzJ_sq]; simp only [Matrix.mul_one, Matrix.mul_assoc]

theorem lorentzConjEquiv_apply (n : ℕ) (A : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
    ((lorentzConjEquiv n A : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      lorentzJ n * (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * lorentzJ n :=
  rfl

/-- The involutions $\alpha(A) = A^{-T}$ and $\beta(A) = J A J$ commute on
$\mathrm{GL}(n+1, \mathbb{R})$ (Section 3.3). -/
theorem lorentzConjEquiv_comm_glInvTranspose (n : ℕ)
    (A : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
    lorentzConjEquiv n (glInvTransposeEquiv (Fin (n + 1)) A) =
      glInvTransposeEquiv (Fin (n + 1)) (lorentzConjEquiv n A) := by
  ext i j
  rw [lorentzConjEquiv_apply, glInvTransposeEquiv_apply, glInvTransposeEquiv_apply,
    lorentzConjEquiv_apply]
  have hdet : IsUnit (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
  have hinv : (lorentzJ n * (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * lorentzJ n)⁻¹ =
      lorentzJ n * (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)⁻¹ * lorentzJ n := by
    refine Matrix.inv_eq_left_inv ?_
    calc (lorentzJ n * (A : Matrix _ _ ℝ)⁻¹ * lorentzJ n) *
            (lorentzJ n * (A : Matrix _ _ ℝ) * lorentzJ n)
        = lorentzJ n * (A : Matrix _ _ ℝ)⁻¹ * (lorentzJ n * lorentzJ n) *
            (A : Matrix _ _ ℝ) * lorentzJ n := by
          simp only [Matrix.mul_assoc]
      _ = lorentzJ n * ((A : Matrix _ _ ℝ)⁻¹ * (A : Matrix _ _ ℝ)) * lorentzJ n := by
          rw [lorentzJ_sq]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, lorentzJ_sq]
  rw [hinv, Matrix.transpose_mul, Matrix.transpose_mul, lorentzJ_transpose, Matrix.mul_assoc]

/-- The Lorentz group $O(n, 1) = \{A \in \mathrm{GL}(n+1, \mathbb{R}) \mid
\beta(\alpha(A)) = A\} = \{A \mid J A J = A^{-T}\}$ (Section 3.3). -/
noncomputable def lorentzGroup (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :=
  fixedSubgroup ((lorentzConjEquiv n).trans (glInvTransposeEquiv (Fin (n + 1))))

theorem mem_lorentzGroup_iff (n : ℕ) (A : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
    A ∈ lorentzGroup n ↔
      lorentzJ n * (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * lorentzJ n =
        ((A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)⁻¹)ᵀ := by
  rw [lorentzGroup, mem_fixedSubgroup_iff, Units.ext_iff, MulEquiv.trans_apply,
    glInvTransposeEquiv_apply, lorentzConjEquiv_apply]
  have hdet : IsUnit (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
  have hinv : (lorentzJ n * (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * lorentzJ n)⁻¹ =
      lorentzJ n * (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)⁻¹ * lorentzJ n := by
    refine Matrix.inv_eq_left_inv ?_
    calc (lorentzJ n * (A : Matrix _ _ ℝ)⁻¹ * lorentzJ n) *
            (lorentzJ n * (A : Matrix _ _ ℝ) * lorentzJ n)
        = lorentzJ n * (A : Matrix _ _ ℝ)⁻¹ * (lorentzJ n * lorentzJ n) *
            (A : Matrix _ _ ℝ) * lorentzJ n := by
          simp only [Matrix.mul_assoc]
      _ = lorentzJ n * ((A : Matrix _ _ ℝ)⁻¹ * (A : Matrix _ _ ℝ)) * lorentzJ n := by
          rw [lorentzJ_sq]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one, lorentzJ_sq]
  rw [hinv, Matrix.transpose_mul, Matrix.transpose_mul, lorentzJ_transpose, Matrix.mul_assoc]
  constructor
  · intro h
    calc lorentzJ n * ((A : Matrix _ _ ℝ) * lorentzJ n)
        = (lorentzJ n * lorentzJ n) * (A : Matrix _ _ ℝ)⁻¹ᵀ * (lorentzJ n * lorentzJ n) := by
          conv_lhs => rw [← h]
          simp only [Matrix.mul_assoc]
      _ = (A : Matrix _ _ ℝ)⁻¹ᵀ := by
          rw [lorentzJ_sq, Matrix.one_mul, Matrix.mul_one]
  · intro h
    calc lorentzJ n * ((A : Matrix _ _ ℝ)⁻¹ᵀ * lorentzJ n)
        = (lorentzJ n * lorentzJ n) * (A : Matrix _ _ ℝ) * (lorentzJ n * lorentzJ n) := by
          conv_lhs => rw [← h]
          simp only [Matrix.mul_assoc]
      _ = (A : Matrix _ _ ℝ) := by
          rw [lorentzJ_sq, Matrix.one_mul, Matrix.mul_one]

/-- Characterization of $O(n, 1)$ by $A^T J A = J$ (Section 3.3). -/
theorem mem_lorentzGroup_iff_transpose_mul_J_mul (n : ℕ)
    (A : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
    A ∈ lorentzGroup n ↔
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)ᵀ * lorentzJ n *
        (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = lorentzJ n := by
  rw [mem_lorentzGroup_iff]
  have hdet : IsUnit (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
  constructor
  · intro h
    have htr := congrArg Matrix.transpose h
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, lorentzJ_transpose,
      Matrix.mul_assoc] at htr
    calc (A : Matrix _ _ ℝ)ᵀ * lorentzJ n * (A : Matrix _ _ ℝ)
        = ((lorentzJ n * lorentzJ n) * ((A : Matrix _ _ ℝ)ᵀ * lorentzJ n)) *
            (A : Matrix _ _ ℝ) := by
          rw [lorentzJ_sq, Matrix.one_mul]
      _ = (lorentzJ n * (lorentzJ n * ((A : Matrix _ _ ℝ)ᵀ * lorentzJ n))) *
            (A : Matrix _ _ ℝ) := by
          simp only [Matrix.mul_assoc]
      _ = (lorentzJ n * (A : Matrix _ _ ℝ)⁻¹) * (A : Matrix _ _ ℝ) := by rw [htr]
      _ = lorentzJ n * ((A : Matrix _ _ ℝ)⁻¹ * (A : Matrix _ _ ℝ)) := by
          simp only [Matrix.mul_assoc]
      _ = lorentzJ n := by rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]
  · intro h
    have hinv : (A : Matrix _ _ ℝ)⁻¹ = lorentzJ n * (A : Matrix _ _ ℝ)ᵀ * lorentzJ n := by
      refine Matrix.inv_eq_left_inv ?_
      calc (lorentzJ n * (A : Matrix _ _ ℝ)ᵀ * lorentzJ n) * (A : Matrix _ _ ℝ)
          = lorentzJ n * ((A : Matrix _ _ ℝ)ᵀ * lorentzJ n * (A : Matrix _ _ ℝ)) := by
            simp only [Matrix.mul_assoc]
        _ = lorentzJ n * lorentzJ n := by rw [h]
        _ = 1 := lorentzJ_sq n
    rw [hinv, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      lorentzJ_transpose]
    simp only [Matrix.mul_assoc]

/-- Lorentz boost matrix $S_{\mathbf{s}} = \begin{pmatrix} I_n + \frac{1}{s_t + 1} \mathbf{s}
\mathbf{s}^T & \mathbf{s} \\ \mathbf{s}^T & s_t \end{pmatrix}$ where
$s_t = \sqrt{1 + \mathbf{s}^T \mathbf{s}}$ (Proposition 3.1). -/
noncomputable def lorentzBoostMatrix {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  let st := Real.sqrt (1 + ⟪s, s⟫_ℝ)
  (Matrix.fromBlocks
    (1 + (st + 1)⁻¹ • Matrix.vecMulVec s.ofLp s.ofLp)
    (Matrix.of fun a (_ : Fin 1) ↦ s.ofLp a)
    (Matrix.of fun (_ : Fin 1) b ↦ s.ofLp b)
    (Matrix.diagonal (fun _ : Fin 1 ↦ st))).reindex finSumFinEquiv finSumFinEquiv

/-- Orthogonal block matrix $U = \mathrm{diag}(\widetilde{U}, u)$ with $\widetilde{U} \in O(n)$
and $u = \pm 1$ (Proposition 3.1). -/
def lorentzOrthBlock {n : ℕ} (U_tilde : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (Matrix.fromBlocks U_tilde 0 0 (Matrix.diagonal (fun _ : Fin 1 ↦ u))).reindex
    finSumFinEquiv finSumFinEquiv

theorem lorentzOrthBlock_apply {n : ℕ} (U_tilde : Matrix (Fin n) (Fin n) ℝ) (u : ℝ)
    (i j : Fin (n + 1)) :
    lorentzOrthBlock U_tilde u i j =
      Matrix.fromBlocks U_tilde 0 0 (Matrix.diagonal (fun _ : Fin 1 ↦ u))
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) :=
  rfl

theorem lorentzBoostMatrix_apply {n : ℕ} (s : EuclideanSpace ℝ (Fin n))
    (i j : Fin (n + 1)) :
    lorentzBoostMatrix s i j =
      let st := Real.sqrt (1 + ⟪s, s⟫_ℝ)
      Matrix.fromBlocks
        (1 + (st + 1)⁻¹ • Matrix.vecMulVec s.ofLp s.ofLp)
        (Matrix.of fun a (_ : Fin 1) ↦ s.ofLp a)
        (Matrix.of fun (_ : Fin 1) b ↦ s.ofLp b)
        (Matrix.diagonal (fun _ : Fin 1 ↦ st))
        (finSumFinEquiv.symm i) (finSumFinEquiv.symm j) :=
  rfl

theorem lorentzBoostMatrix_transpose {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    (lorentzBoostMatrix s)ᵀ = lorentzBoostMatrix s := by
  ext i j
  simp only [Matrix.transpose_apply, lorentzBoostMatrix_apply]
  rcases finSumFinEquiv.symm i with i₁ | i₂ <;> rcases finSumFinEquiv.symm j with j₁ | j₂
  · simp [Matrix.fromBlocks, Matrix.vecMulVec_apply, Matrix.one_apply, eq_comm, mul_comm]
  · simp [Matrix.fromBlocks]
  · simp [Matrix.fromBlocks]
  · fin_cases i₂; fin_cases j₂; simp [Matrix.fromBlocks]

theorem lorentzBoostMatrix_mul_neg {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    lorentzBoostMatrix s * lorentzBoostMatrix (-s) = 1 := by
  set st := Real.sqrt (1 + ⟪s, s⟫_ℝ)
  have hst_nonneg : 0 ≤ st := Real.sqrt_nonneg _
  have hst_pos : 0 < st + 1 := by linarith
  have h0 : (0 : ℝ) ≤ ⟪s, s⟫_ℝ := real_inner_self_nonneg
  have hst_sq : st ^ 2 = 1 + ⟪s, s⟫_ℝ := Real.sq_sqrt (by linarith)
  have hneg_st : Real.sqrt (1 + ⟪-s, -s⟫_ℝ) = st := by simp [st]
  have hinner : ∑ k : Fin n, s.ofLp k ^ 2 = st ^ 2 - 1 := by
    have h := hst_sq
    rw [real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    linarith
  have hne : st + 1 ≠ 0 := hst_pos.ne'
  have hS_tilde :
      (1 + (st + 1)⁻¹ • Matrix.vecMulVec s.ofLp s.ofLp) *
          (1 + (st + 1)⁻¹ • Matrix.vecMulVec (-s.ofLp) (-s.ofLp)) +
        (Matrix.of fun a (_ : Fin 1) ↦ s.ofLp a) *
          (Matrix.of fun (_ : Fin 1) b ↦ (-s.ofLp) b) = 1 := by
    ext a b
    suffices
        (if a = b then 1 else 0) + (st + 1)⁻¹ * (s.ofLp a * s.ofLp b) +
            ((st + 1)⁻¹ * (s.ofLp a * s.ofLp b) +
              (st + 1)⁻¹ * ((st + 1)⁻¹ * ∑ j, s.ofLp a * s.ofLp j * (s.ofLp j * s.ofLp b))) +
          -(s.ofLp a * s.ofLp b) = if a = b then 1 else 0 by
      simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
        Matrix.of_apply, add_mul, mul_add]
    have hsum : ∑ j : Fin n, s.ofLp a * s.ofLp j * (s.ofLp j * s.ofLp b) =
        s.ofLp a * s.ofLp b * (st ^ 2 - 1) := by
      calc ∑ j : Fin n, s.ofLp a * s.ofLp j * (s.ofLp j * s.ofLp b)
          = (s.ofLp a * s.ofLp b) * ∑ j : Fin n, s.ofLp j ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = s.ofLp a * s.ofLp b * (st ^ 2 - 1) := by rw [hinner]
    rw [hsum]
    by_cases hab : a = b
    · subst hab; simp; field_simp; ring
    · simp [hab]; field_simp; ring
  have hS_cross :
      (1 + (st + 1)⁻¹ • Matrix.vecMulVec s.ofLp s.ofLp) *
          (Matrix.of fun a (_ : Fin 1) ↦ (-s.ofLp) a) +
        (Matrix.of fun a (_ : Fin 1) ↦ s.ofLp a) * Matrix.diagonal (fun _ : Fin 1 ↦ st) = 0 := by
    ext a c
    fin_cases c
    suffices
        ∑ j, (-((st + 1)⁻¹ * (s.ofLp a * s.ofLp j) * s.ofLp j) + -if a = j then s.ofLp j else 0) +
          s.ofLp a * st = 0 by
      simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
        Matrix.of_apply, add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hsum : ∑ j : Fin n, (st + 1)⁻¹ * (s.ofLp a * s.ofLp j) * s.ofLp j =
        (st + 1)⁻¹ * s.ofLp a * (st ^ 2 - 1) := by
      calc ∑ j : Fin n, (st + 1)⁻¹ * (s.ofLp a * s.ofLp j) * s.ofLp j
          = ((st + 1)⁻¹ * s.ofLp a) * ∑ j : Fin n, s.ofLp j ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (st + 1)⁻¹ * s.ofLp a * (st ^ 2 - 1) := by rw [hinner]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib, hsum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    field_simp
    ring
  have hS_bot_left :
      (Matrix.of fun (_ : Fin 1) b ↦ s.ofLp b) *
          (1 + (st + 1)⁻¹ • Matrix.vecMulVec (-s.ofLp) (-s.ofLp)) +
        Matrix.diagonal (fun _ : Fin 1 ↦ st) *
          (Matrix.of fun (_ : Fin 1) b ↦ (-s.ofLp) b) = 0 := by
    ext c b
    fin_cases c
    suffices
        ∑ j, ((if j = b then s.ofLp j else 0) + s.ofLp j * ((st + 1)⁻¹ * (s.ofLp j * s.ofLp b))) +
          -(st * s.ofLp b) = 0 by
      simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
        Matrix.of_apply, mul_add, Finset.sum_add_distrib]
    have hsum : ∑ j : Fin n, s.ofLp j * ((st + 1)⁻¹ * (s.ofLp j * s.ofLp b)) =
        (st + 1)⁻¹ * s.ofLp b * (st ^ 2 - 1) := by
      calc ∑ j : Fin n, s.ofLp j * ((st + 1)⁻¹ * (s.ofLp j * s.ofLp b))
          = ((st + 1)⁻¹ * s.ofLp b) * ∑ j : Fin n, s.ofLp j ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (st + 1)⁻¹ * s.ofLp b * (st ^ 2 - 1) := by rw [hinner]
    rw [Finset.sum_add_distrib, hsum]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp
    ring
  have hS_bot_right :
      (Matrix.of fun (_ : Fin 1) b ↦ s.ofLp b) *
          (Matrix.of fun a (_ : Fin 1) ↦ (-s.ofLp) a) +
        Matrix.diagonal (fun _ : Fin 1 ↦ st) * Matrix.diagonal (fun _ : Fin 1 ↦ st) = 1 := by
    ext c d
    fin_cases c; fin_cases d
    suffices -∑ x, s.ofLp x * s.ofLp x + st * st = 1 by
      simpa [Matrix.add_apply, Matrix.mul_apply, Finset.sum_neg_distrib]
    have hsq : ∑ x : Fin n, s.ofLp x * s.ofLp x = ∑ x : Fin n, s.ofLp x ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ (sq (s.ofLp x)).symm
    rw [hsq, hinner]
    ring
  ext i j
  simp only [Matrix.mul_apply, lorentzBoostMatrix_apply, hneg_st, st, Matrix.one_apply]
  rw [Equiv.sum_comp finSumFinEquiv.symm (fun k ↦
    Matrix.fromBlocks (1 + (st + 1)⁻¹ • Matrix.vecMulVec s.ofLp s.ofLp)
      (Matrix.of fun a (_ : Fin 1) ↦ s.ofLp a) (Matrix.of fun (_ : Fin 1) b ↦ s.ofLp b)
      (Matrix.diagonal (fun _ : Fin 1 ↦ st)) (finSumFinEquiv.symm i) k *
    Matrix.fromBlocks (1 + (st + 1)⁻¹ • Matrix.vecMulVec (-s).ofLp (-s).ofLp)
      (Matrix.of fun a (_ : Fin 1) ↦ (-s).ofLp a) (Matrix.of fun (_ : Fin 1) b ↦ (-s).ofLp b)
      (Matrix.diagonal (fun _ : Fin 1 ↦ st)) k (finSumFinEquiv.symm j))]
  rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;> rcases hj : finSumFinEquiv.symm j with j₁ | j₂
  · have hij : (i = j) ↔ (i₁ = j₁) := by
      rw [← finSumFinEquiv.symm.injective.eq_iff, hi, hj, Sum.inl.injEq]
    have h1 := congrFun (congrFun hS_tilde i₁) j₁
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply] at h1
    simpa [hij, Fintype.sum_sum_type, Matrix.fromBlocks, Fintype.sum_unique, Matrix.one_apply]
      using h1
  · fin_cases j₂
    have hij : i ≠ j := by
      intro h; subst h; rw [hi] at hj; cases hj
    have h1 := congrFun (congrFun hS_cross i₁) 0
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply] at h1
    simpa [hij, Fintype.sum_sum_type, Matrix.fromBlocks, Fintype.sum_unique] using h1
  · fin_cases i₂
    have hij : i ≠ j := by
      intro h; subst h; rw [hi] at hj; cases hj
    have h1 := congrFun (congrFun hS_bot_left 0) j₁
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply] at h1
    simpa [hij, Fintype.sum_sum_type, Matrix.fromBlocks, Fintype.sum_unique] using h1
  · fin_cases i₂; fin_cases j₂
    have hij : i = j := finSumFinEquiv.symm.injective (hi.trans hj.symm)
    have h1 := congrFun (congrFun hS_bot_right 0) 0
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, ↓reduceIte] at h1
    simpa [hij, Fintype.sum_sum_type, Matrix.fromBlocks, Fintype.sum_unique] using h1

theorem lorentzBoostMatrix_conj_J {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    lorentzJ n * lorentzBoostMatrix s * lorentzJ n = lorentzBoostMatrix (-s) := by
  ext i j
  simp only [Matrix.mul_apply, lorentzJ_apply, lorentzBoostMatrix_apply, mul_ite, mul_zero,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;> rcases hj : finSumFinEquiv.symm j with j₁ | j₂
  · have hi_ne : i ≠ Fin.last n := by
      intro h; subst h; simp at hi
    have hj_ne : j ≠ Fin.last n := by
      intro h; subst h; simp at hj
    simp [hi_ne, hj_ne, Matrix.fromBlocks, Matrix.vecMulVec_apply]
  · fin_cases j₂
    have hi_ne : i ≠ Fin.last n := by
      intro h; subst h; simp at hi
    have hj_eq : j = Fin.last n := finSumFinEquiv.symm.injective (by simp [hj])
    simp [hi_ne, hj_eq, Matrix.fromBlocks]
  · fin_cases i₂
    have hi_eq : i = Fin.last n := finSumFinEquiv.symm.injective (by simp [hi])
    have hj_ne : j ≠ Fin.last n := by
      intro h; subst h; simp at hj
    simp [hi_eq, hj_ne, Matrix.fromBlocks]
  · fin_cases i₂; fin_cases j₂
    have hi_eq : i = Fin.last n := finSumFinEquiv.symm.injective (by simp [hi])
    have hj_eq : j = Fin.last n := finSumFinEquiv.symm.injective (by simp [hj])
    simp [hi_eq, hj_eq, Matrix.fromBlocks]

/-- Action of the Lorentz boost $S_{\mathbf{s}}$ on the base point $o = (\mathbf{0}; 1)$ gives
$S_{\mathbf{s}} o = (\mathbf{s}; \sqrt{1 + \|\mathbf{s}\|^2}) \in H^n$ (Proposition 3.1). -/
theorem lorentzBoostMatrix_mulVec_base {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    WithLp.toLp 2 (lorentzBoostMatrix s *ᵥ (hyperbolicBasepoint n).ofLp) =
      minkowskiAmbient (Real.sqrt (1 + ⟪s, s⟫_ℝ), s) := by
  ext i
  simp only [lorentzBoostMatrix_apply, hyperbolicBasepoint, minkowskiAmbient, Matrix.mulVec,
    dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte]
  refine Fin.lastCases ?_ ?_ i
  · simp [Matrix.fromBlocks]
  · intro k
    simp [Matrix.fromBlocks]

/-- Proposition 3.1 (Polar decomposition of $O(n, 1)$, `CSI.tex` lines 623–638):
every $A \in O(n, 1)$ factors as $A = U S_{\mathbf{s}}$ where
$U = \mathrm{diag}(\widetilde{U}, u)$ with $\widetilde{U}^T \widetilde{U} = I_n$ and $u = \pm 1$,
and $S_{\mathbf{s}}$ is the Lorentz boost for $\mathbf{s} \in \mathbb{R}^n$. -/
theorem lorentz_polar_decomposition {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ} (hA : A ∈ lorentzGroup n) :
    ∃ (U_tilde : Matrix (Fin n) (Fin n) ℝ) (u : ℝ) (s : EuclideanSpace ℝ (Fin n)),
      U_tildeᵀ * U_tilde = 1 ∧ (u = 1 ∨ u = -1) ∧
      (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
        lorentzOrthBlock U_tilde u * lorentzBoostMatrix s := by
  have hAJ : (A : Matrix _ _ ℝ)ᵀ * lorentzJ n * (A : Matrix _ _ ℝ) = lorentzJ n :=
    (mem_lorentzGroup_iff_transpose_mul_J_mul n A).mp hA
  have hAinvJ : (A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) ∈ lorentzGroup n :=
    (lorentzGroup n).inv_mem hA
  have hAinv_orth : ((A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) : Matrix _ _ ℝ)ᵀ *
      lorentzJ n * ((A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) : Matrix _ _ ℝ) =
      lorentzJ n :=
    (mem_lorentzGroup_iff_transpose_mul_J_mul n A⁻¹).mp hAinvJ
  let w : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (((A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) : Matrix _ _ ℝ) *ᵥ
      (hyperbolicBasepoint n).ofLp)
  have hw_inner : minkowskiInner w w = 1 := by
    have hquad : ∀ (M N : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (v : Fin (n + 1) → ℝ),
        dotProduct (M *ᵥ v) (N *ᵥ (M *ᵥ v)) = dotProduct v ((Mᵀ * N * M) *ᵥ v) := by
      intro M N v
      calc dotProduct (M *ᵥ v) (N *ᵥ (M *ᵥ v))
          = ((M *ᵥ v) ᵥ* N) ⬝ᵥ (M *ᵥ v) := Matrix.dotProduct_mulVec _ _ _
        _ = ((v ᵥ* Mᵀ) ᵥ* N) ⬝ᵥ (M *ᵥ v) := by
            rw [← Matrix.transpose_transpose M, Matrix.mulVec_transpose,
              Matrix.transpose_transpose]
        _ = (v ᵥ* (Mᵀ * N)) ⬝ᵥ (M *ᵥ v) := by rw [Matrix.vecMul_vecMul]
        _ = v ⬝ᵥ ((Mᵀ * N) *ᵥ (M *ᵥ v)) := (Matrix.dotProduct_mulVec _ _ _).symm
        _ = v ⬝ᵥ (((Mᵀ * N) * M) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
    calc minkowskiInner w w
        = dotProduct (hyperbolicBasepoint n).ofLp
            ((((A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) : Matrix _ _ ℝ)ᵀ *
              lorentzJ n *
              ((A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) : Matrix _ _ ℝ)) *ᵥ
              (hyperbolicBasepoint n).ofLp) := by
          rw [minkowskiInner_apply]
          dsimp only [w, WithLp.ofLp_toLp]
          exact hquad _ _ _
      _ = dotProduct (hyperbolicBasepoint n).ofLp
            (lorentzJ n *ᵥ (hyperbolicBasepoint n).ofLp) := by rw [hAinv_orth]
      _ = 1 := minkowskiInner_hyperbolicBasepoint n
  set wt := w.ofLp (Fin.last n)
  have hwt_sq : wt ^ 2 = 1 + ⟪spatialPart w, spatialPart w⟫_ℝ := by
    have h := hw_inner
    rw [minkowskiInner_eq_time_sub_spatial] at h
    dsimp [wt]
    linarith [sq (w.ofLp (Fin.last n))]
  have hwt_ne : wt ≠ 0 := by
    intro h0
    have hnonneg : 0 ≤ ⟪spatialPart w, spatialPart w⟫_ℝ := real_inner_self_nonneg
    rw [h0] at hwt_sq
    linarith
  let u : ℝ := if 0 < wt then 1 else -1
  have hu_cases : u = 1 ∨ u = -1 := by
    dsimp [u]; split_ifs <;> simp
  have hu_sq : u ^ 2 = 1 := by rcases hu_cases with h | h <;> simp [h]
  have hu_wt : u * wt = Real.sqrt (1 + ⟪spatialPart w, spatialPart w⟫_ℝ) := by
    dsimp [u]
    split_ifs with hpos
    · rw [one_mul, ← hwt_sq, Real.sqrt_sq hpos.le]
    · have hneg : wt < 0 := lt_of_le_of_ne (not_lt.mp hpos) hwt_ne
      rw [← hwt_sq, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
      ring
  let s : EuclideanSpace ℝ (Fin n) := (-u) • spatialPart w
  have hs_norm : ⟪s, s⟫_ℝ = ⟪spatialPart w, spatialPart w⟫_ℝ := by
    simp only [s, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    calc (-u) * ((-u) * ⟪spatialPart w, spatialPart w⟫_ℝ)
        = u ^ 2 * ⟪spatialPart w, spatialPart w⟫_ℝ := by ring
      _ = ⟪spatialPart w, spatialPart w⟫_ℝ := by rw [hu_sq, one_mul]
  let U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * lorentzBoostMatrix (-s)
  have hUo : U *ᵥ (hyperbolicBasepoint n).ofLp = u • (hyperbolicBasepoint n).ofLp := by
    have hboost_o : lorentzBoostMatrix (-s) *ᵥ (hyperbolicBasepoint n).ofLp = u • w.ofLp := by
      have hb := congrArg WithLp.ofLp (lorentzBoostMatrix_mulVec_base (-s))
      ext i
      have hbi := congrFun hb i
      change (lorentzBoostMatrix (-s) *ᵥ (hyperbolicBasepoint n).ofLp) i = _ at hbi
      rw [hbi]
      refine Fin.lastCases ?_ ?_ i
      · simp only [minkowskiAmbient, WithLp.ofLp_toLp, Fin.lastCases_last, inner_neg_left,
          inner_neg_right, neg_neg, hs_norm, hu_wt, Pi.smul_apply, smul_eq_mul, wt]
      · intro k
        simp only [minkowskiAmbient, WithLp.ofLp_toLp, Fin.lastCases_castSucc, Pi.smul_apply,
          smul_eq_mul, s, spatialPart]
        change -(-u * w.ofLp k.castSucc) = u * w.ofLp k.castSucc
        ring
    calc U *ᵥ (hyperbolicBasepoint n).ofLp
        = (A : Matrix _ _ ℝ) *ᵥ (lorentzBoostMatrix (-s) *ᵥ (hyperbolicBasepoint n).ofLp) := by
          rw [Matrix.mulVec_mulVec]
      _ = (A : Matrix _ _ ℝ) *ᵥ (u • w.ofLp) := by rw [hboost_o]
      _ = u • ((A : Matrix _ _ ℝ) *ᵥ
            (((A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) : Matrix _ _ ℝ) *ᵥ
              (hyperbolicBasepoint n).ofLp)) := by
          rw [Matrix.mulVec_smul]
      _ = u • (((A : Matrix _ _ ℝ) *
            ((A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) : Matrix _ _ ℝ)) *ᵥ
              (hyperbolicBasepoint n).ofLp) := by
          rw [Matrix.mulVec_mulVec]
      _ = u • (hyperbolicBasepoint n).ofLp := by
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hU_orth : Uᵀ * lorentzJ n * U = lorentzJ n := by
    have hB_orth : (lorentzBoostMatrix (-s))ᵀ * lorentzJ n * lorentzBoostMatrix (-s) =
        lorentzJ n := by
      rw [lorentzBoostMatrix_transpose]
      have hconj := lorentzBoostMatrix_conj_J (-s)
      rw [neg_neg] at hconj
      calc lorentzBoostMatrix (-s) * lorentzJ n * lorentzBoostMatrix (-s)
          = (lorentzJ n * lorentzJ n) * lorentzBoostMatrix (-s) * lorentzJ n *
              lorentzBoostMatrix (-s) := by rw [lorentzJ_sq, Matrix.one_mul]
        _ = lorentzJ n * (lorentzJ n * lorentzBoostMatrix (-s) * lorentzJ n) *
              lorentzBoostMatrix (-s) := by simp only [Matrix.mul_assoc]
        _ = lorentzJ n * lorentzBoostMatrix s * lorentzBoostMatrix (-s) := by rw [hconj]
        _ = lorentzJ n * (lorentzBoostMatrix s * lorentzBoostMatrix (-s)) := by
            simp only [Matrix.mul_assoc]
        _ = lorentzJ n := by rw [lorentzBoostMatrix_mul_neg, Matrix.mul_one]
    calc Uᵀ * lorentzJ n * U
        = (lorentzBoostMatrix (-s))ᵀ * ((A : Matrix _ _ ℝ)ᵀ * lorentzJ n * (A : Matrix _ _ ℝ)) *
            lorentzBoostMatrix (-s) := by
          simp only [U, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (lorentzBoostMatrix (-s))ᵀ * lorentzJ n * lorentzBoostMatrix (-s) := by rw [hAJ]
      _ = lorentzJ n := hB_orth
  have hU_last_col : ∀ i : Fin (n + 1), U i (Fin.last n) = if i = Fin.last n then u else 0 := by
    intro i
    have hi := congrFun hUo i
    simpa [hyperbolicBasepoint, Matrix.mulVec, dotProduct, Pi.single_apply] using hi
  have hU_last_row : ∀ j : Fin (n + 1), U (Fin.last n) j = if j = Fin.last n then u else 0 := by
    intro j
    have hcol_j := congrFun (congrFun hU_orth (Fin.last n)) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, lorentzJ_apply] at hcol_j
    have hsum_left :
        (∑ x : Fin (n + 1),
          (∑ k : Fin (n + 1), U k (Fin.last n) *
            (if k = x then (if k = Fin.last n then (1 : ℝ) else -1) else 0)) * U x j) =
          u * U (Fin.last n) j := by
      simp only [hU_last_col, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp
    rw [hsum_left] at hcol_j
    by_cases hj : j = Fin.last n
    · subst hj
      simp [hU_last_col]
    · have hj' : Fin.last n ≠ j := Ne.symm hj
      simp only [hj', ↓reduceIte] at hcol_j
      simp only [hj, ↓reduceIte]
      have hu_ne : u ≠ 0 := by rcases hu_cases with h | h <;> simp [h]
      exact (mul_eq_zero.mp hcol_j).resolve_left hu_ne
  let U_tilde : Matrix (Fin n) (Fin n) ℝ := fun a b ↦ U a.castSucc b.castSucc
  refine ⟨U_tilde, u, s, ?_, hu_cases, ?_⟩
  · ext a b
    have hab := congrFun (congrFun hU_orth a.castSucc) b.castSucc
    simp only [Matrix.mul_apply, Matrix.transpose_apply, lorentzJ_apply, Fin.sum_univ_castSucc,
      Fin.castSucc_ne_last, ↓reduceIte, hU_last_row, zero_mul, add_zero, Fin.castSucc_inj] at hab
    simp only [mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, add_zero] at hab
    change ∑ x : Fin n, U x.castSucc a.castSucc * U x.castSucc b.castSucc =
      if a = b then (1 : ℝ) else 0
    have hneg : -(∑ x : Fin n, U x.castSucc a.castSucc * U x.castSucc b.castSucc) =
        -(if a = b then (1 : ℝ) else 0) := by
      rw [← Finset.sum_neg_distrib]
      calc ∑ x : Fin n, -(U x.castSucc a.castSucc * U x.castSucc b.castSucc)
          = ∑ x : Fin n, -U x.castSucc a.castSucc * U x.castSucc b.castSucc := by
            refine Finset.sum_congr rfl fun x _ ↦ by ring
        _ = if a = b then -1 else 0 := hab
        _ = -(if a = b then (1 : ℝ) else 0) := by by_cases h : a = b <;> simp [h]
    linarith
  · have hU_eq : U = lorentzOrthBlock U_tilde u := by
      ext i j
      rw [lorentzOrthBlock_apply]
      refine Fin.lastCases ?_ ?_ i <;> refine Fin.lastCases ?_ ?_ j
      · simp [Matrix.fromBlocks, hU_last_col]
      · intro b
        simp [Matrix.fromBlocks, hU_last_row, Fin.castSucc_ne_last]
      · intro a
        simp [Matrix.fromBlocks, hU_last_col, Fin.castSucc_ne_last]
      · intro a b
        simp [Matrix.fromBlocks, U_tilde]
    calc (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
        = (A : Matrix _ _ ℝ) * (lorentzBoostMatrix (-s) * lorentzBoostMatrix s) := by
          have hb := lorentzBoostMatrix_mul_neg (-s)
          rw [neg_neg] at hb
          rw [hb, Matrix.mul_one]
      _ = U * lorentzBoostMatrix s := by simp only [U, Matrix.mul_assoc]
      _ = lorentzOrthBlock U_tilde u * lorentzBoostMatrix s := by rw [hU_eq]

/-- Spatial SPD block $\widetilde{S} = I_n + \frac{1}{s_t + 1} \mathbf{s} \mathbf{s}^T =
\sqrt{I_n + \mathbf{s}\mathbf{s}^T}$ of the Lorentz boost $S_{\mathbf{s}}$
(Proposition 3.1, `CSI.tex` line 627). -/
noncomputable def lorentzBoostSpatialBlock {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 + (Real.sqrt (1 + ⟪s, s⟫_ℝ) + 1)⁻¹ • Matrix.vecMulVec s.ofLp s.ofLp

/-- $\widetilde{S}^2 = I_n + \mathbf{s} \mathbf{s}^T$ (`CSI.tex` lines 627 & 637). -/
theorem lorentzBoostSpatialBlock_sq {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    lorentzBoostSpatialBlock s ^ 2 = 1 + Matrix.vecMulVec s.ofLp s.ofLp := by
  set st := Real.sqrt (1 + ⟪s, s⟫_ℝ)
  have hst_nonneg : 0 ≤ st := Real.sqrt_nonneg _
  have hst_pos : st + 1 ≠ 0 := by linarith
  have h0 : (0 : ℝ) ≤ ⟪s, s⟫_ℝ := real_inner_self_nonneg
  have hst_sq : st ^ 2 = 1 + ⟪s, s⟫_ℝ := Real.sq_sqrt (by linarith)
  have hinner : ∑ k : Fin n, s.ofLp k ^ 2 = st ^ 2 - 1 := by
    have h := hst_sq
    rw [real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    linarith
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.vecMulVec s.ofLp s.ofLp
  have hM_sq : M * M = (st ^ 2 - 1) • M := by
    ext a b
    simp only [M, Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ j : Fin n, s.ofLp a * s.ofLp j * (s.ofLp j * s.ofLp b)
        = (∑ j : Fin n, s.ofLp j ^ 2) * (s.ofLp a * s.ofLp b) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (st ^ 2 - 1) * (s.ofLp a * s.ofLp b) := by rw [hinner]
  change (1 + (st + 1)⁻¹ • M) ^ 2 = 1 + M
  rw [sq, add_mul, one_mul, mul_add, mul_one, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    smul_smul, hM_sq, smul_smul]
  have hc : (st + 1)⁻¹ + ((st + 1)⁻¹ + ((st + 1)⁻¹ * (st + 1)⁻¹) * (st ^ 2 - 1)) = 1 := by
    field_simp
    ring
  calc 1 + (st + 1)⁻¹ • M + ((st + 1)⁻¹ • M + (((st + 1)⁻¹ * (st + 1)⁻¹) * (st ^ 2 - 1)) • M)
      = 1 + ((st + 1)⁻¹ + ((st + 1)⁻¹ + ((st + 1)⁻¹ * (st + 1)⁻¹) * (st ^ 2 - 1))) • M := by
        module
    _ = 1 + M := by rw [hc, one_smul]

/-- The spatial block $\widetilde{S} = \sqrt{I_n + \mathbf{s} \mathbf{s}^T}$ is symmetric positive
definite (`CSI.tex` line 627). -/
theorem lorentzBoostSpatialBlock_posDef {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    (lorentzBoostSpatialBlock s).PosDef := by
  have hc : 0 ≤ (Real.sqrt (1 + ⟪s, s⟫_ℝ) + 1)⁻¹ := by
    have h0 : 0 ≤ Real.sqrt (1 + ⟪s, s⟫_ℝ) := Real.sqrt_nonneg _
    positivity
  have hpsd : (Matrix.vecMulVec s.ofLp s.ofLp).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star s.ofLp
  exact Matrix.PosDef.one.add_posSemidef (hpsd.smul hc)

/-- Boost squaring formula $S_{\mathbf{u}}^2 = S_{2 u_t \mathbf{u}} =
\begin{pmatrix} I_n + 2 \mathbf{u}\mathbf{u}^T & 2 u_t \mathbf{u} \\
2 u_t \mathbf{u}^T & 1 + 2 \mathbf{u}^T \mathbf{u} \end{pmatrix}$ (`CSI.tex` Eq. `eq:Hquad`,
line 666). -/
theorem lorentzBoostMatrix_sq_eq {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    lorentzBoostMatrix u * lorentzBoostMatrix u =
      lorentzBoostMatrix ((2 * Real.sqrt (1 + ⟪u, u⟫_ℝ)) • u) := by
  set ut := Real.sqrt (1 + ⟪u, u⟫_ℝ)
  have hut_nonneg : 0 ≤ ut := Real.sqrt_nonneg _
  have h0 : (0 : ℝ) ≤ ⟪u, u⟫_ℝ := real_inner_self_nonneg
  have hut_sq : ut ^ 2 = 1 + ⟪u, u⟫_ℝ := Real.sq_sqrt (by linarith)
  have hut_pos : 0 < ut := by nlinarith
  have hut1_ne : ut + 1 ≠ 0 := by linarith
  have hinner : ∑ k : Fin n, u.ofLp k ^ 2 = ut ^ 2 - 1 := by
    have h := hut_sq
    rw [real_inner_self_eq_norm_sq, PiLp.norm_sq_eq_of_L2] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    linarith
  have h2ut_norm : Real.sqrt (1 + ⟪(2 * ut) • u, (2 * ut) • u⟫_ℝ) = 2 * ut ^ 2 - 1 := by
    have h1 : 1 + ⟪(2 * ut) • u, (2 * ut) • u⟫_ℝ = (2 * ut ^ 2 - 1) ^ 2 := by
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      nlinarith
    rw [h1, Real.sqrt_sq (by nlinarith)]
  have htop_left :
      (1 + (ut + 1)⁻¹ • Matrix.vecMulVec u.ofLp u.ofLp) *
          (1 + (ut + 1)⁻¹ • Matrix.vecMulVec u.ofLp u.ofLp) +
        (Matrix.of fun a (_ : Fin 1) ↦ u.ofLp a) *
          (Matrix.of fun (_ : Fin 1) b ↦ u.ofLp b) =
      1 + (2 * ut ^ 2 - 1 + 1)⁻¹ •
        Matrix.vecMulVec (((2 * ut) • u).ofLp) (((2 * ut) • u).ofLp) := by
    have hsq := lorentzBoostSpatialBlock_sq u
    rw [sq, lorentzBoostSpatialBlock] at hsq
    change (1 + (ut + 1)⁻¹ • Matrix.vecMulVec u.ofLp u.ofLp) *
        (1 + (ut + 1)⁻¹ • Matrix.vecMulVec u.ofLp u.ofLp) + _ = _
    rw [hsq]
    ext a b
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
      Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_unique, WithLp.ofLp_smul,
      Pi.smul_apply]
    have hut2_ne : 2 * ut ^ 2 ≠ 0 := by positivity
    have hsimp : (2 * ut ^ 2 - 1 + 1) = 2 * ut ^ 2 := by ring
    rw [hsimp]
    field_simp
    ring
  have htop_right :
      (1 + (ut + 1)⁻¹ • Matrix.vecMulVec u.ofLp u.ofLp) *
          (Matrix.of fun a (_ : Fin 1) ↦ u.ofLp a) +
        (Matrix.of fun a (_ : Fin 1) ↦ u.ofLp a) * Matrix.diagonal (fun _ : Fin 1 ↦ ut) =
      Matrix.of fun a (_ : Fin 1) ↦ ((2 * ut) • u).ofLp a := by
    ext a c
    fin_cases c
    suffices
        ∑ j, ((if a = j then u.ofLp j else 0) + (ut + 1)⁻¹ * (u.ofLp a * u.ofLp j) * u.ofLp j) +
          u.ofLp a * ut = 2 * ut * u.ofLp a by
      simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.vecMulVec_apply,
        Matrix.of_apply, add_mul, Finset.sum_add_distrib]
    have hsum : ∑ j : Fin n, (ut + 1)⁻¹ * (u.ofLp a * u.ofLp j) * u.ofLp j =
        (ut + 1)⁻¹ * u.ofLp a * (ut ^ 2 - 1) := by
      calc ∑ j : Fin n, (ut + 1)⁻¹ * (u.ofLp a * u.ofLp j) * u.ofLp j
          = ((ut + 1)⁻¹ * u.ofLp a) * ∑ j : Fin n, u.ofLp j ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (ut + 1)⁻¹ * u.ofLp a * (ut ^ 2 - 1) := by rw [hinner]
    rw [Finset.sum_add_distrib, hsum]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    field_simp
    ring
  have hbot_left :
      (Matrix.of fun (_ : Fin 1) b ↦ u.ofLp b) *
          (1 + (ut + 1)⁻¹ • Matrix.vecMulVec u.ofLp u.ofLp) +
        Matrix.diagonal (fun _ : Fin 1 ↦ ut) *
          (Matrix.of fun (_ : Fin 1) b ↦ u.ofLp b) =
      Matrix.of fun (_ : Fin 1) b ↦ ((2 * ut) • u).ofLp b := by
    have htr := congrArg Matrix.transpose htop_right
    ext c b
    fin_cases c
    have hb := congrFun (congrFun htr 0) b
    simpa [Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.vecMulVec_apply, eq_comm, mul_comm, mul_left_comm] using hb
  have hbot_right :
      (Matrix.of fun (_ : Fin 1) b ↦ u.ofLp b) *
          (Matrix.of fun a (_ : Fin 1) ↦ u.ofLp a) +
        Matrix.diagonal (fun _ : Fin 1 ↦ ut) * Matrix.diagonal (fun _ : Fin 1 ↦ ut) =
      Matrix.diagonal (fun _ : Fin 1 ↦ 2 * ut ^ 2 - 1) := by
    ext c d
    fin_cases c; fin_cases d
    suffices ∑ x, u.ofLp x * u.ofLp x + ut * ut = 2 * ut ^ 2 - 1 by
      simpa [Matrix.add_apply, Matrix.mul_apply]
    have hsq : ∑ x : Fin n, u.ofLp x * u.ofLp x = ∑ x : Fin n, u.ofLp x ^ 2 :=
      Finset.sum_congr rfl fun x _ ↦ (sq (u.ofLp x)).symm
    rw [hsq, hinner]
    ring
  ext i j
  have hut_def : Real.sqrt (1 + ⟪u, u⟫_ℝ) = ut := rfl
  simp only [Matrix.mul_apply, lorentzBoostMatrix_apply, h2ut_norm, hut_def]
  rw [Equiv.sum_comp finSumFinEquiv.symm (fun k ↦
    Matrix.fromBlocks (1 + (ut + 1)⁻¹ • Matrix.vecMulVec u.ofLp u.ofLp)
      (Matrix.of fun a (_ : Fin 1) ↦ u.ofLp a) (Matrix.of fun (_ : Fin 1) b ↦ u.ofLp b)
      (Matrix.diagonal (fun _ : Fin 1 ↦ ut)) (finSumFinEquiv.symm i) k *
    Matrix.fromBlocks (1 + (ut + 1)⁻¹ • Matrix.vecMulVec u.ofLp u.ofLp)
      (Matrix.of fun a (_ : Fin 1) ↦ u.ofLp a) (Matrix.of fun (_ : Fin 1) b ↦ u.ofLp b)
      (Matrix.diagonal (fun _ : Fin 1 ↦ ut)) k (finSumFinEquiv.symm j))]
  rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;> rcases hj : finSumFinEquiv.symm j with j₁ | j₂
  · have h1 := congrFun (congrFun htop_left i₁) j₁
    simp only [Matrix.add_apply, Matrix.mul_apply] at h1
    simpa [Fintype.sum_sum_type, Matrix.fromBlocks, Fintype.sum_unique] using h1
  · fin_cases j₂
    have h1 := congrFun (congrFun htop_right i₁) 0
    simp only [Matrix.add_apply, Matrix.mul_apply] at h1
    simpa [Fintype.sum_sum_type, Matrix.fromBlocks, Fintype.sum_unique] using h1
  · fin_cases i₂
    have h1 := congrFun (congrFun hbot_left 0) j₁
    simp only [Matrix.add_apply, Matrix.mul_apply] at h1
    simpa [Fintype.sum_sum_type, Matrix.fromBlocks, Fintype.sum_unique] using h1
  · fin_cases i₂; fin_cases j₂
    have h1 := congrFun (congrFun hbot_right 0) 0
    simp only [Matrix.add_apply, Matrix.mul_apply] at h1
    simpa [Fintype.sum_sum_type, Matrix.fromBlocks, Fintype.sum_unique] using h1

/-- Lorentz boost $S_{\mathbf{s}}$ as an element of $\mathrm{GL}(n+1, \mathbb{R})$ with inverse
$S_{-\mathbf{s}}$ (Proposition 3.1). -/
noncomputable def lorentzBoostGL {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ where
  val := lorentzBoostMatrix s
  inv := lorentzBoostMatrix (-s)
  val_inv := lorentzBoostMatrix_mul_neg s
  inv_val := by
    have h := lorentzBoostMatrix_mul_neg (-s)
    rwa [neg_neg] at h

@[simp] theorem lorentzBoostGL_val {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    ((lorentzBoostGL s : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = lorentzBoostMatrix s := rfl

theorem lorentzBoostGL_mem_lorentzGroup {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    lorentzBoostGL s ∈ lorentzGroup n := by
  rw [mem_lorentzGroup_iff_transpose_mul_J_mul, lorentzBoostGL_val, lorentzBoostMatrix_transpose]
  calc lorentzBoostMatrix s * lorentzJ n * lorentzBoostMatrix s
      = (lorentzJ n * lorentzJ n) * lorentzBoostMatrix s * lorentzJ n * lorentzBoostMatrix s := by
        rw [lorentzJ_sq, Matrix.one_mul]
    _ = lorentzJ n * (lorentzJ n * lorentzBoostMatrix s * lorentzJ n) * lorentzBoostMatrix s := by
        simp only [Matrix.mul_assoc]
    _ = lorentzJ n * lorentzBoostMatrix (-s) * lorentzBoostMatrix s := by
        rw [lorentzBoostMatrix_conj_J]
    _ = lorentzJ n * (lorentzBoostMatrix (-s) * lorentzBoostMatrix s) := by
        simp only [Matrix.mul_assoc]
    _ = lorentzJ n := by
        have h := lorentzBoostMatrix_mul_neg (-s)
        rw [neg_neg] at h
        rw [h, Matrix.mul_one]

/-- Every Lorentz boost $S_{\mathbf{s}}$ is symmetric positive definite (`CSI.tex` line 643). -/
theorem lorentzBoostMatrix_posDef {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    (lorentzBoostMatrix s).PosDef := by
  set st := Real.sqrt (1 + ⟪s, s⟫_ℝ)
  have hst_nonneg : 0 ≤ st := Real.sqrt_nonneg _
  have h0 : (0 : ℝ) ≤ ⟪s, s⟫_ℝ := real_inner_self_nonneg
  have hst_sq : st ^ 2 = 1 + ⟪s, s⟫_ℝ := Real.sq_sqrt (by linarith)
  let c : ℝ := (Real.sqrt (2 * (st + 1)))⁻¹
  let u : EuclideanSpace ℝ (Fin n) := c • s
  have h2st_pos : 0 < 2 * (st + 1) := by linarith
  have hc_sq : c ^ 2 = (2 * (st + 1))⁻¹ := by
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt h2st_pos.le]
  have hut : Real.sqrt (1 + ⟪u, u⟫_ℝ) = Real.sqrt ((st + 1) / 2) := by
    congr 1
    rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hs_eq : ⟪s, s⟫_ℝ = st ^ 2 - 1 := by linarith
    have hmul : c * (c * ⟪s, s⟫_ℝ) = c ^ 2 * (st ^ 2 - 1) := by rw [hs_eq]; ring
    rw [hmul, hc_sq]
    have hne : 2 * (st + 1) ≠ 0 := h2st_pos.ne'
    field_simp
    ring
  have h2ut_u : (2 * Real.sqrt (1 + ⟪u, u⟫_ℝ)) • u = s := by
    rw [hut]
    dsimp [u, c]
    rw [smul_smul]
    have hprod : 2 * Real.sqrt ((st + 1) / 2) * (Real.sqrt (2 * (st + 1)))⁻¹ = 1 := by
      have hsq_prod :
          (2 * Real.sqrt ((st + 1) / 2)) ^ 2 = (Real.sqrt (2 * (st + 1))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt h2st_pos.le]
        ring
      have hpos1 : 0 ≤ 2 * Real.sqrt ((st + 1) / 2) := by positivity
      have hpos2 : 0 < Real.sqrt (2 * (st + 1)) := Real.sqrt_pos.mpr h2st_pos
      have heq : 2 * Real.sqrt ((st + 1) / 2) = Real.sqrt (2 * (st + 1)) := by
        nlinarith
      rw [heq, mul_inv_cancel₀ hpos2.ne']
    rw [hprod, one_smul]
  have hsq : lorentzBoostMatrix s =
      star (lorentzBoostMatrix u) * (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
        lorentzBoostMatrix u := by
    have hstar : star (lorentzBoostMatrix u) = lorentzBoostMatrix u :=
      lorentzBoostMatrix_transpose u
    rw [hstar, Matrix.mul_one, lorentzBoostMatrix_sq_eq, h2ut_u]
  have hunit : IsUnit (lorentzBoostMatrix u) := (lorentzBoostGL u).isUnit
  rw [hsq]
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit).mpr Matrix.PosDef.one

/-- $\det(S_{\mathbf{s}}) = 1$ (`CSI.tex` lines 642–643). -/
theorem lorentzBoostMatrix_det {n : ℕ} (s : EuclideanSpace ℝ (Fin n)) :
    (lorentzBoostMatrix s).det = 1 := by
  have hpos : 0 < (lorentzBoostMatrix s).det := (lorentzBoostMatrix_posDef s).det_pos
  have hJ_sq : (lorentzJ n).det * (lorentzJ n).det = 1 := by
    rw [← Matrix.det_mul, lorentzJ_sq, Matrix.det_one]
  have hdet_neg : (lorentzBoostMatrix (-s)).det = (lorentzBoostMatrix s).det := by
    have hc := congrArg Matrix.det (lorentzBoostMatrix_conj_J s)
    rw [Matrix.det_mul, Matrix.det_mul] at hc
    linear_combination -hc + (lorentzBoostMatrix s).det * hJ_sq
  have hprod : (lorentzBoostMatrix s).det * (lorentzBoostMatrix (-s)).det = 1 := by
    rw [← Matrix.det_mul, lorentzBoostMatrix_mul_neg, Matrix.det_one]
  rw [hdet_neg] at hprod
  nlinarith

/-- Every $A \in O(n, 1)$ satisfies $\det(A)^2 = 1$, i.e. $\det(A) = \pm 1$
(`CSI.tex` line 644). -/
theorem lorentzGroup_det_sq {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ} (hA : A ∈ lorentzGroup n) :
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det ^ 2 = 1 := by
  have hAJ := (mem_lorentzGroup_iff_transpose_mul_J_mul n A).mp hA
  have hd := congrArg Matrix.det hAJ
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hd
  have hJ_ne : (lorentzJ n).det ≠ 0 := by
    have hJ2 : (lorentzJ n).det * (lorentzJ n).det = 1 := by
      rw [← Matrix.det_mul, lorentzJ_sq, Matrix.det_one]
    intro h0; rw [h0, zero_mul] at hJ2; norm_num at hJ2
  apply mul_right_cancel₀ hJ_ne
  nlinarith

/-- Special Lorentz group $\mathrm{SO}(n, 1) = \{A \in O(n, 1) \mid \det(A) = 1\}$
(`CSI.tex` line 645). -/
noncomputable def specialLorentzGroup (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) where
  carrier := {A | A ∈ lorentzGroup n ∧ (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ).det = 1}
  one_mem' := ⟨(lorentzGroup n).one_mem, Matrix.det_one⟩
  mul_mem' {A B} hA hB := by
    refine ⟨(lorentzGroup n).mul_mem hA.1 hB.1, ?_⟩
    rw [Units.val_mul, Matrix.det_mul, hA.2, hB.2, one_mul]
  inv_mem' {A} hA := by
    refine ⟨(lorentzGroup n).inv_mem hA.1, ?_⟩
    have hmul : ((A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).det = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
    rw [Matrix.det_mul, hA.2, one_mul] at hmul
    exact hmul

theorem lorentzGroup_mulVec_minkowskiInner {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ} (hA : A ∈ lorentzGroup n)
    (y z : EuclideanSpace ℝ (Fin (n + 1))) :
    minkowskiInner
      (WithLp.toLp 2 ((A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ y.ofLp))
      (WithLp.toLp 2 ((A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ z.ofLp)) =
        minkowskiInner y z := by
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := A
  have hAJ : Mᵀ * lorentzJ n * M = lorentzJ n :=
    (mem_lorentzGroup_iff_transpose_mul_J_mul n A).mp hA
  rw [minkowskiInner_apply, minkowskiInner_apply]
  dsimp only [WithLp.ofLp_toLp]
  change (M *ᵥ y.ofLp) ⬝ᵥ (lorentzJ n *ᵥ (M *ᵥ z.ofLp)) = y.ofLp ⬝ᵥ (lorentzJ n *ᵥ z.ofLp)
  calc (M *ᵥ y.ofLp) ⬝ᵥ (lorentzJ n *ᵥ (M *ᵥ z.ofLp))
      = ((M *ᵥ y.ofLp) ᵥ* lorentzJ n) ⬝ᵥ (M *ᵥ z.ofLp) := Matrix.dotProduct_mulVec _ _ _
    _ = ((y.ofLp ᵥ* Mᵀ) ᵥ* lorentzJ n) ⬝ᵥ (M *ᵥ z.ofLp) := by
        rw [← Matrix.transpose_transpose M, Matrix.mulVec_transpose, Matrix.transpose_transpose]
    _ = (y.ofLp ᵥ* (Mᵀ * lorentzJ n)) ⬝ᵥ (M *ᵥ z.ofLp) := by rw [Matrix.vecMul_vecMul]
    _ = y.ofLp ⬝ᵥ ((Mᵀ * lorentzJ n * M) *ᵥ z.ofLp) := by
        rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    _ = y.ofLp ⬝ᵥ (lorentzJ n *ᵥ z.ofLp) := by rw [hAJ]

/-- Orthochronous Lorentz subgroup $O_0(n, 1) \le O(n, 1)$ mapping the upper hyperboloid
$H^+$ into $H^+$ (`CSI.tex` line 640). -/
noncomputable def orthochronousLorentzGroup (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) where
  carrier := {A | A ∈ lorentzGroup n ∧
    ∀ z : HyperbolicSpace n,
      0 < ((A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ z.1.ofLp) (Fin.last n)}
  one_mem' := ⟨(lorentzGroup n).one_mem, fun z ↦ by simpa using z.2.2⟩
  mul_mem' {A B} hA hB := by
    refine ⟨(lorentzGroup n).mul_mem hA.1 hB.1, fun z ↦ ?_⟩
    let Bz : HyperbolicSpace n :=
      ⟨WithLp.toLp 2 ((B : Matrix _ _ ℝ) *ᵥ z.1.ofLp),
        ⟨by rw [lorentzGroup_mulVec_minkowskiInner hB.1, z.2.1], hB.2 z⟩⟩
    have hAz := hA.2 Bz
    simpa [Bz, Units.val_mul, Matrix.mulVec_mulVec] using hAz
  inv_mem' {A} hA := by
    refine ⟨(lorentzGroup n).inv_mem hA.1, fun z ↦ ?_⟩
    let w : EuclideanSpace ℝ (Fin (n + 1)) :=
      WithLp.toLp 2 (((A⁻¹ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) : Matrix _ _ ℝ) *ᵥ
        z.1.ofLp)
    have hw_inner : minkowskiInner w w = 1 := by
      rw [lorentzGroup_mulVec_minkowskiInner ((lorentzGroup n).inv_mem hA.1), z.2.1]
    have hAw : (A : Matrix _ _ ℝ) *ᵥ w.ofLp = z.1.ofLp := by
      dsimp only [w, WithLp.ofLp_toLp]
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
    by_contra hnot
    have hle : w.ofLp (Fin.last n) ≤ 0 := not_lt.mp hnot
    have hne0 : w.ofLp (Fin.last n) ≠ 0 := by
      intro h0
      have h := hw_inner
      rw [minkowskiInner_eq_time_sub_spatial, h0] at h
      have hnn : (0 : ℝ) ≤ ⟪spatialPart w, spatialPart w⟫_ℝ := real_inner_self_nonneg
      linarith
    have hneg : w.ofLp (Fin.last n) < 0 := lt_of_le_of_ne hle hne0
    let nw : HyperbolicSpace n :=
      ⟨-w, ⟨by rw [← neg_one_smul ℝ w, minkowskiInner_smul_left, minkowskiInner_smul_right,
        hw_inner]; ring, by simp; linarith⟩⟩
    have hpos := hA.2 nw
    have hAnw : ((A : Matrix _ _ ℝ) *ᵥ nw.1.ofLp) (Fin.last n) = -z.1.ofLp (Fin.last n) := by
      dsimp only [nw]
      rw [WithLp.ofLp_neg, Matrix.mulVec_neg, hAw, Pi.neg_apply]
    rw [hAnw] at hpos
    linarith [z.2.2]

/-- Identity component $\mathrm{SO}_0(n, 1) = O_0(n, 1) \cap \mathrm{SO}(n, 1)$ of the Lorentz
group (`CSI.tex` lines 647–648). -/
noncomputable def properOrthochronousLorentzGroup (n : ℕ) :
    Subgroup (Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :=
  orthochronousLorentzGroup n ⊓ specialLorentzGroup n

theorem lorentzBoostGL_mem_properOrthochronousLorentzGroup {n : ℕ}
    (s : EuclideanSpace ℝ (Fin n)) :
    lorentzBoostGL s ∈ properOrthochronousLorentzGroup n := by
  refine ⟨⟨lorentzBoostGL_mem_lorentzGroup s, fun z ↦ ?_⟩,
    ⟨lorentzBoostGL_mem_lorentzGroup s, lorentzBoostMatrix_det s⟩⟩
  have h := one_le_minkowskiInner_of_mem_hyperbolic
    (by
      have hnn : (0 : ℝ) ≤ ⟪-s, -s⟫_ℝ := real_inner_self_nonneg
      have hbm : minkowskiInner (minkowskiAmbient (Real.sqrt (1 + ⟪-s, -s⟫_ℝ), -s))
          (minkowskiAmbient (Real.sqrt (1 + ⟪-s, -s⟫_ℝ), -s)) = 1 := by
        rw [minkowskiInner_self_minkowskiAmbient, TauCeti.minkowskiNormSq_def,
          Real.sq_sqrt (by linarith), real_inner_self_eq_norm_sq]
        ring
      refine ⟨hbm, ?_⟩
      simp only [minkowskiAmbient_last]
      exact Real.sqrt_pos.mpr (by linarith))
    z.2
  rw [minkowskiInner_eq_time_sub_spatial] at h
  simp only [minkowskiAmbient_last, inner_neg_left, inner_neg_right, neg_neg] at h
  have hlast :
      ((lorentzBoostMatrix s) *ᵥ z.1.ofLp) (Fin.last n) =
        Real.sqrt (1 + ⟪s, s⟫_ℝ) * z.1.ofLp (Fin.last n) -
          ⟪spatialPart (minkowskiAmbient (Real.sqrt (1 + ⟪s, s⟫_ℝ), -s)), spatialPart z.1⟫_ℝ := by
    simp only [lorentzBoostMatrix_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
      PiLp.inner_apply, spatialPart, minkowskiAmbient_castSucc]
    have hlast_eq : finSumFinEquiv.symm (Fin.last n) = Sum.inr 0 := by
      apply finSumFinEquiv.injective
      simp
    have hcast_eq : ∀ k : Fin n, finSumFinEquiv.symm k.castSucc = Sum.inl k := by
      intro k
      apply finSumFinEquiv.injective
      simp
    simp only [hlast_eq, hcast_eq, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.of_apply, Matrix.diagonal_apply_eq, WithLp.ofLp_neg, Pi.neg_apply, RCLike.inner_apply,
      conj_trivial, mul_neg, Finset.sum_neg_distrib]
    have hcomm : ∑ x : Fin n, z.1.ofLp x.castSucc * s.ofLp x =
        ∑ x : Fin n, s.ofLp x * z.1.ofLp x.castSucc :=
      Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
    rw [hcomm]
    ring
  rw [lorentzBoostGL_val, hlast]
  linarith

/-- Transitive action of $\mathrm{SO}_0(n, 1)$ (and $O_0(n, 1)$) on $H^n$ (`CSI.tex` line 650):
for every $z \in H^n$, $S_{\mathbf{s}} o = z$ where $\mathbf{s}$ is the spatial part of $z$. -/
theorem properOrthochronousLorentzGroup_transitive {n : ℕ} (z : HyperbolicSpace n) :
    ∃ A ∈ properOrthochronousLorentzGroup n,
      WithLp.toLp 2 ((A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ (hyperbolicBasepoint n).ofLp) =
        z.1 := by
  refine ⟨lorentzBoostGL (spatialPart z.1),
    lorentzBoostGL_mem_properOrthochronousLorentzGroup (spatialPart z.1), ?_⟩
  rw [lorentzBoostGL_val, lorentzBoostMatrix_mulVec_base]
  have hzt : Real.sqrt (1 + ⟪spatialPart z.1, spatialPart z.1⟫_ℝ) = z.1.ofLp (Fin.last n) := by
    have hz := z.2.1
    rw [minkowskiInner_eq_time_sub_spatial] at hz
    have hsq : 1 + ⟪spatialPart z.1, spatialPart z.1⟫_ℝ = z.1.ofLp (Fin.last n) ^ 2 := by
      linarith [sq (z.1.ofLp (Fin.last n))]
    rw [hsq, Real.sqrt_sq z.2.2.le]
  ext i
  refine Fin.lastCases ?_ ?_ i
  · rw [minkowskiAmbient_last, hzt]
  · intro k; simp [spatialPart]

/-- Stabilizer characterization at $o = (\mathbf{0}; 1)$ in $O(n, 1)$ (`CSI.tex` lines 650–653,
establishing $H^n \simeq O_0(n, 1) / O(n)$): for $A \in O(n, 1)$, $A o = o$ iff
$A = \mathrm{diag}(\widetilde{U}, 1)$ for an orthogonal matrix $\widetilde{U} \in O(n)$. -/
theorem lorentzGroup_stabilizer_basepoint_iff {n : ℕ}
    {A : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ} (hA : A ∈ lorentzGroup n) :
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *ᵥ (hyperbolicBasepoint n).ofLp =
        (hyperbolicBasepoint n).ofLp ↔
      ∃ U_tilde : Matrix (Fin n) (Fin n) ℝ,
        U_tildeᵀ * U_tilde = 1 ∧
        (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = lorentzOrthBlock U_tilde 1 := by
  constructor
  · intro hfix
    obtain ⟨U_tilde, u, s, hU_orth, hu_cases, hfac⟩ := lorentz_polar_decomposition hA
    have hs_zero : s = 0 := by
      have hinv_fix :
          (lorentzBoostMatrix s) *ᵥ (hyperbolicBasepoint n).ofLp =
            (lorentzOrthBlock U_tildeᵀ u) *ᵥ (hyperbolicBasepoint n).ofLp := by
        have hU_inv : lorentzOrthBlock U_tildeᵀ u * lorentzOrthBlock U_tilde u = 1 := by
          ext i j
          simp only [Matrix.mul_apply, lorentzOrthBlock_apply, Matrix.one_apply]
          rw [Equiv.sum_comp finSumFinEquiv.symm (fun k ↦
            Matrix.fromBlocks U_tildeᵀ 0 0 (Matrix.diagonal (fun _ : Fin 1 ↦ u))
              (finSumFinEquiv.symm i) k *
            Matrix.fromBlocks U_tilde 0 0 (Matrix.diagonal (fun _ : Fin 1 ↦ u))
              k (finSumFinEquiv.symm j))]
          rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;>
            rcases hj : finSumFinEquiv.symm j with j₁ | j₂
          · have hij : (i = j) ↔ (i₁ = j₁) := by
              rw [← finSumFinEquiv.symm.injective.eq_iff, hi, hj, Sum.inl.injEq]
            have h1 := congrFun (congrFun hU_orth i₁) j₁
            simp only [Matrix.mul_apply, Matrix.one_apply] at h1
            simpa [hij, Fintype.sum_sum_type, Matrix.fromBlocks, Fintype.sum_unique] using h1
          · fin_cases j₂
            have hij : i ≠ j := by intro h; subst h; rw [hi] at hj; cases hj
            simp [hij, Fintype.sum_sum_type, Matrix.fromBlocks]
          · fin_cases i₂
            have hij : i ≠ j := by intro h; subst h; rw [hi] at hj; cases hj
            simp [hij, Fintype.sum_sum_type, Matrix.fromBlocks]
          · fin_cases i₂; fin_cases j₂
            have hij : i = j := finSumFinEquiv.symm.injective (hi.trans hj.symm)
            have hu2 : u * u = 1 := by rcases hu_cases with rfl | rfl <;> norm_num
            simpa [hij, Fintype.sum_sum_type, Matrix.fromBlocks, Fintype.sum_unique] using hu2
        have h1 := congrArg (lorentzOrthBlock U_tildeᵀ u *ᵥ ·) hfix
        rw [hfac, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hU_inv, Matrix.one_mul] at h1
        exact h1
      have hb := congrArg WithLp.ofLp (lorentzBoostMatrix_mulVec_base s)
      rw [hinv_fix] at hb
      ext k
      have hk := congrFun hb k.castSucc
      have hcast : finSumFinEquiv.symm k.castSucc = Sum.inl k := by
        apply finSumFinEquiv.injective; simp
      have hlast : finSumFinEquiv.symm (Fin.last n) = Sum.inr 0 := by
        apply finSumFinEquiv.injective; simp
      simpa [lorentzOrthBlock_apply, hyperbolicBasepoint, Matrix.mulVec, dotProduct,
        Pi.single_apply, hcast, hlast, Matrix.fromBlocks] using hk.symm
    subst hs_zero
    have hboost0 : lorentzBoostMatrix (0 : EuclideanSpace ℝ (Fin n)) = 1 := by
      ext i j
      simp only [lorentzBoostMatrix_apply, inner_zero_right, add_zero, Real.sqrt_one,
        WithLp.ofLp_zero, Matrix.one_apply]
      rcases hi : finSumFinEquiv.symm i with i₁ | i₂ <;>
        rcases hj : finSumFinEquiv.symm j with j₁ | j₂
      · have hij : (i = j) ↔ (i₁ = j₁) := by
          rw [← finSumFinEquiv.symm.injective.eq_iff, hi, hj, Sum.inl.injEq]
        simp [hij, Matrix.fromBlocks, Matrix.one_apply]
      · fin_cases j₂
        have hij : i ≠ j := by intro h; subst h; rw [hi] at hj; cases hj
        simp [hij, Matrix.fromBlocks]
      · fin_cases i₂
        have hij : i ≠ j := by intro h; subst h; rw [hi] at hj; cases hj
        simp [hij, Matrix.fromBlocks]
      · fin_cases i₂; fin_cases j₂
        have hij : i = j := finSumFinEquiv.symm.injective (hi.trans hj.symm)
        simp [hij, Matrix.fromBlocks]
    rw [hboost0, Matrix.mul_one] at hfac
    have hu1 : u = 1 := by
      have hlast := congrFun hfix (Fin.last n)
      have hl : finSumFinEquiv.symm (Fin.last n) = Sum.inr 0 := by
        apply finSumFinEquiv.injective; simp
      rw [hfac] at hlast
      simpa [lorentzOrthBlock_apply, hyperbolicBasepoint, Matrix.mulVec, dotProduct,
        Pi.single_apply, hl, Matrix.fromBlocks] using hlast
    exact ⟨U_tilde, hU_orth, by rwa [hu1] at hfac⟩
  · rintro ⟨U_tilde, _, hfac⟩
    rw [hfac]
    ext i
    simp only [lorentzOrthBlock_apply, hyperbolicBasepoint, Matrix.mulVec, dotProduct,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hl : finSumFinEquiv.symm (Fin.last n) = Sum.inr 0 := by
      apply finSumFinEquiv.injective; simp
    refine Fin.lastCases ?_ ?_ i
    · simp [hl, Matrix.fromBlocks]
    · intro k
      have hk : finSumFinEquiv.symm k.castSucc = Sum.inl k := by
        apply finSumFinEquiv.injective; simp
      simp [hk, hl, Matrix.fromBlocks, Fin.castSucc_ne_last]

end LorentzGroup

end Papers.arxiv_2308_16012
