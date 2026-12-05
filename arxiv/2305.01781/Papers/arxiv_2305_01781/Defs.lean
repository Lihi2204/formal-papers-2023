module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "A method for finding a
   solution to the nonsmooth differential inclusion of a special structure", arXiv:2305.01781,
   https://arxiv.org/abs/2305.01781v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.LpMinkowski.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Phase Vectors and Finite-Dimensional Superdifferentials (`arXiv:2305.01781v1`)

Euclidean phase spaces, matrix row pairings, right-hand directional derivatives, and
Demyanov–Rubinov finite-dimensional superdifferential calculus for Section 2 of Alexander Fominyh,
*"A method for finding a solution to the nonsmooth differential inclusion of a special structure"*
(`arXiv:2305.01781v1`).

## Main declarations

* `Papers.arxiv_2305_01781.PhaseVec`, `Papers.arxiv_2305_01781.PhasePair`,
  `Papers.arxiv_2305_01781.phaseL1Norm`: Euclidean phase space $\mathbb{R}^n$, product space
  $\mathbb{R}^n \times \mathbb{R}^n$ with Euclidean norm, and coordinate $\ell^1$ norm
  $|x| = \sum_{j=1}^n |x_j|$.
* `Papers.arxiv_2305_01781.HasRightDirDerivAt`, `Papers.arxiv_2305_01781.rightDirDeriv`:
  right-hand directional derivative $\frac{\partial h(x)}{\partial d}$ and little-$o$ expansion.
* `Papers.arxiv_2305_01781.HasSuperdiffAt`, `Papers.arxiv_2305_01781.IsSuperdifferentiableAt`:
  finite-dimensional Demyanov–Rubinov superdifferential, uniqueness, Fréchet
  gradient singleton rule, sum rules, and half-square rules.

## Source correspondence

* `template.tex:60–95`:
  Euclidean norms, support functions, and finite-dimensional superdifferentials.
* `template.tex:515–518`: positive-value and zero-value half-square superdifferential rules.

## Formalization Notes

None in this module.
-/

public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2305_01781

/-! ### Phase vectors, product Euclidean space, and matrix row pairings -/

/-- Phase space $\mathbb{R}^n$ equipped with the standard Euclidean inner product and norm. -/
abbrev PhaseVec (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Product space $\mathbb{R}^n \times \mathbb{R}^n$ equipped with the Euclidean $L^2$ norm. -/
abbrev PhasePair (n : ℕ) : Type := WithLp 2 (PhaseVec n × PhaseVec n)

/-- Constructor placing $(x, z) \in \mathbb{R}^n \times \mathbb{R}^n$ into `PhasePair n`. -/
@[expose] noncomputable def mkPhasePair {n : ℕ} (x z : PhaseVec n) : PhasePair n :=
  WithLp.toLp 2 (x, z)

/-- First $\mathbb{R}^n$ component of a `PhasePair n` vector. -/
@[expose] noncomputable def phaseFst {n : ℕ} (w : PhasePair n) : PhaseVec n :=
  w.ofLp.1

/-- Second $\mathbb{R}^n$ component of a `PhasePair n` vector. -/
@[expose] noncomputable def phaseSnd {n : ℕ} (w : PhasePair n) : PhaseVec n :=
  w.ofLp.2

theorem mkPhasePair_def {n : ℕ} (x z : PhaseVec n) :
    mkPhasePair x z = WithLp.toLp 2 (x, z) := by rfl

@[simp]
theorem phaseFst_mkPhasePair {n : ℕ} (x z : PhaseVec n) :
    phaseFst (mkPhasePair x z) = x := by rfl

@[simp]
theorem phaseSnd_mkPhasePair {n : ℕ} (x z : PhaseVec n) :
    phaseSnd (mkPhasePair x z) = z := by rfl

@[simp]
theorem mkPhasePair_eta {n : ℕ} (w : PhasePair n) :
    mkPhasePair (phaseFst w) (phaseSnd w) = w := by rfl

@[ext]
theorem phasePair_ext {n : ℕ} {u v : PhasePair n}
    (h1 : phaseFst u = phaseFst v) (h2 : phaseSnd u = phaseSnd v) : u = v := by
  cases u with | toLp u => cases v with | toLp v =>
  exact congrArg (WithLp.toLp 2) (Prod.ext h1 h2)

@[simp]
theorem mkPhasePair_zero {n : ℕ} : mkPhasePair (0 : PhaseVec n) 0 = 0 := by rfl

@[simp]
theorem phaseFst_zero {n : ℕ} : phaseFst (0 : PhasePair n) = 0 := by rfl

@[simp]
theorem phaseSnd_zero {n : ℕ} : phaseSnd (0 : PhasePair n) = 0 := by rfl

@[simp]
theorem phaseFst_add {n : ℕ} (u v : PhasePair n) :
    phaseFst (u + v) = phaseFst u + phaseFst v := by rfl

@[simp]
theorem phaseSnd_add {n : ℕ} (u v : PhasePair n) :
    phaseSnd (u + v) = phaseSnd u + phaseSnd v := by rfl

@[simp]
theorem phaseFst_sub {n : ℕ} (u v : PhasePair n) :
    phaseFst (u - v) = phaseFst u - phaseFst v := by rfl

@[simp]
theorem phaseSnd_sub {n : ℕ} (u v : PhasePair n) :
    phaseSnd (u - v) = phaseSnd u - phaseSnd v := by rfl

@[simp]
theorem phaseFst_neg {n : ℕ} (u : PhasePair n) :
    phaseFst (-u) = -phaseFst u := by rfl

@[simp]
theorem phaseSnd_neg {n : ℕ} (u : PhasePair n) :
    phaseSnd (-u) = -phaseSnd u := by rfl

@[simp]
theorem phaseFst_smul {n : ℕ} (c : ℝ) (u : PhasePair n) :
    phaseFst (c • u) = c • phaseFst u := by rfl

@[simp]
theorem phaseSnd_smul {n : ℕ} (c : ℝ) (u : PhasePair n) :
    phaseSnd (c • u) = c • phaseSnd u := by rfl

@[simp]
theorem mkPhasePair_add {n : ℕ} (x₁ z₁ x₂ z₂ : PhaseVec n) :
    mkPhasePair (x₁ + x₂) (z₁ + z₂) = mkPhasePair x₁ z₁ + mkPhasePair x₂ z₂ := by rfl

@[simp]
theorem mkPhasePair_smul {n : ℕ} (c : ℝ) (x z : PhaseVec n) :
    mkPhasePair (c • x) (c • z) = c • mkPhasePair x z := by rfl

theorem inner_phasePair {n : ℕ} (u v : PhasePair n) :
    ⟪u, v⟫ = ⟪phaseFst u, phaseFst v⟫ + ⟪phaseSnd u, phaseSnd v⟫ := by
  simp [WithLp.prod_inner_apply, phaseFst, phaseSnd]

theorem norm_sq_phasePair {n : ℕ} (u : PhasePair n) :
    ‖u‖ ^ 2 = ‖phaseFst u‖ ^ 2 + ‖phaseSnd u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_phasePair,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- Standard basis vector $\mathbf{e}_i \in \mathbb{R}^n$. -/
noncomputable def phaseBasis {n : ℕ} (i : Fin n) : PhaseVec n :=
  EuclideanSpace.single i 1

/-- Basis vector $(\mathbf{e}_i, 0) \in \mathbb{R}^n \times \mathbb{R}^n$. -/
noncomputable def pairBasisLeft {n : ℕ} (i : Fin n) : PhasePair n :=
  mkPhasePair (phaseBasis i) 0

/-- Basis vector $(0, \mathbf{e}_i) = \mathbf{e}_{i+n} \in \mathbb{R}^n \times \mathbb{R}^n$. -/
noncomputable def pairBasisRight {n : ℕ} (i : Fin n) : PhasePair n :=
  mkPhasePair 0 (phaseBasis i)

@[simp]
theorem inner_phaseBasis_left {n : ℕ} (i : Fin n) (x : PhaseVec n) :
    ⟪phaseBasis i, x⟫ = x i := by
  simp [phaseBasis, EuclideanSpace.inner_single_left]

@[simp]
theorem inner_phaseBasis_right {n : ℕ} (x : PhaseVec n) (i : Fin n) :
    ⟪x, phaseBasis i⟫ = x i := by
  rw [real_inner_comm, inner_phaseBasis_left]

/-- Coordinate $\ell^1$ norm $|x| = \sum_{j=1}^n |x_j|$ used in inclusion. -/
noncomputable def phaseL1Norm {n : ℕ} (x : PhaseVec n) : ℝ :=
  ∑ j : Fin n, |x j|

theorem phaseL1Norm_def {n : ℕ} (x : PhaseVec n) :
    phaseL1Norm x = ∑ j : Fin n, |x j| := by rfl

@[simp]
theorem phaseL1Norm_zero {n : ℕ} : phaseL1Norm (0 : PhaseVec n) = 0 := by
  simp [phaseL1Norm]

theorem phaseL1Norm_nonneg {n : ℕ} (x : PhaseVec n) : 0 ≤ phaseL1Norm x :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The $i$-th row $A_i'$ of an $n \times n$ matrix $A$ viewed as a vector in `PhaseVec n`. -/
noncomputable def matrixRowVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : PhaseVec n :=
  WithLp.toLp 2 fun j ↦ A i j

/-- Row-vector product $A_i x = \sum_{j=1}^n A_{ij} x_j$. -/
noncomputable def matrixRowDot {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (x : PhaseVec n) : ℝ :=
  ∑ j : Fin n, A i j * x j

theorem matrixRowDot_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (x : PhaseVec n) :
    matrixRowDot A i x = ∑ j : Fin n, A i j * x j := by rfl

@[simp]
theorem inner_matrixRowVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (x : PhaseVec n) :
    ⟪matrixRowVec A i, x⟫ = matrixRowDot A i x := by
  simp [matrixRowVec, matrixRowDot, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

@[simp]
theorem matrixRowDot_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    matrixRowDot A i 0 = 0 := by
  simp [matrixRowDot]

theorem matrixRowDot_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (x y : PhaseVec n) :
    matrixRowDot A i (x + y) = matrixRowDot A i x + matrixRowDot A i y := by
  rw [← inner_matrixRowVec, inner_add_right, inner_matrixRowVec, inner_matrixRowVec]

theorem matrixRowDot_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (c : ℝ) (x : PhaseVec n) :
    matrixRowDot A i (c • x) = c * matrixRowDot A i x := by
  rw [← inner_matrixRowVec, inner_smul_right, inner_matrixRowVec]

/-- The 1D unit sphere $S_1 \subset \mathbb{R}$ consists of $-1$ and $1$. -/
theorem unitSphere_real_eq : Metric.sphere (0 : ℝ) 1 = {(-1 : ℝ), 1} := by
  ext ψ
  simp only [Metric.mem_sphere, dist_zero_right, Real.norm_eq_abs, mem_insert_iff,
    mem_singleton_iff]
  exact abs_eq (by norm_num) |>.trans Or.comm

/-! ### Right-hand directional derivatives and Demyanov–Rubinov superdifferentials -/

section DirectionalSuperdiff

/-- Right-hand directional derivative $\lim_{\alpha \downarrow 0} \alpha^{-1}(h(x + \alpha d)-h(x))$
equal to $v$. -/
def HasRightDirDerivAt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : E → ℝ) (x d : E) (v : ℝ) : Prop :=
  Tendsto (fun α : ℝ ↦ α⁻¹ * (h (x + α • d) - h x)) (𝓝[>] 0) (𝓝 v)

theorem hasRightDirDerivAt_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : E → ℝ) (x d : E) (v : ℝ) :
    HasRightDirDerivAt h x d v =
      Tendsto (fun α : ℝ ↦ α⁻¹ * (h (x + α • d) - h x)) (𝓝[>] 0) (𝓝 v) := by rfl

/-- Value of the right-hand directional derivative $\frac{\partial h(x)}{\partial d}$. -/
noncomputable def rightDirDeriv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (h : E → ℝ) (x d : E) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) fun α : ℝ ↦ α⁻¹ * (h (x + α • d) - h x)

theorem HasRightDirDerivAt.unique {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} {x d : E} {v₁ v₂ : ℝ}
    (h₁ : HasRightDirDerivAt h x d v₁) (h₂ : HasRightDirDerivAt h x d v₂) : v₁ = v₂ :=
  tendsto_nhds_unique h₁ h₂

theorem HasRightDirDerivAt.rightDirDeriv_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} {x d : E} {v : ℝ} (hv : HasRightDirDerivAt h x d v) :
    rightDirDeriv h x d = v :=
  hv.limUnder_eq

/-- Equivalence between right-hand directional differentiability and the little-$o(\alpha)$
increment expansion $h(x + \alpha d) = h(x) + \alpha v + o(\alpha)$ as $\alpha \downarrow 0$
(`template.tex:79–81`, `template.tex:111–115`). -/
theorem hasRightDirDerivAt_iff_littleO {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} {x d : E} {v : ℝ} :
    HasRightDirDerivAt h x d v ↔
      Tendsto (fun α : ℝ ↦ α⁻¹ * (h (x + α • d) - h x - α * v)) (𝓝[>] 0) (𝓝 0) := by
  have hcongr :
      (fun α : ℝ ↦ α⁻¹ * (h (x + α • d) - h x - α * v)) =ᶠ[𝓝[>] 0]
        fun α : ℝ ↦ α⁻¹ * (h (x + α • d) - h x) - v := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [mul_sub, inv_mul_cancel_left₀ hα.ne']
  rw [tendsto_congr' hcongr]
  constructor
  · intro hv
    have hsub := hv.sub (tendsto_const_nhds (x := v))
    simpa [sub_self] using hsub
  · intro hv
    have hadd := hv.add (tendsto_const_nhds (x := v))
    simpa [HasRightDirDerivAt] using hadd

theorem HasRightDirDerivAt.const {E : Type*} [AddCommGroup E] [Module ℝ E]
    (c : ℝ) (x d : E) : HasRightDirDerivAt (fun _ ↦ c) x d 0 := by
  simp [HasRightDirDerivAt]

theorem HasRightDirDerivAt.add {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h₁ h₂ : E → ℝ} {x d : E} {v₁ v₂ : ℝ}
    (hh₁ : HasRightDirDerivAt h₁ x d v₁) (hh₂ : HasRightDirDerivAt h₂ x d v₂) :
    HasRightDirDerivAt (fun y ↦ h₁ y + h₂ y) x d (v₁ + v₂) := by
  have hcongr :
      (fun α : ℝ ↦ α⁻¹ * ((h₁ (x + α • d) + h₂ (x + α • d)) - (h₁ x + h₂ x))) =
        fun α : ℝ ↦ α⁻¹ * (h₁ (x + α • d) - h₁ x) + α⁻¹ * (h₂ (x + α • d) - h₂ x) := by
    ext α; ring
  rw [HasRightDirDerivAt, hcongr]
  exact Tendsto.add hh₁ hh₂

theorem HasRightDirDerivAt.smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} {x d : E} {v : ℝ} (c : ℝ) (hh : HasRightDirDerivAt h x d v) :
    HasRightDirDerivAt (fun y ↦ c * h y) x d (c * v) := by
  have hcongr :
      (fun α : ℝ ↦ α⁻¹ * (c * h (x + α • d) - c * h x)) =
        fun α : ℝ ↦ c * (α⁻¹ * (h (x + α • d) - h x)) := by
    ext α; ring
  rw [HasRightDirDerivAt, hcongr]
  exact hh.const_mul c

/-- Strict descent along any direction with negative right-hand directional derivative
(`template.tex:711–716`). -/
theorem exists_pos_lt_of_hasRightDirDerivAt_neg {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} {x d : E} {v : ℝ} (hv : HasRightDirDerivAt h x d v) (hneg : v < 0) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α ∈ Ioo 0 α₀, h (x + α • d) < h x := by
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), α⁻¹ * (h (x + α • d) - h x) < 0 :=
    hv.eventually (gt_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff] at hev
  rcases Metric.eventually_nhds_iff.mp hev with ⟨α₀, hα₀, hball⟩
  refine ⟨α₀, hα₀, fun α hα ↦ ?_⟩
  have hdist : dist α 0 < α₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα.1]
    exact hα.2
  have hlt := hball hdist hα.1
  have hmul : α * (α⁻¹ * (h (x + α • d) - h x)) < 0 :=
    mul_neg_of_pos_of_neg hα.1 hlt
  rw [mul_inv_cancel_left₀ hα.1.ne'] at hmul
  linarith

/-- Fermat's necessary optimality condition for right-hand directional derivatives: at a local
(or global) minimizer $x^*$, every right-hand directional derivative is nonnegative. -/
theorem nonneg_of_isMin_of_hasRightDirDerivAt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {h : E → ℝ} {x d : E} {v : ℝ}
    (hmin : ∀ α : ℝ, 0 < α → h x ≤ h (x + α • d)) (hv : HasRightDirDerivAt h x d v) :
    0 ≤ v := by
  by_contra hlt
  push Not at hlt
  obtain ⟨α₀, hα₀, hdesc⟩ := exists_pos_lt_of_hasRightDirDerivAt_neg hv hlt
  have hmid : α₀ / 2 ∈ Ioo 0 α₀ := ⟨half_pos hα₀, half_lt_self hα₀⟩
  exact (hdesc (α₀ / 2) hmid).not_ge (hmin (α₀ / 2) hmid.1)

/-- Demyanov–Rubinov superdifferential of $h : E \to \mathbb{R}$ at $x$:
$D \subset E$ is a nonempty compact convex set such that for every direction $d \in E$,
$\frac{\partial h(x)}{\partial d} = \min_{w \in D} \langle w, d \rangle$. -/
def HasSuperdiffAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) (x : E) (D : Set E) : Prop :=
  D.Nonempty ∧ Convex ℝ D ∧ IsCompact D ∧
    ∀ d : E, ∃ v : ℝ, HasRightDirDerivAt h x d v ∧ IsLeast ((fun w : E ↦ ⟪w, d⟫) '' D) v

theorem hasSuperdiffAt_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) (x : E) (D : Set E) :
    HasSuperdiffAt h x D =
      (D.Nonempty ∧ Convex ℝ D ∧ IsCompact D ∧
        ∀ d : E, ∃ v : ℝ, HasRightDirDerivAt h x d v ∧
          IsLeast ((fun w : E ↦ ⟪w, d⟫) '' D) v) := by rfl

/-- Superdifferentiability of $h : E \to \mathbb{R}$ at $x$ (`template.tex:76`). -/
def IsSuperdifferentiableAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (h : E → ℝ) (x : E) : Prop :=
  ∃ D : Set E, HasSuperdiffAt h x D

/-- Uniqueness of the compact convex superdifferential in a complete inner product space. -/
theorem HasSuperdiffAt.unique {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {x : E} {D₁ D₂ : Set E}
    (h₁ : HasSuperdiffAt h x D₁) (h₂ : HasSuperdiffAt h x D₂) : D₁ = D₂ := by
  have hsup : ∀ u : E, Convex.supportFun D₁ u = Convex.supportFun D₂ u := by
    intro u
    obtain ⟨v₁, hd₁, hl₁⟩ := h₁.2.2.2 (-u)
    obtain ⟨v₂, hd₂, hl₂⟩ := h₂.2.2.2 (-u)
    have hv : v₁ = v₂ := hd₁.unique hd₂
    have heq₁ : Convex.supportFun D₁ u = -v₁ := by
      rcases hl₁ with ⟨⟨w₀, hw₀, rfl⟩, hlb⟩
      refine le_antisymm ?_ ?_
      · rw [Convex.supportFun_le_iff h₁.1 h₁.2.2.1.isBounded]
        intro w hw
        have := hlb ⟨w, hw, rfl⟩
        simp only [inner_neg_right] at this ⊢
        linarith
      · have := Convex.inner_le_supportFun h₁.2.2.1.isBounded hw₀ u
        simp only [inner_neg_right, neg_neg] at *
        linarith
    have heq₂ : Convex.supportFun D₂ u = -v₂ := by
      rcases hl₂ with ⟨⟨w₀, hw₀, rfl⟩, hlb⟩
      refine le_antisymm ?_ ?_
      · rw [Convex.supportFun_le_iff h₂.1 h₂.2.2.1.isBounded]
        intro w hw
        have := hlb ⟨w, hw, rfl⟩
        simp only [inner_neg_right] at this ⊢
        linarith
      · have := Convex.inner_le_supportFun h₂.2.2.1.isBounded hw₀ u
        simp only [inner_neg_right, neg_neg] at *
        linarith
    rw [heq₁, heq₂, hv]
  ext w
  rw [Convex.mem_iff_forall_inner_le_supportFun h₁.2.2.1.isClosed h₁.2.1 h₁.1
      h₁.2.2.1.isBounded,
    Convex.mem_iff_forall_inner_le_supportFun h₂.2.2.1.isClosed h₂.2.1 h₂.1
      h₂.2.2.1.isBounded]
  simp only [hsup]

/-- Superdifferential singleton rule for Fréchet-differentiable functions. -/
theorem hasSuperdiffAt_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {h : E → ℝ} {x : E} {f' : E →L[ℝ] ℝ} (hf : HasFDerivAt h f' x) :
    HasSuperdiffAt h x {(InnerProductSpace.toDual ℝ E).symm f'} := by
  set g := (InnerProductSpace.toDual ℝ E).symm f'
  refine ⟨singleton_nonempty g, convex_singleton g, isCompact_singleton, fun d ↦ ?_⟩
  have hline : HasDerivAt (fun α : ℝ ↦ x + α • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add x
  have hfx : HasFDerivAt h f' (x + (0 : ℝ) • d) := by simpa using hf
  have hderiv : HasDerivAt (fun α : ℝ ↦ h (x + α • d)) (f' d) 0 :=
    hfx.comp_hasDerivAt 0 hline
  have hslope : HasRightDirDerivAt h x d (f' d) := by
    have hw := hderiv.hasDerivWithinAt (s := Ioi (0 : ℝ))
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)] at hw
    have hcongr : slope (fun α : ℝ ↦ h (x + α • d)) 0 =
        fun α : ℝ ↦ α⁻¹ * (h (x + α • d) - h x) := by
      ext α
      simp [slope_def_module]
    rwa [HasRightDirDerivAt, ← hcongr]
  have hinner : ⟪g, d⟫ = f' d := by simp [g]
  refine ⟨⟪g, d⟫, hinner.symm ▸ hslope, ?_⟩
  simp [IsLeast, lowerBounds]

/-- Superdifferential sum rule. -/
theorem HasSuperdiffAt.add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h₁ h₂ : E → ℝ} {x : E} {D₁ D₂ : Set E}
    (hh₁ : HasSuperdiffAt h₁ x D₁) (hh₂ : HasSuperdiffAt h₂ x D₂) :
    HasSuperdiffAt (fun y ↦ h₁ y + h₂ y) x (D₁ + D₂) := by
  refine ⟨hh₁.1.add hh₂.1, hh₁.2.1.add hh₂.2.1, hh₁.2.2.1.add hh₂.2.2.1, fun d ↦ ?_⟩
  obtain ⟨v₁, hd₁, ⟨⟨w₁, hw₁, rfl⟩, hlb₁⟩⟩ := hh₁.2.2.2 d
  obtain ⟨v₂, hd₂, ⟨⟨w₂, hw₂, rfl⟩, hlb₂⟩⟩ := hh₂.2.2.2 d
  refine ⟨⟪w₁, d⟫ + ⟪w₂, d⟫, hd₁.add hd₂, ?_, ?_⟩
  · exact ⟨w₁ + w₂, add_mem_add hw₁ hw₂, inner_add_left w₁ w₂ d⟩
  · rintro _ ⟨w, ⟨u₁, hu₁, u₂, hu₂, rfl⟩, rfl⟩
    change ⟪w₁, d⟫ + ⟪w₂, d⟫ ≤ ⟪u₁ + u₂, d⟫
    rw [inner_add_left]
    exact add_le_add (hlb₁ ⟨u₁, hu₁, rfl⟩) (hlb₂ ⟨u₂, hu₂, rfl⟩)

/-- Finite-sum superdifferential rule. -/
theorem hasSuperdiffAt_sum {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) {h : ι → E → ℝ} {x : E} {D : ι → Set E}
    (hh : ∀ i ∈ s, HasSuperdiffAt (h i) x (D i)) :
    HasSuperdiffAt (fun y ↦ ∑ i ∈ s, h i y) x (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨singleton_nonempty 0, convex_singleton 0, isCompact_singleton, fun d ↦ ⟨0, ?_, ?_⟩⟩
    · exact HasRightDirDerivAt.const 0 x d
    · simp [IsLeast, lowerBounds]
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    exact (hh a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hh i (Finset.mem_insert_of_mem hi))

/-- Nonnegative scalar multiple rule for superdifferentials. -/
theorem HasSuperdiffAt.smul_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} {x : E} {D : Set E} {c : ℝ} (hc : 0 ≤ c) (hh : HasSuperdiffAt h x D) :
    HasSuperdiffAt (fun y ↦ c * h y) x (c • D) := by
  refine ⟨hh.1.smul_set, hh.2.1.smul c, hh.2.2.1.smul c, fun d ↦ ?_⟩
  obtain ⟨v, hd, ⟨⟨w, hw, rfl⟩, hlb⟩⟩ := hh.2.2.2 d
  refine ⟨c * ⟪w, d⟫, hd.smul c, ?_, ?_⟩
  · exact ⟨c • w, smul_mem_smul_set hw, by change ⟪c • w, d⟫ = _; rw [real_inner_smul_left]⟩
  · rintro _ ⟨u, ⟨z, hz, rfl⟩, rfl⟩
    change c * ⟪w, d⟫ ≤ ⟪c • z, d⟫
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hlb ⟨z, hz, rfl⟩) hc

/-- Positive-value chain rule for $\frac{1}{2} h(y)^2$ when $h(x) > 0$ (`template.tex:515`). -/
theorem HasSuperdiffAt.half_sq_of_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {h : E → ℝ} {x : E} {D : Set E} (hpos : 0 < h x) (hh : HasSuperdiffAt h x D) :
    HasSuperdiffAt (fun y ↦ 2⁻¹ * h y ^ 2) x (h x • D) := by
  refine ⟨hh.1.smul_set, hh.2.1.smul (h x), hh.2.2.1.smul (h x), fun d ↦ ?_⟩
  obtain ⟨v, hd, ⟨⟨w, hw, rfl⟩, hlb⟩⟩ := hh.2.2.2 d
  have hcont : Tendsto (fun α : ℝ ↦ h (x + α • d)) (𝓝[>] 0) (𝓝 (h x)) := by
    have hdiff :
        Tendsto (fun α : ℝ ↦ α * (α⁻¹ * (h (x + α • d) - h x))) (𝓝[>] 0) (𝓝 (0 * ⟪w, d⟫)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto 0)).mul hd
    have hcongr :
        (fun α : ℝ ↦ h x + α * (α⁻¹ * (h (x + α • d) - h x))) =ᶠ[𝓝[>] 0]
          fun α : ℝ ↦ h (x + α • d) := by
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      rw [mul_inv_cancel_left₀ hα.ne']
      ring
    simpa using (tendsto_const_nhds.add hdiff).congr' hcongr
  have hsq : HasRightDirDerivAt (fun y ↦ 2⁻¹ * h y ^ 2) x d (h x * ⟪w, d⟫) := by
    have hcongr :
        (fun α : ℝ ↦ α⁻¹ * (2⁻¹ * h (x + α • d) ^ 2 - 2⁻¹ * h x ^ 2)) =
          fun α : ℝ ↦ 2⁻¹ * (h (x + α • d) + h x) * (α⁻¹ * (h (x + α • d) - h x)) := by
      ext α; ring
    rw [HasRightDirDerivAt, hcongr]
    have hsum : Tendsto (fun α : ℝ ↦ 2⁻¹ * (h (x + α • d) + h x)) (𝓝[>] 0) (𝓝 (h x)) := by
      convert (hcont.add tendsto_const_nhds).const_mul (2⁻¹ : ℝ) using 1
      rw [← two_mul (h x), ← mul_assoc, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_mul]
    exact hsum.mul hd
  refine ⟨h x * ⟪w, d⟫, hsq, ?_, ?_⟩
  · refine ⟨h x • w, smul_mem_smul_set hw, ?_⟩
    change ⟪h x • w, d⟫ = _
    rw [real_inner_smul_left]
  · rintro _ ⟨u, ⟨z, hz, rfl⟩, rfl⟩
    change h x * ⟪w, d⟫ ≤ ⟪h x • z, d⟫
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (hlb ⟨z, hz, rfl⟩) hpos.le

/-- Vanishing-value rule for $\frac{1}{2} h(y)^2$ when $h(x) = 0$ and $h$ is locally Lipschitz
at $x$ (`template.tex:517`). -/
theorem hasSuperdiffAt_half_sq_of_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : E → ℝ} {x : E} (hx0 : h x = 0)
    (hlip : ∃ K : ℝ, 0 ≤ K ∧ ∃ r : ℝ, 0 < r ∧ ∀ y ∈ Metric.ball x r, |h y| ≤ K * ‖y - x‖) :
    HasSuperdiffAt (fun y ↦ 2⁻¹ * h y ^ 2) x {0} := by
  refine ⟨singleton_nonempty 0, convex_singleton 0, isCompact_singleton, fun d ↦ ⟨0, ?_, ?_⟩⟩
  · rcases hlip with ⟨K, hK, r, hr, hbound⟩
    rw [HasRightDirDerivAt]
    refine squeeze_zero_norm' (a := fun α : ℝ ↦ (2⁻¹ * K ^ 2 * ‖d‖ ^ 2) * α) ?_ ?_
    · have hev : ∀ᶠ α : ℝ in 𝓝[>] 0, x + α • d ∈ Metric.ball x r := by
        have hcont : Tendsto (fun α : ℝ ↦ x + α • d) (𝓝 0) (𝓝 x) := by
          simpa using tendsto_const_nhds.add ((continuous_id.tendsto (0 : ℝ)).smul_const d)
        exact tendsto_nhdsWithin_of_tendsto_nhds hcont (Metric.ball_mem_nhds x hr)
      filter_upwards [self_mem_nhdsWithin, hev] with α (hα : 0 < α) hmem
      have hb := hbound (x + α • d) hmem
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hα] at hb
      have hsq : h (x + α • d) ^ 2 ≤ (K * (α * ‖d‖)) ^ 2 := by
        nlinarith [abs_nonneg (h (x + α • d)), sq_abs (h (x + α • d))]
      rw [hx0, Real.norm_eq_abs]
      have hnonneg : 0 ≤ α⁻¹ * (2⁻¹ * h (x + α • d) ^ 2 - 2⁻¹ * 0 ^ 2) := by
        have h1 : 0 ≤ 2⁻¹ * h (x + α • d) ^ 2 := by positivity
        simpa using mul_nonneg (inv_nonneg.mpr hα.le) h1
      rw [abs_of_nonneg hnonneg]
      calc α⁻¹ * (2⁻¹ * h (x + α • d) ^ 2 - 2⁻¹ * 0 ^ 2)
          ≤ α⁻¹ * (2⁻¹ * (K * (α * ‖d‖)) ^ 2) := by
            gcongr
            linarith
        _ = (2⁻¹ * K ^ 2 * ‖d‖ ^ 2) * α := by
            field_simp [hα.ne']
    · simpa using
        (tendsto_nhdsWithin_of_tendsto_nhds (continuous_id.tendsto (0 : ℝ))).const_mul
          (2⁻¹ * K ^ 2 * ‖d‖ ^ 2)
  · simp [IsLeast, lowerBounds]

end DirectionalSuperdiff

end Papers.arxiv_2305_01781
