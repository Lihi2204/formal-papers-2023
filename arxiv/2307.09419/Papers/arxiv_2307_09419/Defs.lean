module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. A. Sakran, "On the Approximate
   Solution of Integral Equations with Logarithmic Kernels Using the Third Kind of Chebyshev
   Polynomials", arXiv:2307.09419 (2023-07-18), https://arxiv.org/abs/2307.09419.
   Original paper copyright (c) 2023 M. R. A. Sakran, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevKinds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Lagrange

/-!
# Volterra Integral Equations, Meshes, and Third-Kind Chebyshev Transform (`arXiv:2307.09419`)

Formalizes the foundational definitions and discrete orthogonality identities from Sections 1 and 2
of M. R. A. Sakran, *On the Approximate Solution of Integral Equations with Logarithmic Kernels
Using the Third Kind of Chebyshev Polynomials* (`arXiv:2307.09419v1`):

1. Weakly singular second-kind Volterra integral equations with logarithmic kernel
   (`IsLogVolterraSol` and the linear specialization `IsLinearLogVolterraSol`).
2. Interval mesh partitions (`MeshPartition`) on `[0, X]`, mesh diameters (`hMax`, `hMin`),
   uniform meshes (`uniformMesh`), graded meshes (`gradedMesh`) with the mean-value step bound
   `hMax ≤ r * X / N`, quasi-uniform mesh families (`IsQuasiUniformMesh`) with
   `hMax ≤ c * X / N`, and the concrete instantiation `unitUniformMesh4`.
3. Chebyshev–Lobatto collocation parameters (`chebLobattoEta`, `chebLobattoNode`,
   `chebLobattoBeta`) and mapped subinterval collocation nodes (`MeshPartition.collocPoint`).
4. The double-prime trapezoidal sum (`doublePrimeSum`), third-kind Chebyshev discrete transform
   (`chebThirdCoeff`, `chebThirdApprox`, `chebThirdApproxCorr`), discrete cosine orthogonality
   (`doublePrimeSum_cos_nat_mul`), discrete orthogonality and boundary mode coupling of third-kind
   Chebyshev polynomials (`sum_doublePrime_weight_mul_V_mul_V_eq_zero`,
   `sum_doublePrime_weight_mul_V_sq_eq`, `sum_doublePrime_weight_mul_V_pred_mul_V_self`), exact
   polynomial reproduction (`chebThirdApproxCorr_eq_of_degree_lt`), and collocation interpolation
   (`chebThirdApproxCorr_eval_colloc`).

## Main declarations

* Integral equations: `Papers.«arxiv-2307.09419».IsLogVolterraSol`,
  `Papers.«arxiv-2307.09419».IsLinearLogVolterraSol`,
  `Papers.«arxiv-2307.09419».isLogVolterraSol_def`,
  `Papers.«arxiv-2307.09419».isLogVolterraSol_iff`,
  `Papers.«arxiv-2307.09419».isLinearLogVolterraSol_def`,
  `Papers.«arxiv-2307.09419».isLinearLogVolterraSol_iff`,
  `Papers.«arxiv-2307.09419».isLinearLogVolterraSol_iff_isLogVolterraSol`.
* Mesh partitions and families: `Papers.«arxiv-2307.09419».MeshPartition`,
  `Papers.«arxiv-2307.09419».MeshPartition.pos`, `Papers.«arxiv-2307.09419».MeshPartition.step`,
  `Papers.«arxiv-2307.09419».MeshPartition.step_pos`,
  `Papers.«arxiv-2307.09419».MeshPartition.sum_step_eq`,
  `Papers.«arxiv-2307.09419».MeshPartition.x_mem_Icc`,
  `Papers.«arxiv-2307.09419».MeshPartition.hMax`,
  `Papers.«arxiv-2307.09419».MeshPartition.hMin`,
  `Papers.«arxiv-2307.09419».MeshPartition.hMax_pos`,
  `Papers.«arxiv-2307.09419».MeshPartition.hMin_pos`,
  `Papers.«arxiv-2307.09419».MeshPartition.step_le_hMax`,
  `Papers.«arxiv-2307.09419».MeshPartition.hMin_le_step`,
  `Papers.«arxiv-2307.09419».MeshPartition.hMin_le_hMax`, `Papers.«arxiv-2307.09419».uniformMesh`,
  `Papers.«arxiv-2307.09419».uniformMesh_step`, `Papers.«arxiv-2307.09419».uniformMesh_hMax`,
  `Papers.«arxiv-2307.09419».gradedMesh`, `Papers.«arxiv-2307.09419».gradedMesh_hMax_le`,
  `Papers.«arxiv-2307.09419».IsQuasiUniformMesh`,
  `Papers.«arxiv-2307.09419».hMax_le_of_isQuasiUniformMesh`,
  `Papers.«arxiv-2307.09419».unitUniformMesh4`.
* Chebyshev–Lobatto collocation points: `Papers.«arxiv-2307.09419».chebLobattoEta`,
  `Papers.«arxiv-2307.09419».chebLobattoNode`, `Papers.«arxiv-2307.09419».chebLobattoBeta`,
  `Papers.«arxiv-2307.09419».MeshPartition.collocPoint`,
  `Papers.«arxiv-2307.09419».chebLobattoBeta_zero`,
  `Papers.«arxiv-2307.09419».chebLobattoBeta_self`,
  `Papers.«arxiv-2307.09419».chebLobattoBeta_mem_Icc`,
  `Papers.«arxiv-2307.09419».chebLobattoBeta_pos`,
  `Papers.«arxiv-2307.09419».strictMonoOn_chebLobattoBeta`,
  `Papers.«arxiv-2307.09419».two_mul_chebLobattoBeta_sub_one`,
  `Papers.«arxiv-2307.09419».MeshPartition.collocPoint_zero`,
  `Papers.«arxiv-2307.09419».MeshPartition.collocPoint_self`,
  `Papers.«arxiv-2307.09419».MeshPartition.collocPoint_mem_Icc`.
* Third-kind Chebyshev discrete transform and orthogonality:
  `Papers.«arxiv-2307.09419».doublePrimeSum`, `Papers.«arxiv-2307.09419».chebThirdCoeff`,
  `Papers.«arxiv-2307.09419».chebThirdApprox`, `Papers.«arxiv-2307.09419».chebThirdApproxCorr`,
  `Papers.«arxiv-2307.09419».doublePrimeSum_cos_nat_mul`,
  `Papers.«arxiv-2307.09419».sum_doublePrime_weight_mul_V_mul_V_eq_zero`,
  `Papers.«arxiv-2307.09419».sum_doublePrime_weight_mul_V_sq_eq`,
  `Papers.«arxiv-2307.09419».sum_doublePrime_weight_mul_V_pred_mul_V_self`,
  `Papers.«arxiv-2307.09419».chebThirdApproxCorr_eval_colloc`,
  `Papers.«arxiv-2307.09419».chebThirdApproxCorr_eq_of_degree_lt`,
  `Papers.«arxiv-2307.09419».chebThirdApprox_one_const_ne`.

## Source correspondence

* `main.tex` (`arXiv:2307.09419v1`):
  - Section 1, Eq. (1) (lines 44–47) and Section 3, Eq. (22) (lines 192–194):
    `IsLogVolterraSol`, `IsLinearLogVolterraSol`.
  - Section 2, mesh definition and Eq. (2) (lines 56–59), and Section 3, mesh families
    (line 228): `MeshPartition`, `uniformMesh`, `gradedMesh`, `IsQuasiUniformMesh`,
    `chebLobattoBeta`, `MeshPartition.collocPoint`.
  - Section 2, Eqs. (3)–(4) (lines 62–68): `doublePrimeSum`, `chebThirdCoeff`,
    `chebThirdApprox`, `chebThirdApproxCorr`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_09419

open scoped Polynomial

/-! ### Section 1: Weakly Singular Volterra Integral Equations with Logarithmic Kernel -/

section VolterraEquation

/-- A function `y` solves the second-kind Volterra integral equation with logarithmic kernel
`y(x) = f(x) + ∫_{0}^{x} log(x - s) * k(x, s, y(s)) ds` on `[0, X]` if `0 ≤ X`, `y` is
continuous on `[0, X]`, and for every `x ∈ [0, X]` the integrand is interval integrable on `[0, x]`
and satisfies the integral equation. -/
def IsLogVolterraSol (X : ℝ) (f : ℝ → ℝ) (k : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) : Prop :=
  0 ≤ X ∧ ContinuousOn y (Set.Icc 0 X) ∧
    ∀ x ∈ Set.Icc 0 X,
      IntervalIntegrable (fun s ↦ Real.log (x - s) * k x s (y s)) MeasureTheory.volume 0 x ∧
        y x = f x + ∫ s in (0 : ℝ)..x, Real.log (x - s) * k x s (y s)

/-- Definitional unfolding of `IsLogVolterraSol`. -/
theorem isLogVolterraSol_def (X : ℝ) (f : ℝ → ℝ) (k : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) :
    IsLogVolterraSol X f k y =
      (0 ≤ X ∧ ContinuousOn y (Set.Icc 0 X) ∧
        ∀ x ∈ Set.Icc 0 X,
          IntervalIntegrable (fun s ↦ Real.log (x - s) * k x s (y s)) MeasureTheory.volume 0 x ∧
            y x = f x + ∫ s in (0 : ℝ)..x, Real.log (x - s) * k x s (y s)) :=
  rfl

/-- Characterization of `IsLogVolterraSol` as a conjunction of nonnegativity, continuity,
interval integrability, and the integral identity. -/
theorem isLogVolterraSol_iff (X : ℝ) (f : ℝ → ℝ) (k : ℝ → ℝ → ℝ → ℝ) (y : ℝ → ℝ) :
    IsLogVolterraSol X f k y ↔
      0 ≤ X ∧ ContinuousOn y (Set.Icc 0 X) ∧
        ∀ x ∈ Set.Icc 0 X,
          IntervalIntegrable (fun s ↦ Real.log (x - s) * k x s (y s)) MeasureTheory.volume 0 x ∧
            y x = f x + ∫ s in (0 : ℝ)..x, Real.log (x - s) * k x s (y s) :=
  Iff.rfl

/-- A function `y` solves the linear second-kind Volterra integral equation with logarithmic
kernel `y(x) = f(x) + ∫_{0}^{x} log(x - s) * K(x, s) * y(s) ds` on `[0, X]`. -/
def IsLinearLogVolterraSol (X : ℝ) (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (y : ℝ → ℝ) : Prop :=
  IsLogVolterraSol X f (fun x s z ↦ K x s * z) y

/-- Definitional unfolding of `IsLinearLogVolterraSol`. -/
theorem isLinearLogVolterraSol_def (X : ℝ) (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (y : ℝ → ℝ) :
    IsLinearLogVolterraSol X f K y = IsLogVolterraSol X f (fun x s z ↦ K x s * z) y :=
  rfl

/-- Equivalence between `IsLinearLogVolterraSol` and `IsLogVolterraSol` with linear kernel
`fun x s z ↦ K x s * z`. -/
theorem isLinearLogVolterraSol_iff_isLogVolterraSol (X : ℝ) (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ)
    (y : ℝ → ℝ) :
    IsLinearLogVolterraSol X f K y ↔ IsLogVolterraSol X f (fun x s z ↦ K x s * z) y :=
  Iff.rfl

/-- Characterization of `IsLinearLogVolterraSol` in expanded form. -/
@[simp, grind =]
theorem isLinearLogVolterraSol_iff (X : ℝ) (f : ℝ → ℝ) (K : ℝ → ℝ → ℝ) (y : ℝ → ℝ) :
    IsLinearLogVolterraSol X f K y ↔
      0 ≤ X ∧ ContinuousOn y (Set.Icc 0 X) ∧
        ∀ x ∈ Set.Icc 0 X,
          IntervalIntegrable (fun s ↦ Real.log (x - s) * (K x s * y s)) MeasureTheory.volume 0 x ∧
            y x = f x + ∫ s in (0 : ℝ)..x, Real.log (x - s) * (K x s * y s) :=
  Iff.rfl

/-- Nonnegativity of the right endpoint `X` for any solution of a logarithmic Volterra equation. -/
theorem IsLogVolterraSol.nonneg {X : ℝ} {f : ℝ → ℝ} {k : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hy : IsLogVolterraSol X f k y) : 0 ≤ X :=
  hy.1

/-- Continuity on `[0, X]` of any solution of a logarithmic Volterra equation. -/
theorem IsLogVolterraSol.continuousOn {X : ℝ} {f : ℝ → ℝ} {k : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hy : IsLogVolterraSol X f k y) : ContinuousOn y (Set.Icc 0 X) :=
  hy.2.1

/-- Interval integrability on `[0, x]` for any solution of a logarithmic Volterra equation. -/
theorem IsLogVolterraSol.intervalIntegrable {X : ℝ} {f : ℝ → ℝ} {k : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hy : IsLogVolterraSol X f k y) {x : ℝ} (hx : x ∈ Set.Icc 0 X) :
    IntervalIntegrable (fun s ↦ Real.log (x - s) * k x s (y s)) MeasureTheory.volume 0 x :=
  (hy.2.2 x hx).1

/-- Pointwise integral identity on `[0, X]` for any solution of a logarithmic Volterra equation. -/
theorem IsLogVolterraSol.eq_add_integral {X : ℝ} {f : ℝ → ℝ} {k : ℝ → ℝ → ℝ → ℝ} {y : ℝ → ℝ}
    (hy : IsLogVolterraSol X f k y) {x : ℝ} (hx : x ∈ Set.Icc 0 X) :
    y x = f x + ∫ s in (0 : ℝ)..x, Real.log (x - s) * k x s (y s) :=
  (hy.2.2 x hx).2

/-- Any function continuous on `[0, X]` (with `0 ≤ X`) solves the zero-kernel linear logarithmic
Volterra equation with forcing `y`. -/
theorem isLinearLogVolterraSol_zero_kernel {X : ℝ} (hX : 0 ≤ X) {y : ℝ → ℝ}
    (hy : ContinuousOn y (Set.Icc 0 X)) :
    IsLinearLogVolterraSol X y (fun _ _ ↦ 0) y := by
  refine ⟨hX, hy, fun x _ ↦ ?_⟩
  simp

end VolterraEquation

/-! ### Section 2: Mesh Partitions and Mesh Families -/

section MeshPartitions

/-- A strictly increasing partition `0 = x₀ < x₁ < ... < x_N = X` of `[0, X]` with `N ≥ 1`
subintervals. -/
@[ext]
structure MeshPartition (X : ℝ) where
  /-- Number of subintervals `N ≥ 1`. -/
  N : ℕ
  /-- Positivity guard `1 ≤ N`. -/
  one_le_N : 1 ≤ N
  /-- Grid nodes `x₀, x₁, ..., x_N`. -/
  x : Fin (N + 1) → ℝ
  /-- Left endpoint `x₀ = 0`. -/
  x_zero : x 0 = 0
  /-- Right endpoint `x_N = X`. -/
  x_last : x (Fin.last N) = X
  /-- Strict monotonicity of the grid nodes. -/
  strictMono : StrictMono x

namespace MeshPartition

variable {X : ℝ}

/-- Every `MeshPartition X` forces `0 < X`. -/
theorem pos (P : MeshPartition X) : 0 < X := by
  have h0_lt : (0 : Fin (P.N + 1)) < Fin.last P.N := by
    rw [Fin.lt_def]
    simpa [Fin.val_last] using Nat.lt_of_lt_of_le Nat.zero_lt_one P.one_le_N
  calc
    (0 : ℝ) = P.x 0 := P.x_zero.symm
    _ < P.x (Fin.last P.N) := P.strictMono h0_lt
    _ = X := P.x_last

/-- Length `h_i = x_{i + 1} - x_i` of the `i`-th subinterval. -/
def step (P : MeshPartition X) (i : Fin P.N) : ℝ :=
  P.x i.succ - P.x i.castSucc

/-- Definitional unfolding of `MeshPartition.step`. -/
theorem step_def (P : MeshPartition X) (i : Fin P.N) :
    P.step i = P.x i.succ - P.x i.castSucc :=
  rfl

/-- Strict positivity of every subinterval length `P.step i`. -/
theorem step_pos (P : MeshPartition X) (i : Fin P.N) : 0 < P.step i := by
  rw [step_def, sub_pos]
  exact P.strictMono (by simp [Fin.lt_def, Fin.val_castSucc])

/-- Telescoping sum of subinterval lengths: `∑ i : Fin P.N, P.step i = X`. -/
@[simp, grind =]
theorem sum_step_eq (P : MeshPartition X) : ∑ i : Fin P.N, P.step i = X := by
  simp_rw [step_def, Finset.sum_sub_distrib]
  have h1 : ∑ i : Fin P.N, P.x i.succ = (∑ i : Fin (P.N + 1), P.x i) - P.x 0 := by
    rw [Fin.sum_univ_succ, add_sub_cancel_left]
  have h2 : ∑ i : Fin P.N, P.x i.castSucc =
      (∑ i : Fin (P.N + 1), P.x i) - P.x (Fin.last P.N) := by
    rw [Fin.sum_univ_castSucc, add_sub_cancel_right]
  rw [h1, h2, P.x_zero, P.x_last]
  ring

/-- Every partition node `P.x j` lies in `[0, X]`. -/
theorem x_mem_Icc (P : MeshPartition X) (j : Fin (P.N + 1)) : P.x j ∈ Set.Icc 0 X :=
  ⟨calc (0 : ℝ) = P.x 0 := P.x_zero.symm
      _ ≤ P.x j := P.strictMono.monotone (Fin.zero_le j),
   calc P.x j ≤ P.x (Fin.last P.N) := P.strictMono.monotone (Fin.le_last j)
      _ = X := P.x_last⟩

/-- Every left subinterval endpoint `P.x i.castSucc` lies in `[0, X]`. -/
theorem x_castSucc_mem_Icc (P : MeshPartition X) (i : Fin P.N) :
    P.x i.castSucc ∈ Set.Icc 0 X :=
  P.x_mem_Icc i.castSucc

/-- Every right subinterval endpoint `P.x i.succ` lies in `[0, X]`. -/
theorem x_succ_mem_Icc (P : MeshPartition X) (i : Fin P.N) :
    P.x i.succ ∈ Set.Icc 0 X :=
  P.x_mem_Icc i.succ

/-- Maximum subinterval step length (mesh diameter) `hMax = max_i h_i`. -/
def hMax (P : MeshPartition X) : ℝ :=
  Finset.univ.sup' ⟨⟨0, P.one_le_N⟩, Finset.mem_univ _⟩ P.step

/-- Definitional unfolding of `MeshPartition.hMax`. -/
theorem hMax_def (P : MeshPartition X) :
    P.hMax = Finset.univ.sup' ⟨⟨0, P.one_le_N⟩, Finset.mem_univ _⟩ P.step :=
  rfl

/-- Minimum subinterval step length `hMin = min_i h_i`. -/
def hMin (P : MeshPartition X) : ℝ :=
  Finset.univ.inf' ⟨⟨0, P.one_le_N⟩, Finset.mem_univ _⟩ P.step

/-- Definitional unfolding of `MeshPartition.hMin`. -/
theorem hMin_def (P : MeshPartition X) :
    P.hMin = Finset.univ.inf' ⟨⟨0, P.one_le_N⟩, Finset.mem_univ _⟩ P.step :=
  rfl

/-- Every step length is at most `P.hMax`. -/
theorem step_le_hMax (P : MeshPartition X) (i : Fin P.N) : P.step i ≤ P.hMax :=
  Finset.le_sup' P.step (Finset.mem_univ i)

/-- `P.hMin` is at most every step length. -/
theorem hMin_le_step (P : MeshPartition X) (i : Fin P.N) : P.hMin ≤ P.step i :=
  Finset.inf'_le P.step (Finset.mem_univ i)

/-- Upper bound equivalence for `P.hMax`. -/
theorem hMax_le_iff (P : MeshPartition X) {b : ℝ} : P.hMax ≤ b ↔ ∀ i : Fin P.N, P.step i ≤ b :=
  ⟨fun h i ↦ (P.step_le_hMax i).trans h, fun h ↦ Finset.sup'_le _ _ fun i _ ↦ h i⟩

/-- Lower bound equivalence for `P.hMin`. -/
theorem le_hMin_iff (P : MeshPartition X) {b : ℝ} : b ≤ P.hMin ↔ ∀ i : Fin P.N, b ≤ P.step i :=
  ⟨fun h i ↦ h.trans (P.hMin_le_step i), fun h ↦ Finset.le_inf' _ _ fun i _ ↦ h i⟩

/-- Positivity of the mesh diameter `P.hMax`. -/
theorem hMax_pos (P : MeshPartition X) : 0 < P.hMax :=
  (P.step_pos ⟨0, P.one_le_N⟩).trans_le (P.step_le_hMax ⟨0, P.one_le_N⟩)

/-- Positivity of the minimum step length `P.hMin`. -/
theorem hMin_pos (P : MeshPartition X) : 0 < P.hMin :=
  (Finset.lt_inf'_iff _).mpr fun i _ ↦ P.step_pos i

/-- Order comparison `P.hMin ≤ P.hMax`. -/
theorem hMin_le_hMax (P : MeshPartition X) : P.hMin ≤ P.hMax :=
  (P.hMin_le_step ⟨0, P.one_le_N⟩).trans (P.step_le_hMax ⟨0, P.one_le_N⟩)

/-- Total length lower bound `(P.N : ℝ) * P.hMin ≤ X`. -/
theorem N_mul_hMin_le (P : MeshPartition X) : (P.N : ℝ) * P.hMin ≤ X := by
  calc
    (P.N : ℝ) * P.hMin = ∑ _ : Fin P.N, P.hMin := by simp [nsmul_eq_mul]
    _ ≤ ∑ i : Fin P.N, P.step i := Finset.sum_le_sum fun i _ ↦ P.hMin_le_step i
    _ = X := P.sum_step_eq

end MeshPartition

/-- Uniform partition of `[0, X]` (`0 < X`) into `N ≥ 1` equal subintervals with nodes
`x_j = (j / N) * X`. -/
def uniformMesh {X : ℝ} (hX : 0 < X) (N : ℕ) (hN : 1 ≤ N) : MeshPartition X where
  N := N
  one_le_N := hN
  x j := (j : ℝ) / (N : ℝ) * X
  x_zero := by simp
  x_last := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [div_self hN0]
  strictMono i j hij := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_lt_mul_of_pos_right
      (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hN_pos) hX

@[simp, grind =]
theorem uniformMesh_N {X : ℝ} (hX : 0 < X) (N : ℕ) (hN : 1 ≤ N) :
    (uniformMesh hX N hN).N = N :=
  rfl

@[simp, grind =]
theorem uniformMesh_x {X : ℝ} (hX : 0 < X) (N : ℕ) (hN : 1 ≤ N) (j : Fin (N + 1)) :
    (uniformMesh hX N hN).x j = (j : ℝ) / (N : ℝ) * X :=
  rfl

@[simp, grind =]
theorem uniformMesh_step {X : ℝ} (hX : 0 < X) (N : ℕ) (hN : 1 ≤ N) (i : Fin N) :
    (uniformMesh hX N hN).step i = X / (N : ℝ) := by
  dsimp only [MeshPartition.step, uniformMesh]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  field_simp [hN0]
  ring

@[simp, grind =]
theorem uniformMesh_hMax {X : ℝ} (hX : 0 < X) (N : ℕ) (hN : 1 ≤ N) :
    (uniformMesh hX N hN).hMax = X / (N : ℝ) := by
  refine le_antisymm ?_ ?_
  · rw [MeshPartition.hMax_le_iff]
    intro i
    exact (uniformMesh_step hX N hN i).le
  · exact (uniformMesh_step hX N hN ⟨0, hN⟩).symm.trans_le
      ((uniformMesh hX N hN).step_le_hMax ⟨0, hN⟩)

@[simp, grind =]
theorem uniformMesh_hMin {X : ℝ} (hX : 0 < X) (N : ℕ) (hN : 1 ≤ N) :
    (uniformMesh hX N hN).hMin = X / (N : ℝ) := by
  refine le_antisymm ?_ ?_
  · exact ((uniformMesh hX N hN).hMin_le_step ⟨0, hN⟩).trans
      (uniformMesh_step hX N hN ⟨0, hN⟩).le
  · rw [MeshPartition.le_hMin_iff]
    intro i
    exact (uniformMesh_step hX N hN i).symm.le

/-- Graded mesh of `[0, X]` (`0 < X`) with grading exponent `r ≥ 1` and `N ≥ 1` subintervals,
having grid nodes `x_j = (j / N) ^ r * X`. -/
def gradedMesh {X : ℝ} (hX : 0 < X) (r : ℝ) (hr : 1 ≤ r) (N : ℕ) (hN : 1 ≤ N) :
    MeshPartition X where
  N := N
  one_le_N := hN
  x j := ((j : ℝ) / (N : ℝ)) ^ r * X
  x_zero := by
    have hr0 : r ≠ 0 := by linarith
    simp [Real.zero_rpow hr0]
  x_last := by
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [div_self hN0]
  strictMono i j hij := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hr_pos : 0 < r := by linarith
    exact mul_lt_mul_of_pos_right
      (Real.rpow_lt_rpow (by positivity)
        (div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) hN_pos) hr_pos) hX

@[simp, grind =]
theorem gradedMesh_N {X : ℝ} (hX : 0 < X) (r : ℝ) (hr : 1 ≤ r) (N : ℕ) (hN : 1 ≤ N) :
    (gradedMesh hX r hr N hN).N = N :=
  rfl

@[simp, grind =]
theorem gradedMesh_x {X : ℝ} (hX : 0 < X) (r : ℝ) (hr : 1 ≤ r) (N : ℕ) (hN : 1 ≤ N)
    (j : Fin (N + 1)) :
    (gradedMesh hX r hr N hN).x j = ((j : ℝ) / (N : ℝ)) ^ r * X :=
  rfl

/-- Step-diameter bound `(gradedMesh hX r hr N hN).hMax ≤ r * X / N` proved via the mean value
inequality for `t ↦ t ^ r` on `[0, 1]`. -/
theorem gradedMesh_hMax_le {X : ℝ} (hX : 0 < X) (r : ℝ) (hr : 1 ≤ r) (N : ℕ) (hN : 1 ≤ N) :
    (gradedMesh hX r hr N hN).hMax ≤ r * X / (N : ℝ) := by
  rw [MeshPartition.hMax_le_iff]
  intro i
  dsimp only [MeshPartition.step, gradedMesh]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hi_lt : (i : ℕ) < N := i.isLt
  let a : ℝ := ((i : ℕ) : ℝ) / (N : ℝ)
  let b : ℝ := (((i : ℕ) + 1 : ℕ) : ℝ) / (N : ℝ)
  have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.le_of_lt hi_lt))⟩
  have hb_mem : b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hi_lt))⟩
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun u : ℝ ↦ u ^ r) (r * t ^ (r - 1)) (Set.Icc (0 : ℝ) 1) t :=
    fun t _ ↦ (Real.hasDerivAt_rpow_const (Or.inr hr)).hasDerivWithinAt
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖r * t ^ (r - 1)‖ ≤ r := fun t ht ↦ by
    have hpow_le : t ^ (r - 1) ≤ 1 := Real.rpow_le_one ht.1 ht.2 (sub_nonneg.mpr hr)
    have hpow_nonneg : 0 ≤ t ^ (r - 1) := Real.rpow_nonneg ht.1 _
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) hpow_nonneg)]
    nlinarith
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    hderiv hbound ha_mem hb_mem
  have hba_eq : b - a = 1 / (N : ℝ) := by
    dsimp [a, b]
    push_cast
    ring
  have hdiff_le : b ^ r - a ^ r ≤ r / (N : ℝ) := by
    have h1 : b ^ r - a ^ r ≤ ‖b ^ r - a ^ r‖ := le_abs_self _
    have h2 : ‖b - a‖ = 1 / (N : ℝ) := by
      rw [hba_eq, Real.norm_of_nonneg (by positivity)]
    rw [h2, mul_one_div] at hmvt
    exact h1.trans hmvt
  change b ^ r * X - a ^ r * X ≤ r * X / (N : ℝ)
  calc
    b ^ r * X - a ^ r * X = (b ^ r - a ^ r) * X := by ring
    _ ≤ (r / (N : ℝ)) * X := mul_le_mul_of_nonneg_right hdiff_le hX.le
    _ = r * X / (N : ℝ) := by ring

/-- A partition `P` is `c`-quasi-uniform if `0 < c` and `P.hMax ≤ c * P.hMin`. -/
def IsQuasiUniformMesh {X : ℝ} (c : ℝ) (P : MeshPartition X) : Prop :=
  0 < c ∧ P.hMax ≤ c * P.hMin

/-- Definitional unfolding of `IsQuasiUniformMesh`. -/
theorem isQuasiUniformMesh_def {X : ℝ} (c : ℝ) (P : MeshPartition X) :
    IsQuasiUniformMesh c P = (0 < c ∧ P.hMax ≤ c * P.hMin) :=
  rfl

/-- Characterization of `IsQuasiUniformMesh`. -/
@[simp, grind =]
theorem isQuasiUniformMesh_iff {X : ℝ} (c : ℝ) (P : MeshPartition X) :
    IsQuasiUniformMesh c P ↔ 0 < c ∧ P.hMax ≤ c * P.hMin :=
  Iff.rfl

/-- For any `c`-quasi-uniform partition `P` of `[0, X]`, `P.hMax ≤ c * X / P.N`. -/
theorem hMax_le_of_isQuasiUniformMesh {X c : ℝ} {P : MeshPartition X}
    (hP : IsQuasiUniformMesh c P) : P.hMax ≤ c * X / (P.N : ℝ) := by
  have hN_pos : (0 : ℝ) < (P.N : ℝ) := Nat.cast_pos.mpr P.one_le_N
  rw [le_div_iff₀ hN_pos]
  calc
    P.hMax * (P.N : ℝ) ≤ (c * P.hMin) * (P.N : ℝ) :=
      mul_le_mul_of_nonneg_right hP.2 hN_pos.le
    _ = c * ((P.N : ℝ) * P.hMin) := by ring
    _ ≤ c * X := mul_le_mul_of_nonneg_left P.N_mul_hMin_le hP.1.le

/-- Every uniform mesh is `1`-quasi-uniform. -/
theorem isQuasiUniformMesh_uniformMesh {X : ℝ} (hX : 0 < X) (N : ℕ) (hN : 1 ≤ N) :
    IsQuasiUniformMesh 1 (uniformMesh hX N hN) := by
  refine ⟨one_pos, ?_⟩
  simp

/-- Concrete four-subinterval uniform partition of `[0, 1]`. -/
def unitUniformMesh4 : MeshPartition 1 :=
  uniformMesh zero_lt_one 4 (by omega)

@[simp, grind =]
theorem unitUniformMesh4_N : unitUniformMesh4.N = 4 :=
  rfl

@[grind =]
theorem unitUniformMesh4_hMax : unitUniformMesh4.hMax = 1 / 4 := by
  simp [unitUniformMesh4]

theorem isQuasiUniformMesh_unitUniformMesh4 : IsQuasiUniformMesh 1 unitUniformMesh4 :=
  isQuasiUniformMesh_uniformMesh zero_lt_one 4 (by omega)

end MeshPartitions

/-! ### Section 3: Chebyshev–Lobatto Collocation Parameters and Nodes -/

section Collocation

/-- Chebyshev–Lobatto angle cosine `η_{ν, j} = cos(j * π / ν)`. -/
def chebLobattoEta (ν j : ℕ) : ℝ :=
  Real.cos ((j : ℝ) * Real.pi / (ν : ℝ))

/-- Definitional unfolding of `chebLobattoEta`. -/
theorem chebLobattoEta_def (ν j : ℕ) :
    chebLobattoEta ν j = Real.cos ((j : ℝ) * Real.pi / (ν : ℝ)) :=
  rfl

/-- Chebyshev–Lobatto node `t_{ν, j} = -cos(j * π / ν)` on `[-1, 1]`. -/
def chebLobattoNode (ν j : ℕ) : ℝ :=
  -Real.cos ((j : ℝ) * Real.pi / (ν : ℝ))

/-- Definitional unfolding of `chebLobattoNode`. -/
theorem chebLobattoNode_def (ν j : ℕ) :
    chebLobattoNode ν j = -Real.cos ((j : ℝ) * Real.pi / (ν : ℝ)) :=
  rfl

/-- Mapped Chebyshev–Lobatto parameter `β_j = (1 - cos(j * π / ν)) / 2` on `[0, 1]`. -/
def chebLobattoBeta (ν j : ℕ) : ℝ :=
  (1 - Real.cos ((j : ℝ) * Real.pi / (ν : ℝ))) / 2

/-- Definitional unfolding of `chebLobattoBeta`. -/
theorem chebLobattoBeta_def (ν j : ℕ) :
    chebLobattoBeta ν j = (1 - Real.cos ((j : ℝ) * Real.pi / (ν : ℝ))) / 2 :=
  rfl

theorem chebLobattoNode_eq_neg_eta (ν j : ℕ) :
    chebLobattoNode ν j = -chebLobattoEta ν j :=
  rfl

theorem chebLobattoBeta_eq_one_sub_eta_div_two (ν j : ℕ) :
    chebLobattoBeta ν j = (1 - chebLobattoEta ν j) / 2 :=
  rfl

@[simp, grind =]
theorem chebLobattoEta_zero (ν : ℕ) : chebLobattoEta ν 0 = 1 := by
  simp [chebLobattoEta_def]

@[simp, grind =]
theorem chebLobattoEta_self {ν : ℕ} (hν : 1 ≤ ν) : chebLobattoEta ν ν = -1 := by
  have hν0 : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [chebLobattoEta_def, mul_div_cancel_left₀ _ hν0]

theorem chebLobattoEta_mem_Icc (ν j : ℕ) : chebLobattoEta ν j ∈ Set.Icc (-1 : ℝ) 1 :=
  Real.cos_mem_Icc _

@[simp, grind =]
theorem chebLobattoNode_zero (ν : ℕ) : chebLobattoNode ν 0 = -1 := by
  simp [chebLobattoNode_def]

@[simp, grind =]
theorem chebLobattoNode_self {ν : ℕ} (hν : 1 ≤ ν) : chebLobattoNode ν ν = 1 := by
  rw [chebLobattoNode_eq_neg_eta, chebLobattoEta_self hν, neg_neg]

theorem chebLobattoNode_mem_Icc (ν j : ℕ) : chebLobattoNode ν j ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨neg_le_neg (Real.cos_le_one _), neg_le.mp (by simpa using Real.neg_one_le_cos _)⟩

@[simp, grind =]
theorem chebLobattoBeta_zero (ν : ℕ) : chebLobattoBeta ν 0 = 0 := by
  simp [chebLobattoBeta_def]

@[simp, grind =]
theorem chebLobattoBeta_self {ν : ℕ} (hν : 1 ≤ ν) : chebLobattoBeta ν ν = 1 := by
  rw [chebLobattoBeta_eq_one_sub_eta_div_two, chebLobattoEta_self hν]
  norm_num

theorem chebLobattoBeta_mem_Icc (ν j : ℕ) : chebLobattoBeta ν j ∈ Set.Icc (0 : ℝ) 1 := by
  have h1 := Real.neg_one_le_cos ((j : ℝ) * Real.pi / (ν : ℝ))
  have h2 := Real.cos_le_one ((j : ℝ) * Real.pi / (ν : ℝ))
  rw [chebLobattoBeta_def]
  exact ⟨by linarith, by linarith⟩

/-- Strict positivity `0 < chebLobattoBeta ν j` for `1 ≤ j ≤ ν` (`1 ≤ ν`). -/
theorem chebLobattoBeta_pos {ν j : ℕ} (hν : 1 ≤ ν) (hj1 : 1 ≤ j) (hjν : j ≤ ν) :
    0 < chebLobattoBeta ν j := by
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
  have hj_pos : (0 : ℝ) < (j : ℝ) * Real.pi / (ν : ℝ) := by positivity
  have hj_le : (j : ℝ) * Real.pi / (ν : ℝ) ≤ Real.pi := by
    rw [div_le_iff₀ hν_pos, mul_comm Real.pi (ν : ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hjν) Real.pi_pos.le
  have hcos_lt : Real.cos ((j : ℝ) * Real.pi / (ν : ℝ)) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hj_pos.le, hj_le⟩ hj_pos
  rw [Real.cos_zero] at hcos_lt
  rw [chebLobattoBeta_def]
  linarith

/-- Strict monotonicity of `chebLobattoBeta ν` on `{j | j ≤ ν}` for `1 ≤ ν`. -/
theorem strictMonoOn_chebLobattoBeta {ν : ℕ} (hν : 1 ≤ ν) :
    StrictMonoOn (chebLobattoBeta ν) {j : ℕ | j ≤ ν} := by
  intro a ha b hb hab
  have hν_pos : (0 : ℝ) < (ν : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_mem : (a : ℝ) * Real.pi / (ν : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, (div_le_iff₀ hν_pos).mpr (by
      rw [mul_comm Real.pi (ν : ℝ)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) Real.pi_pos.le)⟩
  have hb_mem : (b : ℝ) * Real.pi / (ν : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, (div_le_iff₀ hν_pos).mpr (by
      rw [mul_comm Real.pi (ν : ℝ)]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) Real.pi_pos.le)⟩
  have hlt : (a : ℝ) * Real.pi / (ν : ℝ) < (b : ℝ) * Real.pi / (ν : ℝ) :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) Real.pi_pos) hν_pos
  have hcos : Real.cos ((b : ℝ) * Real.pi / (ν : ℝ)) <
      Real.cos ((a : ℝ) * Real.pi / (ν : ℝ)) :=
    Real.strictAntiOn_cos ha_mem hb_mem hlt
  rw [chebLobattoBeta_def, chebLobattoBeta_def]
  linarith

/-- Affine relation `2 * chebLobattoBeta ν j - 1 = chebLobattoNode ν j`. -/
@[simp, grind =]
theorem two_mul_chebLobattoBeta_sub_one (ν j : ℕ) :
    2 * chebLobattoBeta ν j - 1 = chebLobattoNode ν j := by
  rw [chebLobattoBeta_def, chebLobattoNode_def]
  ring

/-- Mapped collocation node `x_{i, j} = x_i + β_j * h_i` in the `i`-th subinterval. -/
def MeshPartition.collocPoint {X : ℝ} (P : MeshPartition X) (ν : ℕ) (i : Fin P.N)
    (j : ℕ) : ℝ :=
  P.x i.castSucc + chebLobattoBeta ν j * P.step i

/-- Definitional unfolding of `MeshPartition.collocPoint`. -/
theorem MeshPartition.collocPoint_def {X : ℝ} (P : MeshPartition X) (ν : ℕ) (i : Fin P.N)
    (j : ℕ) : P.collocPoint ν i j = P.x i.castSucc + chebLobattoBeta ν j * P.step i :=
  rfl

@[simp, grind =]
theorem MeshPartition.collocPoint_zero {X : ℝ} (P : MeshPartition X) (ν : ℕ) (i : Fin P.N) :
    P.collocPoint ν i 0 = P.x i.castSucc := by
  simp [MeshPartition.collocPoint_def]

@[simp, grind =]
theorem MeshPartition.collocPoint_self {X : ℝ} (P : MeshPartition X) {ν : ℕ} (hν : 1 ≤ ν)
    (i : Fin P.N) : P.collocPoint ν i ν = P.x i.succ := by
  rw [MeshPartition.collocPoint_def, chebLobattoBeta_self hν, one_mul, MeshPartition.step_def]
  ring

/-- Every mapped collocation node `P.collocPoint ν i j` lies in `[P.x i.castSucc, P.x i.succ]`. -/
theorem MeshPartition.collocPoint_mem_subinterval {X : ℝ} (P : MeshPartition X) (ν : ℕ)
    (i : Fin P.N) (j : ℕ) :
    P.collocPoint ν i j ∈ Set.Icc (P.x i.castSucc) (P.x i.succ) := by
  have hβ := chebLobattoBeta_mem_Icc ν j
  have hstep := P.step_pos i
  rw [MeshPartition.collocPoint_def]
  refine ⟨le_add_of_nonneg_right (mul_nonneg hβ.1 hstep.le), ?_⟩
  calc
    P.x i.castSucc + chebLobattoBeta ν j * P.step i
      ≤ P.x i.castSucc + 1 * P.step i := by gcongr; exact hβ.2
    _ = P.x i.succ := by rw [one_mul, MeshPartition.step_def]; ring

/-- Every mapped collocation node `P.collocPoint ν i j` lies in `[0, X]`. -/
theorem MeshPartition.collocPoint_mem_Icc {X : ℝ} (P : MeshPartition X) (ν : ℕ) (i : Fin P.N)
    (j : ℕ) : P.collocPoint ν i j ∈ Set.Icc 0 X := by
  have hsub := P.collocPoint_mem_subinterval ν i j
  exact ⟨(P.x_castSucc_mem_Icc i).1.trans hsub.1, hsub.2.trans (P.x_succ_mem_Icc i).2⟩

end Collocation

/-! ### Section 4: Third-Kind Chebyshev Discrete Transform and Orthogonality -/

section DiscreteOrthogonality

/-- Trapezoidal double-prime sum `∑''_{k=0}^ν g(k)` with endpoints `k = 0` and `k = ν`
halved. -/
def doublePrimeSum (ν : ℕ) (g : ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * g 0 + (∑ k ∈ Finset.Ioo 0 ν, g k) + (1 / 2 : ℝ) * g ν

/-- Definitional unfolding of `doublePrimeSum`. -/
theorem doublePrimeSum_def (ν : ℕ) (g : ℕ → ℝ) :
    doublePrimeSum ν g = (1 / 2 : ℝ) * g 0 + (∑ k ∈ Finset.Ioo 0 ν, g k) + (1 / 2 : ℝ) * g ν :=
  rfl

theorem doublePrimeSum_congr {ν : ℕ} {g₁ g₂ : ℕ → ℝ} (h : ∀ k ≤ ν, g₁ k = g₂ k) :
    doublePrimeSum ν g₁ = doublePrimeSum ν g₂ := by
  rw [doublePrimeSum_def, doublePrimeSum_def, h 0 (Nat.zero_le ν), h ν le_rfl]
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ h k (Finset.mem_Ioo.mp hk).2.le

theorem doublePrimeSum_add (ν : ℕ) (g₁ g₂ : ℕ → ℝ) :
    doublePrimeSum ν (fun k ↦ g₁ k + g₂ k) = doublePrimeSum ν g₁ + doublePrimeSum ν g₂ := by
  simp only [doublePrimeSum_def, Finset.sum_add_distrib]
  ring

theorem doublePrimeSum_const_mul (ν : ℕ) (c : ℝ) (g : ℕ → ℝ) :
    doublePrimeSum ν (fun k ↦ c * g k) = c * doublePrimeSum ν g := by
  simp only [doublePrimeSum_def, ← Finset.mul_sum]
  ring

theorem doublePrimeSum_sum {ι : Type*} (s : Finset ι) (ν : ℕ) (g : ι → ℕ → ℝ) :
    doublePrimeSum ν (fun k ↦ ∑ i ∈ s, g i k) = ∑ i ∈ s, doublePrimeSum ν (g i) := by
  simp only [doublePrimeSum_def, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  congr 1
  exact Finset.sum_comm

theorem doublePrimeSum_reflect (ν : ℕ) (g : ℕ → ℝ) :
    doublePrimeSum ν (fun k ↦ g (ν - k)) = doublePrimeSum ν g := by
  rw [doublePrimeSum_def, doublePrimeSum_def, Nat.sub_zero, Nat.sub_self]
  have hsum : ∑ k ∈ Finset.Ioo 0 ν, g (ν - k) = ∑ k ∈ Finset.Ioo 0 ν, g k := by
    refine Finset.sum_nbij' (fun k ↦ ν - k) (fun k ↦ ν - k) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    all_goals (intro k hk; simp only [Finset.mem_Ioo] at hk ⊢; omega)
  rw [hsum]
  ring

theorem doublePrimeSum_eq_of_eq_on_Ioc {ν : ℕ} {g₁ g₂ : ℕ → ℝ} (h0_1 : g₁ 0 = 0)
    (h0_2 : g₂ 0 = 0) (h : ∀ k, 1 ≤ k → k ≤ ν → g₁ k = g₂ k) :
    doublePrimeSum ν g₁ = doublePrimeSum ν g₂ := by
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · simp [doublePrimeSum_def, h0_1, h0_2]
  · rw [doublePrimeSum_def, doublePrimeSum_def, h0_1, h0_2, h ν hν le_rfl]
    congr 2
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ioo] at hk
    exact h k hk.1 hk.2.le

/-- Discrete third-kind Chebyshev expansion coefficient `a_r` on `[x₀, x₀ + h]`. -/
def chebThirdCoeff (ν : ℕ) (u : ℕ → ℝ) (r : ℕ) : ℝ :=
  (1 / (ν : ℝ)) *
    doublePrimeSum ν fun k ↦
      (1 - chebLobattoEta ν k) * (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) * u k

/-- Definitional unfolding of `chebThirdCoeff`. -/
theorem chebThirdCoeff_def (ν : ℕ) (u : ℕ → ℝ) (r : ℕ) :
    chebThirdCoeff ν u r =
      (1 / (ν : ℝ)) *
        doublePrimeSum ν fun k ↦
          (1 - chebLobattoEta ν k) *
            (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) * u k :=
  rfl

/-- Discrete third-kind Chebyshev expansion summed to `r = ν`. -/
def chebThirdApprox (ν : ℕ) (x₀ h : ℝ) (u : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ r ∈ Finset.range (ν + 1),
    chebThirdCoeff ν u r * (Polynomial.Chebyshev.V ℝ r).eval (2 / h * (x - x₀) - 1)

/-- Definitional unfolding of `chebThirdApprox`. -/
theorem chebThirdApprox_def (ν : ℕ) (x₀ h : ℝ) (u : ℕ → ℝ) (x : ℝ) :
    chebThirdApprox ν x₀ h u x =
      ∑ r ∈ Finset.range (ν + 1),
        chebThirdCoeff ν u r * (Polynomial.Chebyshev.V ℝ r).eval (2 / h * (x - x₀) - 1) :=
  rfl

/-- Corrected discrete third-kind Chebyshev interpolant summed over `r < ν`. -/
def chebThirdApproxCorr (ν : ℕ) (x₀ h : ℝ) (u : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ r ∈ Finset.range ν,
    chebThirdCoeff ν u r * (Polynomial.Chebyshev.V ℝ r).eval (2 / h * (x - x₀) - 1)

/-- Definitional unfolding of `chebThirdApproxCorr`. -/
theorem chebThirdApproxCorr_def (ν : ℕ) (x₀ h : ℝ) (u : ℕ → ℝ) (x : ℝ) :
    chebThirdApproxCorr ν x₀ h u x =
      ∑ r ∈ Finset.range ν,
        chebThirdCoeff ν u r * (Polynomial.Chebyshev.V ℝ r).eval (2 / h * (x - x₀) - 1) :=
  rfl

theorem chebThirdApprox_eq_chebThirdApproxCorr_add (ν : ℕ) (x₀ h : ℝ) (u : ℕ → ℝ) (x : ℝ) :
    chebThirdApprox ν x₀ h u x =
      chebThirdApproxCorr ν x₀ h u x +
        chebThirdCoeff ν u ν * (Polynomial.Chebyshev.V ℝ ν).eval (2 / h * (x - x₀) - 1) := by
  rw [chebThirdApprox_def, chebThirdApproxCorr_def, Finset.sum_range_succ]

theorem chebThirdCoeff_eq_of_eq_on_Ioc {ν : ℕ} {u₁ u₂ : ℕ → ℝ}
    (h : ∀ k, 1 ≤ k → k ≤ ν → u₁ k = u₂ k) (r : ℕ) :
    chebThirdCoeff ν u₁ r = chebThirdCoeff ν u₂ r := by
  rw [chebThirdCoeff_def, chebThirdCoeff_def]
  congr 1
  refine doublePrimeSum_eq_of_eq_on_Ioc (by simp) (by simp) fun k hk1 hkν ↦ ?_
  rw [h k hk1 hkν]

private lemma two_mul_doublePrimeSum_cos_nat_mul_eq_complex {ν m : ℕ} (hν : 1 ≤ ν) :
    ((2 * doublePrimeSum ν (fun k ↦ Real.cos ((m : ℝ) * ((k : ℝ) * Real.pi / (ν : ℝ)))) :
        ℝ) : ℂ) =
      ∑ k ∈ Finset.range (2 * ν),
        (Complex.exp ((m : ℂ) * Real.pi / (ν : ℂ) * Complex.I)) ^ k := by
  let z : ℂ := Complex.exp ((m : ℂ) * Real.pi / (ν : ℂ) * Complex.I)
  have hν0 : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_pow : ∀ k : ℕ,
      z ^ k = Complex.exp (((m : ℝ) * ((k : ℝ) * Real.pi / (ν : ℝ)) : ℝ) * Complex.I) := by
    intro k; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz_two_nu : z ^ (2 * ν) = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : ((2 * ν : ℕ) : ℂ) * ((m : ℂ) * Real.pi / (ν : ℂ) * Complex.I) =
        (m : ℕ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hν0]
    rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
  have hcos_eq : ∀ k : ℕ, k ≤ 2 * ν →
      ((2 * Real.cos ((m : ℝ) * ((k : ℝ) * Real.pi / (ν : ℝ))) : ℝ) : ℂ) =
        z ^ k + z ^ (2 * ν - k) := by
    intro k hk
    have hc : ((2 * Real.cos ((m : ℝ) * ((k : ℝ) * Real.pi / (ν : ℝ))) : ℝ) : ℂ) =
        2 * Complex.cos (((m : ℝ) * ((k : ℝ) * Real.pi / (ν : ℝ)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hc, Complex.two_cos, neg_mul, hz_pow k]
    congr 1
    have hpow_sub : z ^ (2 * ν - k) * z ^ k = 1 := by
      rw [← pow_add, Nat.sub_add_cancel hk, hz_two_nu]
    have hexp_neg : Complex.exp (-(((m : ℝ) * ((k : ℝ) * Real.pi / (ν : ℝ)) : ℝ) *
        Complex.I)) * z ^ k = 1 := by rw [hz_pow k, ← Complex.exp_add]; simp
    exact mul_right_cancel₀ (pow_ne_zero k (Complex.exp_ne_zero _)) (hexp_neg.trans hpow_sub.symm)
  have h0 : ((Real.cos ((m : ℝ) * ((0 : ℝ) * Real.pi / (ν : ℝ))) : ℝ) : ℂ) = z ^ 0 := by simp [z]
  have hnu : ((Real.cos ((m : ℝ) * ((ν : ℝ) * Real.pi / (ν : ℝ))) : ℝ) : ℂ) = z ^ ν := by
    have h2 := hcos_eq ν (by omega)
    rw [show 2 * ν - ν = ν by omega, ← two_mul, Complex.ofReal_mul, Complex.ofReal_ofNat] at h2
    exact mul_left_cancel₀ (two_ne_zero' ℂ) h2
  have hsplit : (∑ k ∈ Finset.Ioo 0 ν,
      ((2 * Real.cos ((m : ℝ) * ((k : ℝ) * Real.pi / (ν : ℝ))) : ℝ) : ℂ)) =
      (∑ k ∈ Finset.Ioo 0 ν, z ^ k) + ∑ k ∈ Finset.Ioo ν (2 * ν), z ^ k := by
    rw [show (∑ k ∈ Finset.Ioo 0 ν,
        ((2 * Real.cos ((m : ℝ) * ((k : ℝ) * Real.pi / (ν : ℝ))) : ℝ) : ℂ)) =
        ∑ k ∈ Finset.Ioo 0 ν, (z ^ k + z ^ (2 * ν - k)) from
      Finset.sum_congr rfl fun k hk ↦ hcos_eq k (by have := (Finset.mem_Ioo.mp hk).2; omega),
      Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_nbij' (fun k ↦ 2 * ν - k) (fun k ↦ 2 * ν - k) ?_ ?_ ?_ ?_ fun _ _ ↦ rfl
    all_goals (intro k hk; simp only [Finset.mem_Ioo] at hk ⊢; omega)
  have hpart : (∑ k ∈ Finset.range (2 * ν), z ^ k) =
      z ^ 0 + (∑ k ∈ Finset.Ioo 0 ν, z ^ k) + z ^ ν + ∑ k ∈ Finset.Ioo ν (2 * ν), z ^ k := by
    have hr : Finset.range (2 * ν) = Finset.Ico 0 ν ∪ Finset.Ico ν (2 * ν) := by
      rw [Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le ν) (by omega)]
    have hIco1 : Finset.Ico 0 ν = insert 0 (Finset.Ioo 0 ν) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]; omega
    have hIco2 : Finset.Ico ν (2 * ν) = insert ν (Finset.Ioo ν (2 * ν)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]; omega
    rw [hr, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 0 ν (2 * ν)), hIco1, hIco2,
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    ring
  have h2 : 2 * doublePrimeSum ν (fun k ↦ Real.cos ((m : ℝ) * ((k : ℝ) * Real.pi / (ν : ℝ)))) =
      Real.cos ((m : ℝ) * ((0 : ℝ) * Real.pi / (ν : ℝ))) +
        (∑ k ∈ Finset.Ioo 0 ν, 2 * Real.cos ((m : ℝ) * ((k : ℝ) * Real.pi / (ν : ℝ)))) +
        Real.cos ((m : ℝ) * ((ν : ℝ) * Real.pi / (ν : ℝ))) := by
    rw [doublePrimeSum_def, mul_add, mul_add, Finset.mul_sum]; simp only [Nat.cast_zero]; ring
  calc
    ((2 * doublePrimeSum ν (fun k ↦ Real.cos ((m : ℝ) * ((k : ℝ) * Real.pi / (ν : ℝ)))) :
        ℝ) : ℂ)
      = (Real.cos ((m : ℝ) * ((0 : ℝ) * Real.pi / (ν : ℝ))) : ℂ) +
          (∑ k ∈ Finset.Ioo 0 ν,
            ((2 * Real.cos ((m : ℝ) * ((k : ℝ) * Real.pi / (ν : ℝ))) : ℝ) : ℂ)) +
          (Real.cos ((m : ℝ) * ((ν : ℝ) * Real.pi / (ν : ℝ))) : ℂ) := by
        rw [h2]; simp only [Complex.ofReal_add, Complex.ofReal_sum]
    _ = z ^ 0 + ((∑ k ∈ Finset.Ioo 0 ν, z ^ k) + ∑ k ∈ Finset.Ioo ν (2 * ν), z ^ k) + z ^ ν := by
        rw [h0, hnu, hsplit]
    _ = ∑ k ∈ Finset.range (2 * ν), z ^ k := by rw [hpart]; ring_nf

/-- Discrete cosine orthogonality under `doublePrimeSum` for `1 ≤ ν`:
`∑''_{k=0}^ν cos(m * k * π / ν) = if 2 * ν ∣ m then ν else 0`. -/
theorem doublePrimeSum_cos_nat_mul {ν m : ℕ} (hν : 1 ≤ ν) :
    doublePrimeSum ν (fun k ↦ Real.cos ((m : ℝ) * ((k : ℝ) * Real.pi / (ν : ℝ)))) =
      if 2 * ν ∣ m then (ν : ℝ) else 0 := by
  let z : ℂ := Complex.exp ((m : ℂ) * Real.pi / (ν : ℂ) * Complex.I)
  have hν0 : (ν : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz_eq_one_iff : z = 1 ↔ 2 * ν ∣ m := by
    have harg : (m : ℂ) * Real.pi / (ν : ℂ) * Complex.I =
        2 * Real.pi * Complex.I * (m : ℂ) / ((2 * ν : ℕ) : ℂ) := by push_cast; field_simp [hν0]
    change Complex.exp ((m : ℂ) * Real.pi / (ν : ℂ) * Complex.I) = 1 ↔ 2 * ν ∣ m
    rw [harg]
    exact Complex.exp_two_pi_mul_I_mul_div_eq_one_iff (by omega)
  have hsum := two_mul_doublePrimeSum_cos_nat_mul_eq_complex (m := m) hν
  split_ifs with hdvd
  · have hz1 : z = 1 := hz_eq_one_iff.mpr hdvd
    change _ = ∑ k ∈ Finset.range (2 * ν), z ^ k at hsum
    rw [hz1] at hsum
    simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      Nat.cast_mul, Nat.cast_ofNat] at hsum
    have hreal : 2 * doublePrimeSum ν
        (fun k ↦ Real.cos ((m : ℝ) * ((k : ℝ) * Real.pi / (ν : ℝ)))) = 2 * (ν : ℝ) := by
      exact_mod_cast hsum
    linarith
  · have hzne1 : z ≠ 1 := fun h ↦ hdvd (hz_eq_one_iff.mp h)
    have hz_two_nu : z ^ (2 * ν) = 1 := by
      dsimp [z]; rw [← Complex.exp_nat_mul]
      have harg : ((2 * ν : ℕ) : ℂ) * ((m : ℂ) * Real.pi / (ν : ℂ) * Complex.I) =
          (m : ℕ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hν0]
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
    change _ = ∑ k ∈ Finset.range (2 * ν), z ^ k at hsum
    rw [geom_sum_eq hzne1 (2 * ν), hz_two_nu, sub_self, zero_div] at hsum
    have hreal : 2 * doublePrimeSum ν
        (fun k ↦ Real.cos ((m : ℝ) * ((k : ℝ) * Real.pi / (ν : ℝ)))) = 0 := by
      exact_mod_cast hsum
    linarith

/-- Specialization of `doublePrimeSum_cos_nat_mul` when `2 * ν ∣ m`. -/
theorem doublePrimeSum_cos_nat_mul_of_dvd {ν m : ℕ} (hν : 1 ≤ ν) (hdvd : 2 * ν ∣ m) :
    doublePrimeSum ν (fun k ↦ Real.cos ((m : ℝ) * ((k : ℝ) * Real.pi / (ν : ℝ)))) = (ν : ℝ) := by
  rw [doublePrimeSum_cos_nat_mul hν]; split_ifs; rfl

/-- Specialization of `doublePrimeSum_cos_nat_mul` when `¬ (2 * ν ∣ m)`. -/
theorem doublePrimeSum_cos_nat_mul_of_not_dvd {ν m : ℕ} (hν : 1 ≤ ν) (hndvd : ¬ 2 * ν ∣ m) :
    doublePrimeSum ν (fun k ↦ Real.cos ((m : ℝ) * ((k : ℝ) * Real.pi / (ν : ℝ)))) = 0 := by
  rw [doublePrimeSum_cos_nat_mul hν]; split_ifs; rfl

private lemma sum_doublePrime_weight_mul_V_mul_V {ν : ℕ} (hν : 1 ≤ ν) (r s : ℕ) :
    doublePrimeSum ν (fun k ↦ (1 - chebLobattoEta ν k) *
        (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) *
        (Polynomial.Chebyshev.V ℝ s).eval (chebLobattoNode ν k)) =
      (if 2 * ν ∣ (r + s + 1) then (ν : ℝ) else 0) +
        (if 2 * ν ∣ (if r ≤ s then s - r else r - s) then (ν : ℝ) else 0) := by
  rw [← doublePrimeSum_reflect ν]
  let d : ℕ := if r ≤ s then s - r else r - s
  have hcongr : ∀ k ≤ ν,
      (1 - chebLobattoEta ν (ν - k)) *
          (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν (ν - k)) *
          (Polynomial.Chebyshev.V ℝ s).eval (chebLobattoNode ν (ν - k)) =
        Real.cos (((r + s + 1 : ℕ) : ℝ) * ((k : ℝ) * Real.pi / (ν : ℝ))) +
          Real.cos ((d : ℝ) * ((k : ℝ) * Real.pi / (ν : ℝ))) := by
    intro k hk
    have hν0 : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    let θ : ℝ := (k : ℝ) * Real.pi / (ν : ℝ)
    have hangle : ((ν - k : ℕ) : ℝ) * Real.pi / (ν : ℝ) = Real.pi - θ := by
      rw [Nat.cast_sub hk]
      dsimp [θ]
      field_simp [hν0]
    have heta : chebLobattoEta ν (ν - k) = -Real.cos θ := by
      rw [chebLobattoEta_def, hangle, Real.cos_pi_sub]
    have hnode : chebLobattoNode ν (ν - k) = Real.cos θ := by
      rw [chebLobattoNode_eq_neg_eta, heta, neg_neg]
    have hweight : 1 + Real.cos θ = 2 * (Real.cos (θ / 2)) ^ 2 := by
      have h := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h
      linarith
    have hVr := Polynomial.Chebyshev.V_real_cos θ r
    have hVs := Polynomial.Chebyshev.V_real_cos θ s
    have hprod := Real.two_mul_cos_mul_cos (((r : ℝ) + 1 / 2) * θ) (((s : ℝ) + 1 / 2) * θ)
    have hadd : ((r : ℝ) + 1 / 2) * θ + ((s : ℝ) + 1 / 2) * θ =
        ((r + s + 1 : ℕ) : ℝ) * θ := by
      push_cast
      ring
    have hsub : Real.cos (((r : ℝ) + 1 / 2) * θ - ((s : ℝ) + 1 / 2) * θ) =
        Real.cos ((d : ℝ) * θ) := by
      dsimp [d]
      split_ifs with hrs
      · rw [← Real.cos_neg, Nat.cast_sub hrs]
        congr 1
        ring
      · have hsr : s ≤ r := Nat.le_of_not_ge hrs
        rw [Nat.cast_sub hsr]
        congr 1
        ring
    rw [heta, hnode, show 1 - -Real.cos θ = 1 + Real.cos θ by ring, hweight]
    calc
      2 * Real.cos (θ / 2) ^ 2 * (Polynomial.Chebyshev.V ℝ r).eval (Real.cos θ) *
          (Polynomial.Chebyshev.V ℝ s).eval (Real.cos θ)
        = 2 * (Real.cos (θ / 2) * (Polynomial.Chebyshev.V ℝ r).eval (Real.cos θ)) *
            (Real.cos (θ / 2) * (Polynomial.Chebyshev.V ℝ s).eval (Real.cos θ)) := by ring
      _ = 2 * Real.cos (((r : ℝ) + 1 / 2) * θ) * Real.cos (((s : ℝ) + 1 / 2) * θ) := by
          rw [hVr, hVs]
      _ = Real.cos (((r : ℝ) + 1 / 2) * θ - ((s : ℝ) + 1 / 2) * θ) +
            Real.cos (((r : ℝ) + 1 / 2) * θ + ((s : ℝ) + 1 / 2) * θ) := hprod
      _ = Real.cos (((r + s + 1 : ℕ) : ℝ) * θ) + Real.cos ((d : ℝ) * θ) := by
          rw [hsub, hadd, add_comm]
  rw [doublePrimeSum_congr hcongr, doublePrimeSum_add,
    doublePrimeSum_cos_nat_mul hν, doublePrimeSum_cos_nat_mul hν]

/-- Discrete orthogonality of distinct third-kind Chebyshev polynomials of degree `< ν` under
the `doublePrimeSum` weight `(1 - η_k)`. -/
theorem sum_doublePrime_weight_mul_V_mul_V_eq_zero {ν r s : ℕ} (hν : 1 ≤ ν) (hr : r < ν)
    (hs : s < ν) (hrs : r ≠ s) :
    doublePrimeSum ν (fun k ↦ (1 - chebLobattoEta ν k) *
        (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) *
        (Polynomial.Chebyshev.V ℝ s).eval (chebLobattoNode ν k)) = 0 := by
  rw [sum_doublePrime_weight_mul_V_mul_V hν r s]
  have h1 : ¬ 2 * ν ∣ r + s + 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hd_pos : 0 < (if r ≤ s then s - r else r - s) := by split_ifs <;> omega
  have hd_lt : (if r ≤ s then s - r else r - s) < 2 * ν := by split_ifs <;> omega
  have h2 : ¬ 2 * ν ∣ (if r ≤ s then s - r else r - s) := Nat.not_dvd_of_pos_of_lt hd_pos hd_lt
  split_ifs
  ring

/-- Discrete squared norm of third-kind Chebyshev polynomials of degree `r < ν` under the
`doublePrimeSum` weight `(1 - η_k)`: equals `ν`. -/
theorem sum_doublePrime_weight_mul_V_sq_eq {ν r : ℕ} (hν : 1 ≤ ν) (hr : r < ν) :
    doublePrimeSum ν (fun k ↦ (1 - chebLobattoEta ν k) *
        (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) *
        (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k)) = (ν : ℝ) := by
  rw [sum_doublePrime_weight_mul_V_mul_V hν r r]
  have h1 : ¬ 2 * ν ∣ r + r + 1 := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hd : (if r ≤ r then r - r else r - r) = 0 := by simp
  rw [hd]
  simp [h1]

/-- Boundary mode coupling `(ν - 1, ν)` under the `doublePrimeSum` weight `(1 - η_k)`:
`V_{ν - 1}` and `V_ν` pair to `ν` rather than `0`. -/
theorem sum_doublePrime_weight_mul_V_pred_mul_V_self {ν : ℕ} (hν : 1 ≤ ν) :
    doublePrimeSum ν (fun k ↦ (1 - chebLobattoEta ν k) *
        (Polynomial.Chebyshev.V ℝ (ν - 1)).eval (chebLobattoNode ν k) *
        (Polynomial.Chebyshev.V ℝ ν).eval (chebLobattoNode ν k)) = (ν : ℝ) := by
  rw [sum_doublePrime_weight_mul_V_mul_V hν (ν - 1) ν]
  have hsum : ν - 1 + ν + 1 = 2 * ν := by omega
  have hd : (if ν - 1 ≤ ν then ν - (ν - 1) else ν - 1 - ν) = 1 := by
    split_ifs <;> omega
  have hndvd : ¬ 2 * ν ∣ 1 := Nat.not_dvd_of_pos_of_lt one_pos (by omega)
  rw [hsum, hd]
  simp [hndvd]

private lemma exists_sum_C_mul_V_of_degree_lt :
    ∀ {M : ℕ} {f : ℝ[X]}, f.degree < M →
      ∃ α : ℕ → ℝ, f = ∑ k ∈ Finset.range M, Polynomial.C (α k) * Polynomial.Chebyshev.V ℝ k
  | 0, f, hf => by
    refine ⟨fun _ ↦ 0, ?_⟩
    by_contra hne
    rw [Finset.sum_range_zero] at hne
    rw [Polynomial.degree_eq_natDegree hne] at hf
    exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hf)
  | m + 1, f, hf => by
    have hVm : (Polynomial.Chebyshev.V ℝ m).degree = m :=
      Polynomial.Chebyshev.degree_V ℝ m
    have hVm_ne : Polynomial.Chebyshev.V ℝ m ≠ 0 :=
      Polynomial.Chebyshev.V_ne_zero ℝ m
    let c : ℝ := f.coeff m / (Polynomial.Chebyshev.V ℝ m).leadingCoeff
    let g : ℝ[X] := f - Polynomial.C c * Polynomial.Chebyshev.V ℝ m
    have hg_deg : g.degree < m := by
      by_contra hge
      push Not at hge
      have hg0 : g ≠ 0 :=
        Polynomial.degree_ne_bot.mp (ne_of_gt ((WithBot.bot_lt_coe m).trans_le hge))
      have hk : m ≤ g.natDegree := by
        rw [Polynomial.degree_eq_natDegree hg0] at hge
        exact_mod_cast hge
      refine Polynomial.leadingCoeff_ne_zero.mpr hg0 ?_
      rw [Polynomial.leadingCoeff]
      rcases eq_or_lt_of_le hk with heq | hgt
      · dsimp only [g, c]
        rw [← heq, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          show (Polynomial.Chebyshev.V ℝ m).coeff m =
              (Polynomial.Chebyshev.V ℝ m).leadingCoeff by
            rw [Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_degree_eq_some hVm],
          div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hVm_ne), sub_self]
      · dsimp only [g]
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_eq_zero_of_degree_lt (hf.trans_le (by exact_mod_cast hgt)),
          Polynomial.coeff_eq_zero_of_degree_lt (by rw [hVm]; exact_mod_cast hgt),
          mul_zero, sub_zero]
    obtain ⟨α, hα⟩ := exists_sum_C_mul_V_of_degree_lt hg_deg
    refine ⟨fun k ↦ if k < m then α k else c, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [show (if m < m then α m else c) = c from by simp]
    rw [show ∑ k ∈ Finset.range m,
        Polynomial.C (if k < m then α k else c) * Polynomial.Chebyshev.V ℝ k = g from by
      rw [hα]
      exact Finset.sum_congr rfl fun k hk ↦ by
        have hkm : k < m := Finset.mem_range.mp hk
        simp [hkm]]
    exact (sub_add_cancel f (Polynomial.C c * Polynomial.Chebyshev.V ℝ m)).symm

/-- Exact polynomial reproduction: for `1 ≤ ν`, `h ≠ 0`, and any polynomial `p` of degree `< ν`,
the corrected third-kind Chebyshev expansion `chebThirdApproxCorr` recovers `p` identically. -/
theorem chebThirdApproxCorr_eq_of_degree_lt {ν : ℕ} (hν : 1 ≤ ν) {x₀ h : ℝ} (hh : h ≠ 0)
    {p : ℝ[X]} (hp : p.degree < ν) (x : ℝ) :
    chebThirdApproxCorr ν x₀ h (fun k ↦ p.eval (x₀ + chebLobattoBeta ν k * h)) x = p.eval x := by
  let L : ℝ[X] := Polynomial.C (h / 2) * (Polynomial.X + 1) + Polynomial.C x₀
  let q : ℝ[X] := p.comp L
  have hL_deg : L.natDegree = 1 := by
    have hX1 : (Polynomial.X + (1 : ℝ[X])).natDegree = 1 := Polynomial.natDegree_X_add_C 1
    have hmul_deg : (Polynomial.C (h / 2) * (Polynomial.X + 1)).natDegree = 1 := by
      rw [Polynomial.natDegree_C_mul (div_ne_zero hh two_ne_zero), hX1]
    have hC_deg : (Polynomial.C x₀).natDegree <
        (Polynomial.C (h / 2) * (Polynomial.X + 1)).natDegree := by
      rw [hmul_deg]
      simp
    rw [show L = Polynomial.C (h / 2) * (Polynomial.X + 1) + Polynomial.C x₀ from rfl,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt hC_deg, hmul_deg]
  have hq_deg : q.degree < ν := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · have hp0 : p ≠ 0 := fun hpzero ↦ hq0 (by simp [q, hpzero])
      rw [Polynomial.degree_eq_natDegree hq0]
      rw [Polynomial.degree_eq_natDegree hp0] at hp
      have hle : q.natDegree ≤ p.natDegree := by
        simpa [q, hL_deg] using Polynomial.natDegree_comp_le (p := p) (q := L)
      exact lt_of_le_of_lt (by exact_mod_cast hle) hp
  obtain ⟨α, hα⟩ := exists_sum_C_mul_V_of_degree_lt hq_deg
  have hq_colloc : ∀ k : ℕ,
      p.eval (x₀ + chebLobattoBeta ν k * h) =
        ∑ s ∈ Finset.range ν, α s * (Polynomial.Chebyshev.V ℝ s).eval (chebLobattoNode ν k) := by
    intro k
    have hL_eval : L.eval (chebLobattoNode ν k) = x₀ + chebLobattoBeta ν k * h := by
      dsimp [L]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C,
        ← two_mul_chebLobattoBeta_sub_one ν k]
      ring
    calc
      p.eval (x₀ + chebLobattoBeta ν k * h) = q.eval (chebLobattoNode ν k) := by
          rw [← hL_eval]
          simp only [q, Polynomial.eval_comp]
      _ = ∑ s ∈ Finset.range ν,
            α s * (Polynomial.Chebyshev.V ℝ s).eval (chebLobattoNode ν k) := by
          conv_lhs => rw [hα]
          simp [Polynomial.eval_finsetSum]
  have hcoeff : ∀ r ∈ Finset.range ν,
      chebThirdCoeff ν (fun k ↦ p.eval (x₀ + chebLobattoBeta ν k * h)) r = α r := by
    intro r hr
    have hr_lt : r < ν := Finset.mem_range.mp hr
    have hν0 : (ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [chebThirdCoeff_def]
    have hterm : (fun k ↦ (1 - chebLobattoEta ν k) *
        (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) *
        p.eval (x₀ + chebLobattoBeta ν k * h)) =
        fun k ↦ ∑ s ∈ Finset.range ν,
          α s * ((1 - chebLobattoEta ν k) *
            (Polynomial.Chebyshev.V ℝ r).eval (chebLobattoNode ν k) *
            (Polynomial.Chebyshev.V ℝ s).eval (chebLobattoNode ν k)) := by
      funext k
      rw [hq_colloc k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hterm, doublePrimeSum_sum, Finset.mul_sum]
    rw [Finset.sum_eq_single r]
    · rw [doublePrimeSum_const_mul, ← mul_assoc, mul_comm (1 / (ν : ℝ)) (α r), mul_assoc,
        sum_doublePrime_weight_mul_V_sq_eq hν hr_lt, one_div_mul_cancel hν0, mul_one]
    · intro s hs hsr
      have hs_lt : s < ν := Finset.mem_range.mp hs
      rw [doublePrimeSum_const_mul,
        sum_doublePrime_weight_mul_V_mul_V_eq_zero hν hr_lt hs_lt hsr.symm, mul_zero, mul_zero]
    · intro hnot
      exact absurd hr hnot
  have hL_x : L.eval (2 / h * (x - x₀) - 1) = x := by
    dsimp [L]
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_C]
    field_simp [hh]
    ring
  rw [chebThirdApproxCorr_def]
  calc
    ∑ r ∈ Finset.range ν,
        chebThirdCoeff ν (fun k ↦ p.eval (x₀ + chebLobattoBeta ν k * h)) r *
          (Polynomial.Chebyshev.V ℝ r).eval (2 / h * (x - x₀) - 1)
      = ∑ r ∈ Finset.range ν,
          α r * (Polynomial.Chebyshev.V ℝ r).eval (2 / h * (x - x₀) - 1) :=
        Finset.sum_congr rfl fun r hr ↦ by rw [hcoeff r hr]
    _ = q.eval (2 / h * (x - x₀) - 1) := by
        conv_rhs => rw [hα]
        simp [Polynomial.eval_finsetSum]
    _ = p.eval x := by
        conv_rhs => rw [← hL_x]
        simp only [q, Polynomial.eval_comp]

/-- Exact collocation interpolation: for `1 ≤ ν`, `h ≠ 0`, and `1 ≤ k ≤ ν`,
`chebThirdApproxCorr` reproduces `u k` at `x₀ + chebLobattoBeta ν k * h`. -/
theorem chebThirdApproxCorr_eval_colloc {ν : ℕ} (hν : 1 ≤ ν) {x₀ h : ℝ} (hh : h ≠ 0)
    (u : ℕ → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkν : k ≤ ν) :
    chebThirdApproxCorr ν x₀ h u (x₀ + chebLobattoBeta ν k * h) = u k := by
  let node : Fin ν → ℝ := fun j ↦ x₀ + chebLobattoBeta ν (j + 1) * h
  have hnode_inj : Function.Injective node := by
    intro i j hij
    dsimp [node] at hij
    have hβ : chebLobattoBeta ν (i + 1) = chebLobattoBeta ν (j + 1) :=
      mul_right_cancel₀ hh (add_left_cancel hij)
    have hi_mem : (i : ℕ) + 1 ∈ {m : ℕ | m ≤ ν} := show (i : ℕ) + 1 ≤ ν from i.isLt
    have hj_mem : (j : ℕ) + 1 ∈ {m : ℕ | m ≤ ν} := show (j : ℕ) + 1 ≤ ν from j.isLt
    have hval : (i : ℕ) + 1 = (j : ℕ) + 1 :=
      (strictMonoOn_chebLobattoBeta hν).injOn hi_mem hj_mem hβ
    exact Fin.ext (by omega)
  let p : ℝ[X] := Lagrange.interpolate Finset.univ node (fun j ↦ u (j + 1))
  have hp_deg : p.degree < ν := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      Lagrange.degree_interpolate_lt (s := Finset.univ) (fun j : Fin ν ↦ u (j + 1)) hnode_inj.injOn
  have hp_val : ∀ m : ℕ, 1 ≤ m → m ≤ ν →
      p.eval (x₀ + chebLobattoBeta ν m * h) = u m := by
    intro m hm1 hmν
    let j : Fin ν := ⟨m - 1, by omega⟩
    have hj_eq : (j : ℕ) + 1 = m := by simp [j]; omega
    have hev := Lagrange.eval_interpolate_at_node (fun j : Fin ν ↦ u (j + 1))
      hnode_inj.injOn (Finset.mem_univ j)
    dsimp [node] at hev
    rw [hj_eq] at hev
    exact hev
  have happrox_eq : chebThirdApproxCorr ν x₀ h u =
      chebThirdApproxCorr ν x₀ h (fun m ↦ p.eval (x₀ + chebLobattoBeta ν m * h)) := by
    funext x
    rw [chebThirdApproxCorr_def, chebThirdApproxCorr_def]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [chebThirdCoeff_eq_of_eq_on_Ioc (fun m hm1 hmν ↦ (hp_val m hm1 hmν).symm)]
  rw [happrox_eq, chebThirdApproxCorr_eq_of_degree_lt hν hh hp_deg, hp_val k hk1 hkν]

/-- Witness showing that at `ν = 1` with `u ≡ 1`, `chebThirdApprox` (summed through `r = 1`)
evaluates at `x₀ + chebLobattoBeta 1 1 * h` (`= x₀ + h`) to `2 ≠ 1`. -/
theorem chebThirdApprox_one_const_ne (x₀ : ℝ) {h : ℝ} (hh : h ≠ 0) :
    chebThirdApprox 1 x₀ h (fun _ ↦ 1) (x₀ + chebLobattoBeta 1 1 * h) = 2 ∧
      (2 : ℝ) ≠ 1 := by
  refine ⟨?_, by norm_num⟩
  have hIoo : Finset.Ioo 0 1 = ∅ := by ext x; simp; omega
  have hc0 : chebThirdCoeff 1 (fun _ ↦ 1) 0 = 1 := by
    rw [chebThirdCoeff_def, doublePrimeSum_def, hIoo]; simp; norm_num
  have hc1 : chebThirdCoeff 1 (fun _ ↦ 1) 1 = 1 := by
    rw [chebThirdCoeff_def, doublePrimeSum_def, hIoo]; simp; norm_num
  rw [chebThirdApprox_def, Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1,
    chebLobattoBeta_self le_rfl]
  have harg : 2 / h * (x₀ + 1 * h - x₀) - 1 = 1 := by field_simp [hh]; ring
  rw [harg]
  simp

end DiscreteOrthogonality

end Papers.arxiv_2307_09419
