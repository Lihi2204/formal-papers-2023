module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Baker, Elena Cherkaev, Vladimir
   Druskin, Shari Moskow, Mikhail Zaslavsky, "Regularized Reduced Order
   Lippman-Schwinger-Lanczos Method for Inverse Scattering Problems in the Frequency Domain",
   arXiv:2311.16367 (v1), https://arxiv.org/abs/2311.16367. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# SISO Reduced-Order Model and Lippmann-Schwinger-Lanczos Formulation

Formalizes Sections 2 and 3 of Baker, Cherkaev, Druskin, Moskow, and Zaslavsky
(`arXiv:2311.16367v1`) for single-input single-output (SISO) inverse scattering problems
governed by the one-dimensional Schrödinger operator on `(0, L)` with homogeneous Neumann
boundary conditions.

## Main declarations

- `Papers.arxiv_2311_16367.l2Inner1D`: Continuous $L^2(0, L)$ inner product.
- `Papers.arxiv_2311_16367.schrodingerOp1D`: One-dimensional Schrödinger operator
  $\mathcal{L} u = -u'' + p u$.
- `Papers.arxiv_2311_16367.IsSchrodingerSol1D`: Classical $C^2$ solution predicate for
  $(\mathcal{L} + \lambda I) u = g$ on $[0, L]$ with $u'(0) = u'(L) = 0$.
- `Papers.arxiv_2311_16367.galerkinMass1D`, `Papers.arxiv_2311_16367.galerkinStiff1D`:
  Galerkin mass and stiffness matrices $M_{ij} = \langle u_i, u_j \rangle$ and
  $S_{ij} = \langle u_i, \mathcal{L} u_j \rangle$.
- `Papers.arxiv_2311_16367.siso_mass_eq_divided_diff`,
  `Papers.arxiv_2311_16367.siso_stiff_eq_divided_diff`,
  `Papers.arxiv_2311_16367.siso_mass_diag_eq_neg_deriv`,
  `Papers.arxiv_2311_16367.siso_stiff_diag_eq_deriv_mul`,
  `Papers.arxiv_2311_16367.galerkinMass1D_eq_dataMassMatrix`,
  `Papers.arxiv_2311_16367.galerkinStiff1D_eq_dataStiffMatrix`: Data-driven formulas expressing
  $M$ and $S$ in terms of transfer-function samples $F(\lambda_j)$ and derivatives $F'(\lambda_j)$.
- `Papers.arxiv_2311_16367.prop1_galerkin_state_eq`,
  `Papers.arxiv_2311_16367.prop1_transfer_eq`,
  `Papers.arxiv_2311_16367.prop1_deriv_transfer_eq`: Proposition 1 establishing exact state,
  transfer-function, and derivative interpolation at the sample points $\lambda_j$.
- `Papers.arxiv_2311_16367.lanczos_rom_transfer_eq`,
  `Papers.arxiv_2311_16367.siso_lanczos_rom_state_eq`,
  `Papers.arxiv_2311_16367.sisoDataInternalSol`: Change-of-basis ROM representations under
  $M$-orthonormal Lanczos tridiagonalization and data-generated internal solutions.
- `Papers.arxiv_2311_16367.siso_lippmann_schwinger`,
  `Papers.arxiv_2311_16367.siso_lippmann_schwinger_deriv`,
  `Papers.arxiv_2311_16367.sisoLslForward`: Exact and differentiated SISO Lippmann-Schwinger
  integral identities and the $2m$-dimensional linearized LSL forward operator.
- `Papers.arxiv_2311_16367.posDefSqrt`, `Papers.arxiv_2311_16367.posDefInvSqrt`:
  Principal symmetric positive definite square root $M^{1/2}$ and inverse square root $M^{-1/2}$.

## Source correspondence

- `version-1.0.tex`, Section 2 (`\label{reviewSISO}`, lines 167–256): Equations `(1)`–`(6)`.
- `version-1.0.tex`, Section 3 (`\label{LSLsteps}`, lines 259–359): Equations `(7)`–`(19)` and
  Proposition 1.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2311_16367

open scoped Interval Matrix

public section

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    (∫ x in a..b, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]
    have hsum : IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b := by
      convert IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      simp
    rw [intervalIntegral.integral_add (hf k (Finset.mem_insert_self k s)) hsum,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Continuous $L^2(0, L)$ inner product $\langle w, v \rangle = \int_0^L w(x) v(x)\,dx$. -/
@[expose] noncomputable def l2Inner1D (L : ℝ) (w v : ℝ → ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..L, w x * v x

theorem l2Inner1D_def (L : ℝ) (w v : ℝ → ℝ) :
    l2Inner1D L w v = ∫ x in (0 : ℝ)..L, w x * v x := rfl

theorem l2Inner1D_symm (L : ℝ) (w v : ℝ → ℝ) :
    l2Inner1D L w v = l2Inner1D L v w := by
  simp only [l2Inner1D_def, mul_comm]

theorem l2Inner1D_self_nonneg {L : ℝ} (hL : 0 ≤ L) (w : ℝ → ℝ) :
    0 ≤ l2Inner1D L w w := by
  rw [l2Inner1D_def]
  exact intervalIntegral.integral_nonneg hL fun x _ ↦ mul_self_nonneg (w x)

/-- One-dimensional Schrödinger differential operator $(\mathcal{L} u)(x) = -u''(x) + p(x) u(x)$. -/
@[expose] noncomputable def schrodingerOp1D (p : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (deriv u) x + p x * u x

theorem schrodingerOp1D_def (p : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    schrodingerOp1D p u x = -deriv (deriv u) x + p x * u x := rfl

/-- Homogeneous Neumann boundary conditions $u'(0) = 0$ and $u'(L) = 0$ on $(0, L)$. -/
def IsNeumann1D (L : ℝ) (u : ℝ → ℝ) : Prop :=
  deriv u 0 = 0 ∧ deriv u L = 0

theorem isNeumann1D_def (L : ℝ) (u : ℝ → ℝ) :
    IsNeumann1D L u ↔ deriv u 0 = 0 ∧ deriv u L = 0 := Iff.rfl

@[simp]
theorem isNeumann1D_iff {L : ℝ} {u : ℝ → ℝ} :
    IsNeumann1D L u ↔ deriv u 0 = 0 ∧ deriv u L = 0 := Iff.rfl

/-- Classical $C^2$ regularity and homogeneous Neumann boundary conditions on $[0, L]$. -/
def IsRegNeumann1D (L : ℝ) (u : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Icc (0 : ℝ) L, DifferentiableAt ℝ u x) ∧
  (∀ x ∈ Set.Icc (0 : ℝ) L, DifferentiableAt ℝ (deriv u) x) ∧
  ContinuousOn (deriv (deriv u)) (Set.Icc (0 : ℝ) L) ∧
  IsNeumann1D L u

theorem isRegNeumann1D_def (L : ℝ) (u : ℝ → ℝ) :
    IsRegNeumann1D L u ↔
      (∀ x ∈ Set.Icc (0 : ℝ) L, DifferentiableAt ℝ u x) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) L, DifferentiableAt ℝ (deriv u) x) ∧
      ContinuousOn (deriv (deriv u)) (Set.Icc (0 : ℝ) L) ∧
      IsNeumann1D L u := Iff.rfl

/-- Solution predicate for the 1D frequency-domain Schrödinger boundary value problem
$-u''(x) + p(x) u(x) + \lambda u(x) = g(x)$ on $[0, L]$ with $u'(0) = u'(L) = 0$. -/
def IsSchrodingerSol1D (L : ℝ) (p g : ℝ → ℝ) (lam : ℝ) (u : ℝ → ℝ) : Prop :=
  IsRegNeumann1D L u ∧ ∀ x ∈ Set.Icc (0 : ℝ) L, schrodingerOp1D p u x + lam * u x = g x

theorem isSchrodingerSol1D_def (L : ℝ) (p g : ℝ → ℝ) (lam : ℝ) (u : ℝ → ℝ) :
    IsSchrodingerSol1D L p g lam u ↔
      IsRegNeumann1D L u ∧ ∀ x ∈ Set.Icc (0 : ℝ) L, schrodingerOp1D p u x + lam * u x = g x :=
  Iff.rfl

private lemma continuousOn_of_reg {L : ℝ} {u : ℝ → ℝ} (hu : IsRegNeumann1D L u) :
    ContinuousOn u (Set.Icc 0 L) :=
  fun x hx ↦ (hu.1 x hx).continuousAt.continuousWithinAt

private lemma continuousOn_deriv_of_reg {L : ℝ} {u : ℝ → ℝ} (hu : IsRegNeumann1D L u) :
    ContinuousOn (deriv u) (Set.Icc 0 L) :=
  fun x hx ↦ (hu.2.1 x hx).continuousAt.continuousWithinAt

/-- Integration by parts for the 1D Schrödinger operator under homogeneous Neumann boundary
conditions: $\langle u, \mathcal{L} v \rangle = \int_0^L u' v' + \int_0^L p u v$. -/
theorem inner_schrodingerOp1D_eq_dirichlet {L : ℝ} (hL : 0 ≤ L) {p : ℝ → ℝ}
    (hp : ContinuousOn p (Set.Icc 0 L)) {u v : ℝ → ℝ}
    (hu : IsRegNeumann1D L u) (hv : IsRegNeumann1D L v) :
    l2Inner1D L u (schrodingerOp1D p v) =
      (∫ x in (0 : ℝ)..L, deriv u x * deriv v x) + ∫ x in (0 : ℝ)..L, p x * (u x * v x) := by
  have hIcc : [[(0 : ℝ), L]] = Set.Icc 0 L := Set.uIcc_of_le hL
  have hu_cont : ContinuousOn u [[(0 : ℝ), L]] := hIcc ▸ continuousOn_of_reg hu
  have hdv_cont : ContinuousOn (deriv v) [[(0 : ℝ), L]] :=
    hIcc ▸ continuousOn_deriv_of_reg hv
  have hdu_cont : ContinuousOn (deriv u) [[(0 : ℝ), L]] :=
    hIcc ▸ continuousOn_deriv_of_reg hu
  have hddv_cont : ContinuousOn (deriv (deriv v)) [[(0 : ℝ), L]] := hIcc ▸ hv.2.2.1
  have hp_cont : ContinuousOn p [[(0 : ℝ), L]] := hIcc ▸ hp
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub
    (a := 0) (b := L) (u := u) (u' := deriv u) (v := deriv v) (v' := deriv (deriv v))
    (fun x hx ↦ (hu.1 x (hIcc ▸ hx)).hasDerivAt)
    (fun x hx ↦ (hv.2.1 x (hIcc ▸ hx)).hasDerivAt)
    hdu_cont.intervalIntegrable hddv_cont.intervalIntegrable
  rw [hv.2.2.2.2, hv.2.2.2.1, mul_zero, mul_zero, sub_zero] at hibp
  have hint1 : IntervalIntegrable (fun x ↦ deriv u x * deriv v x) MeasureTheory.volume 0 L :=
    (hdu_cont.mul hdv_cont).intervalIntegrable
  have hint2 : IntervalIntegrable (fun x ↦ u x * deriv (deriv v) x) MeasureTheory.volume 0 L :=
    (hu_cont.mul hddv_cont).intervalIntegrable
  rw [intervalIntegral.integral_add hint1 hint2] at hibp
  have hneg : ∫ x in (0 : ℝ)..L, u x * (-deriv (deriv v) x) =
      ∫ x in (0 : ℝ)..L, deriv u x * deriv v x := by
    have h1 : (fun x ↦ u x * (-deriv (deriv v) x)) = fun x ↦ -(u x * deriv (deriv v) x) := by
      ext x; ring
    rw [h1, intervalIntegral.integral_neg]
    linarith
  have hint_p : IntervalIntegrable (fun x ↦ u x * (p x * v x)) MeasureTheory.volume 0 L :=
    (hu_cont.mul (hp_cont.mul (hIcc ▸ continuousOn_of_reg hv))).intervalIntegrable
  have hint_d : IntervalIntegrable (fun x ↦ u x * (-deriv (deriv v) x)) MeasureTheory.volume 0 L :=
    (hu_cont.mul hddv_cont.neg).intervalIntegrable
  rw [l2Inner1D_def]
  have hfun : (fun x ↦ u x * schrodingerOp1D p v x) =
      fun x ↦ u x * (-deriv (deriv v) x) + u x * (p x * v x) := by
    ext x; simp only [schrodingerOp1D_def]; ring
  rw [hfun, intervalIntegral.integral_add hint_d hint_p, hneg]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

/-- Symmetry of the 1D Schrödinger operator under homogeneous Neumann boundary conditions:
$\langle u, \mathcal{L} v \rangle = \langle \mathcal{L} u, v \rangle$. -/
theorem inner_schrodingerOp1D_symm {L : ℝ} (hL : 0 ≤ L) {p : ℝ → ℝ}
    (hp : ContinuousOn p (Set.Icc 0 L)) {u v : ℝ → ℝ}
    (hu : IsRegNeumann1D L u) (hv : IsRegNeumann1D L v) :
    l2Inner1D L u (schrodingerOp1D p v) = l2Inner1D L (schrodingerOp1D p u) v := by
  rw [l2Inner1D_symm L (schrodingerOp1D p u) v,
    inner_schrodingerOp1D_eq_dirichlet hL hp hu hv,
    inner_schrodingerOp1D_eq_dirichlet hL hp hv hu]
  congr 1
  · refine intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  · refine intervalIntegral.integral_congr fun x _ ↦ by ring

/-- SISO frequency-domain transfer function $F(\lambda) = \langle g, u(\cdot; \lambda) \rangle$. -/
@[expose] noncomputable def transfer1D (L : ℝ) (g u : ℝ → ℝ) : ℝ :=
  l2Inner1D L g u

theorem transfer1D_def (L : ℝ) (g u : ℝ → ℝ) :
    transfer1D L g u = l2Inner1D L g u := rfl

/-- Galerkin mass matrix $M_{ij} = \langle u_i, u_j \rangle$ for snapshots $u_1, \dots, u_m$. -/
@[expose] noncomputable def galerkinMass1D {m : ℕ} (L : ℝ) (u : Fin m → ℝ → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ l2Inner1D L (u i) (u j)

theorem galerkinMass1D_apply {m : ℕ} (L : ℝ) (u : Fin m → ℝ → ℝ) (i j : Fin m) :
    galerkinMass1D L u i j = l2Inner1D L (u i) (u j) := rfl

/-- Galerkin stiffness matrix $S_{ij} = \langle u_i, \mathcal{L} u_j \rangle$. -/
@[expose] noncomputable def galerkinStiff1D {m : ℕ} (L : ℝ) (p : ℝ → ℝ) (u : Fin m → ℝ → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ l2Inner1D L (u i) (schrodingerOp1D p (u j))

theorem galerkinStiff1D_apply {m : ℕ} (L : ℝ) (p : ℝ → ℝ) (u : Fin m → ℝ → ℝ) (i j : Fin m) :
    galerkinStiff1D L p u i j = l2Inner1D L (u i) (schrodingerOp1D p (u j)) := rfl

/-- Galerkin right-hand side vector $b_i = \langle u_i, g \rangle$. -/
@[expose] noncomputable def galerkinRhs1D {m : ℕ} (L : ℝ) (g : ℝ → ℝ) (u : Fin m → ℝ → ℝ) :
    Fin m → ℝ :=
  fun i ↦ l2Inner1D L (u i) g

theorem galerkinRhs1D_apply {m : ℕ} (L : ℝ) (g : ℝ → ℝ) (u : Fin m → ℝ → ℝ) (i : Fin m) :
    galerkinRhs1D L g u i = l2Inner1D L (u i) g := rfl

/-- The Galerkin mass matrix $M_{ij} = \langle u_i, u_j \rangle$ is symmetric. -/
theorem galerkinMass1D_isSymm {m : ℕ} (L : ℝ) (u : Fin m → ℝ → ℝ) :
    (galerkinMass1D L u).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, galerkinMass1D_apply, l2Inner1D_symm]

/-- The Galerkin mass matrix $M_{ij} = \langle u_i, u_j \rangle$ is positive semidefinite for
continuous snapshots on $[0, L]$ ($0 \le L$). -/
theorem galerkinMass1D_posSemidef {m : ℕ} {L : ℝ} (hL : 0 ≤ L) {u : Fin m → ℝ → ℝ}
    (hu : ∀ i, ContinuousOn (u i) (Set.Icc 0 L)) :
    (galerkinMass1D L u).PosSemidef := by
  refine ⟨galerkinMass1D_isSymm L u, fun x ↦ ?_⟩
  simp only [star_trivial, galerkinMass1D_apply, l2Inner1D_def]
  have hIcc : [[(0 : ℝ), L]] = Set.Icc 0 L := Set.uIcc_of_le hL
  have hx_sum :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ (xi * ∫ t in (0 : ℝ)..L, u i t * u j t) * xj) =
      ∑ i : Fin m, x i * ∑ j : Fin m, (∫ t in (0 : ℝ)..L, u i t * u j t) * x j := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∀ i j : Fin m,
      IntervalIntegrable (fun t ↦ x i * (x j * (u i t * u j t))) MeasureTheory.volume 0 L :=
    fun i j ↦ (((hIcc ▸ hu i).mul (hIcc ▸ hu j)).const_mul (x j)).const_mul (x i)
      |>.intervalIntegrable
  have hint_i : ∀ i : Fin m,
      IntervalIntegrable (fun t ↦ ∑ j : Fin m, x i * (x j * (u i t * u j t)))
        MeasureTheory.volume 0 L := by
    intro i
    have heq : (∑ j : Fin m, fun t ↦ x i * (x j * (u i t * u j t))) =
        fun t ↦ ∑ j : Fin m, x i * (x j * (u i t * u j t)) := by
      ext t; exact Finset.sum_apply t Finset.univ _
    exact heq ▸ IntervalIntegrable.sum Finset.univ fun j _ ↦ hint i j
  have hsum1 : ∑ i : Fin m, x i * ∑ j : Fin m, (∫ t in (0 : ℝ)..L, u i t * u j t) * x j =
      ∫ t in (0 : ℝ)..L, (∑ i : Fin m, x i * u i t) * (∑ j : Fin m, x j * u j t) := by
    have hinner : ∀ i : Fin m,
        x i * ∑ j : Fin m, (∫ t in (0 : ℝ)..L, u i t * u j t) * x j =
          ∫ t in (0 : ℝ)..L, ∑ j : Fin m, x i * (x j * (u i t * u j t)) := by
      intro i
      rw [Finset.mul_sum, intervalIntegral_finset_sum Finset.univ fun j _ ↦ hint i j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← intervalIntegral.integral_mul_const (x j), ← intervalIntegral.integral_const_mul (x i)]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    simp_rw [hinner]
    rw [← intervalIntegral_finset_sum Finset.univ
      (f := fun i t ↦ ∑ j : Fin m, x i * (x j * (u i t * u j t))) (fun i _ ↦ hint_i i)]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hx_sum, hsum1]
  exact intervalIntegral.integral_nonneg hL fun t _ ↦ mul_self_nonneg _

/-- The Galerkin stiffness matrix $S_{ij} = \langle u_i, \mathcal{L} u_j \rangle$ is symmetric
when each $u_i$ satisfies the Neumann boundary conditions. -/
theorem galerkinStiff1D_isSymm {m : ℕ} {L : ℝ} (hL : 0 ≤ L) {p : ℝ → ℝ}
    (hp : ContinuousOn p (Set.Icc 0 L)) {u : Fin m → ℝ → ℝ}
    (hu : ∀ i, IsRegNeumann1D L (u i)) :
    (galerkinStiff1D L p u).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, galerkinStiff1D_apply]
  rw [inner_schrodingerOp1D_symm hL hp (hu j) (hu i), l2Inner1D_symm]

/-- The Galerkin right-hand side entry $b_i = \langle u_i, g \rangle$ equals $F(\lambda_i)$. -/
theorem galerkinRhs1D_eq_transfer {m : ℕ} (L : ℝ) (g : ℝ → ℝ) (u : Fin m → ℝ → ℝ) (i : Fin m) :
    galerkinRhs1D L g u i = transfer1D L g (u i) := by
  rw [galerkinRhs1D_apply, transfer1D_def, l2Inner1D_symm]

/-- First bilinear pencil relation: $S_{ij} + \lambda_j M_{ij} = F(\lambda_i)$. -/
theorem siso_stiff_add_mul_mass_left {m : ℕ} {L : ℝ} (hL : 0 ≤ L) {p g : ℝ → ℝ}
    (hp : ContinuousOn p (Set.Icc 0 L)) {lam : Fin m → ℝ} {u : Fin m → ℝ → ℝ}
    (hsol : ∀ i, IsSchrodingerSol1D L p g (lam i) (u i)) (i j : Fin m) :
    galerkinStiff1D L p u i j + lam j * galerkinMass1D L u i j = transfer1D L g (u i) := by
  have hIcc : [[(0 : ℝ), L]] = Set.Icc 0 L := Set.uIcc_of_le hL
  have hui_cont : ContinuousOn (u i) [[(0 : ℝ), L]] := hIcc ▸ continuousOn_of_reg (hsol i).1
  have huj_cont : ContinuousOn (u j) [[(0 : ℝ), L]] := hIcc ▸ continuousOn_of_reg (hsol j).1
  have hLj_cont : ContinuousOn (schrodingerOp1D p (u j)) [[(0 : ℝ), L]] := by
    have h1 : ContinuousOn (deriv (deriv (u j))) (Set.Icc 0 L) := (hsol j).1.2.2.1
    exact hIcc ▸ (h1.neg.add (hp.mul (continuousOn_of_reg (hsol j).1)))
  have hint1 : IntervalIntegrable (fun x ↦ u i x * schrodingerOp1D p (u j) x)
      MeasureTheory.volume 0 L := (hui_cont.mul hLj_cont).intervalIntegrable
  have hint2 : IntervalIntegrable (fun x ↦ lam j * (u i x * u j x))
      MeasureTheory.volume 0 L := ((hui_cont.mul huj_cont).const_mul (lam j)).intervalIntegrable
  rw [galerkinStiff1D_apply, galerkinMass1D_apply, transfer1D_def, l2Inner1D_def, l2Inner1D_def,
    l2Inner1D_def, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hint1 hint2]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  have h := (hsol j).2 x (hIcc ▸ hx)
  calc
    u i x * schrodingerOp1D p (u j) x + lam j * (u i x * u j x)
      = u i x * (schrodingerOp1D p (u j) x + lam j * u j x) := by ring
    _ = g x * u i x := by rw [h, mul_comm]

/-- Second bilinear pencil relation: $S_{ij} + \lambda_i M_{ij} = F(\lambda_j)$. -/
theorem siso_stiff_add_mul_mass_right {m : ℕ} {L : ℝ} (hL : 0 ≤ L) {p g : ℝ → ℝ}
    (hp : ContinuousOn p (Set.Icc 0 L)) {lam : Fin m → ℝ} {u : Fin m → ℝ → ℝ}
    (hsol : ∀ i, IsSchrodingerSol1D L p g (lam i) (u i)) (i j : Fin m) :
    galerkinStiff1D L p u i j + lam i * galerkinMass1D L u i j = transfer1D L g (u j) := by
  have hsymS : galerkinStiff1D L p u i j = galerkinStiff1D L p u j i := by
    have h := congrFun (congrFun (galerkinStiff1D_isSymm hL hp (fun k ↦ (hsol k).1)) j) i
    simpa only [Matrix.transpose_apply] using h
  have hsymM : galerkinMass1D L u i j = galerkinMass1D L u j i := by
    simp only [galerkinMass1D_apply, l2Inner1D_symm]
  rw [hsymS, hsymM]
  exact siso_stiff_add_mul_mass_left hL hp hsol j i

/-- Off-diagonal data-driven mass matrix formula: for $\lambda_i \ne \lambda_j$,
$M_{ij} = \frac{F(\lambda_i) - F(\lambda_j)}{\lambda_j - \lambda_i}$. -/
theorem siso_mass_eq_divided_diff {m : ℕ} {L : ℝ} (hL : 0 ≤ L) {p g : ℝ → ℝ}
    (hp : ContinuousOn p (Set.Icc 0 L)) {lam : Fin m → ℝ} {u : Fin m → ℝ → ℝ}
    (hsol : ∀ i, IsSchrodingerSol1D L p g (lam i) (u i))
    {i j : Fin m} (hij : lam i ≠ lam j) :
    galerkinMass1D L u i j =
      (transfer1D L g (u i) - transfer1D L g (u j)) / (lam j - lam i) := by
  have h1 := siso_stiff_add_mul_mass_left hL hp hsol i j
  have h2 := siso_stiff_add_mul_mass_right hL hp hsol i j
  have hne : lam j - lam i ≠ 0 := sub_ne_zero.mpr hij.symm
  rw [eq_div_iff hne]
  linear_combination h1 - h2

/-- Off-diagonal data-driven stiffness matrix formula: for $\lambda_i \ne \lambda_j$,
$S_{ij} = \frac{F(\lambda_j)\lambda_j - F(\lambda_i)\lambda_i}{\lambda_j - \lambda_i}$. -/
theorem siso_stiff_eq_divided_diff {m : ℕ} {L : ℝ} (hL : 0 ≤ L) {p g : ℝ → ℝ}
    (hp : ContinuousOn p (Set.Icc 0 L)) {lam : Fin m → ℝ} {u : Fin m → ℝ → ℝ}
    (hsol : ∀ i, IsSchrodingerSol1D L p g (lam i) (u i))
    {i j : Fin m} (hij : lam i ≠ lam j) :
    galerkinStiff1D L p u i j =
      (transfer1D L g (u j) * lam j - transfer1D L g (u i) * lam i) / (lam j - lam i) := by
  have h1 := siso_stiff_add_mul_mass_left hL hp hsol i j
  have h2 := siso_stiff_add_mul_mass_right hL hp hsol i j
  have hne : lam j - lam i ≠ 0 := sub_ne_zero.mpr hij.symm
  rw [eq_div_iff hne]
  linear_combination lam j * h2 - lam i * h1

/-- Diagonal data-driven mass formula: if $\partial_\lambda u(\lambda_i)$ satisfies the
differentiated Neumann BVP $(\mathcal{L} + \lambda_i I)\partial_\lambda u = -u_i$ and
$F'(\lambda_i) = \langle g, \partial_\lambda u(\lambda_i) \rangle$, then
$M_{ii} = -F'(\lambda_i)$. -/
theorem siso_mass_diag_eq_neg_deriv {L : ℝ} (hL : 0 ≤ L) {p g u du : ℝ → ℝ} {lam₀ F' : ℝ}
    (hp : ContinuousOn p (Set.Icc 0 L))
    (hsol : IsSchrodingerSol1D L p g lam₀ u)
    (hdu_reg : IsRegNeumann1D L du)
    (hdu_pde : ∀ x ∈ Set.Icc (0 : ℝ) L, schrodingerOp1D p du x + lam₀ * du x = -u x)
    (hF' : F' = l2Inner1D L g du) :
    l2Inner1D L u u = -F' := by
  have hIcc : [[(0 : ℝ), L]] = Set.Icc 0 L := Set.uIcc_of_le hL
  have hsym := inner_schrodingerOp1D_symm hL hp hdu_reg hsol.1
  have hu_cont : ContinuousOn u [[(0 : ℝ), L]] := hIcc ▸ continuousOn_of_reg hsol.1
  have hdu_cont : ContinuousOn du [[(0 : ℝ), L]] := hIcc ▸ continuousOn_of_reg hdu_reg
  have hLu_cont : ContinuousOn (schrodingerOp1D p u) [[(0 : ℝ), L]] :=
    hIcc ▸ (hsol.1.2.2.1.neg.add (hp.mul (continuousOn_of_reg hsol.1)))
  have hLdu_cont : ContinuousOn (schrodingerOp1D p du) [[(0 : ℝ), L]] :=
    hIcc ▸ (hdu_reg.2.2.1.neg.add (hp.mul (continuousOn_of_reg hdu_reg)))
  have h1 : (∫ x in (0 : ℝ)..L, du x * (schrodingerOp1D p u x + lam₀ * u x)) =
      l2Inner1D L du g := by
    rw [l2Inner1D_def]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [hsol.2 x (hIcc ▸ hx)]
  have h2 : (∫ x in (0 : ℝ)..L, u x * (schrodingerOp1D p du x + lam₀ * du x)) =
      -l2Inner1D L u u := by
    rw [l2Inner1D_def, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [hdu_pde x (hIcc ▸ hx)]
    ring
  have hexp1 : (∫ x in (0 : ℝ)..L, du x * (schrodingerOp1D p u x + lam₀ * u x)) =
      l2Inner1D L du (schrodingerOp1D p u) + lam₀ * l2Inner1D L du u := by
    rw [l2Inner1D_def, l2Inner1D_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        (f := fun x ↦ du x * schrodingerOp1D p u x) (g := fun x ↦ lam₀ * (du x * u x))
        (hdu_cont.mul hLu_cont).intervalIntegrable
        ((hdu_cont.mul hu_cont).const_mul lam₀).intervalIntegrable]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  have hexp2 : (∫ x in (0 : ℝ)..L, u x * (schrodingerOp1D p du x + lam₀ * du x)) =
      l2Inner1D L u (schrodingerOp1D p du) + lam₀ * l2Inner1D L u du := by
    rw [l2Inner1D_def, l2Inner1D_def, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add
        (f := fun x ↦ u x * schrodingerOp1D p du x) (g := fun x ↦ lam₀ * (u x * du x))
        (hu_cont.mul hLdu_cont).intervalIntegrable
        ((hu_cont.mul hdu_cont).const_mul lam₀).intervalIntegrable]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hexp1, l2Inner1D_symm L du u] at h1
  rw [hexp2, l2Inner1D_symm L u (schrodingerOp1D p du)] at h2
  rw [hF', l2Inner1D_symm L g du]
  linarith

/-- Diagonal data-driven stiffness formula: under the same resolvent differentiation
hypotheses,
$S_{ii} = F(\lambda_i) + \lambda_i F'(\lambda_i) = \frac{d(\lambda F)}{d\lambda}(\lambda_i)$. -/
theorem siso_stiff_diag_eq_deriv_mul {L : ℝ} (hL : 0 ≤ L) {p g u du : ℝ → ℝ} {lam₀ F' : ℝ}
    (hp : ContinuousOn p (Set.Icc 0 L))
    (hsol : IsSchrodingerSol1D L p g lam₀ u)
    (hdu_reg : IsRegNeumann1D L du)
    (hdu_pde : ∀ x ∈ Set.Icc (0 : ℝ) L, schrodingerOp1D p du x + lam₀ * du x = -u x)
    (hF' : F' = l2Inner1D L g du) :
    l2Inner1D L u (schrodingerOp1D p u) = transfer1D L g u + lam₀ * F' := by
  have hm := siso_mass_diag_eq_neg_deriv hL hp hsol hdu_reg hdu_pde hF'
  have hpde := siso_stiff_add_mul_mass_left hL hp
    (lam := fun _ : Fin 1 ↦ lam₀) (u := fun _ : Fin 1 ↦ u) (fun _ ↦ hsol) 0 0
  simp only [galerkinStiff1D_apply, galerkinMass1D_apply] at hpde
  rw [hm] at hpde
  linarith

/-- Data-driven mass matrix constructed directly from samples $F(\lambda_j)$ and derivatives
$F'(\lambda_j)$ via divided differences off the diagonal and $-F'(\lambda_i)$ on the diagonal. -/
@[expose] noncomputable def dataMassMatrix {m : ℕ} (lam F dF : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ if i = j then -dF i else (F i - F j) / (lam j - lam i)

theorem dataMassMatrix_apply_same {m : ℕ} (lam F dF : Fin m → ℝ) (i : Fin m) :
    dataMassMatrix lam F dF i i = -dF i := by
  simp [dataMassMatrix]

theorem dataMassMatrix_apply_of_ne {m : ℕ} (lam F dF : Fin m → ℝ) {i j : Fin m} (hij : i ≠ j) :
    dataMassMatrix lam F dF i j = (F i - F j) / (lam j - lam i) := by
  simp [dataMassMatrix, hij]

/-- Data-driven stiffness matrix constructed directly from samples $F(\lambda_j)$ and derivatives
$F'(\lambda_j)$ via divided differences off the diagonal and
$\frac{d(\lambda F)}{d\lambda}(\lambda_i)$ on the diagonal. -/
@[expose] noncomputable def dataStiffMatrix {m : ℕ} (lam F dF : Fin m → ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i = j then F i + lam i * dF i else (F j * lam j - F i * lam i) / (lam j - lam i)

theorem dataStiffMatrix_apply_same {m : ℕ} (lam F dF : Fin m → ℝ) (i : Fin m) :
    dataStiffMatrix lam F dF i i = F i + lam i * dF i := by
  simp [dataStiffMatrix]

theorem dataStiffMatrix_apply_of_ne {m : ℕ} (lam F dF : Fin m → ℝ) {i j : Fin m} (hij : i ≠ j) :
    dataStiffMatrix lam F dF i j = (F j * lam j - F i * lam i) / (lam j - lam i) := by
  simp [dataStiffMatrix, hij]

/-- Full matrix identification of the SISO Galerkin mass matrix with `dataMassMatrix`
(`eq:massmtr`). -/
theorem galerkinMass1D_eq_dataMassMatrix {m : ℕ} {L : ℝ} (hL : 0 ≤ L) {p g : ℝ → ℝ}
    (hp : ContinuousOn p (Set.Icc 0 L)) {lam : Fin m → ℝ} {u du : Fin m → ℝ → ℝ}
    {F dF : Fin m → ℝ}
    (hlam : Function.Injective lam)
    (hsol : ∀ i, IsSchrodingerSol1D L p g (lam i) (u i))
    (hF : ∀ i, F i = transfer1D L g (u i))
    (hdu_reg : ∀ i, IsRegNeumann1D L (du i))
    (hdu_pde : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) L, schrodingerOp1D p (du i) x + lam i * du i x = -u i x)
    (hdF : ∀ i, dF i = l2Inner1D L g (du i)) :
    galerkinMass1D L u = dataMassMatrix lam F dF := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [galerkinMass1D_apply, dataMassMatrix_apply_same]
    exact siso_mass_diag_eq_neg_deriv hL hp (hsol i) (hdu_reg i) (hdu_pde i) (hdF i)
  · rw [dataMassMatrix_apply_of_ne lam F dF hij, hF i, hF j]
    exact siso_mass_eq_divided_diff hL hp hsol (fun h ↦ hij (hlam h))

/-- Full matrix identification of the SISO Galerkin stiffness matrix with `dataStiffMatrix`
(`eq:stifmtr`). -/
theorem galerkinStiff1D_eq_dataStiffMatrix {m : ℕ} {L : ℝ} (hL : 0 ≤ L) {p g : ℝ → ℝ}
    (hp : ContinuousOn p (Set.Icc 0 L)) {lam : Fin m → ℝ} {u du : Fin m → ℝ → ℝ}
    {F dF : Fin m → ℝ}
    (hlam : Function.Injective lam)
    (hsol : ∀ i, IsSchrodingerSol1D L p g (lam i) (u i))
    (hF : ∀ i, F i = transfer1D L g (u i))
    (hdu_reg : ∀ i, IsRegNeumann1D L (du i))
    (hdu_pde : ∀ i, ∀ x ∈ Set.Icc (0 : ℝ) L, schrodingerOp1D p (du i) x + lam i * du i x = -u i x)
    (hdF : ∀ i, dF i = l2Inner1D L g (du i)) :
    galerkinStiff1D L p u = dataStiffMatrix lam F dF := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [galerkinStiff1D_apply, dataStiffMatrix_apply_same, hF i]
    exact siso_stiff_diag_eq_deriv_mul hL hp (hsol i) (hdu_reg i) (hdu_pde i) (hdF i)
  · rw [dataStiffMatrix_apply_of_ne lam F dF hij, hF i, hF j]
    exact siso_stiff_eq_divided_diff hL hp hsol (fun h ↦ hij (hlam h))

theorem dataMassMatrix_isSymm {m : ℕ} (lam F dF : Fin m → ℝ) :
    (dataMassMatrix lam F dF).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [dataMassMatrix_apply_of_ne lam F dF hij,
      dataMassMatrix_apply_of_ne lam F dF (Ne.symm hij)]
    have h1 : lam i - lam j = -(lam j - lam i) := by ring
    have h2 : F j - F i = -(F i - F j) := by ring
    rw [h1, h2, neg_div_neg_eq]

theorem dataStiffMatrix_isSymm {m : ℕ} (lam F dF : Fin m → ℝ) :
    (dataStiffMatrix lam F dF).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [dataStiffMatrix_apply_of_ne lam F dF hij,
      dataStiffMatrix_apply_of_ne lam F dF (Ne.symm hij)]
    have h1 : lam i - lam j = -(lam j - lam i) := by ring
    have h2 : F i * lam i - F j * lam j = -(F j * lam j - F i * lam i) := by ring
    rw [h1, h2, neg_div_neg_eq]

private lemma unit_inv_eq {m : ℕ} (U : (Matrix (Fin m) (Fin m) ℝ)ˣ) :
    (U : Matrix (Fin m) (Fin m) ℝ)⁻¹ = ↑U⁻¹ := by
  have hdet : IsUnit (U : Matrix (Fin m) (Fin m) ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ⟨U, rfl⟩
  calc
    (U : Matrix (Fin m) (Fin m) ℝ)⁻¹
      = (U : Matrix (Fin m) (Fin m) ℝ)⁻¹ * ((U : Matrix (Fin m) (Fin m) ℝ) * ↑U⁻¹) := by
          simp
    _ = ((U : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (U : Matrix (Fin m) (Fin m) ℝ)) * ↑U⁻¹ := by
          rw [Matrix.mul_assoc]
    _ = ↑U⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hdet, one_mul]

/-- Fundamental column identity for the data-driven matrix pencil: for distinct sample
frequencies $\lambda_1, \dots, \lambda_m$, $(S + \lambda_j M) e_j = F$. -/
theorem dataMatrix_mulVec_single {m : ℕ} {lam F dF : Fin m → ℝ} (hlam : Function.Injective lam)
    (j : Fin m) :
    (dataStiffMatrix lam F dF + lam j • dataMassMatrix lam F dF) *ᵥ Pi.single j 1 = F := by
  ext i
  rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
  simp only [Matrix.col_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [dataStiffMatrix_apply_same, dataMassMatrix_apply_same]
    ring
  · rw [dataStiffMatrix_apply_of_ne lam F dF hij, dataMassMatrix_apply_of_ne lam F dF hij]
    have hne : lam j - lam i ≠ 0 := sub_ne_zero.mpr (fun h ↦ hij (hlam h.symm))
    field_simp [hne]
    ring

/-- Proposition 1 (coordinate form): at $\lambda = \lambda_j$, the Galerkin coefficient vector
$c(\lambda_j) = (S + \lambda_j M)^{-1} b$ equals the $j$-th standard basis vector $e_j$. -/
theorem prop1_galerkin_coeff_eq {m : ℕ} {lam F dF : Fin m → ℝ} (hlam : Function.Injective lam)
    (j : Fin m)
    (hunit : IsUnit (dataStiffMatrix lam F dF + lam j • dataMassMatrix lam F dF)) :
    (dataStiffMatrix lam F dF + lam j • dataMassMatrix lam F dF)⁻¹ *ᵥ F = Pi.single j 1 := by
  rcases hunit with ⟨U, hU⟩
  have hUinv : (dataStiffMatrix lam F dF + lam j • dataMassMatrix lam F dF)⁻¹ = ↑U⁻¹ := by
    rw [← hU, unit_inv_eq]
  rw [hUinv, ← dataMatrix_mulVec_single (F := F) (dF := dF) hlam j, ← hU, Matrix.mulVec_mulVec]
  ext i
  simp [Matrix.col_apply, Matrix.one_apply, Pi.single_apply]

/-- Proposition 1 (state interpolation): at $\lambda = \lambda_j$, the Galerkin state projection
$\hat{u}(\lambda_j) = \sum_{i=1}^m c_i(\lambda_j) u_i$ reproduces the exact snapshot $u_j$. -/
theorem prop1_galerkin_state_eq {m : ℕ} {lam F dF : Fin m → ℝ} (hlam : Function.Injective lam)
    (u : Fin m → ℝ → ℝ) (j : Fin m)
    (hunit : IsUnit (dataStiffMatrix lam F dF + lam j • dataMassMatrix lam F dF)) (x : ℝ) :
    (∑ i : Fin m,
      ((dataStiffMatrix lam F dF + lam j • dataMassMatrix lam F dF)⁻¹ *ᵥ F) i * u i x) =
      u j x := by
  rw [prop1_galerkin_coeff_eq hlam j hunit]
  simp [Pi.single_apply]

/-- Proposition 1 (transfer-function interpolation): $\hat{F}(\lambda_j) = F(\lambda_j)$. -/
theorem prop1_transfer_eq {m : ℕ} {lam F dF : Fin m → ℝ} (hlam : Function.Injective lam)
    (j : Fin m)
    (hunit : IsUnit (dataStiffMatrix lam F dF + lam j • dataMassMatrix lam F dF)) :
    F ⬝ᵥ ((dataStiffMatrix lam F dF + lam j • dataMassMatrix lam F dF)⁻¹ *ᵥ F) = F j := by
  rw [prop1_galerkin_coeff_eq hlam j hunit]
  simp

private lemma continuous_det_pencil {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ) :
    Continuous fun l : ℝ ↦ (S + l • M).det := by
  simp_rw [Matrix.det_apply]
  fun_prop

private lemma continuous_adjugate_pencil {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ) :
    Continuous fun l : ℝ ↦ (S + l • M).adjugate := by
  change Continuous fun l : ℝ ↦ fun i j ↦ (S + l • M).adjugate i j
  rw [continuous_pi_iff]
  intro i
  rw [continuous_pi_iff]
  intro j
  simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
  fun_prop

private lemma isUnit_pencil_eventually {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ) {l₀ : ℝ}
    (hunit : IsUnit (S + l₀ • M)) :
    ∀ᶠ l in nhds l₀, IsUnit (S + l • M) := by
  have hcont := continuous_det_pencil S M
  have hne : (S + l₀ • M).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit |>.ne_zero
  filter_upwards [hcont.continuousAt.eventually_ne hne] with l hl
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hl)

private lemma continuousAt_pencil_inv_apply {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ) {l₀ : ℝ}
    (hunit : IsUnit (S + l₀ • M)) (a b : Fin m) :
    ContinuousAt (fun l : ℝ ↦ (S + l • M)⁻¹ a b) l₀ := by
  have hdet : (S + l₀ • M).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit |>.ne_zero
  have hadj : ContinuousAt (fun l : ℝ ↦ (S + l • M).adjugate a b) l₀ :=
    ((continuous_pi_iff.mp ((continuous_pi_iff.mp
      (continuous_adjugate_pencil S M)) a)) b).continuousAt
  have hdet_inv : ContinuousAt (fun l : ℝ ↦ (S + l • M).det⁻¹) l₀ :=
    ((continuous_det_pencil S M).continuousAt).inv₀ hdet
  have heq : (fun l : ℝ ↦ (S + l • M)⁻¹ a b) =
      fun l : ℝ ↦ (S + l • M).det⁻¹ * (S + l • M).adjugate a b := by
    ext l
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  rw [heq]
  exact hdet_inv.mul hadj

private lemma hasDerivAt_pencil_inv_apply {m : ℕ} (S M : Matrix (Fin m) (Fin m) ℝ) {l₀ : ℝ}
    (hunit : IsUnit (S + l₀ • M)) (a b : Fin m) :
    HasDerivAt (fun l : ℝ ↦ (S + l • M)⁻¹ a b)
      ((-(S + l₀ • M)⁻¹ * M * (S + l₀ • M)⁻¹) a b) l₀ := by
  set A₀ := S + l₀ • M
  obtain ⟨U₀, hU₀⟩ := hunit
  have hA₀_inv : A₀⁻¹ = ↑U₀⁻¹ := by rw [← hU₀, unit_inv_eq]
  have h_ev := isUnit_pencil_eventually S M ⟨U₀, hU₀⟩
  rw [hasDerivAt_iff_tendsto_slope]
  have h_eq : ∀ᶠ l in nhdsWithin l₀ {l₀}ᶜ,
      (l - l₀)⁻¹ • ((S + l • M)⁻¹ a b - A₀⁻¹ a b) =
        (-(S + l • M)⁻¹ * M * A₀⁻¹) a b := by
    filter_upwards [nhdsWithin_le_nhds h_ev, eventually_mem_nhdsWithin] with l hl hl_ne
    obtain ⟨U, hU⟩ := hl
    have hAl_inv : (S + l • M)⁻¹ = ↑U⁻¹ := by rw [← hU, unit_inv_eq]
    have hdiff : (S + l • M)⁻¹ - A₀⁻¹ = -((l - l₀) • ((S + l • M)⁻¹ * M * A₀⁻¹)) := by
      calc
        (S + l • M)⁻¹ - A₀⁻¹
          = (S + l • M)⁻¹ * (A₀ - (S + l • M)) * A₀⁻¹ := by
              rw [mul_sub, sub_mul, hAl_inv, hA₀_inv, ← hU, ← hU₀]
              simp [mul_assoc]
        _ = (S + l • M)⁻¹ * (-((l - l₀) • M)) * A₀⁻¹ := by
              congr 2
              ext i j
              simp only [A₀, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
                Matrix.neg_apply, smul_eq_mul]
              ring
        _ = -((l - l₀) • ((S + l • M)⁻¹ * M * A₀⁻¹)) := by
              simp [mul_neg, neg_mul]
    have hdiff_ab := congrFun (congrFun hdiff a) b
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul] at hdiff_ab
    rw [smul_eq_mul, hdiff_ab, mul_neg, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hl_ne),
      one_mul]
    simp only [Matrix.neg_mul, Matrix.neg_apply]
  have hlim : Filter.Tendsto (fun l : ℝ ↦ (-(S + l • M)⁻¹ * M * A₀⁻¹) a b)
      (nhdsWithin l₀ {l₀}ᶜ) (nhds ((-(A₀⁻¹ * M * A₀⁻¹)) a b)) := by
    have hcongr : (fun l : ℝ ↦ (-(S + l • M)⁻¹ * M * A₀⁻¹) a b) =
        fun l : ℝ ↦ -∑ c : Fin m, (∑ d : Fin m, (S + l • M)⁻¹ a d * M d c) * A₀⁻¹ c b := by
      ext l
      simp only [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_neg_distrib, neg_mul]
    have hcont_rhs :
        ContinuousAt
          (fun l : ℝ ↦ -∑ c : Fin m, (∑ d : Fin m, (S + l • M)⁻¹ a d * M d c) * A₀⁻¹ c b) l₀ := by
      have h_each : ∀ d : Fin m, ContinuousAt (fun l : ℝ ↦ (S + l • M)⁻¹ a d) l₀ :=
        fun d ↦ continuousAt_pencil_inv_apply S M ⟨U₀, hU₀⟩ a d
      fun_prop
    have hlim_sum :
        Filter.Tendsto
          (fun l : ℝ ↦ -∑ c : Fin m, (∑ d : Fin m, (S + l • M)⁻¹ a d * M d c) * A₀⁻¹ c b)
          (nhdsWithin l₀ {l₀}ᶜ)
          (nhds (-∑ c : Fin m, (∑ d : Fin m, A₀⁻¹ a d * M d c) * A₀⁻¹ c b)) :=
      hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds
    have htarget :
        (-∑ c : Fin m, (∑ d : Fin m, A₀⁻¹ a d * M d c) * A₀⁻¹ c b) =
          (-(A₀⁻¹ * M * A₀⁻¹)) a b := by
      simp only [Matrix.neg_apply, Matrix.mul_apply]
    rw [hcongr, ← htarget]
    exact hlim_sum
  have htarget2 : ((-(A₀⁻¹ * M * A₀⁻¹)) a b) = ((-(S + l₀ • M)⁻¹ * M * (S + l₀ • M)⁻¹) a b) := by
    simp [A₀]
  rw [← htarget2]
  exact hlim.congr' (Filter.EventuallyEq.symm h_eq)

/-- Proposition 1 (Hermite derivative interpolation): the ROM transfer function
$\hat{F}(\lambda) = b^\top (S + \lambda M)^{-1} b$ matches the exact derivative
$\frac{d\hat{F}}{d\lambda}(\lambda_j) = F'(\lambda_j)$ at every sample point $\lambda_j$. -/
theorem prop1_deriv_transfer_eq {m : ℕ} {lam F dF : Fin m → ℝ} (hlam : Function.Injective lam)
    (j : Fin m)
    (hunit : IsUnit (dataStiffMatrix lam F dF + lam j • dataMassMatrix lam F dF)) :
    HasDerivAt
      (fun l : ℝ ↦
        F ⬝ᵥ ((dataStiffMatrix lam F dF + l • dataMassMatrix lam F dF)⁻¹ *ᵥ F))
      (dF j) (lam j) := by
  set S := dataStiffMatrix lam F dF
  set M := dataMassMatrix lam F dF
  set l₀ := lam j
  set A₀ := S + l₀ • M
  have hA₀_symm : A₀.IsSymm := by
    change (S + l₀ • M)ᵀ = S + l₀ • M
    rw [Matrix.transpose_add, Matrix.transpose_smul,
      (dataStiffMatrix_isSymm lam F dF).eq, (dataMassMatrix_isSymm lam F dF).eq]
  have hA₀_inv_symm : (A₀⁻¹)ᵀ = A₀⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hA₀_symm.eq]
  have hcol : A₀⁻¹ *ᵥ F = Pi.single j 1 :=
    prop1_galerkin_coeff_eq hlam j hunit
  have hval : F ⬝ᵥ ((-A₀⁻¹ * M * A₀⁻¹) *ᵥ F) = dF j := by
    have h1 : (-A₀⁻¹ * M * A₀⁻¹) *ᵥ F = -(A₀⁻¹ *ᵥ (M *ᵥ (A₀⁻¹ *ᵥ F))) := by
      simp only [Matrix.neg_mul, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec]
    rw [h1, dotProduct_neg, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA₀_inv_symm,
      hcol, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      single_dotProduct, one_mul, Matrix.col_apply]
    dsimp only [M]
    rw [dataMassMatrix_apply_same, neg_neg]
  have hentry_eq :
      (fun l : ℝ ↦ F ⬝ᵥ ((S + l • M)⁻¹ *ᵥ F)) =
        fun l : ℝ ↦ ∑ a : Fin m, F a * ∑ b : Fin m, (S + l • M)⁻¹ a b * F b := by
    ext l
    simp only [dotProduct, Matrix.mulVec]
  have hsum_val :
      (∑ a : Fin m, F a * ∑ b : Fin m, (-A₀⁻¹ * M * A₀⁻¹) a b * F b) = dF j := by
    simpa only [dotProduct, Matrix.mulVec] using hval
  rw [hentry_eq, ← hsum_val]
  have h_outer_raw :
      HasDerivAt
        (∑ a ∈ Finset.univ, fun l : ℝ ↦ F a * ∑ b : Fin m, (S + l • M)⁻¹ a b * F b)
        (∑ a ∈ Finset.univ, F a * ∑ b : Fin m, (-A₀⁻¹ * M * A₀⁻¹) a b * F b) l₀ := by
    refine HasDerivAt.sum fun a _ ↦ ?_
    have h_inner_raw :
        HasDerivAt
          (∑ b ∈ Finset.univ, fun l : ℝ ↦ (S + l • M)⁻¹ a b * F b)
          (∑ b ∈ Finset.univ, (-A₀⁻¹ * M * A₀⁻¹) a b * F b) l₀ :=
      HasDerivAt.sum fun b _ ↦ (hasDerivAt_pencil_inv_apply S M hunit a b).mul_const (F b)
    have h_inner_eq :
        (∑ b ∈ Finset.univ, fun l : ℝ ↦ (S + l • M)⁻¹ a b * F b) =
          fun l : ℝ ↦ ∑ b : Fin m, (S + l • M)⁻¹ a b * F b := by
      ext l
      exact Finset.sum_apply l Finset.univ _
    have hinner :
        HasDerivAt
          (fun l : ℝ ↦ ∑ b : Fin m, (S + l • M)⁻¹ a b * F b)
          (∑ b : Fin m, (-A₀⁻¹ * M * A₀⁻¹) a b * F b) l₀ := by
      rwa [h_inner_eq] at h_inner_raw
    have h_term := hinner.const_smul (F a)
    have h_fun_eq :
        (F a • fun l : ℝ ↦ ∑ b : Fin m, (S + l • M)⁻¹ a b * F b) =
          fun l : ℝ ↦ F a * ∑ b : Fin m, (S + l • M)⁻¹ a b * F b := by
      ext l
      simp [smul_eq_mul]
    rwa [h_fun_eq] at h_term
  have h_outer_eq :
      (∑ a ∈ Finset.univ, fun l : ℝ ↦ F a * ∑ b : Fin m, (S + l • M)⁻¹ a b * F b) =
      fun l : ℝ ↦ ∑ a : Fin m, F a * ∑ b : Fin m, (S + l • M)⁻¹ a b * F b := by
    ext l
    exact Finset.sum_apply l Finset.univ _
  rwa [h_outer_eq] at h_outer_raw

/-! ### Principal symmetric positive definite square roots -/

private lemma eigenvectorUnitary_real_transpose_mul_self {l : ℕ} {tM : Matrix (Fin l) (Fin l) ℝ}
    (hM : tM.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)ᵀ *
      (hM.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ) = 1 := by
  have hunit := Unitary.coe_star_mul_self hM.eigenvectorUnitary
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hunit

private lemma eigenvectorUnitary_real_mul_transpose_self {l : ℕ} {tM : Matrix (Fin l) (Fin l) ℝ}
    (hM : tM.IsHermitian) :
    (hM.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ) *
      (hM.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)ᵀ = 1 := by
  have hunit := Unitary.coe_mul_star_self hM.eigenvectorUnitary
  simpa only [Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hunit

/-- Principal symmetric positive definite square root $M^{1/2}$ of a real symmetric positive
definite matrix $M$. -/
@[expose] noncomputable def posDefSqrt {l : ℕ} {tM : Matrix (Fin l) (Fin l) ℝ} (hM : tM.PosDef) :
    Matrix (Fin l) (Fin l) ℝ :=
  (hM.1.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ) *
    Matrix.diagonal (fun i ↦ Real.sqrt (hM.1.eigenvalues i)) *
    (hM.1.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)ᵀ

theorem posDefSqrt_def {l : ℕ} {tM : Matrix (Fin l) (Fin l) ℝ} (hM : tM.PosDef) :
    posDefSqrt hM =
      (hM.1.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ) *
        Matrix.diagonal (fun i ↦ Real.sqrt (hM.1.eigenvalues i)) *
        (hM.1.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)ᵀ := rfl

/-- Principal symmetric positive definite inverse square root $M^{-1/2}$ of a real symmetric
positive definite matrix $M$. -/
@[expose] noncomputable def posDefInvSqrt {l : ℕ} {tM : Matrix (Fin l) (Fin l) ℝ} (hM : tM.PosDef) :
    Matrix (Fin l) (Fin l) ℝ :=
  (hM.1.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ) *
    Matrix.diagonal (fun i ↦ (Real.sqrt (hM.1.eigenvalues i))⁻¹) *
    (hM.1.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)ᵀ

theorem posDefInvSqrt_def {l : ℕ} {tM : Matrix (Fin l) (Fin l) ℝ} (hM : tM.PosDef) :
    posDefInvSqrt hM =
      (hM.1.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ) *
        Matrix.diagonal (fun i ↦ (Real.sqrt (hM.1.eigenvalues i))⁻¹) *
        (hM.1.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)ᵀ := rfl

theorem posDefSqrt_isSymm {l : ℕ} {tM : Matrix (Fin l) (Fin l) ℝ} (hM : tM.PosDef) :
    (posDefSqrt hM).IsSymm := by
  rw [Matrix.IsSymm, posDefSqrt_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

theorem posDefInvSqrt_isSymm {l : ℕ} {tM : Matrix (Fin l) (Fin l) ℝ} (hM : tM.PosDef) :
    (posDefInvSqrt hM).IsSymm := by
  rw [Matrix.IsSymm, posDefInvSqrt_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]

private lemma posDef_conj_diagonal {l : ℕ} (U : Matrix (Fin l) (Fin l) ℝ)
    (hU : U * Uᵀ = 1) {d : Fin l → ℝ} (hd : ∀ i, 0 < d i) :
    (U * Matrix.diagonal d * Uᵀ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  · simp only [star_trivial]
    have hUtx : Uᵀ *ᵥ x ≠ 0 := by
      intro h0
      apply hx
      calc
        x = (U * Uᵀ) *ᵥ x := by rw [hU, Matrix.one_mulVec]
        _ = U *ᵥ (Uᵀ *ᵥ x) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have heq : x ⬝ᵥ ((U * Matrix.diagonal d * Uᵀ) *ᵥ x) =
        ∑ i : Fin l, d i * ((Uᵀ *ᵥ x) i) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose]
      simp only [dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [heq]
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd i).le (sq_nonneg _)) ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hUtx
    exact ⟨i, Finset.mem_univ i, mul_pos (hd i) (sq_pos_of_ne_zero hi)⟩

theorem posDefSqrt_posDef {l : ℕ} {tM : Matrix (Fin l) (Fin l) ℝ} (hM : tM.PosDef) :
    (posDefSqrt hM).PosDef :=
  posDef_conj_diagonal _ (eigenvectorUnitary_real_mul_transpose_self hM.1)
    fun i ↦ Real.sqrt_pos.mpr (hM.eigenvalues_pos i)

theorem posDefInvSqrt_posDef {l : ℕ} {tM : Matrix (Fin l) (Fin l) ℝ} (hM : tM.PosDef) :
    (posDefInvSqrt hM).PosDef :=
  posDef_conj_diagonal _ (eigenvectorUnitary_real_mul_transpose_self hM.1)
    fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hM.eigenvalues_pos i))

theorem posDefSqrt_mul_self {l : ℕ} {tM : Matrix (Fin l) (Fin l) ℝ} (hM : tM.PosDef) :
    posDefSqrt hM * posDefSqrt hM = tM := by
  set U := (hM.1.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)
  set D := Matrix.diagonal (fun i ↦ Real.sqrt (hM.1.eigenvalues i))
  have hUU : Uᵀ * U = 1 := eigenvectorUnitary_real_transpose_mul_self hM.1
  have hspec := hM.1.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id, Function.id_comp] at hspec
  calc
    posDefSqrt hM * posDefSqrt hM = (U * D * Uᵀ) * (U * D * Uᵀ) := rfl
    _ = U * (D * (Uᵀ * U) * D) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (D * D) * Uᵀ := by rw [hUU, Matrix.mul_one]
    _ = U * Matrix.diagonal hM.1.eigenvalues * Uᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
          exact Real.mul_self_sqrt (hM.eigenvalues_pos i).le
    _ = tM := hspec.symm

theorem posDefInvSqrt_mul_posDefSqrt {l : ℕ} {tM : Matrix (Fin l) (Fin l) ℝ} (hM : tM.PosDef) :
    posDefInvSqrt hM * posDefSqrt hM = 1 := by
  set U := (hM.1.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)
  set D₁ := Matrix.diagonal (fun i ↦ (Real.sqrt (hM.1.eigenvalues i))⁻¹)
  set D₂ := Matrix.diagonal (fun i ↦ Real.sqrt (hM.1.eigenvalues i))
  have hUUt : U * Uᵀ = 1 := eigenvectorUnitary_real_mul_transpose_self hM.1
  have hUtU : Uᵀ * U = 1 := eigenvectorUnitary_real_transpose_mul_self hM.1
  calc
    posDefInvSqrt hM * posDefSqrt hM = (U * D₁ * Uᵀ) * (U * D₂ * Uᵀ) := rfl
    _ = U * (D₁ * (Uᵀ * U) * D₂) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (D₁ * D₂) * Uᵀ := by rw [hUtU, Matrix.mul_one]
    _ = U * 1 * Uᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          have h1 : (fun i ↦ (Real.sqrt (hM.1.eigenvalues i))⁻¹ *
              Real.sqrt (hM.1.eigenvalues i)) = fun _ ↦ 1 :=
            funext fun i ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (hM.eigenvalues_pos i)).ne'
          rw [h1, Matrix.diagonal_one]
    _ = 1 := by rw [Matrix.mul_one, hUUt]

theorem posDefSqrt_mul_posDefInvSqrt {l : ℕ} {tM : Matrix (Fin l) (Fin l) ℝ} (hM : tM.PosDef) :
    posDefSqrt hM * posDefInvSqrt hM = 1 := by
  set U := (hM.1.eigenvectorUnitary : Matrix (Fin l) (Fin l) ℝ)
  set D₁ := Matrix.diagonal (fun i ↦ Real.sqrt (hM.1.eigenvalues i))
  set D₂ := Matrix.diagonal (fun i ↦ (Real.sqrt (hM.1.eigenvalues i))⁻¹)
  have hUUt : U * Uᵀ = 1 := eigenvectorUnitary_real_mul_transpose_self hM.1
  have hUtU : Uᵀ * U = 1 := eigenvectorUnitary_real_transpose_mul_self hM.1
  calc
    posDefSqrt hM * posDefInvSqrt hM = (U * D₁ * Uᵀ) * (U * D₂ * Uᵀ) := rfl
    _ = U * (D₁ * (Uᵀ * U) * D₂) * Uᵀ := by simp only [Matrix.mul_assoc]
    _ = U * (D₁ * D₂) * Uᵀ := by rw [hUtU, Matrix.mul_one]
    _ = U * 1 * Uᵀ := by
          congr 2
          rw [Matrix.diagonal_mul_diagonal]
          have h1 : (fun i ↦ Real.sqrt (hM.1.eigenvalues i) *
              (Real.sqrt (hM.1.eigenvalues i))⁻¹) = fun _ ↦ 1 :=
            funext fun i ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (hM.eigenvalues_pos i)).ne'
          rw [h1, Matrix.diagonal_one]
    _ = 1 := by rw [Matrix.mul_one, hUUt]

theorem posDefInvSqrt_mul_self {l : ℕ} {tM : Matrix (Fin l) (Fin l) ℝ} (hM : tM.PosDef) :
    posDefInvSqrt hM * posDefInvSqrt hM = tM⁻¹ := by
  have hprod : (posDefInvSqrt hM * posDefInvSqrt hM) * tM = 1 := by
    calc
      (posDefInvSqrt hM * posDefInvSqrt hM) * tM
        = (posDefInvSqrt hM * posDefInvSqrt hM) * (posDefSqrt hM * posDefSqrt hM) := by
            rw [posDefSqrt_mul_self hM]
      _ = posDefInvSqrt hM * ((posDefInvSqrt hM * posDefSqrt hM) * posDefSqrt hM) := by
            simp only [← Matrix.mul_assoc]
      _ = posDefInvSqrt hM * posDefSqrt hM := by
            simp only [posDefInvSqrt_mul_posDefSqrt hM, Matrix.one_mul]
      _ = 1 := posDefInvSqrt_mul_posDefSqrt hM
  calc
    posDefInvSqrt hM * posDefInvSqrt hM
      = ((posDefInvSqrt hM * posDefInvSqrt hM) * tM) * tM⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv tM (Ne.isUnit hM.det_pos.ne'),
            Matrix.mul_one]
    _ = tM⁻¹ := by rw [hprod, Matrix.one_mul]

theorem posDefInvSqrt_mul_self_mul {l : ℕ} {tM : Matrix (Fin l) (Fin l) ℝ} (hM : tM.PosDef) :
    posDefInvSqrt hM * tM * posDefInvSqrt hM = 1 := by
  calc
    posDefInvSqrt hM * tM * posDefInvSqrt hM
      = posDefInvSqrt hM * (posDefSqrt hM * posDefSqrt hM) * posDefInvSqrt hM := by
          rw [posDefSqrt_mul_self hM]
    _ = (posDefInvSqrt hM * posDefSqrt hM) * (posDefSqrt hM * posDefInvSqrt hM) := by
          simp only [Matrix.mul_assoc]
    _ = 1 := by
          rw [posDefInvSqrt_mul_posDefSqrt hM, posDefSqrt_mul_posDefInvSqrt hM, mul_one]

/-! ### $M$-Lanczos ROM basis and SISO Lippmann-Schwinger formulation -/

/-- $M$-orthonormality of the Lanczos columns $Q^\top M Q = I$ implies $L^2(0, L)$-orthonormality
of the transformed basis functions $(V Q)_i(x) = \sum_k Q_{ki} u_k(x)$. -/
theorem lanczos_basis_orthonormal {m : ℕ} {L : ℝ} (hL : 0 ≤ L) {u : Fin m → ℝ → ℝ}
    (hu : ∀ i, ContinuousOn (u i) (Set.Icc 0 L)) {Q : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Qᵀ * galerkinMass1D L u * Q = 1) (i j : Fin m) :
    l2Inner1D L (fun x ↦ ∑ k : Fin m, Q k i * u k x) (fun x ↦ ∑ l : Fin m, Q l j * u l x) =
      if i = j then 1 else 0 := by
  have hIcc : [[(0 : ℝ), L]] = Set.Icc 0 L := Set.uIcc_of_le hL
  have hint : ∀ k l : Fin m,
      IntervalIntegrable (fun x ↦ Q k i * (Q l j * (u k x * u l x))) MeasureTheory.volume 0 L :=
    fun k l ↦ (((hIcc ▸ hu k).mul (hIcc ▸ hu l)).const_mul (Q l j)).const_mul (Q k i)
      |>.intervalIntegrable
  have hint_k : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      IntervalIntegrable (fun x ↦ ∑ l : Fin m, Q k i * (Q l j * (u k x * u l x)))
        MeasureTheory.volume 0 L := by
    intro k _
    convert IntervalIntegrable.sum Finset.univ fun l _ ↦ hint k l
    simp
  rw [l2Inner1D_def]
  have hfun : (fun x ↦ (∑ k : Fin m, Q k i * u k x) * (∑ l : Fin m, Q l j * u l x)) =
      fun x ↦ ∑ k : Fin m, ∑ l : Fin m, Q k i * (Q l j * (u k x * u l x)) := by
    ext x
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hfun,
    intervalIntegral_finset_sum Finset.univ
      (f := fun k x ↦ ∑ l : Fin m, Q k i * (Q l j * (u k x * u l x))) hint_k]
  have hinner : ∀ k : Fin m,
      (∫ x in (0 : ℝ)..L, ∑ l : Fin m, Q k i * (Q l j * (u k x * u l x))) =
        ∑ l : Fin m, Q k i * (galerkinMass1D L u k l * Q l j) := by
    intro k
    rw [intervalIntegral_finset_sum Finset.univ
      (f := fun l x ↦ Q k i * (Q l j * (u k x * u l x))) (fun l _ ↦ hint k l)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [galerkinMass1D_apply, l2Inner1D_def, ← intervalIntegral.integral_mul_const (Q l j),
      ← intervalIntegral.integral_const_mul (Q k i)]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  simp_rw [hinner]
  have hmat : (∑ k : Fin m, ∑ l : Fin m, Q k i * (galerkinMass1D L u k l * Q l j)) =
      (Qᵀ * galerkinMass1D L u * Q) i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hmat, hQ, Matrix.one_apply]

/-- Tridiagonal similarity of the stiffness matrix under $M$-orthonormal Lanczos vectors:
if $M \succ 0$, $(M^{-1} S) Q = Q T$, and $Q^\top M Q = I$, then $Q^\top S Q = T$ and
$Q^\top (S + \lambda M) Q = T + \lambda I$. -/
theorem lanczos_tridiag_similarity {m : ℕ} {M S Q T : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosDef) (hAQ : (M⁻¹ * S) * Q = Q * T) (hQ : Qᵀ * M * Q = 1) (lam : ℝ) :
    Qᵀ * S * Q = T ∧ Qᵀ * (S + lam • M) * Q = T + lam • 1 := by
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (Ne.isUnit hM.det_pos.ne')
  have hS : Qᵀ * S * Q = T := by
    calc
      Qᵀ * S * Q = Qᵀ * ((M * M⁻¹) * S) * Q := by rw [hMM, one_mul]
      _ = (Qᵀ * M) * ((M⁻¹ * S) * Q) := by simp only [Matrix.mul_assoc]
      _ = (Qᵀ * M) * (Q * T) := by rw [hAQ]
      _ = (Qᵀ * M * Q) * T := by simp only [Matrix.mul_assoc]
      _ = T := by rw [hQ, one_mul]
  refine ⟨hS, ?_⟩
  calc
    Qᵀ * (S + lam • M) * Q = Qᵀ * S * Q + lam • (Qᵀ * M * Q) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = T + lam • 1 := by rw [hS, hQ]

/-- Positivity of the quadratic form $b^\top M^{-1} b$ for $M \succ 0$ and $b \ne 0$. -/
theorem posDef_quad_inv_pos {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosDef)
    {b : Fin m → ℝ} (hb : b ≠ 0) :
    0 < b ⬝ᵥ (M⁻¹ *ᵥ b) := by
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (Ne.isUnit hM.det_pos.ne')
  have hne : M⁻¹ *ᵥ b ≠ 0 := by
    intro hzero
    apply hb
    calc
      b = (M * M⁻¹) *ᵥ b := by rw [hMM, Matrix.one_mulVec]
      _ = M *ᵥ (M⁻¹ *ᵥ b) := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hzero, Matrix.mulVec_zero]
  have hpos := hM.re_dotProduct_pos hne
  simp only [RCLike.re_to_real, star_trivial] at hpos
  have heq : (M⁻¹ *ᵥ b) ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ b)) = b ⬝ᵥ (M⁻¹ *ᵥ b) := by
    rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec, dotProduct_comm]
  rwa [heq] at hpos

/-- Change-of-basis ROM formula for the Galerkin coefficient vector and transfer function
in the Lanczos basis (`eq:lancz`, `eq:state`):
$(S + \lambda M)^{-1} b = \sqrt{b^\top M^{-1} b}\, Q (T + \lambda I)^{-1} e_1$ and
$\hat{F}(\lambda) = (b^\top M^{-1} b)\, e_1^\top (T + \lambda I)^{-1} e_1$. -/
theorem lanczos_rom_transfer_eq {m : ℕ} [NeZero m] {M S Q T : Matrix (Fin m) (Fin m) ℝ}
    {b : Fin m → ℝ}
    (hM : M.PosDef) (hb : b ≠ 0) (hAQ : (M⁻¹ * S) * Q = Q * T) (hQ : Qᵀ * M * Q = 1)
    (hq1 : Q.col 0 = (1 / Real.sqrt (b ⬝ᵥ (M⁻¹ *ᵥ b))) • (M⁻¹ *ᵥ b))
    (lam : ℝ) (hunitS : IsUnit (S + lam • M)) (hunitT : IsUnit (T + lam • 1)) :
    (S + lam • M)⁻¹ *ᵥ b =
      Real.sqrt (b ⬝ᵥ (M⁻¹ *ᵥ b)) • (Q *ᵥ ((T + lam • 1)⁻¹ *ᵥ Pi.single 0 1)) ∧
    b ⬝ᵥ ((S + lam • M)⁻¹ *ᵥ b) =
      (b ⬝ᵥ (M⁻¹ *ᵥ b)) * ((Pi.single 0 1) ⬝ᵥ ((T + lam • 1)⁻¹ *ᵥ Pi.single 0 1)) := by
  set α := b ⬝ᵥ (M⁻¹ *ᵥ b)
  have hα_pos : 0 < α := posDef_quad_inv_pos hM hb
  have hsqrt_ne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα_pos).ne'
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (Ne.isUnit hM.det_pos.ne')
  have hcol0 : Q.col 0 = Q *ᵥ Pi.single 0 1 := by
    ext a
    simp [Matrix.col_apply, Matrix.mulVec_single]
  have hMinvb : M⁻¹ *ᵥ b = Real.sqrt α • Q.col 0 := by
    rw [hq1, smul_smul, mul_one_div_cancel hsqrt_ne, one_smul]
  have hQtb : Qᵀ *ᵥ b = Real.sqrt α • Pi.single 0 1 := by
    calc
      Qᵀ *ᵥ b = Qᵀ *ᵥ ((M * M⁻¹) *ᵥ b) := by rw [hMM, Matrix.one_mulVec]
      _ = (Qᵀ * M) *ᵥ (M⁻¹ *ᵥ b) := by
            rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = Real.sqrt α • ((Qᵀ * M) *ᵥ Q.col 0) := by rw [hMinvb, Matrix.mulVec_smul]
      _ = Real.sqrt α • ((Qᵀ * M * Q) *ᵥ Pi.single 0 1) := by
            rw [hcol0, Matrix.mulVec_mulVec]
      _ = Real.sqrt α • Pi.single 0 1 := by rw [hQ, Matrix.one_mulVec]
  have hsim := (lanczos_tridiag_similarity hM hAQ hQ lam).2
  have hQ_unit : IsUnit Q := by
    have hdet : (Qᵀ * M * Q).det = 1 := by rw [hQ, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
    have hQdet : Q.det ≠ 0 := by
      intro hzero; rw [hzero, zero_mul, zero_mul] at hdet; exact zero_ne_one hdet
    exact (Matrix.isUnit_iff_isUnit_det Q).mpr (Ne.isUnit hQdet)
  have hQt_unit : IsUnit Qᵀ := by
    rcases hQ_unit with ⟨U, hU⟩
    refine ⟨⟨Uᵀ, ↑U⁻¹ᵀ, ?_, ?_⟩, congrArg Matrix.transpose hU⟩
    · rw [← Matrix.transpose_mul]; simp
    · rw [← Matrix.transpose_mul]; simp
  rcases hunitS with ⟨US, hUS⟩
  rcases hunitT with ⟨UT, hUT⟩
  rcases hQt_unit with ⟨UQt, hUQt⟩
  have hUS_inv : (S + lam • M)⁻¹ = ↑US⁻¹ := by rw [← hUS, unit_inv_eq]
  have hUT_inv : (T + lam • 1)⁻¹ = ↑UT⁻¹ := by rw [← hUT, unit_inv_eq]
  have hUQt_inv : (Qᵀ)⁻¹ = ↑UQt⁻¹ := by rw [← hUQt, unit_inv_eq]
  have hsol : (S + lam • M) *ᵥ
      (Real.sqrt α • (Q *ᵥ ((T + lam • 1)⁻¹ *ᵥ Pi.single 0 1))) = b := by
    have hstep : Qᵀ *ᵥ ((S + lam • M) *ᵥ
        (Real.sqrt α • (Q *ᵥ ((T + lam • 1)⁻¹ *ᵥ Pi.single 0 1)))) = Qᵀ *ᵥ b := by
      rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hsim, hUT_inv, ← hUT, Matrix.mulVec_mulVec]
      ext a
      simp [Matrix.col_apply, Matrix.one_apply, Pi.single_apply, hQtb]
    calc
      (S + lam • M) *ᵥ (Real.sqrt α • (Q *ᵥ ((T + lam • 1)⁻¹ *ᵥ Pi.single 0 1)))
        = (Qᵀ)⁻¹ *ᵥ (Qᵀ *ᵥ ((S + lam • M) *ᵥ
            (Real.sqrt α • (Q *ᵥ ((T + lam • 1)⁻¹ *ᵥ Pi.single 0 1))))) := by
              rw [hUQt_inv, ← hUQt, Matrix.mulVec_mulVec]; simp
      _ = (Qᵀ)⁻¹ *ᵥ (Qᵀ *ᵥ b) := by rw [hstep]
      _ = b := by rw [hUQt_inv, ← hUQt, Matrix.mulVec_mulVec]; simp
  have hcoeff : (S + lam • M)⁻¹ *ᵥ b =
      Real.sqrt α • (Q *ᵥ ((T + lam • 1)⁻¹ *ᵥ Pi.single 0 1)) := by
    rw [← hsol, hUS_inv, ← hUS, Matrix.mulVec_mulVec]
    simp
  refine ⟨hcoeff, ?_⟩
  rw [hcoeff, dotProduct_smul, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQtb,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, Real.mul_self_sqrt hα_pos.le]

/-- Galerkin state representation in the $M$-Lanczos basis (`eq:state`):
$\hat{u}(\lambda, x) = \sqrt{b^\top M^{-1} b} \sum_{i=1}^m (Q (T + \lambda I)^{-1} e_1)_i u_i(x)$.
-/
theorem siso_lanczos_rom_state_eq {m : ℕ} [NeZero m] {M S Q T : Matrix (Fin m) (Fin m) ℝ}
    {b : Fin m → ℝ} (u : Fin m → ℝ → ℝ)
    (hM : M.PosDef) (hb : b ≠ 0) (hAQ : (M⁻¹ * S) * Q = Q * T) (hQ : Qᵀ * M * Q = 1)
    (hq1 : Q.col 0 = (1 / Real.sqrt (b ⬝ᵥ (M⁻¹ *ᵥ b))) • (M⁻¹ *ᵥ b))
    (lam : ℝ) (hunitS : IsUnit (S + lam • M)) (hunitT : IsUnit (T + lam • 1)) (x : ℝ) :
    (∑ i : Fin m, ((S + lam • M)⁻¹ *ᵥ b) i * u i x) =
      Real.sqrt (b ⬝ᵥ (M⁻¹ *ᵥ b)) *
        ∑ i : Fin m, (Q *ᵥ ((T + lam • 1)⁻¹ *ᵥ Pi.single 0 1)) i * u i x := by
  rw [(lanczos_rom_transfer_eq hM hb hAQ hQ hq1 lam hunitS hunitT).1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- Data-generated SISO internal solution (`internal1d`):
$\mathbf{u}(x; \lambda) = \sqrt{b^\top M^{-1} b}\, V_0 Q_0 (T + \lambda I)^{-1} e_1$. -/
@[expose] noncomputable def sisoDataInternalSol {m : ℕ} [NeZero m]
    (M : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (u₀ : Fin m → ℝ → ℝ) (Q₀ T : Matrix (Fin m) (Fin m) ℝ) (lam x : ℝ) : ℝ :=
  Real.sqrt (b ⬝ᵥ (M⁻¹ *ᵥ b)) *
    ∑ i : Fin m, (Q₀ *ᵥ ((T + lam • 1)⁻¹ *ᵥ Pi.single 0 1)) i * u₀ i x

theorem sisoDataInternalSol_def {m : ℕ} [NeZero m]
    (M : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (u₀ : Fin m → ℝ → ℝ) (Q₀ T : Matrix (Fin m) (Fin m) ℝ) (lam x : ℝ) :
    sisoDataInternalSol M b u₀ Q₀ T lam x =
      Real.sqrt (b ⬝ᵥ (M⁻¹ *ᵥ b)) *
        ∑ i : Fin m, (Q₀ *ᵥ ((T + lam • 1)⁻¹ *ᵥ Pi.single 0 1)) i * u₀ i x := rfl

/-- Exact consistency of `sisoDataInternalSol`: when the orthogonalized snapshot bases align
($V Q = V_0 Q_0$), the data-driven internal solution $\mathbf{u}(x; \lambda)$ coincides with the
Galerkin ROM state $\hat{u}(x; \lambda)$. -/
theorem sisoDataInternalSol_eq_galerkin_of_basis_eq {m : ℕ} [NeZero m]
    {M S Q Q₀ T : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ} {u u₀ : Fin m → ℝ → ℝ}
    (hM : M.PosDef) (hb : b ≠ 0) (hAQ : (M⁻¹ * S) * Q = Q * T) (hQ : Qᵀ * M * Q = 1)
    (hq1 : Q.col 0 = (1 / Real.sqrt (b ⬝ᵥ (M⁻¹ *ᵥ b))) • (M⁻¹ *ᵥ b))
    (hbasis : ∀ (r : Fin m) (x : ℝ), ∑ i : Fin m, Q i r * u i x = ∑ i : Fin m, Q₀ i r * u₀ i x)
    (lam : ℝ) (hunitS : IsUnit (S + lam • M)) (hunitT : IsUnit (T + lam • 1)) (x : ℝ) :
    sisoDataInternalSol M b u₀ Q₀ T lam x =
      ∑ i : Fin m, ((S + lam • M)⁻¹ *ᵥ b) i * u i x := by
  rw [siso_lanczos_rom_state_eq u hM hb hAQ hQ hq1 lam hunitS hunitT x, sisoDataInternalSol_def]
  congr 1
  set y : Fin m → ℝ := (T + lam • 1)⁻¹ *ᵥ Pi.single 0 1
  have hsum_u :
      ∑ i : Fin m, (Q *ᵥ y) i * u i x = ∑ r : Fin m, y r * ∑ i : Fin m, Q i r * u i x := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_u₀ :
      ∑ i : Fin m, (Q₀ *ᵥ y) i * u₀ i x = ∑ r : Fin m, y r * ∑ i : Fin m, Q₀ i r * u₀ i x := by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum_u, hsum_u₀]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hbasis r x]

/-- Exact SISO Lippmann-Schwinger integral equation (`eq:LipSwi`, `eq:int1d`, `eq:intd`):
$F_0(\lambda) - F_p(\lambda) = \int_0^L u^0(x; \lambda) u_p(x; \lambda) p(x)\,dx$. -/
theorem siso_lippmann_schwinger {L : ℝ} (hL : 0 ≤ L) {p g u0 up : ℝ → ℝ} {lam : ℝ}
    (hp : ContinuousOn p (Set.Icc 0 L))
    (hsol0 : IsSchrodingerSol1D L (fun _ ↦ 0) g lam u0)
    (hsolp : IsSchrodingerSol1D L p g lam up) :
    transfer1D L g u0 - transfer1D L g up = ∫ x in (0 : ℝ)..L, u0 x * up x * p x := by
  have hIcc : [[(0 : ℝ), L]] = Set.Icc 0 L := Set.uIcc_of_le hL
  have hp0 : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Icc 0 L) := continuousOn_const
  have hsym := inner_schrodingerOp1D_symm hL hp0 hsol0.1 hsolp.1
  have hu0_cont : ContinuousOn u0 [[(0 : ℝ), L]] := hIcc ▸ continuousOn_of_reg hsol0.1
  have hup_cont : ContinuousOn up [[(0 : ℝ), L]] := hIcc ▸ continuousOn_of_reg hsolp.1
  have hp_cont : ContinuousOn p [[(0 : ℝ), L]] := hIcc ▸ hp
  have h1 : l2Inner1D L u0 (schrodingerOp1D (fun _ ↦ 0) up) =
      transfer1D L g u0 - lam * l2Inner1D L u0 up - ∫ x in (0 : ℝ)..L, u0 x * up x * p x := by
    rw [l2Inner1D_def, transfer1D_def, l2Inner1D_def, l2Inner1D_def]
    have hg_cont : ContinuousOn g (Set.Icc 0 L) := by
      have hL0 : ContinuousOn (fun x ↦ schrodingerOp1D (fun _ ↦ 0) u0 x + lam * u0 x)
          (Set.Icc 0 L) :=
        (hsol0.1.2.2.1.neg.add (continuousOn_const.mul (continuousOn_of_reg hsol0.1))).add
          (continuousOn_const.mul (continuousOn_of_reg hsol0.1))
      exact hL0.congr fun x hx ↦ (hsol0.2 x hx).symm
    have h_int1 : IntervalIntegrable (fun x ↦ u0 x * g x) MeasureTheory.volume 0 L :=
      (hu0_cont.mul (hIcc ▸ hg_cont)).intervalIntegrable
    have h_int2 : IntervalIntegrable (fun x ↦ lam * (u0 x * up x)) MeasureTheory.volume 0 L :=
      ((hu0_cont.mul hup_cont).const_mul lam).intervalIntegrable
    have h_int3 : IntervalIntegrable (fun x ↦ u0 x * up x * p x) MeasureTheory.volume 0 L :=
      ((hu0_cont.mul hup_cont).mul hp_cont).intervalIntegrable
    have h_congr : ∫ x in (0 : ℝ)..L, u0 x * schrodingerOp1D (fun _ ↦ 0) up x =
        ∫ x in (0 : ℝ)..L, ((u0 x * g x - lam * (u0 x * up x)) - u0 x * up x * p x) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      have hpde := hsolp.2 x (hIcc ▸ hx)
      have hpde' : -deriv (deriv up) x = g x - p x * up x - lam * up x := by
        simp only [schrodingerOp1D_def] at hpde
        linarith
      simp only [schrodingerOp1D_def, zero_mul, add_zero]
      rw [hpde']
      ring
    rw [h_congr, intervalIntegral.integral_sub (h_int1.sub h_int2) h_int3,
      intervalIntegral.integral_sub h_int1 h_int2, intervalIntegral.integral_const_mul]
    congr 1; congr 1
    refine intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have h2 : l2Inner1D L (schrodingerOp1D (fun _ ↦ 0) u0) up =
      transfer1D L g up - lam * l2Inner1D L u0 up := by
    rw [l2Inner1D_def, transfer1D_def, l2Inner1D_def, l2Inner1D_def]
    have hg_cont : ContinuousOn g (Set.Icc 0 L) := by
      have hL0 : ContinuousOn (fun x ↦ schrodingerOp1D (fun _ ↦ 0) u0 x + lam * u0 x)
          (Set.Icc 0 L) :=
        (hsol0.1.2.2.1.neg.add (continuousOn_const.mul (continuousOn_of_reg hsol0.1))).add
          (continuousOn_const.mul (continuousOn_of_reg hsol0.1))
      exact hL0.congr fun x hx ↦ (hsol0.2 x hx).symm
    have h_int1 : IntervalIntegrable (fun x ↦ g x * up x) MeasureTheory.volume 0 L :=
      ((hIcc ▸ hg_cont).mul hup_cont).intervalIntegrable
    have h_int2 : IntervalIntegrable (fun x ↦ lam * (u0 x * up x)) MeasureTheory.volume 0 L :=
      ((hu0_cont.mul hup_cont).const_mul lam).intervalIntegrable
    have h_congr : ∫ x in (0 : ℝ)..L, schrodingerOp1D (fun _ ↦ 0) u0 x * up x =
        ∫ x in (0 : ℝ)..L, (g x * up x - lam * (u0 x * up x)) := by
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      have hpde := hsol0.2 x (hIcc ▸ hx)
      have hpde' : schrodingerOp1D (fun _ ↦ 0) u0 x = g x - lam * u0 x := by linarith
      rw [hpde']
      ring
    rw [h_congr, intervalIntegral.integral_sub h_int1 h_int2, intervalIntegral.integral_const_mul]
  linarith

/-- Differentiated SISO Lippmann-Schwinger equation (`eq:intdd`):
$\frac{d}{d\lambda}(F_0 - F_p)(\lambda_0) =
\int_0^L \frac{d}{d\lambda}\bigl(u^0(x; \lambda) u_p(x; \lambda)\bigr)\big|_{\lambda=\lambda_0}
p(x)\,dx$. -/
theorem siso_lippmann_schwinger_deriv {L : ℝ} (hL : 0 ≤ L) {p : ℝ → ℝ}
    (hp : ContinuousOn p (Set.Icc 0 L))
    {u0Fam uFam du0Fam duFam : ℝ → ℝ → ℝ} {lam₀ δ : ℝ} (hδ : 0 < δ)
    (hu0_deriv : ∀ l ∈ Metric.ball lam₀ δ, ∀ x ∈ Set.Icc (0 : ℝ) L,
      HasDerivAt (fun t ↦ u0Fam t x) (du0Fam l x) l)
    (hu_deriv : ∀ l ∈ Metric.ball lam₀ δ, ∀ x ∈ Set.Icc (0 : ℝ) L,
      HasDerivAt (fun t ↦ uFam t x) (duFam l x) l)
    (hu0_cont : ContinuousOn (Function.uncurry u0Fam)
      (Metric.closedBall lam₀ (δ / 2) ×ˢ Set.Icc 0 L))
    (hu_cont : ContinuousOn (Function.uncurry uFam)
      (Metric.closedBall lam₀ (δ / 2) ×ˢ Set.Icc 0 L))
    (hdu0_cont : ContinuousOn (Function.uncurry du0Fam)
      (Metric.closedBall lam₀ (δ / 2) ×ˢ Set.Icc 0 L))
    (hdu_cont : ContinuousOn (Function.uncurry duFam)
      (Metric.closedBall lam₀ (δ / 2) ×ˢ Set.Icc 0 L)) :
    HasDerivAt (fun l ↦ ∫ x in (0 : ℝ)..L, u0Fam l x * uFam l x * p x)
      (∫ x in (0 : ℝ)..L, (du0Fam lam₀ x * uFam lam₀ x + u0Fam lam₀ x * duFam lam₀ x) * p x)
      lam₀ := by
  have hIoc_sub : Set.Ioc (0 : ℝ) L ⊆ Set.Icc 0 L := Set.Ioc_subset_Icc_self
  have hhalf_pos : 0 < δ / 2 := half_pos hδ
  have hball_sub : Metric.ball lam₀ (δ / 2) ⊆ Metric.closedBall lam₀ (δ / 2) :=
    Metric.ball_subset_closedBall
  have hball_sub2 : Metric.closedBall lam₀ (δ / 2) ⊆ Metric.ball lam₀ δ :=
    Metric.closedBall_subset_ball (by linarith)
  set K := Metric.closedBall lam₀ (δ / 2) ×ˢ Set.Icc (0 : ℝ) L
  have hK_compact : IsCompact K := (isCompact_closedBall lam₀ (δ / 2)).prod isCompact_Icc
  let G' : ℝ → ℝ → ℝ := fun l x ↦ (du0Fam l x * uFam l x + u0Fam l x * duFam l x) * p x
  have hG'_cont : ContinuousOn (Function.uncurry G') K := by
    have hp2 : ContinuousOn (fun q : ℝ × ℝ ↦ p q.2) K :=
      hp.comp continuous_snd.continuousOn fun q hq ↦ hq.2
    exact ((hdu0_cont.mul hu_cont).add (hu0_cont.mul hdu_cont)).mul hp2
  have hbound : ∃ C : ℝ, ∀ q ∈ K, ‖Function.uncurry G' q‖ ≤ C := by
    by_cases hK_ne : K.Nonempty
    · obtain ⟨q₀, _, hmax⟩ := hK_compact.exists_isMaxOn hK_ne hG'_cont.norm
      exact ⟨‖Function.uncurry G' q₀‖, fun q hq ↦ hmax hq⟩
    · exact ⟨0, fun q hq ↦ absurd ⟨q, hq⟩ hK_ne⟩
  rcases hbound with ⟨C, hC⟩
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 L)
  have hμ_fin : MeasureTheory.IsFiniteMeasure μ := by
    rw [MeasureTheory.isFiniteMeasure_iff]
    simp [μ, Real.volume_Ioc]
  have h_dom := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (hs := Metric.ball_mem_nhds lam₀ hhalf_pos)
    (F := fun l x ↦ u0Fam l x * uFam l x * p x)
    (F' := G')
    (bound := fun _ ↦ C)
    (μ := μ)
    (x₀ := lam₀)
    (hF_meas := by
      filter_upwards [Metric.ball_mem_nhds lam₀ hhalf_pos] with l hl
      have hcont_x : ContinuousOn (fun x ↦ u0Fam l x * uFam l x * p x) (Set.Icc 0 L) := by
        have h1 : ContinuousOn (fun x ↦ u0Fam l x) (Set.Icc 0 L) :=
          hu0_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun x hx ↦ ⟨hball_sub hl, hx⟩
        have h2 : ContinuousOn (fun x ↦ uFam l x) (Set.Icc 0 L) :=
          hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun x hx ↦ ⟨hball_sub hl, hx⟩
        exact (h1.mul h2).mul hp
      exact (hcont_x.mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc)
    (hF_int := by
      have hcont_x : ContinuousOn (fun x ↦ u0Fam lam₀ x * uFam lam₀ x * p x) (Set.Icc 0 L) := by
        have h0 : lam₀ ∈ Metric.closedBall lam₀ (δ / 2) := Metric.mem_closedBall_self hhalf_pos.le
        have h1 : ContinuousOn (fun x ↦ u0Fam lam₀ x) (Set.Icc 0 L) :=
          hu0_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨h0, hx⟩
        have h2 : ContinuousOn (fun x ↦ uFam lam₀ x) (Set.Icc 0 L) :=
          hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨h0, hx⟩
        exact (h1.mul h2).mul hp
      exact (hcont_x.integrableOn_Icc.mono_set hIoc_sub))
    (hF'_meas := by
      have h0 : lam₀ ∈ Metric.closedBall lam₀ (δ / 2) := Metric.mem_closedBall_self hhalf_pos.le
      have hcont_x : ContinuousOn (G' lam₀) (Set.Icc 0 L) :=
        hG'_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun x hx ↦ ⟨h0, hx⟩
      exact (hcont_x.mono hIoc_sub).aestronglyMeasurable measurableSet_Ioc)
    (h_bound := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun x hx l hl ↦ hC (l, x) ⟨hball_sub hl, hIoc_sub hx⟩)
    (bound_integrable := MeasureTheory.integrable_const C)
    (h_diff := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
      exact Filter.Eventually.of_forall fun x hx l hl ↦ by
        have hx' := hIoc_sub hx
        have hl' := hball_sub2 (hball_sub hl)
        exact ((hu0_deriv l hl' x hx').mul (hu_deriv l hl' x hx')).mul_const (p x))
  simpa only [intervalIntegral.integral_of_le hL, μ] using h_dom.2

/-- Linearized SISO Lippmann-Schwinger-Lanczos forward operator mapping a candidate potential
perturbation $p$ to the $2m$-dimensional residual vector $\langle W, p \rangle$ (`eq:oper1d`). -/
@[expose] noncomputable def sisoLslForward {m : ℕ} (L : ℝ) (W : Fin (2 * m) → ℝ → ℝ) (p : ℝ → ℝ) :
    Fin (2 * m) → ℝ :=
  fun k ↦ l2Inner1D L (W k) p

theorem sisoLslForward_def {m : ℕ} (L : ℝ) (W : Fin (2 * m) → ℝ → ℝ) (p : ℝ → ℝ) :
    sisoLslForward L W p = fun k ↦ l2Inner1D L (W k) p := rfl

@[simp]
theorem sisoLslForward_apply {m : ℕ} (L : ℝ) (W : Fin (2 * m) → ℝ → ℝ) (p : ℝ → ℝ)
    (k : Fin (2 * m)) :
    sisoLslForward L W p k = l2Inner1D L (W k) p := rfl

/-- Additivity of `sisoLslForward` in the potential perturbation $p$. -/
theorem sisoLslForward_add {m : ℕ} {L : ℝ} (hL : 0 ≤ L) {W : Fin (2 * m) → ℝ → ℝ}
    (hW : ∀ k, ContinuousOn (W k) (Set.Icc 0 L))
    {p₁ p₂ : ℝ → ℝ} (hp₁ : ContinuousOn p₁ (Set.Icc 0 L))
    (hp₂ : ContinuousOn p₂ (Set.Icc 0 L)) :
    sisoLslForward L W (p₁ + p₂) = sisoLslForward L W p₁ + sisoLslForward L W p₂ := by
  have hIcc : [[(0 : ℝ), L]] = Set.Icc 0 L := Set.uIcc_of_le hL
  ext k
  simp only [Pi.add_apply, sisoLslForward_apply, l2Inner1D_def]
  have hfun : (fun x ↦ W k x * (p₁ x + p₂ x)) = fun x ↦ W k x * p₁ x + W k x * p₂ x := by
    ext x; ring
  rw [hfun, intervalIntegral.integral_add ((hIcc ▸ hW k).mul (hIcc ▸ hp₁)).intervalIntegrable
    ((hIcc ▸ hW k).mul (hIcc ▸ hp₂)).intervalIntegrable]

/-- Homogeneity of `sisoLslForward` in the potential perturbation $p$. -/
theorem sisoLslForward_smul {m : ℕ} (L : ℝ) (W : Fin (2 * m) → ℝ → ℝ) (c : ℝ) (p : ℝ → ℝ) :
    sisoLslForward L W (c • p) = c • sisoLslForward L W p := by
  ext k
  simp only [Pi.smul_apply, smul_eq_mul, sisoLslForward_apply, l2Inner1D_def]
  have hfun : (fun x ↦ W k x * (c * p x)) = fun x ↦ c * (W k x * p x) := by ext x; ring
  rw [hfun, intervalIntegral.integral_const_mul]

/-- Exact data reproduction by `sisoLslForward` on the first $m$ transfer-difference equations
when the approximate internal solutions match the true solutions $u_j$ (`eq:oper1d`). -/
theorem sisoLslForward_eq_transfer_diff_of_exact {m : ℕ} {L : ℝ} (hL : 0 ≤ L) {p g : ℝ → ℝ}
    (hp : ContinuousOn p (Set.Icc 0 L)) {lam : Fin m → ℝ} {u u₀ : Fin m → ℝ → ℝ}
    (hsol0 : ∀ j : Fin m, IsSchrodingerSol1D L (fun _ ↦ 0) g (lam j) (u₀ j))
    (hsolp : ∀ j : Fin m, IsSchrodingerSol1D L p g (lam j) (u j))
    {W : Fin (2 * m) → ℝ → ℝ}
    (hW : ∀ j : Fin m, W ⟨j.1, by omega⟩ = fun x ↦ u j x * u₀ j x)
    (j : Fin m) :
    sisoLslForward L W p ⟨j.1, by omega⟩ = transfer1D L g (u₀ j) - transfer1D L g (u j) := by
  rw [sisoLslForward_apply, l2Inner1D_def, siso_lippmann_schwinger hL hp (hsol0 j) (hsolp j), hW j]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  ring

end

end Papers.arxiv_2311_16367
