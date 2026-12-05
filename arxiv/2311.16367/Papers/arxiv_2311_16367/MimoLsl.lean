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
public import Mathlib.Analysis.Calculus.Deriv.Linear
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Constructions
public import Papers.arxiv_2311_16367.SisoRom
import Mathlib.Topology.Algebra.Ring.Basic

/-!
# Multidimensional MIMO Regularized Reduced-Order Lippmann-Schwinger-Lanczos Formulation

Formalizes Section 6 of Baker, Cherkaev, Druskin, Moskow, and Zaslavsky (`arXiv:2311.16367v1`)
for multiple-input multiple-output (MIMO) inverse scattering problems governed by the
$d$-dimensional Schrödinger operator $\mathcal{L} = -\Delta + pI$ on $\Omega \subset \mathbb{R}^d$
with homogeneous Neumann boundary conditions.

## Main declarations

- `Papers.arxiv_2311_16367.l2InnerND`, `Papers.arxiv_2311_16367.dirichletInnerND`,
  `Papers.arxiv_2311_16367.schrodingerBilinND`: Continuous $L^2(\Omega)$ inner product,
  Dirichlet gradient form $\int_\Omega \nabla u \cdot \nabla v\,dx$, and Schrödinger bilinear
  form $\langle \nabla u, \nabla v \rangle_\Omega + \langle p u, v \rangle_\Omega$.
- `Papers.arxiv_2311_16367.IsMimoSchrodingerSol`: Weak Neumann solution predicate for
  $(-\Delta + p + \lambda) u = g$ in $\Omega$ with $\partial_\nu u|_{\partial \Omega} = 0$.
- `Papers.arxiv_2311_16367.mimoTransfer`, `Papers.arxiv_2311_16367.mimoTransfer_isSymm`:
  $K \times K$ MIMO transfer matrix $F(\lambda) = \langle G, U(\lambda) \rangle_\Omega$ and its
  reciprocity symmetry.
- `Papers.arxiv_2311_16367.mimoBlockMass`, `Papers.arxiv_2311_16367.mimoBlockStiff`,
  `Papers.arxiv_2311_16367.mimoBlockRhs`: $mK \times mK$ Galerkin block mass and stiffness
  matrices and $mK \times K$ block right-hand side matrix indexed by `Fin m × Fin K`.
- `Papers.arxiv_2311_16367.mimo_mass_eq_divided_diff`,
  `Papers.arxiv_2311_16367.mimo_stiff_eq_divided_diff`,
  `Papers.arxiv_2311_16367.mimo_mass_diag_eq_neg_deriv`,
  `Papers.arxiv_2311_16367.mimo_stiff_diag_eq_deriv_mul`: Block data-driven formulas expressing
  $M$ and $S$ via matrix divided differences and frequency derivatives $F'(\lambda_j)$.
- `Papers.arxiv_2311_16367.prop1_mimo_galerkin_coeff_eq`,
  `Papers.arxiv_2311_16367.prop1_mimo_galerkin_state_eq`,
  `Papers.arxiv_2311_16367.prop1_mimo_transfer_eq`,
  `Papers.arxiv_2311_16367.prop1_mimo_deriv_transfer_eq`: MIMO Proposition 1 establishing exact
  block coefficient, state, transfer-matrix, and derivative interpolation at $\lambda_j$.
- `Papers.arxiv_2311_16367.polarInitBlock`,
  `Papers.arxiv_2311_16367.polarInitBlock_orthonormal`,
  `Papers.arxiv_2311_16367.blockLanczos_rom_transfer_eq`: Polar-decomposition initial Lanczos
  block $q_1 = \tilde{M}^{-1}\tilde{B}(\tilde{B}^\top \tilde{M}^{-1}\tilde{B})^{-1/2}$, its exact
  $\tilde{M}$-orthonormality $q_1^\top \tilde{M} q_1 = I_K$, and the block-Lanczos transfer
  identity.
- `Papers.arxiv_2311_16367.mimoDataInternalSnapshots`,
  `Papers.arxiv_2311_16367.mimo_lippmann_schwinger`,
  `Papers.arxiv_2311_16367.mimoLslForward`: Data-generated internal snapshot reconstruction
  $\mathbf{U} = V_0 Z Q_0 Q^{-1} Z^\top$, exact MIMO Lippmann-Schwinger integral equation, and
  linearized MIMO LSL forward operator.

## Source correspondence

- `version-1.0.tex`, Section 6 (`\label{MIMO-LSL}`, lines 491–577): Equations `(25)`–`(32)`
  (`d-Schrod`, `eq:ROMMIMO`, `blockSM`, `eq:ROMtMIMO`, `eq:MSbtMIMO`, `eq:snapsB`,
  `eq:mimodatainternal`, `eq:intMIMO`, `eq:intdMIMO2`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2311_16367

open scoped Matrix

public section

/-! ### 1. Multidimensional Schrödinger Operator and MIMO Transfer Matrix -/

/-- Continuous $L^2(\Omega)$ inner product $\langle u, v \rangle_\Omega = \int_\Omega u(x) v(x)\,dx$
on $\Omega \subset \mathbb{R}^d$. -/
@[expose] noncomputable def l2InnerND {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, u x * v x

theorem l2InnerND_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    l2InnerND Ω u v = ∫ x in Ω, u x * v x := rfl

theorem l2InnerND_symm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    l2InnerND Ω u v = l2InnerND Ω v u := by
  simp only [l2InnerND_def, mul_comm]

theorem l2InnerND_self_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ l2InnerND Ω u u := by
  rw [l2InnerND_def]
  exact MeasureTheory.setIntegral_nonneg_of_ae
    (Filter.Eventually.of_forall fun _ ↦ mul_self_nonneg _)

/-- Dirichlet gradient form $\int_\Omega \sum_{k=1}^d \partial_k u(x) \partial_k v(x)\,dx$. -/
@[expose] noncomputable def dirichletInnerND {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, ∑ k : Fin d,
    fderiv ℝ u x (EuclideanSpace.single k 1) * fderiv ℝ v x (EuclideanSpace.single k 1)

theorem dirichletInnerND_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    dirichletInnerND Ω u v =
      ∫ x in Ω, ∑ k : Fin d,
        fderiv ℝ u x (EuclideanSpace.single k 1) * fderiv ℝ v x (EuclideanSpace.single k 1) := rfl

theorem dirichletInnerND_symm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    dirichletInnerND Ω u v = dirichletInnerND Ω v u := by
  simp only [dirichletInnerND_def, mul_comm]

theorem dirichletInnerND_self_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ dirichletInnerND Ω u u := by
  rw [dirichletInnerND_def]
  refine MeasureTheory.setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Symmetric Schrödinger quadratic/bilinear form
$\mathcal{E}_p(u, v) = \langle \nabla u, \nabla v \rangle_\Omega + \langle p u, v \rangle_\Omega$
associated with $\mathcal{L} = -\Delta + p I$ under homogeneous Neumann boundary conditions. -/
@[expose] noncomputable def schrodingerBilinND {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (p u v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  dirichletInnerND Ω u v + l2InnerND Ω (fun x ↦ p x * u x) v

theorem schrodingerBilinND_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (p u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    schrodingerBilinND Ω p u v = dirichletInnerND Ω u v + l2InnerND Ω (fun x ↦ p x * u x) v := rfl

theorem schrodingerBilinND_symm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (p u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    schrodingerBilinND Ω p u v = schrodingerBilinND Ω p v u := by
  simp only [schrodingerBilinND_def, dirichletInnerND_symm, l2InnerND_def]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- Weak variational Neumann solution predicate for the multidimensional frequency-domain
Schrödinger problem $(-\Delta + p + \lambda) u = g$ in $\Omega$ with
$\partial_\nu u|_{\partial \Omega} = 0$ (`eq:d-Schrod`). -/
def IsMimoSchrodingerSol {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (p g : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  MeasureTheory.IntegrableOn u Ω ∧
  MeasureTheory.IntegrableOn (fderiv ℝ u) Ω ∧
  MeasureTheory.IntegrableOn (fun x ↦ p x * u x) Ω ∧
  ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
    (MeasureTheory.IntegrableOn v Ω ∧
      MeasureTheory.IntegrableOn (fderiv ℝ v) Ω ∧
      MeasureTheory.IntegrableOn (fun x ↦ p x * (v x * u x)) Ω) →
    schrodingerBilinND Ω p v u + lam * l2InnerND Ω v u = l2InnerND Ω v g

theorem isMimoSchrodingerSol_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (p g : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMimoSchrodingerSol Ω p g lam u ↔
      MeasureTheory.IntegrableOn u Ω ∧
      MeasureTheory.IntegrableOn (fderiv ℝ u) Ω ∧
      MeasureTheory.IntegrableOn (fun x ↦ p x * u x) Ω ∧
      ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
        (MeasureTheory.IntegrableOn v Ω ∧
          MeasureTheory.IntegrableOn (fderiv ℝ v) Ω ∧
          MeasureTheory.IntegrableOn (fun x ↦ p x * (v x * u x)) Ω) →
        schrodingerBilinND Ω p v u + lam * l2InnerND Ω v u = l2InnerND Ω v g := Iff.rfl

/-- $K \times K$ MIMO transfer matrix
$F(\lambda)_{rs} = \langle g^{(r)}, u^{(s)}(\lambda) \rangle_\Omega$ for source family
$g = [g^{(1)}, \dots, g^{(K)}]$ and solution family $u = [u^{(1)}, \dots, u^{(K)}]$. -/
@[expose] noncomputable def mimoTransfer {d K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun r s ↦ l2InnerND Ω (g r) (u s)

theorem mimoTransfer_def {d K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    mimoTransfer Ω g u = Matrix.of fun r s ↦ l2InnerND Ω (g r) (u s) := rfl

@[simp]
theorem mimoTransfer_apply {d K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (r s : Fin K) :
    mimoTransfer Ω g u r s = l2InnerND Ω (g r) (u s) := rfl

/-- Reciprocity symmetry of the MIMO transfer matrix $F(\lambda) \in \mathbb{R}^{K \times K}$ when
each $u^{(r)}$ solves $(-\Delta + p + \lambda) u^{(r)} = g^{(r)}$ with homogeneous Neumann
boundary conditions. -/
theorem mimoTransfer_isSymm {d K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {g u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : ℝ} (hsol : ∀ r, IsMimoSchrodingerSol Ω p (g r) lam (u r))
    (hint : ∀ r s, MeasureTheory.IntegrableOn (fun x ↦ p x * (u r x * u s x)) Ω) :
    (mimoTransfer Ω g u).IsSymm := by
  ext r s
  simp only [Matrix.transpose_apply, mimoTransfer_apply]
  have h1 := (hsol r).2.2.2 (u s) ⟨(hsol s).1, (hsol s).2.1, hint s r⟩
  have h2 := (hsol s).2.2.2 (u r) ⟨(hsol r).1, (hsol r).2.1, hint r s⟩
  rw [l2InnerND_symm Ω (g s) (u r), l2InnerND_symm Ω (g r) (u s), ← h1, ← h2,
    schrodingerBilinND_symm Ω p (u s) (u r), l2InnerND_symm Ω (u s) (u r)]

/-! ### 2. Block Galerkin ROM, Data-Driven Block Matrices, and MIMO Proposition 1 -/

/-- Block Galerkin mass matrix $M_{(i,r),(j,s)} = \langle U_i^{(r)}, U_j^{(s)} \rangle_\Omega$
(`blockSM`) indexed by `Fin m × Fin K`. -/
@[expose] noncomputable def mimoBlockMass {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (Fin m × Fin K) (Fin m × Fin K) ℝ :=
  Matrix.of fun a b ↦ l2InnerND Ω (u a.1 a.2) (u b.1 b.2)

theorem mimoBlockMass_def {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    mimoBlockMass Ω u = Matrix.of fun a b ↦ l2InnerND Ω (u a.1 a.2) (u b.1 b.2) := rfl

@[simp]
theorem mimoBlockMass_apply {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (a b : Fin m × Fin K) :
    mimoBlockMass Ω u a b = l2InnerND Ω (u a.1 a.2) (u b.1 b.2) := rfl

/-- Block Galerkin stiffness matrix
$S_{(i,r),(j,s)} = \langle \nabla U_i^{(r)}, \nabla U_j^{(s)} \rangle_\Omega +
\langle p U_i^{(r)}, U_j^{(s)} \rangle_\Omega$ (`blockSM`) indexed by `Fin m × Fin K`. -/
@[expose] noncomputable def mimoBlockStiff {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (Fin m × Fin K) (Fin m × Fin K) ℝ :=
  Matrix.of fun a b ↦ schrodingerBilinND Ω p (u a.1 a.2) (u b.1 b.2)

theorem mimoBlockStiff_def {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    mimoBlockStiff Ω p u =
      Matrix.of fun a b ↦ schrodingerBilinND Ω p (u a.1 a.2) (u b.1 b.2) := rfl

@[simp]
theorem mimoBlockStiff_apply {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (a b : Fin m × Fin K) :
    mimoBlockStiff Ω p u a b = schrodingerBilinND Ω p (u a.1 a.2) (u b.1 b.2) := rfl

/-- Block Galerkin right-hand side matrix $B_{(i,r),s} = \langle U_i^{(r)}, g^{(s)} \rangle_\Omega$
of size $mK \times K$. -/
@[expose] noncomputable def mimoBlockRhs {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (Fin m × Fin K) (Fin K) ℝ :=
  Matrix.of fun a s ↦ l2InnerND Ω (u a.1 a.2) (g s)

theorem mimoBlockRhs_def {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    mimoBlockRhs Ω g u = Matrix.of fun a s ↦ l2InnerND Ω (u a.1 a.2) (g s) := rfl

@[simp]
theorem mimoBlockRhs_apply {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (g : Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (a : Fin m × Fin K) (s : Fin K) :
    mimoBlockRhs Ω g u a s = l2InnerND Ω (u a.1 a.2) (g s) := rfl

theorem mimoBlockMass_isSymm {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    (mimoBlockMass Ω u).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, mimoBlockMass_apply, l2InnerND_symm]

private lemma integrable_finset_sum_local {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [h1]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_local {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [h1, MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_local s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Positive semidefiniteness of the block Galerkin mass matrix
$M \in \mathbb{R}^{mK \times mK}$. -/
theorem mimoBlockMass_posSemidef {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hint : ∀ a b : Fin m × Fin K,
      MeasureTheory.IntegrableOn (fun x ↦ u a.1 a.2 x * u b.1 b.2 x) Ω) :
    (mimoBlockMass Ω u).PosSemidef := by
  refine ⟨mimoBlockMass_isSymm Ω u, fun w ↦ ?_⟩
  simp only [star_trivial, mimoBlockMass_apply, l2InnerND_def]
  have hw :
      (w.sum fun a wa ↦ w.sum fun b wb ↦
        (wa * ∫ x in Ω, u a.1 a.2 x * u b.1 b.2 x) * wb) =
      ∑ a : Fin m × Fin K, ∑ b : Fin m × Fin K,
        w a * (∫ x in Ω, u a.1 a.2 x * u b.1 b.2 x) * w b := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
  have hint' : ∀ a b : Fin m × Fin K,
      MeasureTheory.Integrable (fun x ↦ w a * (w b * (u a.1 a.2 x * u b.1 b.2 x)))
        (MeasureTheory.volume.restrict Ω) :=
    fun a b ↦ ((hint a b).const_mul (w b)).const_mul (w a)
  have hsum :
      ∑ a : Fin m × Fin K, ∑ b : Fin m × Fin K,
        w a * (∫ x in Ω, u a.1 a.2 x * u b.1 b.2 x) * w b =
        ∫ x in Ω, (∑ a : Fin m × Fin K, w a * u a.1 a.2 x) *
          (∑ b : Fin m × Fin K, w b * u b.1 b.2 x) := by
    have hinner : ∀ a : Fin m × Fin K,
        ∑ b : Fin m × Fin K, w a * (∫ x in Ω, u a.1 a.2 x * u b.1 b.2 x) * w b =
          ∫ x in Ω, ∑ b : Fin m × Fin K, w a * (w b * (u a.1 a.2 x * u b.1 b.2 x)) := by
      intro a
      rw [integral_finset_sum_local _ fun b _ ↦ hint' a b]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_mul_const]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    simp_rw [hinner]
    rw [← integral_finset_sum_local _ fun a _ ↦
      integrable_finset_sum_local _ fun b _ ↦ hint' a b]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ ?_)
    dsimp only
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hw, hsum]
  exact MeasureTheory.setIntegral_nonneg_of_ae
    (Filter.Eventually.of_forall fun _ ↦ mul_self_nonneg _)

theorem mimoBlockStiff_isSymm {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    (mimoBlockStiff Ω p u).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, mimoBlockStiff_apply, schrodingerBilinND_symm]

/-- Each $K \times K$ block row $B_{(i,\cdot),\cdot}$ of the block right-hand side equals the
symmetric transfer matrix $F(\lambda_i)$. -/
theorem mimoBlockRhs_eq_transfer {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {g : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : Fin m → ℝ} {u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : ∀ i r, IsMimoSchrodingerSol Ω p (g r) (lam i) (u i r))
    (hint : ∀ i r s, MeasureTheory.IntegrableOn (fun x ↦ p x * (u i r x * u i s x)) Ω)
    (i : Fin m) (r s : Fin K) :
    mimoBlockRhs Ω g u (i, r) s = mimoTransfer Ω g (u i) r s := by
  have hsym := mimoTransfer_isSymm Ω (hsol i) (hint i)
  have hsr : mimoTransfer Ω g (u i) s r = mimoTransfer Ω g (u i) r s := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hsym.eq r) s
  rw [mimoBlockRhs_apply, l2InnerND_symm, ← mimoTransfer_apply, hsr]

/-- First block bilinear pencil relation:
$S_{(i,r),(j,s)} + \lambda_j M_{(i,r),(j,s)} = F(\lambda_i)_{rs}$. -/
theorem mimo_stiff_add_mul_mass_left {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {g : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : Fin m → ℝ} {u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : ∀ i r, IsMimoSchrodingerSol Ω p (g r) (lam i) (u i r))
    (hint : ∀ i j r s, MeasureTheory.IntegrableOn (fun x ↦ p x * (u i r x * u j s x)) Ω)
    (i j : Fin m) (r s : Fin K) :
    mimoBlockStiff Ω p u (i, r) (j, s) + lam j * mimoBlockMass Ω u (i, r) (j, s) =
      mimoTransfer Ω g (u i) r s := by
  rw [mimoBlockStiff_apply, mimoBlockMass_apply,
    (hsol j s).2.2.2 (u i r) ⟨(hsol i r).1, (hsol i r).2.1, hint i j r s⟩]
  change mimoBlockRhs Ω g u (i, r) s = mimoTransfer Ω g (u i) r s
  exact mimoBlockRhs_eq_transfer Ω hsol (fun k a b ↦ hint k k a b) i r s

/-- Second block bilinear pencil relation:
$S_{(i,r),(j,s)} + \lambda_i M_{(i,r),(j,s)} = F(\lambda_j)_{rs}$. -/
theorem mimo_stiff_add_mul_mass_right {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {g : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : Fin m → ℝ} {u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : ∀ i r, IsMimoSchrodingerSol Ω p (g r) (lam i) (u i r))
    (hint : ∀ i j r s, MeasureTheory.IntegrableOn (fun x ↦ p x * (u i r x * u j s x)) Ω)
    (i j : Fin m) (r s : Fin K) :
    mimoBlockStiff Ω p u (i, r) (j, s) + lam i * mimoBlockMass Ω u (i, r) (j, s) =
      mimoTransfer Ω g (u j) r s := by
  have hsym := mimoTransfer_isSymm Ω (hsol j) (fun a b ↦ hint j j a b)
  have hsr : mimoTransfer Ω g (u j) s r = mimoTransfer Ω g (u j) r s := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hsym.eq r) s
  rw [mimoBlockStiff_apply, schrodingerBilinND_symm, ← mimoBlockStiff_apply,
    mimoBlockMass_apply, l2InnerND_symm, ← mimoBlockMass_apply, ← hsr]
  exact mimo_stiff_add_mul_mass_left Ω hsol hint j i s r

/-- Off-diagonal block data-driven mass formula (`blockSM`): for $\lambda_i \ne \lambda_j$,
$M_{ij} = \frac{F(\lambda_i) - F(\lambda_j)}{\lambda_j - \lambda_i}$. -/
theorem mimo_mass_eq_divided_diff {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {g : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : Fin m → ℝ} {u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : ∀ i r, IsMimoSchrodingerSol Ω p (g r) (lam i) (u i r))
    (hint : ∀ i j r s, MeasureTheory.IntegrableOn (fun x ↦ p x * (u i r x * u j s x)) Ω)
    {i j : Fin m} (hij : lam i ≠ lam j) (r s : Fin K) :
    mimoBlockMass Ω u (i, r) (j, s) =
      (mimoTransfer Ω g (u i) r s - mimoTransfer Ω g (u j) r s) / (lam j - lam i) := by
  have h1 := mimo_stiff_add_mul_mass_left Ω hsol hint i j r s
  have h2 := mimo_stiff_add_mul_mass_right Ω hsol hint i j r s
  have hne : lam j - lam i ≠ 0 := sub_ne_zero.mpr hij.symm
  rw [eq_div_iff hne]
  linear_combination h1 - h2

/-- Off-diagonal block data-driven stiffness formula (`blockSM`): for $\lambda_i \ne \lambda_j$,
$S_{ij} = \frac{F(\lambda_j)\lambda_j - F(\lambda_i)\lambda_i}{\lambda_j - \lambda_i}$. -/
theorem mimo_stiff_eq_divided_diff {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {g : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : Fin m → ℝ} {u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : ∀ i r, IsMimoSchrodingerSol Ω p (g r) (lam i) (u i r))
    (hint : ∀ i j r s, MeasureTheory.IntegrableOn (fun x ↦ p x * (u i r x * u j s x)) Ω)
    {i j : Fin m} (hij : lam i ≠ lam j) (r s : Fin K) :
    mimoBlockStiff Ω p u (i, r) (j, s) =
      (mimoTransfer Ω g (u j) r s * lam j - mimoTransfer Ω g (u i) r s * lam i) /
        (lam j - lam i) := by
  have h1 := mimo_stiff_add_mul_mass_left Ω hsol hint i j r s
  have h2 := mimo_stiff_add_mul_mass_right Ω hsol hint i j r s
  have hne : lam j - lam i ≠ 0 := sub_ne_zero.mpr hij.symm
  rw [eq_div_iff hne]
  linear_combination lam j * h2 - lam i * h1

/-- Diagonal block data-driven mass formula (`blockSM`): under resolvent differentiation
$(-\Delta + p + \lambda_0)\partial_\lambda u^{(s)} = -u^{(s)}$ with homogeneous Neumann boundary
conditions and $F'(\lambda_0)_{rs} = \langle g^{(r)}, \partial_\lambda u^{(s)} \rangle_\Omega$,
we have $M_{ii} = -F'(\lambda_i)$. -/
theorem mimo_mass_diag_eq_neg_deriv {d K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {g u du : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam₀ : ℝ} {dF : Matrix (Fin K) (Fin K) ℝ}
    (hsol : ∀ r, IsMimoSchrodingerSol Ω p (g r) lam₀ (u r))
    (hdu_reg : ∀ s, MeasureTheory.IntegrableOn (du s) Ω ∧
      MeasureTheory.IntegrableOn (fderiv ℝ (du s)) Ω)
    (hdu_pde : ∀ s v,
      (MeasureTheory.IntegrableOn v Ω ∧
        MeasureTheory.IntegrableOn (fderiv ℝ v) Ω ∧
        MeasureTheory.IntegrableOn (fun x ↦ p x * (v x * du s x)) Ω) →
      schrodingerBilinND Ω p v (du s) + lam₀ * l2InnerND Ω v (du s) = -l2InnerND Ω v (u s))
    (hint_du : ∀ r s, MeasureTheory.IntegrableOn (fun x ↦ p x * (u r x * du s x)) Ω)
    (hdF : ∀ r s, dF r s = l2InnerND Ω (g r) (du s))
    (r s : Fin K) :
    l2InnerND Ω (u r) (u s) = -dF r s := by
  have h1 := (hsol r).2.2.2 (du s) ⟨(hdu_reg s).1, (hdu_reg s).2, by
    simpa only [mul_comm (du s _) (u r _)] using hint_du r s⟩
  have h2 := hdu_pde s (u r) ⟨(hsol r).1, (hsol r).2.1, hint_du r s⟩
  rw [hdF r s, l2InnerND_symm Ω (g r) (du s), ← h1,
    schrodingerBilinND_symm Ω p (du s) (u r), l2InnerND_symm Ω (du s) (u r)]
  linarith

/-- Diagonal block data-driven stiffness formula (`blockSM`): under the same resolvent
differentiation hypotheses, $S_{ii} = F(\lambda_i) + \lambda_i F'(\lambda_i)$. -/
theorem mimo_stiff_diag_eq_deriv_mul {d K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {g u du : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam₀ : ℝ} {dF : Matrix (Fin K) (Fin K) ℝ}
    (hsol : ∀ r, IsMimoSchrodingerSol Ω p (g r) lam₀ (u r))
    (hdu_reg : ∀ s, MeasureTheory.IntegrableOn (du s) Ω ∧
      MeasureTheory.IntegrableOn (fderiv ℝ (du s)) Ω)
    (hdu_pde : ∀ s v,
      (MeasureTheory.IntegrableOn v Ω ∧
        MeasureTheory.IntegrableOn (fderiv ℝ v) Ω ∧
        MeasureTheory.IntegrableOn (fun x ↦ p x * (v x * du s x)) Ω) →
      schrodingerBilinND Ω p v (du s) + lam₀ * l2InnerND Ω v (du s) = -l2InnerND Ω v (u s))
    (hint_u : ∀ r s, MeasureTheory.IntegrableOn (fun x ↦ p x * (u r x * u s x)) Ω)
    (hint_du : ∀ r s, MeasureTheory.IntegrableOn (fun x ↦ p x * (u r x * du s x)) Ω)
    (hdF : ∀ r s, dF r s = l2InnerND Ω (g r) (du s))
    (r s : Fin K) :
    schrodingerBilinND Ω p (u r) (u s) = mimoTransfer Ω g u r s + lam₀ * dF r s := by
  have hm := mimo_mass_diag_eq_neg_deriv Ω hsol hdu_reg hdu_pde hint_du hdF r s
  have hpde := mimo_stiff_add_mul_mass_left Ω (lam := fun _ : Fin 1 ↦ lam₀)
    (u := fun _ : Fin 1 ↦ u) (fun _ ↦ hsol) (fun _ _ a b ↦ hint_u a b) 0 0 r s
  simp only [mimoBlockStiff_apply, mimoBlockMass_apply] at hpde
  rw [hm] at hpde
  linarith

/-- Data-driven block mass matrix $M \in \mathbb{R}^{mK \times mK}$ constructed directly from
$K \times K$ transfer samples $F(\lambda_i)$ and derivatives $F'(\lambda_i)$. -/
noncomputable def mimoDataMassMatrix {m K : ℕ} (lam : Fin m → ℝ)
    (F dF : Fin m → Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin m × Fin K) (Fin m × Fin K) ℝ :=
  Matrix.of fun a b ↦
    if a.1 = b.1 then -dF a.1 a.2 b.2 else (F a.1 a.2 b.2 - F b.1 a.2 b.2) / (lam b.1 - lam a.1)

theorem mimoDataMassMatrix_apply_same {m K : ℕ} (lam : Fin m → ℝ)
    (F dF : Fin m → Matrix (Fin K) (Fin K) ℝ) (i : Fin m) (r s : Fin K) :
    mimoDataMassMatrix lam F dF (i, r) (i, s) = -dF i r s := by
  simp [mimoDataMassMatrix]

theorem mimoDataMassMatrix_apply_of_ne {m K : ℕ} (lam : Fin m → ℝ)
    (F dF : Fin m → Matrix (Fin K) (Fin K) ℝ) {i j : Fin m} (hij : i ≠ j) (r s : Fin K) :
    mimoDataMassMatrix lam F dF (i, r) (j, s) = (F i r s - F j r s) / (lam j - lam i) := by
  simp [mimoDataMassMatrix, hij]

/-- Data-driven block stiffness matrix $S \in \mathbb{R}^{mK \times mK}$ constructed directly from
$K \times K$ transfer samples $F(\lambda_i)$ and derivatives $F'(\lambda_i)$. -/
noncomputable def mimoDataStiffMatrix {m K : ℕ} (lam : Fin m → ℝ)
    (F dF : Fin m → Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin m × Fin K) (Fin m × Fin K) ℝ :=
  Matrix.of fun a b ↦
    if a.1 = b.1 then F a.1 a.2 b.2 + lam a.1 * dF a.1 a.2 b.2
    else (F b.1 a.2 b.2 * lam b.1 - F a.1 a.2 b.2 * lam a.1) / (lam b.1 - lam a.1)

theorem mimoDataStiffMatrix_apply_same {m K : ℕ} (lam : Fin m → ℝ)
    (F dF : Fin m → Matrix (Fin K) (Fin K) ℝ) (i : Fin m) (r s : Fin K) :
    mimoDataStiffMatrix lam F dF (i, r) (i, s) = F i r s + lam i * dF i r s := by
  simp [mimoDataStiffMatrix]

theorem mimoDataStiffMatrix_apply_of_ne {m K : ℕ} (lam : Fin m → ℝ)
    (F dF : Fin m → Matrix (Fin K) (Fin K) ℝ) {i j : Fin m} (hij : i ≠ j) (r s : Fin K) :
    mimoDataStiffMatrix lam F dF (i, r) (j, s) =
      (F j r s * lam j - F i r s * lam i) / (lam j - lam i) := by
  simp [mimoDataStiffMatrix, hij]

/-- Data-driven block right-hand side matrix $B \in \mathbb{R}^{mK \times K}$ stacking the $m$
sample matrices $F(\lambda_1), \dots, F(\lambda_m)$. -/
@[expose] def mimoDataRhsMatrix {m K : ℕ} (F : Fin m → Matrix (Fin K) (Fin K) ℝ) :
    Matrix (Fin m × Fin K) (Fin K) ℝ :=
  Matrix.of fun a s ↦ F a.1 a.2 s

theorem mimoDataRhsMatrix_def {m K : ℕ} (F : Fin m → Matrix (Fin K) (Fin K) ℝ) :
    mimoDataRhsMatrix F = Matrix.of fun a s ↦ F a.1 a.2 s := rfl

@[simp]
theorem mimoDataRhsMatrix_apply {m K : ℕ} (F : Fin m → Matrix (Fin K) (Fin K) ℝ)
    (a : Fin m × Fin K) (s : Fin K) :
    mimoDataRhsMatrix F a s = F a.1 a.2 s := rfl

theorem mimoDataMassMatrix_isSymm {m K : ℕ} (lam : Fin m → ℝ)
    {F dF : Fin m → Matrix (Fin K) (Fin K) ℝ}
    (hF : ∀ i, (F i).IsSymm) (hdF : ∀ i, (dF i).IsSymm) :
    (mimoDataMassMatrix lam F dF).IsSymm := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij
    rw [mimoDataMassMatrix_apply_same, mimoDataMassMatrix_apply_same]
    have h := congrFun (congrFun (hdF i).eq r) s
    simpa only [Matrix.transpose_apply, neg_inj] using h
  · rw [mimoDataMassMatrix_apply_of_ne lam F dF hij,
      mimoDataMassMatrix_apply_of_ne lam F dF (Ne.symm hij)]
    have hFr : F j s r = F j r s := by
      simpa only [Matrix.transpose_apply] using congrFun (congrFun (hF j).eq r) s
    have hFs : F i s r = F i r s := by
      simpa only [Matrix.transpose_apply] using congrFun (congrFun (hF i).eq r) s
    rw [hFr, hFs]
    have h1 : lam i - lam j = -(lam j - lam i) := by ring
    have h2 : F j r s - F i r s = -(F i r s - F j r s) := by ring
    rw [h1, h2, neg_div_neg_eq]

theorem mimoDataStiffMatrix_isSymm {m K : ℕ} (lam : Fin m → ℝ)
    {F dF : Fin m → Matrix (Fin K) (Fin K) ℝ}
    (hF : ∀ i, (F i).IsSymm) (hdF : ∀ i, (dF i).IsSymm) :
    (mimoDataStiffMatrix lam F dF).IsSymm := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij
    rw [mimoDataStiffMatrix_apply_same, mimoDataStiffMatrix_apply_same]
    have h1 : F i s r = F i r s := by
      simpa only [Matrix.transpose_apply] using congrFun (congrFun (hF i).eq r) s
    have h2 : dF i s r = dF i r s := by
      simpa only [Matrix.transpose_apply] using congrFun (congrFun (hdF i).eq r) s
    rw [h1, h2]
  · rw [mimoDataStiffMatrix_apply_of_ne lam F dF hij,
      mimoDataStiffMatrix_apply_of_ne lam F dF (Ne.symm hij)]
    have hFr : F j s r = F j r s := by
      simpa only [Matrix.transpose_apply] using congrFun (congrFun (hF j).eq r) s
    have hFs : F i s r = F i r s := by
      simpa only [Matrix.transpose_apply] using congrFun (congrFun (hF i).eq r) s
    rw [hFr, hFs]
    have h1 : lam i - lam j = -(lam j - lam i) := by ring
    have h2 : F i r s * lam i - F j r s * lam j = -(F j r s * lam j - F i r s * lam i) := by ring
    rw [h1, h2, neg_div_neg_eq]

/-- $j$-th block unit column $E_j \in \mathbb{R}^{mK \times K}$ with
$(E_j)_{(i,r),s} = \delta_{ij}\delta_{rs}$. -/
@[expose] def mimoBlockCol (m K : ℕ) (j : Fin m) : Matrix (Fin m × Fin K) (Fin K) ℝ :=
  Matrix.of fun a s ↦ if a.1 = j ∧ a.2 = s then 1 else 0

theorem mimoBlockCol_def (m K : ℕ) (j : Fin m) :
    mimoBlockCol m K j = Matrix.of fun a s ↦ if a.1 = j ∧ a.2 = s then 1 else 0 := rfl

@[simp]
theorem mimoBlockCol_apply (m K : ℕ) (j : Fin m) (a : Fin m × Fin K) (s : Fin K) :
    mimoBlockCol m K j a s = if a.1 = j ∧ a.2 = s then 1 else 0 := rfl

private lemma unit_inv_eq {n : Type*} [Fintype n] [DecidableEq n] (U : (Matrix n n ℝ)ˣ) :
    (U : Matrix n n ℝ)⁻¹ = ↑U⁻¹ := by
  have hdet : IsUnit (U : Matrix n n ℝ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ⟨U, rfl⟩
  calc
    (U : Matrix n n ℝ)⁻¹
      = (U : Matrix n n ℝ)⁻¹ * ((U : Matrix n n ℝ) * ↑U⁻¹) := by
          simp
    _ = ((U : Matrix n n ℝ)⁻¹ * (U : Matrix n n ℝ)) * ↑U⁻¹ := by
          rw [Matrix.mul_assoc]
    _ = ↑U⁻¹ := by
          rw [Matrix.nonsing_inv_mul _ hdet, one_mul]

/-- Fundamental block-column identity for the MIMO data-driven matrix pencil: for distinct sample
frequencies $\lambda_1, \dots, \lambda_m$, $(S + \lambda_j M) E_j = B$. -/
theorem mimoDataMatrix_mul_blockCol {m K : ℕ} {lam : Fin m → ℝ}
    (F dF : Fin m → Matrix (Fin K) (Fin K) ℝ) (hlam : Function.Injective lam) (j : Fin m) :
    (mimoDataStiffMatrix lam F dF + lam j • mimoDataMassMatrix lam F dF) * mimoBlockCol m K j =
      mimoDataRhsMatrix F := by
  ext ⟨i, r⟩ s
  rw [Matrix.mul_apply, mimoDataRhsMatrix_apply]
  have hsum :
      ∑ b : Fin m × Fin K,
        (mimoDataStiffMatrix lam F dF + lam j • mimoDataMassMatrix lam F dF) (i, r) b *
          mimoBlockCol m K j b s =
        (mimoDataStiffMatrix lam F dF + lam j • mimoDataMassMatrix lam F dF) (i, r) (j, s) := by
    rw [Finset.sum_eq_single (j, s)]
    · simp
    · intro b _ hb
      have hnot : ¬(b.1 = j ∧ b.2 = s) := fun ⟨h1, h2⟩ ↦ hb (Prod.ext h1 h2)
      simp [mimoBlockCol_apply, hnot]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hsum]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    rw [mimoDataStiffMatrix_apply_same, mimoDataMassMatrix_apply_same]
    ring
  · rw [mimoDataStiffMatrix_apply_of_ne lam F dF hij,
      mimoDataMassMatrix_apply_of_ne lam F dF hij]
    have hne : lam j - lam i ≠ 0 := sub_ne_zero.mpr (fun h ↦ hij (hlam h.symm))
    field_simp [hne]
    ring

/-- MIMO Proposition 1 (coordinate form): at $\lambda = \lambda_j$, the block Galerkin
coefficient matrix $C(\lambda_j) = (S + \lambda_j M)^{-1} B$ equals $E_j$. -/
theorem prop1_mimo_galerkin_coeff_eq {m K : ℕ} {lam : Fin m → ℝ}
    (F dF : Fin m → Matrix (Fin K) (Fin K) ℝ) (hlam : Function.Injective lam) (j : Fin m)
    (hunit : IsUnit (mimoDataStiffMatrix lam F dF + lam j • mimoDataMassMatrix lam F dF)) :
    (mimoDataStiffMatrix lam F dF + lam j • mimoDataMassMatrix lam F dF)⁻¹ *
        mimoDataRhsMatrix F =
      mimoBlockCol m K j := by
  obtain ⟨U, hU⟩ := hunit
  have hUinv :
      (mimoDataStiffMatrix lam F dF + lam j • mimoDataMassMatrix lam F dF)⁻¹ = ↑U⁻¹ := by
    rw [← hU, unit_inv_eq]
  rw [hUinv, ← mimoDataMatrix_mul_blockCol F dF hlam j, ← hU, ← Matrix.mul_assoc]
  simp

/-- MIMO Proposition 1 (state interpolation): at $\lambda = \lambda_j$, the block Galerkin state
reconstruction reproduces each exact snapshot $u_j^{(s)}(x)$. -/
theorem prop1_mimo_galerkin_state_eq {d m K : ℕ} {lam : Fin m → ℝ}
    (F dF : Fin m → Matrix (Fin K) (Fin K) ℝ) (hlam : Function.Injective lam)
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin m) (s : Fin K)
    (hunit : IsUnit (mimoDataStiffMatrix lam F dF + lam j • mimoDataMassMatrix lam F dF))
    (x : EuclideanSpace ℝ (Fin d)) :
    (∑ i : Fin m, ∑ r : Fin K,
      ((mimoDataStiffMatrix lam F dF + lam j • mimoDataMassMatrix lam F dF)⁻¹ *
        mimoDataRhsMatrix F) (i, r) s * u i r x) =
      u j s x := by
  rw [prop1_mimo_galerkin_coeff_eq F dF hlam j hunit]
  simp [mimoBlockCol_apply, ite_and]

/-- MIMO Proposition 1 (transfer-matrix interpolation):
$\tilde{F}(\lambda_j) = B^\top (S + \lambda_j M)^{-1} B = F(\lambda_j)$. -/
theorem prop1_mimo_transfer_eq {m K : ℕ} {lam : Fin m → ℝ}
    {F dF : Fin m → Matrix (Fin K) (Fin K) ℝ} (hlam : Function.Injective lam)
    (hF : ∀ i, (F i).IsSymm) (j : Fin m)
    (hunit : IsUnit (mimoDataStiffMatrix lam F dF + lam j • mimoDataMassMatrix lam F dF)) :
    (mimoDataRhsMatrix F)ᵀ *
        ((mimoDataStiffMatrix lam F dF + lam j • mimoDataMassMatrix lam F dF)⁻¹ *
          mimoDataRhsMatrix F) =
      F j := by
  rw [prop1_mimo_galerkin_coeff_eq F dF hlam j hunit]
  ext r s
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (j, s)]
  · simp only [Matrix.transpose_apply, mimoDataRhsMatrix_apply, mimoBlockCol_apply, and_self,
      ↓reduceIte, mul_one]
    have h := congrFun (congrFun (hF j).eq r) s
    simpa only [Matrix.transpose_apply] using h
  · intro b _ hb
    have hnot : ¬(b.1 = j ∧ b.2 = s) := fun ⟨h1, h2⟩ ↦ hb (Prod.ext h1 h2)
    simp [mimoBlockCol_apply, hnot]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private lemma continuous_det_pencil {n : Type*} [Fintype n] [DecidableEq n]
    (S M : Matrix n n ℝ) :
    Continuous fun l : ℝ ↦ (S + l • M).det := by
  simp_rw [Matrix.det_apply]
  fun_prop

private lemma continuous_adjugate_pencil {n : Type*} [Fintype n] [DecidableEq n]
    (S M : Matrix n n ℝ) :
    Continuous fun l : ℝ ↦ (S + l • M).adjugate := by
  change Continuous fun l : ℝ ↦ fun i j ↦ (S + l • M).adjugate i j
  rw [continuous_pi_iff]
  intro i
  rw [continuous_pi_iff]
  intro j
  simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
  fun_prop

private lemma isUnit_pencil_eventually {n : Type*} [Fintype n] [DecidableEq n]
    (S M : Matrix n n ℝ) {l₀ : ℝ} (hunit : IsUnit (S + l₀ • M)) :
    ∀ᶠ l in nhds l₀, IsUnit (S + l • M) := by
  have hcont := continuous_det_pencil S M
  have hne : (S + l₀ • M).det ≠ 0 :=
    (Matrix.isUnit_iff_isUnit_det _).mp hunit |>.ne_zero
  filter_upwards [hcont.continuousAt.eventually_ne hne] with l hl
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hl)

private lemma continuousAt_pencil_inv_apply {n : Type*} [Fintype n] [DecidableEq n]
    (S M : Matrix n n ℝ) {l₀ : ℝ} (hunit : IsUnit (S + l₀ • M)) (a b : n) :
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

private lemma hasDerivAt_pencil_inv_apply {n : Type*} [Fintype n] [DecidableEq n]
    (S M : Matrix n n ℝ) {l₀ : ℝ} (hunit : IsUnit (S + l₀ • M)) (a b : n) :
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
        fun l : ℝ ↦ -∑ c : n, (∑ d : n, (S + l • M)⁻¹ a d * M d c) * A₀⁻¹ c b := by
      ext l
      simp only [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_neg_distrib, neg_mul]
    have hcont_rhs :
        ContinuousAt
          (fun l : ℝ ↦ -∑ c : n, (∑ d : n, (S + l • M)⁻¹ a d * M d c) * A₀⁻¹ c b) l₀ := by
      have h_each : ∀ d : n, ContinuousAt (fun l : ℝ ↦ (S + l • M)⁻¹ a d) l₀ :=
        fun d ↦ continuousAt_pencil_inv_apply S M ⟨U₀, hU₀⟩ a d
      fun_prop
    have hlim_sum :
        Filter.Tendsto
          (fun l : ℝ ↦ -∑ c : n, (∑ d : n, (S + l • M)⁻¹ a d * M d c) * A₀⁻¹ c b)
          (nhdsWithin l₀ {l₀}ᶜ)
          (nhds (-∑ c : n, (∑ d : n, A₀⁻¹ a d * M d c) * A₀⁻¹ c b)) :=
      hcont_rhs.tendsto.mono_left nhdsWithin_le_nhds
    have htarget :
        (-∑ c : n, (∑ d : n, A₀⁻¹ a d * M d c) * A₀⁻¹ c b) =
          (-(A₀⁻¹ * M * A₀⁻¹)) a b := by
      simp only [Matrix.neg_apply, Matrix.mul_apply]
    rw [hcongr, ← htarget]
    exact hlim_sum
  have htarget2 : ((-(A₀⁻¹ * M * A₀⁻¹)) a b) = ((-(S + l₀ • M)⁻¹ * M * (S + l₀ • M)⁻¹) a b) := by
    simp [A₀]
  rw [← htarget2]
  exact hlim.congr' (Filter.EventuallyEq.symm h_eq)

/-- MIMO Proposition 1 (Hermite derivative interpolation): the block ROM transfer function
$\tilde{F}(\lambda) = B^\top (S + \lambda M)^{-1} B$ matches the exact derivative
$\frac{d\tilde{F}}{d\lambda}(\lambda_j)_{rs} = F'(\lambda_j)_{rs}$ entrywise at every sample
point $\lambda_j$. -/
theorem prop1_mimo_deriv_transfer_eq {m K : ℕ} {lam : Fin m → ℝ}
    {F dF : Fin m → Matrix (Fin K) (Fin K) ℝ} (hlam : Function.Injective lam)
    (hF : ∀ i, (F i).IsSymm) (hdF : ∀ i, (dF i).IsSymm) (j : Fin m)
    (hunit : IsUnit (mimoDataStiffMatrix lam F dF + lam j • mimoDataMassMatrix lam F dF))
    (r s : Fin K) :
    HasDerivAt
      (fun l : ℝ ↦
        ((mimoDataRhsMatrix F)ᵀ *
          ((mimoDataStiffMatrix lam F dF + l • mimoDataMassMatrix lam F dF)⁻¹ *
            mimoDataRhsMatrix F)) r s)
      (dF j r s) (lam j) := by
  set S := mimoDataStiffMatrix lam F dF
  set M := mimoDataMassMatrix lam F dF
  set B := mimoDataRhsMatrix F
  set l₀ := lam j
  set A₀ := S + l₀ • M
  have hA₀_symm : A₀.IsSymm := by
    change (S + l₀ • M)ᵀ = S + l₀ • M
    rw [Matrix.transpose_add, Matrix.transpose_smul,
      (mimoDataStiffMatrix_isSymm lam hF hdF).eq, (mimoDataMassMatrix_isSymm lam hF hdF).eq]
  have hA₀_inv_symm : (A₀⁻¹)ᵀ = A₀⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hA₀_symm.eq]
  have hcol : A₀⁻¹ * B = mimoBlockCol m K j :=
    prop1_mimo_galerkin_coeff_eq F dF hlam j hunit
  have hrow : Bᵀ * A₀⁻¹ = (mimoBlockCol m K j)ᵀ := by
    calc
      Bᵀ * A₀⁻¹ = Bᵀ * (A₀⁻¹)ᵀ := by rw [hA₀_inv_symm]
      _ = (A₀⁻¹ * B)ᵀ := by rw [Matrix.transpose_mul]
      _ = (mimoBlockCol m K j)ᵀ := by rw [hcol]
  have hval : Bᵀ * ((-A₀⁻¹ * M * A₀⁻¹) * B) = dF j := by
    have h1 : Bᵀ * ((-A₀⁻¹ * M * A₀⁻¹) * B) = -((Bᵀ * A₀⁻¹) * M * (A₀⁻¹ * B)) := by
      simp [Matrix.mul_assoc]
    rw [h1, hrow, hcol]
    ext a b
    simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply]
    have hsum1 :
        ∑ c : Fin m × Fin K,
          (∑ d : Fin m × Fin K, mimoBlockCol m K j d a * M d c) * mimoBlockCol m K j c b =
        ∑ d : Fin m × Fin K, mimoBlockCol m K j d a * M d (j, b) := by
      rw [Finset.sum_eq_single (j, b)]
      · simp [mimoBlockCol_apply]
      · intro c _ hc
        have hnot : ¬(c.1 = j ∧ c.2 = b) := fun ⟨h1, h2⟩ ↦ hc (Prod.ext h1 h2)
        simp [mimoBlockCol_apply, hnot]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hsum2 :
        ∑ d : Fin m × Fin K, mimoBlockCol m K j d a * M d (j, b) = M (j, a) (j, b) := by
      rw [Finset.sum_eq_single (j, a)]
      · simp [mimoBlockCol_apply]
      · intro d _ hd
        have hnot : ¬(d.1 = j ∧ d.2 = a) := fun ⟨h1, h2⟩ ↦ hd (Prod.ext h1 h2)
        simp [mimoBlockCol_apply, hnot]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hsum1, hsum2]
    change -mimoDataMassMatrix lam F dF (j, a) (j, b) = dF j a b
    rw [mimoDataMassMatrix_apply_same, neg_neg]
  have hentry_eq :
      (fun l : ℝ ↦ (Bᵀ * ((S + l • M)⁻¹ * B)) r s) =
        fun l : ℝ ↦
          ∑ a : Fin m × Fin K, B a r * ∑ b : Fin m × Fin K, (S + l • M)⁻¹ a b * B b s := by
    ext l
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
  have hsum_val :
      (∑ a : Fin m × Fin K, B a r * ∑ b : Fin m × Fin K, (-A₀⁻¹ * M * A₀⁻¹) a b * B b s) =
        dF j r s := by
    have hmat := congrFun (congrFun hval r) s
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using hmat
  rw [hentry_eq, ← hsum_val]
  have h_outer_raw :
      HasDerivAt
        (∑ a ∈ Finset.univ, fun l : ℝ ↦
          B a r * ∑ b : Fin m × Fin K, (S + l • M)⁻¹ a b * B b s)
        (∑ a ∈ Finset.univ,
          B a r * ∑ b : Fin m × Fin K, (-A₀⁻¹ * M * A₀⁻¹) a b * B b s) l₀ := by
    refine HasDerivAt.sum fun a _ ↦ ?_
    have h_inner_raw :
        HasDerivAt
          (∑ b ∈ Finset.univ, fun l : ℝ ↦ (S + l • M)⁻¹ a b * B b s)
          (∑ b ∈ Finset.univ, (-A₀⁻¹ * M * A₀⁻¹) a b * B b s) l₀ :=
      HasDerivAt.sum fun b _ ↦ (hasDerivAt_pencil_inv_apply S M hunit a b).mul_const (B b s)
    have h_inner_eq :
        (∑ b ∈ Finset.univ, fun l : ℝ ↦ (S + l • M)⁻¹ a b * B b s) =
          fun l : ℝ ↦ ∑ b : Fin m × Fin K, (S + l • M)⁻¹ a b * B b s := by
      ext l
      exact Finset.sum_apply l Finset.univ _
    have hinner :
        HasDerivAt
          (fun l : ℝ ↦ ∑ b : Fin m × Fin K, (S + l • M)⁻¹ a b * B b s)
          (∑ b : Fin m × Fin K, (-A₀⁻¹ * M * A₀⁻¹) a b * B b s) l₀ := by
      rwa [h_inner_eq] at h_inner_raw
    have h_term := hinner.const_smul (B a r)
    have h_fun_eq :
        (B a r • fun l : ℝ ↦ ∑ b : Fin m × Fin K, (S + l • M)⁻¹ a b * B b s) =
          fun l : ℝ ↦ B a r * ∑ b : Fin m × Fin K, (S + l • M)⁻¹ a b * B b s := by
      ext l
      simp [smul_eq_mul]
    rwa [h_fun_eq] at h_term
  have h_outer_eq :
      (∑ a ∈ Finset.univ, fun l : ℝ ↦
        B a r * ∑ b : Fin m × Fin K, (S + l • M)⁻¹ a b * B b s) =
      fun l : ℝ ↦
        ∑ a : Fin m × Fin K, B a r * ∑ b : Fin m × Fin K, (S + l • M)⁻¹ a b * B b s := by
    ext l
    exact Finset.sum_apply l Finset.univ _
  rwa [h_outer_eq] at h_outer_raw

/-! ### 3. Truncated MIMO ROM, Polar-Decomposition Block-Lanczos, and MIMO Lippmann-Schwinger -/

/-- Truncated MIMO mass matrix $\tilde{M} = Z^\top M Z \in \mathbb{R}^{l \times l}$
(`eq:MSbtMIMO`). -/
@[expose] def truncMimoMass {n l : ℕ} (Z : Matrix (Fin n) (Fin l) ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  Zᵀ * M * Z

theorem truncMimoMass_def {n l : ℕ} (Z : Matrix (Fin n) (Fin l) ℝ) (M : Matrix (Fin n) (Fin n) ℝ) :
    truncMimoMass Z M = Zᵀ * M * Z := rfl

/-- Truncated MIMO stiffness matrix $\tilde{S} = Z^\top S Z \in \mathbb{R}^{l \times l}$
(`eq:MSbtMIMO`). -/
@[expose] def truncMimoStiff {n l : ℕ} (Z : Matrix (Fin n) (Fin l) ℝ)
    (S : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  Zᵀ * S * Z

theorem truncMimoStiff_def {n l : ℕ} (Z : Matrix (Fin n) (Fin l) ℝ) (S : Matrix (Fin n) (Fin n) ℝ) :
    truncMimoStiff Z S = Zᵀ * S * Z := rfl

/-- Truncated MIMO right-hand side matrix $\tilde{B} = Z^\top B \in \mathbb{R}^{l \times K}$
(`eq:MSbtMIMO`). -/
@[expose] def truncMimoRhs {n l K : ℕ} (Z : Matrix (Fin n) (Fin l) ℝ)
    (B : Matrix (Fin n) (Fin K) ℝ) : Matrix (Fin l) (Fin K) ℝ :=
  Zᵀ * B

theorem truncMimoRhs_def {n l K : ℕ} (Z : Matrix (Fin n) (Fin l) ℝ) (B : Matrix (Fin n) (Fin K) ℝ) :
    truncMimoRhs Z B = Zᵀ * B := rfl

/-- Positive definiteness of $\tilde{M} = Z^\top M Z$ when $M \succ 0$ and $Z$ has full column
rank. -/
theorem truncMimoMass_posDef {n l : ℕ} {Z : Matrix (Fin n) (Fin l) ℝ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef) (hZ : Function.Injective Z.mulVec) :
    (truncMimoMass Z M).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    change (Zᵀ * M * Z)ᵀ = Zᵀ * M * Z
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (Matrix.isHermitian_iff_isSymm.mp hM.1).eq, Matrix.mul_assoc]
  · simp only [star_trivial, truncMimoMass_def]
    have hZx : Z *ᵥ x ≠ 0 := fun h0 ↦ hx (hZ (h0.trans Z.mulVec_zero.symm))
    have hpos := hM.dotProduct_mulVec_pos hZx
    simp only [star_trivial] at hpos
    have heq : x ⬝ᵥ ((Zᵀ * M * Z) *ᵥ x) = (Z *ᵥ x) ⬝ᵥ (M *ᵥ (Z *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    rwa [heq]

/-- MIMO Gram matrix $\Gamma = \tilde{B}^\top \tilde{M}^{-1} \tilde{B} \in \mathbb{R}^{K \times K}$
for the polar-decomposition initial block. -/
@[expose] noncomputable def mimoGramMatrix {l K : ℕ} (M : Matrix (Fin l) (Fin l) ℝ)
    (B : Matrix (Fin l) (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Bᵀ * M⁻¹ * B

theorem mimoGramMatrix_def {l K : ℕ} (M : Matrix (Fin l) (Fin l) ℝ)
    (B : Matrix (Fin l) (Fin K) ℝ) :
    mimoGramMatrix M B = Bᵀ * M⁻¹ * B := rfl

private lemma posDef_inv {l : ℕ} {M : Matrix (Fin l) (Fin l) ℝ} (hM : M.PosDef) :
    M⁻¹.PosDef := by
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (Ne.isUnit hM.det_pos.ne')
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun y hy ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    change (M⁻¹)ᵀ = M⁻¹
    rw [Matrix.transpose_nonsing_inv, (Matrix.isHermitian_iff_isSymm.mp hM.1).eq]
  · simp only [star_trivial]
    have hMy : M⁻¹ *ᵥ y ≠ 0 := by
      intro h0
      apply hy
      calc
        y = (M * M⁻¹) *ᵥ y := by rw [hMM, Matrix.one_mulVec]
        _ = M *ᵥ (M⁻¹ *ᵥ y) := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [h0, Matrix.mulVec_zero]
    have hpos := hM.dotProduct_mulVec_pos hMy
    simp only [star_trivial] at hpos
    have heq : y ⬝ᵥ (M⁻¹ *ᵥ y) = (M⁻¹ *ᵥ y) ⬝ᵥ (M *ᵥ (M⁻¹ *ᵥ y)) := by
      rw [Matrix.mulVec_mulVec, hMM, Matrix.one_mulVec, dotProduct_comm]
    rwa [heq]

/-- Positive definiteness of $\Gamma = \tilde{B}^\top \tilde{M}^{-1} \tilde{B}$ when
$\tilde{M} \succ 0$ and $\tilde{B}$ has full column rank. -/
theorem mimoGramMatrix_posDef {l K : ℕ} {M : Matrix (Fin l) (Fin l) ℝ}
    {B : Matrix (Fin l) (Fin K) ℝ} (hM : M.PosDef) (hB : Function.Injective B.mulVec) :
    (mimoGramMatrix M B).PosDef := by
  have hMinv := posDef_inv hM
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    change (Bᵀ * M⁻¹ * B)ᵀ = Bᵀ * M⁻¹ * B
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (Matrix.isHermitian_iff_isSymm.mp hMinv.1).eq, Matrix.mul_assoc]
  · simp only [star_trivial, mimoGramMatrix_def]
    have hBx : B *ᵥ x ≠ 0 := fun h0 ↦ hx (hB (h0.trans B.mulVec_zero.symm))
    have hpos := hMinv.dotProduct_mulVec_pos hBx
    simp only [star_trivial] at hpos
    have heq : x ⬝ᵥ ((Bᵀ * M⁻¹ * B) *ᵥ x) = (B *ᵥ x) ⬝ᵥ (M⁻¹ *ᵥ (B *ᵥ x)) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose]
    rwa [heq]

/-- Polar-decomposition initial block-Lanczos block
$q_1 = \tilde{M}^{-1}\tilde{B}(\tilde{B}^\top \tilde{M}^{-1}\tilde{B})^{-1/2}$
in $\mathbb{R}^{l \times K}$ (Section 6.2). -/
@[expose] noncomputable def polarInitBlock {l K : ℕ} {M : Matrix (Fin l) (Fin l) ℝ}
    {B : Matrix (Fin l) (Fin K) ℝ} (hM : M.PosDef) (hB : Function.Injective B.mulVec) :
    Matrix (Fin l) (Fin K) ℝ :=
  M⁻¹ * B * posDefInvSqrt (mimoGramMatrix_posDef hM hB)

theorem polarInitBlock_def {l K : ℕ} {M : Matrix (Fin l) (Fin l) ℝ}
    {B : Matrix (Fin l) (Fin K) ℝ} (hM : M.PosDef) (hB : Function.Injective B.mulVec) :
    polarInitBlock hM hB = M⁻¹ * B * posDefInvSqrt (mimoGramMatrix_posDef hM hB) := rfl

/-- Exact $\tilde{M}$-orthonormality of the polar-decomposition initial block:
$q_1^\top \tilde{M} q_1 = I_K$. -/
theorem polarInitBlock_orthonormal {l K : ℕ} {M : Matrix (Fin l) (Fin l) ℝ}
    {B : Matrix (Fin l) (Fin K) ℝ} (hM : M.PosDef) (hB : Function.Injective B.mulVec) :
    (polarInitBlock hM hB)ᵀ * M * polarInitBlock hM hB = 1 := by
  set hΓ := mimoGramMatrix_posDef hM hB
  set Γisq := posDefInvSqrt hΓ
  have hMinv_symm : (M⁻¹)ᵀ = M⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (Matrix.isHermitian_iff_isSymm.mp hM.1).eq]
  have hM' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (Ne.isUnit hM.det_pos.ne')
  calc
    (polarInitBlock hM hB)ᵀ * M * polarInitBlock hM hB
      = (Γisqᵀ * (Bᵀ * (M⁻¹)ᵀ)) * M * (M⁻¹ * B * Γisq) := by
          simp only [polarInitBlock_def, Γisq, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = Γisq * (Bᵀ * M⁻¹ * B) * Γisq := by
          rw [(posDefInvSqrt_isSymm hΓ).eq, hMinv_symm]
          simp only [Matrix.mul_assoc]
          have hcancel : M⁻¹ * (M * (M⁻¹ * (B * Γisq))) = M⁻¹ * (B * Γisq) := by
            rw [← Matrix.mul_assoc M⁻¹ M, hM', Matrix.one_mul]
          rw [hcancel]
    _ = Γisq * mimoGramMatrix M B * Γisq := rfl
    _ = 1 := posDefInvSqrt_mul_self_mul hΓ

/-- Block-tridiagonal similarity of the stiffness matrix under $\tilde{M}$-orthonormal block-Lanczos
vectors: if $\tilde{M} \succ 0$, $(\tilde{M}^{-1}\tilde{S}) Q = Q T$, and
$Q^\top \tilde{M} Q = I$, then $Q^\top \tilde{S} Q = T$ and
$Q^\top (\tilde{S} + \lambda \tilde{M}) Q = T + \lambda I$. -/
theorem blockLanczos_similarity {l : ℕ} {M S Q T : Matrix (Fin l) (Fin l) ℝ}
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

/-- Block-Lanczos truncated ROM transfer-matrix identity (Section 6.2): when
$Q^\top \tilde{M} Q = I$, $(\tilde{M}^{-1}\tilde{S}) Q = Q T$, and the first block of $Q$
satisfies $Q E_1 = q_1 = \tilde{M}^{-1}\tilde{B}\Gamma^{-1/2}$, the truncated MIMO transfer
function equals
$\Gamma^{1/2} E_1^\top (T + \lambda I)^{-1} E_1 \Gamma^{1/2}$. -/
theorem blockLanczos_rom_transfer_eq {l K : ℕ} {M S Q T : Matrix (Fin l) (Fin l) ℝ}
    {B : Matrix (Fin l) (Fin K) ℝ} {E₁ : Matrix (Fin l) (Fin K) ℝ}
    (hM : M.PosDef) (hB : Function.Injective B.mulVec)
    (hAQ : (M⁻¹ * S) * Q = Q * T) (hQ : Qᵀ * M * Q = 1)
    (hq1 : Q * E₁ = polarInitBlock hM hB)
    (lam : ℝ) (hunitS : IsUnit (S + lam • M)) (hunitT : IsUnit (T + lam • 1)) :
    let Γsq := posDefSqrt (mimoGramMatrix_posDef hM hB)
    Qᵀ * B = E₁ * Γsq ∧
    (S + lam • M)⁻¹ * B = Q * ((T + lam • 1)⁻¹ * (E₁ * Γsq)) ∧
    Bᵀ * ((S + lam • M)⁻¹ * B) = Γsq * (E₁ᵀ * ((T + lam • 1)⁻¹ * E₁)) * Γsq := by
  intro Γsq
  set hΓ := mimoGramMatrix_posDef hM hB
  set Γisq := posDefInvSqrt hΓ
  have hMM : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (Ne.isUnit hM.det_pos.ne')
  have hMinvB : M⁻¹ * B = (Q * E₁) * Γsq := by
    calc
      M⁻¹ * B = (M⁻¹ * B) * (1 : Matrix (Fin K) (Fin K) ℝ) := by rw [Matrix.mul_one]
      _ = (M⁻¹ * B) * (Γisq * Γsq) := by rw [posDefInvSqrt_mul_posDefSqrt hΓ]
      _ = polarInitBlock hM hB * Γsq := by simp only [polarInitBlock_def, Γisq, Matrix.mul_assoc]
      _ = (Q * E₁) * Γsq := by rw [hq1]
  have hQtB : Qᵀ * B = E₁ * Γsq := by
    calc
      Qᵀ * B = Qᵀ * ((M * M⁻¹) * B) := by rw [hMM, Matrix.one_mul]
      _ = (Qᵀ * M) * (M⁻¹ * B) := by simp only [Matrix.mul_assoc]
      _ = (Qᵀ * M) * ((Q * E₁) * Γsq) := by rw [hMinvB]
      _ = (Qᵀ * M * Q) * (E₁ * Γsq) := by simp only [Matrix.mul_assoc]
      _ = E₁ * Γsq := by rw [hQ, Matrix.one_mul]
  have hsim := (blockLanczos_similarity hM hAQ hQ lam).2
  have hQ_unit : IsUnit Q := by
    have hdet : (Qᵀ * M * Q).det = 1 := by rw [hQ, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
    have hQdet : Q.det ≠ 0 := by
      intro hzero
      rw [hzero, zero_mul, zero_mul] at hdet
      exact zero_ne_one hdet
    exact (Matrix.isUnit_iff_isUnit_det Q).mpr (Ne.isUnit hQdet)
  have hQt_unit : IsUnit Qᵀ := by
    obtain ⟨U, hU⟩ := hQ_unit
    refine ⟨⟨Uᵀ, ↑U⁻¹ᵀ, ?_, ?_⟩, congrArg Matrix.transpose hU⟩
    · rw [← Matrix.transpose_mul]; simp
    · rw [← Matrix.transpose_mul]; simp
  obtain ⟨US, hUS⟩ := hunitS
  obtain ⟨UT, hUT⟩ := hunitT
  obtain ⟨UQt, hUQt⟩ := hQt_unit
  have hUS_inv : (S + lam • M)⁻¹ = ↑US⁻¹ := by rw [← hUS, unit_inv_eq]
  have hUT_inv : (T + lam • 1)⁻¹ = ↑UT⁻¹ := by rw [← hUT, unit_inv_eq]
  have hUQt_inv : (Qᵀ)⁻¹ = ↑UQt⁻¹ := by rw [← hUQt, unit_inv_eq]
  have hsol : (S + lam • M) * (Q * ((T + lam • 1)⁻¹ * (E₁ * Γsq))) = B := by
    have hstep : Qᵀ * ((S + lam • M) * (Q * ((T + lam • 1)⁻¹ * (E₁ * Γsq)))) = Qᵀ * B := by
      calc
        Qᵀ * ((S + lam • M) * (Q * ((T + lam • 1)⁻¹ * (E₁ * Γsq))))
          = (Qᵀ * (S + lam • M) * Q) * ((T + lam • 1)⁻¹ * (E₁ * Γsq)) := by
              simp only [Matrix.mul_assoc]
        _ = (T + lam • 1) * ((T + lam • 1)⁻¹ * (E₁ * Γsq)) := by rw [hsim]
        _ = E₁ * Γsq := by
              rw [hUT_inv, ← hUT, ← Matrix.mul_assoc]
              simp
        _ = Qᵀ * B := hQtB.symm
    calc
      (S + lam • M) * (Q * ((T + lam • 1)⁻¹ * (E₁ * Γsq)))
        = (Qᵀ)⁻¹ * (Qᵀ * ((S + lam • M) * (Q * ((T + lam • 1)⁻¹ * (E₁ * Γsq))))) := by
            rw [hUQt_inv, ← hUQt, ← Matrix.mul_assoc]
            simp
      _ = (Qᵀ)⁻¹ * (Qᵀ * B) := by rw [hstep]
      _ = B := by
            rw [hUQt_inv, ← hUQt, ← Matrix.mul_assoc]
            simp
  have hcoeff : (S + lam • M)⁻¹ * B = Q * ((T + lam • 1)⁻¹ * (E₁ * Γsq)) := by
    rw [← hsol, hUS_inv, ← hUS, ← Matrix.mul_assoc]
    simp
  refine ⟨hQtB, hcoeff, ?_⟩
  have hBtQ : Bᵀ * Q = Γsq * E₁ᵀ := by
    calc
      Bᵀ * Q = (Qᵀ * B)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (E₁ * Γsq)ᵀ := by rw [hQtB]
      _ = Γsq * E₁ᵀ := by rw [Matrix.transpose_mul, (posDefSqrt_isSymm hΓ).eq]
  calc
    Bᵀ * ((S + lam • M)⁻¹ * B)
      = Bᵀ * (Q * ((T + lam • 1)⁻¹ * (E₁ * Γsq))) := by rw [hcoeff]
    _ = (Bᵀ * Q) * ((T + lam • 1)⁻¹ * E₁) * Γsq := by simp only [Matrix.mul_assoc]
    _ = Γsq * (E₁ᵀ * ((T + lam • 1)⁻¹ * E₁)) * Γsq := by
          rw [hBtQ]
          simp only [Matrix.mul_assoc]

/-- Data-generated internal snapshot reconstruction
$\mathbf{U} = V_0 Z Q_0 Q^{-1} Z^\top$ (`eq:snapsB`, `eq:mimodatainternal`). -/
@[expose] noncomputable def mimoDataInternalSnapshots {n l : ℕ} {α : Type*}
    (V₀ : α → Fin n → ℝ) (Z : Matrix (Fin n) (Fin l) ℝ)
    (Q₀ Q : Matrix (Fin l) (Fin l) ℝ) (x : α) (j : Fin n) : ℝ :=
  ∑ a : Fin l, ∑ b : Fin l, ∑ c : Fin l, ∑ k : Fin n,
    V₀ x k * Z k a * Q₀ a b * Q⁻¹ b c * Z j c

theorem mimoDataInternalSnapshots_def {n l : ℕ} {α : Type*}
    (V₀ : α → Fin n → ℝ) (Z : Matrix (Fin n) (Fin l) ℝ)
    (Q₀ Q : Matrix (Fin l) (Fin l) ℝ) (x : α) (j : Fin n) :
    mimoDataInternalSnapshots V₀ Z Q₀ Q x j =
      ∑ a : Fin l, ∑ b : Fin l, ∑ c : Fin l, ∑ k : Fin n,
        V₀ x k * Z k a * Q₀ a b * Q⁻¹ b c * Z j c := rfl

/-- Exact consistency of `mimoDataInternalSnapshots`: when $Q_0 = Q$ is invertible and
$Z Z^\top = I$, $\mathbf{U} = V_0 Z Q Q^{-1} Z^\top = V_0$. -/
theorem mimoDataInternalSnapshots_self_eq {n l : ℕ} {α : Type*}
    (V₀ : α → Fin n → ℝ) {Z : Matrix (Fin n) (Fin l) ℝ}
    {Q : Matrix (Fin l) (Fin l) ℝ} (hQ : IsUnit Q) (hZ : Z * Zᵀ = 1)
    (x : α) (j : Fin n) :
    mimoDataInternalSnapshots V₀ Z Q Q x j = V₀ x j := by
  obtain ⟨U, hU⟩ := hQ
  have hQinv : Q⁻¹ = ↑U⁻¹ := by rw [← hU, unit_inv_eq]
  have hQQinv : Q * Q⁻¹ = 1 := by rw [hQinv, ← hU]; simp
  rw [mimoDataInternalSnapshots_def]
  have hstep1 :
      ∑ a : Fin l, ∑ b : Fin l, ∑ c : Fin l, ∑ k : Fin n,
        V₀ x k * Z k a * Q a b * Q⁻¹ b c * Z j c =
      ∑ a : Fin l, ∑ c : Fin l, ∑ k : Fin n,
        V₀ x k * Z k a * (Q * Q⁻¹) a c * Z j c := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hstep1, hQQinv]
  have hstep2 :
      ∑ a : Fin l, ∑ c : Fin l, ∑ k : Fin n,
        V₀ x k * Z k a * (1 : Matrix (Fin l) (Fin l) ℝ) a c * Z j c =
      ∑ k : Fin n, V₀ x k * (Z * Zᵀ) k j := by
    have hswap1 :
        ∑ a : Fin l, ∑ c : Fin l, ∑ k : Fin n,
          V₀ x k * Z k a * (1 : Matrix (Fin l) (Fin l) ℝ) a c * Z j c =
        ∑ a : Fin l, ∑ k : Fin n, ∑ c : Fin l,
          V₀ x k * Z k a * (1 : Matrix (Fin l) (Fin l) ℝ) a c * Z j c :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hswap1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single a]
    · simp only [Matrix.one_apply_eq, mul_one, Matrix.transpose_apply]
      ring
    · intro c _ hca
      simp [Ne.symm hca]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [hstep2, hZ, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj
    simp [hkj]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- Exact MIMO Lippmann-Schwinger integral equation (`eq:intMIMO`):
$F_0(\lambda) - F(\lambda) = \int_\Omega U_0^*(x, \lambda) p(x) U(x, \lambda)\,dx$. -/
theorem mimo_lippmann_schwinger {d K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {p : EuclideanSpace ℝ (Fin d) → ℝ} {g u0 up : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : ℝ}
    (hsol0 : ∀ r, IsMimoSchrodingerSol Ω (fun _ ↦ 0) (g r) lam (u0 r))
    (hsolp : ∀ r, IsMimoSchrodingerSol Ω p (g r) lam (up r))
    (hint : ∀ r s, MeasureTheory.IntegrableOn (fun x ↦ p x * (u0 r x * up s x)) Ω) :
    mimoTransfer Ω g u0 - mimoTransfer Ω g up =
      Matrix.of fun r s ↦ ∫ x in Ω, u0 r x * p x * up s x := by
  have hsym0 := mimoTransfer_isSymm Ω hsol0 (fun r s ↦ by
    simpa only [zero_mul] using MeasureTheory.integrableOn_zero)
  ext r s
  have h0_sr : mimoTransfer Ω g u0 r s = mimoTransfer Ω g u0 s r := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hsym0.eq s) r
  rw [Matrix.sub_apply, h0_sr, mimoTransfer_apply, mimoTransfer_apply, Matrix.of_apply]
  have h0_zero : MeasureTheory.IntegrableOn (fun x ↦ (0 : ℝ) * (up s x * u0 r x)) Ω := by
    simpa only [zero_mul] using MeasureTheory.integrableOn_zero
  have h1 := (hsol0 r).2.2.2 (up s) ⟨(hsolp s).1, (hsolp s).2.1, h0_zero⟩
  have h2 := (hsolp s).2.2.2 (u0 r) ⟨(hsol0 r).1, (hsol0 r).2.1, hint r s⟩
  have hbil0 : schrodingerBilinND Ω (fun _ ↦ 0) (up s) (u0 r) =
      dirichletInnerND Ω (up s) (u0 r) := by
    simp [schrodingerBilinND_def, l2InnerND_def]
  rw [hbil0] at h1
  rw [schrodingerBilinND_def] at h2
  rw [l2InnerND_symm Ω (g s) (u0 r), l2InnerND_symm Ω (g r) (up s), ← h1, ← h2,
    dirichletInnerND_symm Ω (up s) (u0 r), l2InnerND_symm Ω (up s) (u0 r), l2InnerND_def]
  have hint_eq : ∫ x in Ω, p x * u0 r x * up s x = ∫ x in Ω, u0 r x * p x * up s x :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  linarith

/-- Linearized MIMO Lippmann-Schwinger-Lanczos forward operator (`eq:intdMIMO2`) mapping a
candidate potential perturbation $p$ to the $m$-tuple of $K \times K$ residual matrices
$\left(\int_\Omega U_0^*(x, \lambda_j) p(x) \mathbf{U}(x, \lambda_j)\,dx\right)_{j=1}^m$. -/
@[expose] noncomputable def mimoLslForward {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u0 uApprox : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin m) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun r s ↦ ∫ x in Ω, u0 j r x * p x * uApprox j s x

theorem mimoLslForward_def {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u0 uApprox : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin m) :
    mimoLslForward Ω u0 uApprox p j =
      Matrix.of fun r s ↦ ∫ x in Ω, u0 j r x * p x * uApprox j s x := rfl

@[simp]
theorem mimoLslForward_apply {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u0 uApprox : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (p : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin m) (r s : Fin K) :
    mimoLslForward Ω u0 uApprox p j r s = ∫ x in Ω, u0 j r x * p x * uApprox j s x := rfl

end

end Papers.arxiv_2311_16367
