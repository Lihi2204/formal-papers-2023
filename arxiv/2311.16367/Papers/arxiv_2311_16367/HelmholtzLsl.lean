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

public import Papers.arxiv_2311_16367.MimoLsl

/-!
# Extension of Regularized MIMO LSL to the Variable-Coefficient Helmholtz Problem

Formalizes Section 7 of Baker, Cherkaev, Druskin, Moskow, and Zaslavsky (`arXiv:2311.16367v1`)
extending the multidimensional MIMO regularized Lippmann-Schwinger-Lanczos (Reg-LSL) method from
the Schrödinger operator to the variable-coefficient Helmholtz / quasistatic diffusive Maxwell
problem $-\Delta u^{(r)}(x) + \lambda n(x) u^{(r)}(x) = g^{(r)}(x)$ in $\Omega \subset
\mathbb{R}^d$ with homogeneous Neumann boundary conditions $\partial_\nu u^{(r)}|_{\partial\Omega}
= 0$, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2311_16367.IsHelmholtzSol`,
  `Papers.arxiv_2311_16367.helmholtzTransfer_isSymm`: Weak variational Neumann Helmholtz
  predicate and reciprocity symmetry of $F(\lambda) = \langle G, U(\lambda) \rangle_\Omega$.
- `Papers.arxiv_2311_16367.helmholtzBlockStiff`,
  `Papers.arxiv_2311_16367.helmholtzBlockMass`: Repaired Helmholtz Galerkin stiffness matrix
  $S_{(i,r),(j,s)} = \langle \nabla U_i^{(r)}, \nabla U_j^{(s)} \rangle_\Omega$ and
  $n$-weighted mass matrix $M_{(i,r),(j,s)} = \langle n U_i^{(r)}, U_j^{(s)} \rangle_\Omega$,
  with symmetry and positive semidefiniteness when $0 \le n$ on $\Omega$.
- `Papers.arxiv_2311_16367.helmholtz_stiff_add_mul_mass_left`,
  `Papers.arxiv_2311_16367.helmholtz_stiff_add_mul_mass_right`,
  `Papers.arxiv_2311_16367.helmholtz_mass_eq_divided_diff`,
  `Papers.arxiv_2311_16367.helmholtz_stiff_eq_divided_diff`,
  `Papers.arxiv_2311_16367.helmholtz_mass_diag_eq_neg_deriv`,
  `Papers.arxiv_2311_16367.helmholtz_stiff_diag_eq_deriv_mul`,
  `Papers.arxiv_2311_16367.helmholtzBlockMass_eq_mimoDataMassMatrix`,
  `Papers.arxiv_2311_16367.helmholtzBlockStiff_eq_mimoDataStiffMatrix`,
  `Papers.arxiv_2311_16367.helmholtz_rom_transfer_eq`: Block pencil relations, divided
  differences, diagonal derivatives, agreement with `mimoDataMassMatrix`/`mimoDataStiffMatrix`,
  and exact ROM transfer interpolation.
- `Papers.arxiv_2311_16367.helmholtzPrintedBlockStiff`,
  `Papers.arxiv_2311_16367.helmholtz_printed_stiff_counterexample`,
  `Papers.arxiv_2311_16367.helmholtz_printed_stiff_counterexample_nonunit`: Counterexamples on
  the open unit square in $\mathbb{R}^2$ showing that the source's printed formula in `(34)`
  violates $(S + \lambda_j M)_{ij} = F(\lambda_i)$ and disagrees with `mimoDataStiffMatrix`,
  whereas `helmholtzBlockStiff` satisfies both identically.
- `Papers.arxiv_2311_16367.helmholtz_lippmann_schwinger`,
  `Papers.arxiv_2311_16367.helmholtzLslForward`: Exact Helmholtz Lippmann-Schwinger identity
  $F_0(\lambda) - F(\lambda) = \lambda \int_\Omega U_0^*(x, \lambda)(n(x) - 1) U(x, \lambda)\,dx$
  and linearized forward operator with linearity in $\delta n = n - 1$ and exact reproduction.

## Source correspondence

- `version-1.0.tex`, Section 7 (`\label{H-LSL}`, lines 578–612): Equations `(33)`–`(35)`
  (`helmholtz`, `HblockSM`, `eq:intdMIMO2helmholtz`).

## Formalization Notes

- **Equation `(34)` (`\label{HblockSM}`, `version-1.0.tex`, line 599)**: The source prints the
  Helmholtz stiffness matrix as $S_{ij} = \langle \nabla U_i, \nabla U_j \rangle +
  \langle U_i, U_j \rangle$, retaining a spurious $+\langle U_i, U_j \rangle$ term from the
  Schrödinger potential form. For $-\Delta + \lambda n$, the $\lambda$-independent part is
  $-\Delta$ alone, so the true Galerkin stiffness matrix is
  $S_{ij} = \langle \nabla U_i, \nabla U_j \rangle$ (`helmholtzBlockStiff`). Keeping
  $+\langle U_i, U_j \rangle$ breaks $(S + \lambda_j M)_{ij} = F(\lambda_i)$ and disagrees with
  `mimoDataStiffMatrix`, as verified by `helmholtz_printed_stiff_counterexample` and
  `helmholtz_printed_stiff_counterexample_nonunit`.
- **Formalization observation on Equation `(35)` (`\label{eq:intdMIMO2helmholtz}`, lines
  604–605)**: In the Helmholtz LSL algorithm, the data-driven internal snapshot reconstruction
  $\mathbf{U}$ uses Lanczos orthogonalization in the unknown $n$-weighted mass inner product
  $\langle n U_i, U_j \rangle$, whereas the background basis $Q_0$ uses the unweighted inner
  product $\langle U_i^0, U_j^0 \rangle$ ($n_0 \equiv 1$); as the authors explicitly note on
  lines 604–605, this mismatch introduces larger internal snapshot error than in the Schrödinger
  problem.
-/

namespace Papers.arxiv_2311_16367

open scoped Matrix

public section

/-! ### 1. Variable-Coefficient Helmholtz Problem and Reciprocity -/

/-- Weak variational Neumann solution predicate for the multidimensional frequency-domain
Helmholtz / diffusive Maxwell problem $-\Delta u + \lambda n u = g$ in $\Omega$ with homogeneous
Neumann boundary condition $\partial_\nu u|_{\partial\Omega} = 0$. -/
def IsHelmholtzSol {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (n g : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  MeasureTheory.IntegrableOn u Ω ∧
  MeasureTheory.IntegrableOn (fderiv ℝ u) Ω ∧
  MeasureTheory.IntegrableOn (fun x ↦ n x * u x) Ω ∧
  ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
    (MeasureTheory.IntegrableOn v Ω ∧
      MeasureTheory.IntegrableOn (fderiv ℝ v) Ω ∧
      MeasureTheory.IntegrableOn (fun x ↦ n x * (v x * u x)) Ω) →
    dirichletInnerND Ω v u + lam * l2InnerND Ω (fun x ↦ n x * v x) u = l2InnerND Ω v g

theorem isHelmholtzSol_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (n g : EuclideanSpace ℝ (Fin d) → ℝ) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsHelmholtzSol Ω n g lam u ↔
      MeasureTheory.IntegrableOn u Ω ∧
      MeasureTheory.IntegrableOn (fderiv ℝ u) Ω ∧
      MeasureTheory.IntegrableOn (fun x ↦ n x * u x) Ω ∧
      ∀ v : EuclideanSpace ℝ (Fin d) → ℝ,
        (MeasureTheory.IntegrableOn v Ω ∧
          MeasureTheory.IntegrableOn (fderiv ℝ v) Ω ∧
          MeasureTheory.IntegrableOn (fun x ↦ n x * (v x * u x)) Ω) →
        dirichletInnerND Ω v u + lam * l2InnerND Ω (fun x ↦ n x * v x) u = l2InnerND Ω v g :=
  Iff.rfl

private lemma weighted_l2InnerND_symm {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (n u v : EuclideanSpace ℝ (Fin d) → ℝ) :
    l2InnerND Ω (fun x ↦ n x * u x) v = l2InnerND Ω (fun x ↦ n x * v x) u := by
  simp only [l2InnerND_def]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)

/-- Reciprocity symmetry of the MIMO transfer matrix $F(\lambda) \in \mathbb{R}^{K \times K}$ when
each $u^{(r)}$ solves $-\Delta u^{(r)} + \lambda n u^{(r)} = g^{(r)}$ with homogeneous Neumann
boundary conditions. -/
theorem helmholtzTransfer_isSymm {d K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {n : EuclideanSpace ℝ (Fin d) → ℝ} {g u : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : ℝ} (hsol : ∀ r, IsHelmholtzSol Ω n (g r) lam (u r))
    (hint : ∀ r s, MeasureTheory.IntegrableOn (fun x ↦ n x * (u r x * u s x)) Ω) :
    (mimoTransfer Ω g u).IsSymm := by
  ext r s
  simp only [Matrix.transpose_apply, mimoTransfer_apply]
  have hs := (isHelmholtzSol_def _ _ _ _ _).mp (hsol s)
  have hr := (isHelmholtzSol_def _ _ _ _ _).mp (hsol r)
  have h1 := hr.2.2.2 (u s) ⟨hs.1, hs.2.1, hint s r⟩
  have h2 := hs.2.2.2 (u r) ⟨hr.1, hr.2.1, hint r s⟩
  rw [l2InnerND_symm Ω (g s) (u r), l2InnerND_symm Ω (g r) (u s), ← h1, ← h2,
    dirichletInnerND_symm Ω (u s) (u r), weighted_l2InnerND_symm Ω n (u s) (u r)]

/-! ### 2. Helmholtz Galerkin Stiffness and Mass Matrices, Data Formulas, and Erratum -/

/-- Repaired Helmholtz block Galerkin stiffness matrix
$S_{(i,r),(j,s)} = \langle \nabla U_i^{(r)}, \nabla U_j^{(s)} \rangle_\Omega$ indexed by
`Fin m × Fin K`. -/
noncomputable def helmholtzBlockStiff {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (Fin m × Fin K) (Fin m × Fin K) ℝ :=
  Matrix.of fun a b ↦ dirichletInnerND Ω (u a.1 a.2) (u b.1 b.2)

theorem helmholtzBlockStiff_def {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    helmholtzBlockStiff Ω u =
      Matrix.of fun a b ↦ dirichletInnerND Ω (u a.1 a.2) (u b.1 b.2) := by
  simp [helmholtzBlockStiff]

@[simp]
theorem helmholtzBlockStiff_apply {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (a b : Fin m × Fin K) :
    helmholtzBlockStiff Ω u a b = dirichletInnerND Ω (u a.1 a.2) (u b.1 b.2) := by
  simp [helmholtzBlockStiff]

theorem helmholtzBlockStiff_isSymm {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    (helmholtzBlockStiff Ω u).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, helmholtzBlockStiff_apply, dirichletInnerND_symm]

/-- Helmholtz block Galerkin weighted mass matrix
$M_{(i,r),(j,s)} = \langle n U_i^{(r)}, U_j^{(s)} \rangle_\Omega$ indexed by `Fin m × Fin K`. -/
noncomputable def helmholtzBlockMass {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (Fin m × Fin K) (Fin m × Fin K) ℝ :=
  Matrix.of fun a b ↦ l2InnerND Ω (fun x ↦ n x * u a.1 a.2 x) (u b.1 b.2)

theorem helmholtzBlockMass_def {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    helmholtzBlockMass Ω n u =
      Matrix.of fun a b ↦ l2InnerND Ω (fun x ↦ n x * u a.1 a.2 x) (u b.1 b.2) := by
  simp [helmholtzBlockMass]

@[simp]
theorem helmholtzBlockMass_apply {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (a b : Fin m × Fin K) :
    helmholtzBlockMass Ω n u a b = l2InnerND Ω (fun x ↦ n x * u a.1 a.2 x) (u b.1 b.2) := by
  simp [helmholtzBlockMass]

theorem helmholtzBlockMass_isSymm {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (n : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    (helmholtzBlockMass Ω n u).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, helmholtzBlockMass_apply, weighted_l2InnerND_symm]

private lemma integrable_finset_sum_helm {α ι : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h1 : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [h1]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_helm {α ι : Type*} [MeasurableSpace α]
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
        (integrable_finset_sum_helm s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi), Finset.sum_insert ha]

/-- Positive semidefiniteness of the Helmholtz block mass matrix
$M_{(i,r),(j,s)} = \langle n U_i^{(r)}, U_j^{(s)} \rangle_\Omega$ when $0 \le n(x)$ on $\Omega$.
-/
theorem helmholtzBlockMass_posSemidef {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {n : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hΩ : MeasurableSet Ω) (hn : ∀ x ∈ Ω, 0 ≤ n x)
    (hint : ∀ a b : Fin m × Fin K,
      MeasureTheory.IntegrableOn (fun x ↦ n x * (u a.1 a.2 x * u b.1 b.2 x)) Ω) :
    (helmholtzBlockMass Ω n u).PosSemidef := by
  refine ⟨helmholtzBlockMass_isSymm Ω n u, fun w ↦ ?_⟩
  simp only [star_trivial, helmholtzBlockMass_apply, l2InnerND_def]
  have hw :
      (w.sum fun a wa ↦ w.sum fun b wb ↦
        (wa * ∫ x in Ω, (n x * u a.1 a.2 x) * u b.1 b.2 x) * wb) =
      ∑ a : Fin m × Fin K, ∑ b : Fin m × Fin K,
        w a * (∫ x in Ω, n x * (u a.1 a.2 x * u b.1 b.2 x)) * w b := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have heq : ∫ x in Ω, (n x * u a.1 a.2 x) * u b.1 b.2 x =
        ∫ x in Ω, n x * (u a.1 a.2 x * u b.1 b.2 x) :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    rw [heq]
  have hint' : ∀ a b : Fin m × Fin K,
      MeasureTheory.Integrable (fun x ↦ w a * (w b * (n x * (u a.1 a.2 x * u b.1 b.2 x))))
        (MeasureTheory.volume.restrict Ω) :=
    fun a b ↦ ((hint a b).const_mul (w b)).const_mul (w a)
  have hsum :
      ∑ a : Fin m × Fin K, ∑ b : Fin m × Fin K,
        w a * (∫ x in Ω, n x * (u a.1 a.2 x * u b.1 b.2 x)) * w b =
        ∫ x in Ω, n x * ((∑ a : Fin m × Fin K, w a * u a.1 a.2 x) *
          (∑ b : Fin m × Fin K, w b * u b.1 b.2 x)) := by
    have hinner : ∀ a : Fin m × Fin K,
        ∑ b : Fin m × Fin K, w a * (∫ x in Ω, n x * (u a.1 a.2 x * u b.1 b.2 x)) * w b =
          ∫ x in Ω, ∑ b : Fin m × Fin K,
            w a * (w b * (n x * (u a.1 a.2 x * u b.1 b.2 x))) := by
      intro a
      rw [integral_finset_sum_helm _ fun b _ ↦ hint' a b]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_mul_const]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    simp_rw [hinner]
    rw [← integral_finset_sum_helm _ fun a _ ↦
      integrable_finset_sum_helm _ fun b _ ↦ hint' a b]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hw, hsum]
  exact MeasureTheory.setIntegral_nonneg hΩ fun x hx ↦
    mul_nonneg (hn x hx) (mul_self_nonneg _)

/-- The printed stiffness matrix formula from `HblockSM`,
$S^{\mathrm{printed}}_{(i,r),(j,s)} = \langle \nabla U_i^{(r)}, \nabla U_j^{(s)} \rangle_\Omega
+ \langle U_i^{(r)}, U_j^{(s)} \rangle_\Omega$, retaining a spurious $+\langle U_i, U_j \rangle$
term relative to `helmholtzBlockStiff`. -/
noncomputable def helmholtzPrintedBlockStiff {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    Matrix (Fin m × Fin K) (Fin m × Fin K) ℝ :=
  Matrix.of fun a b ↦
    dirichletInnerND Ω (u a.1 a.2) (u b.1 b.2) + l2InnerND Ω (u a.1 a.2) (u b.1 b.2)

theorem helmholtzPrintedBlockStiff_def {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) :
    helmholtzPrintedBlockStiff Ω u =
      Matrix.of fun a b ↦
        dirichletInnerND Ω (u a.1 a.2) (u b.1 b.2) + l2InnerND Ω (u a.1 a.2) (u b.1 b.2) := by
  simp [helmholtzPrintedBlockStiff]

@[simp]
theorem helmholtzPrintedBlockStiff_apply {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (a b : Fin m × Fin K) :
    helmholtzPrintedBlockStiff Ω u a b =
      dirichletInnerND Ω (u a.1 a.2) (u b.1 b.2) + l2InnerND Ω (u a.1 a.2) (u b.1 b.2) := by
  simp [helmholtzPrintedBlockStiff]

/-- Each $K \times K$ block row $B_{(i,\cdot),\cdot}$ of the Helmholtz block right-hand side equals
the symmetric transfer matrix $F(\lambda_i)$. -/
theorem helmholtzBlockRhs_eq_transfer {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {n : EuclideanSpace ℝ (Fin d) → ℝ} {g : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : Fin m → ℝ} {u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : ∀ i r, IsHelmholtzSol Ω n (g r) (lam i) (u i r))
    (hint : ∀ i r s, MeasureTheory.IntegrableOn (fun x ↦ n x * (u i r x * u i s x)) Ω)
    (i : Fin m) (r s : Fin K) :
    mimoBlockRhs Ω g u (i, r) s = mimoTransfer Ω g (u i) r s := by
  have hsym := helmholtzTransfer_isSymm Ω (hsol i) (hint i)
  have hsr : mimoTransfer Ω g (u i) s r = mimoTransfer Ω g (u i) r s := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hsym.eq r) s
  rw [mimoBlockRhs_apply, l2InnerND_symm, ← mimoTransfer_apply, hsr]

/-- First Helmholtz block bilinear pencil relation:
$S_{(i,r),(j,s)} + \lambda_j M_{(i,r),(j,s)} = F(\lambda_i)_{rs}$. -/
theorem helmholtz_stiff_add_mul_mass_left {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {n : EuclideanSpace ℝ (Fin d) → ℝ} {g : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : Fin m → ℝ} {u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : ∀ i r, IsHelmholtzSol Ω n (g r) (lam i) (u i r))
    (hint : ∀ i j r s, MeasureTheory.IntegrableOn (fun x ↦ n x * (u i r x * u j s x)) Ω)
    (i j : Fin m) (r s : Fin K) :
    helmholtzBlockStiff Ω u (i, r) (j, s) + lam j * helmholtzBlockMass Ω n u (i, r) (j, s) =
      mimoTransfer Ω g (u i) r s := by
  have hi := (isHelmholtzSol_def _ _ _ _ _).mp (hsol i r)
  have hj := (isHelmholtzSol_def _ _ _ _ _).mp (hsol j s)
  rw [helmholtzBlockStiff_apply, helmholtzBlockMass_apply,
    hj.2.2.2 (u i r) ⟨hi.1, hi.2.1, hint i j r s⟩, ← mimoBlockRhs_apply Ω g u (i, r) s]
  exact helmholtzBlockRhs_eq_transfer Ω hsol (fun k a b ↦ hint k k a b) i r s

/-- Second Helmholtz block bilinear pencil relation:
$S_{(i,r),(j,s)} + \lambda_i M_{(i,r),(j,s)} = F(\lambda_j)_{rs}$. -/
theorem helmholtz_stiff_add_mul_mass_right {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {n : EuclideanSpace ℝ (Fin d) → ℝ} {g : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : Fin m → ℝ} {u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : ∀ i r, IsHelmholtzSol Ω n (g r) (lam i) (u i r))
    (hint : ∀ i j r s, MeasureTheory.IntegrableOn (fun x ↦ n x * (u i r x * u j s x)) Ω)
    (i j : Fin m) (r s : Fin K) :
    helmholtzBlockStiff Ω u (i, r) (j, s) + lam i * helmholtzBlockMass Ω n u (i, r) (j, s) =
      mimoTransfer Ω g (u j) r s := by
  have hsym := helmholtzTransfer_isSymm Ω (hsol j) (fun a b ↦ hint j j a b)
  have hsr : mimoTransfer Ω g (u j) s r = mimoTransfer Ω g (u j) r s := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hsym.eq r) s
  rw [helmholtzBlockStiff_apply, dirichletInnerND_symm, ← helmholtzBlockStiff_apply,
    helmholtzBlockMass_apply, weighted_l2InnerND_symm, ← helmholtzBlockMass_apply, ← hsr]
  exact helmholtz_stiff_add_mul_mass_left Ω hsol hint j i s r

/-- Off-diagonal Helmholtz data-driven mass formula: for $\lambda_i \ne \lambda_j$,
$M_{ij} = \frac{F(\lambda_i) - F(\lambda_j)}{\lambda_j - \lambda_i}$. -/
theorem helmholtz_mass_eq_divided_diff {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {n : EuclideanSpace ℝ (Fin d) → ℝ} {g : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : Fin m → ℝ} {u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : ∀ i r, IsHelmholtzSol Ω n (g r) (lam i) (u i r))
    (hint : ∀ i j r s, MeasureTheory.IntegrableOn (fun x ↦ n x * (u i r x * u j s x)) Ω)
    {i j : Fin m} (hij : lam i ≠ lam j) (r s : Fin K) :
    helmholtzBlockMass Ω n u (i, r) (j, s) =
      (mimoTransfer Ω g (u i) r s - mimoTransfer Ω g (u j) r s) / (lam j - lam i) := by
  have h1 := helmholtz_stiff_add_mul_mass_left Ω hsol hint i j r s
  have h2 := helmholtz_stiff_add_mul_mass_right Ω hsol hint i j r s
  have hne : lam j - lam i ≠ 0 := sub_ne_zero.mpr hij.symm
  rw [eq_div_iff hne]
  linear_combination h1 - h2

/-- Off-diagonal Helmholtz data-driven stiffness formula: for $\lambda_i \ne \lambda_j$,
$S_{ij} = \frac{F(\lambda_j)\lambda_j - F(\lambda_i)\lambda_i}{\lambda_j - \lambda_i}$. -/
theorem helmholtz_stiff_eq_divided_diff {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {n : EuclideanSpace ℝ (Fin d) → ℝ} {g : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : Fin m → ℝ} {u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsol : ∀ i r, IsHelmholtzSol Ω n (g r) (lam i) (u i r))
    (hint : ∀ i j r s, MeasureTheory.IntegrableOn (fun x ↦ n x * (u i r x * u j s x)) Ω)
    {i j : Fin m} (hij : lam i ≠ lam j) (r s : Fin K) :
    helmholtzBlockStiff Ω u (i, r) (j, s) =
      (mimoTransfer Ω g (u j) r s * lam j - mimoTransfer Ω g (u i) r s * lam i) /
        (lam j - lam i) := by
  have h1 := helmholtz_stiff_add_mul_mass_left Ω hsol hint i j r s
  have h2 := helmholtz_stiff_add_mul_mass_right Ω hsol hint i j r s
  have hne : lam j - lam i ≠ 0 := sub_ne_zero.mpr hij.symm
  rw [eq_div_iff hne]
  linear_combination lam j * h2 - lam i * h1

/-- Diagonal Helmholtz data-driven mass formula: under frequency differentiation
$(-\Delta + \lambda_0 n)\partial_\lambda u^{(s)} = -n u^{(s)}$ with homogeneous Neumann boundary
conditions and $F'(\lambda_0)_{rs} = \langle g^{(r)}, \partial_\lambda u^{(s)} \rangle_\Omega$,
we have $\langle n u^{(r)}, u^{(s)} \rangle_\Omega = -F'(\lambda_0)_{rs}$. -/
theorem helmholtz_mass_diag_eq_neg_deriv {d K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {n : EuclideanSpace ℝ (Fin d) → ℝ} {g u du : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam₀ : ℝ} {dF : Matrix (Fin K) (Fin K) ℝ}
    (hsol : ∀ r, IsHelmholtzSol Ω n (g r) lam₀ (u r))
    (hdu_reg : ∀ s, MeasureTheory.IntegrableOn (du s) Ω ∧
      MeasureTheory.IntegrableOn (fderiv ℝ (du s)) Ω)
    (hdu_pde : ∀ s v,
      (MeasureTheory.IntegrableOn v Ω ∧
        MeasureTheory.IntegrableOn (fderiv ℝ v) Ω ∧
        MeasureTheory.IntegrableOn (fun x ↦ n x * (v x * du s x)) Ω) →
      dirichletInnerND Ω v (du s) + lam₀ * l2InnerND Ω (fun x ↦ n x * v x) (du s) =
        -l2InnerND Ω (fun x ↦ n x * v x) (u s))
    (hint_du : ∀ r s, MeasureTheory.IntegrableOn (fun x ↦ n x * (u r x * du s x)) Ω)
    (hdF : ∀ r s, dF r s = l2InnerND Ω (g r) (du s))
    (r s : Fin K) :
    l2InnerND Ω (fun x ↦ n x * u r x) (u s) = -dF r s := by
  have hr := (isHelmholtzSol_def _ _ _ _ _).mp (hsol r)
  have h1 := hr.2.2.2 (du s) ⟨(hdu_reg s).1, (hdu_reg s).2, by
    simpa only [mul_comm (du s _) (u r _)] using hint_du r s⟩
  have h2 := hdu_pde s (u r) ⟨hr.1, hr.2.1, hint_du r s⟩
  rw [hdF r s, l2InnerND_symm Ω (g r) (du s), ← h1,
    dirichletInnerND_symm Ω (du s) (u r), weighted_l2InnerND_symm Ω n (du s) (u r)]
  linarith

/-- Diagonal Helmholtz data-driven stiffness formula: under the same frequency differentiation
hypotheses,
$\langle \nabla u^{(r)}, \nabla u^{(s)} \rangle_\Omega = F(\lambda_0)_{rs} +
\lambda_0 F'(\lambda_0)_{rs}$. -/
theorem helmholtz_stiff_diag_eq_deriv_mul {d K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {n : EuclideanSpace ℝ (Fin d) → ℝ} {g u du : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam₀ : ℝ} {dF : Matrix (Fin K) (Fin K) ℝ}
    (hsol : ∀ r, IsHelmholtzSol Ω n (g r) lam₀ (u r))
    (hdu_reg : ∀ s, MeasureTheory.IntegrableOn (du s) Ω ∧
      MeasureTheory.IntegrableOn (fderiv ℝ (du s)) Ω)
    (hdu_pde : ∀ s v,
      (MeasureTheory.IntegrableOn v Ω ∧
        MeasureTheory.IntegrableOn (fderiv ℝ v) Ω ∧
        MeasureTheory.IntegrableOn (fun x ↦ n x * (v x * du s x)) Ω) →
      dirichletInnerND Ω v (du s) + lam₀ * l2InnerND Ω (fun x ↦ n x * v x) (du s) =
        -l2InnerND Ω (fun x ↦ n x * v x) (u s))
    (hint_u : ∀ r s, MeasureTheory.IntegrableOn (fun x ↦ n x * (u r x * u s x)) Ω)
    (hint_du : ∀ r s, MeasureTheory.IntegrableOn (fun x ↦ n x * (u r x * du s x)) Ω)
    (hdF : ∀ r s, dF r s = l2InnerND Ω (g r) (du s))
    (r s : Fin K) :
    dirichletInnerND Ω (u r) (u s) = mimoTransfer Ω g u r s + lam₀ * dF r s := by
  have hm := helmholtz_mass_diag_eq_neg_deriv Ω hsol hdu_reg hdu_pde hint_du hdF r s
  have hpde := helmholtz_stiff_add_mul_mass_left Ω (lam := fun _ : Fin 1 ↦ lam₀)
    (u := fun _ : Fin 1 ↦ u) (fun _ ↦ hsol) (fun _ _ a b ↦ hint_u a b) 0 0 r s
  simp only [helmholtzBlockStiff_apply, helmholtzBlockMass_apply] at hpde
  rw [hm] at hpde
  linarith

/-- Full block matrix identification of the Helmholtz mass matrix with `mimoDataMassMatrix`. -/
theorem helmholtzBlockMass_eq_mimoDataMassMatrix {d m K : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {n : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → ℝ} {lam : Fin m → ℝ}
    {u du : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {F dF : Fin m → Matrix (Fin K) (Fin K) ℝ}
    (hlam : Function.Injective lam)
    (hsol : ∀ i r, IsHelmholtzSol Ω n (g r) (lam i) (u i r))
    (hF : ∀ i, F i = mimoTransfer Ω g (u i))
    (hdu_reg : ∀ i s, MeasureTheory.IntegrableOn (du i s) Ω ∧
      MeasureTheory.IntegrableOn (fderiv ℝ (du i s)) Ω)
    (hdu_pde : ∀ i s v,
      (MeasureTheory.IntegrableOn v Ω ∧
        MeasureTheory.IntegrableOn (fderiv ℝ v) Ω ∧
        MeasureTheory.IntegrableOn (fun x ↦ n x * (v x * du i s x)) Ω) →
      dirichletInnerND Ω v (du i s) + lam i * l2InnerND Ω (fun x ↦ n x * v x) (du i s) =
        -l2InnerND Ω (fun x ↦ n x * v x) (u i s))
    (hint_u : ∀ i j r s, MeasureTheory.IntegrableOn (fun x ↦ n x * (u i r x * u j s x)) Ω)
    (hint_du : ∀ i r s, MeasureTheory.IntegrableOn (fun x ↦ n x * (u i r x * du i s x)) Ω)
    (hdF : ∀ i r s, dF i r s = l2InnerND Ω (g r) (du i s)) :
    helmholtzBlockMass Ω n u = mimoDataMassMatrix lam F dF := by
  ext ⟨i, r⟩ ⟨j, s⟩
  by_cases hij : i = j
  · subst hij
    rw [helmholtzBlockMass_apply, mimoDataMassMatrix_apply_same]
    exact helmholtz_mass_diag_eq_neg_deriv Ω (hsol i) (hdu_reg i) (hdu_pde i) (hint_du i)
      (hdF i) r s
  · rw [mimoDataMassMatrix_apply_of_ne lam F dF hij, hF i, hF j]
    exact helmholtz_mass_eq_divided_diff Ω hsol hint_u (fun h ↦ hij (hlam h)) r s

/-- Full block matrix identification of the repaired Helmholtz stiffness matrix with
`mimoDataStiffMatrix`. -/
theorem helmholtzBlockStiff_eq_mimoDataStiffMatrix {d m K : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {n : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → ℝ} {lam : Fin m → ℝ}
    {u du : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {F dF : Fin m → Matrix (Fin K) (Fin K) ℝ}
    (hlam : Function.Injective lam)
    (hsol : ∀ i r, IsHelmholtzSol Ω n (g r) (lam i) (u i r))
    (hF : ∀ i, F i = mimoTransfer Ω g (u i))
    (hdu_reg : ∀ i s, MeasureTheory.IntegrableOn (du i s) Ω ∧
      MeasureTheory.IntegrableOn (fderiv ℝ (du i s)) Ω)
    (hdu_pde : ∀ i s v,
      (MeasureTheory.IntegrableOn v Ω ∧
        MeasureTheory.IntegrableOn (fderiv ℝ v) Ω ∧
        MeasureTheory.IntegrableOn (fun x ↦ n x * (v x * du i s x)) Ω) →
      dirichletInnerND Ω v (du i s) + lam i * l2InnerND Ω (fun x ↦ n x * v x) (du i s) =
        -l2InnerND Ω (fun x ↦ n x * v x) (u i s))
    (hint_u : ∀ i j r s, MeasureTheory.IntegrableOn (fun x ↦ n x * (u i r x * u j s x)) Ω)
    (hint_du : ∀ i r s, MeasureTheory.IntegrableOn (fun x ↦ n x * (u i r x * du i s x)) Ω)
    (hdF : ∀ i r s, dF i r s = l2InnerND Ω (g r) (du i s)) :
    helmholtzBlockStiff Ω u = mimoDataStiffMatrix lam F dF := by
  ext ⟨i, r⟩ ⟨j, s⟩
  by_cases hij : i = j
  · subst hij
    rw [helmholtzBlockStiff_apply, mimoDataStiffMatrix_apply_same, hF i]
    exact helmholtz_stiff_diag_eq_deriv_mul Ω (hsol i) (hdu_reg i) (hdu_pde i) (hint_u i i)
      (hint_du i) (hdF i) r s
  · rw [mimoDataStiffMatrix_apply_of_ne lam F dF hij, hF i, hF j]
    exact helmholtz_stiff_eq_divided_diff Ω hsol hint_u (fun h ↦ hij (hlam h)) r s

/-- Exact transfer-matrix interpolation for the Helmholtz Galerkin ROM with repaired stiffness
matrix `helmholtzBlockStiff` and weighted mass matrix `helmholtzBlockMass`. -/
theorem helmholtz_rom_transfer_eq {d m K : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {n : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin K → EuclideanSpace ℝ (Fin d) → ℝ} {lam : Fin m → ℝ}
    {u du : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {F dF : Fin m → Matrix (Fin K) (Fin K) ℝ}
    (hlam : Function.Injective lam)
    (hsol : ∀ i r, IsHelmholtzSol Ω n (g r) (lam i) (u i r))
    (hF : ∀ i, F i = mimoTransfer Ω g (u i))
    (hdu_reg : ∀ i s, MeasureTheory.IntegrableOn (du i s) Ω ∧
      MeasureTheory.IntegrableOn (fderiv ℝ (du i s)) Ω)
    (hdu_pde : ∀ i s v,
      (MeasureTheory.IntegrableOn v Ω ∧
        MeasureTheory.IntegrableOn (fderiv ℝ v) Ω ∧
        MeasureTheory.IntegrableOn (fun x ↦ n x * (v x * du i s x)) Ω) →
      dirichletInnerND Ω v (du i s) + lam i * l2InnerND Ω (fun x ↦ n x * v x) (du i s) =
        -l2InnerND Ω (fun x ↦ n x * v x) (u i s))
    (hint_u : ∀ i j r s, MeasureTheory.IntegrableOn (fun x ↦ n x * (u i r x * u j s x)) Ω)
    (hint_du : ∀ i r s, MeasureTheory.IntegrableOn (fun x ↦ n x * (u i r x * du i s x)) Ω)
    (hdF : ∀ i r s, dF i r s = l2InnerND Ω (g r) (du i s))
    (j : Fin m)
    (hunit : IsUnit (helmholtzBlockStiff Ω u + lam j • helmholtzBlockMass Ω n u)) :
    (mimoDataRhsMatrix F)ᵀ *
        ((helmholtzBlockStiff Ω u + lam j • helmholtzBlockMass Ω n u)⁻¹ *
          mimoDataRhsMatrix F) =
      F j := by
  have hS := helmholtzBlockStiff_eq_mimoDataStiffMatrix Ω hlam hsol hF hdu_reg hdu_pde hint_u
    hint_du hdF
  have hM := helmholtzBlockMass_eq_mimoDataMassMatrix Ω hlam hsol hF hdu_reg hdu_pde hint_u
    hint_du hdF
  have hFsym : ∀ i, (F i).IsSymm := fun i ↦ by
    rw [hF i]
    exact helmholtzTransfer_isSymm Ω (hsol i) (hint_u i i)
  rw [hS, hM] at hunit ⊢
  exact prop1_mimo_transfer_eq hlam hFsym j hunit

private lemma unitSquare2D_isOpen :
    IsOpen ({x : EuclideanSpace ℝ (Fin 2) | ∀ k, x k ∈ Set.Ioo (0 : ℝ) 1}) := by
  have hpre :
      ({x : EuclideanSpace ℝ (Fin 2) | ∀ k, x k ∈ Set.Ioo (0 : ℝ) 1}) =
        WithLp.ofLp ⁻¹' Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) := by
    ext x
    simp [Set.mem_pi]
  rw [hpre]
  exact (isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))

private lemma unitSquare2D_nonempty :
    ({x : EuclideanSpace ℝ (Fin 2) | ∀ k, x k ∈ Set.Ioo (0 : ℝ) 1}).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ (1 / 2 : ℝ)), fun _ ↦ by norm_num⟩

private lemma unitSquare2D_volume :
    MeasureTheory.volume
      ({x : EuclideanSpace ℝ (Fin 2) | ∀ k, x k ∈ Set.Ioo (0 : ℝ) 1}) = 1 := by
  have hpre :
      ({x : EuclideanSpace ℝ (Fin 2) | ∀ k, x k ∈ Set.Ioo (0 : ℝ) 1}) =
        WithLp.ofLp ⁻¹' Set.univ.pi (fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1) := by
    ext x
    simp [Set.mem_pi]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi]
  simp [Real.volume_Ioo]

private lemma const_helmholtz_sol {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hvol : MeasureTheory.volume Ω ≠ ⊤) (cn cg lam cu : ℝ) (heq : lam * (cn * cu) = cg) :
    IsHelmholtzSol Ω (fun _ ↦ cn) (fun _ ↦ cg) lam (fun _ ↦ cu) := by
  refine (isHelmholtzSol_def _ _ _ _ _).mpr ⟨MeasureTheory.integrableOn_const hvol, ?_,
    MeasureTheory.integrableOn_const hvol, fun v _ ↦ ?_⟩
  · have hfd : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ cu) = 0 := fderiv_const cu
    rw [hfd]
    exact MeasureTheory.integrableOn_zero
  · have hdir : dirichletInnerND Ω v (fun _ ↦ cu) = 0 := by
      rw [dirichletInnerND_def]
      have hfd : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ cu) = 0 := fderiv_const cu
      simp [hfd]
    rw [hdir, zero_add, l2InnerND_def, l2InnerND_def]
    have hl : (∫ x in Ω, (cn * v x) * cu) = (cn * cu) * ∫ x in Ω, v x := by
      calc
        (∫ x in Ω, (cn * v x) * cu) = ∫ x in Ω, (cn * cu) * v x :=
          MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
        _ = (cn * cu) * ∫ x in Ω, v x := MeasureTheory.integral_const_mul _ _
    rw [hl, MeasureTheory.integral_mul_const, ← mul_assoc, heq]
    ring

private lemma const_helmholtz_du_pde {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (cn lam₀ cu cdu : ℝ) (heq : lam₀ * (cn * cdu) = -(cn * cu))
    (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    dirichletInnerND Ω v (fun _ ↦ cdu) +
        lam₀ * l2InnerND Ω (fun x ↦ cn * v x) (fun _ ↦ cdu) =
      -l2InnerND Ω (fun x ↦ cn * v x) (fun _ ↦ cu) := by
  have hdir : dirichletInnerND Ω v (fun _ ↦ cdu) = 0 := by
    rw [dirichletInnerND_def]
    have hfd : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ cdu) = 0 := fderiv_const cdu
    simp [hfd]
  rw [hdir, zero_add, l2InnerND_def, l2InnerND_def]
  have hl : (∫ x in Ω, (cn * v x) * cdu) = (cn * cdu) * ∫ x in Ω, v x := by
    calc
      (∫ x in Ω, (cn * v x) * cdu) = ∫ x in Ω, (cn * cdu) * v x :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
      _ = (cn * cdu) * ∫ x in Ω, v x := MeasureTheory.integral_const_mul _ _
  have hr : (∫ x in Ω, (cn * v x) * cu) = (cn * cu) * ∫ x in Ω, v x := by
    calc
      (∫ x in Ω, (cn * v x) * cu) = ∫ x in Ω, (cn * cu) * v x :=
        MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
      _ = (cn * cu) * ∫ x in Ω, v x := MeasureTheory.integral_const_mul _ _
  rw [hl, hr, ← mul_assoc, heq, neg_mul]

private lemma const_l2InnerND {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hvol : MeasureTheory.volume Ω = 1) (a b : ℝ) :
    l2InnerND Ω (fun _ ↦ a) (fun _ ↦ b) = a * b := by
  rw [l2InnerND_def, MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, hvol]
  simp [smul_eq_mul]

private lemma const_dirichletInnerND {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (a b : ℝ) :
    dirichletInnerND Ω (fun _ ↦ a) (fun _ ↦ b) = 0 := by
  rw [dirichletInnerND_def]
  have hfd : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin d) ↦ a) = 0 := fderiv_const a
  simp [hfd]

private lemma const_counterexample_data (cn cg u0 u1 du0 du1 F0 F1 dF0 dF1 : ℝ)
    (hu0 : 1 * (cn * u0) = cg) (hu1 : 2 * (cn * u1) = cg)
    (hdu0 : 1 * (cn * du0) = -(cn * u0)) (hdu1 : 2 * (cn * du1) = -(cn * u1))
    (hF0eq : F0 = cg * u0) (hF1eq : F1 = cg * u1)
    (hdF0eq : dF0 = cg * du0) (hdF1eq : dF1 = cg * du1) :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ k, x k ∈ Set.Ioo (0 : ℝ) 1}
    let n : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ cn
    let g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ cg
    let lam : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    let u : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i _ _ ↦ if i = 0 then u0 else u1
    let du : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i _ _ ↦ if i = 0 then du0 else du1
    let F : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun i _ _ ↦ if i = 0 then F0 else F1
    let dF : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun i _ _ ↦ if i = 0 then dF0 else dF1
    Function.Injective lam ∧
      (∀ i r, IsHelmholtzSol Ω n (g r) (lam i) (u i r)) ∧
      (∀ i, F i = mimoTransfer Ω g (u i)) ∧
      (∀ i r s, dF i r s = l2InnerND Ω (g r) (du i s)) ∧
      (helmholtzBlockStiff Ω u = mimoDataStiffMatrix lam F dF) ∧
      (∀ i j, helmholtzBlockStiff Ω u (i, 0) (j, 0) +
        lam j * helmholtzBlockMass Ω n u (i, 0) (j, 0) = mimoTransfer Ω g (u i) 0 0) := by
  intro Ω n g lam u du F dF
  have hvol1 : MeasureTheory.volume Ω = 1 := unitSquare2D_volume
  have hvol : MeasureTheory.volume Ω ≠ ⊤ := by rw [hvol1]; simp
  have hinj : Function.Injective lam := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [lam] at hab ⊢
  have hsol : ∀ i r, IsHelmholtzSol Ω n (g r) (lam i) (u i r) := fun i r ↦ by
    fin_cases i
    · exact const_helmholtz_sol hvol cn cg 1 u0 hu0
    · exact const_helmholtz_sol hvol cn cg 2 u1 hu1
  have hF : ∀ i, F i = mimoTransfer Ω g (u i) := fun i ↦ by
    ext r s
    fin_cases i
    · simp [F, u, g, mimoTransfer_apply, const_l2InnerND hvol1, hF0eq]
    · simp [F, u, g, mimoTransfer_apply, const_l2InnerND hvol1, hF1eq]
  have hdF : ∀ i r s, dF i r s = l2InnerND Ω (g r) (du i s) := fun i r s ↦ by
    fin_cases i
    · simp [dF, du, g, const_l2InnerND hvol1, hdF0eq]
    · simp [dF, du, g, const_l2InnerND hvol1, hdF1eq]
  have hdu_reg : ∀ i s, MeasureTheory.IntegrableOn (du i s) Ω ∧
      MeasureTheory.IntegrableOn (fderiv ℝ (du i s)) Ω := fun i s ↦ by
    refine ⟨?_, ?_⟩
    · fin_cases i
      · exact MeasureTheory.integrableOn_const hvol
      · exact MeasureTheory.integrableOn_const hvol
    · have hfd : fderiv ℝ (du i s) = 0 := by
        dsimp only [du]
        split_ifs <;> exact fderiv_const _
      rw [hfd]
      exact MeasureTheory.integrableOn_zero
  have hdu_pde : ∀ i s v,
      (MeasureTheory.IntegrableOn v Ω ∧
        MeasureTheory.IntegrableOn (fderiv ℝ v) Ω ∧
        MeasureTheory.IntegrableOn (fun x ↦ n x * (v x * du i s x)) Ω) →
      dirichletInnerND Ω v (du i s) + lam i * l2InnerND Ω (fun x ↦ n x * v x) (du i s) =
        -l2InnerND Ω (fun x ↦ n x * v x) (u i s) := fun i s v _ ↦ by
    fin_cases i
    · exact const_helmholtz_du_pde cn 1 u0 du0 hdu0 v
    · exact const_helmholtz_du_pde cn 2 u1 du1 hdu1 v
  have hint_u : ∀ i j r s,
      MeasureTheory.IntegrableOn (fun x ↦ n x * (u i r x * u j s x)) Ω := fun i j r s ↦ by
    dsimp only [n, u]
    split_ifs <;> exact MeasureTheory.integrableOn_const hvol
  have hint_du : ∀ i r s,
      MeasureTheory.IntegrableOn (fun x ↦ n x * (u i r x * du i s x)) Ω := fun i r s ↦ by
    dsimp only [n, u, du]
    split_ifs <;> exact MeasureTheory.integrableOn_const hvol
  exact ⟨hinj, hsol, hF, hdF,
    helmholtzBlockStiff_eq_mimoDataStiffMatrix Ω hinj hsol hF hdu_reg hdu_pde hint_u hint_du hdF,
    fun i j ↦ helmholtz_stiff_add_mul_mass_left Ω hsol hint_u i j 0 0⟩

/-- Counterexample to the printed Helmholtz stiffness formula `HblockSM` on the open unit square
$\Omega = (0, 1)^2 \subset \mathbb{R}^2$ with $n \equiv 1$, $g \equiv 1$, $\lambda_0 = 1$,
$\lambda_1 = 2$, $u_0 \equiv 1$, and $u_1 \equiv 1/2$: the spurious $+\langle U_0, U_1 \rangle =
1/2$ term violates $S_{01} + \lambda_1 M_{01} = F(\lambda_0)$ and disagrees with
`mimoDataStiffMatrix`, while `helmholtzBlockStiff` satisfies both identically. -/
theorem helmholtz_printed_stiff_counterexample :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ k, x k ∈ Set.Ioo (0 : ℝ) 1}
    let n : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
    let lam : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    let u : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i _ _ ↦ if i = 0 then 1 else (1 / 2 : ℝ)
    let du : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i _ _ ↦ if i = 0 then -1 else (-1 / 4 : ℝ)
    let F : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun i _ _ ↦ if i = 0 then 1 else (1 / 2 : ℝ)
    let dF : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun i _ _ ↦ if i = 0 then -1 else (-1 / 4 : ℝ)
    IsOpen Ω ∧ Ω.Nonempty ∧ Function.Injective lam ∧
      (∀ i r, IsHelmholtzSol Ω n (g r) (lam i) (u i r)) ∧
      (∀ i, F i = mimoTransfer Ω g (u i)) ∧
      (∀ i r s, dF i r s = l2InnerND Ω (g r) (du i s)) ∧
      (helmholtzPrintedBlockStiff Ω u (0, 0) (1, 0) = (1 / 2 : ℝ)) ∧
      (helmholtzPrintedBlockStiff Ω u (0, 0) (1, 0) +
        lam 1 * helmholtzBlockMass Ω n u (0, 0) (1, 0) ≠
          mimoTransfer Ω g (u 0) 0 0) ∧
      (helmholtzPrintedBlockStiff Ω u (0, 0) (1, 0) ≠
        mimoDataStiffMatrix lam F dF (0, 0) (1, 0)) ∧
      (helmholtzBlockStiff Ω u (0, 0) (1, 0) +
        lam 1 * helmholtzBlockMass Ω n u (0, 0) (1, 0) =
          mimoTransfer Ω g (u 0) 0 0) ∧
      (helmholtzBlockStiff Ω u = mimoDataStiffMatrix lam F dF) := by
  intro Ω n g lam u du F dF
  have hdata := const_counterexample_data 1 1 1 (1 / 2) (-1) (-1 / 4) 1 (1 / 2) (-1) (-1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hvol1 : MeasureTheory.volume Ω = 1 := unitSquare2D_volume
  have hprint : helmholtzPrintedBlockStiff Ω u (0, 0) (1, 0) = (1 / 2 : ℝ) := by
    simp [helmholtzPrintedBlockStiff_apply, u, const_dirichletInnerND Ω, const_l2InnerND hvol1]
  have hM01 : helmholtzBlockMass Ω n u (0, 0) (1, 0) = (1 / 2 : ℝ) := by
    simp [helmholtzBlockMass_apply, n, u, const_l2InnerND hvol1]
  have hF0 : mimoTransfer Ω g (u 0) 0 0 = 1 := by
    simp [mimoTransfer_apply, g, u, const_l2InnerND hvol1]
  have hdata01 : mimoDataStiffMatrix lam F dF (0, 0) (1, 0) = 0 := by
    rw [← hdata.2.2.2.2.1, helmholtzBlockStiff_apply]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    exact const_dirichletInnerND _ _ _
  refine ⟨unitSquare2D_isOpen, unitSquare2D_nonempty, hdata.1, hdata.2.1, hdata.2.2.1,
    hdata.2.2.2.1, hprint, ?_, ?_, hdata.2.2.2.2.2 0 1, hdata.2.2.2.2.1⟩
  · rw [hprint, hM01, hF0]
    norm_num [lam]
  · rw [hprint, hdata01]
    norm_num

/-- Second concrete counterexample to the printed Helmholtz stiffness formula `HblockSM` with
non-unit coefficient $n \equiv 2$ and source $g \equiv 3$ on $\Omega = (0, 1)^2 \subset
\mathbb{R}^2$, showing that on the diagonal block entry the spurious
$+\langle U_0, U_0 \rangle = 9/4$ term violates $S_{00} + \lambda_0 M_{00} = F(\lambda_0)$
and disagrees with `mimoDataStiffMatrix`, while `helmholtzBlockStiff` matches both. -/
theorem helmholtz_printed_stiff_counterexample_nonunit :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ k, x k ∈ Set.Ioo (0 : ℝ) 1}
    let n : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 2
    let g : Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 3
    let lam : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
    let u : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i _ _ ↦ if i = 0 then (3 / 2 : ℝ) else (3 / 4 : ℝ)
    let du : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i _ _ ↦ if i = 0 then (-3 / 2 : ℝ) else (-3 / 8 : ℝ)
    let F : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun i _ _ ↦ if i = 0 then (9 / 2 : ℝ) else (9 / 4 : ℝ)
    let dF : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      fun i _ _ ↦ if i = 0 then (-9 / 2 : ℝ) else (-9 / 8 : ℝ)
    (∀ i r, IsHelmholtzSol Ω n (g r) (lam i) (u i r)) ∧
      (∀ i, F i = mimoTransfer Ω g (u i)) ∧
      (∀ i r s, dF i r s = l2InnerND Ω (g r) (du i s)) ∧
      (helmholtzPrintedBlockStiff Ω u (0, 0) (0, 0) = (9 / 4 : ℝ)) ∧
      (helmholtzPrintedBlockStiff Ω u (0, 0) (0, 0) +
        lam 0 * helmholtzBlockMass Ω n u (0, 0) (0, 0) ≠
          mimoTransfer Ω g (u 0) 0 0) ∧
      (helmholtzPrintedBlockStiff Ω u (0, 0) (0, 0) ≠
        mimoDataStiffMatrix lam F dF (0, 0) (0, 0)) ∧
      (helmholtzBlockStiff Ω u (0, 0) (0, 0) +
        lam 0 * helmholtzBlockMass Ω n u (0, 0) (0, 0) =
          mimoTransfer Ω g (u 0) 0 0) ∧
      (helmholtzBlockStiff Ω u = mimoDataStiffMatrix lam F dF) := by
  intro Ω n g lam u du F dF
  have hdata := const_counterexample_data 2 3 (3 / 2) (3 / 4) (-3 / 2) (-3 / 8)
    (9 / 2) (9 / 4) (-9 / 2) (-9 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hvol1 : MeasureTheory.volume Ω = 1 := unitSquare2D_volume
  have hprint : helmholtzPrintedBlockStiff Ω u (0, 0) (0, 0) = (9 / 4 : ℝ) := by
    simp [helmholtzPrintedBlockStiff_apply, u, const_dirichletInnerND Ω, const_l2InnerND hvol1]
    norm_num
  have hM00 : helmholtzBlockMass Ω n u (0, 0) (0, 0) = (9 / 2 : ℝ) := by
    have hmul : (fun x ↦ n x * u 0 0 x) = fun _ ↦ (3 : ℝ) := by
      ext; norm_num [n, u]
    rw [helmholtzBlockMass_apply, hmul]
    simp only [u, Fin.isValue, ↓reduceIte]
    rw [const_l2InnerND hvol1]
    norm_num
  have hF0 : mimoTransfer Ω g (u 0) 0 0 = (9 / 2 : ℝ) := by
    simp [mimoTransfer_apply, g, u, const_l2InnerND hvol1]
    norm_num
  have hdata00 : mimoDataStiffMatrix lam F dF (0, 0) (0, 0) = 0 := by
    rw [← hdata.2.2.2.2.1, helmholtzBlockStiff_apply]
    simp only [Fin.isValue, ↓reduceIte]
    exact const_dirichletInnerND _ _ _
  refine ⟨hdata.2.1, hdata.2.2.1, hdata.2.2.2.1, hprint, ?_, ?_, hdata.2.2.2.2.2 0 0,
    hdata.2.2.2.2.1⟩
  · rw [hprint, hM00, hF0]
    norm_num [lam]
  · rw [hprint, hdata00]
    norm_num

/-! ### 3. Helmholtz Lippmann-Schwinger Equation and Regularized LSL Forward Operator -/

/-- Exact MIMO Helmholtz Lippmann-Schwinger integral equation: for background coefficient
$n_0 \equiv 1$ and perturbed coefficient $n$,
$F_0(\lambda) - F(\lambda) = \lambda \int_\Omega U_0^*(x, \lambda)(n(x) - 1) U(x, \lambda)\,dx$.
-/
theorem helmholtz_lippmann_schwinger {d K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {n : EuclideanSpace ℝ (Fin d) → ℝ} {g u0 up : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : ℝ}
    (hsol0 : ∀ r, IsHelmholtzSol Ω (fun _ ↦ 1) (g r) lam (u0 r))
    (hsolp : ∀ r, IsHelmholtzSol Ω n (g r) lam (up r))
    (hint00 : ∀ r s, MeasureTheory.IntegrableOn (fun x ↦ u0 r x * u0 s x) Ω)
    (hint0p : ∀ r s, MeasureTheory.IntegrableOn (fun x ↦ u0 r x * up s x) Ω)
    (hintn : ∀ r s, MeasureTheory.IntegrableOn (fun x ↦ n x * (u0 r x * up s x)) Ω) :
    mimoTransfer Ω g u0 - mimoTransfer Ω g up =
      lam • Matrix.of fun r s ↦ ∫ x in Ω, u0 r x * (n x - 1) * up s x := by
  have hsym0 := helmholtzTransfer_isSymm Ω hsol0 (fun r s ↦ by
    simpa only [one_mul] using hint00 r s)
  ext r s
  have h0_sr : mimoTransfer Ω g u0 r s = mimoTransfer Ω g u0 s r := by
    simpa only [Matrix.transpose_apply] using congrFun (congrFun hsym0.eq s) r
  rw [Matrix.sub_apply, h0_sr, mimoTransfer_apply, mimoTransfer_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  have hr0 := (isHelmholtzSol_def _ _ _ _ _).mp (hsol0 r)
  have hsp := (isHelmholtzSol_def _ _ _ _ _).mp (hsolp s)
  have h1 := hr0.2.2.2 (up s) ⟨hsp.1, hsp.2.1, by
    simpa only [one_mul, mul_comm (up s _) (u0 r _)] using hint0p r s⟩
  have h2 := hsp.2.2.2 (u0 r) ⟨hr0.1, hr0.2.1, hintn r s⟩
  have hsub_eq :
      l2InnerND Ω (fun x ↦ n x * u0 r x) (up s) -
          l2InnerND Ω (fun x ↦ (1 : ℝ) * up s x) (u0 r) =
        ∫ x in Ω, u0 r x * (n x - 1) * up s x := by
    rw [l2InnerND_def, l2InnerND_def]
    have hi1 : MeasureTheory.Integrable (fun x ↦ (n x * u0 r x) * up s x)
        (MeasureTheory.volume.restrict Ω) := by
      have heq : (fun x ↦ (n x * u0 r x) * up s x) = fun x ↦ n x * (u0 r x * up s x) := by
        ext x; ring
      exact heq ▸ hintn r s
    have hi2 : MeasureTheory.Integrable (fun x ↦ ((1 : ℝ) * up s x) * u0 r x)
        (MeasureTheory.volume.restrict Ω) := by
      have heq : (fun x ↦ ((1 : ℝ) * up s x) * u0 r x) = fun x ↦ u0 r x * up s x := by
        ext x; ring
      exact heq ▸ hint0p r s
    rw [← MeasureTheory.integral_sub hi1 hi2]
    exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
  rw [l2InnerND_symm Ω (g s) (u0 r), l2InnerND_symm Ω (g r) (up s), ← h1, ← h2,
    dirichletInnerND_symm Ω (up s) (u0 r)]
  calc
    dirichletInnerND Ω (u0 r) (up s) + lam * l2InnerND Ω (fun x ↦ n x * u0 r x) (up s) -
        (dirichletInnerND Ω (u0 r) (up s) +
          lam * l2InnerND Ω (fun x ↦ (1 : ℝ) * up s x) (u0 r))
      = lam * (l2InnerND Ω (fun x ↦ n x * u0 r x) (up s) -
          l2InnerND Ω (fun x ↦ (1 : ℝ) * up s x) (u0 r)) := by ring
    _ = lam * ∫ x in Ω, u0 r x * (n x - 1) * up s x := by rw [hsub_eq]

/-- Linearized MIMO Helmholtz Lippmann-Schwinger-Lanczos forward operator mapping a contrast
perturbation $\delta n = n - 1$ to the $m$-tuple of $K \times K$ residual matrices
$\left(\lambda_j \int_\Omega U_0^*(x, \lambda_j) \, \delta n(x) \,
\mathbf{U}(x, \lambda_j)\,dx\right)_{j=1}^m$. -/
noncomputable def helmholtzLslForward {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : Fin m → ℝ) (u0 uApprox : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (dn : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin m) : Matrix (Fin K) (Fin K) ℝ :=
  lam j • Matrix.of fun r s ↦ ∫ x in Ω, u0 j r x * dn x * uApprox j s x

theorem helmholtzLslForward_def {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : Fin m → ℝ) (u0 uApprox : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (dn : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin m) :
    helmholtzLslForward Ω lam u0 uApprox dn j =
      lam j • Matrix.of fun r s ↦ ∫ x in Ω, u0 j r x * dn x * uApprox j s x := by
  simp [helmholtzLslForward]

@[simp]
theorem helmholtzLslForward_apply {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : Fin m → ℝ) (u0 uApprox : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (dn : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin m) (r s : Fin K) :
    helmholtzLslForward Ω lam u0 uApprox dn j r s =
      lam j * ∫ x in Ω, u0 j r x * dn x * uApprox j s x := by
  simp [helmholtzLslForward]

theorem helmholtzLslForward_eq_smul_mimoLslForward {d m K : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (lam : Fin m → ℝ)
    (u0 uApprox : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (dn : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin m) :
    helmholtzLslForward Ω lam u0 uApprox dn j =
      lam j • mimoLslForward Ω u0 uApprox dn j := by
  ext r s
  simp [helmholtzLslForward_apply, mimoLslForward_apply]

/-- Additivity of `helmholtzLslForward` in the contrast perturbation $\delta n = n - 1$. -/
theorem helmholtzLslForward_add {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : Fin m → ℝ) (u0 uApprox : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    {dn₁ dn₂ : EuclideanSpace ℝ (Fin d) → ℝ} (j : Fin m)
    (h1 : ∀ r s, MeasureTheory.IntegrableOn (fun x ↦ u0 j r x * dn₁ x * uApprox j s x) Ω)
    (h2 : ∀ r s, MeasureTheory.IntegrableOn (fun x ↦ u0 j r x * dn₂ x * uApprox j s x) Ω) :
    helmholtzLslForward Ω lam u0 uApprox (dn₁ + dn₂) j =
      helmholtzLslForward Ω lam u0 uApprox dn₁ j +
        helmholtzLslForward Ω lam u0 uApprox dn₂ j := by
  ext r s
  simp only [helmholtzLslForward_apply, Pi.add_apply, Matrix.add_apply]
  have hsplit : (fun x ↦ u0 j r x * (dn₁ x + dn₂ x) * uApprox j s x) =
      fun x ↦ u0 j r x * dn₁ x * uApprox j s x + u0 j r x * dn₂ x * uApprox j s x := by
    ext x; ring
  rw [hsplit, MeasureTheory.integral_add (h1 r s) (h2 r s), mul_add]

/-- Homogeneous scaling of `helmholtzLslForward` in the contrast perturbation $\delta n = n - 1$.
-/
theorem helmholtzLslForward_smul {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (lam : Fin m → ℝ) (u0 uApprox : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : ℝ) (dn : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin m) :
    helmholtzLslForward Ω lam u0 uApprox (c • dn) j =
      c • helmholtzLslForward Ω lam u0 uApprox dn j := by
  ext r s
  simp only [helmholtzLslForward_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  have hfactor : (fun x ↦ u0 j r x * (c * dn x) * uApprox j s x) =
      fun x ↦ c * (u0 j r x * dn x * uApprox j s x) := by
    ext x; ring
  rw [hfactor, MeasureTheory.integral_const_mul]
  ring

/-- Exact reproduction of the Helmholtz Lippmann-Schwinger transfer difference by
`helmholtzLslForward` when the approximate internal snapshots $\mathbf{U}$ coincide with the exact
perturbed solutions $U$. -/
theorem helmholtzLslForward_exact {d m K : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {n : EuclideanSpace ℝ (Fin d) → ℝ} {g : Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    {lam : Fin m → ℝ} {u0 up : Fin m → Fin K → EuclideanSpace ℝ (Fin d) → ℝ}
    (j : Fin m)
    (hsol0 : ∀ r, IsHelmholtzSol Ω (fun _ ↦ 1) (g r) (lam j) (u0 j r))
    (hsolp : ∀ r, IsHelmholtzSol Ω n (g r) (lam j) (up j r))
    (hint00 : ∀ r s, MeasureTheory.IntegrableOn (fun x ↦ u0 j r x * u0 j s x) Ω)
    (hint0p : ∀ r s, MeasureTheory.IntegrableOn (fun x ↦ u0 j r x * up j s x) Ω)
    (hintn : ∀ r s, MeasureTheory.IntegrableOn (fun x ↦ n x * (u0 j r x * up j s x)) Ω) :
    mimoTransfer Ω g (u0 j) - mimoTransfer Ω g (up j) =
      helmholtzLslForward Ω lam u0 up (fun x ↦ n x - 1) j :=
  helmholtz_lippmann_schwinger Ω hsol0 hsolp hint00 hint0p hintn

end

end Papers.arxiv_2311_16367
