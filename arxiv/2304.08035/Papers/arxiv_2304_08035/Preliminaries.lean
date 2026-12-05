module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhankar Mondal, M. Thamban Nair, "A
   source identification problem in a bi-parabolic equation: convergence rates and some optimal
   results", arXiv:2304.08035 (v1), https://arxiv.org/abs/2304.08035v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Spectral.DiagonalFredholm
public import PaperLib.Analysis.Spectral.DirichletWeylBounds

import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Preliminaries for Source Identification in a Bi-Parabolic Equation

Formalization of Sections 1–2 (Preliminaries) of Subhankar Mondal and M. Thamban Nair,
*A source identification problem in a bi-parabolic equation: convergence rates and some optimal
results* (`arXiv:2304.08035v1`).

## Main declarations

- **Dirichlet Laplacian eigensystem and domain witnesses**: `L2Space`,
  `IsDirichletLaplacianEigensystem`, `exists_isDirichletLaplacianEigensystem`,
  `nonempty_unitSquareDomain`, `isBounded_unitSquareDomain`, `unitSquareDomain_eigval_zero_eq`,
  `exists_unitSquareDomain_eigensystem`.
- **Spectral Sobolev scale $\mathbb{H}_p$ bridges**: `memHilbertScale_zero`,
  `hilbertScaleNorm_zero`, `hilbertScaleSubmodule_zero`,
  `IsDirichletLaplacianEigensystem.hilbertScaleNorm_sq`,
  `IsDirichletLaplacianEigensystem.norm_le_hilbertScaleNorm`.
- **Supremum norm of $\psi$, modal kernel $\mu_n(t)$, and second-order modal ODE**: `psiSupNorm`,
  `modalKernel`, `modalKernelDeriv`, `modalEigenvalue`, `integral_exp_neg_mul_sub`,
  `abs_modalKernel_le`, `abs_modalEigenvalue_le`, `tendsto_modalEigenvalue_zero`,
  `bddAbove_abs_modalEigenvalue`, `hasDerivAt_modalKernel`, `hasDerivAt_modalKernelDeriv`,
  `modalKernel_second_order_ode`.
- **Bi-parabolic mild solution, forward operator $\mathbb{T}$, and Picard solvability**:
  `forwardMildSolution`, `continuousOn_forwardMildSolution`, `forwardOp`,
  `isCompactOperator_forwardOp`, `isSelfAdjoint_forwardOp`, `hasEigenvalue_forwardOp_iff`,
  `injective_forwardOp`, `mem_range_forwardOp_iff`, `existsUnique_forwardOp_eq_of_summable`.
- **Calculus bounds**: `strictAntiOn_oneAddMulExpNeg`, `oneAddMulExpNeg_le`,
  `oneAddMulExpNeg_lt_one`, `etaAlphaBP`, `etaAlphaBP_le`, `isMaxOn_etaAlphaBP`.

## Source correspondence

Corresponds to compiled `main.tex` (`arXiv:2304.08035v1`),
Sections 1–2 (lines 174–335):
- `\eqref{eigen_value_Laplacian}`: `IsDirichletLaplacianEigensystem`,
  `exists_isDirichletLaplacianEigensystem`, `exists_unitSquareDomain_eigensystem`.
- Spectral Sobolev scale $\mathbb{H}_p$: `HilbertBasis.MemHilbertScale`,
  `HilbertBasis.hilbertScaleNorm`, `memHilbertScale_zero`, `hilbertScaleNorm_zero`,
  `hilbertScaleSubmodule_zero`.
- `\eqref{sol_rep_exact_biparabolic}`, `\eqref{ev-t}`, `\eqref{ev}`, `\eqref{op-eq}`,
  `\eqref{cpt-op}`, `\eqref{bound_for_int_e_psi}`: `psiSupNorm`, `modalKernel`,
  `modalEigenvalue`, `integral_exp_neg_mul_sub`, `abs_modalKernel_le`, `abs_modalEigenvalue_le`,
  `tendsto_modalEigenvalue_zero`, `forwardMildSolution`, `continuousOn_forwardMildSolution`,
  `forwardOp`, `isCompactOperator_forwardOp`, `isSelfAdjoint_forwardOp`,
  `hasEigenvalue_forwardOp_iff`.
- `\eqref{rep_f_intermsof_h}`: `injective_forwardOp`, `repr_eq_div_of_forwardOp_eq`,
  `mem_range_forwardOp_iff`, `existsUnique_forwardOp_eq_of_summable`.
- Lemma 2.1: `strictAntiOn_oneAddMulExpNeg`, `oneAddMulExpNeg_le`,
  `etaAlphaBP`, `etaAlphaBP_le`, `isMaxOn_etaAlphaBP`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_08035

open Bornology DirichletLaplacian Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

/-! ### 1. PDE Domain and Dirichlet Laplacian Eigensystem -/

section Eigensystem

/-- The real Hilbert space $L^2(\Omega)$ with respect to Lebesgue volume restricted to an open
domain $\Omega \subseteq \mathbb{R}^d$. -/
abbrev L2Space {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) : Type _ :=
  Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

/-- A Dirichlet Laplacian eigensystem on an open domain $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$):
an orthonormal Hilbert basis `(basis n)` of $L^2(\Omega)$ represented by weak eigenfunctions
`u n ∈ H¹₀(Ω)` with positive nondecreasing eigenvalues `κ n → ∞` exhausting the Dirichlet
spectrum of $-\Delta$. -/
structure IsDirichletLaplacianEigensystem {d : ℕ} [NeZero d]
    (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))))
    (κ : ℕ → ℝ) (u : ℕ → W1p0 volume Ω 2) : Prop where
  /-- Positivity of the principal Dirichlet eigenvalue `κ 0`. -/
  eigval_zero_pos : 0 < κ 0
  /-- Monotonicity of the eigenvalue sequence `κ`. -/
  eigval_mono : Monotone κ
  /-- Divergence of the eigenvalue sequence `κ k → +∞`. -/
  eigval_tendsto : Tendsto κ atTop atTop
  /-- Each basis element `basis k` is the $L^2(\Omega)$ value of `u k ∈ H¹₀(Ω)`. -/
  value_eq : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k
  /-- Weak Dirichlet eigenvalue equation `∫_Ω ⟪∇u_k, ∇v⟫ = κ_k ⟪basis k, v⟫_{L²(Ω)}`. -/
  weak_eig_eq : ∀ (k : ℕ) (v : W1p0 volume Ω 2),
    energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Ω 2) (v : W1p volume Ω 2) =
      κ k * ⟪basis k, W1p.value (v : W1p volume Ω 2)⟫_ℝ
  /-- Exhaustion of the Dirichlet spectrum of $-\Delta$ by the sequence `κ`. -/
  spectrum_exhaust : ∀ κ' : ℝ, IsDirichletEigenvalue volume Ω (fun _ ↦ 1) 0 0 κ' ↔ ∃ k, κ k = κ'

/-- Every eigenvalue in a Dirichlet Laplacian eigensystem is strictly positive. -/
theorem IsDirichletLaplacianEigensystem.eigval_pos {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {basis : HilbertBasis ℕ ℝ (L2Space Ω)}
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (h : IsDirichletLaplacianEigensystem Ω basis κ u) (k : ℕ) : 0 < κ k :=
  lt_of_lt_of_le h.eigval_zero_pos (h.eigval_mono (Nat.zero_le k))

/-- Every eigenvalue in a Dirichlet Laplacian eigensystem is nonnegative. -/
theorem IsDirichletLaplacianEigensystem.eigval_nonneg {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {basis : HilbertBasis ℕ ℝ (L2Space Ω)}
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (h : IsDirichletLaplacianEigensystem Ω basis κ u) (k : ℕ) : 0 ≤ κ k :=
  (h.eigval_pos k).le

/-- Every eigenvalue in a Dirichlet Laplacian eigensystem is nonzero. -/
theorem IsDirichletLaplacianEigensystem.eigval_ne_zero {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {basis : HilbertBasis ℕ ℝ (L2Space Ω)}
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (h : IsDirichletLaplacianEigensystem Ω basis κ u) (k : ℕ) : κ k ≠ 0 :=
  (h.eigval_pos k).ne'

/-- Variational identification `dirichletVariationalEigenvalue Ω (k + 1) = κ k` for any Dirichlet
Laplacian eigensystem. -/
theorem IsDirichletLaplacianEigensystem.eigval_eq_variational {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} {basis : HilbertBasis ℕ ℝ (L2Space Ω)}
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (h : IsDirichletLaplacianEigensystem Ω basis κ u) (k : ℕ) :
    dirichletVariationalEigenvalue Ω (k + 1) = κ k :=
  dirichletVariationalEigenvalue_succ_eq_of_hilbertBasis basis h.eigval_mono h.value_eq
    h.weak_eig_eq k

/-- Existence of a Dirichlet Laplacian eigensystem on any nonempty bounded open domain
$\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$). -/
theorem exists_isDirichletLaplacianEigensystem {d : ℕ} [NeZero d]
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hOmega_ne : (Ω : Set (EuclideanSpace ℝ (Fin d))).Nonempty)
    (hOmega_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    ∃ (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (u : ℕ → W1p0 volume Ω 2),
      IsDirichletLaplacianEigensystem Ω basis κ u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  refine (exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone
    hOmega_bdd hOmega_ne).elim fun basis h ↦ h.elim fun κ h ↦ h.elim fun u h ↦ ?_
  have hval : ∀ k, W1p.value (u k : W1p volume Ω 2) = basis k := h.2.2.2.2.1
  refine ⟨basis, κ, u, ⟨h.1, h.2.1, h.2.2.1, hval, fun k v ↦ ?_, h.2.2.2.2.2.2⟩⟩
  simpa only [hval k] using h.2.2.2.2.2.1 k v

/-- The planar unit square `unitSquareDomain = (0, 1)²` is nonempty. -/
theorem nonempty_unitSquareDomain :
    (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  rw [unitSquareDomain_def, nonempty_openBox_iff]
  intro _
  exact zero_lt_one

/-- The planar unit square `unitSquareDomain = (0, 1)²` is bounded. -/
theorem isBounded_unitSquareDomain :
    IsBounded (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [unitSquareDomain_def]
  exact isBounded_openBox _ _

/-- On `unitSquareDomain`, the principal eigenvalue of any Dirichlet Laplacian eigensystem equals
$2\pi^2$. -/
theorem unitSquareDomain_eigval_zero_eq
    {basis : HilbertBasis ℕ ℝ (L2Space unitSquareDomain)} {κ : ℕ → ℝ}
    {u : ℕ → W1p0 volume unitSquareDomain 2}
    (h : IsDirichletLaplacianEigensystem unitSquareDomain basis κ u) :
    κ 0 = 2 * Real.pi ^ 2 := by
  rw [← h.eigval_eq_variational 0, zero_add, dirichletVariationalEigenvalue_unitSquareDomain_one]

/-- Concrete non-vacuity witness: `unitSquareDomain = (0, 1)²` admits a Dirichlet Laplacian
eigensystem with `0 < κ 0` and `κ 0 = 2 * π²`. -/
theorem exists_unitSquareDomain_eigensystem :
    ∃ (basis : HilbertBasis ℕ ℝ (L2Space unitSquareDomain))
      (κ : ℕ → ℝ) (u : ℕ → W1p0 volume unitSquareDomain 2),
      IsDirichletLaplacianEigensystem unitSquareDomain basis κ u ∧
      0 < κ 0 ∧ κ 0 = 2 * Real.pi ^ 2 := by
  obtain ⟨basis, κ, u, h⟩ :=
    exists_isDirichletLaplacianEigensystem nonempty_unitSquareDomain isBounded_unitSquareDomain
  exact ⟨basis, κ, u, h, h.eigval_zero_pos, unitSquareDomain_eigval_zero_eq h⟩

end Eigensystem

/-! ### 2. Spectral Sobolev Scale $\mathbb{H}_p$ Bridges -/

section SobolevScale

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Every function in $L^2(\Omega)$ belongs to the order-zero spectral Sobolev scale
$\mathbb{H}_0$. -/
theorem memHilbertScale_zero (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ)
    (φ : L2Space Ω) : basis.MemHilbertScale κ 0 φ :=
  basis.memHilbertScale_zero_exp κ φ

/-- The order-zero spectral Sobolev scale norm coincides with the ambient $L^2(\Omega)$ norm. -/
theorem hilbertScaleNorm_zero (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ)
    (φ : L2Space Ω) : basis.hilbertScaleNorm κ 0 φ = ‖φ‖ :=
  basis.hilbertScaleNorm_zero_exp κ φ

/-- The order-zero spectral Sobolev subspace $\mathbb{H}_0$ equals the entire space
$L^2(\Omega)$. -/
theorem hilbertScaleSubmodule_zero (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) :
    basis.hilbertScaleSubmodule κ 0 = ⊤ := by
  ext φ
  simp only [HilbertBasis.mem_hilbertScaleSubmodule, Submodule.mem_top, iff_true]
  exact memHilbertScale_zero basis κ φ

/-- Squared $\mathbb{H}_p$-norm formula in terms of $L^2(\Omega)$ inner products with the
Dirichlet eigenbasis. -/
theorem IsDirichletLaplacianEigensystem.hilbertScaleNorm_sq [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (h : IsDirichletLaplacianEigensystem Ω basis κ u) (p : ℝ) (φ : L2Space Ω) :
    (basis.hilbertScaleNorm κ p φ) ^ 2 = ∑' n, (κ n) ^ (2 * p) * ⟪basis n, φ⟫_ℝ ^ 2 := by
  rw [basis.hilbertScaleNorm_sq h.eigval_nonneg p φ]
  exact tsum_congr fun n ↦ by rw [basis.repr_apply_apply]

/-- Ambient $L^2(\Omega)$ norm bound by the $\mathbb{H}_p$ scale norm for $p \ge 0$. -/
theorem IsDirichletLaplacianEigensystem.norm_le_hilbertScaleNorm [NeZero d]
    {basis : HilbertBasis ℕ ℝ (L2Space Ω)} {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Ω 2}
    (h : IsDirichletLaplacianEigensystem Ω basis κ u) {p : ℝ} (hp : 0 ≤ p)
    {φ : L2Space Ω} (hφ : basis.MemHilbertScale κ p φ) :
    ‖φ‖ ≤ (κ 0) ^ (-p) * basis.hilbertScaleNorm κ p φ :=
  basis.norm_le_mul_hilbertScaleNorm h.eigval_zero_pos (fun n ↦ h.eigval_mono (Nat.zero_le n))
    hp hφ

end SobolevScale

/-! ### 3. Supremum Norm of $\psi$, Modal Kernel $\mu_n(t)$, and Modal ODE -/

section ModalKernel

/-- Supremum norm $\|\psi\|_\infty$ of $\psi : \mathbb{R} \to \mathbb{R}$ on $[0, \tau]$. -/
noncomputable def psiSupNorm (ψ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  sSup ((fun s ↦ |ψ s|) '' Set.Icc 0 τ)

/-- Definitional expansion of `psiSupNorm`. -/
theorem psiSupNorm_def (ψ : ℝ → ℝ) (τ : ℝ) :
    psiSupNorm ψ τ = sSup ((fun s ↦ |ψ s|) '' Set.Icc 0 τ) :=
  rfl

/-- `psiSupNorm ψ τ` is always nonnegative. -/
theorem psiSupNorm_nonneg (ψ : ℝ → ℝ) (τ : ℝ) : 0 ≤ psiSupNorm ψ τ := by
  rw [psiSupNorm_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, hx⟩ ↦ hx ▸ abs_nonneg _

/-- Pointwise bound `|ψ s| ≤ psiSupNorm ψ τ` on $[0, \tau]$ when `ψ` is continuous on $[0, \tau]$.
-/
theorem abs_le_psiSupNorm {ψ : ℝ → ℝ} {τ s : ℝ} (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (hs : s ∈ Set.Icc 0 τ) : |ψ s| ≤ psiSupNorm ψ τ := by
  rw [psiSupNorm_def]
  exact le_csSup (isCompact_Icc.image_of_continuousOn hψ.abs).bddAbove ⟨s, hs, rfl⟩

/-- Upper bound `psiSupNorm ψ τ ≤ M` from `0 ≤ M` and a pointwise bound `|ψ s| ≤ M` on
$[0, \tau]$. -/
theorem psiSupNorm_le {ψ : ℝ → ℝ} {τ M : ℝ} (hM : 0 ≤ M)
    (hψ : ∀ s ∈ Set.Icc 0 τ, |ψ s| ≤ M) : psiSupNorm ψ τ ≤ M := by
  rw [psiSupNorm_def]
  exact Real.sSup_le (fun _ ⟨s, hs, hx⟩ ↦ hx ▸ hψ s hs) hM

/-- The $n$-th bi-parabolic modal kernel
$\mu_n(t) = \int_0^t e^{-\kappa_n (t - s)} (t - s) \psi(s)\,ds$. -/
noncomputable def modalKernel (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (-(κ n * (t - s))) * (t - s) * ψ s

/-- Definitional expansion of `modalKernel`. -/
theorem modalKernel_def (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    modalKernel κ ψ n t =
      ∫ s in (0 : ℝ)..t, Real.exp (-(κ n * (t - s))) * (t - s) * ψ s :=
  rfl

/-- The time derivative of the $n$-th modal kernel:
$\mu_n'(t) = \int_0^t e^{-\kappa_n (t - s)} (1 - \kappa_n (t - s)) \psi(s)\,ds$. -/
noncomputable def modalKernelDeriv (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.exp (-(κ n * (t - s))) * (1 - κ n * (t - s)) * ψ s

/-- Definitional expansion of `modalKernelDeriv`. -/
theorem modalKernelDeriv_def (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (n : ℕ) (t : ℝ) :
    modalKernelDeriv κ ψ n t =
      ∫ s in (0 : ℝ)..t, Real.exp (-(κ n * (t - s))) * (1 - κ n * (t - s)) * ψ s :=
  rfl

/-- The $n$-th eigenvalue of the bi-parabolic forward operator $\mathbb{T}$ at final time $\tau$:
$\mu_n = \mu_n(\tau)$. -/
noncomputable def modalEigenvalue (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ : ℝ) (n : ℕ) : ℝ :=
  modalKernel κ ψ n τ

/-- Definitional expansion of `modalEigenvalue`. -/
theorem modalEigenvalue_def (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ : ℝ) (n : ℕ) :
    modalEigenvalue κ ψ τ n = modalKernel κ ψ n τ :=
  rfl

/-- Exact kernel integral identity: for `0 < lam` and any `t : ℝ`,
$\int_0^t e^{-\lambda (t - s)} (t - s)\,ds = \frac{1 - (1 + t \lambda) e^{-\lambda t}}{\lambda^2}$.
-/
theorem integral_exp_neg_mul_sub {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (-(lam * (t - s))) * (t - s) =
      (1 - (1 + t * lam) * Real.exp (-(lam * t))) / lam ^ 2 := by
  let F : ℝ → ℝ := fun s ↦
    (1 + lam * (t - s)) * Real.exp (-(lam * (t - s))) / lam ^ 2
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt F (Real.exp (-(lam * (t - s))) * (t - s)) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ -(lam * (t - x))) lam s := by
      have h0 : HasDerivAt (fun x : ℝ ↦ lam * x - lam * t) lam s := by
        simpa using ((hasDerivAt_id s).const_mul lam).sub_const (lam * t)
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by ring)
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(lam * (t - x))))
        (Real.exp (-(lam * (t - s))) * lam) s := hlin.exp
    have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + lam * (t - x)) (-lam) s := by
      have h0 : HasDerivAt (fun x : ℝ ↦ (-lam) * x + (1 + lam * t)) (-lam) s := by
        simpa using ((hasDerivAt_id s).const_mul (-lam)).add_const (1 + lam * t)
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by ring)
    have hnum := hpoly.mul hexp
    refine (hnum.div_const (lam ^ 2)).congr_deriv ?_
    field_simp [hlam.ne']
    ring
  have hcont : Continuous fun s : ℝ ↦ Real.exp (-(lam * (t - s))) * (t - s) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 t)]
  dsimp only [F]
  rw [sub_self, mul_zero, add_zero, neg_zero, Real.exp_zero, mul_one, sub_zero, mul_comm lam t,
    ← sub_div]

/-- Nonnegativity of the kernel integral for `0 < lam` and any `t : ℝ`. -/
theorem integral_exp_neg_mul_sub_nonneg {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (-(lam * (t - s))) * (t - s) := by
  rw [integral_exp_neg_mul_sub hlam t]
  have hexp_le : (1 + t * lam) * Real.exp (-(lam * t)) ≤ 1 := by
    have h1 : 1 + t * lam ≤ Real.exp (t * lam) := by linarith [Real.add_one_le_exp (t * lam)]
    calc
      (1 + t * lam) * Real.exp (-(lam * t))
          ≤ Real.exp (t * lam) * Real.exp (-(lam * t)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, mul_comm lam t, add_neg_cancel, Real.exp_zero]
  exact div_nonneg (sub_nonneg.mpr hexp_le) (sq_nonneg lam)

/-- Upper bound `∫ s in 0..t, exp (-(lam * (t - s))) * (t - s) ≤ lam⁻¹ ^ 2` for `0 < lam` and
`0 ≤ t`. -/
theorem integral_exp_neg_mul_sub_le {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, Real.exp (-(lam * (t - s))) * (t - s) ≤ lam⁻¹ ^ 2 := by
  rw [integral_exp_neg_mul_sub hlam t, inv_pow, ← one_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg lam)
  have hnonneg : 0 ≤ (1 + t * lam) * Real.exp (-(lam * t)) :=
    mul_nonneg (by positivity) (Real.exp_pos _).le
  linarith

/-- Exact kernel bound on $[0, \tau]$:
$|\mu_n(t)| \le \|\psi\|_\infty \frac{1 - (1 + t \kappa_n) e^{-\kappa_n t}}{\kappa_n^2}$. -/
theorem abs_modalKernel_le {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {n : ℕ} {τ t : ℝ}
    (hκ : 0 < κ n) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (ht : t ∈ Set.Icc 0 τ) :
    |modalKernel κ ψ n t| ≤
      psiSupNorm ψ τ * ((1 - (1 + t * κ n) * Real.exp (-(κ n * t))) / (κ n) ^ 2) := by
  have hnorm_le :
      ‖modalKernel κ ψ n t‖ ≤
        ∫ s in (0 : ℝ)..t, Real.exp (-(κ n * (t - s))) * (t - s) * psiSupNorm ψ τ := by
    rw [modalKernel_def]
    refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (Eventually.of_forall fun s hs ↦ ?_) ?_
    · have hsIcc : s ∈ Set.Icc 0 τ := ⟨hs.1.le, hs.2.trans ht.2⟩
      have hts : 0 ≤ t - s := sub_nonneg.mpr hs.2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hts]
      exact mul_le_mul_of_nonneg_left (abs_le_psiSupNorm hψ hsIcc)
        (mul_nonneg (Real.exp_pos _).le hts)
    · exact Continuous.intervalIntegrable (by fun_prop) 0 t
  rw [Real.norm_eq_abs] at hnorm_le
  refine hnorm_le.trans_eq ?_
  rw [intervalIntegral.integral_mul_const, integral_exp_neg_mul_sub hκ t, mul_comm]

/-- Simplified inverse-square kernel bound $|\mu_n(t)| \le \|\psi\|_\infty / \kappa_n^2$ for
$t \in [0, \tau]$. -/
theorem abs_modalKernel_le_div {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {n : ℕ} {τ t : ℝ}
    (hκ : 0 < κ n) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (ht : t ∈ Set.Icc 0 τ) :
    |modalKernel κ ψ n t| ≤ psiSupNorm ψ τ / (κ n) ^ 2 := by
  refine (abs_modalKernel_le hκ hψ ht).trans ?_
  rw [← integral_exp_neg_mul_sub hκ t, div_eq_mul_inv, ← inv_pow]
  exact mul_le_mul_of_nonneg_left (integral_exp_neg_mul_sub_le hκ ht.1) (psiSupNorm_nonneg ψ τ)

/-- Exact bound on the forward operator eigenvalue $|\mu_n|$ at final time $\tau \ge 0$. -/
theorem abs_modalEigenvalue_le_exact {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {n : ℕ} {τ : ℝ}
    (hκ : 0 < κ n) (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) :
    |modalEigenvalue κ ψ τ n| ≤
      psiSupNorm ψ τ * ((1 - (1 + τ * κ n) * Real.exp (-(κ n * τ))) / (κ n) ^ 2) :=
  abs_modalKernel_le hκ hψ ⟨hτ, le_rfl⟩

/-- Inverse-square bound $|\mu_n| \le \|\psi\|_\infty / \kappa_n^2$ for $\tau \ge 0$. -/
theorem abs_modalEigenvalue_le {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {n : ℕ} {τ : ℝ}
    (hκ : 0 < κ n) (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) :
    |modalEigenvalue κ ψ τ n| ≤ psiSupNorm ψ τ / (κ n) ^ 2 :=
  abs_modalKernel_le_div hκ hψ ⟨hτ, le_rfl⟩

/-- Decay $\mu_n \to 0$ as $n \to \infty$ when $\kappa_n \to +\infty$, $\tau \ge 0$, and
$\psi \in C([0, \tau])$. -/
theorem tendsto_modalEigenvalue_zero {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ : ℝ}
    (hκ : Tendsto κ atTop atTop) (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) :
    Tendsto (modalEigenvalue κ ψ τ) atTop (𝓝 0) := by
  have hbound : Tendsto (fun n ↦ psiSupNorm ψ τ / (κ n) ^ 2) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n ↦ (κ n) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp hκ
    exact tendsto_const_nhds.div_atTop hsq
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [hκ.eventually_gt_atTop 0] with n hn
  simpa only [Real.norm_eq_abs] using abs_modalEigenvalue_le hn hτ hψ

/-- Uniform boundedness of `|modalEigenvalue κ ψ τ n|` over $n \in \mathbb{N}$ when
$\kappa_n \to +\infty$, $\tau \ge 0$, and $\psi \in C([0, \tau])$. -/
theorem bddAbove_abs_modalEigenvalue {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ : ℝ}
    (hκ : Tendsto κ atTop atTop) (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) :
    BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|) :=
  HilbertBasis.bddAbove_abs_of_tendsto_cofinite_zero
    (Nat.cofinite_eq_atTop ▸ tendsto_modalEigenvalue_zero hκ hτ hψ)

/-- Uniform boundedness of `|modalKernel κ ψ n t|` over $n \in \mathbb{N}$ for fixed
$t \in [0, \tau]$ when `0 < κ 0`, `Monotone κ`, and `ContinuousOn ψ (Set.Icc 0 τ)`. -/
theorem bddAbove_abs_modalKernel {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ t : ℝ}
    (hκ0 : 0 < κ 0) (hmono : Monotone κ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (ht : t ∈ Set.Icc 0 τ) :
    BddAbove (Set.range fun n ↦ |modalKernel κ ψ n t|) := by
  refine HilbertBasis.bddAbove_abs_of_forall_le (C := psiSupNorm ψ τ / (κ 0) ^ 2) fun n ↦ ?_
  have hκn : 0 < κ n := lt_of_lt_of_le hκ0 (hmono (Nat.zero_le n))
  refine (abs_modalKernel_le_div hκn hψ ht).trans ?_
  refine div_le_div_of_nonneg_left (psiSupNorm_nonneg ψ τ) (sq_pos_of_pos hκ0) ?_
  exact pow_le_pow_left₀ hκ0.le (hmono (Nat.zero_le n)) 2

/-- Initial condition $\mu_n(0) = 0$. -/
@[simp]
theorem modalKernel_zero (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (n : ℕ) : modalKernel κ ψ n 0 = 0 := by
  rw [modalKernel_def, intervalIntegral.integral_same]

/-- Initial velocity $\mu_n'(0) = 0$. -/
@[simp]
theorem modalKernel_deriv_zero (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (n : ℕ) :
    modalKernelDeriv κ ψ n 0 = 0 := by
  rw [modalKernelDeriv_def, intervalIntegral.integral_same]

private lemma continuousOn_exp_mul_psi {ψ : ℝ → ℝ} {τ a : ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 τ)) :
    ContinuousOn (fun s ↦ Real.exp (a * s) * ψ s) (Set.Icc 0 τ) :=
  (Continuous.continuousOn (by fun_prop)).mul hψ

private lemma continuousOn_id_mul_exp_mul_psi {ψ : ℝ → ℝ} {τ a : ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 τ)) :
    ContinuousOn (fun s ↦ s * Real.exp (a * s) * ψ s) (Set.Icc 0 τ) :=
  ((Continuous.continuousOn (by fun_prop)).mul (Continuous.continuousOn (by fun_prop))).mul hψ

private lemma modalKernel_eq_factor {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {n : ℕ} {τ t : ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (ht : t ∈ Set.Icc 0 τ) :
    modalKernel κ ψ n t =
      Real.exp (-(κ n * t)) *
        (t * (∫ s in (0 : ℝ)..t, Real.exp (κ n * s) * ψ s) -
          ∫ s in (0 : ℝ)..t, s * Real.exp (κ n * s) * ψ s) := by
  have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc 0 τ :=
    Set.uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht
  have hint0 : IntervalIntegrable (fun s ↦ Real.exp (κ n * s) * ψ s) volume 0 t :=
    ((continuousOn_exp_mul_psi hψ).mono hsub).intervalIntegrable
  have hint1 : IntervalIntegrable (fun s ↦ s * Real.exp (κ n * s) * ψ s) volume 0 t :=
    ((continuousOn_id_mul_exp_mul_psi hψ).mono hsub).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul t (fun s ↦ Real.exp (κ n * s) * ψ s),
    ← intervalIntegral.integral_sub (hint0.const_mul t) hint1,
    ← intervalIntegral.integral_const_mul (Real.exp (-(κ n * t)))]
  rw [modalKernel_def]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hexp : Real.exp (-(κ n * (t - s))) = Real.exp (-(κ n * t)) * Real.exp (κ n * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

private lemma modalKernelDeriv_eq_factor {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {n : ℕ} {τ t : ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (ht : t ∈ Set.Icc 0 τ) :
    modalKernelDeriv κ ψ n t =
      Real.exp (-(κ n * t)) * (∫ s in (0 : ℝ)..t, Real.exp (κ n * s) * ψ s) -
        κ n * modalKernel κ ψ n t := by
  have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc 0 τ :=
    Set.uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht
  have hint0 :
      IntervalIntegrable (fun s ↦ Real.exp (-(κ n * t)) * (Real.exp (κ n * s) * ψ s))
        volume 0 t :=
    (((continuousOn_exp_mul_psi hψ).mono hsub).intervalIntegrable).const_mul _
  have hint1 :
      IntervalIntegrable (fun s ↦ κ n * (Real.exp (-(κ n * (t - s))) * (t - s) * ψ s))
        volume 0 t := by
    have hcont : ContinuousOn (fun s ↦ Real.exp (-(κ n * (t - s))) * (t - s) * ψ s)
        (Set.uIcc 0 t) :=
      (Continuous.continuousOn (by fun_prop)).mul (hψ.mono hsub)
    exact hcont.intervalIntegrable.const_mul (κ n)
  rw [modalKernelDeriv_def, modalKernel_def,
    ← intervalIntegral.integral_const_mul (Real.exp (-(κ n * t))),
    ← intervalIntegral.integral_const_mul (κ n),
    ← intervalIntegral.integral_sub hint0 hint1]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  have hexp : Real.exp (-(κ n * (t - s))) = Real.exp (-(κ n * t)) * Real.exp (κ n * s) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hexp]
  ring

/-- Differentiability within $[0, \tau]$ of the modal kernel `modalKernel κ ψ n`:
$\mu_n$ has derivative `modalKernelDeriv κ ψ n t` within $[0, \tau]$ at every $t \in [0, \tau]$. -/
theorem hasDerivWithinAt_modalKernel {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {n : ℕ} {τ t : ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (ht : t ∈ Set.Icc 0 τ) :
    HasDerivWithinAt (modalKernel κ ψ n) (modalKernelDeriv κ ψ n t) (Set.Icc 0 τ) t := by
  have : Fact (t ∈ Set.Icc 0 τ) := ⟨ht⟩
  have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc 0 τ :=
    Set.uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht
  let f0 : ℝ → ℝ := fun s ↦ Real.exp (κ n * s) * ψ s
  let f1 : ℝ → ℝ := fun s ↦ s * Real.exp (κ n * s) * ψ s
  have hf0_cont : ContinuousOn f0 (Set.Icc 0 τ) := continuousOn_exp_mul_psi hψ
  have hf1_cont : ContinuousOn f1 (Set.Icc 0 τ) := continuousOn_id_mul_exp_mul_psi hψ
  have hI0 : HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, f0 s) (f0 t) (Set.Icc 0 τ) t :=
    intervalIntegral.integral_hasDerivWithinAt_right (hf0_cont.mono hsub).intervalIntegrable
      (hf0_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf0_cont t ht)
  have hI1 : HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, f1 s) (f1 t) (Set.Icc 0 τ) t :=
    intervalIntegral.integral_hasDerivWithinAt_right (hf1_cont.mono hsub).intervalIntegrable
      (hf1_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf1_cont t ht)
  have hexp : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (-(κ n * r)))
      (Real.exp (-(κ n * t)) * (-(κ n))) (Set.Icc 0 τ) t := by
    have hlin : HasDerivAt (fun r : ℝ ↦ -(κ n * r)) (-(κ n)) t := by
      have h0 : HasDerivAt (fun r : ℝ ↦ -(κ n) * r) (-(κ n)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(κ n))
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by ring)
    exact hlin.exp.hasDerivWithinAt
  have hprod := (hasDerivWithinAt_id t (Set.Icc 0 τ)).mul hI0
  have hdiff := hprod.sub hI1
  have hfull := hexp.mul hdiff
  refine (hfull.congr (fun r hr ↦ ?_) ?_).congr_deriv ?_
  · dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq, f0, f1]
    exact modalKernel_eq_factor hψ hr
  · dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq, f0, f1]
    exact modalKernel_eq_factor hψ ht
  · rw [modalKernelDeriv_eq_factor hψ ht, modalKernel_eq_factor hψ ht]
    dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq, f0, f1]
    ring

/-- Interior differentiability of `modalKernel κ ψ n`: for $t \in (0, \tau)$,
`HasDerivAt (modalKernel κ ψ n) (modalKernelDeriv κ ψ n t) t`. -/
theorem hasDerivAt_modalKernel {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {n : ℕ} {τ t : ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (ht : t ∈ Set.Ioo 0 τ) :
    HasDerivAt (modalKernel κ ψ n) (modalKernelDeriv κ ψ n t) t :=
  (hasDerivWithinAt_modalKernel hψ (Set.Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- Zero initial derivative within $[0, \tau]$ at $t = 0$ when $\tau \ge 0$ and
$\psi \in C([0, \tau])$. -/
theorem hasDerivWithinAt_modalKernel_zero {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {n : ℕ} {τ : ℝ}
    (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) :
    HasDerivWithinAt (modalKernel κ ψ n) 0 (Set.Icc 0 τ) 0 := by
  simpa only [modalKernel_deriv_zero] using hasDerivWithinAt_modalKernel hψ ⟨le_rfl, hτ⟩

/-- The derivative within $[0, \tau]$ of `modalKernel κ ψ n` vanishes at $t = 0$ for $\tau > 0$
and $\psi \in C([0, \tau])$. -/
theorem derivWithin_modalKernel_zero {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {n : ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) :
    derivWithin (modalKernel κ ψ n) (Set.Icc 0 τ) 0 = 0 :=
  (hasDerivWithinAt_modalKernel_zero hτ.le hψ).derivWithin
    (uniqueDiffOn_Icc hτ 0 ⟨le_rfl, hτ.le⟩)

/-- Continuity of `modalKernel κ ψ n` on $[0, \tau]$ when $\psi \in C([0, \tau])$. -/
theorem continuousOn_modalKernel {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {n : ℕ} {τ : ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 τ)) :
    ContinuousOn (modalKernel κ ψ n) (Set.Icc 0 τ) :=
  fun _ ht ↦ (hasDerivWithinAt_modalKernel hψ ht).continuousWithinAt

/-- Differentiability within $[0, \tau]$ of `modalKernelDeriv κ ψ n`, verifying the second-order
modal ODE $\mu_n''(t) + 2 \kappa_n \mu_n'(t) + \kappa_n^2 \mu_n(t) = \psi(t)$ across $[0, \tau]$.
-/
theorem hasDerivWithinAt_modalKernelDeriv {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {n : ℕ} {τ t : ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (ht : t ∈ Set.Icc 0 τ) :
    HasDerivWithinAt (modalKernelDeriv κ ψ n)
      (ψ t - 2 * κ n * modalKernelDeriv κ ψ n t - (κ n) ^ 2 * modalKernel κ ψ n t)
      (Set.Icc 0 τ) t := by
  have : Fact (t ∈ Set.Icc 0 τ) := ⟨ht⟩
  have hsub : Set.uIcc (0 : ℝ) t ⊆ Set.Icc 0 τ :=
    Set.uIcc_subset_Icc ⟨le_rfl, ht.1.trans ht.2⟩ ht
  let f0 : ℝ → ℝ := fun s ↦ Real.exp (κ n * s) * ψ s
  have hf0_cont : ContinuousOn f0 (Set.Icc 0 τ) := continuousOn_exp_mul_psi hψ
  have hI0 : HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, f0 s) (f0 t) (Set.Icc 0 τ) t :=
    intervalIntegral.integral_hasDerivWithinAt_right (hf0_cont.mono hsub).intervalIntegrable
      (hf0_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hf0_cont t ht)
  have hexp : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (-(κ n * r)))
      (Real.exp (-(κ n * t)) * (-(κ n))) (Set.Icc 0 τ) t := by
    have hlin : HasDerivAt (fun r : ℝ ↦ -(κ n * r)) (-(κ n)) t := by
      have h0 : HasDerivAt (fun r : ℝ ↦ -(κ n) * r) (-(κ n)) t := by
        simpa using (hasDerivAt_id t).const_mul (-(κ n))
      exact h0.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by ring)
    exact hlin.exp.hasDerivWithinAt
  have hmu := (hasDerivWithinAt_modalKernel (κ := κ) (n := n) hψ ht).const_mul (κ n)
  have hfull := (hexp.mul hI0).sub hmu
  refine (hfull.congr (fun r hr ↦ ?_) ?_).congr_deriv ?_
  · dsimp only [Pi.mul_apply, Pi.sub_apply, f0]
    exact modalKernelDeriv_eq_factor hψ hr
  · dsimp only [Pi.mul_apply, Pi.sub_apply, f0]
    exact modalKernelDeriv_eq_factor hψ ht
  · have hfactor : Real.exp (-(κ n * t)) * (∫ s in (0 : ℝ)..t, f0 s) =
        modalKernelDeriv κ ψ n t + κ n * modalKernel κ ψ n t := by
      linarith [modalKernelDeriv_eq_factor (κ := κ) (n := n) hψ ht]
    have hexp_cancel : Real.exp (-(κ n * t)) * Real.exp (κ n * t) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    dsimp only [f0]
    calc
      Real.exp (-(κ n * t)) * -(κ n) * (∫ s in (0 : ℝ)..t, Real.exp (κ n * s) * ψ s) +
          Real.exp (-(κ n * t)) * (Real.exp (κ n * t) * ψ t) -
          κ n * modalKernelDeriv κ ψ n t
          = -(κ n) * (Real.exp (-(κ n * t)) * (∫ s in (0 : ℝ)..t, Real.exp (κ n * s) * ψ s)) +
              (Real.exp (-(κ n * t)) * Real.exp (κ n * t)) * ψ t -
              κ n * modalKernelDeriv κ ψ n t := by ring
      _ = -(κ n) * (modalKernelDeriv κ ψ n t + κ n * modalKernel κ ψ n t) + 1 * ψ t -
            κ n * modalKernelDeriv κ ψ n t := by rw [hfactor, hexp_cancel]
      _ = ψ t - 2 * κ n * modalKernelDeriv κ ψ n t - (κ n) ^ 2 * modalKernel κ ψ n t := by ring

/-- Interior second derivative of `modalKernel κ ψ n` on $(0, \tau)$, satisfying
$\mu_n''(t) = \psi(t) - 2 \kappa_n \mu_n'(t) - \kappa_n^2 \mu_n(t)$. -/
theorem hasDerivAt_modalKernelDeriv {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {n : ℕ} {τ t : ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (ht : t ∈ Set.Ioo 0 τ) :
    HasDerivAt (modalKernelDeriv κ ψ n)
      (ψ t - 2 * κ n * modalKernelDeriv κ ψ n t - (κ n) ^ 2 * modalKernel κ ψ n t) t :=
  (hasDerivWithinAt_modalKernelDeriv hψ (Set.Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

/-- Explicit second-order modal ODE satisfied by `modalKernel κ ψ n` on $(0, \tau)$:
$\mu_n''(t) + 2 \kappa_n \mu_n'(t) + \kappa_n^2 \mu_n(t) = \psi(t)$. -/
theorem modalKernel_second_order_ode {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {n : ℕ} {τ t : ℝ}
    (hψ : ContinuousOn ψ (Set.Icc 0 τ)) (ht : t ∈ Set.Ioo 0 τ) :
    deriv (deriv (modalKernel κ ψ n)) t + 2 * κ n * deriv (modalKernel κ ψ n) t +
      (κ n) ^ 2 * modalKernel κ ψ n t = ψ t := by
  have hd1 : deriv (modalKernel κ ψ n) t = modalKernelDeriv κ ψ n t :=
    (hasDerivAt_modalKernel hψ ht).deriv
  have heq : deriv (modalKernel κ ψ n) =ᶠ[𝓝 t] modalKernelDeriv κ ψ n := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact (hasDerivAt_modalKernel hψ hs).deriv
  have hd2 : deriv (deriv (modalKernel κ ψ n)) t =
      ψ t - 2 * κ n * modalKernelDeriv κ ψ n t - (κ n) ^ 2 * modalKernel κ ψ n t :=
    ((hasDerivAt_modalKernelDeriv hψ ht).congr_of_eventuallyEq heq).deriv
  rw [hd1, hd2]
  ring

end ModalKernel

/-! ### 4. Bi-Parabolic Mild Solution, Forward Operator $\mathbb{T}$, and Picard Solvability -/

section ForwardOperator

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- The mild solution $u(t) = \sum_{n=0}^\infty \mu_n(t) \langle f, \varphi_n \rangle \varphi_n$
of the forward bi-parabolic problem in $L^2(\Omega)$ for $t \in [0, \tau]$, totalized by $0$ outside
$[0, \tau]$ or when the modal kernel fails to be bounded. -/
noncomputable def forwardMildSolution
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ : ℝ)
    (f : L2Space Ω) (t : ℝ) : L2Space Ω := by
  classical
  exact if h : t ∈ Set.Icc 0 τ ∧ BddAbove (Set.range fun n ↦ |modalKernel κ ψ n t|) then
    basis.diagonalCLM (fun n ↦ modalKernel κ ψ n t) h.2 f
  else 0

/-- On $[0, \tau]$ with bounded modal coefficients, `forwardMildSolution` evaluates via
`HilbertBasis.diagonalCLM`. -/
theorem forwardMildSolution_eq_diagonalCLM
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ : ℝ)
    (f : L2Space Ω) {t : ℝ} (ht : t ∈ Set.Icc 0 τ)
    (hbdd : BddAbove (Set.range fun n ↦ |modalKernel κ ψ n t|)) :
    forwardMildSolution basis κ ψ τ f t =
      basis.diagonalCLM (fun n ↦ modalKernel κ ψ n t) hbdd f := by
  classical
  rw [forwardMildSolution]
  split_ifs with h
  · rfl
  · exact (h ⟨ht, hbdd⟩).elim

/-- Initial condition $u(0) = 0$ for `forwardMildSolution`. -/
@[simp]
theorem forwardMildSolution_zero
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ : ℝ)
    (f : L2Space Ω) :
    forwardMildSolution basis κ ψ τ f 0 = 0 := by
  classical
  rw [forwardMildSolution]
  split_ifs with h
  · apply basis.repr.injective
    ext n
    simp [modalKernel_zero]
  · rfl

/-- Modal coordinate formula $\langle \varphi_n, u(t) \rangle = \mu_n(t) \langle \varphi_n, f
\rangle$ for $t \in [0, \tau]$. -/
theorem repr_forwardMildSolution
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ t : ℝ}
    (hκ0 : 0 < κ 0) (hmono : Monotone κ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (ht : t ∈ Set.Icc 0 τ) (f : L2Space Ω) (n : ℕ) :
    basis.repr (forwardMildSolution basis κ ψ τ f t) n =
      modalKernel κ ψ n t * basis.repr f n := by
  have hbdd := bddAbove_abs_modalKernel hκ0 hmono hψ ht
  rw [forwardMildSolution_eq_diagonalCLM basis κ ψ τ f ht hbdd,
    HilbertBasis.repr_diagonalCLM_apply]

/-- Unconditional orthogonal series expansion
$u(t) = \sum_{n=0}^\infty \mu_n(t) \langle \varphi_n, f \rangle \varphi_n$ in $L^2(\Omega)$ for
$t \in [0, \tau]$. -/
theorem hasSum_forwardMildSolution
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ t : ℝ}
    (hκ0 : 0 < κ 0) (hmono : Monotone κ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (ht : t ∈ Set.Icc 0 τ) (f : L2Space Ω) :
    HasSum (fun n ↦ modalKernel κ ψ n t • ⟪basis n, f⟫_ℝ • basis n)
      (forwardMildSolution basis κ ψ τ f t) := by
  have hsum := basis.hasSum_repr (forwardMildSolution basis κ ψ τ f t)
  refine hsum.congr_fun fun n ↦ ?_
  rw [repr_forwardMildSolution basis hκ0 hmono hψ ht f n, basis.repr_apply_apply, mul_smul]

/-- Series evaluation $u(t) = \sum'_{n} \mu_n(t) \langle \varphi_n, f \rangle \varphi_n$ for
$t \in [0, \tau]$. -/
theorem forwardMildSolution_eq_tsum
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ t : ℝ}
    (hκ0 : 0 < κ 0) (hmono : Monotone κ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (ht : t ∈ Set.Icc 0 τ) (f : L2Space Ω) :
    forwardMildSolution basis κ ψ τ f t =
      ∑' n : ℕ, modalKernel κ ψ n t • ⟪basis n, f⟫_ℝ • basis n :=
  (hasSum_forwardMildSolution basis hκ0 hmono hψ ht f).tsum_eq.symm

/-- Time continuity $u \in C([0, \tau]; L^2(\Omega))$ of `forwardMildSolution`. -/
theorem continuousOn_forwardMildSolution
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ : ℝ}
    (hκ0 : 0 < κ 0) (hmono : Monotone κ) (hψ : ContinuousOn ψ (Set.Icc 0 τ))
    (f : L2Space Ω) :
    ContinuousOn (forwardMildSolution basis κ ψ τ f) (Set.Icc 0 τ) := by
  intro t₀ ht₀
  have hnorm_sq : Tendsto
      (fun t ↦ ‖forwardMildSolution basis κ ψ τ f t -
        forwardMildSolution basis κ ψ τ f t₀‖ ^ 2)
      (𝓝[Set.Icc 0 τ] t₀) (𝓝 0) := by
    let M : ℝ := psiSupNorm ψ τ / (κ 0) ^ 2
    let bound : ℕ → ℝ := fun n ↦ (2 * M) ^ 2 * (basis.repr f n) ^ 2
    have hsum_f : Summable fun n ↦ (basis.repr f n) ^ 2 := by
      simpa only [basis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
        basis.summable_norm_sq_inner f
    have hsum_bound : Summable bound := hsum_f.mul_left ((2 * M) ^ 2)
    let g : ℝ → ℕ → ℝ := fun t n ↦
      (modalKernel κ ψ n t - modalKernel κ ψ n t₀) ^ 2 * (basis.repr f n) ^ 2
    have hterm : ∀ n : ℕ, Tendsto (g · n) (𝓝[Set.Icc 0 τ] t₀) (𝓝 0) := fun n ↦ by
      have hcont := (continuousOn_modalKernel (κ := κ) (n := n) hψ t₀ ht₀).tendsto
      have hsub : Tendsto (fun t ↦ (modalKernel κ ψ n t - modalKernel κ ψ n t₀) ^ 2 *
          (basis.repr f n) ^ 2) (𝓝[Set.Icc 0 τ] t₀) (𝓝 ((modalKernel κ ψ n t₀ -
          modalKernel κ ψ n t₀) ^ 2 * (basis.repr f n) ^ 2)) :=
        ((hcont.sub_const _).pow 2).mul_const _
      simpa only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
        using hsub
    have hle : ∀ᶠ t in 𝓝[Set.Icc 0 τ] t₀, ∀ n, ‖g t n‖ ≤ bound n := by
      filter_upwards [eventually_mem_nhdsWithin] with t ht n
      have hκn : 0 < κ n := lt_of_lt_of_le hκ0 (hmono (Nat.zero_le n))
      have hκ_sq : (κ 0) ^ 2 ≤ (κ n) ^ 2 := pow_le_pow_left₀ hκ0.le (hmono (Nat.zero_le n)) 2
      have hbt : |modalKernel κ ψ n t| ≤ M := (abs_modalKernel_le_div hκn hψ ht).trans
        (div_le_div_of_nonneg_left (psiSupNorm_nonneg ψ τ) (sq_pos_of_pos hκ0) hκ_sq)
      have hbt₀ : |modalKernel κ ψ n t₀| ≤ M := (abs_modalKernel_le_div hκn hψ ht₀).trans
        (div_le_div_of_nonneg_left (psiSupNorm_nonneg ψ τ) (sq_pos_of_pos hκ0) hκ_sq)
      have hdiff : |modalKernel κ ψ n t - modalKernel κ ψ n t₀| ≤ 2 * M := by
        calc
          |modalKernel κ ψ n t - modalKernel κ ψ n t₀|
              ≤ |modalKernel κ ψ n t| + |modalKernel κ ψ n t₀| := abs_sub _ _
          _ ≤ M + M := add_le_add hbt hbt₀
          _ = 2 * M := by ring
      have hsq : (modalKernel κ ψ n t - modalKernel κ ψ n t₀) ^ 2 ≤ (2 * M) ^ 2 := by
        rw [← sq_abs (modalKernel κ ψ n t - modalKernel κ ψ n t₀)]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have htsum : Tendsto (fun t ↦ ∑' n, g t n) (𝓝[Set.Icc 0 τ] t₀) (𝓝 (∑' _ : ℕ, (0 : ℝ))) :=
      tendsto_tsum_of_dominated_convergence hsum_bound hterm hle
    rw [tsum_zero] at htsum
    refine htsum.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with t ht
    rw [← basis.tsum_norm_sq_inner]
    refine tsum_congr fun n ↦ ?_
    change g t n = ‖⟪basis n, forwardMildSolution basis κ ψ τ f t -
      forwardMildSolution basis κ ψ τ f t₀⟫_ℝ‖ ^ 2
    rw [← basis.repr_apply_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
      repr_forwardMildSolution basis hκ0 hmono hψ ht f n,
      repr_forwardMildSolution basis hκ0 hmono hψ ht₀ f n, Real.norm_eq_abs, sq_abs]
    dsimp only [g]
    ring
  have hnorm : Tendsto
      (fun t ↦ ‖forwardMildSolution basis κ ψ τ f t - forwardMildSolution basis κ ψ τ f t₀‖)
      (𝓝[Set.Icc 0 τ] t₀) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- The bi-parabolic forward operator $\mathbb{T} : L^2(\Omega) \to_L L^2(\Omega)$ mapping
source $f$ to final state $u(\tau)$ via diagonal action by `modalEigenvalue κ ψ τ`. -/
noncomputable def forwardOp
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ : ℝ)
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)) :
    L2Space Ω →L[ℝ] L2Space Ω :=
  basis.diagonalCLM (modalEigenvalue κ ψ τ) hbdd

/-- Definitional expansion of `forwardOp`. -/
theorem forwardOp_def
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ : ℝ)
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)) :
    forwardOp basis κ ψ τ hbdd = basis.diagonalCLM (modalEigenvalue κ ψ τ) hbdd :=
  rfl

/-- Modal coordinate formula for `forwardOp`:
$\langle \varphi_n, \mathbb{T} f \rangle = \mu_n \langle \varphi_n, f \rangle$. -/
@[simp, grind =]
theorem repr_forwardOp
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ : ℝ)
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|))
    (f : L2Space Ω) (n : ℕ) :
    basis.repr (forwardOp basis κ ψ τ hbdd f) n = modalEigenvalue κ ψ τ n * basis.repr f n := by
  simp [forwardOp_def]

/-- Eigenbasis action $\mathbb{T} \varphi_n = \mu_n \varphi_n$. -/
@[simp, grind =]
theorem forwardOp_basis
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ : ℝ)
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)) (n : ℕ) :
    forwardOp basis κ ψ τ hbdd (basis n) = modalEigenvalue κ ψ τ n • basis n := by
  simp [forwardOp_def]

/-- Evaluating the mild solution at final time $\tau \ge 0$ agrees with $\mathbb{T} f$. -/
theorem forwardOp_apply_eq_forwardMildSolution
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)) (f : L2Space Ω) :
    forwardOp basis κ ψ τ hbdd f = forwardMildSolution basis κ ψ τ f τ := by
  rw [forwardOp_def, forwardMildSolution_eq_diagonalCLM basis κ ψ τ f ⟨hτ, le_rfl⟩ hbdd]
  rfl

/-- Compactness of the forward operator $\mathbb{T}$ when $\kappa_n \to +\infty$, $\tau \ge 0$,
and $\psi \in C([0, \tau])$. -/
theorem isCompactOperator_forwardOp
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ : ℝ}
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|))
    (hκ : Tendsto κ atTop atTop) (hτ : 0 ≤ τ) (hψ : ContinuousOn ψ (Set.Icc 0 τ)) :
    IsCompactOperator (forwardOp basis κ ψ τ hbdd) := by
  rw [forwardOp_def]
  exact basis.isCompactOperator_diagonalCLM
    (Nat.cofinite_eq_atTop ▸ tendsto_modalEigenvalue_zero hκ hτ hψ) hbdd

/-- Self-adjointness of the real forward operator $\mathbb{T}$. -/
theorem isSelfAdjoint_forwardOp
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ : ℝ)
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)) :
    IsSelfAdjoint (forwardOp basis κ ψ τ hbdd) :=
  basis.isSelfAdjoint_diagonalCLM (modalEigenvalue κ ψ τ) hbdd

/-- Point spectrum of $\mathbb{T}$: $\mu$ is an eigenvalue of $\mathbb{T}$ iff
$\mu \in \mathrm{range}(\mu_n)$. -/
theorem hasEigenvalue_forwardOp_iff
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) (κ : ℕ → ℝ) (ψ : ℝ → ℝ) (τ : ℝ)
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|)) (μ : ℝ) :
    Module.End.HasEigenvalue (forwardOp basis κ ψ τ hbdd : Module.End ℝ (L2Space Ω)) μ ↔
      μ ∈ Set.range (modalEigenvalue κ ψ τ) :=
  basis.hasEigenvalue_diagonalCLM_iff hbdd μ

/-- Injectivity of $\mathbb{T}$ when $\mu_n \ne 0$ for all $n$. -/
theorem injective_forwardOp
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ : ℝ}
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|))
    (hne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0) :
    Function.Injective (forwardOp basis κ ψ τ hbdd) := by
  intro f₁ f₂ hEq
  apply basis.repr.injective
  ext n
  have h := congrArg (fun x : L2Space Ω ↦ basis.repr x n) hEq
  simp only [repr_forwardOp] at h
  exact mul_left_cancel₀ (hne n) h

/-- Explicit modal inverse formula: if $\mathbb{T} f = h$ and $\mu_n \ne 0$ for all $n$, then
$\langle \varphi_n, f \rangle = \langle \varphi_n, h \rangle / \mu_n$. -/
theorem repr_eq_div_of_forwardOp_eq
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ : ℝ}
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|))
    (hne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0) {f h : L2Space Ω}
    (heq : forwardOp basis κ ψ τ hbdd f = h) (n : ℕ) :
    basis.repr f n = basis.repr h n / modalEigenvalue κ ψ τ n := by
  have hcoord := congrArg (fun x : L2Space Ω ↦ basis.repr x n) heq
  rw [repr_forwardOp, mul_comm] at hcoord
  exact eq_div_of_mul_eq (hne n) hcoord

/-- Picard solvability criterion: when $\mu_n \ne 0$ for all $n$, $h \in \mathrm{ran}(\mathbb{T})$
if and only if $\sum_{n=0}^\infty (\langle \varphi_n, h \rangle / \mu_n)^2 < \infty$. -/
theorem mem_range_forwardOp_iff
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ : ℝ}
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|))
    (hne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0) (h : L2Space Ω) :
    h ∈ LinearMap.range (forwardOp basis κ ψ τ hbdd : L2Space Ω →ₗ[ℝ] L2Space Ω) ↔
      Summable fun n ↦ (basis.repr h n / modalEigenvalue κ ψ τ n) ^ 2 := by
  constructor
  · rintro ⟨f, hf⟩
    have hf' : forwardOp basis κ ψ τ hbdd f = h := hf
    have hsum_f : Summable fun n ↦ (basis.repr f n) ^ 2 := by
      simpa only [basis.repr_apply_apply, Real.norm_eq_abs, sq_abs] using
        basis.summable_norm_sq_inner f
    refine hsum_f.congr fun n ↦ ?_
    rw [repr_eq_div_of_forwardOp_eq basis hbdd hne hf' n]
  · intro hsum
    have hmem : Memℓp (fun n ↦ basis.repr h n / modalEigenvalue κ ψ τ n) 2 := by
      rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
      refine hsum.congr fun n ↦ ?_
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    let f : L2Space Ω := basis.repr.symm ⟨fun n ↦ basis.repr h n / modalEigenvalue κ ψ τ n, hmem⟩
    refine ⟨f, ?_⟩
    change forwardOp basis κ ψ τ hbdd f = h
    apply basis.repr.injective
    ext n
    rw [repr_forwardOp]
    have hf_coord : basis.repr f n = basis.repr h n / modalEigenvalue κ ψ τ n := by
      simp [f]
    rw [hf_coord, mul_div_cancel₀ _ (hne n)]

/-- Existence, uniqueness, and Fourier series representation of the solution $f$ to
$\mathbb{T} f = h$ under the Picard condition and nonvanishing modal eigenvalues. -/
theorem existsUnique_forwardOp_eq_of_summable
    (basis : HilbertBasis ℕ ℝ (L2Space Ω)) {κ : ℕ → ℝ} {ψ : ℝ → ℝ} {τ : ℝ}
    (hbdd : BddAbove (Set.range fun n ↦ |modalEigenvalue κ ψ τ n|))
    (hne : ∀ n, modalEigenvalue κ ψ τ n ≠ 0) {h : L2Space Ω}
    (hsum : Summable fun n ↦ (basis.repr h n / modalEigenvalue κ ψ τ n) ^ 2) :
    ∃! f : L2Space Ω, forwardOp basis κ ψ τ hbdd f = h ∧
      (∀ n, basis.repr f n = basis.repr h n / modalEigenvalue κ ψ τ n) ∧
      HasSum (fun n ↦ (⟪basis n, h⟫_ℝ / modalEigenvalue κ ψ τ n) • basis n) f := by
  obtain ⟨f, hf⟩ := (mem_range_forwardOp_iff basis hbdd hne h).mpr hsum
  have hf' : forwardOp basis κ ψ τ hbdd f = h := hf
  have hrepr : ∀ n, basis.repr f n = basis.repr h n / modalEigenvalue κ ψ τ n :=
    repr_eq_div_of_forwardOp_eq basis hbdd hne hf'
  have hseries : HasSum (fun n ↦ (⟪basis n, h⟫_ℝ / modalEigenvalue κ ψ τ n) • basis n) f := by
    refine (basis.hasSum_repr f).congr_fun fun n ↦ ?_
    rw [hrepr n, basis.repr_apply_apply]
  refine ⟨f, ⟨hf', hrepr, hseries⟩, ?_⟩
  rintro g ⟨hg, -, -⟩
  exact injective_forwardOp basis hbdd hne (hg.trans hf'.symm)

end ForwardOperator

/-! ### 5. Elementary Calculus Lemmas (Lemma 2.1) -/

section LemmaBasic

/-- For `0 < a`, the function $s \mapsto (1 + a s) e^{-a s}$ is strictly decreasing on
$[0, \infty)$. -/
theorem strictAntiOn_oneAddMulExpNeg {a : ℝ} (ha : 0 < a) :
    StrictAntiOn (fun s : ℝ ↦ (1 + a * s) * Real.exp (-(a * s))) (Set.Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) (Continuous.continuousOn (by fun_prop)) ?_
  intro s hs
  rw [interior_Ici] at hs
  have hs_pos : 0 < s := hs
  have hlin : HasDerivAt (fun x : ℝ ↦ 1 + a * x) a s := by
    simpa using ((hasDerivAt_id s).const_mul a).const_add (1 : ℝ)
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-(a * x)))
      (Real.exp (-(a * s)) * (-a)) s := by
    have hneg : HasDerivAt (fun x : ℝ ↦ -(a * x)) (-a) s := by
      have h0 : HasDerivAt (fun x : ℝ ↦ a * x) a s := by
        simpa using (hasDerivAt_id s).const_mul a
      exact h0.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    exact hneg.exp
  have hderiv : HasDerivAt (fun x : ℝ ↦ (1 + a * x) * Real.exp (-(a * x)))
      (-(a ^ 2 * s * Real.exp (-(a * s)))) s := by
    refine (hlin.mul hexp).congr_deriv ?_
    ring
  rw [hderiv.deriv]
  have hpos : 0 < a ^ 2 * s * Real.exp (-(a * s)) := by positivity
  linarith

/-- Restriction of `strictAntiOn_oneAddMulExpNeg` to $[\lambda_1, \infty)$ for $\lambda_1 \ge 0$. -/
theorem strictAntiOn_oneAddMulExpNeg_Ici {a lam₁ : ℝ} (ha : 0 < a) (hlam : 0 ≤ lam₁) :
    StrictAntiOn (fun s : ℝ ↦ (1 + a * s) * Real.exp (-(a * s))) (Set.Ici lam₁) :=
  (strictAntiOn_oneAddMulExpNeg ha).mono (Set.Ici_subset_Ici.mpr hlam)

/-- Monotonicity bound $(1 + a s) e^{-a s} \le (1 + a \lambda_1) e^{-a \lambda_1}$ for
$0 \le \lambda_1 \le s$ and $a > 0$. -/
theorem oneAddMulExpNeg_le {a lam₁ s : ℝ} (ha : 0 < a) (hlam : 0 ≤ lam₁) (hle : lam₁ ≤ s) :
    (1 + a * s) * Real.exp (-(a * s)) ≤ (1 + a * lam₁) * Real.exp (-(a * lam₁)) :=
  (strictAntiOn_oneAddMulExpNeg ha).antitoneOn hlam (hlam.trans hle) hle

/-- Strict bound $(1 + a s) e^{-a s} < 1$ for $a > 0$ and $s > 0$. -/
theorem oneAddMulExpNeg_lt_one {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    (1 + a * s) * Real.exp (-(a * s)) < 1 := by
  have h := strictAntiOn_oneAddMulExpNeg ha (le_refl (0 : ℝ)) hs.le hs
  simpa using h

/-- Auxiliary rational-power function
$\eta_{\alpha, b, p}(s) = \frac{\alpha s^{b - p}}{1 + \alpha s^b}$ for $s \ge 0$. -/
noncomputable def etaAlphaBP (α b p s : ℝ) : ℝ :=
  α * s ^ (b - p) / (1 + α * s ^ b)

/-- Definitional expansion of `etaAlphaBP`. -/
theorem etaAlphaBP_def (α b p s : ℝ) :
    etaAlphaBP α b p s = α * s ^ (b - p) / (1 + α * s ^ b) :=
  rfl

/-- Nonnegativity of `etaAlphaBP α b p s` for `0 ≤ α` and `0 ≤ s`. -/
theorem etaAlphaBP_nonneg {α b p s : ℝ} (hα : 0 ≤ α) (hs : 0 ≤ s) :
    0 ≤ etaAlphaBP α b p s := by
  rw [etaAlphaBP_def]
  have hs1 : 0 ≤ s ^ (b - p) := Real.rpow_nonneg hs (b - p)
  have hs2 : 0 ≤ s ^ b := Real.rpow_nonneg hs b
  positivity

/-- Exact value of `etaAlphaBP α b p` at its maximizer
$s_0 = \left(\frac{b - p}{\alpha p}\right)^{1/b}$. -/
theorem etaAlphaBP_eval_max {α b p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpb : p < b) :
    etaAlphaBP α b p (((b - p) / (α * p)) ^ (1 / b)) =
      (p / b) * ((b - p) / p) ^ ((b - p) / b) * α ^ (p / b) := by
  have hb : 0 < b := hp.trans hpb
  have hbp : 0 < b - p := sub_pos.mpr hpb
  set q : ℝ := (b - p) / (α * p)
  have hq : 0 < q := div_pos hbp (mul_pos hα hp)
  have hqb : (q ^ (1 / b)) ^ b = q := by
    rw [← Real.rpow_mul hq.le, one_div_mul_cancel hb.ne', Real.rpow_one]
  have hden : 1 + α * (q ^ (1 / b)) ^ b = b / p := by
    rw [hqb]
    dsimp only [q]
    field_simp [hα.ne', hp.ne']
    ring
  have hq_split : q ^ ((b - p) / b) = ((b - p) / p) ^ ((b - p) / b) * α ^ (-((b - p) / b)) := by
    have hq_eq : q = ((b - p) / p) * α⁻¹ := by
      dsimp only [q]
      ring
    rw [hq_eq, Real.mul_rpow (div_pos hbp hp).le (inv_nonneg.mpr hα.le),
      Real.inv_rpow hα.le, Real.rpow_neg hα.le]
  have hα_pow : α * α ^ (-((b - p) / b)) = α ^ (p / b) := by
    calc
      α * α ^ (-((b - p) / b))
          = α ^ (1 : ℝ) * α ^ (-((b - p) / b)) := by rw [Real.rpow_one]
      _ = α ^ (1 + -((b - p) / b)) := (Real.rpow_add hα _ _).symm
      _ = α ^ (p / b) := by
        congr 1
        field_simp [hb.ne']
        ring
  rw [etaAlphaBP_def, hden, ← Real.rpow_mul hq.le, one_div_mul_eq_div, hq_split]
  calc
    α * (((b - p) / p) ^ ((b - p) / b) * α ^ (-((b - p) / b))) / (b / p)
        = (p / b) * ((b - p) / p) ^ ((b - p) / b) * (α * α ^ (-((b - p) / b))) := by
          field_simp [hb.ne', hp.ne']
    _ = (p / b) * ((b - p) / p) ^ ((b - p) / b) * α ^ (p / b) := by rw [hα_pow]

/-- Global upper bound on $[0, \infty)$ for `etaAlphaBP` when `0 < α`, `0 < p`, and `p < b`:
$\frac{\alpha s^{b-p}}{1 + \alpha s^b} \le \frac{p}{b} \left(\frac{b-p}{p}\right)^{\frac{b-p}{b}}
\alpha^{\frac{p}{b}}$. -/
theorem etaAlphaBP_le {α b p s : ℝ} (hα : 0 < α) (hp : 0 < p) (hpb : p < b) (hs : 0 ≤ s) :
    etaAlphaBP α b p s ≤ (p / b) * ((b - p) / p) ^ ((b - p) / b) * α ^ (p / b) := by
  have hb : 0 < b := hp.trans hpb
  have hbp : 0 < b - p := sub_pos.mpr hpb
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rw [etaAlphaBP_def, Real.zero_rpow hbp.ne', mul_zero, zero_div]
    positivity
  · set w1 : ℝ := p / b
    set w2 : ℝ := (b - p) / b
    have hw1 : 0 ≤ w1 := div_nonneg hp.le hb.le
    have hw2 : 0 ≤ w2 := div_nonneg hbp.le hb.le
    have hw : w1 + w2 = 1 := by
      dsimp only [w1, w2]
      field_simp [hb.ne']
      ring
    set x1 : ℝ := b / p
    set x2 : ℝ := (b / (b - p)) * α * s ^ b
    have hx1 : 0 < x1 := div_pos hb hp
    have hx2 : 0 < x2 := mul_pos (mul_pos (div_pos hb hbp) hα) (Real.rpow_pos_of_pos hs_pos b)
    have hweighted := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hx1.le hx2.le hw
    have harith : w1 * x1 + w2 * x2 = 1 + α * s ^ b := by
      dsimp only [w1, w2, x1, x2]
      field_simp [hb.ne', hp.ne', hbp.ne']
    have hsb : (s ^ b) ^ w2 = s ^ (b - p) := by
      rw [← Real.rpow_mul hs_pos.le]
      congr 1
      dsimp only [w2]
      field_simp [hb.ne']
    have hgeom :
        x1 ^ w1 * x2 ^ w2 =
          (b / p) * (p / (b - p)) ^ ((b - p) / b) * α ^ ((b - p) / b) * s ^ (b - p) := by
      have hx2_split : x2 ^ w2 = (b / (b - p)) ^ w2 * α ^ w2 * (s ^ b) ^ w2 := by
        dsimp only [x2]
        rw [Real.mul_rpow (mul_pos (div_pos hb hbp) hα).le (Real.rpow_nonneg hs_pos.le b),
          Real.mul_rpow (div_pos hb hbp).le hα.le]
      rw [hx2_split, hsb]
      have hcoeff :
          (b / p) ^ w1 * (b / (b - p)) ^ w2 =
            (b / p) * (p / (b - p)) ^ ((b - p) / b) := by
        rw [Real.div_rpow hb.le hp.le, Real.div_rpow hb.le hbp.le,
          Real.div_rpow hp.le hbp.le]
        have hb_pow : b ^ w1 * b ^ w2 = b := by
          rw [← Real.rpow_add hb, hw, Real.rpow_one]
        have hp_pow : p ^ w2 * p ^ w1 = p := by
          rw [← Real.rpow_add hp, add_comm w2 w1, hw, Real.rpow_one]
        calc
          b ^ w1 / p ^ w1 * (b ^ w2 / (b - p) ^ w2)
              = (b ^ w1 * b ^ w2) / (p ^ w1 * (b - p) ^ w2) := by ring
          _ = b / (p ^ w1 * (b - p) ^ w2) := by rw [hb_pow]
          _ = (b * p ^ w2) / (p ^ w2 * p ^ w1 * (b - p) ^ w2) := by
            have hp2 : p ^ w2 ≠ 0 := (Real.rpow_pos_of_pos hp w2).ne'
            field_simp [hp2]
          _ = (b * p ^ w2) / (p * (b - p) ^ w2) := by rw [hp_pow]
          _ = (b / p) * (p ^ ((b - p) / b) / (b - p) ^ ((b - p) / b)) := by
            dsimp only [w2]; ring
      calc
        x1 ^ w1 * ((b / (b - p)) ^ w2 * α ^ w2 * s ^ (b - p))
            = ((b / p) ^ w1 * (b / (b - p)) ^ w2) * α ^ w2 * s ^ (b - p) := by ring
        _ = (b / p) * (p / (b - p)) ^ ((b - p) / b) * α ^ ((b - p) / b) * s ^ (b - p) := by
          rw [hcoeff]
    have hden_ge :
        (b / p) * (p / (b - p)) ^ ((b - p) / b) * α ^ ((b - p) / b) * s ^ (b - p) ≤
          1 + α * s ^ b := by
      rw [← harith, ← hgeom]
      exact hweighted
    have hden_pos :
        0 < (b / p) * (p / (b - p)) ^ ((b - p) / b) * α ^ ((b - p) / b) * s ^ (b - p) := by
      positivity
    have hdiv :
        etaAlphaBP α b p s ≤
          α * s ^ (b - p) /
            ((b / p) * (p / (b - p)) ^ ((b - p) / b) * α ^ ((b - p) / b) * s ^ (b - p)) := by
      rw [etaAlphaBP_def]
      exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
    refine hdiv.trans_eq ?_
    have hs_ne : s ^ (b - p) ≠ 0 := (Real.rpow_pos_of_pos hs_pos (b - p)).ne'
    have hinv_pow : ((p / (b - p)) ^ ((b - p) / b))⁻¹ = ((b - p) / p) ^ ((b - p) / b) := by
      rw [← Real.inv_rpow (div_pos hp hbp).le, inv_div]
    have hα_div : α / α ^ ((b - p) / b) = α ^ (p / b) := by
      calc
        α / α ^ ((b - p) / b)
            = α ^ (1 : ℝ) / α ^ ((b - p) / b) := by rw [Real.rpow_one]
        _ = α ^ (1 - (b - p) / b) := (Real.rpow_sub hα 1 ((b - p) / b)).symm
        _ = α ^ (p / b) := by
          congr 1
          field_simp [hb.ne']
          ring
    calc
      α * s ^ (b - p) /
          ((b / p) * (p / (b - p)) ^ ((b - p) / b) * α ^ ((b - p) / b) * s ^ (b - p))
          = (p / b) * ((p / (b - p)) ^ ((b - p) / b))⁻¹ * (α / α ^ ((b - p) / b)) := by
            have hp_ne : ((p / (b - p)) ^ ((b - p) / b)) ≠ 0 :=
              (Real.rpow_pos_of_pos (div_pos hp hbp) _).ne'
            have hα_ne : α ^ ((b - p) / b) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
            field_simp [hb.ne', hp.ne', hs_ne, hp_ne, hα_ne]
      _ = (p / b) * ((b - p) / p) ^ ((b - p) / b) * α ^ (p / b) := by
            rw [hinv_pow, hα_div]

/-- Global maximum characterization for `etaAlphaBP`: on $[0, \infty)$, `etaAlphaBP α b p`
attains its maximum at $s_0 = \left(\frac{b - p}{\alpha p}\right)^{1/b}$. -/
theorem isMaxOn_etaAlphaBP {α b p : ℝ} (hα : 0 < α) (hp : 0 < p) (hpb : p < b) :
    IsMaxOn (etaAlphaBP α b p) (Set.Ici 0) (((b - p) / (α * p)) ^ (1 / b)) := by
  intro s hs
  rw [etaAlphaBP_eval_max hα hp hpb]
  exact etaAlphaBP_le hα hp hpb hs

end LemmaBasic

end Papers.arxiv_2304_08035
