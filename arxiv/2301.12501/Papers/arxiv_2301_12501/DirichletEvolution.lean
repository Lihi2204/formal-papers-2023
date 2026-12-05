module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: L. Angelani and R. Garra,
"G-fractional diffusion on bounded domains in $\mathbb{R}^d$", arXiv:2301.12501 (v1),
https://arxiv.org/abs/2301.12501 (Fractal Fract. 2023, 7, 235). Original paper copyright (c) 2023
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2301_12501/README.md.
-/

public import PaperLib.Analysis.FractionalCalculus.ScaleCaputo
public import PaperLib.Analysis.PDE.BoxSineBasis
public import PaperLib.Analysis.PDE.DirichletSemigroup.Basic
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2301_12501.Defs

import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Analysis.SpecialFunctions.MittagLefflerSectorial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Canonical Dirichlet $g$-Fractional Evolution and Weak/Strong PDE Satisfaction

Develops weak $H^1_0(\Omega)$ Dirichlet Laplacian eigenbases on bounded open domains
$\Omega \subseteq \mathbb{R}^{d+1}$, proves canonical basis-independence of the Mittag-Leffler
propagator, constructs the basis-independent $g$-fractional Dirichlet evolution
$u(\cdot, t) \in L^2(\Omega)$, establishes instantaneous $H^1_0(\Omega)$ absorbing-boundary
regularity for $t > 0$, proves both weak $H^1_0(\Omega)$ variational and strong $L^2(\Omega)$
operator satisfaction of the $g$-fractional diffusion equation
$({}^C \partial_g^\alpha u)(\cdot, t) = D \nabla^2 u(\cdot, t)$, and demonstrates the failure of
strict eigenvalue monotonicity on $(0, 1)^2$ (`arXiv:2301.12501v1`).

## Main declarations

* `Papers.arxiv_2301_12501.IsDirichletLaplacianEigenbasis`,
  `Papers.arxiv_2301_12501.modalGFractionalPropagator_eq_of_isDirichletLaplacianEigenbasis`,
  `Papers.arxiv_2301_12501.exists_nat_isDirichletLaplacianEigenbasis_monotone`: weak
  $H^1_0(\Omega)$ Dirichlet Laplacian eigenbases, canonical basis-independence, and monotone
  $\mathbb{N}$-enumeration on bounded open domains in $\mathbb{R}^{d+1}$.
* `Papers.arxiv_2301_12501.dirichletGFractionalEvolution`,
  `Papers.arxiv_2301_12501.hasSum_dirichletGFractionalEvolution`,
  `Papers.arxiv_2301_12501.dirichletGFractionalEvolution_zero`,
  `Papers.arxiv_2301_12501.exists_w1p0_dirichletGFractionalEvolution`: canonical basis-independent
  $g$-fractional Dirichlet evolution, spectral series expansion, initial datum recovery, and
  instantaneous $H^1_0(\Omega)$ absorbing-boundary regularity.
* `Papers.arxiv_2301_12501.scaleCaputoDeriv_modal_eigenmode`,
  `Papers.arxiv_2301_12501.scaleCaputoDeriv_inner_dirichletGFractionalEvolution`,
  `Papers.arxiv_2301_12501.scaleCaputoDeriv_dirichletGFractionalEvolution`: temporal fractional
  eigenmode equation, weak $H^1_0(\Omega)$ variational PDE for arbitrary $u_0 \in L^2(\Omega)$, and
  strong $L^2(\Omega)$ operator PDE for $u_0 \in \mathrm{dom}(\Delta_{D,2})$.
* `Papers.arxiv_2301_12501.not_exists_isDirichletLaplacianEigenbasis_strictMono_unitSquare`:
  counterexample to strict eigenvalue ordering $\lambda_1 < \lambda_2 < \cdots$ in dimension
  $d = 2$.

## Source correspondence

* Section 2 (`Angelani_Garra.tex`, lines 84–146): `IsDirichletLaplacianEigenbasis`,
  `modalGFractionalPropagator_eq_of_isDirichletLaplacianEigenbasis`,
  `dirichletGFractionalEvolution`, `hasSum_dirichletGFractionalEvolution`,
  `dirichletGFractionalEvolution_eq_tsum`, `dirichletGFractionalEvolution_zero`,
  `exists_w1p0_dirichletGFractionalEvolution`, `scaleCaputoDeriv_modal_eigenmode`,
  `scaleCaputoDeriv_inner_dirichletGFractionalEvolution`,
  `scaleCaputoDeriv_dirichletGFractionalEvolution`,
  `not_exists_isDirichletLaplacianEigenbasis_strictMono_unitSquare`.
* Section 4 (`Angelani_Garra.tex`, lines 216–234):
  `isDirichletLaplacianEigenbasis_openBoxSineHilbertBasis`.

## Formalization Notes

See `README.md#formalization-notes` for a discussion of degenerate Dirichlet eigenvalues in
dimension $d \ge 2$ (`not_exists_isDirichletLaplacianEigenbasis_strictMono_unitSquare`), where
eigenvalues form a nondecreasing sequence $\lambda_1 \le \lambda_2 \le \cdots$ rather than a
strictly increasing one.
-/

public section

namespace Papers.arxiv_2301_12501

noncomputable section

open Bornology Filter MeasureTheory Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Section 1: Weak $H^1_0(\Omega)$ Dirichlet Eigenbases & Canonical Propagator -/

section DirichletEigenbasis

/-- Weak $H^1_0(\Omega)$ Dirichlet Laplacian eigenbasis predicate: a `HilbertBasis` of
$L^2(\Omega)$ indexed by `idx` together with modal eigenvalues $\kappa : \mathrm{idx} \to
\mathbb{R}$ such that every basis vector $e_k$ lifts to some $u_k \in H^1_0(\Omega)$ satisfying
$\int_\Omega \nabla u_k \cdot \nabla v = \kappa_k \langle u_k, v \rangle_{L^2(\Omega)}$ for all
$v \in H^1_0(\Omega)$. -/
def IsDirichletLaplacianEigenbasis {ι idx : Type*} [Fintype ι] [DecidableEq ι]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    (basis : HilbertBasis idx ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))))
    (κ : idx → ℝ) : Prop :=
  ∀ k : idx, ∃ u : W1p0 volume Omega 2,
    W1p.value (u : W1p volume Omega 2) = basis k ∧
    ∀ v : W1p0 volume Omega 2,
      energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
        κ k * ⟪W1p.value (u : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ

@[simp, grind =]
theorem isDirichletLaplacianEigenbasis_iff {ι idx : Type*} [Fintype ι] [DecidableEq ι]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    {basis : HilbertBasis idx ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))))}
    {κ : idx → ℝ} :
    IsDirichletLaplacianEigenbasis basis κ ↔
      ∀ k : idx, ∃ u : W1p0 volume Omega 2,
        W1p.value (u : W1p volume Omega 2) = basis k ∧
        ∀ v : W1p0 volume Omega 2,
          energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Omega 2) (v : W1p volume Omega 2) =
            κ k * ⟪W1p.value (u : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ :=
  Iff.rfl

private lemma energyFormH1_laplacian_eq_inner_gradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Omega : Opens (EuclideanSpace ℝ ι)} (u v : W1p volume Omega 2) :
    energyFormH1 (fun _ ↦ 1) 0 0 u v = ⟪W1p.gradient u, W1p.gradient v⟫_ℝ := by
  rw [energyFormH1_zero_zero_eq_setIntegral, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [matrixBilinearForm_one_apply, real_inner_comm]
  exact ((EuclideanSpace.inner_eq_star_dotProduct _ _).trans (dotProduct_comm _ _)).symm

/-- Every eigenvalue of a weak $H^1_0(\Omega)$ Dirichlet Laplacian eigenbasis is nonnegative. -/
theorem IsDirichletLaplacianEigenbasis.eigenvalue_nonneg {ι idx : Type*} [Fintype ι]
    [DecidableEq ι] {Omega : Opens (EuclideanSpace ℝ ι)}
    {basis : HilbertBasis idx ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))))}
    {κ : idx → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ) (k : idx) :
    0 ≤ κ k := by
  obtain ⟨u, hu_val, hu_eig⟩ := hb k
  have hk := hu_eig u
  rw [energyFormH1_laplacian_eq_inner_gradient, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, hu_val, basis.orthonormal.1 k, one_pow, mul_one] at hk
  linarith [sq_nonneg ‖W1p.gradient (u : W1p volume Omega 2)‖]

/-- **Canonical basis-independence of the Mittag-Leffler propagator.** For any two weak
$H^1_0(\Omega)$ Dirichlet Laplacian eigenbases `(basis₁, κ₁)` and `(basis₂, κ₂)` on $\Omega$
(over arbitrary index types `idx₁` and `idx₂`, allowing degenerate eigenspace rotations and
different enumerations), the modal propagators coincide as bounded operators on $L^2(\Omega)$. -/
theorem modalGFractionalPropagator_eq_of_isDirichletLaplacianEigenbasis
    {ι idx₁ idx₂ : Type*} [Fintype ι] [DecidableEq ι] {Omega : Opens (EuclideanSpace ℝ ι)}
    {basis₁ : HilbertBasis idx₁ ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))))}
    {κ₁ : idx₁ → ℝ}
    {basis₂ : HilbertBasis idx₂ ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))))}
    {κ₂ : idx₂ → ℝ}
    (hb₁ : IsDirichletLaplacianEigenbasis basis₁ κ₁)
    (hb₂ : IsDirichletLaplacianEigenbasis basis₂ κ₂) (α D s : ℝ) :
    modalGFractionalPropagator basis₁ κ₁ α D s = modalGFractionalPropagator basis₂ κ₂ α D s := by
  refine HilbertBasis.ext_inner_apply basis₁ basis₂ fun j i ↦ ?_
  have h1 : ⟪basis₂ j, modalGFractionalPropagator basis₁ κ₁ α D s (basis₁ i)⟫_ℝ =
      (if 0 < α ∧ α ≤ 1 ∧ 0 ≤ D ∧ 0 ≤ s ∧ 0 ≤ κ₁ i then
        Real.mittagLefflerOne α (-(κ₁ i * D * s ^ α)) else 0) * ⟪basis₂ j, basis₁ i⟫_ℝ := by
    rw [real_inner_comm, inner_modalGFractionalPropagator_left,
      inner_basis_modalGFractionalPropagator_eq basis₁ κ₁ α D s (basis₂ j) i, real_inner_comm]
  have h2 : ⟪basis₂ j, modalGFractionalPropagator basis₂ κ₂ α D s (basis₁ i)⟫_ℝ =
      (if 0 < α ∧ α ≤ 1 ∧ 0 ≤ D ∧ 0 ≤ s ∧ 0 ≤ κ₂ j then
        Real.mittagLefflerOne α (-(κ₂ j * D * s ^ α)) else 0) * ⟪basis₂ j, basis₁ i⟫_ℝ :=
    inner_basis_modalGFractionalPropagator_eq basis₂ κ₂ α D s (basis₁ i) j
  rw [h1, h2]
  by_cases hij : κ₁ i = κ₂ j
  · rw [hij]
  · obtain ⟨u₁, hv₁, he₁⟩ := hb₁ i
    obtain ⟨u₂, hv₂, he₂⟩ := hb₂ j
    have hsymm := energyFormH1_comm_of_isSymm_ae (mu := volume) (Omega := Omega) (c := 0)
      (ae_of_all _ fun _ ↦ Matrix.isSymm_one) (u₁ : W1p volume Omega 2) (u₂ : W1p volume Omega 2)
    rw [he₁ u₂, he₂ u₁, hv₁, hv₂, real_inner_comm (basis₁ i) (basis₂ j)] at hsymm
    have hcomm : ⟪basis₁ i, basis₂ j⟫_ℝ = ⟪basis₂ j, basis₁ i⟫_ℝ := real_inner_comm _ _
    rw [hcomm] at hsymm
    have hsub : (κ₁ i - κ₂ j) * ⟪basis₂ j, basis₁ i⟫_ℝ = 0 := by linear_combination hsymm
    rw [(mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hij), mul_zero, mul_zero]

/-- On every nonempty bounded open domain $\Omega \subseteq \mathbb{R}^{d+1}$, there exists an
$\mathbb{N}$-indexed weak $H^1_0(\Omega)$ Dirichlet Laplacian eigenbasis whose eigenvalues satisfy
$0 < \kappa_0$, $\kappa_0 \le \kappa_1 \le \cdots$, and $\lim_{k \to \infty} \kappa_k = +\infty$. -/
theorem exists_nat_isDirichletLaplacianEigenbasis_monotone {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty) :
    ∃ (basis : HilbertBasis ℕ ℝ
        (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))))
      (κ : ℕ → ℝ),
      IsDirichletLaplacianEigenbasis basis κ ∧
      0 < κ 0 ∧ Monotone κ ∧ Tendsto κ atTop atTop := by
  refine (exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone hOmega
    hOmega_nonempty).elim fun basis h ↦ h.elim fun κ h ↦ h.elim fun u h ↦ ?_
  exact ⟨basis, κ, fun k ↦ ⟨u k, h.2.2.2.2.1 k, h.2.2.2.2.2.1 k⟩, h.1, h.2.1, h.2.2.1⟩

/-- The canonical product sine Hilbert basis `TauCeti.PDE.openBoxSineHilbertBasis` on a nonempty
open coordinate box $\prod_{i \in \iota} (a_i, b_i)$ is a weak $H^1_0$ Dirichlet Laplacian
eigenbasis with eigenvalues `TauCeti.PDE.openBoxDirichletEigenvalue a b`. -/
theorem isDirichletLaplacianEigenbasis_openBoxSineHilbertBasis {ι : Type*} [Fintype ι]
    [DecidableEq ι] {a b : ι → ℝ} (hab : ∀ i, a i < b i) :
    IsDirichletLaplacianEigenbasis (openBoxSineHilbertBasis hab)
      (openBoxDirichletEigenvalue a b) :=
  fun k ↦ exists_w1p0_openBoxSineHilbertBasis hab k

/-! ### Section 2: Canonical $g$-Fractional Dirichlet Evolution & $H^1_0(\Omega)$ Regularity -/

/-- **Canonical basis-independent Dirichlet $g$-fractional evolution** $u(\cdot, t) \in L^2(\Omega)$
on an open domain $\Omega \subseteq \mathbb{R}^{d+1}$ for fractional order $\alpha$, diffusivity
$D$, scale function $g : \mathbb{R} \to \mathbb{R}$, and initial datum $u_0 \in L^2(\Omega)$. On
nonempty bounded $\Omega$, this evaluates the unique basis-independent Mittag-Leffler propagator at
scale $g(t)$ (and returns $0$ on empty or unbounded $\Omega$). -/
def dirichletGFractionalEvolution {d : ℕ} (Omega : Opens (EuclideanSpace ℝ (Fin (d + 1))))
    (α D : ℝ) (g : ℝ → ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (t : ℝ) : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))) := by
  classical
  exact if h : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∧
      (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty then
    let spec := exists_nat_isDirichletLaplacianEigenbasis_monotone h.1 h.2
    modalGFractionalPropagator spec.choose spec.choose_spec.choose α D (g t) u₀
  else
    0

/-- Identification of `Papers.arxiv_2301_12501.dirichletGFractionalEvolution` with
`Papers.arxiv_2301_12501.modalGFractionalPropagator` in **any** weak $H^1_0(\Omega)$ Dirichlet
Laplacian eigenbasis `(basis, κ)` (over any index type `idx`). -/
theorem dirichletGFractionalEvolution_eq_modalGFractionalPropagator {d : ℕ} {idx : Type*}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis idx ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : idx → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    (α D : ℝ) (g : ℝ → ℝ)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) (t : ℝ) :
    dirichletGFractionalEvolution Omega α D g u₀ t =
      modalGFractionalPropagator basis κ α D (g t) u₀ := by
  unfold dirichletGFractionalEvolution
  rw [dite_eq_left ⟨hOmega, hOmega_nonempty⟩]
  have hb₀ : IsDirichletLaplacianEigenbasis
      (exists_nat_isDirichletLaplacianEigenbasis_monotone hOmega hOmega_nonempty).choose
      (exists_nat_isDirichletLaplacianEigenbasis_monotone hOmega
        hOmega_nonempty).choose_spec.choose :=
    (exists_nat_isDirichletLaplacianEigenbasis_monotone hOmega
      hOmega_nonempty).choose_spec.choose_spec.1
  exact DFunLike.congr_fun (modalGFractionalPropagator_eq_of_isDirichletLaplacianEigenbasis
    hb₀ hb α D (g t)) u₀

/-- Expressing the Fourier modal projection $\langle \phi_k, u_0 \rangle_{L^2(\Omega)}$ as the set
integral $\int_\Omega \phi_k(x) u_0(x)\,dx$ (`Angelani_Garra.tex`, Eq. (2.10) `\label{u0n}`). -/
theorem inner_eq_setIntegral {ι : Type*} [Fintype ι] {Omega : Opens (EuclideanSpace ℝ ι)}
    (φ u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι)))) :
    ⟪φ, u₀⟫_ℝ = ∫ x in (Omega : Set (EuclideanSpace ℝ ι)), φ x * u₀ x := by
  rw [L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

/-- Unconditional $L^2(\Omega)$ spectral series expansion (`Angelani_Garra.tex`, Eq. (2.9)
`\label{urt}`) of `dirichletGFractionalEvolution` in any weak $H^1_0(\Omega)$ Dirichlet Laplacian
eigenbasis `(basis, κ)`. -/
theorem hasSum_dirichletGFractionalEvolution {d : ℕ} {idx : Type*}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis idx ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : idx → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    {α D : ℝ} {g : ℝ → ℝ} {t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hgt : 0 ≤ g t)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    HasSum (fun k : idx ↦
        Real.mittagLefflerOne α (-(κ k * D * g t ^ α)) • ⟪basis k, u₀⟫_ℝ • basis k)
      (dirichletGFractionalEvolution Omega α D g u₀ t) := by
  rw [dirichletGFractionalEvolution_eq_modalGFractionalPropagator hOmega hOmega_nonempty hb]
  exact hasSum_modalGFractionalPropagator basis hα0 hα1 hD hgt hb.eigenvalue_nonneg u₀

/-- `tsum` spectral expansion of `dirichletGFractionalEvolution` in any weak $H^1_0(\Omega)$
Dirichlet Laplacian eigenbasis `(basis, κ)`. -/
theorem dirichletGFractionalEvolution_eq_tsum {d : ℕ} {idx : Type*}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis idx ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : idx → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    {α D : ℝ} {g : ℝ → ℝ} {t : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hgt : 0 ≤ g t)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    dirichletGFractionalEvolution Omega α D g u₀ t =
      ∑' k : idx, Real.mittagLefflerOne α (-(κ k * D * g t ^ α)) • ⟪basis k, u₀⟫_ℝ • basis k :=
  (hasSum_dirichletGFractionalEvolution hOmega hOmega_nonempty hb hα0 hα1 hD hgt u₀).tsum_eq.symm

/-- Initial condition $u(\cdot, 0) = u_0$ (`Angelani_Garra.tex`, Eq. (2.3)) whenever $g(0) = 0$. -/
@[simp]
theorem dirichletGFractionalEvolution_zero {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α D : ℝ} {g : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hD : 0 ≤ D) (hg0 : g 0 = 0)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    dirichletGFractionalEvolution Omega α D g u₀ 0 = u₀ := by
  obtain ⟨basis, κ, hb, -, -, -⟩ :=
    exists_nat_isDirichletLaplacianEigenbasis_monotone hOmega hOmega_nonempty
  rw [dirichletGFractionalEvolution_eq_modalGFractionalPropagator hOmega hOmega_nonempty hb, hg0,
    modalGFractionalPropagator_zero_scale basis hα0 hα1 hD hb.eigenvalue_nonneg,
    ContinuousLinearMap.id_apply]

private lemma mittagLeffler_resolvent_memℓp {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (basis : HilbertBasis ℕ ℝ H) {κ : ℕ → ℝ} (hκ_pos : ∀ k, 0 < κ k)
    {α D gt : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (hgt : 0 < gt) (u₀ : H) :
    Memℓp (fun k : ℕ ↦ (1 + κ k) *
      Real.mittagLefflerOne α (-(κ k * D * gt ^ α)) * ⟪basis k, u₀⟫_ℝ) 2 := by
  obtain ⟨C, -, hml_bd⟩ := Real.exists_abs_mittagLeffler_neg_le_div_one_add hα0
    (by linarith : α < 2) 1
  set s : ℝ := D * gt ^ α
  have hs : 0 < s := mul_pos hD (Real.rpow_pos_of_pos hgt α)
  let M : ℝ := (1 + s⁻¹) * C
  refine ((basis.repr u₀).prop.const_smul M).mono' fun k ↦ ?_
  have hξ : 0 ≤ κ k * D * gt ^ α :=
    mul_nonneg (mul_nonneg (hκ_pos k).le hD.le) (Real.rpow_nonneg hgt.le α)
  have hbd := hml_bd (κ k * D * gt ^ α) hξ
  have heq : 1 + κ k * D * gt ^ α = 1 + κ k * s := by dsimp only [s]; ring
  rw [heq, ← Real.mittagLefflerOne_def] at hbd
  have hden : 0 < 1 + κ k * s := add_pos zero_lt_one (mul_pos (hκ_pos k) hs)
  have hrat : (1 + κ k) * |Real.mittagLefflerOne α (-(κ k * D * gt ^ α))| ≤ M := by
    have h1 : 1 + κ k ≤ (1 + s⁻¹) * (1 + κ k * s) := by
      have hk_eq : κ k = s⁻¹ * (κ k * s) := by field_simp [hs.ne']
      nlinarith [inv_pos.mpr hs, hκ_pos k, hk_eq]
    calc (1 + κ k) * |Real.mittagLefflerOne α (-(κ k * D * gt ^ α))|
        ≤ (1 + κ k) * (C / (1 + κ k * s)) :=
          mul_le_mul_of_nonneg_left hbd (by linarith [hκ_pos k])
      _ ≤ M := by
          rw [mul_div_assoc', div_le_iff₀ hden]
          dsimp only [M]
          have hC_nn : 0 ≤ C := by
            have := (abs_nonneg _).trans hbd
            exact (div_nonneg_iff.mp this).resolve_right
              (fun h ↦ not_le_of_gt hden h.2) |>.1
          nlinarith
  have hrhs : ‖(M • (basis.repr u₀ : ℕ → ℝ)) k‖ = |M| * |⟪basis k, u₀⟫_ℝ| := by
    rw [Pi.smul_apply, smul_eq_mul, basis.repr_apply_apply, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs]
  rw [hrhs, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  calc |1 + κ k| * |Real.mittagLefflerOne α (-(κ k * D * gt ^ α))| * |⟪basis k, u₀⟫_ℝ|
      = (1 + κ k) * |Real.mittagLefflerOne α (-(κ k * D * gt ^ α))| * |⟪basis k, u₀⟫_ℝ| := by
        rw [abs_of_pos (by linarith [hκ_pos k])]
    _ ≤ M * |⟪basis k, u₀⟫_ℝ| := mul_le_mul_of_nonneg_right hrat (abs_nonneg _)
    _ ≤ |M| * |⟪basis k, u₀⟫_ℝ| := mul_le_mul_of_nonneg_right (le_abs_self M) (abs_nonneg _)

private lemma dirichletResolventW1p0_eigenfunction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Omega : Opens E)
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Omega : Set E)))}
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hu_val : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (hu_eig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      ⟪W1p.gradient (u k : W1p volume Omega 2), W1p.gradient (v : W1p volume Omega 2)⟫_ℝ =
        κ k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    (k : ℕ) :
    dirichletResolventW1p0 Omega one_pos (basis k) = (1 + κ k)⁻¹ • u k := by
  have hκ_nn : 0 ≤ κ k := by
    have hk := hu_eig k (u k)
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu_val k, basis.orthonormal.1 k,
      one_pow, mul_one] at hk
    linarith [sq_nonneg ‖W1p.gradient (u k : W1p volume Omega 2)‖]
  have hpos : 0 < 1 + κ k := by linarith
  refine (eq_dirichletResolventW1p0 Omega one_pos fun v ↦ ?_).symm
  rw [map_smul, smul_apply, smul_eq_mul, dirichletForm_apply, one_mul, hu_eig k v, hu_val k]
  have hmul : (1 + κ k)⁻¹ * (κ k * ⟪basis k, W1p.value (v : W1p volume Omega 2)⟫_ℝ +
      ⟪basis k, W1p.value (v : W1p volume Omega 2)⟫_ℝ) =
      ⟪basis k, W1p.value (v : W1p volume Omega 2)⟫_ℝ := by
    calc (1 + κ k)⁻¹ * (κ k * ⟪basis k, W1p.value (v : W1p volume Omega 2)⟫_ℝ +
            ⟪basis k, W1p.value (v : W1p volume Omega 2)⟫_ℝ)
        = ((1 + κ k)⁻¹ * (1 + κ k)) * ⟪basis k, W1p.value (v : W1p volume Omega 2)⟫_ℝ := by ring
      _ = ⟪basis k, W1p.value (v : W1p volume Omega 2)⟫_ℝ := by
          rw [inv_mul_cancel₀ hpos.ne', one_mul]
  exact hmul

private lemma hasSum_dirichletResolventW1p0_eigenseries {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (Omega : Opens E)
    {basis : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Omega : Set E)))}
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hκ_pos : ∀ k, 0 < κ k)
    (hu_val : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (hu_eig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      ⟪W1p.gradient (u k : W1p volume Omega 2), W1p.gradient (v : W1p volume Omega 2)⟫_ℝ =
        κ k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ)
    {α D gt : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (hgt : 0 < gt)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set E))) :
    ∃ U : W1p0 volume Omega 2,
      HasSum (fun k : ℕ ↦
        (Real.mittagLefflerOne α (-(κ k * D * gt ^ α)) * ⟪basis k, u₀⟫_ℝ) • u k) U ∧
      HasSum (fun k : ℕ ↦
        Real.mittagLefflerOne α (-(κ k * D * gt ^ α)) • ⟪basis k, u₀⟫_ℝ • basis k)
        (W1p.value (U : W1p volume Omega 2)) := by
  let coeff : lp (fun _ : ℕ ↦ ℝ) 2 :=
    ⟨fun k ↦ (1 + κ k) * Real.mittagLefflerOne α (-(κ k * D * gt ^ α)) * ⟪basis k, u₀⟫_ℝ,
      mittagLeffler_resolvent_memℓp basis hκ_pos hα0 hα1 hD hgt u₀⟩
  have hcoeff_apply : ∀ k : ℕ, coeff k =
      (1 + κ k) * Real.mittagLefflerOne α (-(κ k * D * gt ^ α)) * ⟪basis k, u₀⟫_ℝ :=
    fun _ ↦ rfl
  let U : W1p0 volume Omega 2 := dirichletResolventW1p0 Omega one_pos (basis.repr.symm coeff)
  have hsumW : HasSum (fun k : ℕ ↦
      (Real.mittagLefflerOne α (-(κ k * D * gt ^ α)) * ⟪basis k, u₀⟫_ℝ) • u k) U := by
    refine ((dirichletResolventW1p0 Omega one_pos).hasSum
      (basis.hasSum_repr_symm coeff)).congr_fun fun k ↦ ?_
    have hpos : 0 < 1 + κ k := by linarith [hκ_pos k]
    have hscalar : coeff k * (1 + κ k)⁻¹ =
        Real.mittagLefflerOne α (-(κ k * D * gt ^ α)) * ⟪basis k, u₀⟫_ℝ := by
      rw [hcoeff_apply k]
      field_simp [hpos.ne']
    rw [map_smul, dirichletResolventW1p0_eigenfunction Omega hu_val hu_eig k, smul_smul, hscalar]
  have hsumL2 : HasSum (fun k : ℕ ↦
      Real.mittagLefflerOne α (-(κ k * D * gt ^ α)) • ⟪basis k, u₀⟫_ℝ • basis k)
      (W1p.value (U : W1p volume Omega 2)) := by
    rw [← W1p0.valueL_apply]
    exact ((W1p0.valueL (mu := volume) (Omega := Omega) (p := 2)).hasSum hsumW).congr_fun
      fun k ↦ by rw [map_smul, W1p0.valueL_apply, hu_val k, mul_smul]
  exact ⟨U, hsumW, hsumL2⟩

private lemma exists_w1p0_hasSum_of_eigenbasis {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α D : ℝ} {g : ℝ → ℝ} {t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (hgt : 0 < g t)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : ℕ → ℝ} {u : ℕ → W1p0 volume Omega 2}
    (hκ_pos : ∀ k, 0 < κ k)
    (hu_val : ∀ k, W1p.value (u k : W1p volume Omega 2) = basis k)
    (hu_eig : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
        κ k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ) :
    ∃ U : W1p0 volume Omega 2,
      W1p.value (U : W1p volume Omega 2) = dirichletGFractionalEvolution Omega α D g u₀ t ∧
      HasSum (fun k : ℕ ↦
        (Real.mittagLefflerOne α (-(κ k * D * g t ^ α)) * ⟪basis k, u₀⟫_ℝ) • u k) U := by
  have hu_eig_grad : ∀ (k : ℕ) (v : W1p0 volume Omega 2),
      ⟪W1p.gradient (u k : W1p volume Omega 2), W1p.gradient (v : W1p volume Omega 2)⟫_ℝ =
        κ k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ :=
    fun k v ↦ (energyFormH1_laplacian_eq_inner_gradient _ _).symm.trans (hu_eig k v)
  have hb : IsDirichletLaplacianEigenbasis basis κ := fun k ↦ ⟨u k, hu_val k, hu_eig k⟩
  exact (hasSum_dirichletResolventW1p0_eigenseries Omega hκ_pos hu_val hu_eig_grad hα0 hα1 hD hgt
    u₀).elim fun U hU ↦ ⟨U, hU.2.unique (hasSum_dirichletGFractionalEvolution hOmega
      hOmega_nonempty hb hα0 hα1.le hD.le hgt.le u₀), hU.1⟩

/-- **Instantaneous $H^1_0(\Omega)$ absorbing-boundary regularity** (`Angelani_Garra.tex`, Eq.
(2.4) `\label{bc}`): for any nonempty bounded open domain $\Omega \subseteq \mathbb{R}^{d+1}$,
fractional order $0 < \alpha < 1$, diffusivity $D > 0$, positive scale value $g(t) > 0$, and
arbitrary initial profile $u_0 \in L^2(\Omega)$, the evolution $u(\cdot, t)$ belongs to
$H^1_0(\Omega)$ (encoding the homogeneous Dirichlet boundary condition $u|_{\partial\Omega} = 0$),
and for any weak Dirichlet eigenbasis `(basis, κ, u)` with positive eigenvalues, its modal series
converges unconditionally in the $H^1_0(\Omega)$ Sobolev norm. -/
theorem exists_w1p0_dirichletGFractionalEvolution {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α D : ℝ} {g : ℝ → ℝ} {t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (hgt : 0 < g t)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    ∃ U : W1p0 volume Omega 2,
      W1p.value (U : W1p volume Omega 2) = dirichletGFractionalEvolution Omega α D g u₀ t ∧
      ∀ (basis : HilbertBasis ℕ ℝ
          (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))))
        (κ : ℕ → ℝ) (u : ℕ → W1p0 volume Omega 2),
        (∀ k, 0 < κ k) →
        (∀ k, W1p.value (u k : W1p volume Omega 2) = basis k) →
        (∀ (k : ℕ) (v : W1p0 volume Omega 2),
          energyFormH1 (fun _ ↦ 1) 0 0 (u k : W1p volume Omega 2) (v : W1p volume Omega 2) =
            κ k * ⟪W1p.value (u k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ) →
        HasSum (fun k : ℕ ↦
          (Real.mittagLefflerOne α (-(κ k * D * g t ^ α)) * ⟪basis k, u₀⟫_ℝ) • u k) U := by
  refine (exists_hilbertBasis_nat_isDirichletEigenvalue_laplacian_monotone hOmega
    hOmega_nonempty).elim fun basis₀ h ↦ h.elim fun κ₀ h ↦ h.elim fun u₀_eig h ↦ ?_
  have hpos₀ : ∀ k, 0 < κ₀ k := fun k ↦ lt_of_lt_of_le h.1 (h.2.1 (Nat.zero_le k))
  refine (exists_w1p0_hasSum_of_eigenbasis hOmega hOmega_nonempty hα0 hα1 hD hgt u₀ hpos₀
    h.2.2.2.2.1 h.2.2.2.2.2.1).elim fun U₀ hU₀ ↦ ?_
  refine ⟨U₀, hU₀.1, fun basis κ u hκ_pos hu_val hu_eig ↦ ?_⟩
  refine (exists_w1p0_hasSum_of_eigenbasis hOmega hOmega_nonempty hα0 hα1 hD hgt u₀ hκ_pos hu_val
    hu_eig).elim fun U' hU' ↦ ?_
  have hU_eq : U' = U₀ := Subtype.ext (W1p.ext_value (hU'.1.trans hU₀.1.symm))
  exact hU_eq ▸ hU'.2

/-! ### Section 3: Temporal Eigen-Equation & Weak/Strong $g$-Fractional PDE Satisfaction -/

/-- **Separated-variables temporal $g$-fractional eigen-equation** (`Angelani_Garra.tex`, Eqs.
(2.6)–(2.7) `\label{Teq}`): for $0 < \alpha < 1$, $t > 0$, an admissible scale $g$, and any
eigenmode $(\kappa_k, e_k)$ of a weak Dirichlet eigenbasis, the temporal mode
$s \mapsto E_\alpha(-\kappa_k D g(s)^\alpha) e_k$ is $g$-Caputo integrable on $(0, t)$ and solves
$({}^C D_{0^+}^{\alpha, g}(s \mapsto E_\alpha(-\kappa_k D g(s)^\alpha) e_k))(t) =
-\kappa_k D E_\alpha(-\kappa_k D g(t)^\alpha) e_k$. -/
theorem scaleCaputoDeriv_modal_eigenmode {ι idx : Type*} [Fintype ι]
    {Omega : Opens (EuclideanSpace ℝ ι)}
    {basis : HilbertBasis idx ℝ (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))))}
    {κ : idx → ℝ} {α D t : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t) (hg : IsAdmissibleScale g) (k : idx) :
    ScaleCaputoIntegrable α 0 g
        (fun s ↦ Real.mittagLefflerOne α (-(κ k * D * g s ^ α)) • basis k) t ∧
      scaleCaputoDeriv α 0 g
        (fun s ↦ Real.mittagLefflerOne α (-(κ k * D * g s ^ α)) • basis k) t =
        -(κ k * D) • (Real.mittagLefflerOne α (-(κ k * D * g t ^ α)) • basis k) := by
  let L : ℝ →L[ℝ] Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ ι))) :=
    ContinuousLinearMap.toSpanSingleton ℝ (basis k)
  let f₀ : ℝ → ℝ := fun s ↦ Real.mittagLefflerOne α ((-(κ k * D)) * g s ^ α) • (1 : ℝ)
  have hf₀_int : ScaleCaputoIntegrable α 0 g f₀ t :=
    scaleCaputoIntegrable_mittagLefflerOne_rpow hα0 hα1 (-(κ k * D)) (1 : ℝ) ht hg.zero
      (hg.continuousOn_Icc ht.le) (hg.differentiableOn_Ioo (b := t) le_rfl)
      fun s hs ↦ hg.2.2.2 s hs.1
  have hf₀_eval := scaleCaputoDeriv_mittagLefflerOne_rpow hα0 hα1 (-(κ k * D)) (1 : ℝ) ht hg.zero
    (hg.continuousOn_Icc ht.le) (hg.differentiableOn_Ioo (b := t) le_rfl)
    fun s hs ↦ hg.2.2.2 s hs.1
  have hcomp_eq : (fun s ↦ Real.mittagLefflerOne α (-(κ k * D * g s ^ α)) • basis k) = L ∘ f₀ := by
    ext s
    simp [L, f₀, neg_mul]
  have hf₀_diff : ∀ s > 0, DifferentiableAt ℝ f₀ s := by
    intro s hs
    have hd := (Real.hasDerivAt_mittagLefflerOne_neg_mul_rpow_comp hα0 (κ k * D)
      (hg.pos_of_pos hs) (hg.hasDerivAt hs)).differentiableAt
    have hfun : f₀ = fun r ↦ Real.mittagLefflerOne α (-(κ k * D * g r ^ α)) := by
      ext r; simp [f₀, neg_mul]
    rw [hfun]
    exact hd
  rw [hcomp_eq]
  refine ⟨?_, ?_⟩
  · rw [scaleCaputoIntegrable_iff] at hf₀_int ⊢
    have hderiv_comp : EqOn (fun s ↦ ((g t - g s) ^ (-α) / Real.Gamma (1 - α)) • deriv (L ∘ f₀) s)
        (fun s ↦ L (((g t - g s) ^ (-α) / Real.Gamma (1 - α)) • deriv f₀ s)) (Ioo 0 t) := by
      intro s hs
      have hd_comp : deriv (L ∘ f₀) s = L (deriv f₀ s) :=
        (L.hasFDerivAt.comp_hasDerivAt s (hf₀_diff s hs.1).hasDerivAt).deriv
      dsimp only
      rw [hd_comp, map_smul]
    exact (L.integrable_comp hf₀_int).congr
      ((ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun s hs ↦ (hderiv_comp hs).symm))
  · rw [scaleCaputoDeriv_def]
    have hderiv_comp : EqOn (fun s ↦ ((g t - g s) ^ (-α) / Real.Gamma (1 - α)) • deriv (L ∘ f₀) s)
        (fun s ↦ L (((g t - g s) ^ (-α) / Real.Gamma (1 - α)) • deriv f₀ s)) (Ioo 0 t) := by
      intro s hs
      have hd_comp : deriv (L ∘ f₀) s = L (deriv f₀ s) :=
        (L.hasFDerivAt.comp_hasDerivAt s (hf₀_diff s hs.1).hasDerivAt).deriv
      dsimp only
      rw [hd_comp, map_smul]
    rw [setIntegral_congr_fun measurableSet_Ioo hderiv_comp, L.integral_comp_comm hf₀_int,
      ← scaleCaputoDeriv_def, hf₀_eval]
    simp [L, neg_mul, smul_smul]

/-- **Weak $H^1_0(\Omega)$ modal $g$-fractional diffusion equation** (`Angelani_Garra.tex`, Eq.
(2.1) `\label{GFDE}`): for any nonempty bounded open domain $\Omega \subseteq \mathbb{R}^{d+1}$,
$0 < \alpha < 1$, $D > 0$, admissible scale $g$, initial datum $u_0 \in L^2(\Omega)$, and any weak
Dirichlet eigenmode $(\kappa_k, \phi_k)$ lifted by $u_k \in H^1_0(\Omega)$, the projected trajectory
$s \mapsto \langle \phi_k, u(\cdot, s)\rangle_{L^2(\Omega)}$ satisfies
$({}^C D_{0^+}^{\alpha, g}\langle \phi_k, u(\cdot, \cdot)\rangle)(t) =
-D \int_\Omega \nabla u(\cdot, t) \cdot \nabla u_k\,dx$ for every $t > 0$. -/
theorem scaleCaputoDeriv_inner_dirichletGFractionalEvolution {d : ℕ} {idx : Type*}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis idx ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : idx → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    {α D t : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (ht : 0 < t) (hg : IsAdmissibleScale g)
    (u₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))
    (k : idx) :
    ScaleCaputoIntegrable α 0 g
        (fun s ↦ ⟪basis k, dirichletGFractionalEvolution Omega α D g u₀ s⟫_ℝ) t ∧
      ∀ (U_t u_k : W1p0 volume Omega 2),
        W1p.value (U_t : W1p volume Omega 2) = dirichletGFractionalEvolution Omega α D g u₀ t →
        W1p.value (u_k : W1p volume Omega 2) = basis k →
        (∀ v : W1p0 volume Omega 2,
          energyFormH1 (fun _ ↦ 1) 0 0 (u_k : W1p volume Omega 2) (v : W1p volume Omega 2) =
            κ k * ⟪W1p.value (u_k : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ) →
        scaleCaputoDeriv α 0 g
            (fun s ↦ ⟪basis k, dirichletGFractionalEvolution Omega α D g u₀ s⟫_ℝ) t =
          -D * energyFormH1 (fun _ ↦ 1) 0 0 (U_t : W1p volume Omega 2)
            (u_k : W1p volume Omega 2) := by
  have hmode : ∀ s > 0,
      ⟪basis k, dirichletGFractionalEvolution Omega α D g u₀ s⟫_ℝ =
        Real.mittagLefflerOne α ((-(κ k * D)) * g s ^ α) * ⟪basis k, u₀⟫_ℝ := by
    intro s hs
    rw [dirichletGFractionalEvolution_eq_modalGFractionalPropagator hOmega hOmega_nonempty hb,
      inner_basis_modalGFractionalPropagator basis hα0 hα1.le hD.le (hg.pos_of_pos hs).le
        hb.eigenvalue_nonneg u₀ k, neg_mul]
  have hcongr_eq : EqOn (fun s ↦ ⟪basis k, dirichletGFractionalEvolution Omega α D g u₀ s⟫_ℝ)
      (fun s ↦ Real.mittagLefflerOne α ((-(κ k * D)) * g s ^ α) * ⟪basis k, u₀⟫_ℝ) (Ioo 0 t) :=
    fun s hs ↦ hmode s hs.1
  have hint0 : ScaleCaputoIntegrable α 0 g
      (fun s ↦ Real.mittagLefflerOne α ((-(κ k * D)) * g s ^ α) * ⟪basis k, u₀⟫_ℝ) t := by
    simpa [smul_eq_mul] using scaleCaputoIntegrable_mittagLefflerOne_rpow hα0 hα1
      (-(κ k * D)) ⟪basis k, u₀⟫_ℝ ht hg.zero (hg.continuousOn_Icc ht.le)
      (hg.differentiableOn_Ioo (b := t) le_rfl) fun s hs ↦ hg.2.2.2 s hs.1
  refine ⟨(scaleCaputoIntegrable_congr (eqOn_refl g _) hcongr_eq).mpr hint0, ?_⟩
  intro U_t u_k hUt huk huk_eig
  have hsymm := energyFormH1_comm_of_isSymm_ae (mu := volume) (Omega := Omega) (c := 0)
    (ae_of_all _ fun _ ↦ Matrix.isSymm_one) (U_t : W1p volume Omega 2) (u_k : W1p volume Omega 2)
  rw [hsymm, huk_eig U_t, hUt, huk, real_inner_comm]
  rw [scaleCaputoDeriv_congr (eqOn_refl g _) hcongr_eq]
  have heval := scaleCaputoDeriv_mittagLefflerOne_rpow hα0 hα1 (-(κ k * D)) ⟪basis k, u₀⟫_ℝ ht
    hg.zero (hg.continuousOn_Icc ht.le) (hg.differentiableOn_Ioo (b := t) le_rfl)
    fun s hs ↦ hg.2.2.2 s hs.1
  simp only [smul_eq_mul] at heval
  rw [heval]
  have hcomm_t : ⟪dirichletGFractionalEvolution Omega α D g u₀ t, basis k⟫_ℝ =
      ⟪basis k, dirichletGFractionalEvolution Omega α D g u₀ t⟫_ℝ := real_inner_comm _ _
  rw [hcomm_t, hmode t ht]
  ring

private lemma inner_dirichletResolventL2_basis_eq {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : ℕ → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    (f₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) (k : ℕ) :
    ⟪basis k, dirichletResolventL2 Omega one_pos f₀⟫_ℝ = (1 + κ k)⁻¹ * ⟪basis k, f₀⟫_ℝ := by
  classical
  let u : ℕ → W1p0 volume Omega 2 := fun j ↦ Classical.choose (hb j)
  have hu_val : ∀ j, W1p.value (u j : W1p volume Omega 2) = basis j :=
    fun j ↦ (Classical.choose_spec (hb j)).1
  have hu_grad : ∀ (j : ℕ) (v : W1p0 volume Omega 2),
      ⟪W1p.gradient (u j : W1p volume Omega 2), W1p.gradient (v : W1p volume Omega 2)⟫_ℝ =
      κ j * ⟪W1p.value (u j : W1p volume Omega 2), W1p.value (v : W1p volume Omega 2)⟫_ℝ :=
    fun j v ↦ (energyFormH1_laplacian_eq_inner_gradient _ _).symm.trans
      ((Classical.choose_spec (hb j)).2 v)
  have hres := dirichletResolventW1p0_eigenfunction Omega hu_val hu_grad k
  have hresL2 : dirichletResolventL2 Omega one_pos (basis k) = (1 + κ k)⁻¹ • basis k := by
    rw [dirichletResolventL2_apply, hres, ← W1p0.valueL_apply, map_smul,
      W1p0.valueL_apply, hu_val k]
  rw [real_inner_comm, dirichletResolventL2_symm, hresL2, real_inner_smul_right, real_inner_comm]

private lemma resolvent_modal_coeff_le {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : ℕ → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ) (hκ_pos : ∀ k, 0 < κ k)
    (f₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) (k : ℕ) :
    κ k * |⟪basis k, dirichletResolventL2 Omega one_pos f₀⟫_ℝ| ≤ |⟪basis k, f₀⟫_ℝ| := by
  rw [inner_dirichletResolventL2_basis_eq hb f₀ k, abs_mul,
    abs_of_pos (inv_pos.mpr (by linarith [hκ_pos k])), ← mul_assoc]
  refine mul_le_of_le_one_left (abs_nonneg _) ?_
  rw [mul_inv_le_iff₀ (by linarith [hκ_pos k])]
  linarith

private lemma resolvent_deriv_coeff_memℓp {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : ℕ → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ) (hκ_pos : ∀ k, 0 < κ k)
    {α D s : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (hs : 0 < s) (hg : IsAdmissibleScale g)
    (f₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    Memℓp (fun k : ℕ ↦ -κ k * D * deriv g s * g s ^ (α - 1) *
      Real.mittagLeffler α α (-(κ k * D * g s ^ α)) *
      ⟪basis k, dirichletResolventL2 Omega one_pos f₀⟫_ℝ) 2 := by
  have hgs : 0 < g s := hg.pos_of_pos hs
  have hpre : 0 ≤ D * deriv g s * g s ^ (α - 1) * (Real.Gamma α)⁻¹ := by
    have := hg.2.2.2 s hs
    have := Real.Gamma_pos_of_pos hα0
    have := Real.rpow_pos_of_pos hgs (α - 1)
    positivity
  refine ((basis.repr f₀).prop.const_smul
    (D * deriv g s * g s ^ (α - 1) * (Real.Gamma α)⁻¹)).mono' fun k ↦ ?_
  have hml_nn : 0 ≤ Real.mittagLeffler α α (-(κ k * D * g s ^ α)) :=
    (Real.mittagLeffler_neg_pos hα0 hα1.le le_rfl
      (mul_nonneg (mul_nonneg (hκ_pos k).le hD.le) (Real.rpow_nonneg hgs.le α))).le
  have hml_le : Real.mittagLeffler α α (-(κ k * D * g s ^ α)) ≤ (Real.Gamma α)⁻¹ :=
    Real.mittagLeffler_neg_le_inv_Gamma hα0 hα1.le le_rfl
      (mul_nonneg (mul_nonneg (hκ_pos k).le hD.le) (Real.rpow_nonneg hgs.le α))
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  change |-κ k * D * deriv g s * g s ^ (α - 1) *
        Real.mittagLeffler α α (-(κ k * D * g s ^ α)) *
        ⟪basis k, dirichletResolventL2 Omega one_pos f₀⟫_ℝ| ≤
    |(D * deriv g s * g s ^ (α - 1) * (Real.Gamma α)⁻¹) * (basis.repr f₀) k|
  rw [basis.repr_apply_apply,
    abs_mul (D * deriv g s * g s ^ (α - 1) * (Real.Gamma α)⁻¹), abs_of_nonneg hpre,
    abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (hκ_pos k),
    abs_of_pos hD, abs_of_pos (hg.2.2.2 s hs),
    abs_of_pos (Real.rpow_pos_of_pos hgs _), abs_of_nonneg hml_nn]
  calc κ k * D * deriv g s * g s ^ (α - 1) *
          Real.mittagLeffler α α (-(κ k * D * g s ^ α)) *
          |⟪basis k, dirichletResolventL2 Omega one_pos f₀⟫_ℝ|
      = D * deriv g s * g s ^ (α - 1) *
          Real.mittagLeffler α α (-(κ k * D * g s ^ α)) *
          (κ k * |⟪basis k, dirichletResolventL2 Omega one_pos f₀⟫_ℝ|) := by ring
    _ ≤ D * deriv g s * g s ^ (α - 1) * (Real.Gamma α)⁻¹ * |⟪basis k, f₀⟫_ℝ| := by
        have hbase_nn : 0 ≤ D * deriv g s * g s ^ (α - 1) :=
          mul_nonneg (mul_nonneg hD.le (hg.2.2.2 s hs).le) (Real.rpow_nonneg hgs.le _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hml_le hbase_nn)
          (resolvent_modal_coeff_le hb hκ_pos f₀ k)
          (mul_nonneg (hκ_pos k).le (abs_nonneg _))
          (mul_nonneg hbase_nn (inv_nonneg.mpr (Real.Gamma_pos_of_pos hα0).le))

private lemma hasDerivAt_dirichletGFractionalEvolution_of_resolvent {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : ℕ → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ) (hκ_pos : ∀ k, 0 < κ k)
    {α D s : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (hs : 0 < s)
    (hg : IsAdmissibleScale g) (hg_deriv : ContinuousOn (deriv g) (Ioi 0))
    (f₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    HasDerivAt (dirichletGFractionalEvolution Omega α D g (dirichletResolventL2 Omega one_pos f₀))
      (basis.repr.symm ⟨fun k : ℕ ↦ -κ k * D * deriv g s * g s ^ (α - 1) *
        Real.mittagLeffler α α (-(κ k * D * g s ^ α)) *
        ⟪basis k, dirichletResolventL2 Omega one_pos f₀⟫_ℝ,
        resolvent_deriv_coeff_memℓp hb hκ_pos hα0 hα1 hD hs hg f₀⟩) s := by
  let u₀ := dirichletResolventL2 Omega one_pos f₀
  let c : ℕ → ℝ → ℝ := fun k r ↦
    Real.mittagLefflerOne α (-(κ k * D * g r ^ α)) * ⟪basis k, u₀⟫_ℝ
  let dc : ℕ → ℝ → ℝ := fun k r ↦
    -κ k * D * deriv g r * g r ^ (α - 1) *
      Real.mittagLeffler α α (-(κ k * D * g r ^ α)) * ⟪basis k, u₀⟫_ℝ
  have hdc_eval : ∀ k, ∀ r > 0, HasDerivAt (c k) (dc k r) r := by
    intro k r hr
    have hd_ml := Real.hasDerivAt_mittagLefflerOne_neg_mul_rpow_comp hα0 (κ k * D)
      (hg.pos_of_pos hr) (hg.hasDerivAt hr)
    exact (hd_ml.mul_const ⟪basis k, u₀⟫_ℝ).congr_deriv (by dsimp only [dc]; ring)
  let a : ℝ := s / 2
  let b : ℝ := 2 * s + 1
  have ha0 : 0 < a := half_pos hs
  obtain ⟨M_dg, hM_dg⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_deriv.mono fun r hr ↦ lt_of_lt_of_le ha0 hr.1)
  let B₀ : ℝ := D * (max M_dg 0 * g a ^ (α - 1) * (Real.Gamma α)⁻¹)
  have hB₀_nn : 0 ≤ B₀ := by
    dsimp only [B₀]
    have := Real.Gamma_pos_of_pos hα0
    have := Real.rpow_pos_of_pos (hg.pos_of_pos ha0) (α - 1)
    positivity
  have hdc_bound : ∀ (k : ℕ) (y : ℝ), y ∈ Icc a b → |dc k y| ≤ B₀ * |⟪basis k, f₀⟫_ℝ| := by
    intro k y hy
    have hy0 : 0 < y := lt_of_lt_of_le ha0 hy.1
    have hgy : 0 < g y := hg.pos_of_pos hy0
    have hga_le : g a ≤ g y :=
      hg.strictMonoOn_Ici.monotoneOn (mem_Ici.mpr ha0.le) (mem_Ici.mpr hy0.le) hy.1
    have hgy_rpow : g y ^ (α - 1) ≤ g a ^ (α - 1) :=
      Real.rpow_le_rpow_of_nonpos (hg.pos_of_pos ha0) hga_le (by linarith)
    have hdg_bd : deriv g y ≤ max M_dg 0 :=
      (le_abs_self _).trans ((hM_dg y hy).trans (le_max_left _ _))
    have hml_nn : 0 ≤ Real.mittagLeffler α α (-(κ k * D * g y ^ α)) :=
      (Real.mittagLeffler_neg_pos hα0 hα1.le le_rfl
        (mul_nonneg (mul_nonneg (hκ_pos k).le hD.le) (Real.rpow_nonneg hgy.le α))).le
    have hml_le : Real.mittagLeffler α α (-(κ k * D * g y ^ α)) ≤ (Real.Gamma α)⁻¹ :=
      Real.mittagLeffler_neg_le_inv_Gamma hα0 hα1.le le_rfl
        (mul_nonneg (mul_nonneg (hκ_pos k).le hD.le) (Real.rpow_nonneg hgy.le α))
    dsimp only [dc, B₀]
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (hκ_pos k),
      abs_of_pos hD, abs_of_pos (hg.2.2.2 y hy0), abs_of_pos (Real.rpow_pos_of_pos hgy _),
      abs_of_nonneg hml_nn]
    calc κ k * D * deriv g y * g y ^ (α - 1) *
            Real.mittagLeffler α α (-(κ k * D * g y ^ α)) * |⟪basis k, u₀⟫_ℝ|
        = D * (deriv g y * g y ^ (α - 1) *
            Real.mittagLeffler α α (-(κ k * D * g y ^ α))) * (κ k * |⟪basis k, u₀⟫_ℝ|) := by
          ring
      _ ≤ D * (max M_dg 0 * g a ^ (α - 1) * (Real.Gamma α)⁻¹) * |⟪basis k, f₀⟫_ℝ| := by
          have := Real.Gamma_pos_of_pos hα0
          have := Real.rpow_pos_of_pos (hg.pos_of_pos ha0) (α - 1)
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul hdg_bd hgy_rpow (Real.rpow_nonneg hgy.le _)
                (le_max_right _ _)) hml_le hml_nn
                (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (hg.pos_of_pos ha0).le _)))
              hD.le)
            (resolvent_modal_coeff_le hb hκ_pos f₀ k)
            (mul_nonneg (hκ_pos k).le (abs_nonneg _)) (by positivity)
  let dom : ℕ → ℝ := fun k ↦ (4 * B₀ ^ 2) * ‖⟪basis k, f₀⟫_ℝ‖ ^ 2
  have hdom_sum : Summable dom :=
    (basis.orthonormal.inner_products_summable f₀).mul_left (4 * B₀ ^ 2)
  let v_s := basis.repr.symm ⟨fun k ↦ dc k s,
    resolvent_deriv_coeff_memℓp hb hκ_pos hα0 hα1 hD hs hg f₀⟩
  have hsq_lim : Tendsto (fun h : ℝ ↦
      ∑' k : ℕ, ((c k (s + h) - c k s) / h - dc k s) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    suffices h0 : Tendsto (fun h : ℝ ↦ ∑' k : ℕ, ((c k (s + h) - c k s) / h - dc k s) ^ 2)
        (𝓝[≠] 0) (𝓝 (∑' _ : ℕ, (0 : ℝ))) by
      rwa [tsum_zero] at h0
    refine tendsto_tsum_of_dominated_convergence hdom_sum (fun k ↦ ?_) ?_
    · have hslope : Tendsto (fun h : ℝ ↦ (c k (s + h) - c k s) / h) (𝓝[≠] 0) (𝓝 (dc k s)) := by
        simpa [slope_def_field, div_eq_inv_mul] using (hdc_eval k s hs).tendsto_slope_zero
      simpa using (hslope.sub (tendsto_const_nhds (x := dc k s))).pow 2
    · have hnhds : ∀ᶠ h : ℝ in 𝓝[≠] 0, |h| < s / 2 ∧ h ≠ 0 := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hs)] with h hh hne
        exact ⟨by simpa [Real.dist_eq] using hh, hne⟩
      filter_upwards [hnhds] with h ⟨hh_lt, hne⟩ k
      rcases abs_lt.mp hh_lt with ⟨hh_gt, hh_lt⟩
      have hsh_mem : s + h ∈ Icc a b :=
        ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
      have hs_mem : s ∈ Icc a b :=
        ⟨by dsimp only [a]; linarith, by dsimp only [b]; linarith⟩
      obtain ⟨ξ, hξ_between, hξ_eq⟩ : ∃ ξ ∈ Icc a b, (c k (s + h) - c k s) / h = dc k ξ := by
        rcases lt_trichotomy h 0 with hh_neg | rfl | hh_pos
        · obtain ⟨ξ, hξ, hslope⟩ :=
            exists_hasDerivAt_eq_slope (c k) (dc k) (by linarith : s + h < s)
            (fun r hr ↦ (hdc_eval k r
              (lt_of_lt_of_le ha0 (hsh_mem.1.trans hr.1))).continuousAt.continuousWithinAt)
            (fun r hr ↦ hdc_eval k r (lt_of_lt_of_le ha0 (hsh_mem.1.trans hr.1.le)))
          refine ⟨ξ, ⟨hsh_mem.1.trans hξ.1.le, hξ.2.le.trans hs_mem.2⟩, ?_⟩
          have : (c k (s + h) - c k s) / h = (c k s - c k (s + h)) / (s - (s + h)) := by
            field_simp [hne]; ring
          rw [this, hslope]
        · exact False.elim (hne rfl)
        · obtain ⟨ξ, hξ, hslope⟩ :=
            exists_hasDerivAt_eq_slope (c k) (dc k) (by linarith : s < s + h)
            (fun r hr ↦ (hdc_eval k r
              (lt_of_lt_of_le ha0 (hs_mem.1.trans hr.1))).continuousAt.continuousWithinAt)
            (fun r hr ↦ hdc_eval k r (lt_of_lt_of_le ha0 (hs_mem.1.trans hr.1.le)))
          refine ⟨ξ, ⟨hs_mem.1.trans hξ.1.le, hξ.2.le.trans hsh_mem.2⟩, ?_⟩
          have : (c k (s + h) - c k s) / h = (c k (s + h) - c k s) / ((s + h) - s) := by ring
          rw [this, hslope]
      rw [hξ_eq, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hdiff_le : |dc k ξ - dc k s| ≤ 2 * B₀ * |⟪basis k, f₀⟫_ℝ| := by
        calc |dc k ξ - dc k s|
            ≤ |dc k ξ| + |dc k s| := abs_sub _ _
          _ ≤ B₀ * |⟪basis k, f₀⟫_ℝ| + B₀ * |⟪basis k, f₀⟫_ℝ| :=
              add_le_add (hdc_bound k ξ hξ_between) (hdc_bound k s hs_mem)
          _ = 2 * B₀ * |⟪basis k, f₀⟫_ℝ| := by ring
      calc (dc k ξ - dc k s) ^ 2
          = |dc k ξ - dc k s| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * B₀ * |⟪basis k, f₀⟫_ℝ|) ^ 2 :=
            sq_le_sq.mpr (by
              rw [abs_of_nonneg (abs_nonneg _),
                abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two hB₀_nn) (abs_nonneg _))]
              exact hdiff_le)
        _ = (4 * B₀ ^ 2) * ‖⟪basis k, f₀⟫_ℝ‖ ^ 2 := by
            rw [Real.norm_eq_abs]; ring
  have hnorm_sq_eq : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      ‖h⁻¹ • (dirichletGFractionalEvolution Omega α D g u₀ (s + h) -
        dirichletGFractionalEvolution Omega α D g u₀ s) - v_s‖ ^ 2 =
      ∑' k : ℕ, ((c k (s + h) - c k s) / h - dc k s) ^ 2 := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hs)] with h hh _
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hh
    have hsh_pos : 0 < s + h := by linarith
    rw [← basis.repr.norm_map]
    have hparseval := (lp.hasSum_norm (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (basis.repr (h⁻¹ • (dirichletGFractionalEvolution Omega α D g u₀ (s + h) -
        dirichletGFractionalEvolution Omega α D g u₀ s) - v_s))).tsum_eq.symm
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hparseval
    rw [hparseval]
    refine tsum_congr fun k ↦ ?_
    rw [map_sub, map_smul, map_sub, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_sub,
      Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      basis.repr_apply_apply, basis.repr_apply_apply,
      LinearIsometryEquiv.apply_symm_apply]
    have h1 : ⟪basis k, dirichletGFractionalEvolution Omega α D g u₀ (s + h)⟫_ℝ = c k (s + h) := by
      rw [dirichletGFractionalEvolution_eq_modalGFractionalPropagator hOmega hOmega_nonempty hb,
        inner_basis_modalGFractionalPropagator basis hα0 hα1.le hD.le (hg.pos_of_pos hsh_pos).le
          hb.eigenvalue_nonneg u₀ k]
    have h2 : ⟪basis k, dirichletGFractionalEvolution Omega α D g u₀ s⟫_ℝ = c k s := by
      rw [dirichletGFractionalEvolution_eq_modalGFractionalPropagator hOmega hOmega_nonempty hb,
        inner_basis_modalGFractionalPropagator basis hα0 hα1.le hD.le (hg.pos_of_pos hs).le
          hb.eigenvalue_nonneg u₀ k]
    rw [h1, h2, Real.norm_eq_abs, sq_abs, div_eq_inv_mul]
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hnorm_lim : Tendsto (fun h : ℝ ↦
      ‖h⁻¹ • (dirichletGFractionalEvolution Omega α D g u₀ (s + h) -
        dirichletGFractionalEvolution Omega α D g u₀ s) - v_s‖) (𝓝[≠] 0) (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [hnorm_sq_eq] with h hh
    dsimp only [Function.comp_apply]
    rw [← hh, Real.sqrt_sq (norm_nonneg _)]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact hnorm_lim

private lemma norm_deriv_dirichletGFractionalEvolution_le {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : ℕ → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ) (hκ_pos : ∀ k, 0 < κ k)
    {α D s : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (hs : 0 < s)
    (hg : IsAdmissibleScale g) (hg_deriv : ContinuousOn (deriv g) (Ioi 0))
    (f₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    ‖deriv (dirichletGFractionalEvolution Omega α D g (dirichletResolventL2 Omega one_pos f₀)) s‖ ≤
      (D * (Real.Gamma α)⁻¹ * ‖f₀‖) * (deriv g s * g s ^ (α - 1)) := by
  let u₀ := dirichletResolventL2 Omega one_pos f₀
  rw [(hasDerivAt_dirichletGFractionalEvolution_of_resolvent hOmega hOmega_nonempty hb hκ_pos
    hα0 hα1 hD hs hg hg_deriv f₀).deriv, LinearIsometryEquiv.norm_map]
  have hgs : 0 < g s := hg.pos_of_pos hs
  have hpre : 0 ≤ D * deriv g s * g s ^ (α - 1) * (Real.Gamma α)⁻¹ := by
    have := hg.2.2.2 s hs
    have := Real.Gamma_pos_of_pos hα0
    have := Real.rpow_pos_of_pos hgs (α - 1)
    positivity
  calc ‖(⟨fun k : ℕ ↦ -κ k * D * deriv g s * g s ^ (α - 1) *
          Real.mittagLeffler α α (-(κ k * D * g s ^ α)) * ⟪basis k, u₀⟫_ℝ,
          resolvent_deriv_coeff_memℓp hb hκ_pos hα0 hα1 hD hs hg f₀⟩ :
        lp (fun _ : ℕ ↦ ℝ) 2)‖
      ≤ ‖(D * deriv g s * g s ^ (α - 1) * (Real.Gamma α)⁻¹) • basis.repr f₀‖ :=
        lp.norm_mono two_ne_zero fun k ↦ by
          have hml_nn : 0 ≤ Real.mittagLeffler α α (-(κ k * D * g s ^ α)) :=
            (Real.mittagLeffler_neg_pos hα0 hα1.le le_rfl
              (mul_nonneg (mul_nonneg (hκ_pos k).le hD.le) (Real.rpow_nonneg hgs.le α))).le
          have hml_le : Real.mittagLeffler α α (-(κ k * D * g s ^ α)) ≤ (Real.Gamma α)⁻¹ :=
            Real.mittagLeffler_neg_le_inv_Gamma hα0 hα1.le le_rfl
              (mul_nonneg (mul_nonneg (hκ_pos k).le hD.le) (Real.rpow_nonneg hgs.le α))
          rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, basis.repr_apply_apply,
            Real.norm_eq_abs, Real.norm_eq_abs,
            abs_mul (D * deriv g s * g s ^ (α - 1) * (Real.Gamma α)⁻¹), abs_of_nonneg hpre,
            abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (hκ_pos k),
            abs_of_pos hD, abs_of_pos (hg.2.2.2 s hs), abs_of_pos (Real.rpow_pos_of_pos hgs _),
            abs_of_nonneg hml_nn]
          calc κ k * D * deriv g s * g s ^ (α - 1) *
                  Real.mittagLeffler α α (-(κ k * D * g s ^ α)) * |⟪basis k, u₀⟫_ℝ|
              = D * deriv g s * g s ^ (α - 1) *
                  Real.mittagLeffler α α (-(κ k * D * g s ^ α)) * (κ k * |⟪basis k, u₀⟫_ℝ|) := by
                ring
            _ ≤ D * deriv g s * g s ^ (α - 1) * (Real.Gamma α)⁻¹ * |⟪basis k, f₀⟫_ℝ| := by
                have := hg.2.2.2 s hs
                have := Real.Gamma_pos_of_pos hα0
                have := Real.rpow_pos_of_pos hgs (α - 1)
                have h1 : D * deriv g s * g s ^ (α - 1) *
                    Real.mittagLeffler α α (-(κ k * D * g s ^ α)) ≤
                    D * deriv g s * g s ^ (α - 1) * (Real.Gamma α)⁻¹ :=
                  mul_le_mul_of_nonneg_left hml_le (by positivity)
                exact mul_le_mul h1 (resolvent_modal_coeff_le hb hκ_pos f₀ k)
                  (mul_nonneg (hκ_pos k).le (abs_nonneg _)) (by positivity)
    _ = (D * (Real.Gamma α)⁻¹ * ‖f₀‖) * (deriv g s * g s ^ (α - 1)) := by
        rw [norm_smul, basis.repr.norm_map, Real.norm_eq_abs, abs_of_nonneg hpre]
        ring

private lemma scaleRiemannLiouvilleIntegrable_sub_rpow_aux {α t : ℝ} {g : ℝ → ℝ} (ht : 0 < t)
    (hg : IsAdmissibleScale g) (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun s ↦ (g t - g s) ^ (-α) / Real.Gamma (1 - α) * (deriv g s * g s ^ (α - 1)))
      (Ioo 0 t) := by
  have hcap := scaleCaputoIntegrable_mittagLefflerOne_rpow (E := ℝ) hα0 hα1 (-1) (1 : ℝ) ht
    hg.zero (hg.continuousOn_Icc ht.le) (hg.differentiableOn_Ioo (b := t) le_rfl)
    fun s hs ↦ hg.2.2.2 s hs.1
  rw [scaleCaputoIntegrable_iff] at hcap
  obtain ⟨c₀, hc₀_pos, hc₀_le⟩ : ∃ c₀ > 0, ∀ s ∈ Ioo 0 t,
      c₀ ≤ Real.mittagLeffler α α (-(1 * g s ^ α)) := by
    have hgt : 0 < g t := hg.pos_of_pos ht
    have hml_pos : 0 < Real.mittagLeffler α α (-(1 * g t ^ α)) :=
      Real.mittagLeffler_neg_pos hα0 hα1.le le_rfl
        (mul_nonneg zero_le_one (Real.rpow_nonneg hgt.le α))
    refine ⟨Real.mittagLeffler α α (-(1 * g t ^ α)), hml_pos, fun s hs ↦ ?_⟩
    have hgs : 0 < g s := hg.pos_of_pos hs.1
    have hgs_le : g s ≤ g t :=
      hg.strictMonoOn_Ici.monotoneOn (mem_Ici.mpr hs.1.le) (mem_Ici.mpr ht.le) hs.2.le
    exact Real.antitoneOn_mittagLeffler_neg hα0 hα1.le le_rfl
      (mem_Ici.mpr (mul_nonneg zero_le_one (Real.rpow_nonneg hgs.le α)))
      (mem_Ici.mpr (mul_nonneg zero_le_one (Real.rpow_nonneg hgt.le α)))
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hgs.le hgs_le hα0.le) zero_le_one)
  have haes : AEStronglyMeasurable
      (fun s ↦ (g t - g s) ^ (-α) / Real.Gamma (1 - α) * (deriv g s * g s ^ (α - 1)))
      (volume.restrict (Ioo 0 t)) := by
    have h1 : AEStronglyMeasurable
        (fun s ↦ (g t - g s) ^ (-α) / Real.Gamma (1 - α)) (volume.restrict (Ioo 0 t)) :=
      (((ContinuousOn.rpow_const
        (continuousOn_const.sub (hg.continuousOn_Icc ht.le |>.mono Ioo_subset_Icc_self))
        fun s hs ↦ Or.inl (sub_ne_zero.mpr (hg.strictMonoOn_Ici (Ioo_subset_Icc_self hs).1
          (mem_Ici.mpr ht.le) hs.2).ne')).div_const _)).aestronglyMeasurable measurableSet_Ioo
    have h2 : AEStronglyMeasurable (deriv g) (volume.restrict (Ioo 0 t)) :=
      aestronglyMeasurable_deriv g (volume.restrict (Ioo 0 t))
    have h3 : AEStronglyMeasurable (fun s ↦ g s ^ (α - 1)) (volume.restrict (Ioo 0 t)) :=
      (ContinuousOn.rpow_const (hg.continuousOn_Icc ht.le |>.mono Ioo_subset_Icc_self)
        fun s hs ↦ Or.inl (hg.pos_of_pos hs.1).ne').aestronglyMeasurable measurableSet_Ioo
    exact h1.mul (h2.mul h3)
  refine ((hcap.neg).const_mul c₀⁻¹).mono' haes ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hgs : 0 < g s := hg.pos_of_pos hs.1
  have hgt_s : 0 < g t - g s := sub_pos.mpr
    (hg.strictMonoOn_Ici (Ioo_subset_Icc_self hs).1 (mem_Ici.mpr ht.le) hs.2)
  have hd := (Real.hasDerivAt_mittagLefflerOne_neg_mul_rpow_comp hα0 (1 : ℝ) hgs
    (hg.hasDerivAt hs.1)).deriv
  have hfun : (fun r ↦ Real.mittagLefflerOne α ((-1) * g r ^ α) • (1 : ℝ)) =
      fun r ↦ Real.mittagLefflerOne α (-(1 * g r ^ α)) := by ext r; simp [neg_mul]
  rw [hfun, Pi.neg_apply, hd, smul_eq_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (Real.rpow_nonneg hgt_s.le _)
      (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).le),
    abs_of_nonneg (mul_nonneg (hg.2.2.2 s hs.1).le (Real.rpow_nonneg hgs.le _))]
  have hker_nn : 0 ≤ (g t - g s) ^ (-α) / Real.Gamma (1 - α) :=
    div_nonneg (Real.rpow_nonneg hgt_s.le _) (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).le
  have hdg_nn : 0 ≤ deriv g s * g s ^ (α - 1) :=
    mul_nonneg (hg.2.2.2 s hs.1).le (Real.rpow_nonneg hgs.le _)
  calc (g t - g s) ^ (-α) / Real.Gamma (1 - α) * (deriv g s * g s ^ (α - 1))
      = c₀⁻¹ * ((g t - g s) ^ (-α) / Real.Gamma (1 - α) * (deriv g s * g s ^ (α - 1) * c₀)) := by
        field_simp [hc₀_pos.ne']
    _ ≤ c₀⁻¹ * -((g t - g s) ^ (-α) / Real.Gamma (1 - α) *
          -(1 * deriv g s * g s ^ (α - 1) * Real.mittagLeffler α α (-(1 * g s ^ α)))) := by
        simp only [mul_neg, neg_neg, one_mul]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hc₀_le s hs) hdg_nn) hker_nn)
          (inv_nonneg.mpr hc₀_pos.le)

private lemma dirichletGFractionalEvolution_resolvent_comm {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : ℕ → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ)
    {α D t : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (ht : 0 < t) (hg : IsAdmissibleScale g)
    (f₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    dirichletGFractionalEvolution Omega α D g (dirichletResolventL2 Omega one_pos f₀) t =
      dirichletResolventL2 Omega one_pos (dirichletGFractionalEvolution Omega α D g f₀ t) := by
  apply basis.repr.injective
  ext k
  rw [basis.repr_apply_apply, basis.repr_apply_apply,
    inner_dirichletResolventL2_basis_eq hb _ k,
    dirichletGFractionalEvolution_eq_modalGFractionalPropagator hOmega hOmega_nonempty hb,
    dirichletGFractionalEvolution_eq_modalGFractionalPropagator hOmega hOmega_nonempty hb,
    inner_basis_modalGFractionalPropagator basis hα0 hα1.le hD.le (hg.pos_of_pos ht).le
      hb.eigenvalue_nonneg _ k,
    inner_basis_modalGFractionalPropagator basis hα0 hα1.le hD.le (hg.pos_of_pos ht).le
      hb.eigenvalue_nonneg _ k,
    inner_dirichletResolventL2_basis_eq hb f₀ k]
  ring

private lemma scaleCaputoIntegrable_dirichletGFractionalEvolution_of_resolvent {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {basis : HilbertBasis ℕ ℝ
      (Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1))))))}
    {κ : ℕ → ℝ} (hb : IsDirichletLaplacianEigenbasis basis κ) (hκ_pos : ∀ k, 0 < κ k)
    {α D t : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (ht : 0 < t)
    (hg : IsAdmissibleScale g) (hg_deriv : ContinuousOn (deriv g) (Ioi 0))
    (f₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    ScaleCaputoIntegrable α 0 g
      (dirichletGFractionalEvolution Omega α D g (dirichletResolventL2 Omega one_pos f₀)) t := by
  let u₀ := dirichletResolventL2 Omega one_pos f₀
  have hdiff_on : ∀ s > 0, DifferentiableAt ℝ (dirichletGFractionalEvolution Omega α D g u₀) s :=
    fun s hs ↦ (hasDerivAt_dirichletGFractionalEvolution_of_resolvent hOmega hOmega_nonempty hb
      hκ_pos hα0 hα1 hD hs hg hg_deriv f₀).differentiableAt
  rw [scaleCaputoIntegrable_iff]
  have hd_meas : AEStronglyMeasurable
      (deriv (dirichletGFractionalEvolution Omega α D g u₀)) (volume.restrict (Ioo 0 t)) := by
    refine (aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun n : ℕ ↦ fun s : ℝ ↦
        (((n : ℝ) + 1 : ℝ)) • (dirichletGFractionalEvolution Omega α D g u₀ (s + ((n : ℝ) + 1)⁻¹) -
          dirichletGFractionalEvolution Omega α D g u₀ s))
      (fun n ↦ ?_) ?_)
    · have hcont : ContinuousOn (dirichletGFractionalEvolution Omega α D g u₀) (Ioi 0) :=
        fun r hr ↦ (hdiff_on r hr).continuousAt.continuousWithinAt
      have hcont1 : ContinuousOn (fun s ↦
          dirichletGFractionalEvolution Omega α D g u₀ (s + ((n : ℝ) + 1)⁻¹)) (Ioo 0 t) :=
        hcont.comp (continuous_id.add continuous_const).continuousOn
          fun r hr ↦ add_pos hr.1 (by positivity)
      exact ((continuousOn_const (c := ((n : ℝ) + 1 : ℝ))).smul
        (hcont1.sub (hcont.mono Ioo_subset_Ioi_self))).aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have htend := (hdiff_on s hs.1).hasDerivAt.tendsto_slope_zero
      have hseq : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
          Eventually.of_forall fun n ↦ inv_ne_zero (by positivity)⟩
      refine (htend.comp hseq).congr fun n ↦ ?_
      simp
  have hsc_meas : AEStronglyMeasurable
      (fun s ↦ (g t - g s) ^ (-α) / Real.Gamma (1 - α)) (volume.restrict (Ioo 0 t)) :=
    (((ContinuousOn.rpow_const
      (continuousOn_const.sub (hg.continuousOn_Icc ht.le |>.mono Ioo_subset_Icc_self))
      fun s hs ↦ Or.inl (sub_ne_zero.mpr (hg.strictMonoOn_Ici (Ioo_subset_Icc_self hs).1
        (mem_Ici.mpr ht.le) hs.2).ne')).div_const _)).aestronglyMeasurable measurableSet_Ioo
  refine ((scaleRiemannLiouvilleIntegrable_sub_rpow_aux ht hg hα0 hα1).const_mul
    (D * (Real.Gamma α)⁻¹ * ‖f₀‖)).mono' (hsc_meas.smul hd_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hgt_s : 0 < g t - g s := sub_pos.mpr
    (hg.strictMonoOn_Ici (Ioo_subset_Icc_self hs).1 (mem_Ici.mpr ht.le) hs.2)
  have hker_nn : 0 ≤ (g t - g s) ^ (-α) / Real.Gamma (1 - α) :=
    div_nonneg (Real.rpow_nonneg hgt_s.le _) (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).le
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hker_nn]
  calc (g t - g s) ^ (-α) / Real.Gamma (1 - α) *
          ‖deriv (dirichletGFractionalEvolution Omega α D g u₀) s‖
      ≤ (g t - g s) ^ (-α) / Real.Gamma (1 - α) *
          ((D * (Real.Gamma α)⁻¹ * ‖f₀‖) * (deriv g s * g s ^ (α - 1))) :=
        mul_le_mul_of_nonneg_left
          (norm_deriv_dirichletGFractionalEvolution_le hOmega hOmega_nonempty hb hκ_pos
            hα0 hα1 hD hs.1 hg hg_deriv f₀) hker_nn
    _ = (D * (Real.Gamma α)⁻¹ * ‖f₀‖) *
          ((g t - g s) ^ (-α) / Real.Gamma (1 - α) * (deriv g s * g s ^ (α - 1))) := by ring

/-- **Strong $L^2(\Omega)$ operator $g$-fractional diffusion equation** (`Angelani_Garra.tex`, Eq.
(2.1) `\label{GFDE}`): when the initial profile $u_0$ lies in the domain of the self-adjoint
Dirichlet Laplacian $\Delta_{D, 2}$ (i.e. $u_0 = (I - \Delta_{D, 2})^{-1} f_0$ for some
$f_0 \in L^2(\Omega)$) and $g'$ is continuous on $(0, \infty)$, the trajectory
$s \mapsto u(\cdot, s)$ is differentiable in $L^2(\Omega)$ on $(0, \infty)$, $g$-Caputo integrable
in $L^2(\Omega)$ on $(0, t)$ for every $t > 0$, remains in $\mathrm{dom}(\Delta_{D, 2})$, and
satisfies the exact $L^2(\Omega)$ evolution equation
$({}^C \partial_{0^+}^{\alpha, g} u)(\cdot, t) = D\,\Delta_{D, 2} u(\cdot, t)$. -/
theorem scaleCaputoDeriv_dirichletGFractionalEvolution {d : ℕ}
    {Omega : Opens (EuclideanSpace ℝ (Fin (d + 1)))}
    (hOmega : IsBounded (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hOmega_nonempty : (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))).Nonempty)
    {α D t : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hD : 0 < D) (ht : 0 < t)
    (hg : IsAdmissibleScale g) (hg_deriv : ContinuousOn (deriv g) (Ioi 0))
    (f₀ : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (d + 1)))))) :
    let u₀ := dirichletResolventL2 Omega one_pos f₀
    let u_t := dirichletGFractionalEvolution Omega α D g u₀ t
    u_t ∈ (dirichletLaplacianL2 Omega).domain ∧
      ScaleCaputoIntegrable α 0 g (dirichletGFractionalEvolution Omega α D g u₀) t ∧
      ∀ hu_dom : u_t ∈ (dirichletLaplacianL2 Omega).domain,
        scaleCaputoDeriv α 0 g (dirichletGFractionalEvolution Omega α D g u₀) t =
          D • dirichletLaplacianL2 Omega ⟨u_t, hu_dom⟩ := by
  intro u₀ u_t
  obtain ⟨basis, κ, hb, hκ0, hκ_mono, _⟩ :=
    exists_nat_isDirichletLaplacianEigenbasis_monotone hOmega hOmega_nonempty
  have hκ_pos : ∀ k, 0 < κ k := fun k ↦ lt_of_lt_of_le hκ0 (hκ_mono (Nat.zero_le k))
  have huv_eq : u_t = dirichletResolventL2 Omega one_pos
      (dirichletGFractionalEvolution Omega α D g f₀ t) :=
    dirichletGFractionalEvolution_resolvent_comm hOmega hOmega_nonempty hb hα0 hα1 hD ht hg f₀
  have hmem : u_t ∈ (dirichletLaplacianL2 Omega).domain := by
    rw [huv_eq]
    exact dirichletResolventL2_mem_domain Omega _
  have hdiff_on : ∀ s > 0, DifferentiableAt ℝ (dirichletGFractionalEvolution Omega α D g u₀) s :=
    fun s hs ↦ (hasDerivAt_dirichletGFractionalEvolution_of_resolvent hOmega hOmega_nonempty hb
      hκ_pos hα0 hα1 hD hs hg hg_deriv f₀).differentiableAt
  have hint_u : ScaleCaputoIntegrable α 0 g (dirichletGFractionalEvolution Omega α D g u₀) t :=
    scaleCaputoIntegrable_dirichletGFractionalEvolution_of_resolvent hOmega hOmega_nonempty
      hb hκ_pos hα0 hα1 hD ht hg hg_deriv f₀
  refine ⟨hmem, hint_u, fun hu_dom ↦ ?_⟩
  apply basis.repr.injective
  ext k
  rw [basis.repr_apply_apply, basis.repr_apply_apply, inner_smul_right, scaleCaputoDeriv_def]
  have hcomm : ⟪basis k, ∫ s in Ioo 0 t,
      ((g t - g s) ^ (-α) / Real.Gamma (1 - α)) •
        deriv (dirichletGFractionalEvolution Omega α D g u₀) s⟫_ℝ =
      ∫ s in Ioo 0 t, ⟪basis k, ((g t - g s) ^ (-α) / Real.Gamma (1 - α)) •
        deriv (dirichletGFractionalEvolution Omega α D g u₀) s⟫_ℝ :=
    ((innerSL ℝ (basis k)).integral_comp_comm hint_u).symm
  rw [hcomm]
  have hderiv_inner : ∀ s ∈ Ioo 0 t,
      ⟪basis k, ((g t - g s) ^ (-α) / Real.Gamma (1 - α)) •
        deriv (dirichletGFractionalEvolution Omega α D g u₀) s⟫_ℝ =
      ((g t - g s) ^ (-α) / Real.Gamma (1 - α)) •
        deriv (fun r ↦ ⟪basis k, dirichletGFractionalEvolution Omega α D g u₀ r⟫_ℝ) s := by
    intro s hs
    have hd_in := ((innerSL ℝ (basis k)).hasFDerivAt.comp_hasDerivAt s
      (hdiff_on s hs.1).hasDerivAt).deriv
    rw [inner_smul_right, smul_eq_mul]
    congr 1
    exact hd_in.symm
  rw [setIntegral_congr_fun measurableSet_Ioo hderiv_inner, ← scaleCaputoDeriv_def]
  obtain ⟨u_k, huk_val, huk_eig⟩ := hb k
  obtain ⟨U_t, hUt_val, _⟩ := exists_w1p0_dirichletGFractionalEvolution hOmega hOmega_nonempty
    hα0 hα1 hD (hg.pos_of_pos ht) u₀
  rw [(scaleCaputoDeriv_inner_dirichletGFractionalEvolution hOmega hOmega_nonempty hb
    hα0 hα1 hD ht hg u₀ k).2 U_t u_k hUt_val huk_val huk_eig]
  have hsymm := energyFormH1_comm_of_isSymm_ae (mu := volume) (Omega := Omega) (c := 0)
    (ae_of_all _ fun _ ↦ Matrix.isSymm_one) (U_t : W1p volume Omega 2) (u_k : W1p volume Omega 2)
  rw [hsymm, huk_eig U_t, hUt_val, huk_val, real_inner_comm]
  generalize hg_ut : dirichletGFractionalEvolution Omega α D g u₀ t = w_t
  have hw_eq : w_t = dirichletResolventL2 Omega one_pos
      (dirichletGFractionalEvolution Omega α D g f₀ t) := hg_ut ▸ huv_eq
  have hlap : ⟪basis k, dirichletLaplacianL2 Omega ⟨w_t, hg_ut ▸ hu_dom⟩⟫_ℝ =
      -κ k * ⟪basis k, w_t⟫_ℝ := by
    generalize hg_vt : dirichletGFractionalEvolution Omega α D g f₀ t = v_t
    have hw_eq' : w_t = dirichletResolventL2 Omega one_pos v_t := hg_vt ▸ hw_eq
    have hpair : (⟨w_t, hg_ut ▸ hu_dom⟩ : (dirichletLaplacianL2 Omega).domain) =
        ⟨dirichletResolventL2 Omega one_pos v_t, dirichletResolventL2_mem_domain Omega v_t⟩ :=
      Subtype.ext hw_eq'
    rw [hpair, dirichletLaplacianL2_apply_resolvent_one, inner_sub_right,
      inner_dirichletResolventL2_basis_eq hb v_t k]
    have hpos : 0 < 1 + κ k := by linarith [hκ_pos k]
    have hmul : (1 + κ k) * (1 + κ k)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
    have hid : (1 + κ k)⁻¹ * ⟪basis k, v_t⟫_ℝ - ⟪basis k, v_t⟫_ℝ =
        -κ k * ((1 + κ k)⁻¹ * ⟪basis k, v_t⟫_ℝ) := by
      calc (1 + κ k)⁻¹ * ⟪basis k, v_t⟫_ℝ - ⟪basis k, v_t⟫_ℝ
          = (1 + κ k)⁻¹ * ⟪basis k, v_t⟫_ℝ -
              ((1 + κ k) * (1 + κ k)⁻¹) * ⟪basis k, v_t⟫_ℝ := by rw [hmul, one_mul]
        _ = -κ k * ((1 + κ k)⁻¹ * ⟪basis k, v_t⟫_ℝ) := by ring
    rw [hid, ← inner_dirichletResolventL2_basis_eq hb v_t k, ← hw_eq']
  have hpair_u : (⟨u_t, hu_dom⟩ : (dirichletLaplacianL2 Omega).domain) =
      ⟨w_t, hg_ut ▸ hu_dom⟩ := Subtype.ext hg_ut
  rw [hpair_u, hlap, real_inner_comm w_t (basis k)]
  ring

/-! ### Section 4: Failure of Strict Eigenvalue Monotonicity in Dimension $d = 2$ -/

/-- **Multiplicity of Dirichlet eigenvalues in dimension $d = 2$**: on the planar unit square
$(0, 1)^2$, no weak $H^1_0$ Dirichlet Laplacian eigenbasis indexed by $\mathbb{N}$ can have a
strictly increasing eigenvalue sequence $\kappa_0 < \kappa_1 < \cdots$, because the modes $(1, 2)$
and $(2, 1)$ span a $2$-dimensional eigenspace for the eigenvalue $5\pi^2$. -/
theorem not_exists_isDirichletLaplacianEigenbasis_strictMono_unitSquare :
    ¬ ∃ (basis : HilbertBasis ℕ ℝ
          (Lp ℝ 2 (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))))
        (κ : ℕ → ℝ),
        IsDirichletLaplacianEigenbasis basis κ ∧ StrictMono κ := by
  rw [unitSquareDomain_def]
  rintro ⟨basis, κ, hb, hstrict⟩
  let Q := openBox (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1)
  have hab : ∀ i : Fin 2, (0 : ℝ) < 1 := fun _ ↦ zero_lt_one
  let B := openBoxSineHilbertBasis (a := fun _ : Fin 2 ↦ (0 : ℝ)) (b := fun _ ↦ 1) hab
  let φ₁ : Lp ℝ 2 (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin 2)))) := B ![0, 1]
  let φ₂ : Lp ℝ 2 (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin 2)))) := B ![1, 0]
  have h_idx_ne : (![0, 1] : Fin 2 → ℕ) ≠ ![1, 0] := fun h ↦ by
    have := congrFun h 0
    simp at this
  have hφ_orth : ⟪φ₁, φ₂⟫_ℝ = 0 := B.orthonormal.2 h_idx_ne
  have hφ₁_norm : ‖φ₁‖ = 1 := B.orthonormal.1 ![0, 1]
  have hφ₂_norm : ‖φ₂‖ = 1 := B.orthonormal.1 ![1, 0]
  have heig_val : ∀ p : Fin 2 → ℕ, p = ![0, 1] ∨ p = ![1, 0] →
      openBoxDirichletEigenvalue (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) p = 5 * π ^ 2 := by
    rintro p (rfl | rfl) <;>
      · rw [openBoxDirichletEigenvalue_def, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, div_one]
        push_cast
        ring
  have hsupp : ∀ φ : Lp ℝ 2 (volume.restrict (Q : Set (EuclideanSpace ℝ (Fin 2)))),
      (∃ u : W1p0 volume Q 2,
        W1p.value (u : W1p volume Q 2) = φ ∧
        ∀ v : W1p0 volume Q 2,
          energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Q 2) (v : W1p volume Q 2) =
            (5 * π ^ 2) *
              ⟪W1p.value (u : W1p volume Q 2), W1p.value (v : W1p volume Q 2)⟫_ℝ) →
      ∀ k : ℕ, κ k ≠ 5 * π ^ 2 → ⟪basis k, φ⟫_ℝ = 0 := by
    rintro φ ⟨u, hu_val, hu_eig⟩ k hne
    obtain ⟨uk, huk_val, huk_eig⟩ := hb k
    have hsymm := energyFormH1_comm_of_isSymm_ae (mu := volume) (Omega := Q)
      (c := 0) (ae_of_all _ fun _ ↦ Matrix.isSymm_one)
      (u : W1p volume Q 2) (uk : W1p volume Q 2)
    rw [hu_eig uk, huk_eig u, hu_val, huk_val, real_inner_comm φ (basis k)] at hsymm
    have hcomm : ⟪φ, basis k⟫_ℝ = ⟪basis k, φ⟫_ℝ := real_inner_comm _ _
    rw [hcomm] at hsymm
    have hsub : (κ k - 5 * π ^ 2) * ⟪basis k, φ⟫_ℝ = 0 := by linear_combination -hsymm
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  have hφ₁_eig : ∃ u : W1p0 volume Q 2,
      W1p.value (u : W1p volume Q 2) = φ₁ ∧
      ∀ v : W1p0 volume Q 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Q 2) (v : W1p volume Q 2) =
          (5 * π ^ 2) *
            ⟪W1p.value (u : W1p volume Q 2), W1p.value (v : W1p volume Q 2)⟫_ℝ := by
    simpa only [heig_val ![0, 1] (Or.inl rfl)] using
      exists_w1p0_openBoxSineHilbertBasis hab ![0, 1]
  have hφ₂_eig : ∃ u : W1p0 volume Q 2,
      W1p.value (u : W1p volume Q 2) = φ₂ ∧
      ∀ v : W1p0 volume Q 2,
        energyFormH1 (fun _ ↦ 1) 0 0 (u : W1p volume Q 2) (v : W1p volume Q 2) =
          (5 * π ^ 2) *
            ⟪W1p.value (u : W1p volume Q 2), W1p.value (v : W1p volume Q 2)⟫_ℝ := by
    simpa only [heig_val ![1, 0] (Or.inr rfl)] using
      exists_w1p0_openBoxSineHilbertBasis hab ![1, 0]
  have hex_k : ∃ k₀ : ℕ, κ k₀ = 5 * π ^ 2 := by
    by_contra! hall
    have h0 : φ₁ = 0 := by
      apply basis.repr.injective
      ext k
      rw [map_zero, lp.coeFn_zero, Pi.zero_apply, basis.repr_apply_apply]
      exact hsupp φ₁ hφ₁_eig k (hall k)
    rw [h0, norm_zero] at hφ₁_norm
    exact zero_ne_one hφ₁_norm
  obtain ⟨k₀, hk₀⟩ := hex_k
  have huniq : ∀ k : ℕ, κ k = 5 * π ^ 2 → k = k₀ :=
    fun k hk ↦ hstrict.injective (hk.trans hk₀.symm)
  have hexpand : ∀ φ, (∀ k, κ k ≠ 5 * π ^ 2 → ⟪basis k, φ⟫_ℝ = 0) →
      φ = ⟪basis k₀, φ⟫_ℝ • basis k₀ := fun φ hvan ↦ by
    refine (basis.hasSum_repr φ).unique ?_
    convert hasSum_single k₀ (f := fun k ↦ basis.repr φ k • basis k)
      (fun k hk ↦ by rw [basis.repr_apply_apply, hvan k fun heq ↦ hk (huniq k heq), zero_smul])
      using 1
    rw [basis.repr_apply_apply]
  have hφ₁_eq := hexpand φ₁ (hsupp φ₁ hφ₁_eig)
  have hφ₂_eq := hexpand φ₂ (hsupp φ₂ hφ₂_eig)
  have hc₁ : ⟪basis k₀, φ₁⟫_ℝ ≠ 0 := fun h0 ↦ by
    rw [hφ₁_eq, h0, zero_smul, norm_zero] at hφ₁_norm
    exact zero_ne_one hφ₁_norm
  have hc₂ : ⟪basis k₀, φ₂⟫_ℝ ≠ 0 := fun h0 ↦ by
    rw [hφ₂_eq, h0, zero_smul, norm_zero] at hφ₂_norm
    exact zero_ne_one hφ₂_norm
  rw [hφ₁_eq, hφ₂_eq, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    basis.orthonormal.1 k₀, one_pow, mul_one] at hφ_orth
  exact mul_ne_zero hc₁ hc₂ hφ_orth

end DirichletEigenbasis

end

end Papers.arxiv_2301_12501
