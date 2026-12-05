module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouvik Datta Choudhury, "2-Radical Laplace
   Operators", arXiv:2303.11605, https://arxiv.org/abs/2303.11605. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_11605.GreenIdentities
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Nonlinear Eigenvalue Problems and Complete Spectral Audit for 2-Radical Laplacians

Section 8 of `arXiv:2303.11605v1` (`main.tex:388–456`) formulates the Closed, Dirichlet, Neumann,
and Mixed eigenvalue problems for the 2-radical operator via the nonlinear PDE
$$
  \mathfrak{D}\varphi + \sqrt{|\lambda|}\,\varphi = 0
$$
(`main.tex:391–412`) and asserts in **Theorem 1** (`main.tex:413–419`) that for each of these
problems the set of eigenvalues consists of a discrete strictly increasing sequence
$0 \le \sqrt{|\lambda_1|} < \sqrt{|\lambda_2|} < \cdots \to \infty$ whose associated eigenspaces
are finite-dimensional linear subspaces that are pairwise orthogonal in $L^2(M)$
(`main.tex:425–456`).

This module carries out a complete structural analysis and audit of Section 8:

1. **Universal Sign Obstruction & Emden–Fowler Magnitude Law**: setting
   $\mu := \sqrt{|\lambda|} \ge 0$, nonnegativity $\mathfrak{D}\varphi \ge 0$ forces $\varphi \le 0$
   everywhere on $\Omega$ whenever $\mu > 0$, together with $|\Delta_g \varphi| = \mu^2 \varphi^2$.
2. **Exact Scaling Law & Universal Spectral Dichotomy**: by $\tfrac{1}{2}$-homogeneity
   $\mathfrak{D}(c\varphi) = \sqrt{c}\,\mathfrak{D}\varphi$ ($c > 0$), on *every* Riemannian
   manifold $(M, g)$, subset $\Omega \subseteq M$, and cone $\mathcal{A}$ closed under positive
   rescaling, $(\mu, \varphi)$ is a 2-radical eigenpair if and only if
   $(\mu / \sqrt{c},\, c\varphi)$ is. Consequently the positive spectrum $\Sigma \cap (0, \infty)$
   obeys the universal dichotomy
   $$
     \Sigma \cap (0, \infty) = \emptyset \quad \lor \quad \Sigma \cap (0, \infty) = (0, \infty),
   $$
   which refutes Theorem 1 (`not_claimedDiscreteRadicalSpectrum_of_positiveCone`) for every
   homogeneous boundary condition on every Riemannian manifold, and refutes linear-subspace closure
   of eigenspaces under both sign reversal $-\varphi$ and positive rescaling $c\varphi$
   ($c \neq 1$).
3. **Closed Compact Manifold Obstructions & Harmonic Zero-Eigenspace (`main.tex:434`)**: on a
   compact boundaryless Riemannian manifold $(M, g)$, $\mu = 0$ characterizes harmonic functions
   ($\mathrm{grad}\,\varphi = 0$), and on a connected compact boundaryless manifold no nowhere-zero
   eigenfunction can exist for $\mu > 0$ (`closed_radical_eigenfunction_exists_zero`).
4. **Elementary 1D Grönwall Vanishing & Complete 1D Boundary-Value Classification**:
   - **Neumann on $[a, b]$ ($a < b$)**: `neumannRadicalSpectrum1D a b = {0}` (zero positive
     eigenvalues exist).
   - **Periodic on $\mathbb{R} / L\mathbb{Z}$ ($L > 0$, closed circle $S^1_L$)**:
     `periodicRadicalSpectrum1D L = {0}` (zero positive eigenvalues exist).
   - **Open-interval interior spectrum on $(0, 1)$**: explicit globally $C^\infty$ compactly
     supported eigenfamily $\varphi_A(x) = -A b(x)(x + 1)^{-2}$ ($A > 0$) with
     $\mu = \sqrt{6 / A}$, proving `interiorRadicalSpectrum1D = Set.Ici 0` (so both branches of the
     universal dichotomy occur!).
   - **Dirichlet on $[a, b]$ ($a < b$)**: $0 \notin \Sigma_{\mathrm{Dir}}$, every Dirichlet
     eigenfunction is strictly negative and strictly convex ($\varphi'' = \mu^2\varphi^2 > 0$) on
     $(a, b)$, and **no two Dirichlet 2-radical eigenfunctions are orthogonal in $L^2(a, b)$**
     (`no_orthogonal_dirichlet_radical_eigenfunctions_1D`), refuting `main.tex:425–456`.

## Main declarations

* `Papers.arxiv_2303_11605.IsRadicalEigenpairOn`, `Papers.arxiv_2303_11605.radicalSpectrumOn`
* `Papers.arxiv_2303_11605.radicalSpectrumOn_pos_dichotomy`
* `Papers.arxiv_2303_11605.ClaimedDiscreteRadicalSpectrum`,
  `Papers.arxiv_2303_11605.not_claimedDiscreteRadicalSpectrum_of_positiveCone`
* `Papers.arxiv_2303_11605.gronwall_second_order_vanish_Icc`
* `Papers.arxiv_2303_11605.neumannRadicalSpectrum1D_eq_singleton_zero`,
  `Papers.arxiv_2303_11605.periodicRadicalSpectrum1D_eq_singleton_zero`
* `Papers.arxiv_2303_11605.interiorRadicalSpectrum1D_eq_Ici_zero`
* `Papers.arxiv_2303_11605.dirichlet_radical_eigenfunction_strict_neg_1D`,
  `Papers.arxiv_2303_11605.dirichlet_radical_eigenfunction_strict_convex_1D`,
  `Papers.arxiv_2303_11605.no_orthogonal_dirichlet_radical_eigenfunctions_1D`
-/

public section

noncomputable section

namespace Papers.arxiv_2303_11605

open Bundle FiberBundle InnerProductSpace MeasureTheory Metric Set TauCeti TauCeti.Manifold
open scoped ContDiff Laplacian Manifold Topology

/-! ### 1. Topological Sign Lemma and Abstract Cone Eigenvalue Framework (`main.tex:391–419`) -/

/-- A continuous real-valued function that has no zeros on a preconnected set `s` has strictly
constant sign on `s`. -/
theorem constant_sign_on_preconnected_of_ne_zero {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsPreconnected s) {g : X → ℝ} (hg : Continuous g) (hne : ∀ x ∈ s, g x ≠ 0) :
    (∀ x ∈ s, 0 < g x) ∨ (∀ x ∈ s, g x < 0) := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨⟨x₁, hx₁, hx₁_le⟩, ⟨x₂, hx₂, hx₂_ge⟩⟩
  let u : Set X := {x | g x < 0}
  let v : Set X := {x | 0 < g x}
  have hu : IsOpen u := isOpen_lt hg continuous_const
  have hv : IsOpen v := isOpen_lt continuous_const hg
  have hsub : s ⊆ u ∪ v := fun x hx ↦ lt_or_gt_of_ne (hne x hx)
  have hne_u : (s ∩ u).Nonempty := ⟨x₁, hx₁, lt_of_le_of_ne hx₁_le (hne x₁ hx₁)⟩
  have hne_v : (s ∩ v).Nonempty := ⟨x₂, hx₂, lt_of_le_of_ne hx₂_ge (Ne.symm (hne x₂ hx₂))⟩
  rcases hs u v hu hv hsub hne_u hne_v with ⟨z, _, hz_lt, hz_gt⟩
  change g z < 0 at hz_lt
  change 0 < g z at hz_gt
  linarith

/-- The spectral parameter $\mu = \sqrt{|\lambda|} \ge 0$ appearing in
$\mathfrak{D}\varphi + \sqrt{|\lambda|}\,\varphi = 0$ (`main.tex:393`). -/
def radicalSpectralParam (lam : ℝ) : ℝ :=
  Real.sqrt |lam|

/-- Unfolding identity for `radicalSpectralParam`. -/
theorem radicalSpectralParam_def (lam : ℝ) :
    radicalSpectralParam lam = Real.sqrt |lam| := by rfl

/-- Nonnegativity of `radicalSpectralParam`. -/
theorem radicalSpectralParam_nonneg (lam : ℝ) :
    0 ≤ radicalSpectralParam lam :=
  Real.sqrt_nonneg _

/-- A subset `𝒜` of real-valued functions on `X` is a **positive cone** if it is closed under
multiplication by strictly positive real scalars (satisfied by the Closed, Dirichlet, Neumann, and
Mixed boundary-condition spaces of `main.tex:391–412`). -/
def IsPositiveCone {X : Type*} (𝒜 : Set (X → ℝ)) : Prop :=
  ∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃φ : X → ℝ⦄, φ ∈ 𝒜 → (c • φ) ∈ 𝒜

/-- Unfolding characterization of `IsPositiveCone`. -/
theorem isPositiveCone_iff {X : Type*} {𝒜 : Set (X → ℝ)} :
    IsPositiveCone 𝒜 ↔ ∀ ⦃c : ℝ⦄, 0 < c → ∀ ⦃φ : X → ℝ⦄, φ ∈ 𝒜 → (c • φ) ∈ 𝒜 := by rfl

/-- The full function space `Set.univ` is a positive cone. -/
theorem isPositiveCone_univ (X : Type*) : IsPositiveCone (Set.univ : Set (X → ℝ)) :=
  fun _ _ _ _ ↦ trivial

section ManifoldSpectrum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- A pair $(\mu, \varphi)$ is a **2-radical eigenpair** on $\Omega \subseteq M$ relative to an
admissible boundary-condition family $\mathcal{A} \subseteq (M \to \mathbb{R})$ (`main.tex:391–412`)
if $\mu \ge 0$, $\varphi \in \mathcal{A} \cap C^2(M)$ is not identically zero on $\Omega$, and
$\mathfrak{D}\varphi(x) + \mu\,\varphi(x) = 0$ for all $x \in \Omega$. -/
def IsRadicalEigenpairOn (Ω : Set M) (𝒜 : Set (M → ℝ)) (μ : ℝ) (φ : M → ℝ) : Prop :=
  0 ≤ μ ∧ φ ∈ 𝒜 ∧ ContMDiff I 𝓘(ℝ) 2 φ ∧ (∃ x ∈ Ω, φ x ≠ 0) ∧
    ∀ x ∈ Ω, radicalLaplaceBeltrami I φ x + μ * φ x = 0

/-- Unfolding characterization of `IsRadicalEigenpairOn`. -/
theorem isRadicalEigenpairOn_iff {Ω : Set M} {𝒜 : Set (M → ℝ)} {μ : ℝ} {φ : M → ℝ} :
    IsRadicalEigenpairOn I Ω 𝒜 μ φ ↔
      0 ≤ μ ∧ φ ∈ 𝒜 ∧ ContMDiff I 𝓘(ℝ) 2 φ ∧ (∃ x ∈ Ω, φ x ≠ 0) ∧
        ∀ x ∈ Ω, radicalLaplaceBeltrami I φ x + μ * φ x = 0 := by rfl

/-- The **2-radical spectrum** on $(\Omega, \mathcal{A})$ is the set of spectral parameters
$\mu \ge 0$ admitting a nontrivial 2-radical eigenfunction. -/
def radicalSpectrumOn (Ω : Set M) (𝒜 : Set (M → ℝ)) : Set ℝ :=
  {μ : ℝ | ∃ φ : M → ℝ, IsRadicalEigenpairOn I Ω 𝒜 μ φ}

/-- Membership characterization for `radicalSpectrumOn`. -/
theorem mem_radicalSpectrumOn_iff {Ω : Set M} {𝒜 : Set (M → ℝ)} {μ : ℝ} :
    μ ∈ radicalSpectrumOn I Ω 𝒜 ↔ ∃ φ : M → ℝ, IsRadicalEigenpairOn I Ω 𝒜 μ φ := by rfl

/-- Every element of `radicalSpectrumOn` is nonnegative. -/
theorem nonneg_of_mem_radicalSpectrumOn {Ω : Set M} {𝒜 : Set (M → ℝ)} {μ : ℝ}
    (hμ : μ ∈ radicalSpectrumOn I Ω 𝒜) : 0 ≤ μ := by
  rcases (mem_radicalSpectrumOn_iff I).mp hμ with ⟨φ, hpair⟩
  exact ((isRadicalEigenpairOn_iff I).mp hpair).1

/-- **Universal sign obstruction**: because $\mathfrak{D}\varphi(x) \ge 0$, any pointwise solution
of $\mathfrak{D}\varphi(x) + \mu\,\varphi(x) = 0$ with $\mu > 0$ satisfies $\varphi(x) \le 0$. -/
theorem eigenfunction_nonpos_of_pos {μ : ℝ} (hμ : 0 < μ) {φ : M → ℝ} {x : M}
    (heq : radicalLaplaceBeltrami I φ x + μ * φ x = 0) :
    φ x ≤ 0 := by
  have h0 : 0 ≤ radicalLaplaceBeltrami I φ x := radicalLaplaceBeltrami_nonneg I φ x
  nlinarith

/-- **Quadratic Emden–Fowler magnitude law**: any pointwise solution of
$\mathfrak{D}\varphi(x) + \mu\,\varphi(x) = 0$ satisfies
$|\Delta_g \varphi(x)| = \mu^2 \varphi(x)^2$. -/
theorem abs_laplaceBeltrami_eq_mul_sq {μ : ℝ} {φ : M → ℝ} {x : M}
    (heq : radicalLaplaceBeltrami I φ x + μ * φ x = 0) :
    |TauCeti.Manifold.laplaceBeltrami I φ x| = μ ^ 2 * φ x ^ 2 := by
  have h1 : radicalLaplaceBeltrami I φ x = -(μ * φ x) := by linarith
  have h2 : radicalLaplaceBeltrami I φ x ^ 2 = |TauCeti.Manifold.laplaceBeltrami I φ x| :=
    radicalLaplaceBeltrami_sq I φ x
  rw [h1] at h2
  linarith [show (-(μ * φ x)) ^ 2 = μ ^ 2 * φ x ^ 2 by ring]

/-- **Exact positive-scaling law for 2-radical eigenpairs**: if $\mathcal{A}$ is a positive cone and
$(\mu, \varphi)$ is a 2-radical eigenpair, then for every $c > 0$ the rescaled pair
$(\mu / \sqrt{c},\, c \cdot \varphi)$ is also a 2-radical eigenpair! -/
theorem isRadicalEigenpairOn_smul {Ω : Set M} {𝒜 : Set (M → ℝ)} (hcone : IsPositiveCone 𝒜)
    {c : ℝ} (hc : 0 < c) {μ : ℝ} {φ : M → ℝ}
    (hpair : IsRadicalEigenpairOn I Ω 𝒜 μ φ) :
    IsRadicalEigenpairOn I Ω 𝒜 (μ / Real.sqrt c) (c • φ) := by
  rcases (isRadicalEigenpairOn_iff I).mp hpair with ⟨hμ0, hφA, hφ_md, ⟨x₀, hx₀Ω, hx₀_ne⟩, heq⟩
  rw [isRadicalEigenpairOn_iff]
  refine ⟨div_nonneg hμ0 (Real.sqrt_nonneg c), hcone hc hφA,
    (contMDiff_const (I := I) (I' := 𝓘(ℝ)) (c := c)).smul hφ_md,
    ⟨x₀, hx₀Ω, mul_ne_zero (ne_of_gt hc) hx₀_ne⟩, fun x hx ↦ ?_⟩
  have hsc_pos : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsc_ne : Real.sqrt c ≠ 0 := ne_of_gt hsc_pos
  rw [radicalLaplaceBeltrami_smul I c hφ_md x, abs_of_pos hc, Pi.smul_apply, smul_eq_mul]
  have hmul : (μ / Real.sqrt c) * (c * φ x) = Real.sqrt c * (μ * φ x) := by
    have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
    calc
      (μ / Real.sqrt c) * (c * φ x)
          = (μ / Real.sqrt c) * ((Real.sqrt c * Real.sqrt c) * φ x) := by rw [hsq]
      _ = Real.sqrt c * (μ * φ x) := by field_simp [hsc_ne]
  rw [hmul, ← mul_add, heq x hx, mul_zero]

/-- **Universal Spectral Dichotomy**: for *every* Riemannian manifold $(M, g)$, subset
$\Omega \subseteq M$, and positive cone $\mathcal{A}$, the strictly positive 2-radical spectrum is
either completely empty or the entire half-line $(0, \infty)$. -/
theorem radicalSpectrumOn_pos_dichotomy {Ω : Set M} {𝒜 : Set (M → ℝ)}
    (hcone : IsPositiveCone 𝒜) :
    radicalSpectrumOn I Ω 𝒜 ∩ Set.Ioi 0 = ∅ ∨
      radicalSpectrumOn I Ω 𝒜 ∩ Set.Ioi 0 = Set.Ioi 0 := by
  by_cases hemp : radicalSpectrumOn I Ω 𝒜 ∩ Set.Ioi 0 = ∅
  · exact Or.inl hemp
  · right
    rcases Set.nonempty_iff_ne_empty.mpr hemp with ⟨μ₀, hμ₀_spec, hμ₀_pos⟩
    rcases (mem_radicalSpectrumOn_iff I).mp hμ₀_spec with ⟨φ₀, hpair₀⟩
    ext ν
    constructor
    · exact fun h ↦ h.2
    · intro hν
      change 0 < ν at hν
      change 0 < μ₀ at hμ₀_pos
      let c : ℝ := (μ₀ / ν) ^ 2
      have hc_pos : 0 < c := sq_pos_of_pos (div_pos hμ₀_pos hν)
      have hsqrt_c : Real.sqrt c = μ₀ / ν := Real.sqrt_sq (div_pos hμ₀_pos hν).le
      have hscaled := isRadicalEigenpairOn_smul I hcone hc_pos hpair₀
      have hdiv_eq : μ₀ / Real.sqrt c = ν := by
        rw [hsqrt_c]
        field_simp [ne_of_gt hμ₀_pos, ne_of_gt hν]
      rw [hdiv_eq] at hscaled
      exact ⟨(mem_radicalSpectrumOn_iff I).mpr ⟨c • φ₀, hscaled⟩, hν⟩

/-- **Failure of sign reversal in positive eigenspaces** (`main.tex:415–419`): if $(\mu, \varphi)$
is a 2-radical eigenpair with $\mu > 0$, then $-\varphi$ never solves
$\mathfrak{D}(-\varphi) + \mu(-\varphi) = 0$ on $\Omega$. -/
theorem not_radical_eigenequation_neg {Ω : Set M} {𝒜 : Set (M → ℝ)} {μ : ℝ} (hμ : 0 < μ)
    {φ : M → ℝ} (hpair : IsRadicalEigenpairOn I Ω 𝒜 μ φ) :
    ¬ ∀ x ∈ Ω, radicalLaplaceBeltrami I (-φ) x + μ * (-φ) x = 0 := by
  intro hneg
  rcases (isRadicalEigenpairOn_iff I).mp hpair with ⟨_, _, _, ⟨x₀, hx₀Ω, hx₀_ne⟩, heq⟩
  have hle1 : φ x₀ ≤ 0 := eigenfunction_nonpos_of_pos I hμ (heq x₀ hx₀Ω)
  have hle2 : (-φ) x₀ ≤ 0 := eigenfunction_nonpos_of_pos I hμ (hneg x₀ hx₀Ω)
  change -φ x₀ ≤ 0 at hle2
  have hzero : φ x₀ = 0 := by linarith
  exact hx₀_ne hzero

/-- **Failure of scalar-multiple invariance at fixed $\mu > 0$** (`main.tex:415–419`): if
$(\mu, \varphi)$ is a 2-radical eigenpair with $\mu > 0$, then for every $c > 0$ with $c \ne 1$,
$c \cdot \varphi$ never solves $\mathfrak{D}(c\varphi) + \mu(c\varphi) = 0$ on $\Omega$. -/
theorem not_radical_eigenequation_smul_same {Ω : Set M} {𝒜 : Set (M → ℝ)} {μ : ℝ} (hμ : 0 < μ)
    {c : ℝ} (hc : 0 < c) (hc1 : c ≠ 1) {φ : M → ℝ}
    (hpair : IsRadicalEigenpairOn I Ω 𝒜 μ φ) :
    ¬ ∀ x ∈ Ω, radicalLaplaceBeltrami I (c • φ) x + μ * (c • φ) x = 0 := by
  intro hsmul
  rcases (isRadicalEigenpairOn_iff I).mp hpair with ⟨_, _, hφ_md, ⟨x₀, hx₀Ω, hx₀_ne⟩, heq⟩
  have hle : φ x₀ ≤ 0 := eigenfunction_nonpos_of_pos I hμ (heq x₀ hx₀Ω)
  have hlt : φ x₀ < 0 := lt_of_le_of_ne hle hx₀_ne
  have hrad : radicalLaplaceBeltrami I φ x₀ = -(μ * φ x₀) := by linarith [heq x₀ hx₀Ω]
  have hspec := hsmul x₀ hx₀Ω
  rw [radicalLaplaceBeltrami_smul I c hφ_md x₀, abs_of_pos hc, hrad, Pi.smul_apply,
    smul_eq_mul] at hspec
  have hprod_pos : 0 < -(μ * φ x₀) := by nlinarith
  have hsc_eq : Real.sqrt c = c := by nlinarith
  have hsq : c = c ^ 2 := by
    calc
      c = Real.sqrt c ^ 2 := (Real.sq_sqrt hc.le).symm
      _ = c ^ 2 := by rw [hsc_eq]
  have hc_eq_one : c = 1 := by nlinarith
  exact hc1 hc_eq_one

/-- Literal **Theorem 1** discrete-spectrum claim (`main.tex:413–419`): the 2-radical spectrum on
$(\Omega, \mathcal{A})$ is the range of a strictly increasing sequence
$0 \le \mu_0 < \mu_1 < \cdots \to +\infty$. -/
def ClaimedDiscreteRadicalSpectrum (Ω : Set M) (𝒜 : Set (M → ℝ)) : Prop :=
  ∃ seq : ℕ → ℝ, StrictMono seq ∧ (∀ k : ℕ, 0 ≤ seq k) ∧
    Filter.Tendsto seq Filter.atTop Filter.atTop ∧
    radicalSpectrumOn I Ω 𝒜 = Set.range seq

/-- **Unconditional disproof of Theorem 1 (`main.tex:413–419`) on every Riemannian manifold and
positive cone**: no positive cone $\mathcal{A}$ can ever have a discrete strictly increasing
unbounded 2-radical spectrum, because $\mu_1 > \mu_0 \ge 0$ forces the entire continuum
$(0, \infty)$ into the spectrum while $(\mu_0 + \mu_1)/2 \in (0, \infty)$ lies strictly between
$\mu_0$ and $\mu_1$. -/
theorem not_claimedDiscreteRadicalSpectrum_of_positiveCone {Ω : Set M} {𝒜 : Set (M → ℝ)}
    (hcone : IsPositiveCone 𝒜) :
    ¬ ClaimedDiscreteRadicalSpectrum I Ω 𝒜 := by
  rintro ⟨seq, hmono, hnonneg, _, hspec_eq⟩
  have h01 : seq 0 < seq 1 := hmono Nat.zero_lt_one
  have h1_pos : 0 < seq 1 := lt_of_le_of_lt (hnonneg 0) h01
  have h1_mem : seq 1 ∈ radicalSpectrumOn I Ω 𝒜 ∩ Set.Ioi 0 := by
    rw [hspec_eq]
    exact ⟨⟨1, rfl⟩, h1_pos⟩
  rcases radicalSpectrumOn_pos_dichotomy I hcone with hemp | hall
  · rw [hemp] at h1_mem
    exact h1_mem
  · let mid : ℝ := (seq 0 + seq 1) / 2
    have hmid_pos : 0 < mid := by
      dsimp [mid]
      linarith [hnonneg 0]
    have hmid_mem : mid ∈ radicalSpectrumOn I Ω 𝒜 := by
      have hm : mid ∈ radicalSpectrumOn I Ω 𝒜 ∩ Set.Ioi 0 := by
        rw [hall]
        exact hmid_pos
      exact hm.1
    rw [hspec_eq] at hmid_mem
    rcases hmid_mem with ⟨k, hk⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · dsimp [mid] at hk
      linarith
    · have h1k : seq 1 ≤ seq k := hmono.monotone hk_pos
      dsimp [mid] at hk
      linarith

/-- Unconditional disproof of Theorem 1 for the Closed Eigenvalue Problem (`main.tex:391–401`) on
every Riemannian manifold $(M, g)$. -/
theorem not_claimedDiscreteClosedRadicalSpectrum :
    ¬ ClaimedDiscreteRadicalSpectrum I (Set.univ : Set M) (Set.univ : Set (M → ℝ)) :=
  not_claimedDiscreteRadicalSpectrum_of_positiveCone I (isPositiveCone_univ M)

end ManifoldSpectrum

/-! ### 2. Closed Compact Riemannian Manifolds (`main.tex:391–401, 413–434`) -/

section ClosedManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Closed-manifold zero-eigenvalue harmonic rigidity (`main.tex:434`)**: on a compact
boundaryless Riemannian manifold $(M, g)$, any $C^2$ solution of
$\mathfrak{D}\varphi + 0 \cdot \varphi = 0$ has identically zero Riemannian gradient everywhere. -/
theorem closed_zero_eigenfunction_mgradient_eq_zero {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (heq : ∀ x : M, radicalLaplaceBeltrami I φ x + 0 * φ x = 0) :
    ∀ x : M, TauCeti.Manifold.mgradient I φ x = 0 := by
  apply mgradient_eq_zero_of_compactSupport_radicalLaplaceBeltrami_eq_zero I hφ
    (HasCompactSupport.of_compactSpace φ)
  intro x
  linarith [heq x]

/-- **Closed-manifold nodal-touching obstruction for $\mu > 0$**: on a compact connected
boundaryless Riemannian manifold $(M, g)$, no nowhere-vanishing $C^2$ function can solve
$\mathfrak{D}\varphi + \mu\,\varphi = 0$ with $\mu > 0$; every solution must vanish at some point
$x_0 \in M$ (where $\varphi \le 0$ attains its global maximum $0$). -/
theorem closed_radical_eigenfunction_exists_zero [ConnectedSpace M] {μ : ℝ} (hμ : 0 < μ)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ) 2 φ)
    (heq : ∀ x : M, radicalLaplaceBeltrami I φ x + μ * φ x = 0) :
    ∃ x₀ : M, φ x₀ = 0 := by
  by_contra hno_zero
  push Not at hno_zero
  have _ : (TauCeti.riemannianVolume I M).IsOpenPosMeasure :=
    isOpenPosMeasure_riemannianVolume I
  have hlap_cont : Continuous (TauCeti.Manifold.laplaceBeltrami I φ) :=
    TauCeti.Manifold.continuous_laplaceBeltrami hφ
  have hlap_ne : ∀ x ∈ (Set.univ : Set M), TauCeti.Manifold.laplaceBeltrami I φ x ≠ 0 := by
    intro x _ hlap0
    have hmag := abs_laplaceBeltrami_eq_mul_sq I (heq x)
    rw [hlap0, abs_zero] at hmag
    have hsq0 : φ x ^ 2 = 0 := by nlinarith [sq_pos_of_pos hμ]
    exact hno_zero x (sq_eq_zero_iff.mp hsq0)
  have hint_zero : ∫ x, TauCeti.Manifold.laplaceBeltrami I φ x
      ∂TauCeti.riemannianVolume I M = 0 := by
    have hdiv := TauCeti.Manifold.integral_mul_laplaceBeltrami (M := M) (I := I)
      (f := fun _ : M ↦ (1 : ℝ)) (g := φ) contMDiff_const
      (HasCompactSupport.of_compactSpace _) hφ
    have hmgrad_const (x : M) :
        inner ℝ (TauCeti.Manifold.mgradient I (fun _ : M ↦ (1 : ℝ)) x)
          (TauCeti.Manifold.mgradient I φ x) = 0 := by
      simp [TauCeti.Manifold.mgradient_const]
    simp only [one_mul, hmgrad_const, integral_zero, neg_zero] at hdiv
    exact hdiv
  have hlap_int : Integrable (TauCeti.Manifold.laplaceBeltrami I φ)
      (TauCeti.riemannianVolume I M) :=
    hlap_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨x_wit⟩ := (inferInstance : Nonempty M)
  rcases constant_sign_on_preconnected_of_ne_zero isPreconnected_univ hlap_cont hlap_ne with
    hpos | hneg
  · have hz := eq_zero_of_integral_eq_zero_of_nonneg hlap_cont
      (fun x ↦ (hpos x trivial).le) hlap_int hint_zero x_wit
    linarith [hpos x_wit trivial]
  · have hneg_int : ∫ x, (-TauCeti.Manifold.laplaceBeltrami I φ x)
        ∂TauCeti.riemannianVolume I M = 0 := by
      rw [integral_neg, hint_zero, neg_zero]
    have hz := eq_zero_of_integral_eq_zero_of_nonneg hlap_cont.neg
      (fun x ↦ neg_nonneg.mpr (hneg x trivial).le) hlap_int.neg hneg_int x_wit
    change -TauCeti.Manifold.laplaceBeltrami I φ x_wit = 0 at hz
    linarith [hneg x_wit trivial]

end ClosedManifold

/-! ### 3. Elementary 1D Second-Order Grönwall Vanishing Lemma -/

/-- **Elementary second-order Grönwall uniqueness lemma on $[a, b]$**: if
$\varphi \in C^2(\mathbb{R})$ satisfies $|\varphi''(x)| \le K\,|\varphi(x)|$ on $[a, b]$ ($K \ge 0$)
and $\varphi(x_0) = \varphi'(x_0) = 0$ at some point $x_0 \in [a, b]$, then $\varphi \equiv 0$ on
$[a, b]$. -/
theorem gronwall_second_order_vanish_Icc {a b x₀ K : ℝ} (hx₀ : x₀ ∈ Set.Icc a b) (hK : 0 ≤ K)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hφ0 : φ x₀ = 0) (hdφ0 : deriv φ x₀ = 0)
    (hbound : ∀ x ∈ Set.Icc a b, |iteratedDeriv 2 φ x| ≤ K * |φ x|) :
    ∀ x ∈ Set.Icc a b, φ x = 0 := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  have hdφ_c1 : ContDiff ℝ 1 (deriv φ) := (show ContDiff ℝ (1 + 1) φ from hφ).deriv'
  let g : ℝ → ℝ := fun x ↦ φ x ^ 2 + deriv φ x ^ 2
  let g' : ℝ → ℝ := fun x ↦ 2 * φ x * deriv φ x + 2 * deriv φ x * iteratedDeriv 2 φ x
  have hg_deriv (x : ℝ) : HasDerivAt g (g' x) x := by
    have hd1 := ((hφ1.differentiable one_ne_zero x).hasDerivAt.pow 2)
    have hd2 := ((hdφ_c1.differentiable one_ne_zero x).hasDerivAt.pow 2)
    have hdd : deriv (deriv φ) x = iteratedDeriv 2 φ x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    convert hd1.add hd2 using 1
    dsimp [g']
    rw [hdd]
    ring
  have hg0 : g x₀ = 0 := by simp [g, hφ0, hdφ0]
  have hg_nonneg (x : ℝ) : 0 ≤ g x := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hg'_est (x : ℝ) (hx : x ∈ Set.Icc a b) : |g' x| ≤ (1 + K) * g x := by
    have hb := hbound x hx
    have htri : |g' x| ≤ 2 * |φ x| * |deriv φ x| + 2 * |deriv φ x| * |iteratedDeriv 2 φ x| := by
      dsimp [g']
      calc
        |2 * φ x * deriv φ x + 2 * deriv φ x * iteratedDeriv 2 φ x|
            ≤ |2 * φ x * deriv φ x| + |2 * deriv φ x * iteratedDeriv 2 φ x| := abs_add_le _ _
        _ = 2 * |φ x| * |deriv φ x| + 2 * |deriv φ x| * |iteratedDeriv 2 φ x| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul_le : 2 * |deriv φ x| * |iteratedDeriv 2 φ x| ≤
        2 * K * (|φ x| * |deriv φ x|) := by
      have h0 : 0 ≤ 2 * |deriv φ x| := by positivity
      nlinarith
    have hamgm : 2 * (|φ x| * |deriv φ x|) ≤ g x := by
      dsimp [g]
      have hsq : 0 ≤ (|φ x| - |deriv φ x|) ^ 2 := sq_nonneg _
      have ha1 : |φ x| ^ 2 = φ x ^ 2 := sq_abs _
      have ha2 : |deriv φ x| ^ 2 = deriv φ x ^ 2 := sq_abs _
      nlinarith
    nlinarith
  -- Right half `[x₀, b]`: damp by `exp (-(1 + K) * x)`.
  have hright : ∀ x ∈ Set.Icc x₀ b, g x ≤ 0 := by
    let Fp : ℝ → ℝ := fun x ↦ Real.exp (-(1 + K) * x) * g x
    let Fp' : ℝ → ℝ := fun x ↦ Real.exp (-(1 + K) * x) * (g' x - (1 + K) * g x)
    have hdFp (x : ℝ) : HasDerivAt Fp (Fp' x) x := by
      have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (-(1 + K) * y))
          (Real.exp (-(1 + K) * x) * (-(1 + K))) x := by
        convert ((hasDerivAt_id' x).const_mul (-(1 + K))).exp using 1
        ring
      convert hexp.mul (hg_deriv x) using 1
      dsimp [Fp']
      ring
    have hFp_cont : ContinuousOn Fp (Set.Icc x₀ b) :=
      (continuous_iff_continuousAt.mpr fun x ↦ (hdFp x).continuousAt).continuousOn
    have hle := image_le_of_deriv_right_le_deriv_boundary hFp_cont
      (fun x _ ↦ (hdFp x).hasDerivWithinAt)
      (show Fp x₀ ≤ 0 by simp [Fp, hg0])
      continuousOn_const
      (fun x _ ↦ (hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt)
      (fun x hx ↦ by
        have hx_ab : x ∈ Set.Icc a b := ⟨hx₀.1.trans hx.1, le_of_lt hx.2⟩
        have hest : g' x ≤ (1 + K) * g x := (le_abs_self _).trans (hg'_est x hx_ab)
        have hexp_pos : 0 < Real.exp (-(1 + K) * x) := Real.exp_pos _
        dsimp [Fp']
        nlinarith)
    intro x hx
    have hFx : Fp x ≤ 0 := hle hx
    dsimp [Fp] at hFx
    have hexp_pos : 0 < Real.exp (-(1 + K) * x) := Real.exp_pos _
    nlinarith
  -- Left half `[a, x₀]`: reflect `y ↦ -y` on `[-x₀, -a]`.
  have hleft : ∀ x ∈ Set.Icc a x₀, g x ≤ 0 := by
    let Fm : ℝ → ℝ := fun y ↦ Real.exp (-(1 + K) * y) * g (-y)
    let Fm' : ℝ → ℝ := fun y ↦ Real.exp (-(1 + K) * y) * (-g' (-y) - (1 + K) * g (-y))
    have hdFm (y : ℝ) : HasDerivAt Fm (Fm' y) y := by
      have hexp : HasDerivAt (fun z : ℝ ↦ Real.exp (-(1 + K) * z))
          (Real.exp (-(1 + K) * y) * (-(1 + K))) y := by
        convert ((hasDerivAt_id' y).const_mul (-(1 + K))).exp using 1
        ring
      have hgn : HasDerivAt (fun z : ℝ ↦ g (-z)) (-g' (-y)) y := by
        convert (hg_deriv (-y)).comp y (hasDerivAt_id' y).neg using 1
        · rfl
        · ring
      convert hexp.mul hgn using 1
      dsimp [Fm']
      ring
    have hFm_cont : ContinuousOn Fm (Set.Icc (-x₀) (-a)) :=
      (continuous_iff_continuousAt.mpr fun y ↦ (hdFm y).continuousAt).continuousOn
    have hle := image_le_of_deriv_right_le_deriv_boundary hFm_cont
      (fun y _ ↦ (hdFm y).hasDerivWithinAt)
      (show Fm (-x₀) ≤ 0 by simp [Fm, hg0])
      continuousOn_const
      (fun y _ ↦ (hasDerivAt_const y (0 : ℝ)).hasDerivWithinAt)
      (fun y hy ↦ by
        have hy_ab : -y ∈ Set.Icc a b := ⟨by linarith [hy.2], by linarith [hy.1, hx₀.2]⟩
        have hest : -(1 + K) * g (-y) ≤ g' (-y) := by
          have ha := abs_le.mp (hg'_est (-y) hy_ab)
          linarith [ha.1]
        have hexp_pos : 0 < Real.exp (-(1 + K) * y) := Real.exp_pos _
        dsimp [Fm']
        nlinarith)
    intro x hx
    have hFy : Fm (-x) ≤ 0 := hle ⟨by linarith [hx.2], by linarith [hx.1]⟩
    dsimp [Fm] at hFy
    rw [neg_neg] at hFy
    have hexp_pos : 0 < Real.exp (-(1 + K) * -x) := Real.exp_pos _
    nlinarith
  intro x hx
  have hgx0 : g x = 0 := by
    rcases le_total x x₀ with hxx₀ | hx₀x
    · exact le_antisymm (hleft x ⟨hx.1, hxx₀⟩) (hg_nonneg x)
    · exact le_antisymm (hright x ⟨hx₀x, hx.2⟩) (hg_nonneg x)
  dsimp [g] at hgx0
  nlinarith [sq_nonneg (φ x), sq_nonneg (deriv φ x)]

/-- From the nonlinear equation $\mathfrak{D}\varphi + \mu\varphi = 0$ on $[a, b]$, continuity on
compact $[a, b]$ produces an explicit linear Lipschitz constant $K \ge 0$ with
$|\varphi''(x)| \le K|\varphi(x)|$ for all $x \in [a, b]$. -/
theorem exists_second_deriv_linear_bound_on_Icc {a b μ : ℝ} (hab : a ≤ b) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ)
    (heq : ∀ x ∈ Set.Icc a b, radicalLaplacian1D φ x + μ * φ x = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Set.Icc a b, |iteratedDeriv 2 φ x| ≤ K * |φ x| := by
  have hne : (Set.Icc a b).Nonempty := Set.nonempty_Icc.mpr hab
  obtain ⟨x_max, _, hx_max⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_abs.comp hφ.continuous).continuousOn
  let K : ℝ := μ ^ 2 * |φ x_max|
  refine ⟨K, mul_nonneg (sq_nonneg μ) (abs_nonneg _), fun x hx ↦ ?_⟩
  have hrad : radicalLaplacian1D φ x = -(μ * φ x) := by linarith [heq x hx]
  have hsq : |iteratedDeriv 2 φ x| = μ ^ 2 * φ x ^ 2 := by
    have hs := radicalLaplacian1D_sq φ x
    rw [hrad] at hs
    linarith [show (-(μ * φ x)) ^ 2 = μ ^ 2 * φ x ^ 2 by ring]
  have hle_abs : |φ x| ≤ |φ x_max| := hx_max hx
  rw [hsq, ← sq_abs (φ x), sq]
  dsimp [K]
  have h0 : 0 ≤ μ ^ 2 * |φ x| := by positivity
  nlinarith

/-! ### 4. Complete 1D Boundary-Value Classification: Neumann, Periodic, Interior, Dirichlet -/

/-- One-dimensional **Neumann 2-radical eigenpair** on $[a, b]$ (`main.tex:406–408`):
$\varphi \in C^2(\mathbb{R})$ with $\varphi'(a) = \varphi'(b) = 0$, nontrivial on $[a, b]$, solving
$\mathfrak{D}\varphi + \mu\varphi = 0$ on $[a, b]$. -/
def IsNeumannRadicalEigenpair1D (a b μ : ℝ) (φ : ℝ → ℝ) : Prop :=
  0 ≤ μ ∧ ContDiff ℝ 2 φ ∧ deriv φ a = 0 ∧ deriv φ b = 0 ∧
    (∃ x ∈ Set.Icc a b, φ x ≠ 0) ∧
    ∀ x ∈ Set.Icc a b, radicalLaplacian1D φ x + μ * φ x = 0

/-- Unfolding characterization of `IsNeumannRadicalEigenpair1D`. -/
theorem isNeumannRadicalEigenpair1D_iff {a b μ : ℝ} {φ : ℝ → ℝ} :
    IsNeumannRadicalEigenpair1D a b μ φ ↔
      0 ≤ μ ∧ ContDiff ℝ 2 φ ∧ deriv φ a = 0 ∧ deriv φ b = 0 ∧
        (∃ x ∈ Set.Icc a b, φ x ≠ 0) ∧
        ∀ x ∈ Set.Icc a b, radicalLaplacian1D φ x + μ * φ x = 0 := by rfl

/-- The one-dimensional **Neumann 2-radical spectrum** on $[a, b]$. -/
def neumannRadicalSpectrum1D (a b : ℝ) : Set ℝ :=
  {μ : ℝ | ∃ φ : ℝ → ℝ, IsNeumannRadicalEigenpair1D a b μ φ}

/-- Membership characterization for `neumannRadicalSpectrum1D`. -/
theorem mem_neumannRadicalSpectrum1D_iff {a b μ : ℝ} :
    μ ∈ neumannRadicalSpectrum1D a b ↔ ∃ φ : ℝ → ℝ, IsNeumannRadicalEigenpair1D a b μ φ := by rfl

/-- **Complete collapse of the 1D Neumann 2-radical spectrum**: on every nondegenerate compact
interval $[a, b]$ ($a < b$), `neumannRadicalSpectrum1D a b = {0}` — zero strictly positive
Neumann eigenvalues exist! -/
theorem neumannRadicalSpectrum1D_eq_singleton_zero {a b : ℝ} (hab : a < b) :
    neumannRadicalSpectrum1D a b = {0} := by
  ext μ
  rw [mem_neumannRadicalSpectrum1D_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨φ, hμ0, hφ, hda, hdb, ⟨x_nz, hx_nz_mem, hx_nz⟩, heq⟩
    by_contra hμ_ne
    have hμ_pos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμ_ne)
    have hnonpos (x : ℝ) (hx : x ∈ Set.Icc a b) : φ x ≤ 0 := by
      have h0 := radicalLaplacian1D_nonneg φ x
      nlinarith [heq x hx]
    by_cases hhas_zero : ∃ x₀ ∈ Set.Icc a b, φ x₀ = 0
    · rcases hhas_zero with ⟨x₀, hx₀, hφx₀⟩
      have hdφx₀ : deriv φ x₀ = 0 := by
        rcases eq_or_lt_of_le hx₀.1 with rfl | hax₀
        · exact hda
        · rcases eq_or_lt_of_le hx₀.2 with rfl | hx₀b
          · exact hdb
          · have hlmax : IsLocalMax φ x₀ := by
              filter_upwards [isOpen_Ioo.mem_nhds ⟨hax₀, hx₀b⟩] with y hy
              rw [hφx₀]
              exact hnonpos y (Set.Ioo_subset_Icc_self hy)
            exact hlmax.deriv_eq_zero
      obtain ⟨K, hK, hbound⟩ := exists_second_deriv_linear_bound_on_Icc hab.le hφ heq
      have hvanish := gronwall_second_order_vanish_Icc hx₀ hK hφ hφx₀ hdφx₀ hbound
      exact hx_nz (hvanish x_nz hx_nz_mem)
    · push Not at hhas_zero
      have hdd_cont : Continuous (iteratedDeriv 2 φ) :=
        hφ.continuous_iteratedDeriv 2 le_rfl
      have hdd_ne : ∀ x ∈ Set.Icc a b, iteratedDeriv 2 φ x ≠ 0 := by
        intro x hx hdd0
        have hrad0 : radicalLaplacian1D φ x = 0 := (radicalLaplacian1D_eq_zero_iff).mpr hdd0
        have hφ0 : φ x = 0 := by nlinarith [heq x hx]
        exact hhas_zero x hx hφ0
      have hint_zero : ∫ x in a..b, iteratedDeriv 2 φ x = 0 := by
        have hdφ_c1 : ContDiff ℝ 1 (deriv φ) := (show ContDiff ℝ (1 + 1) φ from hφ).deriv'
        have hdiv := interval_divergence_theorem (a := a) (b := b) hdφ_c1
        have hdd_eq (x : ℝ) : deriv (deriv φ) x = iteratedDeriv 2 φ x := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        simp_rw [hdd_eq] at hdiv
        linarith
      rcases constant_sign_on_preconnected_of_ne_zero isPreconnected_Icc hdd_cont hdd_ne with
        hpos | hneg
      · have hint_pos : 0 < ∫ x in a..b, iteratedDeriv 2 φ x :=
          intervalIntegral.integral_pos hab hdd_cont.continuousOn
            (fun x hx ↦ (hpos x (Set.Ioc_subset_Icc_self hx)).le)
            ⟨a, Set.left_mem_Icc.mpr hab.le, hpos a (Set.left_mem_Icc.mpr hab.le)⟩
        linarith
      · have hint_pos : 0 < ∫ x in a..b, -iteratedDeriv 2 φ x :=
          intervalIntegral.integral_pos hab hdd_cont.neg.continuousOn
            (fun x hx ↦ neg_nonneg.mpr (hneg x (Set.Ioc_subset_Icc_self hx)).le)
            ⟨a, Set.left_mem_Icc.mpr hab.le, neg_pos.mpr (hneg a (Set.left_mem_Icc.mpr hab.le))⟩
        rw [intervalIntegral.integral_neg, hint_zero, neg_zero] at hint_pos
        linarith
  · rintro rfl
    refine ⟨fun _ ↦ 1, le_rfl, contDiff_const, by simp, by simp,
      ⟨a, Set.left_mem_Icc.mpr hab.le, one_ne_zero⟩, fun x _ ↦ ?_⟩
    rw [radicalLaplacian1D_def, iteratedDeriv_succ, iteratedDeriv_one]
    simp

/-- One-dimensional **Periodic ($S^1_L$) 2-radical eigenpair** of period $L > 0$:
$\varphi \in C^2(\mathbb{R})$ with $\varphi(x + L) = \varphi(x)$ everywhere, nontrivial, solving
$\mathfrak{D}\varphi + \mu\varphi = 0$ on $\mathbb{R}$. -/
def IsPeriodicRadicalEigenpair1D (L μ : ℝ) (φ : ℝ → ℝ) : Prop :=
  0 ≤ μ ∧ ContDiff ℝ 2 φ ∧ Function.Periodic φ L ∧ (∃ x : ℝ, φ x ≠ 0) ∧
    ∀ x : ℝ, radicalLaplacian1D φ x + μ * φ x = 0

/-- Unfolding characterization of `IsPeriodicRadicalEigenpair1D`. -/
theorem isPeriodicRadicalEigenpair1D_iff {L μ : ℝ} {φ : ℝ → ℝ} :
    IsPeriodicRadicalEigenpair1D L μ φ ↔
      0 ≤ μ ∧ ContDiff ℝ 2 φ ∧ Function.Periodic φ L ∧ (∃ x : ℝ, φ x ≠ 0) ∧
        ∀ x : ℝ, radicalLaplacian1D φ x + μ * φ x = 0 := by rfl

/-- The one-dimensional **Periodic ($S^1_L$) 2-radical spectrum** of period $L > 0$. -/
def periodicRadicalSpectrum1D (L : ℝ) : Set ℝ :=
  {μ : ℝ | ∃ φ : ℝ → ℝ, IsPeriodicRadicalEigenpair1D L μ φ}

/-- Membership characterization for `periodicRadicalSpectrum1D`. -/
theorem mem_periodicRadicalSpectrum1D_iff {L μ : ℝ} :
    μ ∈ periodicRadicalSpectrum1D L ↔ ∃ φ : ℝ → ℝ, IsPeriodicRadicalEigenpair1D L μ φ := by rfl

/-- **Complete collapse of the 1D Periodic ($S^1_L$) 2-radical spectrum**: for every period
$L > 0$, `periodicRadicalSpectrum1D L = {0}` — on the circle $S^1_L$ there are zero positive
2-radical eigenvalues! -/
theorem periodicRadicalSpectrum1D_eq_singleton_zero {L : ℝ} (hL : 0 < L) :
    periodicRadicalSpectrum1D L = {0} := by
  ext μ
  rw [mem_periodicRadicalSpectrum1D_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨φ, hμ0, hφ, hper, ⟨x_nz, hx_nz⟩, heq⟩
    by_contra hμ_ne
    have hμ_pos : 0 < μ := lt_of_le_of_ne hμ0 (Ne.symm hμ_ne)
    have hnonpos (x : ℝ) : φ x ≤ 0 := by
      have h0 := radicalLaplacian1D_nonneg φ x
      nlinarith [heq x]
    let a := x_nz
    let b := x_nz + L
    have hab : a < b := by dsimp [a, b]; linarith
    by_cases hhas_zero : ∃ x₀ ∈ Set.Icc a b, φ x₀ = 0
    · rcases hhas_zero with ⟨x₀, hx₀, hφx₀⟩
      have hlmax : IsLocalMax φ x₀ := Filter.Eventually.of_forall fun y ↦ by
        rw [hφx₀]
        exact hnonpos y
      have hdφx₀ : deriv φ x₀ = 0 := hlmax.deriv_eq_zero
      obtain ⟨K, hK, hbound⟩ := exists_second_deriv_linear_bound_on_Icc hab.le hφ
        (fun x _ ↦ heq x)
      have hvanish := gronwall_second_order_vanish_Icc hx₀ hK hφ hφx₀ hdφx₀ hbound
      exact hx_nz (hvanish a (Set.left_mem_Icc.mpr hab.le))
    · push Not at hhas_zero
      have hdd_cont : Continuous (iteratedDeriv 2 φ) :=
        hφ.continuous_iteratedDeriv 2 le_rfl
      have hdd_ne : ∀ x ∈ Set.Icc a b, iteratedDeriv 2 φ x ≠ 0 := by
        intro x hx hdd0
        have hrad0 : radicalLaplacian1D φ x = 0 := (radicalLaplacian1D_eq_zero_iff).mpr hdd0
        have hφ0 : φ x = 0 := by nlinarith [heq x]
        exact hhas_zero x hx hφ0
      have hd_per : deriv φ b = deriv φ a := by
        have hshift : (fun y : ℝ ↦ φ (y + L)) = φ := funext hper
        have hd1 : HasDerivAt (fun y : ℝ ↦ φ (y + L)) (deriv φ (a + L)) a := by
          have h := ((hφ.of_le (by norm_num)).differentiable one_ne_zero (a + L)).hasDerivAt
          convert h.comp a ((hasDerivAt_id' a).add (hasDerivAt_const a L)) using 1
          · rfl
          · ring
        rw [hshift] at hd1
        exact hd1.deriv.symm
      have hint_zero : ∫ x in a..b, iteratedDeriv 2 φ x = 0 := by
        have hdφ_c1 : ContDiff ℝ 1 (deriv φ) := (show ContDiff ℝ (1 + 1) φ from hφ).deriv'
        have hdiv := interval_divergence_theorem (a := a) (b := b) hdφ_c1
        have hdd_eq (x : ℝ) : deriv (deriv φ) x = iteratedDeriv 2 φ x := by
          rw [iteratedDeriv_succ, iteratedDeriv_one]
        simp_rw [hdd_eq] at hdiv
        linarith
      rcases constant_sign_on_preconnected_of_ne_zero isPreconnected_Icc hdd_cont hdd_ne with
        hpos | hneg
      · have hint_pos : 0 < ∫ x in a..b, iteratedDeriv 2 φ x :=
          intervalIntegral.integral_pos hab hdd_cont.continuousOn
            (fun x hx ↦ (hpos x (Set.Ioc_subset_Icc_self hx)).le)
            ⟨a, Set.left_mem_Icc.mpr hab.le, hpos a (Set.left_mem_Icc.mpr hab.le)⟩
        linarith
      · have hint_pos : 0 < ∫ x in a..b, -iteratedDeriv 2 φ x :=
          intervalIntegral.integral_pos hab hdd_cont.neg.continuousOn
            (fun x hx ↦ neg_nonneg.mpr (hneg x (Set.Ioc_subset_Icc_self hx)).le)
            ⟨a, Set.left_mem_Icc.mpr hab.le, neg_pos.mpr (hneg a (Set.left_mem_Icc.mpr hab.le))⟩
        rw [intervalIntegral.integral_neg, hint_zero, neg_zero] at hint_pos
        linarith
  · rintro rfl
    refine ⟨fun _ ↦ 1, le_rfl, contDiff_const, fun _ ↦ rfl, ⟨0, one_ne_zero⟩, fun x ↦ ?_⟩
    rw [radicalLaplacian1D_def, iteratedDeriv_succ, iteratedDeriv_one]
    simp

/-! ### 5. Explicit Closed-Form Smooth Interior Eigenfamily on $(0, 1)$ -/

/-- Smooth bump cutoff equal to `1` on `[0, 1]` (`closedBall (1/2) (1/2)`) and supported in
`[-1/2, 3/2]` (`closedBall (1/2) 1`), isolating the pole $x = -1$ of $(x + 1)^{-2}$. -/
noncomputable def unitIntervalCutoff : ContDiffBump (1 / 2 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- **Explicit globally $C^\infty$ compactly supported 2-radical eigenfunction family**:
$\varphi_A(x) = -A \cdot \chi(x) / (x + 1)^2$, which equals $-A (x + 1)^{-2}$ on $[0, 1]$ and
solves $\mathfrak{D}\varphi_A(x) + \sqrt{6 / A}\,\varphi_A(x) = 0$ on $(0, 1)$ for every $A > 0$. -/
noncomputable def interiorRadicalWitness (A : ℝ) (x : ℝ) : ℝ :=
  -A * unitIntervalCutoff x / (x + 1) ^ 2

/-- Global $C^\infty$ smoothness of `interiorRadicalWitness A` on all of $\mathbb{R}$. -/
theorem contDiff_interiorRadicalWitness (A : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (interiorRadicalWitness A) := by
  rw [contDiff_iff_contDiffAt]
  intro x₀
  by_cases hx₀ : -3 / 4 < x₀
  · have hden_ne : (x₀ + 1) ^ 2 ≠ 0 := by
      apply pow_ne_zero 2
      linarith
    have hnum : ContDiffAt ℝ n (fun x : ℝ ↦ -A * unitIntervalCutoff x) x₀ :=
      contDiffAt_const.mul (unitIntervalCutoff.contDiff (n := n)).contDiffAt
    have hden : ContDiffAt ℝ n (fun x : ℝ ↦ (x + 1) ^ 2) x₀ :=
      (contDiffAt_id.add contDiffAt_const).pow 2
    exact hnum.div hden hden_ne
  · push Not at hx₀
    have hev : interiorRadicalWitness A =ᶠ[𝓝 x₀] fun _ : ℝ ↦ (0 : ℝ) := by
      have hlt : x₀ < -5 / 8 := by linarith
      filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hlt] with y hy
      change y < -5 / 8 at hy
      have hzero : unitIntervalCutoff y = 0 := by
        apply unitIntervalCutoff.zero_of_le_dist
        rw [Real.dist_eq, abs_of_neg (by linarith)]
        change (1 : ℝ) ≤ -(y - 1 / 2)
        linarith
      simp [interiorRadicalWitness, hzero]
    exact contDiffAt_const.congr_of_eventuallyEq hev

/-- Compact support of `interiorRadicalWitness A` on $\mathbb{R}$. -/
theorem hasCompactSupport_interiorRadicalWitness (A : ℝ) :
    HasCompactSupport (interiorRadicalWitness A) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (1 / 2 : ℝ) 1) ?_
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hnot
  rw [mem_closedBall, not_le] at hnot
  have hz : unitIntervalCutoff x = 0 := unitIntervalCutoff.zero_of_le_dist (le_of_lt hnot)
  apply hx
  simp [interiorRadicalWitness, hz]

/-- Exact closed form of `interiorRadicalWitness A` on `[0, 1]`. -/
theorem interiorRadicalWitness_eq_on_Icc (A : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    interiorRadicalWitness A x = -A / (x + 1) ^ 2 := by
  have hmem : x ∈ closedBall (1 / 2 : ℝ) (1 / 2) := by
    rw [mem_closedBall, Real.dist_eq, abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hone : unitIntervalCutoff x = 1 := unitIntervalCutoff.one_of_mem_closedBall hmem
  simp [interiorRadicalWitness, hone]

/-- Exact closed form of the second derivative of `interiorRadicalWitness A` on `(0, 1)`:
$\varphi_A''(x) = -6A / (x + 1)^4$. -/
theorem iteratedDeriv_two_interiorRadicalWitness_on_Ioo (A : ℝ) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (interiorRadicalWitness A) x = -6 * A / (x + 1) ^ 4 := by
  let ψ : ℝ → ℝ := fun y ↦ -A * ((y + 1) ^ 2)⁻¹
  have hev : interiorRadicalWitness A =ᶠ[𝓝 x] ψ := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [interiorRadicalWitness_eq_on_Icc A (Set.Ioo_subset_Icc_self hy), div_eq_mul_inv]
  have hd1_near : ∀ᶠ y in 𝓝 x, deriv ψ y = 2 * A * ((y + 1) ^ 3)⁻¹ := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hy1 : y + 1 ≠ 0 := by linarith [hy.1]
    have hsq_ne : (y + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hy1
    have hd_sq : HasDerivAt (fun z : ℝ ↦ (z + 1) ^ 2) (2 * (y + 1)) y := by
      convert ((hasDerivAt_id' y).add_const 1).fun_pow 2 using 1
      simp
    have hd : HasDerivAt ψ (2 * A * ((y + 1) ^ 3)⁻¹) y := by
      convert (hd_sq.fun_inv hsq_ne).const_mul (-A) using 1
      field_simp [hy1]
    exact hd.deriv
  have hd2_at : deriv (fun y : ℝ ↦ 2 * A * ((y + 1) ^ 3)⁻¹) x = -6 * A / (x + 1) ^ 4 := by
    have hx1 : x + 1 ≠ 0 := by linarith [hx.1]
    have hcube_ne : (x + 1) ^ 3 ≠ 0 := pow_ne_zero 3 hx1
    have hd_cube : HasDerivAt (fun z : ℝ ↦ (z + 1) ^ 3) (3 * (x + 1) ^ 2) x := by
      convert ((hasDerivAt_id' x).add_const 1).fun_pow 3 using 1
      simp
    have hd : HasDerivAt (fun y : ℝ ↦ 2 * A * ((y + 1) ^ 3)⁻¹) (-6 * A / (x + 1) ^ 4) x := by
      convert (hd_cube.fun_inv hcube_ne).const_mul (2 * A) using 1
      field_simp [hx1]
      ring
    exact hd.deriv
  have hcongr1 : deriv (interiorRadicalWitness A) =ᶠ[𝓝 x] deriv ψ := hev.deriv
  have hcongr2 : deriv (interiorRadicalWitness A) =ᶠ[𝓝 x] fun y ↦ 2 * A * ((y + 1) ^ 3)⁻¹ :=
    hcongr1.trans hd1_near
  rw [iteratedDeriv_succ, iteratedDeriv_one, hcongr2.deriv_eq, hd2_at]

/-- **Explicit smooth interior eigenpair theorem**: for every $A > 0$, `interiorRadicalWitness A`
is a genuine $C^\infty$ 2-radical eigenfunction on $(0, 1)$ with eigenvalue
$\mu = \sqrt{6 / A} > 0$! -/
theorem isRadicalEigenpairOn_interiorRadicalWitness {A : ℝ} (hA : 0 < A) :
    IsRadicalEigenpairOn 𝓘(ℝ, ℝ) (Set.Ioo (0 : ℝ) 1) Set.univ
      (Real.sqrt (6 / A)) (interiorRadicalWitness A) := by
  rw [isRadicalEigenpairOn_iff]
  have hcd2 : ContDiff ℝ 2 (interiorRadicalWitness A) := contDiff_interiorRadicalWitness A
  refine ⟨Real.sqrt_nonneg _, trivial, contMDiff_iff_contDiff.mpr hcd2, ?_, ?_⟩
  · refine ⟨1 / 2, by norm_num, ?_⟩
    rw [interiorRadicalWitness_eq_on_Icc A ⟨by norm_num, by norm_num⟩]
    have hne : -A / (1 / 2 + 1 : ℝ) ^ 2 ≠ 0 := by
      apply div_ne_zero (neg_ne_zero.mpr (ne_of_gt hA))
      norm_num
    exact hne
  · intro x hx
    rw [radicalLaplaceBeltrami_modelSpace_eq hcd2 x, radicalLaplacian_real_eq_1D,
      radicalLaplacian1D_def, iteratedDeriv_two_interiorRadicalWitness_on_Ioo A hx,
      interiorRadicalWitness_eq_on_Icc A (Set.Ioo_subset_Icc_self hx)]
    have hx1_pos : 0 < x + 1 := by linarith [hx.1]
    have hx2_pos : 0 < (x + 1) ^ 2 := by positivity
    have habs : |-6 * A / (x + 1) ^ 4| = (6 * A) / ((x + 1) ^ 2) ^ 2 := by
      have hrew : -6 * A / (x + 1) ^ 4 = -((6 * A) / ((x + 1) ^ 2) ^ 2) := by ring
      rw [hrew, abs_neg, abs_of_pos (by positivity)]
    rw [habs, Real.sqrt_div (by positivity), Real.sqrt_sq hx2_pos.le,
      Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 6), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 6)]
    have hsA_ne : Real.sqrt A ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hA)
    have hsqA : Real.sqrt A * Real.sqrt A = A := Real.mul_self_sqrt hA.le
    calc
      Real.sqrt 6 * Real.sqrt A / (x + 1) ^ 2 + Real.sqrt 6 / Real.sqrt A * (-A / (x + 1) ^ 2)
          = Real.sqrt 6 * Real.sqrt A / (x + 1) ^ 2 +
              Real.sqrt 6 / Real.sqrt A * (-(Real.sqrt A * Real.sqrt A) / (x + 1) ^ 2) := by
            rw [hsqA]
      _ = 0 := by field_simp [hsA_ne, ne_of_gt hx2_pos]; ring

/-- **Complete interior 2-radical spectrum on $(0, 1)$**: the interior 2-radical spectrum on
$(0, 1) \subseteq \mathbb{R}$ equals the entire closed half-line $[0, \infty)$ (realizing the
second branch of `radicalSpectrumOn_pos_dichotomy`). -/
theorem interiorRadicalSpectrum1D_eq_Ici_zero :
    radicalSpectrumOn 𝓘(ℝ, ℝ) (Set.Ioo (0 : ℝ) 1) Set.univ = Set.Ici 0 := by
  ext μ
  simp only [Set.mem_Ici]
  constructor
  · exact nonneg_of_mem_radicalSpectrumOn 𝓘(ℝ, ℝ)
  · intro hμ
    rcases eq_or_lt_of_le hμ with rfl | hμ_pos
    · rw [mem_radicalSpectrumOn_iff]
      refine ⟨fun _ ↦ 1, ?_⟩
      rw [isRadicalEigenpairOn_iff]
      refine ⟨le_rfl, trivial, contMDiff_const, ⟨1 / 2, by norm_num, one_ne_zero⟩, fun x _ ↦ ?_⟩
      rw [radicalLaplaceBeltrami_const]
      simp
    · let A : ℝ := 6 / μ ^ 2
      have hA_pos : 0 < A := div_pos (by norm_num) (sq_pos_of_pos hμ_pos)
      have hpair := isRadicalEigenpairOn_interiorRadicalWitness hA_pos
      have hmu_eq : Real.sqrt (6 / A) = μ := by
        dsimp [A]
        have hrew : 6 / (6 / μ ^ 2) = μ ^ 2 := by
          field_simp [ne_of_gt (sq_pos_of_pos hμ_pos)]
        rw [hrew, Real.sqrt_sq hμ_pos.le]
      rw [hmu_eq] at hpair
      exact (mem_radicalSpectrumOn_iff 𝓘(ℝ, ℝ)).mpr ⟨interiorRadicalWitness A, hpair⟩

/-! ### 6. One-Dimensional Dirichlet Eigenpairs: Strict Negativity, Convexity, Non-Orthogonality -/

/-- One-dimensional **Dirichlet 2-radical eigenpair** on $[a, b]$ (`main.tex:402–405`):
$\varphi \in C^2(\mathbb{R})$ with $\varphi(a) = \varphi(b) = 0$, nontrivial on $(a, b)$, solving
$\mathfrak{D}\varphi + \mu\varphi = 0$ on $[a, b]$. -/
def IsDirichletRadicalEigenpair1D (a b μ : ℝ) (φ : ℝ → ℝ) : Prop :=
  0 ≤ μ ∧ ContDiff ℝ 2 φ ∧ φ a = 0 ∧ φ b = 0 ∧
    (∃ x ∈ Set.Ioo a b, φ x ≠ 0) ∧
    ∀ x ∈ Set.Icc a b, radicalLaplacian1D φ x + μ * φ x = 0

/-- Unfolding characterization of `IsDirichletRadicalEigenpair1D`. -/
theorem isDirichletRadicalEigenpair1D_iff {a b μ : ℝ} {φ : ℝ → ℝ} :
    IsDirichletRadicalEigenpair1D a b μ φ ↔
      0 ≤ μ ∧ ContDiff ℝ 2 φ ∧ φ a = 0 ∧ φ b = 0 ∧
        (∃ x ∈ Set.Ioo a b, φ x ≠ 0) ∧
        ∀ x ∈ Set.Icc a b, radicalLaplacian1D φ x + μ * φ x = 0 := by rfl

/-- The one-dimensional **Dirichlet 2-radical spectrum** on $[a, b]$. -/
def dirichletRadicalSpectrum1D (a b : ℝ) : Set ℝ :=
  {μ : ℝ | ∃ φ : ℝ → ℝ, IsDirichletRadicalEigenpair1D a b μ φ}

/-- Membership characterization for `dirichletRadicalSpectrum1D`. -/
theorem mem_dirichletRadicalSpectrum1D_iff {a b μ : ℝ} :
    μ ∈ dirichletRadicalSpectrum1D a b ↔ ∃ φ : ℝ → ℝ, IsDirichletRadicalEigenpair1D a b μ φ := by
  rfl

/-- Zero is never a Dirichlet 2-radical eigenvalue on $[a, b]$ ($a < b$), because any harmonic
function $\varphi'' = 0$ with $\varphi(a) = \varphi(b) = 0$ vanishes identically on $[a, b]$. -/
theorem zero_not_mem_dirichletRadicalSpectrum1D {a b : ℝ} (hab : a < b) :
    (0 : ℝ) ∉ dirichletRadicalSpectrum1D a b := by
  rintro ⟨φ, _, hφ, hφa, hφb, ⟨x_nz, hx_nz_mem, hx_nz⟩, heq⟩
  have hdd0 (x : ℝ) (hx : x ∈ Set.Icc a b) : iteratedDeriv 2 φ x = 0 := by
    have hr0 : radicalLaplacian1D φ x = 0 := by linarith [heq x hx]
    exact radicalLaplacian1D_eq_zero_iff.mp hr0
  have hdφ_c1 : ContDiff ℝ 1 (deriv φ) := (show ContDiff ℝ (1 + 1) φ from hφ).deriv'
  have hd_const (x : ℝ) (hx : x ∈ Set.Icc a b) : deriv φ x = deriv φ a := by
    have hftc := interval_divergence_theorem (a := a) (b := x) hdφ_c1
    have hzero_int : ∫ t in a..x, deriv (deriv φ) t = 0 := by
      apply intervalIntegral.integral_zero_ae
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      rw [uIoc_of_le hx.1] at ht
      have h2 := hdd0 t ⟨ht.1.le, ht.2.trans hx.2⟩
      rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2
    linarith
  have hdφa_zero : deriv φ a = 0 := by
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    have hftc := interval_divergence_theorem (a := a) (b := b) hφ1
    have hcongr : ∫ t in a..b, deriv φ t = ∫ _ in a..b, deriv φ a := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab.le]
      exact fun t ht ↦ hd_const t ht
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul, hφa, hφb] at hftc
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
    nlinarith
  have hφ_zero : φ x_nz = 0 := by
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    have hftc := interval_divergence_theorem (a := a) (b := x_nz) hφ1
    have hcongr : ∫ t in a..x_nz, deriv φ t = 0 := by
      apply intervalIntegral.integral_zero_ae
      refine Filter.Eventually.of_forall fun t ht ↦ ?_
      rw [uIoc_of_le hx_nz_mem.1.le] at ht
      rw [hd_const t ⟨ht.1.le, ht.2.trans hx_nz_mem.2.le⟩, hdφa_zero]
    rw [hcongr, hφa] at hftc
    linarith
  exact hx_nz hφ_zero

/-- Every 1D Dirichlet 2-radical eigenpair has strictly positive eigenvalue $\mu > 0$. -/
theorem pos_of_isDirichletRadicalEigenpair1D {a b μ : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hpair : IsDirichletRadicalEigenpair1D a b μ φ) : 0 < μ := by
  have h0 : 0 ≤ μ := (isDirichletRadicalEigenpair1D_iff.mp hpair).1
  refine lt_of_le_of_ne h0 ?_
  rintro rfl
  exact zero_not_mem_dirichletRadicalSpectrum1D hab ⟨φ, hpair⟩

/-- **Strict interior negativity of 1D Dirichlet 2-radical eigenfunctions**: every Dirichlet
2-radical eigenfunction $\varphi$ on $[a, b]$ ($a < b$) satisfies $\varphi(x) < 0$ at *every*
interior point $x \in (a, b)$ (it can never vanish or change sign inside $(a, b)$!). -/
theorem dirichlet_radical_eigenfunction_strict_neg_1D {a b μ : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hpair : IsDirichletRadicalEigenpair1D a b μ φ) :
    ∀ x ∈ Set.Ioo a b, φ x < 0 := by
  have hμ_pos : 0 < μ := pos_of_isDirichletRadicalEigenpair1D hab hpair
  rcases isDirichletRadicalEigenpair1D_iff.mp hpair with
    ⟨_, hφ, _, _, ⟨x_nz, hx_nz_mem, hx_nz⟩, heq⟩
  have hnonpos (y : ℝ) (hy : y ∈ Set.Icc a b) : φ y ≤ 0 := by
    have h0 := radicalLaplacian1D_nonneg φ y
    nlinarith [heq y hy]
  intro x hx
  refine lt_of_le_of_ne (hnonpos x (Set.Ioo_subset_Icc_self hx)) ?_
  intro hφx0
  have hlmax : IsLocalMax φ x := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    rw [hφx0]
    exact hnonpos y (Set.Ioo_subset_Icc_self hy)
  obtain ⟨K, hK, hbound⟩ := exists_second_deriv_linear_bound_on_Icc hab.le hφ heq
  have hvanish := gronwall_second_order_vanish_Icc (Set.Ioo_subset_Icc_self hx) hK hφ hφx0
    hlmax.deriv_eq_zero hbound
  exact hx_nz (hvanish x_nz (Set.Ioo_subset_Icc_self hx_nz_mem))

/-- **Strict interior convexity and Emden–Fowler reduction**: every 1D Dirichlet 2-radical
eigenfunction on $[a, b]$ ($a < b$) satisfies $\varphi''(x) = \mu^2 \varphi(x)^2 > 0$ for all
$x \in (a, b)$. -/
theorem dirichlet_radical_eigenfunction_strict_convex_1D {a b μ : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hpair : IsDirichletRadicalEigenpair1D a b μ φ) :
    ∀ x ∈ Set.Ioo a b, iteratedDeriv 2 φ x = μ ^ 2 * φ x ^ 2 ∧ 0 < iteratedDeriv 2 φ x := by
  have hμ_pos : 0 < μ := pos_of_isDirichletRadicalEigenpair1D hab hpair
  have hneg_in := dirichlet_radical_eigenfunction_strict_neg_1D hab hpair
  rcases isDirichletRadicalEigenpair1D_iff.mp hpair with ⟨_, hφ, hφa, hφb, _, heq⟩
  have hmag (x : ℝ) (hx : x ∈ Set.Icc a b) : |iteratedDeriv 2 φ x| = μ ^ 2 * φ x ^ 2 := by
    have hr : radicalLaplacian1D φ x = -(μ * φ x) := by linarith [heq x hx]
    have hs := radicalLaplacian1D_sq φ x
    rw [hr] at hs
    linarith [show (-(μ * φ x)) ^ 2 = μ ^ 2 * φ x ^ 2 by ring]
  have hdd_cont : Continuous (iteratedDeriv 2 φ) := hφ.continuous_iteratedDeriv 2 le_rfl
  have hdd_ne : ∀ x ∈ Set.Ioo a b, iteratedDeriv 2 φ x ≠ 0 := by
    intro x hx hdd0
    have hm := hmag x (Set.Ioo_subset_Icc_self hx)
    rw [hdd0, abs_zero] at hm
    have hlt : φ x < 0 := hneg_in x hx
    nlinarith [sq_pos_of_pos hμ_pos, sq_pos_of_neg hlt]
  have hdd_pos_all : ∀ x ∈ Set.Ioo a b, 0 < iteratedDeriv 2 φ x := by
    rcases constant_sign_on_preconnected_of_ne_zero isPreconnected_Ioo hdd_cont hdd_ne with
      hpos | hneg_dd
    · exact hpos
    · exfalso
      let w : ℝ → ℝ := fun x ↦ (x - a) * (b - x)
      have hw_c2 : ContDiff ℝ 2 w :=
        (contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)
      have hdw (x : ℝ) : deriv w x = a + b - 2 * x := by
        have hd1 : HasDerivAt (fun y : ℝ ↦ y - a) 1 x := (hasDerivAt_id' x).sub_const a
        have hd2 : HasDerivAt (fun y : ℝ ↦ b - y) (0 - 1) x :=
          (hasDerivAt_const x b).sub (hasDerivAt_id' x)
        have hd : HasDerivAt w ((1 : ℝ) * (b - x) + (x - a) * (0 - 1)) x := hd1.mul hd2
        rw [hd.deriv]
        ring
      have hddw (x : ℝ) : iteratedDeriv 2 w x = -2 := by
        rw [iteratedDeriv_succ, iteratedDeriv_one, funext hdw]
        have hd : HasDerivAt (fun y : ℝ ↦ a + b - 2 * y) (0 - 2 * 1) x :=
          (hasDerivAt_const x (a + b)).sub ((hasDerivAt_id' x).const_mul 2)
        rw [hd.deriv]
        ring
      have hg2 := interval_green_second_identity (a := a) (b := b) hφ hw_c2
      have hwa : w a = 0 := by simp [w]
      have hwb : w b = 0 := by simp [w]
      rw [hwa, hwb, hφa, hφb] at hg2
      simp only [zero_mul, sub_self, hddw] at hg2
      -- On `(a, b)`, `w > 0`, `φ'' < 0`, and `φ < 0`, so `-(w * φ'' - φ * (-2)) > 0`.
      let mid : ℝ := (a + b) / 2
      have hmid_in : mid ∈ Set.Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
      let q : ℝ → ℝ := fun x ↦ -(w x * iteratedDeriv 2 φ x - φ x * (-2))
      have hq_cont : Continuous q :=
        ((hw_c2.continuous.mul hdd_cont).sub (hφ.continuous.mul continuous_const)).neg
      have hq_nonneg : ∀ x ∈ Set.Ioc a b, 0 ≤ q x := by
        intro x hx
        rcases eq_or_lt_of_le hx.2 with rfl | hxb
        · simp [q, w, hφb]
        · have hwx : 0 ≤ w x := mul_nonneg (sub_nonneg.mpr hx.1.le) (sub_nonneg.mpr hxb.le)
          have hddx : iteratedDeriv 2 φ x < 0 := hneg_dd x ⟨hx.1, hxb⟩
          have hφx : φ x < 0 := hneg_in x ⟨hx.1, hxb⟩
          dsimp [q]
          nlinarith
      have hq_mid_pos : 0 < q mid := by
        have hw_mid : 0 < w mid := mul_pos (sub_pos.mpr hmid_in.1) (sub_pos.mpr hmid_in.2)
        have hdd_mid : iteratedDeriv 2 φ mid < 0 := hneg_dd mid hmid_in
        have hφ_mid : φ mid < 0 := hneg_in mid hmid_in
        dsimp [q]
        nlinarith
      have hint_pos : 0 < ∫ x in a..b, q x :=
        intervalIntegral.integral_pos hab hq_cont.continuousOn hq_nonneg
          ⟨mid, Set.Ioo_subset_Icc_self hmid_in, hq_mid_pos⟩
      have hint_zero : ∫ x in a..b, q x = 0 := by
        dsimp [q]
        rw [intervalIntegral.integral_neg, hg2, neg_zero]
      linarith
  intro x hx
  have hp : 0 < iteratedDeriv 2 φ x := hdd_pos_all x hx
  have hm := hmag x (Set.Ioo_subset_Icc_self hx)
  rw [abs_of_pos hp] at hm
  exact ⟨hm, hp⟩

/-- **Complete failure of $L^2$ orthogonality for 1D Dirichlet 2-radical eigenfunctions
(`main.tex:425–456`)**: for *any* two 1D Dirichlet 2-radical eigenpairs $(\mu_1, \varphi_1)$ and
$(\mu_2, \varphi_2)$ on $[a, b]$ ($a < b$), their $L^2$ inner product is strictly positive
($\int_a^b \varphi_1(x)\varphi_2(x)\,dx > 0$), so **no two Dirichlet 2-radical eigenfunctions are
ever orthogonal**! -/
theorem dirichlet_radical_eigenfunctions_inner_pos_1D {a b μ₁ μ₂ : ℝ} (hab : a < b)
    {φ₁ φ₂ : ℝ → ℝ}
    (h₁ : IsDirichletRadicalEigenpair1D a b μ₁ φ₁)
    (h₂ : IsDirichletRadicalEigenpair1D a b μ₂ φ₂) :
    0 < ∫ x in a..b, φ₁ x * φ₂ x := by
  have hneg₁ := dirichlet_radical_eigenfunction_strict_neg_1D hab h₁
  have hneg₂ := dirichlet_radical_eigenfunction_strict_neg_1D hab h₂
  have hc₁ : Continuous φ₁ := (isDirichletRadicalEigenpair1D_iff.mp h₁).2.1.continuous
  have hc₂ : Continuous φ₂ := (isDirichletRadicalEigenpair1D_iff.mp h₂).2.1.continuous
  have hint : IntervalIntegrable (fun x ↦ φ₁ x * φ₂ x) volume a b :=
    (hc₁.mul hc₂).intervalIntegrable a b
  exact intervalIntegral.intervalIntegral_pos_of_pos_on hint
    (fun x hx ↦ mul_pos_of_neg_of_neg (hneg₁ x hx) (hneg₂ x hx)) hab

/-- Unconditional refutation of $L^2$-orthogonality of distinct-eigenvalue 1D Dirichlet 2-radical
eigenfunctions (`main.tex:425–438, 449–456`). -/
theorem no_orthogonal_dirichlet_radical_eigenfunctions_1D {a b : ℝ} (hab : a < b) :
    ¬ ∃ (μ₁ μ₂ : ℝ) (φ₁ φ₂ : ℝ → ℝ),
      IsDirichletRadicalEigenpair1D a b μ₁ φ₁ ∧
      IsDirichletRadicalEigenpair1D a b μ₂ φ₂ ∧
      ∫ x in a..b, φ₁ x * φ₂ x = 0 := by
  rintro ⟨μ₁, μ₂, φ₁, φ₂, h₁, h₂, horth⟩
  have hpos := dirichlet_radical_eigenfunctions_inner_pos_1D hab h₁ h₂
  linarith

/-- Concrete non-vacuity witness for the positive eigenpair theorems
(`eigenfunction_nonpos_of_pos`, `abs_laplaceBeltrami_eq_mul_sq`, `isRadicalEigenpairOn_smul`) on
$(0, 1) \subseteq \mathbb{R}$. -/
theorem exists_smooth_positive_radical_eigenpair_witness :
    ∃ (μ : ℝ) (φ : ℝ → ℝ),
      0 < μ ∧ ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      IsRadicalEigenpairOn 𝓘(ℝ, ℝ) (Set.Ioo (0 : ℝ) 1) Set.univ μ φ := by
  refine ⟨Real.sqrt 6, interiorRadicalWitness 1, by positivity,
    contDiff_interiorRadicalWitness 1, hasCompactSupport_interiorRadicalWitness 1, ?_⟩
  simpa using isRadicalEigenpairOn_interiorRadicalWitness zero_lt_one

end Papers.arxiv_2303_11605
