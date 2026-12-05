module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shouvik Datta Choudhury, "2-Radical Laplace
   Operators", arXiv:2303.11605, https://arxiv.org/abs/2303.11605. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Connected.LocallyConnected
public import Papers.arxiv_2303_11605.VariationalPrinciples
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Nodal Domains, Courant–Pleijel Audit, Picone–Barta Inequality, and Disjoint Nodal Volume Bounds

The second half of Section 10 of `arXiv:2303.11605v1` (`main.tex:827–1005`) introduces:

1. **Definition 10.2 — Nodal Sets and Nodal Domains (`main.tex:827–829`)**: for a continuous
   function $f$ on $M$ (or an open domain $D \subseteq M$), its nodal set is $f^{-1}(0)$ and its
   nodal domains are the connected components of $\{x \in D \mid f(x) \neq 0\}$.
2. **Theorem 7 & Corollaries 7.1–7.2 — Courant Nodal Domain Claims (`main.tex:830–858`)**: asserts
   that 2-radical eigenfunctions obey Courant's nodal count bound and that constant-sign
   eigenfunctions belong to a unique ground-state eigenvalue $\sqrt{|\lambda_1|}$.
3. **Lemma 8 (`main.tex:876–881`)**: asserts that if
   $\mathfrak{D}\varphi + \sqrt{|\lambda|}\,\varphi = 0$ and $\Omega$ is a nodal domain of
   $\varphi$, then $\sqrt{|\lambda|} = \lambda^*(\Omega)$.
4. **Theorem 9 — Pleijel's Nodal Domain Claim (`main.tex:951–961`, proof `962–1005`)**: combines
   Lemma 8, Faber–Krahn ($\{\sqrt{|\lambda|}^*(\Omega)\}^{n/2} \mathrm{vol}(\Omega) >
   (2\pi)^n / \omega_n$, `main.tex:954`), and Theorem 2 (Weyl's law) to claim
   $\limsup_{k \to \infty} n_k / k < 1$, writing $(\sqrt{|\lambda_k|})^{n/2}$ at
   `main.tex:996–1002`.

This module formalizes Definition 10.2, proves the topological and sign properties of nodal
domains, proves unconditional refutations of Corollary 7.1, Lemma 8, and the scaling step of
Theorem 9, and proves the genuine Riemannian counterparts:

* **Nodal Domain Topology & Sign Dichotomy**: openness on `[LocallyConnectedSpace X]`, pairwise
  equality-or-disjointness (`isNodalDomainOn_eq_or_disjoint`), strict constant sign on every nodal
  domain (`nodalDomain_strict_sign`), and nonzero-scalar invariance (`isNodalDomainOn_smul`).
* **2-Radical Nodal Rigidity & Refutations**:
  - Every nodal domain of any positive 2-radical eigenfunction is strictly negative — zero positive
    nodal domains exist (`radical_eigenfunction_nodalDomain_neg`).
  - On $(a, b)$ ($a < b$), every 1D Dirichlet 2-radical eigenfunction has $(a, b)$ itself as its
    unique nodal domain (`dirichlet_1D_nodalDomain_unique`).
  - Unconditional refutation of Corollary 7.1 (`not_claimedConstantSignUniqueEigenvalue`) and
    Lemma 8 (`not_claimedNodalFundamentalToneEq`) on the genuine 1D Dirichlet cone
    `dirichletCone1D 0 1`, plus refutation of the exponent-$n/2$ scaling step at
    `main.tex:954, 996–1002` (`radicalSpectralParam_rpow_half_lt`).
* **Picone's Identity & Barta's Fundamental-Tone Inequality on Riemannian Manifolds**:
  for any $C^2$ function $u$ nonvanishing on an open subset $\Omega \subseteq M$ solving the
  classical Laplace–Beltrami equation $-\Delta_g u = \lambda u$ on $\Omega$, every admissible test
  function $f \in C_c^1(\Omega)$ satisfies $\lambda \le R(f)$ (`picone_rayleigh_lower_bound`) and
  hence $\lambda \le \lambda^*(\Omega)$ (`barta_fundamentalTone_ge_eigenvalue`).
* **Faber–Krahn-to-Pleijel Disjoint Nodal Volume Bound**: if $\Omega_1, \dots, \Omega_m$ are
  distinct nodal domains on a finite-volume Riemannian manifold $(M, g)$ satisfying
  $\lambda^*(\Omega_i) \le \lambda$ and Faber–Krahn
  $c_{\mathrm{FK}} \le \lambda^*(\Omega_i)^{n/2} \mathrm{vol}(\Omega_i)$, then
  $m \cdot c_{\mathrm{FK}} \le \lambda^{n/2} \mathrm{vol}(M)$
  (`disjoint_nodalDomains_faberKrahn_count_bound`).

## Main declarations

* `Papers.arxiv_2303_11605.nodalSetOn`, `Papers.arxiv_2303_11605.nodalComplementOn`,
  `Papers.arxiv_2303_11605.nodalDomainAt`, `Papers.arxiv_2303_11605.IsNodalDomainOn`
* `Papers.arxiv_2303_11605.isNodalDomainOn_isOpen`,
  `Papers.arxiv_2303_11605.isNodalDomainOn_eq_or_disjoint`,
  `Papers.arxiv_2303_11605.nodalDomain_strict_sign`,
  `Papers.arxiv_2303_11605.isNodalDomainOn_smul`
* `Papers.arxiv_2303_11605.radical_eigenfunction_nodalDomain_neg`,
  `Papers.arxiv_2303_11605.dirichlet_1D_nodalDomain_unique`
* `Papers.arxiv_2303_11605.ClaimedConstantSignUniqueEigenvalue`,
  `Papers.arxiv_2303_11605.not_claimedConstantSignUniqueEigenvalue`
* `Papers.arxiv_2303_11605.ClaimedNodalFundamentalToneEq`,
  `Papers.arxiv_2303_11605.not_claimedNodalFundamentalToneEq`
* `Papers.arxiv_2303_11605.picone_rayleigh_lower_bound`,
  `Papers.arxiv_2303_11605.barta_fundamentalTone_ge_eigenvalue`
* `Papers.arxiv_2303_11605.disjoint_nodalDomains_faberKrahn_count_bound`
-/

public section

noncomputable section

namespace Papers.arxiv_2303_11605

open Bundle FiberBundle Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti
open TauCeti.Manifold
open scoped ContDiff Laplacian Manifold Topology

local instance instModelSpaceContinuousRiemannianBundleNod
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    IsContinuousRiemannianBundle F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ, F)) (n := 1)

/-! ### 1. Definition 6: Nodal Set, Nodal Complement, and Nodal Domains (`main.tex:827–829`) -/

/-- **Nodal set** $\{x \in D \mid f(x) = 0\}$ of $f : X \to \mathbb{R}$ inside $D \subseteq X$
(`main.tex:827`). -/
def nodalSetOn {X : Type*} (D : Set X) (f : X → ℝ) : Set X :=
  {x ∈ D | f x = 0}

/-- Unfolding characterization of `nodalSetOn`. -/
theorem mem_nodalSetOn_iff {X : Type*} {D : Set X} {f : X → ℝ} {x : X} :
    x ∈ nodalSetOn D f ↔ x ∈ D ∧ f x = 0 := by rfl

/-- **Nodal complement** $\{x \in D \mid f(x) \ne 0\} = D \setminus f^{-1}(0)$ (`main.tex:828`). -/
def nodalComplementOn {X : Type*} (D : Set X) (f : X → ℝ) : Set X :=
  {x ∈ D | f x ≠ 0}

/-- Unfolding characterization of `nodalComplementOn`. -/
theorem mem_nodalComplementOn_iff {X : Type*} {D : Set X} {f : X → ℝ} {x : X} :
    x ∈ nodalComplementOn D f ↔ x ∈ D ∧ f x ≠ 0 := by rfl

/-- Nonzero scalar multiplication leaves `nodalComplementOn` unchanged. -/
theorem nodalComplementOn_smul {X : Type*} (D : Set X) {c : ℝ} (hc : c ≠ 0) (f : X → ℝ) :
    nodalComplementOn D (c • f) = nodalComplementOn D f := by
  ext x
  simp [mem_nodalComplementOn_iff, Pi.smul_apply, smul_eq_mul, hc]

section NodalTopology

variable {X : Type*} [TopologicalSpace X]

/-- The nodal set of a continuous function on a closed domain $D$ is closed. -/
theorem nodalSetOn_isClosed {D : Set X} (hD : IsClosed D) {f : X → ℝ} (hf : Continuous f) :
    IsClosed (nodalSetOn D f) :=
  hD.inter (isClosed_eq hf continuous_const)

/-- The nodal complement of a continuous function on an open domain $D$ is open. -/
theorem nodalComplementOn_isOpen {D : Set X} (hD : IsOpen D) {f : X → ℝ} (hf : Continuous f) :
    IsOpen (nodalComplementOn D f) :=
  hD.inter (isOpen_ne_fun hf continuous_const)

/-- **Nodal domain at $x$** (`main.tex:828`): the connected component of $x$ inside the nodal
complement $\{y \in D \mid f(y) \ne 0\}$. -/
def nodalDomainAt (D : Set X) (f : X → ℝ) (x : X) : Set X :=
  connectedComponentIn (nodalComplementOn D f) x

/-- Unfolding identity for `nodalDomainAt`. -/
theorem nodalDomainAt_def (D : Set X) (f : X → ℝ) (x : X) :
    nodalDomainAt D f x = connectedComponentIn (nodalComplementOn D f) x := by rfl

/-- **Definition 6 (`main.tex:827–829`)**: a subset $U \subseteq X$ is a **nodal domain** of $f$ on
$D$ if $U$ is the connected component in $\{y \in D \mid f(y) \ne 0\}$ of some point $x \in D$ with
$f(x) \ne 0$. -/
def IsNodalDomainOn (D : Set X) (f : X → ℝ) (U : Set X) : Prop :=
  ∃ x ∈ nodalComplementOn D f, U = nodalDomainAt D f x

/-- Unfolding characterization of `IsNodalDomainOn`. -/
theorem isNodalDomainOn_iff {D : Set X} {f : X → ℝ} {U : Set X} :
    IsNodalDomainOn D f U ↔ ∃ x ∈ nodalComplementOn D f, U = nodalDomainAt D f x := by rfl

/-- Every nodal domain is nonempty, preconnected, and contained in the nodal complement. -/
theorem isNodalDomainOn_properties {D : Set X} {f : X → ℝ} {U : Set X}
    (hU : IsNodalDomainOn D f U) :
    U.Nonempty ∧ IsPreconnected U ∧ U ⊆ nodalComplementOn D f := by
  rcases isNodalDomainOn_iff.mp hU with ⟨x, hx, rfl⟩
  rw [nodalDomainAt_def]
  exact ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn,
    connectedComponentIn_subset _ x⟩

/-- On a locally connected space (including $\mathbb{R}$ and every manifold), every nodal domain of
a continuous function on an open set $D$ is open. -/
theorem isNodalDomainOn_isOpen [LocallyConnectedSpace X] {D : Set X} (hD : IsOpen D) {f : X → ℝ}
    (hf : Continuous f) {U : Set X} (hU : IsNodalDomainOn D f U) :
    IsOpen U := by
  rcases isNodalDomainOn_iff.mp hU with ⟨x, _, rfl⟩
  rw [nodalDomainAt_def]
  exact (nodalComplementOn_isOpen hD hf).connectedComponentIn

/-- **Partition property of nodal domains**: any two nodal domains $U_1, U_2$ of $f$ on $D$ are
either equal or disjoint. -/
theorem isNodalDomainOn_eq_or_disjoint {D : Set X} {f : X → ℝ} {U₁ U₂ : Set X}
    (h₁ : IsNodalDomainOn D f U₁) (h₂ : IsNodalDomainOn D f U₂) :
    U₁ = U₂ ∨ Disjoint U₁ U₂ := by
  by_cases hdisj : Disjoint U₁ U₂
  · exact Or.inr hdisj
  · left
    rw [Set.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨z, hz₁, hz₂⟩
    rcases isNodalDomainOn_iff.mp h₁ with ⟨x₁, _, rfl⟩
    rcases isNodalDomainOn_iff.mp h₂ with ⟨x₂, _, rfl⟩
    rw [nodalDomainAt_def] at hz₁ hz₂ ⊢
    rw [nodalDomainAt_def]
    exact (connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm

/-- **Strict constant sign on every nodal domain**: if $f$ is continuous and $U$ is a nodal domain
of $f$ on $D$, then either $f > 0$ throughout $U$ or $f < 0$ throughout $U$. -/
theorem nodalDomain_strict_sign {D : Set X} {f : X → ℝ} (hf : Continuous f) {U : Set X}
    (hU : IsNodalDomainOn D f U) :
    (∀ x ∈ U, 0 < f x) ∨ (∀ x ∈ U, f x < 0) := by
  rcases isNodalDomainOn_properties hU with ⟨_, hpre, hsub⟩
  exact constant_sign_on_preconnected_of_ne_zero hpre hf fun x hx ↦
    (mem_nodalComplementOn_iff.mp (hsub hx)).2

/-- **Nonzero-scalar invariance of nodal domains**: for every $c \ne 0$, $c \cdot f$ has the exact
same nodal domains on $D$ as $f$. -/
theorem isNodalDomainOn_smul (D : Set X) {c : ℝ} (hc : c ≠ 0) (f : X → ℝ) (U : Set X) :
    IsNodalDomainOn D (c • f) U ↔ IsNodalDomainOn D f U := by
  simp only [isNodalDomainOn_iff, nodalDomainAt_def, nodalComplementOn_smul D hc f]

/-- If $D$ is nonempty, preconnected, and $f$ never vanishes on $D$, then $D$ itself is the unique
nodal domain of $f$ on $D$. -/
theorem isNodalDomainOn_iff_eq_of_ne_zero {D : Set X} (hD_ne : D.Nonempty)
    (hD_pre : IsPreconnected D) {f : X → ℝ} (hne : ∀ x ∈ D, f x ≠ 0) (U : Set X) :
    IsNodalDomainOn D f U ↔ U = D := by
  have hcomp_eq : nodalComplementOn D f = D := by
    ext x
    simp only [mem_nodalComplementOn_iff, and_iff_left_iff_imp]
    exact hne x
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [nodalDomainAt_def, hcomp_eq]
    rw [hcomp_eq] at hx
    exact Subset.antisymm (connectedComponentIn_subset D x)
      (hD_pre.subset_connectedComponentIn hx Subset.rfl)
  · intro hUD
    subst hUD
    rcases hD_ne with ⟨x₀, hx₀⟩
    have hx₀_mem : x₀ ∈ nodalComplementOn U f := by rwa [hcomp_eq]
    refine ⟨x₀, hx₀_mem, ?_⟩
    rw [nodalDomainAt_def, hcomp_eq]
    exact Subset.antisymm (hD_pre.subset_connectedComponentIn hx₀ Subset.rfl)
      (connectedComponentIn_subset U x₀)

end NodalTopology

/-! ### 2. 2-Radical Nodal Rigidity and Refutations of Corollary 7.1, Lemma 8, and Theorem 9 -/

section RadicalNodalAudit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- **Universal negative sign on nodal domains of positive 2-radical eigenfunctions**: for any
2-radical eigenpair $(\mu, \varphi)$ on $\Omega \subseteq M$ with $\mu > 0$, every nodal domain $U$
of $\varphi$ inside $\Omega$ satisfies $\varphi(x) < 0$ for all $x \in U$ (zero positive nodal
domains ever occur!). -/
theorem radical_eigenfunction_nodalDomain_neg {Ω U : Set M} {𝒜 : Set (M → ℝ)} {μ : ℝ}
    (hμ : 0 < μ) {φ : M → ℝ} (hpair : IsRadicalEigenpairOn I Ω 𝒜 μ φ)
    (hU : IsNodalDomainOn Ω φ U) :
    ∀ x ∈ U, φ x < 0 := by
  rcases (isRadicalEigenpairOn_iff I).mp hpair with ⟨_, _, _, _, heq⟩
  rcases isNodalDomainOn_properties hU with ⟨_, _, hsub⟩
  intro x hx
  rcases mem_nodalComplementOn_iff.mp (hsub hx) with ⟨hxΩ, hx_ne⟩
  exact lt_of_le_of_ne (eigenfunction_nonpos_of_pos I hμ (heq x hxΩ)) hx_ne

/-- Literal **Corollary 7.1** constant-sign ground-state uniqueness claim (`main.tex:852–854`):
any two nonvanishing (constant-sign) 2-radical eigenfunctions on $(\Omega, \mathcal{A})$ have the
same eigenvalue $\mu_1 = \mu_2$. -/
def ClaimedConstantSignUniqueEigenvalue (Ω : Set M) (𝒜 : Set (M → ℝ)) : Prop :=
  ∀ (μ₁ μ₂ : ℝ) (φ₁ φ₂ : M → ℝ),
    IsRadicalEigenpairOn I Ω 𝒜 μ₁ φ₁ →
    IsRadicalEigenpairOn I Ω 𝒜 μ₂ φ₂ →
    (∀ x ∈ Ω, φ₁ x ≠ 0) →
    (∀ x ∈ Ω, φ₂ x ≠ 0) →
    μ₁ = μ₂

/-- **Refutation of `ClaimedConstantSignUniqueEigenvalue` (`main.tex:852–854`)** on any positive
cone admitting a nowhere-vanishing eigenfunction with $\mu_0 > 0$: rescaling by $4$ preserves strict
negativity while halving the eigenvalue. -/
theorem not_claimedConstantSignUniqueEigenvalue_of_exists {Ω : Set M} {𝒜 : Set (M → ℝ)}
    (hcone : IsPositiveCone 𝒜) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {φ₀ : M → ℝ}
    (hpair : IsRadicalEigenpairOn I Ω 𝒜 μ₀ φ₀) (hnz : ∀ x ∈ Ω, φ₀ x ≠ 0) :
    ¬ ClaimedConstantSignUniqueEigenvalue I Ω 𝒜 := by
  intro huniq
  have hpair4 := isRadicalEigenpairOn_smul I hcone (by norm_num : (0 : ℝ) < 4) hpair
  have hnz4 : ∀ x ∈ Ω, ((4 : ℝ) • φ₀) x ≠ 0 :=
    fun x hx ↦ mul_ne_zero (by norm_num) (hnz x hx)
  have heq := huniq μ₀ (μ₀ / Real.sqrt 4) φ₀ ((4 : ℝ) • φ₀) hpair hpair4 hnz hnz4
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hs4] at heq
  linarith

end RadicalNodalAudit

/-- **Unconditional disproof of Corollary 7.1 (`main.tex:852–854`)** on $(0, 1) \subseteq
\mathbb{R}$ under the genuine 1D Dirichlet boundary-condition cone `dirichletCone1D 0 1`
($\varphi(0) = \varphi(1) = 0$) via `dirichletRadicalWitness 0 1`. -/
theorem not_claimedConstantSignUniqueEigenvalue :
    ¬ ClaimedConstantSignUniqueEigenvalue 𝓘(ℝ, ℝ) (Set.Ioo (0 : ℝ) 1) (dirichletCone1D 0 1) :=
  not_claimedConstantSignUniqueEigenvalue_of_exists 𝓘(ℝ, ℝ) (isPositiveCone_dirichletCone1D 0 1)
    (mul_pos two_pos dirichletHalfPeriod_pos)
    isRadicalEigenpairOn_dirichletRadicalWitness_unit
    (fun _ hx ↦ dirichletRadicalWitness_unit_ne_zero hx)

/-- **1D Dirichlet nodal rigidity (`main.tex:844–850` contrasted)**: for every 1D Dirichlet
2-radical eigenpair $(\mu, \varphi)$ on $[a, b]$ ($a < b$), the open interval $(a, b)$ itself is
the **unique** nodal domain of $\varphi$ in $(a, b)$ (higher nodal counts $\ge 2$ never occur!). -/
theorem dirichlet_1D_nodalDomain_unique {a b μ : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hpair : IsDirichletRadicalEigenpair1D a b μ φ) (U : Set ℝ) :
    IsNodalDomainOn (Set.Ioo a b) φ U ↔ U = Set.Ioo a b := by
  have hneg := dirichlet_radical_eigenfunction_strict_neg_1D hab hpair
  exact isNodalDomainOn_iff_eq_of_ne_zero (Set.nonempty_Ioo.mpr hab) isPreconnected_Ioo
    (fun x hx ↦ ne_of_lt (hneg x hx)) U

section Lemma8Audit

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] [IsManifold I 2 M] [SigmaCompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Literal **Lemma 8** claim (`main.tex:876–881`): for every 2-radical eigenpair $(\mu, \varphi)$
on $(D, \mathcal{A})$ and every nodal domain $\Omega$ of $\varphi$ in $D$,
$\mu = \lambda^*(\Omega)$. -/
def ClaimedNodalFundamentalToneEq (D : Set M) (𝒜 : Set (M → ℝ)) : Prop :=
  ∀ (μ : ℝ) (φ : M → ℝ) (Ω : Set M),
    IsRadicalEigenpairOn I D 𝒜 μ φ →
    IsNodalDomainOn D φ Ω →
    μ = fundamentalTone I Ω

/-- **Scaling refutation of Lemma 8 (`main.tex:876–881`)**: on *any* $(D, \mathcal{A})$ where
$\mathcal{A}$ is a positive cone admitting a positive 2-radical eigenpair $(\mu_0, \varphi_0)$,
`ClaimedNodalFundamentalToneEq` is false because $4\varphi_0$ has the **exact same nodal domain**
$\Omega$ (hence identical $\lambda^*(\Omega)$) while its eigenvalue is $\mu_0 / 2 \ne \mu_0$! -/
theorem not_claimedNodalFundamentalToneEq_of_exists_pos {D : Set M} {𝒜 : Set (M → ℝ)}
    (hcone : IsPositiveCone 𝒜) {μ₀ : ℝ} (hμ₀ : 0 < μ₀) {φ₀ : M → ℝ}
    (hpair : IsRadicalEigenpairOn I D 𝒜 μ₀ φ₀) :
    ¬ ClaimedNodalFundamentalToneEq I D 𝒜 := by
  intro hlem8
  rcases (isRadicalEigenpairOn_iff I).mp hpair with ⟨_, _, _, ⟨x₀, hx₀D, hx₀_ne⟩, _⟩
  let Ω : Set M := nodalDomainAt D φ₀ x₀
  have hnod : IsNodalDomainOn D φ₀ Ω := ⟨x₀, ⟨hx₀D, hx₀_ne⟩, rfl⟩
  have hnod4 : IsNodalDomainOn D ((4 : ℝ) • φ₀) Ω :=
    (isNodalDomainOn_smul D (by norm_num : (4 : ℝ) ≠ 0) φ₀ Ω).mpr hnod
  have hpair4 := isRadicalEigenpairOn_smul I hcone (by norm_num : (0 : ℝ) < 4) hpair
  have h1 : μ₀ = fundamentalTone I Ω := hlem8 μ₀ φ₀ Ω hpair hnod
  have h2 : μ₀ / Real.sqrt 4 = fundamentalTone I Ω :=
    hlem8 (μ₀ / Real.sqrt 4) ((4 : ℝ) • φ₀) Ω hpair4 hnod4
  have hs4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hs4, ← h1] at h2
  linarith

end Lemma8Audit

/-- **Unconditional disproof of Lemma 8 (`main.tex:876–881`)** on $(0, 1) \subseteq \mathbb{R}$
under the genuine 1D Dirichlet boundary-condition cone `dirichletCone1D 0 1`
($\varphi(0) = \varphi(1) = 0$) via `dirichletRadicalWitness 0 1`. -/
theorem not_claimedNodalFundamentalToneEq :
    ¬ ClaimedNodalFundamentalToneEq 𝓘(ℝ, ℝ) (Set.Ioo (0 : ℝ) 1) (dirichletCone1D 0 1) :=
  not_claimedNodalFundamentalToneEq_of_exists_pos 𝓘(ℝ, ℝ) (isPositiveCone_dirichletCone1D 0 1)
    (mul_pos two_pos dirichletHalfPeriod_pos)
    isRadicalEigenpairOn_dirichletRadicalWitness_unit

/-- **Exponent discrepancy in Theorem 9 (`main.tex:954, 996–1002`)**: for the 2-radical
spectral parameter $\mu = \mathrm{radicalSpectralParam}(\lambda) = \sqrt{|\lambda|}$, whenever
$|\lambda| > 1$ and $n \ge 1$, $\mu^{n/2}$ is strictly smaller than $|\lambda|^{n/2} = \mu^n$,
so equating $|\lambda|^{n/2}$ with $(\sqrt{|\lambda|})^{n/2}$ fails for every $n \ge 1$. -/
theorem radicalSpectralParam_rpow_half_lt {lam : ℝ} {n : ℕ} (hlam : 1 < |lam|) (hn : 0 < n) :
    (radicalSpectralParam lam) ^ ((n : ℝ) / 2) < |lam| ^ ((n : ℝ) / 2) := by
  rw [radicalSpectralParam_def]
  have hsqrt_gt_one : 1 < Real.sqrt |lam| := by
    simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hlam
  have habs_eq : |lam| = (Real.sqrt |lam|) ^ (2 : ℝ) := by
    rw [Real.rpow_two, Real.sq_sqrt (abs_nonneg lam)]
  have hrhs : |lam| ^ ((n : ℝ) / 2) = (Real.sqrt |lam|) ^ (n : ℝ) :=
    calc |lam| ^ ((n : ℝ) / 2)
        = ((Real.sqrt |lam|) ^ (2 : ℝ)) ^ ((n : ℝ) / 2) :=
          congrArg (fun x : ℝ ↦ x ^ ((n : ℝ) / 2)) habs_eq
      _ = (Real.sqrt |lam|) ^ ((2 : ℝ) * ((n : ℝ) / 2)) :=
          (Real.rpow_mul (Real.sqrt_nonneg |lam|) (2 : ℝ) ((n : ℝ) / 2)).symm
      _ = (Real.sqrt |lam|) ^ (n : ℝ) := by congr 1; ring
  rw [hrhs]
  exact Real.rpow_lt_rpow_of_exponent_lt hsqrt_gt_one (half_lt_self (Nat.cast_pos.mpr hn))

/-! ### 3. Genuine Riemannian Counterparts: Picone–Barta Bound & Pleijel Volume Summation -/

section PiconeAndPleijel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Picone's Inequality and Rayleigh Lower Bound on Riemannian Manifolds**: if $u \in C^2(M)$ has
no zeros on an open set $\Omega \subseteq M$ and satisfies the classical Laplace–Beltrami equation
$-\Delta_g u(x) = \lambda\,u(x)$ on $\Omega$, then **every** admissible test function
$f \in C_c^1(\Omega)$ satisfies $\lambda \le R(f)$! -/
theorem picone_rayleigh_lower_bound [I.Boundaryless]
    [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Ω : Set M} (hΩ : IsOpen Ω) {lam : ℝ} {u f : M → ℝ}
    (hu : ContMDiff I 𝓘(ℝ) 2 u) (hu_nz : ∀ x ∈ Ω, u x ≠ 0)
    (heig : ∀ x ∈ Ω, -TauCeti.Manifold.laplaceBeltrami I u x = lam * u x)
    (hf : AdmissibleTestFn I Ω f) :
    lam ≤ rayleighQuotient I f := by
  rcases (admissibleTestFn_iff I).mp hf with ⟨hf_c1, hfc, hsupp, hl2_pos⟩
  let μ := TauCeti.riemannianVolume I M
  have hu_c1 : ContMDiff I 𝓘(ℝ) 1 u := hu.of_le (by norm_num)
  let q : M → ℝ := fun x ↦ f x ^ 2 / u x
  -- Smoothness `q ∈ C¹(M)`: on `Ω` use `f² * u⁻¹`; outside `tsupport f` use `q =ᶠ 0`.
  have hq_c1 : ContMDiff I 𝓘(ℝ) 1 q := by
    intro x₀
    by_cases hx₀ : x₀ ∈ Ω
    · have hinv : ContDiffAt ℝ (1 : ℕ) Inv.inv (u x₀) := contDiffAt_inv ℝ (hu_nz x₀ hx₀)
      have hinv_md : ContMDiffAt I 𝓘(ℝ) 1 (fun y : M ↦ (u y)⁻¹) x₀ :=
        hinv.contMDiffAt.comp x₀ (hu_c1.contMDiffAt (x := x₀))
      have hmul : ContMDiffAt I 𝓘(ℝ) 1 (fun y : M ↦ (f y * f y) * (u y)⁻¹) x₀ :=
        ((hf_c1.mul hf_c1).contMDiffAt (x := x₀)).mul hinv_md
      have heq_fn : (fun y : M ↦ (f y * f y) * (u y)⁻¹) = q := by
        ext y
        simp [q, sq, div_eq_mul_inv]
      rwa [heq_fn] at hmul
    · have hx₀_not : x₀ ∉ tsupport f := fun hmem ↦ hx₀ (hsupp hmem)
      have hev0 : f =ᶠ[𝓝 x₀] 0 := notMem_tsupport_iff_eventuallyEq.mp hx₀_not
      have hq_ev0 : q =ᶠ[𝓝 x₀] fun _ : M ↦ (0 : ℝ) := by
        filter_upwards [hev0] with y hy
        change f y = 0 at hy
        simp [q, hy]
      exact contMDiffAt_const.congr_of_eventuallyEq hq_ev0
  have hqc : HasCompactSupport q := by
    refine hfc.of_isClosed_subset (isClosed_tsupport q) ?_
    refine closure_minimal ?_ (isClosed_tsupport f)
    intro x hx
    rw [Function.mem_support] at hx
    refine subset_tsupport f ?_
    rw [Function.mem_support]
    intro hfx0
    apply hx
    simp [q, hfx0]
  -- Pointwise Picone inequality: `⟪∇(f²/u), ∇u⟫ ≤ ‖∇f‖²` everywhere on `M`.
  have hpicone (x : M) :
      inner ℝ (TauCeti.Manifold.mgradient I q x) (TauCeti.Manifold.mgradient I u x) ≤
        ‖TauCeti.Manifold.mgradient I f x‖ ^ 2 := by
    by_cases hx : x ∈ Ω
    · have hev_prod : q * u =ᶠ[𝓝 x] f * f := by
        filter_upwards [hΩ.mem_nhds hx] with y hy
        simp [Pi.mul_apply, q, sq, div_mul_cancel₀ _ (hu_nz y hy)]
      have hmgrad_prod : TauCeti.Manifold.mgradient I (q * u) x =
          TauCeti.Manifold.mgradient I (f * f) x := by
        rw [TauCeti.Manifold.mgradient_def, TauCeti.Manifold.mgradient_def, hev_prod.mvfderiv_eq]
      have hmul_qu := congr_fun
        (TauCeti.Manifold.mgradient_mul (hq_c1.mdifferentiable one_ne_zero)
          (hu_c1.mdifferentiable one_ne_zero)) x
      have hmul_ff := congr_fun
        (TauCeti.Manifold.mgradient_mul (hf_c1.mdifferentiable one_ne_zero)
          (hf_c1.mdifferentiable one_ne_zero)) x
      rw [hmgrad_prod, hmul_ff] at hmul_qu
      -- Take inner product of `q(x) ∇u + u(x) ∇q = 2 f(x) ∇f` with `∇u`.
      have hin := congrArg (fun w ↦ inner ℝ w (TauCeti.Manifold.mgradient I u x)) hmul_qu
      simp only [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hin
      set gf := TauCeti.Manifold.mgradient I f x
      set gu := TauCeti.Manifold.mgradient I u x
      set gq := TauCeti.Manifold.mgradient I q x
      have hux_ne : u x ≠ 0 := hu_nz x hx
      have hq_def : q x = (f x / u x) ^ 2 * u x := by
        dsimp [q]
        field_simp [hux_ne]
      have hin_div : inner ℝ gq gu =
          2 * (f x / u x) * inner ℝ gf gu - (f x / u x) ^ 2 * ‖gu‖ ^ 2 := by
        have hlin : u x * inner ℝ gq gu =
            u x * (2 * (f x / u x) * inner ℝ gf gu - (f x / u x) ^ 2 * ‖gu‖ ^ 2) := by
          have hfu : u x * (f x / u x) = f x := mul_div_cancel₀ (f x) hux_ne
          have hin' := hin
          rw [← hfu, hq_def] at hin'
          linarith
        exact mul_left_cancel₀ hux_ne hlin
      have hnorm_nonneg : 0 ≤ ‖gf - (f x / u x) • gu‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        at hnorm_nonneg
      linarith
    · have hx_not : x ∉ tsupport f := fun hmem ↦ hx (hsupp hmem)
      have hev0 : f =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx_not
      have hq_ev0 : q =ᶠ[𝓝 x] fun _ : M ↦ (0 : ℝ) := by
        filter_upwards [hev0] with y hy
        change f y = 0 at hy
        simp [q, hy]
      have hmgrad0 : TauCeti.Manifold.mgradient I q x = 0 := by
        rw [TauCeti.Manifold.mgradient_eq_zero_iff, hq_ev0.mvfderiv_eq, mvfderiv_const]
      rw [hmgrad0, inner_zero_left]
      exact sq_nonneg _
  have hgreen := TauCeti.Manifold.integral_mul_laplaceBeltrami hq_c1 hqc hu
  have hint_in : Integrable
      (fun x : M ↦ inner ℝ (TauCeti.Manifold.mgradient I q x) (TauCeti.Manifold.mgradient I u x))
      μ := by
    have hc_in : Continuous (fun x : M ↦
        inner ℝ (TauCeti.Manifold.mgradient I q x) (TauCeti.Manifold.mgradient I u x)) :=
      TauCeti.Manifold.continuous_inner_mgradient hq_c1 hu_c1
    exact hc_in.integrable_of_hasCompactSupport (hqc.inner_mgradient _)
  have hint_gf : Integrable (fun x : M ↦ ‖TauCeti.Manifold.mgradient I f x‖ ^ 2) μ := by
    have hc_gf : Continuous (fun x : M ↦ ‖TauCeti.Manifold.mgradient I f x‖ ^ 2) :=
      TauCeti.Manifold.continuous_norm_sq_mgradient hf_c1
    have hcs_gf : HasCompactSupport (fun x : M ↦ ‖TauCeti.Manifold.mgradient I f x‖ ^ 2) := by
      have heq_in : (fun x : M ↦ ‖TauCeti.Manifold.mgradient I f x‖ ^ 2) =
          fun x : M ↦ inner ℝ (TauCeti.Manifold.mgradient I f x)
            (TauCeti.Manifold.mgradient I f x) := by
        ext x; exact (real_inner_self_eq_norm_sq _).symm
      rw [heq_in]
      exact hfc.inner_mgradient _
    exact hc_gf.integrable_of_hasCompactSupport hcs_gf
  have hint_le : ∫ x, inner ℝ (TauCeti.Manifold.mgradient I q x)
      (TauCeti.Manifold.mgradient I u x) ∂μ ≤ dirichletEnergy I f := by
    rw [dirichletEnergy_eq_integral_norm_sq]
    exact integral_mono hint_in hint_gf hpicone
  have hlhs_eq : -∫ x, q x * TauCeti.Manifold.laplaceBeltrami I u x ∂μ =
      lam * l2EnergySq μ f := by
    rw [← integral_neg, l2EnergySq_def, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    by_cases hx : x ∈ Ω
    · have hulap : TauCeti.Manifold.laplaceBeltrami I u x = -(lam * u x) := by
        linarith [heig x hx]
      dsimp [q]
      rw [hulap]
      field_simp [hu_nz x hx]
    · have hfx0 : f x = 0 := by
        by_contra hne0
        exact hx (hsupp (subset_tsupport f (Function.mem_support.mpr hne0)))
      simp [q, hfx0]
  have hbound : lam * l2EnergySq μ f ≤ dirichletEnergy I f := by
    linarith
  rw [rayleighQuotient_def, le_div_iff₀ hl2_pos]
  exact hbound

/-- **Barta's Nodal Fundamental-Tone Theorem on Riemannian Manifolds** (genuine classical half of
Lemma 8, `main.tex:876–914`): if $u \in C^2(M)$ has no zeros on an open set $\Omega \subseteq M$
admitting an admissible test function and solves $-\Delta_g u = \lambda u$ on $\Omega$, then
$\lambda \le \lambda^*(\Omega)$. -/
theorem barta_fundamentalTone_ge_eigenvalue [I.Boundaryless]
    [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {Ω : Set M} (hΩ : IsOpen Ω) (hne : ∃ f : M → ℝ, AdmissibleTestFn I Ω f)
    {lam : ℝ} {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) 2 u) (hu_nz : ∀ x ∈ Ω, u x ≠ 0)
    (heig : ∀ x ∈ Ω, -TauCeti.Manifold.laplaceBeltrami I u x = lam * u x) :
    lam ≤ fundamentalTone I Ω := by
  rw [fundamentalTone_def]
  rcases hne with ⟨f₀, hf₀⟩
  refine le_csInf ⟨rayleighQuotient I f₀, f₀, hf₀, rfl⟩ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact picone_rayleigh_lower_bound I hΩ hu hu_nz heig hf

/-- **Faber–Krahn-to-Pleijel Disjoint Nodal Domain Volume Bound** (genuine geometric summation core
of Theorem 9, `main.tex:962–985`, with the corrected classical exponent $\lambda^{n/2}$): if
$\Omega_0, \dots, \Omega_{m-1}$ are $m$ distinct nodal domains of a continuous function $u$ on an
open set $D \subseteq M$ of a finite-volume Riemannian manifold $(M, g)$ such that each $\Omega_i$
satisfies $\lambda^*(\Omega_i) \le \lambda$ ($\lambda \ge 0$) and the $n$-dimensional Faber–Krahn
inequality $c_{\mathrm{FK}} \le \lambda^*(\Omega_i)^{n/2} \mathrm{vol}(\Omega_i)$, then
$$
  (m : \mathbb{R}) \cdot c_{\mathrm{FK}} \le \lambda^{n/2} \cdot \mathrm{vol}(M).
$$ -/
theorem disjoint_nodalDomains_faberKrahn_count_bound [LocallyConnectedSpace M]
    [IsManifold I 1 M] [SigmaCompactSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsFiniteMeasure (TauCeti.riemannianVolume I M)]
    {D : Set M} (hD : IsOpen D) {u : M → ℝ} (hu : Continuous u)
    {m n : ℕ} {Ω : Fin m → Set M} (hinj : Function.Injective Ω)
    (hnod : ∀ i : Fin m, IsNodalDomainOn D u (Ω i))
    {lam c_FK : ℝ} (hlam : 0 ≤ lam)
    (hbarta : ∀ i : Fin m, fundamentalTone I (Ω i) ≤ lam)
    (hFK : ∀ i : Fin m,
      c_FK ≤ fundamentalTone I (Ω i) ^ ((n : ℝ) / 2) *
        (TauCeti.riemannianVolume I M).real (Ω i)) :
    (m : ℝ) * c_FK ≤ lam ^ ((n : ℝ) / 2) * (TauCeti.riemannianVolume I M).real Set.univ := by
  let μ := TauCeti.riemannianVolume I M
  have hopen (i : Fin m) : IsOpen (Ω i) := isNodalDomainOn_isOpen hD hu (hnod i)
  have hmeas (i : Fin m) : MeasurableSet (Ω i) := (hopen i).measurableSet
  have hdisj : Pairwise fun i j ↦ Disjoint (Ω i) (Ω j) := by
    intro i j hij
    rcases isNodalDomainOn_eq_or_disjoint (hnod i) (hnod j) with heq | hdj
    · exact absurd (hinj heq) hij
    · exact hdj
  have hterm (i : Fin m) : c_FK ≤ lam ^ ((n : ℝ) / 2) * μ.real (Ω i) := by
    have hft_nonneg : 0 ≤ fundamentalTone I (Ω i) := fundamentalTone_nonneg I (Ω i)
    have hrpow_le : fundamentalTone I (Ω i) ^ ((n : ℝ) / 2) ≤ lam ^ ((n : ℝ) / 2) :=
      Real.rpow_le_rpow hft_nonneg (hbarta i) (by positivity)
    have hvol_nonneg : 0 ≤ μ.real (Ω i) := ENNReal.toReal_nonneg
    exact (hFK i).trans (mul_le_mul_of_nonneg_right hrpow_le hvol_nonneg)
  have hsum_le : (m : ℝ) * c_FK ≤ lam ^ ((n : ℝ) / 2) * ∑ i : Fin m, μ.real (Ω i) := by
    have hconst : (m : ℝ) * c_FK = ∑ _ : Fin m, c_FK := by simp
    rw [hconst, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  have hvol_sum_le : ∑ i : Fin m, μ.real (Ω i) ≤ μ.real Set.univ := by
    have hunion : μ (⋃ i : Fin m, Ω i) = ∑ i : Fin m, μ (Ω i) := by
      rw [measure_iUnion hdisj hmeas, tsum_fintype]
    have hle_univ : μ (⋃ i : Fin m, Ω i) ≤ μ Set.univ := measure_mono (Set.subset_univ _)
    have hfin (i : Fin m) : μ (Ω i) ≠ ⊤ := measure_ne_top μ (Ω i)
    have hreal_union : μ.real (⋃ i : Fin m, Ω i) = ∑ i : Fin m, μ.real (Ω i) := by
      simp only [Measure.real, hunion]
      exact ENNReal.toReal_sum fun i _ ↦ hfin i
    rw [← hreal_union]
    exact ENNReal.toReal_mono (measure_ne_top μ Set.univ) hle_univ
  exact hsum_le.trans (mul_le_mul_of_nonneg_left hvol_sum_le (Real.rpow_nonneg hlam _))

end PiconeAndPleijel

/-- Concrete non-vacuity witness for `picone_rayleigh_lower_bound` and
`barta_fundamentalTone_ge_eigenvalue` on $(0, \pi) \subseteq \mathbb{R}$ using $u(x) = \sin x > 0$
with $-\Delta u = 1 \cdot u$, confirming $\lambda^*((0, \pi)) \ge 1$. -/
theorem exists_barta_fundamentalTone_witness :
    ∃ (Ω : Set ℝ) (u : ℝ → ℝ),
      IsOpen Ω ∧
      (∃ f : ℝ → ℝ, AdmissibleTestFn 𝓘(ℝ, ℝ) Ω f) ∧
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) 2 u ∧
      (∀ x ∈ Ω, u x ≠ 0) ∧
      (∀ x ∈ Ω, -TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, ℝ) u x = 1 * u x) ∧
      (1 : ℝ) ≤ fundamentalTone 𝓘(ℝ, ℝ) Ω := by
  let Ω : Set ℝ := Set.Ioo 0 Real.pi
  let u : ℝ → ℝ := Real.sin
  have hΩ : IsOpen Ω := isOpen_Ioo
  -- Construct an admissible bump inside `(0, π)` around `π / 2`.
  have hne : ∃ f : ℝ → ℝ, AdmissibleTestFn 𝓘(ℝ, ℝ) Ω f := by
    have _ : (TauCeti.riemannianVolume 𝓘(ℝ, ℝ) ℝ).IsOpenPosMeasure :=
      isOpenPosMeasure_riemannianVolume 𝓘(ℝ, ℝ)
    let b : ContDiffBump (Real.pi / 2) :=
      ⟨Real.pi / 8, Real.pi / 4, by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    let f : ℝ → ℝ := b
    have hf_cd1 : ContDiff ℝ 1 f := b.contDiff (n := (1 : ℕ))
    have hf_md1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) 1 f := contMDiff_iff_contDiff.mpr hf_cd1
    have hfc : HasCompactSupport f := b.hasCompactSupport
    have hsupp : tsupport f ⊆ Ω := by
      refine Subset.trans
        (closure_minimal ?_ (isClosed_closedBall (x := Real.pi / 2) (ε := Real.pi / 4))) ?_
      · intro y hy
        rw [Function.mem_support] at hy
        by_contra hnot
        rw [mem_closedBall, not_le] at hnot
        exact hy (b.zero_of_le_dist (le_of_lt hnot))
      · intro y hy
        rw [mem_closedBall, Real.dist_eq, abs_le] at hy
        exact ⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, Real.pi_pos]⟩
    have hl2 : 0 < l2EnergySq (TauCeti.riemannianVolume 𝓘(ℝ, ℝ) ℝ) f := by
      rw [l2EnergySq_def]
      have hsq_cont : Continuous (fun y : ℝ ↦ f y ^ 2) := hf_cd1.continuous.pow 2
      have hsq_cs : HasCompactSupport (fun y : ℝ ↦ f y ^ 2) := by
        have hm : (fun y : ℝ ↦ f y ^ 2) = f * f := by ext y; exact sq (f y)
        rw [hm]
        exact hfc.mul_right
      have hint : Integrable (fun y : ℝ ↦ f y ^ 2) (TauCeti.riemannianVolume 𝓘(ℝ, ℝ) ℝ) :=
        hsq_cont.integrable_of_hasCompactSupport hsq_cs
      rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint]
      have hne_s : (Function.support (fun y : ℝ ↦ f y ^ 2)).Nonempty := by
        refine ⟨Real.pi / 2, ?_⟩
        rw [Function.mem_support]
        apply pow_ne_zero 2
        have hone : f (Real.pi / 2) = 1 :=
          b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
        rw [hone]
        exact one_ne_zero
      exact pos_iff_ne_zero.mpr (hsq_cont.isOpen_support.measure_ne_zero _ hne_s)
    exact ⟨f, (admissibleTestFn_iff 𝓘(ℝ, ℝ)).mpr ⟨hf_md1, hfc, hsupp, hl2⟩⟩
  have hu_cd : ContDiff ℝ 2 u := Real.contDiff_sin
  have hu_md : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ) 2 u := contMDiff_iff_contDiff.mpr hu_cd
  have hu_nz : ∀ x ∈ Ω, u x ≠ 0 :=
    fun x hx ↦ ne_of_gt (Real.sin_pos_of_mem_Ioo hx)
  have heig : ∀ x ∈ Ω, -TauCeti.Manifold.laplaceBeltrami 𝓘(ℝ, ℝ) u x = 1 * u x := by
    intro x _
    rw [TauCeti.Manifold.laplaceBeltrami_eq_laplacian hu_cd x,
      InnerProductSpace.laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
    dsimp [u]
    rw [Real.deriv_sin, Real.deriv_cos]
    ring
  refine ⟨Ω, u, hΩ, hne, hu_md, hu_nz, heig, ?_⟩
  exact barta_fundamentalTone_ge_eigenvalue 𝓘(ℝ, ℝ) hΩ hne hu_md hu_nz heig

end Papers.arxiv_2303_11605
