module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravshan Ashurov, Yusuf Fayziev, Muattar
   Khudoykulova, "Forward and Inverse Problems for Subdiffusion Equation with Time-Dependent
   Coefficients", arXiv:2304.00998 (v1), https://arxiv.org/abs/2304.00998. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import PaperLib.Analysis.InnerProductSpace.SpectralScale
public import PaperLib.Analysis.SpecialFunctions.KilbasSaigo

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Spectral Fractional Power Scales, Problem Definitions, and Fourier-Mode Analysis

Formalizes the spectral operator setup, fractional power domains $D(A^\tau)$ and norms
$\|\cdot\|_\tau$ (Section 2), Definitions 1.1 and 1.3 of strong solutions to the forward and
inverse Riemann–Liouville subdiffusion problems with time-dependent coefficients, the Fourier-mode
projection onto the eigenbasis $\{v_k\}_{k \in \mathbb{N}}$, the exact Kilbas–Saigo Fourier-mode
solution formulas and Section 4 overdetermination identity, and the compiled-source statement
discrepancy in equation `(1.8)` (`\label{fk}`) for `arXiv:2304.00998v1`.

## Main declarations

- `Papers.«arxiv-2304.00998».IsDiscretePositiveSpectrum`: positivity, monotonicity, and divergence
  to $+\infty$ of the eigenvalues $\{\lambda_k\}_{k \in \mathbb{N}}$.
- `Papers.«arxiv-2304.00998».InFractionalDomain`,
  `Papers.«arxiv-2304.00998».fractionalDomainSubmodule`,
  `Papers.«arxiv-2304.00998».fractionalNormSq`, `Papers.«arxiv-2304.00998».fractionalNorm`,
  `Papers.«arxiv-2304.00998».fractionalPowApply`: fractional power spaces $D(A^\tau)$ and
  spectral operators $A^\tau$ from Section 2.
- `Papers.«arxiv-2304.00998».IsForwardSolution`: Definition 1.1 for the forward problem `(1.2)`.
- `Papers.«arxiv-2304.00998».IsInverseSolution`: Definition 1.3 for the inverse source problem
  `(1.2)`, `(1.6)`.
- `Papers.«arxiv-2304.00998».IsForwardSolution.mode_ode` and
  `Papers.«arxiv-2304.00998».IsForwardSolution.mode_init`: Fourier-mode projection onto each
  eigenfunction $v_k$.
- `Papers.«arxiv-2304.00998».modeKernelSolution`,
  `Papers.«arxiv-2304.00998».riemannLiouvilleDeriv_modeKernelSolution`,
  `Papers.«arxiv-2304.00998».tendsto_riemannLiouvilleIntegral_modeKernelSolution`,
  `Papers.«arxiv-2304.00998».inverseSourceCoeff`,
  `Papers.«arxiv-2304.00998».modeKernelSolution_at_T_eq_iff`: exact Kilbas–Saigo mode solution
  and Section 4 overdetermination formula.
- `Papers.«arxiv-2304.00998».erratum_eq_fk_third_param_ne`,
  `Papers.«arxiv-2304.00998».erratum_eq_fk_coeff_witness`, and
  `Papers.«arxiv-2304.00998».erratum_eq_fk_func_witness`: verification of the misprinted third
  parameter $\frac{\beta}{\alpha}$ vs. $1 + \frac{\beta - 1}{\alpha}$ in `(1.8)`.
-/

@[expose] public section

open Filter MeasureTheory PaperLib Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2304_00998

section SpectralSetup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Discrete positive non-decreasing spectrum $0 < \lambda_0 \le \lambda_1 \le \dots \to +\infty$
for an unbounded positive self-adjoint operator $A$ diagonalized by a countable orthonormal
eigenbasis $\{v_k\}_{k \in \mathbb{N}}$ (`main.tex`, Section 1). -/
def IsDiscretePositiveSpectrum (ev : ℕ → ℝ) : Prop :=
  (∀ k : ℕ, 0 < ev k) ∧ Monotone ev ∧ Tendsto ev atTop atTop

/-- Unfolding equivalence for `IsDiscretePositiveSpectrum`. -/
@[simp, grind =] theorem isDiscretePositiveSpectrum_iff {ev : ℕ → ℝ} :
    IsDiscretePositiveSpectrum ev ↔
      (∀ k : ℕ, 0 < ev k) ∧ Monotone ev ∧ Tendsto ev atTop atTop := Iff.rfl

/-- Membership
$h \in D(A^\tau) = \{h \in H : \sum_{k=0}^\infty \lambda_k^{2\tau} |h_k|^2 < \infty\}$
for $\tau \in \mathbb{R}$ (`main.tex`, Section 2). -/
def InFractionalDomain (v : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (τ : ℝ) (h : H) : Prop :=
  v.InSpectralSpace ev (2 * τ) h

/-- Unfolding equivalence for `InFractionalDomain`. -/
@[simp, grind =] theorem inFractionalDomain_iff (v : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ)
    (τ : ℝ) (h : H) :
    InFractionalDomain v ev τ h ↔ Summable fun k : ℕ ↦ (ev k) ^ (2 * τ) * (v.repr h k) ^ 2 :=
  v.inSpectralSpace_iff ev (2 * τ) h

/-- The linear subspace $D(A^\tau) \subseteq H$ when $\lambda_k \ge 0$ for all $k$. -/
def fractionalDomainSubmodule (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    (τ : ℝ) : Submodule ℝ H where
  carrier := {h | InFractionalDomain v ev τ h}
  zero_mem' := v.inSpectralSpace_zero ev (2 * τ)
  add_mem' hx hy := v.inSpectralSpace_add hev (2 * τ) hx hy
  smul_mem' c _ hx := v.inSpectralSpace_smul ev (2 * τ) c hx

/-- Squared fractional-power norm $\|h\|_\tau^2 = \sum_{k=0}^\infty \lambda_k^{2\tau} |h_k|^2$
(`main.tex`, Section 2). -/
noncomputable def fractionalNormSq (v : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (τ : ℝ) (h : H) : ℝ :=
  v.spectralNormSq ev (2 * τ) h

/-- Fractional-power norm $\|h\|_\tau = (\sum_{k=0}^\infty \lambda_k^{2\tau} |h_k|^2)^{1/2}$
(`main.tex`, Section 2). -/
noncomputable def fractionalNorm (v : HilbertBasis ℕ ℝ H) (ev : ℕ → ℝ) (τ : ℝ) (h : H) : ℝ :=
  v.spectralNorm ev (2 * τ) h

/-- Fractional power operator $A^\tau h = \sum_{k=0}^\infty \lambda_k^\tau h_k v_k$ for
$h \in D(A^\tau)$ (`main.tex`, Section 2). -/
noncomputable def fractionalPowApply (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : ∀ k, 0 ≤ ev k) (τ : ℝ) (h : H) (hh : InFractionalDomain v ev τ h) : H :=
  v.spectralPowApply hev τ h hh

/-- Norm identity $\|A^\tau h\| = \|h\|_\tau$ for $h \in D(A^\tau)$ (`main.tex`, Section 2). -/
theorem norm_fractionalPowApply_eq_fractionalNorm (v : HilbertBasis ℕ ℝ H)
    {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k) (τ : ℝ) (h : H) (hh : InFractionalDomain v ev τ h) :
    ‖fractionalPowApply v hev τ h hh‖ = fractionalNorm v ev τ h :=
  v.norm_spectralPowApply hev τ h hh

/-- Fourier coefficient of $A^\tau h$: $(A^\tau h, v_k) = \lambda_k^\tau (h, v_k)$. -/
@[simp] theorem inner_basis_fractionalPowApply (v : HilbertBasis ℕ ℝ H)
    {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k) (τ : ℝ) (h : H) (hh : InFractionalDomain v ev τ h) (k : ℕ) :
    ⟪v k, fractionalPowApply v hev τ h hh⟫_ℝ = (ev k) ^ τ * ⟪v k, h⟫_ℝ := by
  rw [← v.repr_apply_apply, ← v.repr_apply_apply]
  exact v.repr_spectralPowApply hev τ h hh k

/-- Symmetry relation $(A h, v_k) = \lambda_k (h, v_k)$ for $h \in D(A)$ (`main.tex`, eqs.
`(3.5)` and `(4.6)`). -/
theorem inner_basis_operatorApply (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : ∀ k, 0 ≤ ev k) (h : H) (hh : InFractionalDomain v ev 1 h) (k : ℕ) :
    ⟪v k, fractionalPowApply v hev 1 h hh⟫_ℝ = ev k * ⟪v k, h⟫_ℝ := by
  simp

/-- Scale inclusion $D(A^{\tau_2}) \subseteq D(A^{\tau_1})$ whenever $\tau_1 \le \tau_2$ and
$0 < \lambda_0 \le \lambda_k$. -/
theorem inFractionalDomain_of_le (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    (hev : IsDiscretePositiveSpectrum ev) {τ₁ τ₂ : ℝ} (hτ : τ₁ ≤ τ₂) {h : H}
    (hh : InFractionalDomain v ev τ₂ h) : InFractionalDomain v ev τ₁ h :=
  v.inSpectralSpace_of_le (hev.1 0) (fun k ↦ hev.2.1 (Nat.zero_le k)) (by linarith) hh

end SpectralSetup

/-! ### Solution Definitions and Fourier-Mode Projections -/

section ProblemDefinitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Strong solution to the forward problem (`main.tex`, Definition 1.1 and eq. `(1.2)`):
$u \in C((0, \infty); H)$ (formalized faithfully as `ContinuousOn u (Ioi 0)`; `main.tex:157`
writes "continuously differentiable" for $C((a, b); H)$ in prose while `main.tex:188, 414, 466`
treat $C((0, \infty); H)$ and $C([0, \infty); H)$ as continuous) with
$J^{\alpha - 1}_t u \in C([0, \infty); H)$, $\partial_t^\alpha u, A u \in C((0, \infty); H)$,
satisfying $\partial_t^\alpha u(t) + t^\beta A u(t) = t^\mu f$ on $(0, T]$ and
$\lim_{t \to 0^+} J^{\alpha - 1}_t u(t) = \varphi$. -/
structure IsForwardSolution (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    (α β μ T : ℝ) (φ f : H) (u : ℝ → H) : Prop where
  continuousOn_pos : ContinuousOn u (Ioi 0)
  rlIntegrable_pos : ∀ t > 0, RiemannLiouvilleIntegrable (1 - α) 0 u t
  continuousOn_rlIntegral :
    ContinuousOn (Function.update (riemannLiouvilleIntegral (1 - α) 0 u) 0 φ) (Ici 0)
  differentiableOn_rlIntegral : DifferentiableOn ℝ (riemannLiouvilleIntegral (1 - α) 0 u) (Ioi 0)
  continuousOn_rlDeriv : ContinuousOn (riemannLiouvilleDeriv α 0 u) (Ioi 0)
  mem_domain_pos : ∀ t > 0, InFractionalDomain v ev 1 (u t)
  continuousOn_operator : ContinuousOn
    (fun t : ℝ ↦ if ht : 0 < t then fractionalPowApply v hev 1 (u t) (mem_domain_pos t ht) else 0)
    (Ioi 0)
  pde : ∀ t (ht : t ∈ Ioc 0 T),
    riemannLiouvilleDeriv α 0 u t +
      (t ^ β) • fractionalPowApply v hev 1 (u t) (mem_domain_pos t ht.1) = (t ^ μ) • f
  init : Tendsto (riemannLiouvilleIntegral (1 - α) 0 u) (𝓝[>] 0) (𝓝 φ)

/-- Solution pair $\{u(t), f\}$ to the inverse source problem (`main.tex`, Definition 1.3 and
eqs. `(1.2)`, `(1.6)`): $u$ solves the forward problem with source $f \in H$ and satisfies the
final-time overdetermination condition $u(T) = \Psi$. -/
structure IsInverseSolution (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ} (hev : ∀ k, 0 ≤ ev k)
    (α β μ T : ℝ) (φ Ψ : H) (u : ℝ → H) (f : H) : Prop where
  forward : IsForwardSolution v hev α β μ T φ f u
  final_cond : u T = Ψ

/-- Commutation of the Fourier coefficient functional $h \mapsto (h, v_k)$ with the
Riemann–Liouville fractional integral $I_{0^+}^{1-\alpha}$. -/
theorem inner_basis_riemannLiouvilleIntegral (v : HilbertBasis ℕ ℝ H) (α : ℝ) {u : ℝ → H} {t : ℝ}
    (hu : RiemannLiouvilleIntegrable (1 - α) 0 u t) (k : ℕ) :
    riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ ⟪v k, u s⟫_ℝ) t =
      ⟪v k, riemannLiouvilleIntegral (1 - α) 0 u t⟫_ℝ := by
  let L : H →L[ℝ] ℝ := innerSL ℝ (v k)
  rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def]
  have hcomm := L.integral_comp_comm hu
  simpa [L, innerSL_apply_apply] using hcomm

/-- Commutation of the Fourier coefficient functional $h \mapsto (h, v_k)$ with the
Riemann–Liouville fractional derivative $\partial_t^\alpha$ at $t > 0$. -/
theorem inner_basis_riemannLiouvilleDeriv (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    {hev : ∀ k, 0 ≤ ev k} {α β μ T : ℝ} {φ f : H} {u : ℝ → H}
    (hsol : IsForwardSolution v hev α β μ T φ f u) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    riemannLiouvilleDeriv α 0 (fun s ↦ ⟪v k, u s⟫_ℝ) t =
      ⟪v k, riemannLiouvilleDeriv α 0 u t⟫_ℝ := by
  let L : H →L[ℝ] ℝ := innerSL ℝ (v k)
  have hdiff : DifferentiableAt ℝ (riemannLiouvilleIntegral (1 - α) 0 u) t :=
    (hsol.differentiableOn_rlIntegral t ht).differentiableAt (Ioi_mem_nhds ht)
  have hcomp : HasDerivAt (fun s ↦ L (riemannLiouvilleIntegral (1 - α) 0 u s))
      (L (deriv (riemannLiouvilleIntegral (1 - α) 0 u) t)) t :=
    L.hasFDerivAt.comp_hasDerivAt t hdiff.hasDerivAt
  have hev_eq : riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ ⟪v k, u s⟫_ℝ) =ᶠ[nhds t]
      fun s ↦ L (riemannLiouvilleIntegral (1 - α) 0 u s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact inner_basis_riemannLiouvilleIntegral v α (hsol.rlIntegrable_pos s hs) k
  rw [riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def,
    (hcomp.congr_of_eventuallyEq hev_eq).deriv]
  rfl

/-- Fourier-mode fractional differential equation (`main.tex`, eqs. `(3.1)`, `(3.5)`, and
`(4.6)`): $\partial_t^\alpha u_k(t) + \lambda_k t^\beta u_k(t) = t^\mu f_k$ for all
$t \in (0, T]$ and $k \in \mathbb{N}$. -/
theorem IsForwardSolution.mode_ode (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    {hev : ∀ k, 0 ≤ ev k} {α β μ T : ℝ} {φ f : H} {u : ℝ → H}
    (hsol : IsForwardSolution v hev α β μ T φ f u) (k : ℕ) {t : ℝ} (ht : t ∈ Ioc 0 T) :
    riemannLiouvilleDeriv α 0 (fun s ↦ ⟪v k, u s⟫_ℝ) t + ev k * t ^ β * ⟪v k, u t⟫_ℝ =
      t ^ μ * ⟪v k, f⟫_ℝ := by
  have hpde := congrArg (fun x : H ↦ ⟪v k, x⟫_ℝ) (hsol.pde t ht)
  simp only [inner_add_right, inner_smul_right,
    inner_basis_operatorApply v hev (u t) (hsol.mem_domain_pos t ht.1) k] at hpde
  rw [inner_basis_riemannLiouvilleDeriv v hsol ht.1 k]
  linarith

/-- Fourier-mode initial condition $\lim_{t \to 0^+} J^{\alpha - 1}_t u_k(t) = \varphi_k$
for every $k \in \mathbb{N}$ (`main.tex`, eqs. `(3.1)` and `(4.4)`). -/
theorem IsForwardSolution.mode_init (v : HilbertBasis ℕ ℝ H) {ev : ℕ → ℝ}
    {hev : ∀ k, 0 ≤ ev k} {α β μ T : ℝ} {φ f : H} {u : ℝ → H}
    (hsol : IsForwardSolution v hev α β μ T φ f u) (k : ℕ) :
    Tendsto (riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ ⟪v k, u s⟫_ℝ)) (𝓝[>] 0)
      (𝓝 ⟪v k, φ⟫_ℝ) := by
  have hlim : Tendsto (fun t : ℝ ↦ ⟪v k, riemannLiouvilleIntegral (1 - α) 0 u t⟫_ℝ)
      (𝓝[>] 0) (𝓝 ⟪v k, φ⟫_ℝ) :=
    ((innerSL ℝ (v k)).continuous.tendsto φ).comp hsol.init
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (inner_basis_riemannLiouvilleIntegral v α (hsol.rlIntegrable_pos t ht) k).symm

end ProblemDefinitions

/-! ### Kilbas–Saigo Fourier-Mode Solution and Section 4 Overdetermination Formula -/

section FourierModesAndInverseAlgebra

/-- Explicit Fourier-mode solution (`main.tex`, eqs. `(1.5)`, `(1.7)`, and `(3.2)`):
$$u_k(t) = \frac{\varphi_k}{\Gamma(\alpha)} t^{\alpha - 1}
E_{\alpha, 1 + \frac{\beta}{\alpha}, 1 + \frac{\beta - 1}{\alpha}}(-\lambda_k t^{\alpha + \beta})
+ \frac{\Gamma(\mu + 1) f_k}{\Gamma(\mu + \alpha + 1)} t^{\alpha + \mu}
E_{\alpha, 1 + \frac{\beta}{\alpha}, 1 + \frac{\beta + \mu}{\alpha}}(-\lambda_k t^{\alpha + \beta}).
$$ -/
noncomputable def modeKernelSolution (α β μ lam φk fk t : ℝ) : ℝ :=
  φk * Real.kilbasSaigoHomKernel α β lam t + fk * Real.kilbasSaigoInhomKernel α β μ lam t

private lemma integrableOn_rpow_kernel {α γ t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hγ : -1 < γ)
    (ht : 0 < t) :
    IntegrableOn (fun s : ℝ ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * s ^ γ) (Ioo 0 t) := by
  have h1α : 0 < 1 - α := by linarith
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have ht2 : 0 < t / 2 := by linarith
  have h0 : IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * s ^ γ) (Ioo 0 (t / 2)) := by
    have hint0 : IntegrableOn (fun s : ℝ ↦ s ^ γ) (Ioo 0 (t / 2)) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le ht2.le).mp
        (intervalIntegral.intervalIntegrable_rpow' hγ)
    refine (hint0.const_mul ((t / 2) ^ (-α) / Real.Gamma (1 - α))).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
      have hsub : ContinuousOn (fun s : ℝ ↦ t - s) (Ioo 0 (t / 2)) :=
        continuousOn_const.sub continuousOn_id
      have hpow1 : ContinuousOn (fun s : ℝ ↦ (t - s) ^ (-α)) (Ioo 0 (t / 2)) :=
        hsub.rpow_const fun s hs ↦ Or.inl (by linarith [hs.2])
      have hpow2 : ContinuousOn (fun s : ℝ ↦ s ^ γ) (Ioo 0 (t / 2)) :=
        continuousOn_id.rpow_const fun s hs ↦ Or.inl hs.1.ne'
      exact (hpow1.div_const _).mul hpow2
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      have hts : t / 2 ≤ t - s := by linarith [hs.2]
      have hts0 : 0 ≤ t - s := by linarith
      have hs0 : 0 < s := hs.1
      rw [Real.norm_of_nonneg (by positivity)]
      have hrpow : (t - s) ^ (-α) ≤ (t / 2) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos ht2 hts (by linarith)
      gcongr
  have hc : ContinuousOn (fun s : ℝ ↦ s ^ γ) (Icc (t / 2) t) :=
    continuousOn_id.rpow_const fun s hs ↦ Or.inl (by dsimp at *; linarith [hs.1])
  have h2 : IntegrableOn
      (fun s : ℝ ↦ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * s ^ γ) (Ico (t / 2) t) := by
    rw [integrableOn_congr_set_ae Ioo_ae_eq_Ico.symm]
    have hrl := riemannLiouvilleIntegrable_iff.mp (ContinuousOn.riemannLiouvilleIntegrable h1α hc)
    simpa [smul_eq_mul, show (1 - α) - 1 = -α by ring] using hrl
  have hunion : Ioo 0 t = Ioo 0 (t / 2) ∪ Ico (t / 2) t := by
    ext s; simp only [mem_Ioo, mem_union, mem_Ico]; constructor
    · intro ⟨h1, h2⟩
      rcases lt_or_ge s (t / 2) with h | h
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  rw [hunion]; exact h0.union h2

private lemma riemannLiouvilleIntegrable_kilbasSaigoHomKernel {α β lam t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (ht : 0 < t) :
    RiemannLiouvilleIntegrable (1 - α) 0 (Real.kilbasSaigoHomKernel α β lam) t := by
  have h1α : 0 < 1 - α := by linarith
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hm : 0 < 1 + β / α := by
    have : 1 + β / α = (α + β) / α := by field_simp [hα0.ne']
    rw [this]; exact div_pos hαβ hα0
  have hcontE : Continuous fun s : ℝ ↦
      Real.kilbasSaigo α (1 + β / α) (1 + (β - 1) / α) (-lam * s ^ (α + β)) :=
    (Real.contDiff_kilbasSaigo hα0 hm (1 + (β - 1) / α)).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hαβ.le))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcontE.continuousOn (s := Icc 0 t))
  have hbase := integrableOn_rpow_kernel hα0 hα1 (by linarith : -1 < α - 1) ht
  rw [riemannLiouvilleIntegrable_iff]
  refine (hbase.const_mul (|M| / Real.Gamma α)).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hsub : ContinuousOn (fun s : ℝ ↦ t - s) (Ioo 0 t) :=
      continuousOn_const.sub continuousOn_id
    have hpow1 : ContinuousOn (fun s : ℝ ↦ (t - s) ^ ((1 - α) - 1)) (Ioo 0 t) :=
      hsub.rpow_const fun s hs ↦ Or.inl (by linarith [hs.2])
    have hpow2 : ContinuousOn (fun s : ℝ ↦ s ^ (α - 1)) (Ioo 0 t) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl hs.1.ne'
    exact ((hpow1.div_const _).smul ((hpow2.div_const _).mul hcontE.continuousOn))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hs0 : 0 < s := hs.1
    have hGα : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
    rw [Real.kilbasSaigoHomKernel_def, show (1 - α) - 1 = -α by ring, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (div_pos (Real.rpow_pos_of_pos hts _) hG1α),
      abs_of_pos (div_pos (Real.rpow_pos_of_pos hs0 _) hGα)]
    have hMs : |Real.kilbasSaigo α (1 + β / α) (1 + (β - 1) / α) (-lam * s ^ (α + β))| ≤ |M| :=
      (hM s (Ioo_subset_Icc_self (a := 0) (b := t) hs)).trans (le_abs_self M)
    calc ((t - s) ^ (-α) / Real.Gamma (1 - α)) *
          ((s ^ (α - 1) / Real.Gamma α) *
            |Real.kilbasSaigo α (1 + β / α) (1 + (β - 1) / α) (-lam * s ^ (α + β))|)
        ≤ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * ((s ^ (α - 1) / Real.Gamma α) * |M|) := by
          gcongr
      _ = (|M| / Real.Gamma α) * (((t - s) ^ (-α) / Real.Gamma (1 - α)) * s ^ (α - 1)) := by
          ring

private lemma riemannLiouvilleIntegrable_kilbasSaigoInhomKernel {α β μ lam t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hmu : -1 < μ) (ht : 0 < t) :
    RiemannLiouvilleIntegrable (1 - α) 0 (Real.kilbasSaigoInhomKernel α β μ lam) t := by
  have h1α : 0 < 1 - α := by linarith
  have hG1α : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hm : 0 < 1 + β / α := by
    have : 1 + β / α = (α + β) / α := by field_simp [hα0.ne']
    rw [this]; exact div_pos hαβ hα0
  have hcontE : Continuous fun s : ℝ ↦
      Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-lam * s ^ (α + β)) :=
    (Real.contDiff_kilbasSaigo hα0 hm (1 + (β + μ) / α)).continuous.comp
      (continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hαβ.le))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hcontE.continuousOn (s := Icc 0 t))
  have hbase := integrableOn_rpow_kernel hα0 hα1 (by linarith : -1 < α + μ) ht
  let c0 : ℝ := Real.Gamma (μ + 1) / Real.Gamma (μ + α + 1)
  rw [riemannLiouvilleIntegrable_iff]
  refine (hbase.const_mul (|c0| * |M|)).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    have hsub : ContinuousOn (fun s : ℝ ↦ t - s) (Ioo 0 t) :=
      continuousOn_const.sub continuousOn_id
    have hpow1 : ContinuousOn (fun s : ℝ ↦ (t - s) ^ ((1 - α) - 1)) (Ioo 0 t) :=
      hsub.rpow_const fun s hs ↦ Or.inl (by linarith [hs.2])
    have hpow2 : ContinuousOn (fun s : ℝ ↦ s ^ (α + μ)) (Ioo 0 t) :=
      continuousOn_id.rpow_const fun s hs ↦ Or.inl hs.1.ne'
    exact ((hpow1.div_const _).smul ((continuousOn_const.mul hpow2).mul hcontE.continuousOn))
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hs0 : 0 < s := hs.1
    rw [Real.kilbasSaigoInhomKernel_def, show (1 - α) - 1 = -α by ring, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_pos (div_pos (Real.rpow_pos_of_pos hts _) hG1α),
      abs_of_pos (Real.rpow_pos_of_pos hs0 _)]
    have hMs : |Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-lam * s ^ (α + β))| ≤ |M| :=
      (hM s (Ioo_subset_Icc_self (a := 0) (b := t) hs)).trans (le_abs_self M)
    calc ((t - s) ^ (-α) / Real.Gamma (1 - α)) *
          (|c0| * s ^ (α + μ) *
            |Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-lam * s ^ (α + β))|)
        ≤ ((t - s) ^ (-α) / Real.Gamma (1 - α)) * (|c0| * s ^ (α + μ) * |M|) := by
          gcongr
      _ = (|c0| * |M|) * (((t - s) ^ (-α) / Real.Gamma (1 - α)) * s ^ (α + μ)) := by
          ring

private lemma riemannLiouvilleIntegrable_smul {α a c : ℝ} {f : ℝ → ℝ} {t : ℝ}
    (hf : RiemannLiouvilleIntegrable α a f t) :
    RiemannLiouvilleIntegrable α a (c • f) t := by
  rw [riemannLiouvilleIntegrable_iff] at hf ⊢
  have heq : (fun s : ℝ ↦ ((t - s) ^ (α - 1) / Real.Gamma α) • (c • f) s) =
      fun s : ℝ ↦ c • (((t - s) ^ (α - 1) / Real.Gamma α) • f s) := by
    ext s; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [heq]
  exact hf.smul c

/-- Exact Fourier-mode ODE verification (`main.tex`, eqs. `(3.1)`, `(3.5)`, and `(4.6)`):
$\partial_t^\alpha u_k(t) + \lambda_k t^\beta u_k(t) = t^\mu f_k$ for all $t > 0$. -/
theorem riemannLiouvilleDeriv_modeKernelSolution {α β μ lam φk fk t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hmu : -1 < μ) (ht : 0 < t) :
    riemannLiouvilleDeriv α 0 (modeKernelSolution α β μ lam φk fk) t +
      lam * t ^ β * modeKernelSolution α β μ lam φk fk t = t ^ μ * fk := by
  have hev : riemannLiouvilleIntegral (1 - α) 0 (modeKernelSolution α β μ lam φk fk) =ᶠ[nhds t]
      fun s ↦ φk * riemannLiouvilleIntegral (1 - α) 0 (Real.kilbasSaigoHomKernel α β lam) s +
        fk * riemannLiouvilleIntegral (1 - α) 0 (Real.kilbasSaigoInhomKernel α β μ lam) s := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have h1 := riemannLiouvilleIntegrable_kilbasSaigoHomKernel (lam := lam) hα0 hα1 hαβ hs
    have h2 := riemannLiouvilleIntegrable_kilbasSaigoInhomKernel (lam := lam) hα0 hα1 hαβ hmu hs
    have hfun : modeKernelSolution α β μ lam φk fk =
        (φk • Real.kilbasSaigoHomKernel α β lam) + (fk • Real.kilbasSaigoInhomKernel α β μ lam) :=
      rfl
    rw [hfun, riemannLiouvilleIntegral_add (riemannLiouvilleIntegrable_smul h1)
        (riemannLiouvilleIntegrable_smul h2),
      riemannLiouvilleIntegral_const_smul, riemannLiouvilleIntegral_const_smul]
    rfl
  have hd_hom : DifferentiableAt ℝ
      (riemannLiouvilleIntegral (1 - α) 0 (Real.kilbasSaigoHomKernel α β lam)) t :=
    Real.differentiableAt_riemannLiouvilleIntegral_kilbasSaigoHomKernel hα0 hα1 hαβ ht
  have hd_inhom : DifferentiableAt ℝ
      (riemannLiouvilleIntegral (1 - α) 0 (Real.kilbasSaigoInhomKernel α β μ lam)) t :=
    Real.differentiableAt_riemannLiouvilleIntegral_kilbasSaigoInhomKernel hα0 hα1 hαβ hmu ht
  have hcomb : HasDerivAt
      (fun s ↦ φk * riemannLiouvilleIntegral (1 - α) 0 (Real.kilbasSaigoHomKernel α β lam) s +
        fk * riemannLiouvilleIntegral (1 - α) 0 (Real.kilbasSaigoInhomKernel α β μ lam) s)
      (φk * deriv (riemannLiouvilleIntegral (1 - α) 0 (Real.kilbasSaigoHomKernel α β lam)) t +
        fk * deriv (riemannLiouvilleIntegral (1 - α) 0 (Real.kilbasSaigoInhomKernel α β μ lam)) t)
      t :=
    (hd_hom.hasDerivAt.const_mul φk).add (hd_inhom.hasDerivAt.const_mul fk)
  have hderiv_eq : riemannLiouvilleDeriv α 0 (modeKernelSolution α β μ lam φk fk) t =
      φk * riemannLiouvilleDeriv α 0 (Real.kilbasSaigoHomKernel α β lam) t +
        fk * riemannLiouvilleDeriv α 0 (Real.kilbasSaigoInhomKernel α β μ lam) t := by
    rw [riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def, riemannLiouvilleDeriv_def,
      (hcomb.congr_of_eventuallyEq hev).deriv]
  rw [hderiv_eq,
    Real.riemannLiouvilleDeriv_kilbasSaigoHomKernel hα0 hα1 hαβ ht,
    Real.riemannLiouvilleDeriv_kilbasSaigoInhomKernel hα0 hα1 hαβ hmu ht]
  dsimp only [modeKernelSolution]
  ring

/-- Exact Fourier-mode initial condition (`main.tex`, eqs. `(3.1)` and `(4.4)`):
$\lim_{t \to 0^+} (I_{0^+}^{1 - \alpha} u_k)(t) = \varphi_k$. -/
theorem tendsto_riemannLiouvilleIntegral_modeKernelSolution {α β μ lam φk fk : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hαβ : 0 < α + β) (hmu : -1 < μ) :
    Tendsto (riemannLiouvilleIntegral (1 - α) 0 (modeKernelSolution α β μ lam φk fk))
      (𝓝[>] 0) (𝓝 φk) := by
  have hlim : Tendsto
      (fun s : ℝ ↦ φk * riemannLiouvilleIntegral (1 - α) 0 (Real.kilbasSaigoHomKernel α β lam) s +
        fk * riemannLiouvilleIntegral (1 - α) 0 (Real.kilbasSaigoInhomKernel α β μ lam) s)
      (𝓝[>] 0) (𝓝 (φk * 1 + fk * 0)) :=
    ((Real.tendsto_riemannLiouvilleIntegral_kilbasSaigoHomKernel hα0 hα1 hαβ).const_mul φk).add
      ((Real.tendsto_riemannLiouvilleIntegral_kilbasSaigoInhomKernel hα0 hα1 hαβ hmu).const_mul fk)
  rw [mul_one, mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have h1 := riemannLiouvilleIntegrable_kilbasSaigoHomKernel (lam := lam) hα0 hα1 hαβ hs
  have h2 := riemannLiouvilleIntegrable_kilbasSaigoInhomKernel (lam := lam) hα0 hα1 hαβ hmu hs
  have hfun : modeKernelSolution α β μ lam φk fk =
      (φk • Real.kilbasSaigoHomKernel α β lam) + (fk • Real.kilbasSaigoInhomKernel α β μ lam) :=
    rfl
  rw [hfun, riemannLiouvilleIntegral_add (riemannLiouvilleIntegrable_smul h1)
      (riemannLiouvilleIntegrable_smul h2),
    riemannLiouvilleIntegral_const_smul, riemannLiouvilleIntegral_const_smul]
  rfl

/-- Fourier coefficient $f_k$ of the unknown source term determined from $u_k(T) = \Psi_k$
(`main.tex`, Section 4, eq. `(4.1)`, line 522):
$$f_k = \frac{\Psi_k \Gamma(\mu + \alpha + 1)}
{\Gamma(\mu + 1) T^{\alpha + \mu}
E_{\alpha, 1 + \frac{\beta}{\alpha}, 1 + \frac{\beta + \mu}{\alpha}}(-\lambda_k T^{\alpha + \beta})}
- \frac{\varphi_k T^{\alpha - 1}
E_{\alpha, 1 + \frac{\beta}{\alpha}, 1 + \frac{\beta - 1}{\alpha}}(-\lambda_k T^{\alpha + \beta})
\Gamma(\mu + \alpha + 1)}
{\Gamma(\alpha)\Gamma(\mu + 1) T^{\alpha + \mu}
E_{\alpha, 1 + \frac{\beta}{\alpha},
1 + \frac{\beta + \mu}{\alpha}}(-\lambda_k T^{\alpha + \beta})}.
$$ -/
noncomputable def inverseSourceCoeff (α β μ T lam φk Ψk : ℝ) : ℝ :=
  (Ψk * Real.Gamma (μ + α + 1)) /
      (Real.Gamma (μ + 1) * T ^ (α + μ) *
        Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-lam * T ^ (α + β))) -
    (φk * T ^ (α - 1) *
        Real.kilbasSaigo α (1 + β / α) (1 + (β - 1) / α) (-lam * T ^ (α + β)) *
        Real.Gamma (μ + α + 1)) /
      (Real.Gamma α * Real.Gamma (μ + 1) * T ^ (α + μ) *
        Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-lam * T ^ (α + β)))

/-- Exact algebraic equivalence for the final-time overdetermination condition $u_k(T) = \Psi_k$
(`main.tex`, Section 4, lines 512–524, eq. `(4.1)`). -/
theorem modeKernelSolution_at_T_eq_iff {α β μ T lam φk fk Ψk : ℝ}
    (hα0 : 0 < α) (hmu : -1 < μ) (hT : 0 < T)
    (hE : Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-lam * T ^ (α + β)) ≠ 0) :
    modeKernelSolution α β μ lam φk fk T = Ψk ↔
      fk = inverseSourceCoeff α β μ T lam φk Ψk := by
  have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  have hGμ1 : Real.Gamma (μ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGμα1 : Real.Gamma (μ + α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hTpow : T ^ (α + μ) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
  rw [modeKernelSolution, Real.kilbasSaigoHomKernel_def, Real.kilbasSaigoInhomKernel_def,
    inverseSourceCoeff]
  generalize Real.kilbasSaigo α (1 + β / α) (1 + (β - 1) / α) (-lam * T ^ (α + β)) = E₁
  generalize Real.kilbasSaigo α (1 + β / α) (1 + (β + μ) / α) (-lam * T ^ (α + β)) = E₂
    at hE ⊢
  constructor
  · intro h
    rw [← h]
    field_simp [hGα, hGμ1, hGμα1, hTpow, hE]
    ring
  · intro h
    rw [h]
    field_simp [hGα, hGμ1, hGμα1, hTpow, hE]
    ring

/-! ### Compiled-Source Statement Discrepancy in Equation `(1.8)` (`\label{fk}`) -/

/-- In Theorem 1.4, equation `(1.8)` (`\label{fk}`, `main.tex` line 282), the numerator of the
$\varphi_k$ term prints
$E_{\alpha, 1 + \frac{\beta}{\alpha}, \frac{\beta}{\alpha}}(-\lambda_k T^{\alpha + \beta})$
instead of
$E_{\alpha, 1 + \frac{\beta}{\alpha}, 1 + \frac{\beta - 1}{\alpha}}(-\lambda_k T^{\alpha + \beta})$
(as derived in Section 4, `main.tex:512, 522`, eq. `(4.1)`). For every $\alpha \in (0, 1)$,
the two third parameters are strictly unequal. -/
theorem erratum_eq_fk_third_param_ne {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (β : ℝ) :
    1 + (β - 1) / α ≠ β / α := by
  intro h
  have h1 : α * (1 + (β - 1) / α) = α * (β / α) := congrArg (α * ·) h
  field_simp [hα0.ne'] at h1
  linarith

/-- Concrete witness at $\alpha = 1/2$, $\beta = 1$ showing that the first Taylor coefficient of
the true kernel $E_{1/2, 3, 1}$ differs strictly from that of the misprinted kernel $E_{1/2, 3, 2}$
in `(1.8)`. -/
theorem erratum_eq_fk_coeff_witness :
    Real.kilbasSaigoCoeff (1 / 2 : ℝ) (1 + 1 / (1 / 2 : ℝ)) (1 + (1 - 1) / (1 / 2 : ℝ)) 1 ≠
      Real.kilbasSaigoCoeff (1 / 2 : ℝ) (1 + 1 / (1 / 2 : ℝ)) (1 / (1 / 2 : ℝ)) 1 := by
  have h1 : (1 + 1 / (1 / 2 : ℝ)) = 3 := by norm_num
  have h2 : (1 + (1 - 1) / (1 / 2 : ℝ)) = 1 := by norm_num
  have h3 : (1 / (1 / 2 : ℝ)) = 2 := by norm_num
  rw [h1, h2, h3, Real.kilbasSaigoCoeff_def, Real.kilbasSaigoCoeff_def,
    Finset.prod_range_one, Finset.prod_range_one]
  norm_num
  have hhalf : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := Real.Gamma_one_half_eq
  have h32 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), hhalf]
  have h52 : Real.Gamma (5 / 2 : ℝ) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    rw [show (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num), h32]
    ring
  rw [h32, h52]
  intro heq
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
  field_simp [hsqrt_ne] at heq
  have hsq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi_pos.le
  have hpi_eq : 3 * Real.pi = 8 := by nlinarith
  have hpi_div : Real.pi / 3 = 8 / 9 := by linarith
  have hcos_eq : Real.cos (8 / 9 : ℝ) = 1 / 2 := by
    rw [← hpi_div]; exact Real.cos_pi_div_three
  have hcos_ge : 1 - (8 / 9 : ℝ) ^ 2 / 2 ≤ Real.cos (8 / 9 : ℝ) :=
    Real.one_sub_sq_div_two_le_cos
  linarith

/-- Concrete function-value witness at $\alpha = 1/2$, $\beta = 1$ showing that the true kernel
$E_{1/2, 3, 1}(-t)$ and the misprinted `(1.8)` numerator kernel $E_{1/2, 3, 2}(-t)$ are unequal at
some $t > 0$. -/
theorem erratum_eq_fk_func_witness :
    ∃ t : ℝ, 0 < t ∧
      Real.kilbasSaigo (1 / 2 : ℝ) (1 + 1 / (1 / 2 : ℝ)) (1 + (1 - 1) / (1 / 2 : ℝ)) (-t) ≠
        Real.kilbasSaigo (1 / 2 : ℝ) (1 + 1 / (1 / 2 : ℝ)) (1 / (1 / 2 : ℝ)) (-t) := by
  by_contra h
  push Not at h
  have h1 : (1 + 1 / (1 / 2 : ℝ) : ℝ) = 3 := by norm_num
  have h2 : (1 + (1 - 1) / (1 / 2 : ℝ) : ℝ) = 1 := by norm_num
  have h3 : (1 / (1 / 2 : ℝ) : ℝ) = 2 := by norm_num
  have h_eq_t : ∀ t : ℝ, 0 < t →
      Real.kilbasSaigo (1 / 2 : ℝ) 3 1 (-t) = Real.kilbasSaigo (1 / 2 : ℝ) 3 2 (-t) := by
    intro t ht
    have ht' := h t ht
    rw [h1, h2, h3] at ht'
    exact ht'
  have hslope (l : ℝ) :
      Tendsto (fun t : ℝ ↦ (Real.kilbasSaigo (1 / 2 : ℝ) 3 l (-t) - 1) / (-t))
        (𝓝[>] 0) (𝓝 (deriv (Real.kilbasSaigo (1 / 2 : ℝ) 3 l) 0)) := by
    have hd : HasDerivAt (Real.kilbasSaigo (1 / 2 : ℝ) 3 l)
        (deriv (Real.kilbasSaigo (1 / 2 : ℝ) 3 l) 0) (-(0 : ℝ)) := by
      simpa only [neg_zero] using
        ((Real.contDiff_kilbasSaigo (by norm_num) (by norm_num) l).differentiable
          (by simp) (0 : ℝ)).hasDerivAt
    have hcomp : HasDerivAt (fun t : ℝ ↦ Real.kilbasSaigo (1 / 2 : ℝ) 3 l (-t))
        (-deriv (Real.kilbasSaigo (1 / 2 : ℝ) 3 l) 0) (0 : ℝ) := by
      have hcomp0 := hd.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      rwa [mul_neg_one] at hcomp0
    have htend := (hasDerivAt_iff_tendsto_slope_zero.mp hcomp).mono_left
      (nhdsWithin_mono (0 : ℝ) fun x hx ↦ ne_of_gt (Set.mem_Ioi.mp hx))
    have htend_neg := htend.neg
    simp only [neg_neg, neg_zero, Real.kilbasSaigo_zero, smul_eq_mul, inv_mul_eq_div] at htend_neg
    refine htend_neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [div_neg, zero_add]
  have hlim2 :
      Tendsto (fun t : ℝ ↦ (Real.kilbasSaigo (1 / 2 : ℝ) 3 1 (-t) - 1) / (-t))
        (𝓝[>] 0) (𝓝 (deriv (Real.kilbasSaigo (1 / 2 : ℝ) 3 2) 0)) := by
    refine (hslope 2).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [h_eq_t t (Set.mem_Ioi.mp ht)]
  have hderiv_eq :
      deriv (Real.kilbasSaigo (1 / 2 : ℝ) 3 1) 0 =
        deriv (Real.kilbasSaigo (1 / 2 : ℝ) 3 2) 0 :=
    tendsto_nhds_unique (hslope 1) hlim2
  have hcoeff_eq_deriv (l : ℝ) :
      deriv (Real.kilbasSaigo (1 / 2 : ℝ) 3 l) 0 =
        Real.kilbasSaigoCoeff (1 / 2 : ℝ) 3 l 1 := by
    have hs := Real.hasSum_iteratedDeriv_kilbasSaigo
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 3) l 1 0
    rw [iteratedDeriv_one] at hs
    rw [← hs.tsum_eq, tsum_eq_single 0 (fun k hk ↦ by simp [zero_pow hk])]
    simp
  rw [hcoeff_eq_deriv 1, hcoeff_eq_deriv 2] at hderiv_eq
  have hcw := erratum_eq_fk_coeff_witness
  rw [h1, h2, h3] at hcw
  exact hcw hderiv_eq

end FourierModesAndInverseAlgebra

end Papers.arxiv_2304_00998
