module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Celia García-Pareja, Fabio Nobile,
   "Unbiased likelihood estimation of Wright-Fisher diffusion processes", arXiv:2303.05390,
   https://arxiv.org/abs/2303.05390. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.UniformSLLN
public import Mathlib.Probability.Distributions.Beta
public import Papers.arxiv_2303_05390.Defs

import Mathlib.Probability.Independence.Integration

/-!
# Haploid Wright–Fisher Specialization and Coupled Multidimensional Diffusion

This module formalizes Section 4 and Section 5 of García-Pareja and Nobile (`arXiv:2303.05390`):

1. **Diploid and Haploid Wright–Fisher Specialization (Section 4)**:
   * Diploid selection $\eta_{\mathrm{dip}}(x; h, \vartheta) = \vartheta(x + h(1 - 2x))$ and its
     haploid case $h = 1/2$: $\eta(x; \vartheta) = \vartheta / 2$,
     $A(x; \vartheta) = \frac{\vartheta}{2}x$, and
     $\phi(x; \vartheta) = \frac{1}{2}[x(1-x)\frac{\vartheta^2}{4} + \vartheta\alpha(x)]$.
   * Quadratic bounds $k_1, k_2, k_3$, $\phi^+(\vartheta) = k_1$, and
     $\phi^-(\vartheta) = \min(k_2, k_3)$, with exact complete-square identity
     $k_1 - \phi(x; \vartheta) = \frac{1}{8}(\vartheta x - \frac{\vartheta}{2} + \theta_a +
     \theta_A)^2$
     and endpoint lower bound $\phi^-(\vartheta) \le \phi(x; \vartheta)$ on $[0, 1]$.
   * Concrete `WFAssumptions ℝ` instance `haploidWFAssumptions` and strong consistency of the
     Monte Carlo MLE on compact intervals $[-c, c]$.

2. **Multidimensional Coupled Wright–Fisher Diffusion on $[0, 1]^L$ (Section 5)**:
   * `CoupledWFParams L` encoding mutation rates $\theta_a^k, \theta_A^k > 0$, selection
     coefficients $s^{k1}, s^{k2}$, and pairwise epistatic interactions $h^{kl}_{jr}$.
   * Selection gradient $V^k(x; \vartheta)$, coupling drift
     $G^k(x; \vartheta) = x^k(1 - x^k)V^k(x; \vartheta)$, potential $\tilde{\phi}(x; \vartheta)$,
     and conservative potential
     $\tilde{A}(x; \vartheta) = \sum_{k=1}^L c_k x^k + \sum_{k < l} J_{kl} x^k x^l$.
   * Partial derivative identity $\partial_{x^k}\tilde{A}(x; \vartheta) = V^k(x; \vartheta)$ under
     $J_{kl} = J_{lk}$ and multidimensional Itô–Girsanov generator identity.
   * Product neutral density and unbiased product estimator, multidimensional SAM estimator,
     single-interval coupled likelihood estimator, unbiasedness
     under coordinate independence, and strong consistency on compact parameter sets.

## Source correspondence

From `UnbiasedEstimation_CWFd.tex` (`arXiv:2303.05390`):
* Section 4 (`\label{GaNo:Sec_Num_exp}`, lines 354–375): `diploidEta`, `haploidEta`,
  `diploidEta_half`, `haploidAntideriv`, `haploidPotential`, `haploidBoundK1`, `haploidBoundK2`,
  `haploidBoundK3`, `haploidPhiPlus`, `haploidPhiMinus`, `haploidBoundK1_sub_potential`,
  `haploidPotential_le_phiPlus`, `haploidPhiMinus_le_potential`, `haploidWFAssumptions`,
  `haploid_mcMLE_strong_consistency`.
* Section 5 (`\label{GaNo:Sec_Num_CWF}`, lines 408–463): `CoupledWFParams`,
  `CoupledWFParams.selectionGrad`, `CoupledWFParams.couplingDrift`, `CoupledWFParams.potential`,
  `CoupledWFParams.antideriv`, `CoupledWFParams.hasDerivAt_antideriv_update`,
  `CoupledWFParams.coupled_itoGirsanov_generator_identity`, `coupledNeutralProductDensity`,
  `coupledNeutralProductEstimator`, `coupledSAMSingleEstimator`, `coupledIntervalLikelihood`,
  `integral_coupledNeutralProductEstimator_eq_prod`, `integral_coupledIntervalLikelihood_eq`,
  `coupled_mcMLE_strong_consistency`.

## Formalization Notes

* Section 5 item (ii) (lines 440–445): the paper writes $\int_0^t V(X_s)\,dX_s$ as
  $\tilde{A}(X_t; \vartheta)$ without subtracting $\tilde{A}(X_0; \vartheta)$, includes a
  redundant
  $\sum_{l=1}^L K_l^k X_t^k$ term, and leaves the symmetry condition $J_{kl} = J_{lk}$ needed for
  $\partial_{x^k}\tilde{A}(x; \vartheta) = V^k(x; \vartheta)$ implicit. We define $\tilde{A}$
  cleanly
  with coefficients $c_k = s^{k1} - s^{k2} + \sum_{l \ne k}(h^{kl}_{12} - h^{kl}_{22})$ and
  $J_{kl} = h^{kl}_{11} - h^{kl}_{12} - h^{kl}_{21} + h^{kl}_{22}$, and state symmetry explicitly.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2303_05390

/-! ### 1. Diploid and Haploid Wright–Fisher Specialization (Section 4) -/

/-- Diploid selection factor $\eta_{\mathrm{dip}}(x; h, \vartheta) = \vartheta(x + h(1 - 2x))$. -/
noncomputable def diploidEta (hDom ϑ x : ℝ) : ℝ :=
  ϑ * (x + hDom * (1 - 2 * x))

theorem diploidEta_def (hDom ϑ x : ℝ) :
    diploidEta hDom ϑ x = ϑ * (x + hDom * (1 - 2 * x)) := rfl

@[simp, grind =]
theorem diploidEta_apply (hDom ϑ x : ℝ) :
    diploidEta hDom ϑ x = ϑ * (x + hDom * (1 - 2 * x)) := rfl

/-- Haploid selection factor $\eta(x; \vartheta) = \vartheta / 2$ ($h = 1/2$). -/
noncomputable def haploidEta (ϑ _ : ℝ) : ℝ :=
  ϑ / 2

theorem haploidEta_def (ϑ x : ℝ) : haploidEta ϑ x = ϑ / 2 := rfl

@[simp, grind =]
theorem haploidEta_apply (ϑ x : ℝ) : haploidEta ϑ x = ϑ / 2 := rfl

/-- At dominance $h = 1 / 2$, diploid selection reduces identically to haploid selection. -/
theorem diploidEta_half (ϑ x : ℝ) : diploidEta (1 / 2) ϑ x = haploidEta ϑ x := by
  simp only [diploidEta_apply, haploidEta_apply]
  ring

/-- Haploid Lamperti–Girsanov antiderivative $A(x; \vartheta) = \frac{\vartheta}{2} x$. -/
noncomputable def haploidAntideriv (ϑ x : ℝ) : ℝ :=
  (ϑ / 2) * x

theorem haploidAntideriv_def (ϑ x : ℝ) : haploidAntideriv ϑ x = (ϑ / 2) * x := rfl

@[simp, grind =]
theorem haploidAntideriv_apply (ϑ x : ℝ) : haploidAntideriv ϑ x = (ϑ / 2) * x := rfl

/-- Evaluation of `girsanovAntideriv` for `haploidEta ϑ`. -/
theorem girsanovAntideriv_haploidEta (ϑ x : ℝ) :
    girsanovAntideriv (haploidEta ϑ) x = haploidAntideriv ϑ x := by
  simp only [girsanovAntideriv_apply, haploidEta_apply, haploidAntideriv_apply,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

/-- Haploid Itô–Girsanov potential
$\phi(x; \vartheta) = \frac{1}{2}\big[x(1-x)\frac{\vartheta^2}{4} + \vartheta\alpha(x)\big]$. -/
noncomputable def haploidPotential (θa θA ϑ x : ℝ) : ℝ :=
  (1 / 2) * (x * (1 - x) * (ϑ ^ 2 / 4) + ϑ * neutralDrift θa θA x)

theorem haploidPotential_def (θa θA ϑ x : ℝ) :
    haploidPotential θa θA ϑ x =
      (1 / 2) * (x * (1 - x) * (ϑ ^ 2 / 4) + ϑ * neutralDrift θa θA x) := rfl

@[simp, grind =]
theorem haploidPotential_apply (θa θA ϑ x : ℝ) :
    haploidPotential θa θA ϑ x =
      (1 / 2) * (x * (1 - x) * (ϑ ^ 2 / 4) + ϑ * neutralDrift θa θA x) := rfl

/-- Evaluation of `girsanovPotential` for `haploidEta ϑ` and zero derivative. -/
theorem girsanovPotential_haploidEta (θa θA ϑ x : ℝ) :
    girsanovPotential θa θA (haploidEta ϑ) (fun _ ↦ 0) x = haploidPotential θa θA ϑ x := by
  simp only [girsanovPotential_apply, haploidEta_apply, haploidPotential_apply]
  ring

/-- Parabola vertex bound
$k_1 = \frac{1}{32}\big(\vartheta^2 + 4\vartheta(\theta_a - \theta_A) + 4(\theta_a +
\theta_A)^2\big)$. -/
noncomputable def haploidBoundK1 (θa θA ϑ : ℝ) : ℝ :=
  (1 / 32) * (ϑ ^ 2 + 4 * ϑ * (θa - θA) + 4 * (θa + θA) ^ 2)

theorem haploidBoundK1_def (θa θA ϑ : ℝ) :
    haploidBoundK1 θa θA ϑ =
      (1 / 32) * (ϑ ^ 2 + 4 * ϑ * (θa - θA) + 4 * (θa + θA) ^ 2) := rfl

@[simp, grind =]
theorem haploidBoundK1_apply (θa θA ϑ : ℝ) :
    haploidBoundK1 θa θA ϑ =
      (1 / 32) * (ϑ ^ 2 + 4 * ϑ * (θa - θA) + 4 * (θa + θA) ^ 2) := rfl

/-- Left endpoint value $k_2 = \frac{\vartheta}{4}\theta_a = \phi(0; \vartheta)$. -/
noncomputable def haploidBoundK2 (θa ϑ : ℝ) : ℝ :=
  (ϑ / 4) * θa

theorem haploidBoundK2_def (θa ϑ : ℝ) : haploidBoundK2 θa ϑ = (ϑ / 4) * θa := rfl

@[simp, grind =]
theorem haploidBoundK2_apply (θa ϑ : ℝ) : haploidBoundK2 θa ϑ = (ϑ / 4) * θa := rfl

/-- Right endpoint value $k_3 = -\frac{\vartheta}{4}\theta_A = \phi(1; \vartheta)$. -/
noncomputable def haploidBoundK3 (θA ϑ : ℝ) : ℝ :=
  -((ϑ / 4) * θA)

theorem haploidBoundK3_def (θA ϑ : ℝ) : haploidBoundK3 θA ϑ = -((ϑ / 4) * θA) := rfl

@[simp, grind =]
theorem haploidBoundK3_apply (θA ϑ : ℝ) : haploidBoundK3 θA ϑ = -((ϑ / 4) * θA) := rfl

/-- Upper envelope $\phi^+(\vartheta) = k_1$ for the haploid Wright–Fisher potential. -/
noncomputable def haploidPhiPlus (θa θA ϑ : ℝ) : ℝ :=
  haploidBoundK1 θa θA ϑ

theorem haploidPhiPlus_def (θa θA ϑ : ℝ) :
    haploidPhiPlus θa θA ϑ = haploidBoundK1 θa θA ϑ := rfl

@[simp, grind =]
theorem haploidPhiPlus_apply (θa θA ϑ : ℝ) :
    haploidPhiPlus θa θA ϑ = haploidBoundK1 θa θA ϑ := rfl

/-- Lower envelope $\phi^-(\vartheta) = \min(k_2, k_3)$ for the haploid Wright–Fisher potential.
-/
noncomputable def haploidPhiMinus (θa θA ϑ : ℝ) : ℝ :=
  min (haploidBoundK2 θa ϑ) (haploidBoundK3 θA ϑ)

theorem haploidPhiMinus_def (θa θA ϑ : ℝ) :
    haploidPhiMinus θa θA ϑ = min (haploidBoundK2 θa ϑ) (haploidBoundK3 θA ϑ) := rfl

@[simp, grind =]
theorem haploidPhiMinus_apply (θa θA ϑ : ℝ) :
    haploidPhiMinus θa θA ϑ = min (haploidBoundK2 θa ϑ) (haploidBoundK3 θA ϑ) := rfl

/-- Left boundary evaluation $\phi(0; \vartheta) = k_2(\vartheta)$. -/
theorem haploidPotential_zero (θa θA ϑ : ℝ) :
    haploidPotential θa θA ϑ 0 = haploidBoundK2 θa ϑ := by
  simp only [haploidPotential_apply, neutralDrift_zero, haploidBoundK2_apply]
  ring

/-- Right boundary evaluation $\phi(1; \vartheta) = k_3(\vartheta)$. -/
theorem haploidPotential_one (θa θA ϑ : ℝ) :
    haploidPotential θa θA ϑ 1 = haploidBoundK3 θA ϑ := by
  simp only [haploidPotential_apply, neutralDrift_one, haploidBoundK3_apply]
  ring

/-- Exact sum-of-squares identity
$k_1 - \phi(x; \vartheta) = \frac{1}{8}\big(\vartheta x - \frac{\vartheta}{2} + \theta_a +
\theta_A\big)^2$. -/
theorem haploidBoundK1_sub_potential (θa θA ϑ x : ℝ) :
    haploidBoundK1 θa θA ϑ - haploidPotential θa θA ϑ x =
      (1 / 8) * (ϑ * x - ϑ / 2 + (θa + θA)) ^ 2 := by
  simp only [haploidBoundK1_apply, haploidPotential_apply, neutralDrift_apply]
  ring

/-- Global upper bound $\phi(x; \vartheta) \le \phi^+(\vartheta) = k_1$ for all $x, \vartheta
\in \mathbb{R}$. -/
theorem haploidPotential_le_phiPlus (θa θA ϑ x : ℝ) :
    haploidPotential θa θA ϑ x ≤ haploidPhiPlus θa θA ϑ := by
  rw [haploidPhiPlus_apply]
  have hsq : 0 ≤ (1 / 8) * (ϑ * x - ϑ / 2 + (θa + θA)) ^ 2 := by positivity
  linarith [haploidBoundK1_sub_potential θa θA ϑ x]

/-- Endpoint lower bound $\phi^-(\vartheta) = \min(k_2, k_3) \le \phi(x; \vartheta)$ for
$x \in [0, 1]$. -/
theorem haploidPhiMinus_le_potential (θa θA ϑ : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    haploidPhiMinus θa θA ϑ ≤ haploidPotential θa θA ϑ x := by
  have hdecomp : haploidPotential θa θA ϑ x =
      (1 / 8) * ϑ ^ 2 * (x * (1 - x)) +
        (1 - x) * haploidBoundK2 θa ϑ + x * haploidBoundK3 θA ϑ := by
    simp only [haploidPotential_apply, neutralDrift_apply, haploidBoundK2_apply,
      haploidBoundK3_apply]
    ring
  have hquad : 0 ≤ (1 / 8) * ϑ ^ 2 * (x * (1 - x)) :=
    mul_nonneg (by positivity) (mul_nonneg hx.1 (sub_nonneg.mpr hx.2))
  have hk2 : (1 - x) * haploidPhiMinus θa θA ϑ ≤ (1 - x) * haploidBoundK2 θa ϑ :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (sub_nonneg.mpr hx.2)
  have hk3 : x * haploidPhiMinus θa θA ϑ ≤ x * haploidBoundK3 θA ϑ :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) hx.1
  linarith

/-- Concrete `WFAssumptions ℝ` instantiation for the haploid Wright–Fisher diffusion with
$\theta_a, \theta_A > 0$, $\eta(x; \vartheta) = \vartheta / 2$, $\phi^-(\vartheta) = \min(k_2,
k_3)$,
$\phi^+(\vartheta) = k_1$, and $A^+(\vartheta) = |\vartheta / 2|$. -/
noncomputable def haploidWFAssumptions {θa θA : ℝ} (hθa : 0 < θa) (hθA : 0 < θA) :
    WFAssumptions ℝ where
  θa := θa
  θA := θA
  θa_pos := hθa
  θA_pos := hθA
  η := fun x ϑ ↦ haploidEta ϑ x
  ηDeriv := fun _ _ ↦ 0
  hasDerivAt_η := fun _ _ _ ↦ hasDerivAt_const _ _
  continuousOn_ηDeriv := fun _ ↦ continuousOn_const
  continuousOn_η_fst := fun _ ↦ continuousOn_const
  continuous_η_snd := fun _ _ ↦ by unfold haploidEta; fun_prop
  phiLower := haploidPhiMinus θa θA
  phiUpper := haploidPhiPlus θa θA
  continuous_phiLower := by unfold haploidPhiMinus haploidBoundK2 haploidBoundK3; fun_prop
  continuous_phiUpper := by unfold haploidPhiPlus haploidBoundK1; fun_prop
  continuousOn_potential_fst := fun ϑ ↦ by
    have heq : (fun x ↦ girsanovPotential θa θA (haploidEta ϑ) (fun _ ↦ 0) x) =
        haploidPotential θa θA ϑ := funext (girsanovPotential_haploidEta θa θA ϑ)
    rw [heq]
    unfold haploidPotential
    simp only [neutralDrift_apply]
    fun_prop
  continuous_potential_snd := fun x _ ↦ by
    have heq : (fun ϑ ↦ girsanovPotential θa θA (haploidEta ϑ) (fun _ ↦ 0) x) =
        fun ϑ ↦ haploidPotential θa θA ϑ x :=
      funext fun ϑ ↦ girsanovPotential_haploidEta θa θA ϑ x
    rw [heq]
    unfold haploidPotential
    simp only [neutralDrift_apply]
    fun_prop
  phiLower_le_potential := fun ϑ x hx ↦ by
    rw [girsanovPotential_haploidEta]
    exact haploidPhiMinus_le_potential θa θA ϑ hx
  potential_le_phiUpper := fun ϑ x _ ↦ by
    rw [girsanovPotential_haploidEta]
    exact haploidPotential_le_phiPlus θa θA ϑ x
  antiderivUpper := fun ϑ ↦ |ϑ / 2|
  antideriv_le_upper := fun ϑ x hx ↦ by
    rw [girsanovAntideriv_haploidEta, haploidAntideriv_apply]
    calc
      (ϑ / 2) * x ≤ |(ϑ / 2) * x| := le_abs_self _
      _ = |ϑ / 2| * |x| := abs_mul _ _
      _ = |ϑ / 2| * x := by rw [abs_of_nonneg hx.1]
      _ ≤ |ϑ / 2| * 1 := mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)
      _ = |ϑ / 2| := mul_one _
  continuous_antideriv_snd := fun x _ ↦ by
    have heq : (fun ϑ ↦ girsanovAntideriv (haploidEta ϑ) x) =
        fun ϑ ↦ haploidAntideriv ϑ x := funext fun ϑ ↦ girsanovAntideriv_haploidEta ϑ x
    rw [heq]
    unfold haploidAntideriv
    fun_prop

@[simp]
theorem haploidWFAssumptions_potential {θa θA : ℝ} (hθa : 0 < θa) (hθA : 0 < θA) (x ϑ : ℝ) :
    (haploidWFAssumptions hθa hθA).potential x ϑ = haploidPotential θa θA ϑ x := by
  rw [WFAssumptions.potential_def]
  exact girsanovPotential_haploidEta θa θA ϑ x

@[simp]
theorem haploidWFAssumptions_antideriv {θa θA : ℝ} (hθa : 0 < θa) (hθA : 0 < θA) (x ϑ : ℝ) :
    (haploidWFAssumptions hθa hθA).antideriv x ϑ = haploidAntideriv ϑ x := by
  rw [WFAssumptions.antideriv_def]
  exact girsanovAntideriv_haploidEta ϑ x

/-- Global $(1/2)$-Lipschitz bound on the haploid antiderivative increment
$A(y; \vartheta) - A(x; \vartheta) = \frac{\vartheta}{2}(y - x)$ for $x, y \in [0, 1]$. -/
theorem abs_haploidAntideriv_diff_sub_le {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) (ϑ₁ ϑ₂ : ℝ) :
    |(haploidAntideriv ϑ₁ y - haploidAntideriv ϑ₁ x) -
      (haploidAntideriv ϑ₂ y - haploidAntideriv ϑ₂ x)| ≤ (1 / 2) * dist ϑ₁ ϑ₂ := by
  have hid : (haploidAntideriv ϑ₁ y - haploidAntideriv ϑ₁ x) -
      (haploidAntideriv ϑ₂ y - haploidAntideriv ϑ₂ x) =
      (1 / 2) * (y - x) * (ϑ₁ - ϑ₂) := by
    simp only [haploidAntideriv_apply]
    ring
  rw [hid, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), Real.dist_eq]
  have hyx : |y - x| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  nlinarith [abs_nonneg (ϑ₁ - ϑ₂)]

/-- **Haploid MC-MLE strong consistency on $[-c, c]$ (Section 4)**: for `0 ≤ c`, i.i.d. Monte
Carlo
draws `Z : ℕ → Ω → E`, a Lipschitz criterion `f : E → ℝ → ℝ` on `Set.Icc (-c) c` with integrable
envelope `env`, strict KL-identifiability at `ϑStar ∈ Set.Icc (-c) c`, and empirical maximizers
`ϑHat N ω`, the Monte Carlo criterion converges uniformly on `[-c, c]` almost surely and
`ϑHat N ω → ϑStar` almost surely. -/
theorem haploid_mcMLE_strong_consistency {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} {c : ℝ} {Z : ℕ → Ω → E} {f : E → ℝ → ℝ} {env : E → ℝ}
    {ϑStar : ℝ} {ϑHat : ℕ → Ω → ℝ}
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ)
    (hident_dist : ∀ k, IdentDistrib (Z k) (Z 0) μ μ)
    (henv_nonneg : ∀ e, 0 ≤ env e)
    (hf_lip : ∀ e, ∀ ϑ₁ ∈ Set.Icc (-c) c, ∀ ϑ₂ ∈ Set.Icc (-c) c,
      |f e ϑ₁ - f e ϑ₂| ≤ env e * dist ϑ₁ ϑ₂)
    (hf_meas : ∀ ϑ ∈ Set.Icc (-c) c, Measurable (fun e ↦ f e ϑ))
    (henv_meas : Measurable env)
    (hf_int : ∀ ϑ ∈ Set.Icc (-c) c, Integrable (fun ω ↦ f (Z 0 ω) ϑ) μ)
    (henv_int : Integrable (fun ω ↦ env (Z 0 ω)) μ)
    (hQ_cont : ContinuousOn (fun ϑ ↦ ∫ ω', f (Z 0 ω') ϑ ∂μ) (Set.Icc (-c) c))
    (hkl : IsKLIdentifiableOn (Set.Icc (-c) c) (fun ϑ ↦ ∫ ω', f (Z 0 ω') ϑ ∂μ) ϑStar)
    (hmax : ∀ᵐ ω ∂μ, ∀ᶠ N in atTop,
      IsEmpiricalMaximizerOn (Set.Icc (-c) c)
        (sampleAvgCriterion (fun k ω' ϑ ↦ f (Z k ω') ϑ) N ω) (ϑHat N ω)) :
    (∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ N in atTop, ∀ ϑ ∈ Set.Icc (-c) c,
      |sampleAvgCriterion (fun k ω' ϑ ↦ f (Z k ω') ϑ) N ω ϑ -
        ∫ ω', f (Z 0 ω') ϑ ∂μ| < ε) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun N ↦ ϑHat N ω) atTop (𝓝 ϑStar)) := by
  have hunif := ae_uniform_tendsto_sampleAvgCriterion_of_iid isCompact_Icc hindep hident_dist
    henv_nonneg hf_lip hf_meas henv_meas hf_int henv_int
  exact ⟨hunif, ae_tendsto_of_ae_uniform_tendsto_of_isEmpiricalMaximizerOn
    isCompact_Icc hQ_cont hkl hunif hmax⟩

/-! ### 2. Coupled Multidimensional Wright–Fisher Diffusion on `[0, 1]^L` (Section 5) -/

/-- Parameter specification for the $L$-locus coupled Wright–Fisher diffusion on $[0, 1]^L$,
containing locus-wise mutation rates $\theta_a^k, \theta_A^k
> 0$,
single-locus selection coefficients $s^{k1}, s^{k2}$, and pairwise epistatic interactions
$h^{kl}_{jr}$ ($j, r \in \{1, 2\}$). -/
structure CoupledWFParams (L : ℕ) where
  /-- Forward mutation rates $\theta_a^k > 0$ at each locus $k$. -/
  θa : Fin L → ℝ
  /-- Backward mutation rates $\theta_A^k > 0$ at each locus $k$. -/
  θA : Fin L → ℝ
  /-- Positivity of forward mutation rates $\theta_a^k$. -/
  θa_pos : ∀ k, 0 < θa k
  /-- Positivity of backward mutation rates $\theta_A^k$. -/
  θA_pos : ∀ k, 0 < θA k
  /-- Selective advantage coefficient $s^{k1}$ of allele type 1 at locus $k$. -/
  s1 : Fin L → ℝ
  /-- Selective advantage coefficient $s^{k2}$ of allele type 2 at locus $k$. -/
  s2 : Fin L → ℝ
  /-- Pairwise epistatic interaction $h^{kl}_{11}$ between type 1 at $k$ and type 1 at $l$. -/
  h11 : Fin L → Fin L → ℝ
  /-- Pairwise epistatic interaction $h^{kl}_{12}$ between type 1 at $k$ and type 2 at $l$. -/
  h12 : Fin L → Fin L → ℝ
  /-- Pairwise epistatic interaction $h^{kl}_{21}$ between type 2 at $k$ and type 1 at $l$. -/
  h21 : Fin L → Fin L → ℝ
  /-- Pairwise epistatic interaction $h^{kl}_{22}$ between type 2 at $k$ and type 2 at $l$. -/
  h22 : Fin L → Fin L → ℝ

namespace CoupledWFParams

variable {L : ℕ} (p : CoupledWFParams L)

/-- Effective linear selection coefficient
$c_k = s^{k1} - s^{k2} + \sum_{l \ne k} (h^{kl}_{12} - h^{kl}_{22})$ at locus $k$. -/
noncomputable def linearCoeff (k : Fin L) : ℝ :=
  p.s1 k - p.s2 k + ∑ l ∈ Finset.univ.erase k, (p.h12 k l - p.h22 k l)

theorem linearCoeff_def (k : Fin L) :
    p.linearCoeff k =
      p.s1 k - p.s2 k + ∑ l ∈ Finset.univ.erase k, (p.h12 k l - p.h22 k l) := rfl

@[simp, grind =]
theorem linearCoeff_apply (k : Fin L) :
    p.linearCoeff k =
      p.s1 k - p.s2 k + ∑ l ∈ Finset.univ.erase k, (p.h12 k l - p.h22 k l) := rfl

/-- Effective pairwise epistatic interaction coefficient
$J_{kl} = h^{kl}_{11} - h^{kl}_{12} - h^{kl}_{21} + h^{kl}_{22}$ between loci $k$ and $l$. -/
noncomputable def epistasisCoeff (k l : Fin L) : ℝ :=
  p.h11 k l - p.h12 k l - p.h21 k l + p.h22 k l

theorem epistasisCoeff_def (k l : Fin L) :
    p.epistasisCoeff k l = p.h11 k l - p.h12 k l - p.h21 k l + p.h22 k l := rfl

@[simp, grind =]
theorem epistasisCoeff_apply (k l : Fin L) :
    p.epistasisCoeff k l = p.h11 k l - p.h12 k l - p.h21 k l + p.h22 k l := rfl

/-- Selection gradient
$V^k(x; \vartheta) = s^{k1} - s^{k2} + \sum_{l \ne k}\big(h^{kl}_{12} - h^{kl}_{22} +
(h^{kl}_{11} - h^{kl}_{12} - h^{kl}_{21} + h^{kl}_{22}) x^l\big)$. -/
noncomputable def selectionGrad (x : Fin L → ℝ) (k : Fin L) : ℝ :=
  p.s1 k - p.s2 k +
    ∑ l ∈ Finset.univ.erase k,
      (p.h12 k l - p.h22 k l + (p.h11 k l - p.h12 k l - p.h21 k l + p.h22 k l) * x l)

theorem selectionGrad_def (x : Fin L → ℝ) (k : Fin L) :
    p.selectionGrad x k =
      p.s1 k - p.s2 k +
        ∑ l ∈ Finset.univ.erase k,
          (p.h12 k l - p.h22 k l + (p.h11 k l - p.h12 k l - p.h21 k l + p.h22 k l) * x l) := rfl

@[simp, grind =]
theorem selectionGrad_apply (x : Fin L → ℝ) (k : Fin L) :
    p.selectionGrad x k =
      p.s1 k - p.s2 k +
        ∑ l ∈ Finset.univ.erase k,
          (p.h12 k l - p.h22 k l + (p.h11 k l - p.h12 k l - p.h21 k l + p.h22 k l) * x l) := rfl

/-- Decomposition $V^k(x; \vartheta) = c_k + \sum_{l \ne k} J_{kl} x^l$. -/
theorem selectionGrad_eq_linear_add_sum (x : Fin L → ℝ) (k : Fin L) :
    p.selectionGrad x k =
      p.linearCoeff k + ∑ l ∈ Finset.univ.erase k, p.epistasisCoeff k l * x l := by
  simp only [selectionGrad_apply, linearCoeff_apply, epistasisCoeff_apply, Finset.sum_add_distrib]
  ring

/-- Coupled selection drift entry $G^k(x; \vartheta) = x^k(1 - x^k) V^k(x; \vartheta)$. -/
noncomputable def couplingDrift (x : Fin L → ℝ) (k : Fin L) : ℝ :=
  x k * (1 - x k) * p.selectionGrad x k

theorem couplingDrift_def (x : Fin L → ℝ) (k : Fin L) :
    p.couplingDrift x k = x k * (1 - x k) * p.selectionGrad x k := rfl

@[simp, grind =]
theorem couplingDrift_apply (x : Fin L → ℝ) (k : Fin L) :
    p.couplingDrift x k = x k * (1 - x k) * p.selectionGrad x k := rfl

/-- Full coupled Wright–Fisher drift entry $\gamma^k(x; \vartheta) = \alpha_k(x^k) + G^k(x;
\vartheta)$. -/
noncomputable def coupledDrift (x : Fin L → ℝ) (k : Fin L) : ℝ :=
  neutralDrift (p.θa k) (p.θA k) (x k) + p.couplingDrift x k

theorem coupledDrift_def (x : Fin L → ℝ) (k : Fin L) :
    p.coupledDrift x k = neutralDrift (p.θa k) (p.θA k) (x k) + p.couplingDrift x k := rfl

@[simp, grind =]
theorem coupledDrift_apply (x : Fin L → ℝ) (k : Fin L) :
    p.coupledDrift x k = neutralDrift (p.θa k) (p.θA k) (x k) + p.couplingDrift x k := rfl

/-- Multidimensional Itô–Girsanov potential
$\tilde{\phi}(x; \vartheta) = \frac{1}{2}\sum_{k=1}^L \big[x^k(1 - x^k)(V^k(x; \vartheta))^2 + 2
V^k(x; \vartheta)\alpha_k(x^k)\big]$. -/
noncomputable def potential (x : Fin L → ℝ) : ℝ :=
  (1 / 2) * ∑ k : Fin L,
    (x k * (1 - x k) * (p.selectionGrad x k) ^ 2 +
      2 * p.selectionGrad x k * neutralDrift (p.θa k) (p.θA k) (x k))

theorem potential_def (x : Fin L → ℝ) :
    p.potential x =
      (1 / 2) * ∑ k : Fin L,
        (x k * (1 - x k) * (p.selectionGrad x k) ^ 2 +
          2 * p.selectionGrad x k * neutralDrift (p.θa k) (p.θA k) (x k)) := rfl

@[simp, grind =]
theorem potential_apply (x : Fin L → ℝ) :
    p.potential x =
      (1 / 2) * ∑ k : Fin L,
        (x k * (1 - x k) * (p.selectionGrad x k) ^ 2 +
          2 * p.selectionGrad x k * neutralDrift (p.θa k) (p.θA k) (x k)) := rfl

/-- Conservative multidimensional potential
$\tilde{A}(x; \vartheta) = \sum_{k=1}^L c_k x^k + \sum_{k < l} J_{kl} x^k x^l$. -/
noncomputable def antideriv (x : Fin L → ℝ) : ℝ :=
  (∑ k : Fin L, p.linearCoeff k * x k) +
    ∑ k : Fin L, ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ k < l),
      p.epistasisCoeff k l * x k * x l

theorem antideriv_def (x : Fin L → ℝ) :
    p.antideriv x =
      (∑ k : Fin L, p.linearCoeff k * x k) +
        ∑ k : Fin L, ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ k < l),
          p.epistasisCoeff k l * x k * x l := rfl

@[simp, grind =]
theorem antideriv_apply (x : Fin L → ℝ) :
    p.antideriv x =
      (∑ k : Fin L, p.linearCoeff k * x k) +
        ∑ k : Fin L, ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ k < l),
          p.epistasisCoeff k l * x k * x l := rfl

/-- Affine coordinate decomposition of $\tilde{A}(\mathrm{update}\ x\ k\ u; \vartheta)$ under
interaction symmetry $J_{kl} = J_{lk}$ ($k \ne l$). -/
theorem antideriv_update_eq (hSymm : ∀ k l, k ≠ l → p.epistasisCoeff k l = p.epistasisCoeff l k)
    (x : Fin L → ℝ) (k : Fin L) (u : ℝ) :
    p.antideriv (Function.update x k u) =
      p.antideriv (Function.update x k 0) + p.selectionGrad x k * u := by
  have hlin : (∑ m : Fin L, p.linearCoeff m * Function.update x k u m) -
      (∑ m : Fin L, p.linearCoeff m * Function.update x k 0 m) = p.linearCoeff k * u := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · simp
    · intro m _ hmk
      simp [Function.update_of_ne hmk]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hquad :
      (∑ m : Fin L, ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ m < l),
        p.epistasisCoeff m l * Function.update x k u m * Function.update x k u l) -
      (∑ m : Fin L, ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ m < l),
        p.epistasisCoeff m l * Function.update x k 0 m * Function.update x k 0 l) =
      (∑ l ∈ Finset.univ.erase k, p.epistasisCoeff k l * x l) * u := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hfirst :
        (∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ k < l),
          (p.epistasisCoeff k l * Function.update x k u k * Function.update x k u l -
            p.epistasisCoeff k l * Function.update x k 0 k * Function.update x k 0 l)) =
        (∑ l ∈ (Finset.univ.erase k).filter (fun l : Fin L ↦ k < l),
          p.epistasisCoeff k l * x l) * u := by
      rw [Finset.sum_mul]
      have hfilt : Finset.univ.filter (fun l : Fin L ↦ k < l) =
          (Finset.univ.erase k).filter (fun l : Fin L ↦ k < l) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact ⟨fun hkl ↦ ⟨hkl.ne', hkl⟩, fun h ↦ h.2⟩
      rw [hfilt]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hlk : l ≠ k := (Finset.mem_erase.mp (Finset.mem_filter.mp hl).1).1
      simp only [Function.update_self, Function.update_of_ne hlk]
      ring
    have hsecond :
        (∑ m ∈ Finset.univ.erase k,
          ∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ m < l),
            (p.epistasisCoeff m l * Function.update x k u m * Function.update x k u l -
              p.epistasisCoeff m l * Function.update x k 0 m * Function.update x k 0 l)) =
        (∑ l ∈ (Finset.univ.erase k).filter (fun l : Fin L ↦ ¬ (k < l)),
          p.epistasisCoeff k l * x l) * u := by
      rw [Finset.sum_mul]
      have houter : ∀ m ∈ Finset.univ.erase k,
          (∑ l ∈ Finset.univ.filter (fun l : Fin L ↦ m < l),
            (p.epistasisCoeff m l * Function.update x k u m * Function.update x k u l -
              p.epistasisCoeff m l * Function.update x k 0 m * Function.update x k 0 l)) =
          if m < k then (p.epistasisCoeff k m * x m) * u else 0 := by
        intro m hm
        have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
        split_ifs with hlt
        · rw [Finset.sum_eq_single k]
          · simp only [Function.update_of_ne hmk, Function.update_self, hSymm m k hlt.ne]
            ring
          · intro l _ hlk
            simp [Function.update_of_ne hmk, Function.update_of_ne hlk]
          · intro hmem
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩) hmem
        · refine Finset.sum_eq_zero fun l hl ↦ ?_
          have hml : m < l := (Finset.mem_filter.mp hl).2
          have hkl : k < l := (lt_of_le_of_ne (not_lt.mp hlt) hmk.symm).trans hml
          simp [Function.update_of_ne hmk, Function.update_of_ne hkl.ne']
      have hfilt2 : (Finset.univ.erase k).filter (fun l : Fin L ↦ l < k) =
          (Finset.univ.erase k).filter (fun l : Fin L ↦ ¬ (k < l)) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun h ↦ ⟨h.1, not_lt.mpr h.2.le⟩, fun h ↦ ⟨h.1, ?_⟩⟩
        exact lt_of_le_of_ne (not_lt.mp h.2) h.1.1
      rw [Finset.sum_congr rfl houter, ← Finset.sum_filter, hfilt2]
    rw [hfirst, hsecond, ← add_mul,
      Finset.sum_filter_add_sum_filter_not (Finset.univ.erase k) (fun l : Fin L ↦ k < l)]
  rw [antideriv_apply, antideriv_apply, p.selectionGrad_eq_linear_add_sum]
  linarith

/-- **Coordinate partial derivative identity (`\partial_{x^k} \tilde{A}(x; \vartheta) = V^k(x;
\vartheta)`)**
under symmetric pairwise epistasis $J_{kl} = J_{lk}$ ($k \ne l$). -/
theorem hasDerivAt_antideriv_update
    (hSymm : ∀ k l, k ≠ l → p.epistasisCoeff k l = p.epistasisCoeff l k)
    (x : Fin L → ℝ) (k : Fin L) :
    HasDerivAt (fun u : ℝ ↦ p.antideriv (Function.update x k u)) (p.selectionGrad x k) (x k) := by
  have heq : (fun u : ℝ ↦ p.antideriv (Function.update x k u)) =
      fun u : ℝ ↦ p.antideriv (Function.update x k 0) + p.selectionGrad x k * u :=
    funext (p.antideriv_update_eq hSymm x k)
  rw [heq]
  simpa using ((hasDerivAt_id (x k)).const_mul (p.selectionGrad x k)).const_add
    (p.antideriv (Function.update x k 0))

/-- **Multidimensional Itô–Girsanov generator identity**: under $J_{kl} = J_{lk}$,
$\partial_{x^k}\tilde{A} = V^k$, $\partial^2_{x^k x^k}\tilde{A} = 0$, and
$\sum_{k=1}^L \alpha_k \partial_{x^k}\tilde{A} + \frac{1}{2}\sum_{k=1}^L
x^k(1-x^k)\partial^2_{x^k x^k}\tilde{A} + \frac{1}{2}\sum_{k=1}^L
x^k(1-x^k)(\partial_{x^k}\tilde{A})^2 = \tilde{\phi}(x; \vartheta)$. -/
theorem coupled_itoGirsanov_generator_identity
    (hSymm : ∀ k l, k ≠ l → p.epistasisCoeff k l = p.epistasisCoeff l k) (x : Fin L → ℝ) :
    (∀ k : Fin L,
      HasDerivAt (fun u : ℝ ↦ p.antideriv (Function.update x k u)) (p.selectionGrad x k) (x k)) ∧
    (∀ k : Fin L, HasDerivAt (fun _ : ℝ ↦ p.selectionGrad x k) 0 (x k)) ∧
    (∑ k : Fin L, neutralDrift (p.θa k) (p.θA k) (x k) * p.selectionGrad x k) +
      (1 / 2) * (∑ k : Fin L, x k * (1 - x k) * (0 : ℝ)) +
      (1 / 2) * (∑ k : Fin L, x k * (1 - x k) * (p.selectionGrad x k) ^ 2) =
      p.potential x := by
  refine ⟨p.hasDerivAt_antideriv_update hSymm x, fun k ↦ hasDerivAt_const (x k) _, ?_⟩
  simp only [potential_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

end CoupledWFParams

/-! ### 3. Product Neutral Density, SAM Estimator, and Coupled Likelihood (Section 5) -/

/-- Single-locus Beta–Binomial neutral transition density summand at ancestor count $m \in
\mathbb{N}$:
$\sum_{l=0}^m \binom{m}{l} x^l (1 - x)^{m - l} \mathcal{D}_{\theta_a + l, \theta_A + m - l}(y)$.
-/
noncomputable def neutralSampleDensity (θa θA x y : ℝ) (m : ℕ) : ℝ :=
  ∑ l ∈ Finset.range (m + 1),
    (Nat.choose m l : ℝ) * x ^ l * (1 - x) ^ (m - l) *
      ProbabilityTheory.betaPDFReal (θa + (l : ℝ)) (θA + ((m - l : ℕ) : ℝ)) y

theorem neutralSampleDensity_def (θa θA x y : ℝ) (m : ℕ) :
    neutralSampleDensity θa θA x y m =
      ∑ l ∈ Finset.range (m + 1),
        (Nat.choose m l : ℝ) * x ^ l * (1 - x) ^ (m - l) *
          ProbabilityTheory.betaPDFReal (θa + (l : ℝ)) (θA + ((m - l : ℕ) : ℝ)) y := rfl

@[simp, grind =]
theorem neutralSampleDensity_apply (θa θA x y : ℝ) (m : ℕ) :
    neutralSampleDensity θa θA x y m =
      ∑ l ∈ Finset.range (m + 1),
        (Nat.choose m l : ℝ) * x ^ l * (1 - x) ^ (m - l) *
          ProbabilityTheory.betaPDFReal (θa + (l : ℝ)) (θA + ((m - l : ℕ) : ℝ)) y := rfl

private lemma betaPDFReal_nonneg {α β y : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 ≤ ProbabilityTheory.betaPDFReal α β y := by
  by_cases hy : 0 < y ∧ y < 1
  · exact (ProbabilityTheory.betaPDFReal_pos hy.1 hy.2 hα hβ).le
  · rw [ProbabilityTheory.betaPDFReal, ite_eq_right_iff.mpr fun h ↦ absurd h hy]

/-- Nonnegativity of `neutralSampleDensity` for $x \in [0, 1]$ and $\theta_a, \theta_A > 0$. -/
theorem neutralSampleDensity_nonneg {θa θA x : ℝ} (hθa : 0 < θa) (hθA : 0 < θA)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) (m : ℕ) :
    0 ≤ neutralSampleDensity θa θA x y m := by
  rw [neutralSampleDensity_apply]
  refine Finset.sum_nonneg fun l _ ↦ ?_
  refine mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.1 l))
    (pow_nonneg (sub_nonneg.mpr hx.2) (m - l))) ?_
  exact betaPDFReal_nonneg (by positivity) (by positivity)

/-- Joint product neutral density $\tilde{p}(x, y; t) = \prod_{k=1}^L p_k(x^k, y^k; t)$
(Section 5, item iii). -/
noncomputable def coupledNeutralProductDensity {L : ℕ} (p0 : Fin L → ℝ) : ℝ :=
  ∏ k : Fin L, p0 k

theorem coupledNeutralProductDensity_def {L : ℕ} (p0 : Fin L → ℝ) :
    coupledNeutralProductDensity p0 = ∏ k : Fin L, p0 k := rfl

@[simp, grind =]
theorem coupledNeutralProductDensity_apply {L : ℕ} (p0 : Fin L → ℝ) :
    coupledNeutralProductDensity p0 = ∏ k : Fin L, p0 k := rfl

/-- Single-replicate product neutral density estimator
$\tilde{p}(M^j, x, y; t) = \prod_{k=1}^L p_k(M^{jk}, x^k, y^k; t)$. -/
noncomputable def coupledNeutralSingleSample {L : ℕ} (p : CoupledWFParams L)
    (x y : Fin L → ℝ) (m : Fin L → ℕ) : ℝ :=
  ∏ k : Fin L, neutralSampleDensity (p.θa k) (p.θA k) (x k) (y k) (m k)

theorem coupledNeutralSingleSample_def {L : ℕ} (p : CoupledWFParams L)
    (x y : Fin L → ℝ) (m : Fin L → ℕ) :
    coupledNeutralSingleSample p x y m =
      ∏ k : Fin L, neutralSampleDensity (p.θa k) (p.θA k) (x k) (y k) (m k) := rfl

@[simp, grind =]
theorem coupledNeutralSingleSample_apply {L : ℕ} (p : CoupledWFParams L)
    (x y : Fin L → ℝ) (m : Fin L → ℕ) :
    coupledNeutralSingleSample p x y m =
      ∏ k : Fin L, neutralSampleDensity (p.θa k) (p.θA k) (x k) (y k) (m k) := rfl

/-- Nonnegativity of `coupledNeutralSingleSample` for $x \in [0, 1]^L$. -/
theorem coupledNeutralSingleSample_nonneg {L : ℕ} (p : CoupledWFParams L)
    {x : Fin L → ℝ} (hx : ∀ k, x k ∈ Set.Icc (0 : ℝ) 1) (y : Fin L → ℝ) (m : Fin L → ℕ) :
    0 ≤ coupledNeutralSingleSample p x y m :=
  Finset.prod_nonneg fun k _ ↦
    neutralSampleDensity_nonneg (p.θa_pos k) (p.θA_pos k) (hx k) (y k) (m k)

/-- $N$-replicate Monte Carlo estimator
$\tilde{p}(M, x, y; t) = \frac{1}{N}\sum_{j=1}^N \tilde{p}(M^j, x, y; t)$ (Section 5, item iii).
-/
noncomputable def coupledNeutralProductEstimator {L : ℕ} (p : CoupledWFParams L)
    (x y : Fin L → ℝ) (N : ℕ) (M : Fin N → Fin L → ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, coupledNeutralSingleSample p x y (M j)

theorem coupledNeutralProductEstimator_def {L : ℕ} (p : CoupledWFParams L)
    (x y : Fin L → ℝ) (N : ℕ) (M : Fin N → Fin L → ℕ) :
    coupledNeutralProductEstimator p x y N M =
      (N : ℝ)⁻¹ * ∑ j : Fin N, coupledNeutralSingleSample p x y (M j) := rfl

@[simp, grind =]
theorem coupledNeutralProductEstimator_apply {L : ℕ} (p : CoupledWFParams L)
    (x y : Fin L → ℝ) (N : ℕ) (M : Fin N → Fin L → ℕ) :
    coupledNeutralProductEstimator p x y N M =
      (N : ℝ)⁻¹ * ∑ j : Fin N, coupledNeutralSingleSample p x y (M j) := rfl

/-- **Unbiasedness of `coupledNeutralSingleSample` (Section 5, item iii)**: under coordinate
independence (`iIndepFun`) and locus-wise unbiasedness, the product estimator has expectation
$\tilde{p}(x, y; t) = \prod_{k=1}^L p_0(k)$. -/
theorem integral_coupledNeutralSingleSample_eq_prod {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (p : CoupledWFParams L) (x y p0 : Fin L → ℝ)
    (M₀ : Ω → Fin L → ℕ)
    (hindep : iIndepFun (fun k ω ↦ M₀ ω k) μ)
    (hint : ∀ k : Fin L,
      Integrable (fun ω ↦ neutralSampleDensity (p.θa k) (p.θA k) (x k) (y k) (M₀ ω k)) μ)
    (hunbiased : ∀ k : Fin L,
      (∫ ω, neutralSampleDensity (p.θa k) (p.θA k) (x k) (y k) (M₀ ω k) ∂μ) = p0 k) :
    (∫ ω, coupledNeutralSingleSample p x y (M₀ ω) ∂μ) = coupledNeutralProductDensity p0 := by
  simp only [coupledNeutralSingleSample_apply, coupledNeutralProductDensity_apply]
  have hindep_dens :
      iIndepFun (fun k ω ↦ neutralSampleDensity (p.θa k) (p.θA k) (x k) (y k) (M₀ ω k)) μ :=
    hindep.comp (fun k m ↦ neutralSampleDensity (p.θa k) (p.θA k) (x k) (y k) m)
      (fun _ ↦ measurable_of_countable _)
  have hprod_fn :
      (fun ω ↦ ∏ k, neutralSampleDensity (p.θa k) (p.θA k) (x k) (y k) (M₀ ω k)) =
        ∏ k, fun ω ↦ neutralSampleDensity (p.θa k) (p.θA k) (x k) (y k) (M₀ ω k) := by
    ext ω
    simp
  rw [hprod_fn, hindep_dens.integral_prod_eq_prod_integral (fun k ↦ (hint k).aestronglyMeasurable)]
  exact Finset.prod_congr rfl fun k _ ↦ hunbiased k

/-- **Unbiasedness of the $N$-replicate product estimator `coupledNeutralProductEstimator`** for
$1 \le N$ identically distributed draws $M_0, \dots, M_{N-1}$. -/
theorem integral_coupledNeutralProductEstimator_eq_prod {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (p : CoupledWFParams L) (x y p0 : Fin L → ℝ)
    {N : ℕ} (hN : 1 ≤ N) (M : Fin N → Ω → Fin L → ℕ)
    (hindep : iIndepFun (fun k ω ↦ M ⟨0, hN⟩ ω k) μ)
    (hident : ∀ j : Fin N, IdentDistrib (M j) (M ⟨0, hN⟩) μ μ)
    (hint0 : Integrable (fun ω ↦ coupledNeutralSingleSample p x y (M ⟨0, hN⟩ ω)) μ)
    (hint : ∀ k : Fin L,
      Integrable
        (fun ω ↦ neutralSampleDensity (p.θa k) (p.θA k) (x k) (y k) (M ⟨0, hN⟩ ω k)) μ)
    (hunbiased : ∀ k : Fin L,
      (∫ ω, neutralSampleDensity (p.θa k) (p.θA k) (x k) (y k) (M ⟨0, hN⟩ ω k) ∂μ) = p0 k) :
    (∫ ω, coupledNeutralProductEstimator p x y N (fun j ↦ M j ω) ∂μ) =
      coupledNeutralProductDensity p0 := by
  have hmeas_single : Measurable (coupledNeutralSingleSample p x y) :=
    measurable_of_countable _
  have hint_j : ∀ j : Fin N, Integrable (fun ω ↦ coupledNeutralSingleSample p x y (M j ω)) μ :=
    fun j ↦ ((hident j).comp hmeas_single).integrable_iff.mpr hint0
  have hint_finset : ∀ s : Finset (Fin N),
      Integrable (fun ω ↦ ∑ j ∈ s, coupledNeutralSingleSample p x y (M j ω)) μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact integrable_zero _ _ _
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hint_j a).add ih
  have hint_eq_sum : ∀ s : Finset (Fin N),
      (∫ ω, ∑ j ∈ s, coupledNeutralSingleSample p x y (M j ω) ∂μ) =
        ∑ j ∈ s, ∫ ω, coupledNeutralSingleSample p x y (M j ω) ∂μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hint_j a) (hint_finset s), ih]
  simp only [coupledNeutralProductEstimator_apply]
  rw [integral_const_mul, hint_eq_sum Finset.univ]
  have heach : ∀ j : Fin N,
      (∫ ω, coupledNeutralSingleSample p x y (M j ω) ∂μ) = coupledNeutralProductDensity p0 := by
    intro j
    change (∫ ω, (coupledNeutralSingleSample p x y ∘ M j) ω ∂μ) = coupledNeutralProductDensity p0
    rw [((hident j).comp hmeas_single).integral_eq]
    exact integral_coupledNeutralSingleSample_eq_prod p x y p0 (M ⟨0, hN⟩) hindep hint hunbiased
  simp only [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hN_ne]

/-- Single-replicate multidimensional SAM estimator
$\tilde{a}(\Upsilon^j, \tilde{\omega}, x, y; \vartheta) = \prod_{i=1}^{\tilde{K}^j}\left(1 -
\frac{\tilde{\phi}(\tilde{\omega}_{t_i}; \vartheta) -
\tilde{\phi}^-(\vartheta)}{\tilde{\phi}^+(\vartheta) - \tilde{\phi}^-(\vartheta)}\right)$
(Section 5, item iv). -/
noncomputable def coupledSAMSingleEstimator {L : ℕ} (p : CoupledWFParams L)
    (phiLower phiUpper : ℝ) (K : ℕ) (τ : Fin K → ℝ) (ω : ℝ → Fin L → ℝ) : ℝ :=
  ∏ i : Fin K,
    (1 - (p.potential (ω (τ i)) - phiLower) / (phiUpper - phiLower))

theorem coupledSAMSingleEstimator_def {L : ℕ} (p : CoupledWFParams L)
    (phiLower phiUpper : ℝ) (K : ℕ) (τ : Fin K → ℝ) (ω : ℝ → Fin L → ℝ) :
    coupledSAMSingleEstimator p phiLower phiUpper K τ ω =
      ∏ i : Fin K,
        (1 - (p.potential (ω (τ i)) - phiLower) / (phiUpper - phiLower)) := rfl

@[simp, grind =]
theorem coupledSAMSingleEstimator_apply {L : ℕ} (p : CoupledWFParams L)
    (phiLower phiUpper : ℝ) (K : ℕ) (τ : Fin K → ℝ) (ω : ℝ → Fin L → ℝ) :
    coupledSAMSingleEstimator p phiLower phiUpper K τ ω =
      ∏ i : Fin K,
        (1 - (p.potential (ω (τ i)) - phiLower) / (phiUpper - phiLower)) := rfl

/-- Nonnegativity $0 \le \tilde{a}(\Upsilon^j, \tilde{\omega}, x, y; \vartheta)$ whenever
$\tilde{\phi}^- \le \tilde{\phi}(\tilde{\omega}_{\tau_i}) \le \tilde{\phi}^+$. -/
theorem coupledSAMSingleEstimator_nonneg {L : ℕ} (p : CoupledWFParams L)
    {phiLower phiUpper : ℝ} (K : ℕ) (τ : Fin K → ℝ) (ω : ℝ → Fin L → ℝ)
    (hbounds : ∀ i : Fin K,
      phiLower ≤ p.potential (ω (τ i)) ∧ p.potential (ω (τ i)) ≤ phiUpper) :
    0 ≤ coupledSAMSingleEstimator p phiLower phiUpper K τ ω := by
  rw [coupledSAMSingleEstimator_apply]
  refine Finset.prod_nonneg fun i _ ↦ ?_
  have hle : (p.potential (ω (τ i)) - phiLower) / (phiUpper - phiLower) ≤ 1 := by
    rcases eq_or_lt_of_le ((hbounds i).1.trans (hbounds i).2) with heq | hlt
    · simp [← heq]
    · rw [div_le_one (sub_pos.mpr hlt)]
      exact sub_le_sub_right (hbounds i).2 _
  linarith

/-- Unit upper bound $\tilde{a}(\Upsilon^j, \tilde{\omega}, x, y; \vartheta) \le 1$ whenever
$\tilde{\phi}^- \le \tilde{\phi}(\tilde{\omega}_{\tau_i}) \le \tilde{\phi}^+$. -/
theorem coupledSAMSingleEstimator_le_one {L : ℕ} (p : CoupledWFParams L)
    {phiLower phiUpper : ℝ} (K : ℕ) (τ : Fin K → ℝ) (ω : ℝ → Fin L → ℝ)
    (hbounds : ∀ i : Fin K,
      phiLower ≤ p.potential (ω (τ i)) ∧ p.potential (ω (τ i)) ≤ phiUpper) :
    coupledSAMSingleEstimator p phiLower phiUpper K τ ω ≤ 1 := by
  rw [coupledSAMSingleEstimator_apply]
  refine Finset.prod_le_one₀ (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · have hle : (p.potential (ω (τ i)) - phiLower) / (phiUpper - phiLower) ≤ 1 := by
      rcases eq_or_lt_of_le ((hbounds i).1.trans (hbounds i).2) with heq | hlt
      · simp [← heq]
      · rw [div_le_one (sub_pos.mpr hlt)]
        exact sub_le_sub_right (hbounds i).2 _
    linarith
  · have hnonneg : 0 ≤ (p.potential (ω (τ i)) - phiLower) / (phiUpper - phiLower) :=
      div_nonneg (sub_nonneg.mpr (hbounds i).1)
        (sub_nonneg.mpr ((hbounds i).1.trans (hbounds i).2))
    linarith

/-- $N$-replicate multidimensional SAM estimator
$\tilde{a}(\Upsilon, \tilde{\omega}, x, y; \vartheta) = \frac{1}{N}\sum_{j=1}^N
\tilde{a}(\Upsilon^j, \tilde{\omega}^j, x, y; \vartheta)$. -/
noncomputable def coupledSAMEstimator {L : ℕ} (p : CoupledWFParams L)
    (phiLower phiUpper : ℝ) (N : ℕ) (K : Fin N → ℕ)
    (τ : ∀ j : Fin N, Fin (K j) → ℝ) (ω : Fin N → ℝ → Fin L → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, coupledSAMSingleEstimator p phiLower phiUpper (K j) (τ j) (ω j)

theorem coupledSAMEstimator_def {L : ℕ} (p : CoupledWFParams L)
    (phiLower phiUpper : ℝ) (N : ℕ) (K : Fin N → ℕ)
    (τ : ∀ j : Fin N, Fin (K j) → ℝ) (ω : Fin N → ℝ → Fin L → ℝ) :
    coupledSAMEstimator p phiLower phiUpper N K τ ω =
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        coupledSAMSingleEstimator p phiLower phiUpper (K j) (τ j) (ω j) := rfl

@[simp, grind =]
theorem coupledSAMEstimator_apply {L : ℕ} (p : CoupledWFParams L)
    (phiLower phiUpper : ℝ) (N : ℕ) (K : Fin N → ℕ)
    (τ : ∀ j : Fin N, Fin (K j) → ℝ) (ω : Fin N → ℝ → Fin L → ℝ) :
    coupledSAMEstimator p phiLower phiUpper N K τ ω =
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        coupledSAMSingleEstimator p phiLower phiUpper (K j) (τ j) (ω j) := rfl

/-- Single-interval unbiased likelihood estimator:
$L^i(\Lambda, \vartheta) = \exp\big(\tilde{A}(y; \vartheta) - \tilde{A}(x; \vartheta) -
t\tilde{\phi}^-(\vartheta)\big)\,\tilde{p}(M, x, y, t)\,\tilde{a}(\Upsilon, \tilde{\omega}, x,
y; \vartheta)$. -/
noncomputable def coupledIntervalLikelihood {L : ℕ} (p : CoupledWFParams L)
    (phiLower phiUpper t : ℝ) (x y : Fin L → ℝ)
    (N : ℕ) (M : Fin N → Fin L → ℕ)
    (K : Fin N → ℕ) (τ : ∀ j : Fin N, Fin (K j) → ℝ)
    (ω : Fin N → ℝ → Fin L → ℝ) : ℝ :=
  Real.exp (p.antideriv y - p.antideriv x - t * phiLower) *
    coupledNeutralProductEstimator p x y N M *
    coupledSAMEstimator p phiLower phiUpper N K τ ω

theorem coupledIntervalLikelihood_def {L : ℕ} (p : CoupledWFParams L)
    (phiLower phiUpper t : ℝ) (x y : Fin L → ℝ)
    (N : ℕ) (M : Fin N → Fin L → ℕ)
    (K : Fin N → ℕ) (τ : ∀ j : Fin N, Fin (K j) → ℝ)
    (ω : Fin N → ℝ → Fin L → ℝ) :
    coupledIntervalLikelihood p phiLower phiUpper t x y N M K τ ω =
      Real.exp (p.antideriv y - p.antideriv x - t * phiLower) *
        coupledNeutralProductEstimator p x y N M *
        coupledSAMEstimator p phiLower phiUpper N K τ ω := rfl

@[simp, grind =]
theorem coupledIntervalLikelihood_apply {L : ℕ} (p : CoupledWFParams L)
    (phiLower phiUpper t : ℝ) (x y : Fin L → ℝ)
    (N : ℕ) (M : Fin N → Fin L → ℕ)
    (K : Fin N → ℕ) (τ : ∀ j : Fin N, Fin (K j) → ℝ)
    (ω : Fin N → ℝ → Fin L → ℝ) :
    coupledIntervalLikelihood p phiLower phiUpper t x y N M K τ ω =
      Real.exp (p.antideriv y - p.antideriv x - t * phiLower) *
        coupledNeutralProductEstimator p x y N M *
        coupledSAMEstimator p phiLower phiUpper N K τ ω := rfl

/-- **Unbiasedness of `coupledIntervalLikelihood`**: under
independence (`IndepFun`) between the neutral ancestor-count estimator and the SAM acceptance
estimator, the expectation factorizes as
$\exp\big(\tilde{A}(y; \vartheta) - \tilde{A}(x; \vartheta) -
t\tilde{\phi}^-(\vartheta)\big)\,\tilde{p}(x, y; t)\,\tilde{a}(x, y; \vartheta)$. -/
theorem integral_coupledIntervalLikelihood_eq {L : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (p : CoupledWFParams L) (phiLower phiUpper t : ℝ)
    (x y p0 : Fin L → ℝ) (aAccept : ℝ)
    {N : ℕ} (M : Ω → Fin N → Fin L → ℕ)
    (K : Ω → Fin N → ℕ) (τ : ∀ ω : Ω, ∀ j : Fin N, Fin (K ω j) → ℝ)
    (ωPath : Ω → Fin N → ℝ → Fin L → ℝ)
    (hindep : IndepFun
      (fun ω ↦ coupledNeutralProductEstimator p x y N (M ω))
      (fun ω ↦ coupledSAMEstimator p phiLower phiUpper N (K ω) (τ ω) (ωPath ω)) μ)
    (hmeas_p : AEStronglyMeasurable
      (fun ω ↦ coupledNeutralProductEstimator p x y N (M ω)) μ)
    (hmeas_a : AEStronglyMeasurable
      (fun ω ↦ coupledSAMEstimator p phiLower phiUpper N (K ω) (τ ω) (ωPath ω)) μ)
    (hp_unbiased :
      (∫ ω, coupledNeutralProductEstimator p x y N (M ω) ∂μ) =
        coupledNeutralProductDensity p0)
    (ha_unbiased :
      (∫ ω, coupledSAMEstimator p phiLower phiUpper N (K ω) (τ ω) (ωPath ω) ∂μ) = aAccept) :
    (∫ ω, coupledIntervalLikelihood p phiLower phiUpper t x y N (M ω) (K ω) (τ ω) (ωPath ω) ∂μ) =
      Real.exp (p.antideriv y - p.antideriv x - t * phiLower) *
        coupledNeutralProductDensity p0 * aAccept := by
  have hprod :
      (∫ ω, coupledNeutralProductEstimator p x y N (M ω) *
        coupledSAMEstimator p phiLower phiUpper N (K ω) (τ ω) (ωPath ω) ∂μ) =
      (∫ ω, coupledNeutralProductEstimator p x y N (M ω) ∂μ) *
        (∫ ω, coupledSAMEstimator p phiLower phiUpper N (K ω) (τ ω) (ωPath ω) ∂μ) :=
    hindep.integral_mul_eq_mul_integral hmeas_p hmeas_a
  simp only [coupledIntervalLikelihood_apply, mul_assoc]
  rw [integral_const_mul, ← mul_assoc]
  have hmul :
      (∫ ω, coupledNeutralProductEstimator p x y N (M ω) *
        coupledSAMEstimator p phiLower phiUpper N (K ω) (τ ω) (ωPath ω) ∂μ) =
      coupledNeutralProductDensity p0 * aAccept := by
    rw [hprod, hp_unbiased, ha_unbiased]
  rw [hmul, ← mul_assoc]

/-- **Strong consistency of the multidimensional coupled Wright–Fisher MC-MLE (Section 5)**:
on any compact subset $\Theta$ of a metric parameter space $P$, given i.i.d. Monte Carlo draws
$Z : \mathbb{N} \to \Omega \to E$, a Lipschitz criterion $f : E \to P \to \mathbb{R}$ with
integrable envelope $\mathrm{env}$, strict KL-identifiability at $\vartheta^* \in \Theta$, and
empirical MC-MLE sequence $\hat{\vartheta}_N$, the empirical criterion converges uniformly on
$\Theta$ almost surely and $\hat{\vartheta}_N(\omega) \to \vartheta^*$ almost surely. -/
theorem coupled_mcMLE_strong_consistency {Ω E P : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    {μ : Measure Ω} [MetricSpace P] {Θ : Set P} {Z : ℕ → Ω → E} {f : E → P → ℝ}
    {env : E → ℝ} {ϑStar : P} {ϑHat : ℕ → Ω → P}
    (hΘ : IsCompact Θ)
    (hindep : Pairwise fun i j ↦ IndepFun (Z i) (Z j) μ)
    (hident_dist : ∀ k, IdentDistrib (Z k) (Z 0) μ μ)
    (henv_nonneg : ∀ e, 0 ≤ env e)
    (hf_lip : ∀ e, ∀ ϑ₁ ∈ Θ, ∀ ϑ₂ ∈ Θ, |f e ϑ₁ - f e ϑ₂| ≤ env e * dist ϑ₁ ϑ₂)
    (hf_meas : ∀ ϑ ∈ Θ, Measurable (fun e ↦ f e ϑ))
    (henv_meas : Measurable env)
    (hf_int : ∀ ϑ ∈ Θ, Integrable (fun ω ↦ f (Z 0 ω) ϑ) μ)
    (henv_int : Integrable (fun ω ↦ env (Z 0 ω)) μ)
    (hQ_cont : ContinuousOn (fun ϑ ↦ ∫ ω', f (Z 0 ω') ϑ ∂μ) Θ)
    (hkl : IsKLIdentifiableOn Θ (fun ϑ ↦ ∫ ω', f (Z 0 ω') ϑ ∂μ) ϑStar)
    (hmax : ∀ᵐ ω ∂μ, ∀ᶠ N in atTop,
      IsEmpiricalMaximizerOn Θ
        (sampleAvgCriterion (fun k ω' ϑ ↦ f (Z k ω') ϑ) N ω) (ϑHat N ω)) :
    (∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ N in atTop, ∀ ϑ ∈ Θ,
      |sampleAvgCriterion (fun k ω' ϑ ↦ f (Z k ω') ϑ) N ω ϑ -
        ∫ ω', f (Z 0 ω') ϑ ∂μ| < ε) ∧
    (∀ᵐ ω ∂μ, Tendsto (fun N ↦ ϑHat N ω) atTop (𝓝 ϑStar)) := by
  have hunif := ae_uniform_tendsto_sampleAvgCriterion_of_iid hΘ hindep hident_dist
    henv_nonneg hf_lip hf_meas henv_meas hf_int henv_int
  exact ⟨hunif, ae_tendsto_of_ae_uniform_tendsto_of_isEmpiricalMaximizerOn
    hΘ hQ_cont hkl hunif hmax⟩

end Papers.arxiv_2303_05390
