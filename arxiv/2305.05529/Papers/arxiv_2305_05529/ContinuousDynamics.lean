module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lezhi Tan, Jianfeng Lu, "Accelerate
   Langevin Sampling with Birth-Death Process and Exploration Component", arXiv:2305.05529 (v2),
   https://arxiv.org/abs/2305.05529. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05529.DissipationBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Continuous-Time BDEC Solutions and Exponential Convergence Theorems

This module formalizes under standard Lean axioms the classical PDE solution structure
`BDECSolution` and the exponential convergence results from Sections 3.1–3.2 of
`main.tex` (`arXiv:2305.05529v2`) and `BDEC.tex`
(`arXiv:2305.05529v1`) on `EuclideanSpace ℝ (Fin d)`:

1. **Classical BDEC solution trajectories**: `BDECSolution` directly couples the sampler density
   $\rho_t$ and explored support $\Omega_t$ to the continuous-time BDEC PDE (`pde_density`,
   Eq. (6)), target Gibbs relation $\nabla \pi = -\pi \nabla V$, dominated differentiation under
   the integral sign (`D_dom_bound`), Gauss–Green zero-flux boundary condition
   (`gaussGreen_zeroFlux`), and minimum-ratio attainment (`minimizer`). Both
   $D_t = \chi^2(\rho_t \| \pi)$ and $G_t = \inf_{\Omega_t} (\rho_t / \pi)$ are canonical
   definitions (`BDECSolution.D` and `BDECSolution.G`).
2. **Derived PDE dissipation & Danskin minimum-ratio inequalities**:
   `BDECSolution.hasDerivAt_D`, `BDECSolution.deriv_D_eq`, `BDECSolution.D_continuousOn`,
   `BDECSolution.deriv_D_le`, `BDECSolution.eucGrad_g_minimizer_eq_zero`,
   `BDECSolution.eucLaplacian_g_minimizer_nonneg`, `BDECSolution.deriv_G_eq_bdecRelativeRHS`,
   `BDECSolution.deriv_G_ge`, `BDECSolution.one_le_meanRelativeDensitySq`, and
   `BDECSolution.deriv_G_ge_logistic`.
3. **Exponential convergence theorems**: `min_ratio_ge_one_sub_exp` (`v2` Lemma 3.3 part 1;
   `v1` Eq. (19)), `min_ratio_ge_exp_neg` (`v2` Lemma 3.3 part 2),
   `min_ratio_logistic_lower_bound` (`v2` Lemma 3.4), `chiSqDivergence_local_exponential_decay`
   (`v1` sharp Theorem 1 / Eq. (20)), `chiSqDivergence_asymptotic_exponential_decay` (`v1`
   Corollary 1 / Eq. (13)), `chiSqDivergence_theorem_main_asymptotic` (`v2` Theorem 3.5 part 2),
   `not_theorem_main_bound1_without_const_of_pos` (refuting the constantless bound in `v2`
   Theorem 3.5 part 1), `chiSqDivergence_decay_of_tau2_eq_zero` (`v1` sharp Remark 1.4), and
   `chiSqDivergence_asymptotic_decay_of_tau2_eq_zero` /
   `chiSqDivergence_asymptotic_decay_of_tau2_eq_zero_of_full_support` (`v2` Remark 3.6).

## Source correspondence

Corresponds to Section 3.1–3.2 (`\label{sec:mainresults}`, lines 396–668)
and Appendix A (`\label{ap_sec:proof_lem}`, lines 997–1093) of `main.tex` (`arXiv:2305.05529v2`),
and to Section 3.1–3.2 (`\label{sec:mainresults}`, lines 396–605) of
`BDEC.tex` (`arXiv:2305.05529v1`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set TauCeti Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_05529

local notation:max "Euc" d:max => EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

private lemma setIntegral_eq_of_subset_of_eq_zero_diff {Ω Ω_t : Set (Euc d)} {f : Euc d → ℝ}
    (hΩ : MeasurableSet Ω) (hΩ_t : MeasurableSet Ω_t) (hsub : Ω_t ⊆ Ω)
    (hzero : ∀ x ∈ Ω \ Ω_t, f x = 0) :
    ∫ x in Ω, f x ∂volume = ∫ x in Ω_t, f x ∂volume := by
  rw [← integral_indicator hΩ, ← integral_indicator hΩ_t]
  congr 1; ext x
  by_cases hx_t : x ∈ Ω_t
  · rw [indicator_of_mem (hsub hx_t), indicator_of_mem hx_t]
  · rw [indicator_of_notMem hx_t]
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx, hzero x ⟨hx, hx_t⟩]
    · rw [indicator_of_notMem hx]

/-! ### 1. Classical BDEC Solution Trajectory Structure -/

/-- Classical solution trajectory $(\rho_t, \hat{\rho}_t, \Omega_t)_{t \ge 0}$ of the
continuous-time BDEC PDE (Eq. (6)) on an open target support $\Omega \subseteq \mathbb{R}^d$. -/
structure BDECSolution (d : ℕ) where
  /-- Open support domain $\Omega \subseteq \mathbb{R}^d$ of the target density $\pi$. -/
  Ω : Set (Euc d)
  /-- Openness of the target support $\Omega$. -/
  isOpen_Ω : IsOpen Ω
  /-- Target potential function $V : \mathbb{R}^d \to \mathbb{R}$. -/
  V : Euc d → ℝ
  /-- Target probability density $\pi : \mathbb{R}^d \to \mathbb{R}$. -/
  π : Euc d → ℝ
  /-- Strict positivity of $\pi$ on its support $\Omega$. -/
  π_pos : ∀ x ∈ Ω, 0 < π x
  /-- $C^2$ regularity of the target density $\pi$ on $\Omega$. -/
  π_contDiffAt : ∀ x ∈ Ω, ContDiffAt ℝ 2 π x
  /-- Gibbs gradient identity $\nabla \pi(x) = -\pi(x) \nabla V(x)$ on $\Omega$. -/
  π_gibbs_grad : ∀ x ∈ Ω, eucGrad π x = -π x • eucGrad V x
  /-- Integrability of $\pi$ on $\Omega$. -/
  π_integrableOn : IntegrableOn π Ω volume
  /-- Normalization $\int_\Omega \pi(x)\,dx = 1$. -/
  π_mass : ∫ x in Ω, π x ∂volume = 1
  /-- Birth–death step frequency parameter $\tau_1$. -/
  τ₁ : ℝ
  /-- Metropolis–Hastings step frequency parameter $\tau_2$. -/
  τ₂ : ℝ
  /-- Nonnegativity of $\tau_1$. -/
  τ₁_nonneg : 0 ≤ τ₁
  /-- Nonnegativity of $\tau_2$. -/
  τ₂_nonneg : 0 ≤ τ₂
  /-- Time-indexed open explored support $\Omega_t = \mathrm{supp}(\rho_t)$ for $t \ge 0$. -/
  Ω_t : ℝ → Set (Euc d)
  /-- Openness of $\Omega_t$ at each time $t \ge 0$. -/
  isOpen_Ω_t : ∀ t ≥ 0, IsOpen (Ω_t t)
  /-- Absolute continuity support inclusion $\Omega_t \subseteq \Omega$ for $t \ge 0$. -/
  Ω_t_subset : ∀ t ≥ 0, Ω_t t ⊆ Ω
  /-- Monotonic expansion of the explored region. -/
  Ω_t_mono : ∀ s t, 0 ≤ s → s ≤ t → Ω_t s ⊆ Ω_t t
  /-- Strict positivity of the exploration rate $Z_t = \int_{\Omega_t} \pi(x)\,dx > 0$. -/
  explorationRate_pos : ∀ t ≥ 0, 0 < explorationRate (Ω_t t) π
  /-- Time-indexed sampler density $\rho_t : \mathbb{R}^d \to \mathbb{R}$. -/
  ρ : ℝ → Euc d → ℝ
  /-- Time-indexed proposal density $\hat{\rho}_t : \mathbb{R}^d \to \mathbb{R}$. -/
  ρHat : ℝ → Euc d → ℝ
  /-- Vanishing of $\rho_t$ on $\Omega \setminus \Omega_t$. -/
  ρ_zero_outside : ∀ t ≥ 0, ∀ x ∈ Ω \ Ω_t t, ρ t x = 0
  /-- Nonnegativity of $\rho_t$ on $\Omega_t$. -/
  ρ_nonneg : ∀ t ≥ 0, ∀ x ∈ Ω_t t, 0 ≤ ρ t x
  /-- Integrability of $\rho_t$ on $\Omega$. -/
  ρ_integrableOn : ∀ t ≥ 0, IntegrableOn (ρ t) Ω volume
  /-- Normalization $\int_{\Omega_t} \rho_t(x)\,dx = 1$. -/
  ρ_mass : ∀ t ≥ 0, ∫ x in Ω_t t, ρ t x ∂volume = 1
  /-- Nonnegativity of the proposal density $\hat{\rho}_t$ on $\Omega$. -/
  ρHat_nonneg : ∀ t ≥ 0, ∀ x ∈ Ω, 0 ≤ ρHat t x
  /-- Spatial $C^2$ regularity of $\rho_t$ on $\Omega$ for each $t \ge 0$. -/
  ρ_contDiffAt_space : ∀ t ≥ 0, ∀ x ∈ Ω, ContDiffAt ℝ 2 (ρ t) x
  /-- Continuous-time BDEC PDE satisfied by $\rho_t$ for $t \ge 0$ on $\Omega$ (Eq. (6)). -/
  pde_density : ∀ t ≥ 0, ∀ x ∈ Ω,
    HasDerivWithinAt (fun s ↦ ρ s x)
      (bdecDensityRHS V π Ω (Ω_t t) τ₁ τ₂ (ρ t) (ρHat t) x) (Ici 0) t
  /-- Local integrable domination bound justifying differentiation under the integral sign in
  $\frac{d}{dt} \int_\Omega \frac{\rho_t^2}{\pi}\,dx$ and continuity at $t = 0$. -/
  D_dom_bound : ∀ t ≥ 0, ∃ δ > 0, ∃ bound : Euc d → ℝ, IntegrableOn bound Ω volume ∧
    ∀ x ∈ Ω, ∀ u ∈ Ici 0 ∩ ball t δ,
      ‖2 * relativeDensity π (ρ u) x *
        bdecDensityRHS V π Ω (Ω_t u) τ₁ τ₂ (ρ u) (ρHat u) x‖ ≤ bound x
  /-- Second-moment integrability of the relative density $g_t = \rho_t / \pi$ on $\Omega$. -/
  g_sq_integrableOn : ∀ t ≥ 0, IntegrableOn (fun x ↦ (relativeDensity π (ρ t) x) ^ 2 * π x) Ω
    volume
  /-- Cubic centered integrability of the relative density $g_t = \rho_t / \pi$ on $\Omega_t$. -/
  g_cube_integrableOn : ∀ t ≥ 0,
    IntegrableOn (fun x ↦ (relativeDensity π (ρ t) x -
      meanRelativeDensitySq (Ω_t t) π (relativeDensity π (ρ t))) *
      (relativeDensity π (ρ t) x) ^ 2 * π x) (Ω_t t) volume
  /-- Integrability of the weighted Dirichlet density $\pi \|\nabla g_t\|^2$ on $\Omega_t$. -/
  dirichlet_integrableOn : ∀ t ≥ 0,
    IntegrableOn (fun x ↦ π x * ‖eucGrad (relativeDensity π (ρ t)) x‖ ^ 2) (Ω_t t) volume
  /-- Integrability of the boundary-flux divergence $\nabla \cdot (\pi g_t \nabla g_t)$ on
  $\Omega_t$. -/
  flux_div_integrableOn : ∀ t ≥ 0,
    IntegrableOn (fun x ↦ eucDiv (fun y ↦ (π y * relativeDensity π (ρ t) y) •
      eucGrad (relativeDensity π (ρ t)) y) x) (Ω_t t) volume
  /-- Gauss–Green zero-flux condition $\int_{\Omega_t} \nabla\cdot(\pi g_t \nabla g_t)\,dx = 0$
  for $g_t|_{\partial \Omega_t} = 0$ (line 510 of `BDEC.tex`). -/
  gaussGreen_zeroFlux : ∀ t ≥ 0,
    ∫ x in Ω_t t, eucDiv (fun y ↦ (π y * relativeDensity π (ρ t) y) •
      eucGrad (relativeDensity π (ρ t)) y) x ∂volume = 0
  /-- Product-measure integrability of the Metropolis–Hastings kernel on $\Omega \times \Omega$. -/
  mh_integrable : ∀ t ≥ 0, Integrable (uncurry fun x y ↦
    min (relativeDensity π (ρHat t) x) (relativeDensity π (ρHat t) y) *
      (relativeDensity π (ρ t) y - relativeDensity π (ρ t) x) *
      relativeDensity π (ρ t) x * π x * π y) ((volume.restrict Ω).prod (volume.restrict Ω))
  /-- Pointwise $y$-integrability of the relative MH integrand over $\Omega$ for all $x \in \Omega$.
  -/
  mh_inner_integrable : ∀ t ≥ 0, ∀ x ∈ Ω,
    IntegrableOn (fun y ↦ min (relativeDensity π (ρHat t) x) (relativeDensity π (ρHat t) y) *
      (relativeDensity π (ρ t) y - relativeDensity π (ρ t) x) * π y) Ω volume
  /-- Continuity of the minimum density ratio $t \mapsto G_t$ at $t = 0$ within $[0, \infty)$. -/
  G_continuousWithinAt_zero : ContinuousWithinAt (fun s ↦ infDensityRatio (Ω_t s) π (ρ s))
    (Ici 0) 0
  /-- Differentiability of $t \mapsto G_t$ for $t > 0$. -/
  G_differentiable_pos : ∀ t > 0, DifferentiableAt ℝ (fun s ↦ infDensityRatio (Ω_t s) π (ρ s)) t
  /-- Spatial minimizer trajectory $t \mapsto x_t$ attaining $G_t = g_t(x_t)$ (line 561). -/
  minimizer : ℝ → Euc d
  /-- At every time $t > 0$, the minimizer $x_t$ lies in $\Omega_t$. -/
  minimizer_mem : ∀ t > 0, minimizer t ∈ Ω_t t
  /-- Attainment $g_t(x_t) = G_t$ at every time $t > 0$. -/
  minimizer_eq : ∀ t > 0, relativeDensity π (ρ t) (minimizer t) = infDensityRatio (Ω_t t) π (ρ t)
  /-- Persistence of $x_t$ in $\Omega_s$ for $s$ near $t$ (automatic when $\Omega_t$ is constant
  or $\{x \in \Omega \mid \rho_t(x) > 0\}$). -/
  minimizer_nhds : ∀ t > 0, ∀ᶠ s in 𝓝 t, minimizer t ∈ Ω_t s
  /-- Global relative-density lower bound $\tau_2 G_t \le \tau_2 g_t(y)$ on $\Omega$ for $t > 0$
  (automatic whenever $\Omega_t = \Omega$, $G_t = 0$, or $\tau_2 = 0$; line 568 of `BDEC.tex`). -/
  g_global_ge : ∀ t > 0, ∀ y ∈ Ω,
    τ₂ * infDensityRatio (Ω_t t) π (ρ t) ≤ τ₂ * relativeDensity π (ρ t) y

section SolutionProperties

/-- Canonical $\chi^2$-divergence $D_t = \mathrm{chiSqDivergence}\ \Omega\ \pi\ \rho_t$ along a
`BDECSolution`. -/
def BDECSolution.D (S : BDECSolution d) (t : ℝ) : ℝ := chiSqDivergence S.Ω S.π (S.ρ t)

/-- Definitional unfolding of `BDECSolution.D`. -/
theorem BDECSolution.D_def (S : BDECSolution d) (t : ℝ) :
    S.D t = chiSqDivergence S.Ω S.π (S.ρ t) := by rfl

/-- Canonical minimum density ratio $G_t = \inf_{x \in \Omega_t} (\rho_t(x) / \pi(x))$ along a
`BDECSolution`. -/
def BDECSolution.G (S : BDECSolution d) (t : ℝ) : ℝ := infDensityRatio (S.Ω_t t) S.π (S.ρ t)

/-- Definitional unfolding of `BDECSolution.G`. -/
theorem BDECSolution.G_def (S : BDECSolution d) (t : ℝ) :
    S.G t = infDensityRatio (S.Ω_t t) S.π (S.ρ t) := by rfl

/-- Along any `S : BDECSolution d`, `MeasurableSet S.Ω`. -/
theorem BDECSolution.measurableSet_Ω (S : BDECSolution d) : MeasurableSet S.Ω :=
  S.isOpen_Ω.measurableSet

/-- Along any `S : BDECSolution d`, `MeasurableSet (S.Ω_t t)` for $t \ge 0$. -/
theorem BDECSolution.measurableSet_Ω_t (S : BDECSolution d) {t : ℝ} (ht : 0 ≤ t) :
    MeasurableSet (S.Ω_t t) := (S.isOpen_Ω_t t ht).measurableSet

/-- Along any `S : BDECSolution d`, $Z_t \le 1$ for $t \ge 0$. -/
theorem BDECSolution.explorationRate_le_one (S : BDECSolution d) {t : ℝ} (ht : 0 ≤ t) :
    explorationRate (S.Ω_t t) S.π ≤ 1 :=
  Papers.arxiv_2305_05529.explorationRate_le_one S.measurableSet_Ω (S.Ω_t_subset t ht)
    (fun x hx ↦ (S.π_pos x hx).le) S.π_integrableOn S.π_mass

/-- Along any `S : BDECSolution d`, $0 \le s \le t \implies Z_s \le Z_t$. -/
theorem BDECSolution.explorationRate_mono (S : BDECSolution d) {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) : explorationRate (S.Ω_t s) S.π ≤ explorationRate (S.Ω_t t) S.π :=
  have ht : 0 ≤ t := hs.trans hst
  Papers.arxiv_2305_05529.explorationRate_mono (S.measurableSet_Ω_t ht) (S.Ω_t_mono s t hs hst)
    (fun x hx ↦ (S.π_pos x (S.Ω_t_subset t ht hx)).le)
    (S.π_integrableOn.mono_set (S.Ω_t_subset t ht))

/-- Along any `S : BDECSolution d`, $\widehat{G}_t \ge 0$ for $t \ge 0$. -/
theorem BDECSolution.infDensityRatio_ρHat_nonneg (S : BDECSolution d) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ infDensityRatio S.Ω S.π (S.ρHat t) :=
  infDensityRatio_nonneg fun x hx ↦ div_nonneg (S.ρHat_nonneg t ht x hx) (S.π_pos x hx).le

/-- Along any `S : BDECSolution d`, $G_t \ge 0$ for $t \ge 0$. -/
theorem BDECSolution.G_nonneg (S : BDECSolution d) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ S.G t :=
  infDensityRatio_nonneg fun x hx ↦
    div_nonneg (S.ρ_nonneg t ht x hx) (S.π_pos x (S.Ω_t_subset t ht hx)).le

/-- Along any `S : BDECSolution d`, $G_t \le g_t(x)$ for every $x \in \Omega_t$. -/
theorem BDECSolution.G_le_relativeDensity_of_mem (S : BDECSolution d) {t : ℝ} (ht : 0 ≤ t)
    {x : Euc d} (hx : x ∈ S.Ω_t t) : S.G t ≤ relativeDensity S.π (S.ρ t) x := by
  rw [BDECSolution.G_def, relativeDensity_apply]
  exact infDensityRatio_le_of_nonneg hx fun y hy ↦
    div_nonneg (S.ρ_nonneg t ht y hy) (S.π_pos y (S.Ω_t_subset t ht hy)).le

/-- Along any `S : BDECSolution d`, $G_t \pi(x) \le \rho_t(x)$ for every $x \in \Omega_t$. -/
theorem BDECSolution.G_mul_pi_le_rho (S : BDECSolution d) {t : ℝ} (ht : 0 ≤ t) {x : Euc d}
    (hx : x ∈ S.Ω_t t) : S.G t * S.π x ≤ S.ρ t x :=
  infDensityRatio_mul_le hx (fun y hy ↦ S.π_pos y (S.Ω_t_subset t ht hy)) (S.ρ_nonneg t ht)

/-- Along any `S : BDECSolution d`, $G_t \le \bar{g}_t = \int_{\Omega_t} g_t^2 \pi\,dx$
for $t \ge 0$. -/
theorem BDECSolution.G_le_meanRelativeDensitySq (S : BDECSolution d) {t : ℝ} (ht : 0 ≤ t) :
    S.G t ≤ meanRelativeDensitySq (S.Ω_t t) S.π (relativeDensity S.π (S.ρ t)) := by
  set g := relativeDensity S.π (S.ρ t)
  have hρ_eq : ∀ x ∈ S.Ω_t t, S.ρ t x = g x * S.π x := fun x hx ↦
    (relativeDensity_mul_cancel (S.π_pos x (S.Ω_t_subset t ht hx)).ne').symm
  have hg1_int : IntegrableOn (fun x ↦ g x * S.π x) (S.Ω_t t) volume :=
    ((S.ρ_integrableOn t ht).mono_set (S.Ω_t_subset t ht)).congr_fun hρ_eq
      (S.measurableSet_Ω_t ht)
  have hg2_int : IntegrableOn (fun x ↦ (g x) ^ 2 * S.π x) (S.Ω_t t) volume :=
    (S.g_sq_integrableOn t ht).mono_set (S.Ω_t_subset t ht)
  have hmass : ∫ x in S.Ω_t t, g x * S.π x ∂volume = 1 := by
    rw [← S.ρ_mass t ht]
    exact setIntegral_congr_fun (S.measurableSet_Ω_t ht) fun x hx ↦ (hρ_eq x hx).symm
  have h1 : S.G t = ∫ x in S.Ω_t t, S.G t * (g x * S.π x) ∂volume := by
    rw [integral_const_mul, hmass, mul_one]
  have h2 : ∫ x in S.Ω_t t, S.G t * (g x * S.π x) ∂volume ≤
      ∫ x in S.Ω_t t, (g x) ^ 2 * S.π x ∂volume := by
    refine setIntegral_mono_on (hg1_int.const_mul (S.G t)) hg2_int (S.measurableSet_Ω_t ht)
      fun x hx ↦ ?_
    have hle := S.G_le_relativeDensity_of_mem ht hx
    have hρ_nn : 0 ≤ g x * S.π x := by rw [← hρ_eq x hx]; exact S.ρ_nonneg t ht x hx
    calc S.G t * (g x * S.π x) ≤ g x * (g x * S.π x) := mul_le_mul_of_nonneg_right hle hρ_nn
      _ = (g x) ^ 2 * S.π x := by ring
  rw [meanRelativeDensitySq_def]; exact h1.trans_le h2

/-- When $\tau_2 > 0$, $G_t \le 1$ for every $t > 0$ along `S : BDECSolution d`. -/
theorem BDECSolution.G_le_one_of_tau2_pos (S : BDECSolution d) (hτ₂ : 0 < S.τ₂) {t : ℝ}
    (ht : 0 < t) : S.G t ≤ 1 := by
  set g := relativeDensity S.π (S.ρ t)
  have hρ_eq : ∀ x ∈ S.Ω, S.ρ t x = g x * S.π x := fun x hx ↦
    (relativeDensity_mul_cancel (S.π_pos x hx).ne').symm
  have hg1_int : IntegrableOn (fun x ↦ g x * S.π x) S.Ω volume :=
    (S.ρ_integrableOn t ht.le).congr_fun hρ_eq S.measurableSet_Ω
  have hρ_mass_Ω : ∫ x in S.Ω, S.ρ t x ∂volume = 1 := by
    rw [setIntegral_eq_of_subset_of_eq_zero_diff S.measurableSet_Ω (S.measurableSet_Ω_t ht.le)
      (S.Ω_t_subset t ht.le) (S.ρ_zero_outside t ht.le), S.ρ_mass t ht.le]
  have hg1_mass : ∫ x in S.Ω, g x * S.π x ∂volume = 1 := by
    rw [← hρ_mass_Ω]
    exact setIntegral_congr_fun S.measurableSet_Ω fun x hx ↦ (hρ_eq x hx).symm
  have h1 : S.G t = ∫ x in S.Ω, S.G t * S.π x ∂volume := by
    rw [integral_const_mul, S.π_mass, mul_one]
  have h2 : ∫ x in S.Ω, S.G t * S.π x ∂volume ≤ ∫ x in S.Ω, g x * S.π x ∂volume := by
    refine setIntegral_mono_on (S.π_integrableOn.const_mul (S.G t)) hg1_int S.measurableSet_Ω
      fun y hy ↦ ?_
    have hgle : S.G t ≤ g y :=
      (mul_le_mul_iff_right₀ hτ₂).mp (S.g_global_ge t ht y hy)
    exact mul_le_mul_of_nonneg_right hgle (S.π_pos y hy).le
  linarith

/-- Continuity of $t \mapsto G_t$ on $[0, \infty)$ along `S : BDECSolution d`. -/
theorem BDECSolution.G_continuousOn (S : BDECSolution d) : ContinuousOn S.G (Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact S.G_continuousWithinAt_zero
  · exact (S.G_differentiable_pos t ht_pos).continuousAt.continuousWithinAt

/-- Along any `S : BDECSolution d`, $0 \le D_t + 1 - 1 / Z_t$ for $t \ge 0$. -/
theorem BDECSolution.zero_le_D_add_one_sub_inv_explorationRate (S : BDECSolution d) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ S.D t + 1 - 1 / explorationRate (S.Ω_t t) S.π := by
  rw [BDECSolution.D_def, chiSqDivergence_eq_setIntegral_support S.measurableSet_Ω
    (S.measurableSet_Ω_t ht) (S.Ω_t_subset t ht) (S.ρ_zero_outside t ht)]
  have hρ2_int : IntegrableOn (fun x ↦ (S.ρ t x) ^ 2 / S.π x) (S.Ω_t t) volume := by
    have hcongr : EqOn (fun x ↦ (relativeDensity S.π (S.ρ t) x) ^ 2 * S.π x)
        (fun x ↦ (S.ρ t x) ^ 2 / S.π x) (S.Ω_t t) := fun x hx ↦ by
      have hne : S.π x ≠ 0 := (S.π_pos x (S.Ω_t_subset t ht hx)).ne'
      simp only [relativeDensity_apply]; field_simp [hne]
    exact ((S.g_sq_integrableOn t ht).mono_set (S.Ω_t_subset t ht)).congr_fun hcongr
      (S.measurableSet_Ω_t ht)
  exact zero_le_chiSqDivergence_add_one_sub_inv_explorationRate_of_integrableOn
    (S.measurableSet_Ω_t ht) (fun x hx ↦ S.π_pos x (S.Ω_t_subset t ht hx))
    (S.π_integrableOn.mono_set (S.Ω_t_subset t ht))
    ((S.ρ_integrableOn t ht).mono_set (S.Ω_t_subset t ht)) hρ2_int (S.ρ_mass t ht)
    (S.explorationRate_pos t ht).ne'

end SolutionProperties

/-! ### 2. Derived PDE Differentiation, $\chi^2$-Dissipation, and Minimizer Derivative Bounds -/

section DerivedPDEBounds

private lemma contDiffAt_relativeDensity_of_mem (S : BDECSolution d) {t : ℝ} (ht : 0 ≤ t)
    {x : Euc d} (hx : x ∈ S.Ω) : ContDiffAt ℝ 2 (relativeDensity S.π (S.ρ t)) x := by
  rw [relativeDensity_def]
  exact (S.ρ_contDiffAt_space t ht x hx).div (S.π_contDiffAt x hx) (S.π_pos x hx).ne'

private lemma deriv_integrand_eq_of_mem_Ω (S : BDECSolution d) {t : ℝ} (ht : 0 ≤ t) {x : Euc d}
    (hx : x ∈ S.Ω) :
    let g := relativeDensity S.π (S.ρ t)
    let gHat := relativeDensity S.π (S.ρHat t)
    2 * g x * bdecDensityRHS S.V S.π S.Ω (S.Ω_t t) S.τ₁ S.τ₂ (S.ρ t) (S.ρHat t) x =
      2 * (eucDiv (fun y ↦ (S.π y * g y) • eucGrad g y) x - S.π x * ‖eucGrad g x‖ ^ 2) -
        2 * S.τ₁ * ((g x - meanRelativeDensitySq (S.Ω_t t) S.π g) * (g x) ^ 2 * S.π x) +
        2 * S.τ₂ * ∫ y in S.Ω, min (gHat x) (gHat y) * (g y - g x) * g x * S.π x * S.π y
          ∂volume := by
  intro g gHat
  have hρ_eq : S.ρ t =ᶠ[𝓝 x] fun y ↦ S.π y * g y := by
    filter_upwards [S.isOpen_Ω.mem_nhds hx] with y hy
    exact (mul_relativeDensity (S.π_pos y hy).ne').symm
  have hflux_nhds : (fun y ↦ S.ρ t y • eucGrad S.V y + eucGrad (S.ρ t) y) =ᶠ[𝓝 x]
      fun y ↦ (S.π y * g y) • eucGrad S.V y + eucGrad (fun z ↦ S.π z * g z) y := by
    filter_upwards [S.isOpen_Ω.mem_nhds hx] with y hy
    have hρy : S.ρ t y = S.π y * g y := (mul_relativeDensity (S.π_pos y hy).ne').symm
    have hev : S.ρ t =ᶠ[𝓝 y] fun z ↦ S.π z * g z := by
      filter_upwards [S.isOpen_Ω.mem_nhds hy] with z hz
      exact (mul_relativeDensity (S.π_pos z hz).ne').symm
    have hgrad : eucGrad (S.ρ t) y = eucGrad (fun z ↦ S.π z * g z) y := by
      apply ext_inner_right ℝ; intro w; rw [inner_eucGrad, inner_eucGrad, hev.fderiv_eq]
    rw [hρy, hgrad]
  have hdiv_congr : eucDiv (fun y ↦ S.ρ t y • eucGrad S.V y + eucGrad (S.ρ t) y) x =
      eucDiv (fun y ↦ (S.π y * g y) • eucGrad S.V y + eucGrad (fun z ↦ S.π z * g z) y) x := by
    rw [eucDiv_apply, eucDiv_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomp : (fun y ↦ (S.ρ t y • eucGrad S.V y + eucGrad (S.ρ t) y) i) =ᶠ[𝓝 x]
        fun y ↦ ((S.π y * g y) • eucGrad S.V y + eucGrad (fun z ↦ S.π z * g z) y) i :=
      hflux_nhds.mono fun _ hy ↦ congrArg (fun v ↦ v i) hy
    rw [eucPartial_apply, eucPartial_apply, hcomp.fderiv_eq]
  have hdiv1 : eucDiv (fun y ↦ (S.π y * g y) • eucGrad S.V y +
      eucGrad (fun z ↦ S.π z * g z) y) x =
      eucDiv (fun y ↦ S.π y • eucGrad g y) x := by
    rw [eucDiv_langevinFlux_eq_of_isOpen S.isOpen_Ω hx
      (fun y hy ↦ (S.π_contDiffAt y hy).differentiableAt (by norm_num))
      (fun y hy ↦ contDiffAt_relativeDensity_of_mem S ht hy) S.π_gibbs_grad,
      eucDiv_smul_eucGrad_eq_at ((S.π_contDiffAt x hx).differentiableAt (by norm_num))
      (contDiffAt_relativeDensity_of_mem S ht hx) (S.π_gibbs_grad x hx)]
  have hdiv2 : eucDiv (fun y ↦ (S.π y * g y) • eucGrad g y) x =
      S.π x * ‖eucGrad g x‖ ^ 2 + g x * eucDiv (fun y ↦ S.π y • eucGrad g y) x :=
    eucDiv_g_smul_pi_smul_eucGrad_eq_at ((S.π_contDiffAt x hx).differentiableAt (by norm_num))
      (contDiffAt_relativeDensity_of_mem S ht hx)
  have hbd : birthDeathRate (S.Ω_t t) S.π (S.ρ t) x =
      g x - meanRelativeDensitySq (S.Ω_t t) S.π g := by
    rw [birthDeathRate_apply, meanRelativeDensitySq_relativeDensity_eq (S.measurableSet_Ω_t ht)
      (fun y hy ↦ (S.π_pos y (S.Ω_t_subset t ht hy)).ne')]
    simp only [g, relativeDensity_apply]
  have hmh : (∫ y in S.Ω, mhSymmetricRate S.π (S.ρHat t) x y *
      (S.π x * S.ρ t y - S.π y * S.ρ t x) ∂volume) * g x =
      ∫ y in S.Ω, min (gHat x) (gHat y) * (g y - g x) * g x * S.π x * S.π y ∂volume := by
    rw [← integral_mul_const (g x)]
    refine setIntegral_congr_fun S.measurableSet_Ω fun y hy ↦ ?_
    have hπx_ne := (S.π_pos x hx).ne'
    have hπy_ne := (S.π_pos y hy).ne'
    have hρx : S.ρ t x = g x * S.π x := (relativeDensity_mul_cancel hπx_ne).symm
    have hρy : S.ρ t y = g y * S.π y := (relativeDensity_mul_cancel hπy_ne).symm
    simp only [mhSymmetricRate_apply]
    rw [hρx, hρy]
    simp only [g, gHat, relativeDensity_apply]
    field_simp [hπx_ne, hπy_ne]
  rw [bdecDensityRHS_apply, hdiv_congr, hdiv1, hbd]
  have hdiv_sub : g x * eucDiv (fun y ↦ S.π y • eucGrad g y) x =
      eucDiv (fun y ↦ (S.π y * g y) • eucGrad g y) x - S.π x * ‖eucGrad g x‖ ^ 2 := by
    linarith
  have hρx : S.ρ t x = g x * S.π x := (relativeDensity_mul_cancel (S.π_pos x hx).ne').symm
  calc 2 * g x * (eucDiv (fun y ↦ S.π y • eucGrad g y) x -
        S.τ₁ * (g x - meanRelativeDensitySq (S.Ω_t t) S.π g) * S.ρ t x +
        S.τ₂ * ∫ y in S.Ω, mhSymmetricRate S.π (S.ρHat t) x y *
          (S.π x * S.ρ t y - S.π y * S.ρ t x) ∂volume)
      = 2 * (g x * eucDiv (fun y ↦ S.π y • eucGrad g y) x) -
          2 * S.τ₁ * ((g x - meanRelativeDensitySq (S.Ω_t t) S.π g) * S.ρ t x * g x) +
          2 * S.τ₂ * ((∫ y in S.Ω, mhSymmetricRate S.π (S.ρHat t) x y *
            (S.π x * S.ρ t y - S.π y * S.ρ t x) ∂volume) * g x) := by ring
    _ = 2 * (eucDiv (fun y ↦ (S.π y * g y) • eucGrad g y) x - S.π x * ‖eucGrad g x‖ ^ 2) -
          2 * S.τ₁ * ((g x - meanRelativeDensitySq (S.Ω_t t) S.π g) * (g x) ^ 2 * S.π x) +
          2 * S.τ₂ * ∫ y in S.Ω, min (gHat x) (gHat y) * (g y - g x) * g x * S.π x * S.π y
            ∂volume := by
          rw [hdiv_sub, hmh, hρx]; ring

/-- Exact derivative of the $\chi^2$-divergence along `S : BDECSolution d` for $t > 0$
(Eq. (14) of `BDEC.tex`), derived from `pde_density` via dominated differentiation under the
integral sign and `gaussGreen_zeroFlux`. -/
theorem BDECSolution.hasDerivAt_D (S : BDECSolution d) {t : ℝ} (ht : 0 < t) :
    let g := relativeDensity S.π (S.ρ t)
    let gHat := relativeDensity S.π (S.ρHat t)
    HasDerivAt S.D
      (-2 * (∫ x in S.Ω_t t, S.π x * ‖eucGrad g x‖ ^ 2 ∂volume) -
        2 * S.τ₁ * (∫ x in S.Ω_t t, (g x - meanRelativeDensitySq (S.Ω_t t) S.π g) *
          (g x) ^ 2 * S.π x ∂volume) +
        2 * S.τ₂ * ∫ x in S.Ω, ∫ y in S.Ω, min (gHat x) (gHat y) * (g y - g x) *
          g x * S.π x * S.π y ∂volume ∂volume) t := by
  intro g gHat
  obtain ⟨δ, hδ_pos, bound, hbound_int, hbound⟩ := S.D_dom_bound t ht.le
  let ε : ℝ := min δ t
  have hε_pos : 0 < ε := lt_min hδ_pos ht
  have hs_mem : ball t ε ∈ 𝓝 t := Metric.ball_mem_nhds t hε_pos
  have hs_sub_pos : ball t ε ⊆ Ioi 0 := fun u hu ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hu
    have hle : ε ≤ t := min_le_right δ t
    rw [Set.mem_Ioi]
    linarith [(abs_lt.mp hu).1, hle]
  have hs_sub_δ : ball t ε ⊆ Ici 0 ∩ ball t δ := fun u hu ↦
    ⟨(hs_sub_pos hu).le, Metric.ball_subset_ball (min_le_left δ t) hu⟩
  let F : ℝ → Euc d → ℝ := fun u x ↦ (S.ρ u x) ^ 2 / S.π x
  let F' : ℝ → Euc d → ℝ := fun u x ↦
    2 * relativeDensity S.π (S.ρ u) x *
      bdecDensityRHS S.V S.π S.Ω (S.Ω_t u) S.τ₁ S.τ₂ (S.ρ u) (S.ρHat u) x
  have hF_meas : ∀ᶠ u in 𝓝 t, AEStronglyMeasurable (F u) (volume.restrict S.Ω) := by
    filter_upwards [hs_mem] with u hu
    have hu_pos : 0 ≤ u := (hs_sub_pos hu).le
    have hcont : ContinuousOn (F u) S.Ω := fun x hx ↦
      (((S.ρ_contDiffAt_space u hu_pos x hx).continuousAt.pow 2).div
        (S.π_contDiffAt x hx).continuousAt (S.π_pos x hx).ne').continuousWithinAt
    exact hcont.aestronglyMeasurable S.measurableSet_Ω
  have hF_int : Integrable (F t) (volume.restrict S.Ω) := by
    refine (S.g_sq_integrableOn t ht.le).congr_fun (fun x hx ↦ ?_) S.measurableSet_Ω
    have hne := (S.π_pos x hx).ne'
    simp only [F, relativeDensity_apply]; field_simp [hne]
  have hmh_prod_left : IntegrableOn (fun x ↦ ∫ y in S.Ω, min (gHat x) (gHat y) * (g y - g x) *
      g x * S.π x * S.π y ∂volume) S.Ω volume :=
    (S.mh_integrable t ht.le).integral_prod_left
  have hF'_split_int : IntegrableOn (F' t) (S.Ω_t t) volume := by
    have h1 : IntegrableOn (fun x ↦ 2 * (eucDiv (fun y ↦ (S.π y * g y) • eucGrad g y) x -
        S.π x * ‖eucGrad g x‖ ^ 2)) (S.Ω_t t) volume :=
      ((S.flux_div_integrableOn t ht.le).sub (S.dirichlet_integrableOn t ht.le)).const_mul 2
    have h2 : IntegrableOn (fun x ↦ 2 * S.τ₁ *
        ((g x - meanRelativeDensitySq (S.Ω_t t) S.π g) * (g x) ^ 2 * S.π x))
        (S.Ω_t t) volume :=
      (S.g_cube_integrableOn t ht.le).const_mul (2 * S.τ₁)
    have h3 : IntegrableOn (fun x ↦ 2 * S.τ₂ *
        ∫ y in S.Ω, min (gHat x) (gHat y) * (g y - g x) * g x * S.π x * S.π y ∂volume)
        (S.Ω_t t) volume :=
      (hmh_prod_left.mono_set (S.Ω_t_subset t ht.le)).const_mul (2 * S.τ₂)
    exact ((h1.sub h2).add h3).congr_fun
      (fun x hx ↦ (deriv_integrand_eq_of_mem_Ω S ht.le (S.Ω_t_subset t ht.le hx)).symm)
      (S.measurableSet_Ω_t ht.le)
  have hF'_meas : AEStronglyMeasurable (F' t) (volume.restrict S.Ω) := by
    have hind : AEStronglyMeasurable ((S.Ω_t t).indicator (F' t)) (volume.restrict S.Ω) := by
      rw [aestronglyMeasurable_indicator_iff (S.measurableSet_Ω_t ht.le),
        Measure.restrict_restrict (S.measurableSet_Ω_t ht.le),
        Set.inter_eq_left.mpr (S.Ω_t_subset t ht.le)]
      exact hF'_split_int.aestronglyMeasurable
    refine hind.congr ?_
    filter_upwards [ae_restrict_mem S.measurableSet_Ω] with x hx
    by_cases hxt : x ∈ S.Ω_t t
    · exact Set.indicator_of_mem hxt (F' t)
    · rw [Set.indicator_of_notMem hxt]
      have hρ0 : S.ρ t x = 0 := S.ρ_zero_outside t ht.le x ⟨hx, hxt⟩
      dsimp only [F']; simp [relativeDensity_apply, hρ0]
  have h_bound : ∀ᵐ x ∂(volume.restrict S.Ω), ∀ u ∈ ball t ε, ‖F' u x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem S.measurableSet_Ω] with x hx u hu
    exact hbound x hx u (hs_sub_δ hu)
  have h_diff : ∀ᵐ x ∂(volume.restrict S.Ω), ∀ u ∈ ball t ε,
      HasDerivAt (fun r ↦ F r x) (F' u x) u := by
    filter_upwards [ae_restrict_mem S.measurableSet_Ω] with x hx u hu
    have hu_pos : 0 < u := hs_sub_pos hu
    have hρ_deriv := (S.pde_density u hu_pos.le x hx).hasDerivAt (Ici_mem_nhds hu_pos)
    have hfull := (hρ_deriv.pow 2).div_const (S.π x)
    convert hfull using 1
    simp only [F', relativeDensity_apply, Nat.cast_ofNat]; ring
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_mem hF_meas hF_int
    hF'_meas h_bound hbound_int h_diff
  have hD_fun : S.D = fun u ↦ (∫ x in S.Ω, F u x ∂volume) - 1 := by
    ext u; rw [BDECSolution.D_def, chiSqDivergence_def]
  have hD_deriv : HasDerivAt S.D (∫ x in S.Ω, F' t x ∂volume) t := by
    rw [hD_fun]; exact hderiv_int.sub_const 1
  have hzero_diff : ∀ x ∈ S.Ω \ S.Ω_t t, F' t x = 0 := fun x hx ↦ by
    have hρ0 : S.ρ t x = 0 := S.ρ_zero_outside t ht.le x hx
    dsimp only [F']; simp [relativeDensity_apply, hρ0]
  have hΩ_to_t : ∫ x in S.Ω, F' t x ∂volume = ∫ x in S.Ω_t t, F' t x ∂volume :=
    setIntegral_eq_of_subset_of_eq_zero_diff S.measurableSet_Ω (S.measurableSet_Ω_t ht.le)
      (S.Ω_t_subset t ht.le) hzero_diff
  have h1_int : IntegrableOn (fun x ↦ eucDiv (fun y ↦ (S.π y * g y) • eucGrad g y) x -
      S.π x * ‖eucGrad g x‖ ^ 2) (S.Ω_t t) volume :=
    (S.flux_div_integrableOn t ht.le).sub (S.dirichlet_integrableOn t ht.le)
  have h2_int : IntegrableOn (fun x ↦ 2 * S.τ₁ *
      ((g x - meanRelativeDensitySq (S.Ω_t t) S.π g) * (g x) ^ 2 * S.π x)) (S.Ω_t t) volume :=
    (S.g_cube_integrableOn t ht.le).const_mul (2 * S.τ₁)
  have h3_int : IntegrableOn (fun x ↦ 2 * S.τ₂ *
      ∫ y in S.Ω, min (gHat x) (gHat y) * (g y - g x) * g x * S.π x * S.π y ∂volume)
      (S.Ω_t t) volume :=
    (hmh_prod_left.mono_set (S.Ω_t_subset t ht.le)).const_mul (2 * S.τ₂)
  have hmh_zero : ∀ x ∈ S.Ω \ S.Ω_t t,
      (∫ y in S.Ω, min (gHat x) (gHat y) * (g y - g x) * g x * S.π x * S.π y ∂volume) = 0 :=
    fun x hx ↦ by
      have hg0 : g x = 0 := by simp [g, relativeDensity_apply, S.ρ_zero_outside t ht.le x hx]
      simp [hg0]
  have hmh_Ω : ∫ x in S.Ω_t t, (∫ y in S.Ω, min (gHat x) (gHat y) * (g y - g x) * g x *
        S.π x * S.π y ∂volume) ∂volume =
      ∫ x in S.Ω, ∫ y in S.Ω, min (gHat x) (gHat y) * (g y - g x) * g x *
        S.π x * S.π y ∂volume ∂volume :=
    (setIntegral_eq_of_subset_of_eq_zero_diff S.measurableSet_Ω (S.measurableSet_Ω_t ht.le)
      (S.Ω_t_subset t ht.le) hmh_zero).symm
  have hval : ∫ x in S.Ω, F' t x ∂volume =
      -2 * (∫ x in S.Ω_t t, S.π x * ‖eucGrad g x‖ ^ 2 ∂volume) -
        2 * S.τ₁ * (∫ x in S.Ω_t t, (g x - meanRelativeDensitySq (S.Ω_t t) S.π g) *
          (g x) ^ 2 * S.π x ∂volume) +
        2 * S.τ₂ * ∫ x in S.Ω, ∫ y in S.Ω, min (gHat x) (gHat y) * (g y - g x) *
          g x * S.π x * S.π y ∂volume ∂volume := by
    let t1 : Euc d → ℝ := fun x ↦
      2 * (eucDiv (fun y ↦ (S.π y * g y) • eucGrad g y) x - S.π x * ‖eucGrad g x‖ ^ 2)
    let t2 : Euc d → ℝ := fun x ↦
      2 * S.τ₁ * ((g x - meanRelativeDensitySq (S.Ω_t t) S.π g) * (g x) ^ 2 * S.π x)
    let t3 : Euc d → ℝ := fun x ↦
      2 * S.τ₂ * ∫ y in S.Ω, min (gHat x) (gHat y) * (g y - g x) * g x * S.π x * S.π y ∂volume
    have ht1 : IntegrableOn t1 (S.Ω_t t) volume := h1_int.const_mul 2
    have ht12 : IntegrableOn (fun x ↦ t1 x - t2 x) (S.Ω_t t) volume := ht1.sub h2_int
    have hcongr_t : ∫ x in S.Ω_t t, F' t x ∂volume =
        ∫ x in S.Ω_t t, (t1 x - t2 x) + t3 x ∂volume :=
      setIntegral_congr_fun (S.measurableSet_Ω_t ht.le) fun x hx ↦
        deriv_integrand_eq_of_mem_Ω S ht.le (S.Ω_t_subset t ht.le hx)
    have ht1_val : ∫ x in S.Ω_t t, t1 x ∂volume =
        -2 * ∫ x in S.Ω_t t, S.π x * ‖eucGrad g x‖ ^ 2 ∂volume := by
      dsimp only [t1]
      rw [integral_const_mul, integral_sub (S.flux_div_integrableOn t ht.le)
        (S.dirichlet_integrableOn t ht.le), S.gaussGreen_zeroFlux t ht.le, zero_sub]
      ring
    have ht2_val : ∫ x in S.Ω_t t, t2 x ∂volume =
        2 * S.τ₁ * ∫ x in S.Ω_t t, (g x - meanRelativeDensitySq (S.Ω_t t) S.π g) *
          (g x) ^ 2 * S.π x ∂volume := integral_const_mul _ _
    have ht3_val : ∫ x in S.Ω_t t, t3 x ∂volume =
        2 * S.τ₂ * ∫ x in S.Ω, ∫ y in S.Ω, min (gHat x) (gHat y) * (g y - g x) *
          g x * S.π x * S.π y ∂volume ∂volume := by
      dsimp only [t3]; rw [integral_const_mul, hmh_Ω]
    rw [hΩ_to_t, hcongr_t, integral_add ht12 h3_int, integral_sub ht1 h2_int, ht1_val, ht2_val,
      ht3_val]
  rw [hval] at hD_deriv; exact hD_deriv

/-- Exact value of `deriv S.D t` for $t > 0$ along `S : BDECSolution d`. -/
theorem BDECSolution.deriv_D_eq (S : BDECSolution d) {t : ℝ} (ht : 0 < t) :
    let g := relativeDensity S.π (S.ρ t)
    let gHat := relativeDensity S.π (S.ρHat t)
    deriv S.D t =
      -2 * (∫ x in S.Ω_t t, S.π x * ‖eucGrad g x‖ ^ 2 ∂volume) -
        2 * S.τ₁ * (∫ x in S.Ω_t t, (g x - meanRelativeDensitySq (S.Ω_t t) S.π g) *
          (g x) ^ 2 * S.π x ∂volume) +
        2 * S.τ₂ * ∫ x in S.Ω, ∫ y in S.Ω, min (gHat x) (gHat y) * (g y - g x) *
          g x * S.π x * S.π y ∂volume ∂volume :=
  (S.hasDerivAt_D ht).deriv

/-- Continuity of $t \mapsto D_t$ at $t = 0$ within $[0, \infty)$ via dominated convergence and the
mean-value inequality on $[0, \delta)$. -/
theorem BDECSolution.D_continuousWithinAt_zero (S : BDECSolution d) :
    ContinuousWithinAt S.D (Ici 0) 0 := by
  obtain ⟨δ, hδ_pos, bound, hbound_int, hbound⟩ := S.D_dom_bound 0 le_rfl
  let F : ℝ → Euc d → ℝ := fun u x ↦ (S.ρ u x) ^ 2 / S.π x
  let F' : ℝ → Euc d → ℝ := fun u x ↦
    2 * relativeDensity S.π (S.ρ u) x *
      bdecDensityRHS S.V S.π S.Ω (S.Ω_t u) S.τ₁ S.τ₂ (S.ρ u) (S.ρHat u) x
  let bound₀ : Euc d → ℝ := fun x ↦ ‖F 0 x‖ + bound x * δ
  have hF_meas : ∀ᶠ u in 𝓝[Ici 0] 0, AEStronglyMeasurable (F u) (volume.restrict S.Ω) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hcont : ContinuousOn (F u) S.Ω := fun x hx ↦
      (((S.ρ_contDiffAt_space u hu x hx).continuousAt.pow 2).div
        (S.π_contDiffAt x hx).continuousAt (S.π_pos x hx).ne').continuousWithinAt
    exact hcont.aestronglyMeasurable S.measurableSet_Ω
  have hconv : Convex ℝ (Ici (0 : ℝ) ∩ ball 0 δ) := (convex_Ici 0).inter (convex_ball 0 δ)
  have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) ∩ ball 0 δ := ⟨le_rfl, Metric.mem_ball_self hδ_pos⟩
  have h_bound : ∀ᶠ u in 𝓝[Ici 0] 0, ∀ᵐ x ∂(volume.restrict S.Ω), ‖F u x‖ ≤ bound₀ x := by
    filter_upwards [inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0
      hδ_pos))] with u hu
    filter_upwards [ae_restrict_mem S.measurableSet_Ω] with x hx
    have hder : ∀ r ∈ Ici (0 : ℝ) ∩ ball 0 δ,
        HasDerivWithinAt (fun v ↦ F v x) (F' r x) (Ici 0 ∩ ball 0 δ) r := fun r hr ↦ by
      have hρ := ((S.pde_density r hr.1 x hx).pow 2).div_const (S.π x)
      refine (hρ.mono inter_subset_left).congr_deriv ?_
      simp only [F', relativeDensity_apply, Nat.cast_ofNat]; ring
    have hmvt := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hder
      (fun r hr ↦ hbound x hx r hr) h0_mem hu
    have hu_le : ‖u - 0‖ ≤ δ := by
      have h := hu.2; rw [Metric.mem_ball, Real.dist_eq] at h; simpa using h.le
    have hbound_nn : 0 ≤ bound x := (norm_nonneg (F' 0 x)).trans (hbound x hx 0 h0_mem)
    have hmul_le : bound x * ‖u - 0‖ ≤ bound x * δ := mul_le_mul_of_nonneg_left hu_le hbound_nn
    have htri : ‖F u x‖ ≤ ‖F u x - F 0 x‖ + ‖F 0 x‖ := by
      calc ‖F u x‖ = ‖(F u x - F 0 x) + F 0 x‖ := by congr 1; abel
        _ ≤ ‖F u x - F 0 x‖ + ‖F 0 x‖ := norm_add_le _ _
    dsimp only [bound₀]; linarith
  have hF0_int : Integrable (F 0) (volume.restrict S.Ω) := by
    refine (S.g_sq_integrableOn 0 le_rfl).congr_fun (fun x hx ↦ ?_) S.measurableSet_Ω
    have hne := (S.π_pos x hx).ne'
    simp only [F, relativeDensity_apply]; field_simp [hne]
  have hbound₀_int : Integrable bound₀ (volume.restrict S.Ω) :=
    hF0_int.norm.add (hbound_int.mul_const δ)
  have h_lim : ∀ᵐ x ∂(volume.restrict S.Ω), Tendsto (fun u ↦ F u x) (𝓝[Ici 0] 0) (𝓝 (F 0 x)) := by
    filter_upwards [ae_restrict_mem S.measurableSet_Ω] with x hx
    have hc : ContinuousWithinAt (fun u ↦ S.ρ u x) (Ici 0) 0 :=
      (S.pde_density 0 le_rfl x hx).continuousWithinAt
    exact (hc.pow 2).div_const (S.π x)
  have htend := tendsto_integral_filter_of_dominated_convergence bound₀ hF_meas h_bound
    hbound₀_int h_lim
  have hD_fun : S.D = fun u ↦ (∫ x in S.Ω, F u x ∂volume) - 1 := by
    ext u; rw [BDECSolution.D_def, chiSqDivergence_def]
  rw [ContinuousWithinAt, hD_fun]
  exact htend.sub_const 1

/-- Continuity of $t \mapsto D_t$ on $[0, \infty)$ along `S : BDECSolution d`. -/
theorem BDECSolution.D_continuousOn (S : BDECSolution d) : ContinuousOn S.D (Ici 0) := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact S.D_continuousWithinAt_zero
  · exact (S.hasDerivAt_D ht_pos).continuousAt.continuousWithinAt

/-- Combined $\chi^2$-dissipation differential inequality along a BDEC solution trajectory
(for $t > 0$):
$\frac{d D_t}{dt} \le -(2 \tau_1 G_t + 2 \tau_2 \widehat{G}_t)(D_t + 1 - 1 / Z_t)$. -/
theorem BDECSolution.deriv_D_le (S : BDECSolution d) {t : ℝ} (ht : 0 < t) :
    deriv S.D t ≤
      -(2 * S.τ₁ * S.G t + 2 * S.τ₂ * infDensityRatio S.Ω S.π (S.ρHat t)) *
        (S.D t + 1 - 1 / explorationRate (S.Ω_t t) S.π) := by
  set g := relativeDensity S.π (S.ρ t)
  set gHat := relativeDensity S.π (S.ρHat t)
  have ht_ge : 0 ≤ t := ht.le
  have hπ_pos_t : ∀ x ∈ S.Ω_t t, 0 < S.π x := fun x hx ↦ S.π_pos x (S.Ω_t_subset t ht_ge hx)
  have hρ_eq_Ω : ∀ x ∈ S.Ω, S.ρ t x = g x * S.π x := fun x hx ↦
    (relativeDensity_mul_cancel (S.π_pos x hx).ne').symm
  have hρ_eq_t : ∀ x ∈ S.Ω_t t, S.ρ t x = g x * S.π x := fun x hx ↦
    hρ_eq_Ω x (S.Ω_t_subset t ht_ge hx)
  have hg1_int_Ω : IntegrableOn (fun x ↦ g x * S.π x) S.Ω volume :=
    (S.ρ_integrableOn t ht_ge).congr_fun hρ_eq_Ω S.measurableSet_Ω
  have hg1_int_t : IntegrableOn (fun x ↦ g x * S.π x) (S.Ω_t t) volume :=
    hg1_int_Ω.mono_set (S.Ω_t_subset t ht_ge)
  have hg1_mass_t : ∫ x in S.Ω_t t, g x * S.π x ∂volume = 1 := by
    rw [← S.ρ_mass t ht_ge]
    exact setIntegral_congr_fun (S.measurableSet_Ω_t ht_ge) fun x hx ↦ (hρ_eq_t x hx).symm
  have hg1_mass_Ω : ∫ x in S.Ω, g x * S.π x ∂volume = 1 := by
    have hρ_mass_Ω : ∫ x in S.Ω, S.ρ t x ∂volume = 1 := by
      rw [setIntegral_eq_of_subset_of_eq_zero_diff S.measurableSet_Ω (S.measurableSet_Ω_t ht_ge)
        (S.Ω_t_subset t ht_ge) (S.ρ_zero_outside t ht_ge), S.ρ_mass t ht_ge]
    rw [← hρ_mass_Ω]
    exact setIntegral_congr_fun S.measurableSet_Ω fun x hx ↦ (hρ_eq_Ω x hx).symm
  have hG_le_g : ∀ x ∈ S.Ω_t t, S.G t ≤ g x := fun x hx ↦ S.G_le_relativeDensity_of_mem ht_ge hx
  have hterm1 := langevin_dirichlet_term_nonpos (g := g) (S.measurableSet_Ω_t ht_ge)
    (fun x hx ↦ (hπ_pos_t x hx).le)
  have hterm2 := birthDeath_dissipation_le (S.measurableSet_Ω_t ht_ge) S.τ₁_nonneg
    (S.G_nonneg ht_ge) hπ_pos_t hρ_eq_t hG_le_g (S.π_integrableOn.mono_set (S.Ω_t_subset t ht_ge))
    hg1_int_t ((S.g_sq_integrableOn t ht_ge).mono_set (S.Ω_t_subset t ht_ge))
    (S.g_cube_integrableOn t ht_ge) hg1_mass_t (S.explorationRate_pos t ht_ge)
  rw [← chiSqDivergence_eq_setIntegral_support S.measurableSet_Ω (S.measurableSet_Ω_t ht_ge)
    (S.Ω_t_subset t ht_ge) (S.ρ_zero_outside t ht_ge), ← BDECSolution.D_def] at hterm2
  have hgHat_ge : ∀ x ∈ S.Ω, infDensityRatio S.Ω S.π (S.ρHat t) ≤ gHat x := fun x hx ↦ by
    dsimp only [gHat]; rw [relativeDensity_apply]
    exact infDensityRatio_le_of_nonneg hx fun y hy ↦
      div_nonneg (S.ρHat_nonneg t ht_ge y hy) (S.π_pos y hy).le
  have hterm3 := mh_dissipation_le S.measurableSet_Ω S.τ₂_nonneg
    (S.infDensityRatio_ρHat_nonneg ht_ge) S.π_pos hρ_eq_Ω hgHat_ge S.π_integrableOn hg1_int_Ω
    (S.g_sq_integrableOn t ht_ge) S.π_mass hg1_mass_Ω (S.mh_integrable t ht_ge)
    (S.explorationRate_pos t ht_ge) (S.explorationRate_le_one ht_ge)
  rw [← BDECSolution.D_def] at hterm3
  have hderiv := S.deriv_D_eq ht
  linarith

/-- Vanishing of $\nabla g_t(x_t)$ at the spatial minimizer $x_t \in \Omega_t$ for $t > 0$. -/
theorem BDECSolution.eucGrad_g_minimizer_eq_zero (S : BDECSolution d) {t : ℝ} (ht : 0 < t) :
    eucGrad (relativeDensity S.π (S.ρ t)) (S.minimizer t) = 0 := by
  refine eucGrad_eq_zero_of_isMinOn_isOpen (S.isOpen_Ω_t t ht.le) (S.minimizer_mem t ht)
    ((contDiffAt_relativeDensity_of_mem S ht.le
      (S.Ω_t_subset t ht.le (S.minimizer_mem t ht))).differentiableAt (by norm_num))
    fun y hy ↦ ?_
  rw [S.minimizer_eq t ht]
  exact S.G_le_relativeDensity_of_mem ht.le hy

/-- Nonnegativity of $\Delta g_t(x_t)$ at the spatial minimizer $x_t \in \Omega_t$ for $t > 0$. -/
theorem BDECSolution.eucLaplacian_g_minimizer_nonneg (S : BDECSolution d) {t : ℝ} (ht : 0 < t) :
    0 ≤ eucLaplacian (relativeDensity S.π (S.ρ t)) (S.minimizer t) := by
  refine eucLaplacian_nonneg_of_isMinOn_isOpen (S.isOpen_Ω_t t ht.le) (S.minimizer_mem t ht)
    (contDiffAt_relativeDensity_of_mem S ht.le (S.Ω_t_subset t ht.le (S.minimizer_mem t ht)))
    fun y hy ↦ ?_
  rw [S.minimizer_eq t ht]
  exact S.G_le_relativeDensity_of_mem ht.le hy

/-- Exact Danskin/envelope derivative identity $\frac{d G_t}{dt} = \partial_t g_t(x_t)$ at $t > 0$
(line 565 of `BDEC.tex`), proved from `hasDerivAt_eq_of_eq_of_le_nhds` and `pde_density`. -/
theorem BDECSolution.deriv_G_eq_bdecRelativeRHS (S : BDECSolution d) {t : ℝ} (ht : 0 < t) :
    deriv S.G t =
      bdecRelativeRHS S.V S.π S.Ω S.τ₁ S.τ₂ (relativeDensity S.π (S.ρ t))
        (relativeDensity S.π (S.ρHat t)) (S.minimizer t) := by
  let x_t : Euc d := S.minimizer t
  have hx_t : x_t ∈ S.Ω_t t := S.minimizer_mem t ht
  have hx_Ω : x_t ∈ S.Ω := S.Ω_t_subset t ht.le hx_t
  let f₁ : ℝ → ℝ := S.G
  let f₂ : ℝ → ℝ := fun s ↦ relativeDensity S.π (S.ρ s) x_t
  have heq : f₁ t = f₂ t := (S.minimizer_eq t ht).symm
  have hle : ∀ᶠ s in 𝓝 t, f₁ s ≤ f₂ s := by
    filter_upwards [S.minimizer_nhds t ht, Ioi_mem_nhds ht] with s hs_mem hs_pos
    exact S.G_le_relativeDensity_of_mem hs_pos.le hs_mem
  have hf₁ : HasDerivAt f₁ (deriv S.G t) t := (S.G_differentiable_pos t ht).hasDerivAt
  have hρ_deriv : HasDerivAt (fun s ↦ S.ρ s x_t)
      (bdecDensityRHS S.V S.π S.Ω (S.Ω_t t) S.τ₁ S.τ₂ (S.ρ t) (S.ρHat t) x_t) t :=
    (S.pde_density t ht.le x_t hx_Ω).hasDerivAt (Ici_mem_nhds ht)
  have hf₂_eq : f₂ = fun s ↦ S.ρ s x_t / S.π x_t := by
    ext s; dsimp only [f₂]; rw [relativeDensity_apply]
  have hf₂ : HasDerivAt f₂
      (bdecDensityRHS S.V S.π S.Ω (S.Ω_t t) S.τ₁ S.τ₂ (S.ρ t) (S.ρHat t) x_t / S.π x_t) t := by
    rw [hf₂_eq]
    exact hρ_deriv.div_const (S.π x_t)
  have hd_eq := hasDerivAt_eq_of_eq_of_le_nhds heq hle hf₁ hf₂
  have hdiv : eucDiv (fun y ↦ (S.π y * relativeDensity S.π (S.ρ t) y) • eucGrad S.V y +
      eucGrad (fun z ↦ S.π z * relativeDensity S.π (S.ρ t) z) y) x_t =
      S.π x_t * (-⟪eucGrad S.V x_t, eucGrad (relativeDensity S.π (S.ρ t)) x_t⟫ +
        eucLaplacian (relativeDensity S.π (S.ρ t)) x_t) :=
    eucDiv_langevinFlux_eq_of_isOpen S.isOpen_Ω hx_Ω
      (fun y hy ↦ (S.π_contDiffAt y hy).differentiableAt (by norm_num))
      (fun y hy ↦ contDiffAt_relativeDensity_of_mem S ht.le hy) S.π_gibbs_grad
  have hRHS_eq : bdecDensityRHS S.V S.π S.Ω (S.Ω_t t) S.τ₁ S.τ₂ (S.ρ t) (S.ρHat t) x_t =
      S.π x_t * bdecRelativeRHS S.V S.π S.Ω S.τ₁ S.τ₂ (relativeDensity S.π (S.ρ t))
        (relativeDensity S.π (S.ρHat t)) x_t := by
    have h1 := bdecDensityRHS_eq_pi_mul_bdecRelativeRHS
      (gHat := relativeDensity S.π (S.ρHat t)) (τ₁ := S.τ₁) (τ₂ := S.τ₂) (x := x_t)
      S.measurableSet_Ω (S.measurableSet_Ω_t ht.le) (S.Ω_t_subset t ht.le)
      (fun y hy ↦ by simp [relativeDensity_apply, S.ρ_zero_outside t ht.le y hy])
      S.π_pos hx_Ω hdiv
    have hρ_eq : (fun y ↦ S.π y * relativeDensity S.π (S.ρ t) y) =ᶠ[𝓝 x_t] S.ρ t := by
      filter_upwards [S.isOpen_Ω.mem_nhds hx_Ω] with y hy
      exact mul_relativeDensity (S.π_pos y hy).ne'
    have hρ_on : ∀ y ∈ S.Ω, S.π y * relativeDensity S.π (S.ρ t) y = S.ρ t y :=
      fun y hy ↦ mul_relativeDensity (S.π_pos y hy).ne'
    have hρHat_on : ∀ y ∈ S.Ω, S.π y * relativeDensity S.π (S.ρHat t) y = S.ρHat t y :=
      fun y hy ↦ mul_relativeDensity (S.π_pos y hy).ne'
    have hdiv_congr : eucDiv (fun y ↦ (S.π y * relativeDensity S.π (S.ρ t) y) • eucGrad S.V y +
          eucGrad (fun z ↦ S.π z * relativeDensity S.π (S.ρ t) z) y) x_t =
        eucDiv (fun y ↦ S.ρ t y • eucGrad S.V y + eucGrad (S.ρ t) y) x_t := by
      rw [eucDiv_apply, eucDiv_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hnhds : (fun y ↦ (S.π y * relativeDensity S.π (S.ρ t) y) • eucGrad S.V y +
            eucGrad (fun z ↦ S.π z * relativeDensity S.π (S.ρ t) z) y) =ᶠ[𝓝 x_t]
          fun y ↦ S.ρ t y • eucGrad S.V y + eucGrad (S.ρ t) y := by
        filter_upwards [S.isOpen_Ω.mem_nhds hx_Ω] with y hy
        have hev : (fun z ↦ S.π z * relativeDensity S.π (S.ρ t) z) =ᶠ[𝓝 y] S.ρ t := by
          filter_upwards [S.isOpen_Ω.mem_nhds hy] with z hz
          exact mul_relativeDensity (S.π_pos z hz).ne'
        have hgrad : eucGrad (fun z ↦ S.π z * relativeDensity S.π (S.ρ t) z) y =
            eucGrad (S.ρ t) y := by
          apply ext_inner_right ℝ; intro w; rw [inner_eucGrad, inner_eucGrad, hev.fderiv_eq]
        rw [hρ_on y hy, hgrad]
      have hcomp := hnhds.mono fun _ hy ↦ congrArg (fun v ↦ v i) hy
      rw [eucPartial_apply, eucPartial_apply, Filter.EventuallyEq.fderiv_eq hcomp]
    have hbd_congr : birthDeathRate (S.Ω_t t) S.π (fun y ↦ S.π y * relativeDensity S.π (S.ρ t) y)
        x_t = birthDeathRate (S.Ω_t t) S.π (S.ρ t) x_t := by
      rw [birthDeathRate_apply, birthDeathRate_apply, hρ_on x_t hx_Ω]
      congr 1
      refine setIntegral_congr_fun (S.measurableSet_Ω_t ht.le) fun y hy ↦ ?_
      rw [hρ_on y (S.Ω_t_subset t ht.le hy)]
    have hmh_congr : ∫ y in S.Ω, mhSymmetricRate S.π (fun z ↦ S.π z *
          relativeDensity S.π (S.ρHat t) z) x_t y *
          (S.π x_t * (S.π y * relativeDensity S.π (S.ρ t) y) -
          S.π y * (S.π x_t * relativeDensity S.π (S.ρ t) x_t)) ∂volume =
        ∫ y in S.Ω, mhSymmetricRate S.π (S.ρHat t) x_t y *
          (S.π x_t * S.ρ t y - S.π y * S.ρ t x_t) ∂volume := by
      refine setIntegral_congr_fun S.measurableSet_Ω fun y hy ↦ ?_
      rw [mhSymmetricRate_apply, mhSymmetricRate_apply, hρHat_on x_t hx_Ω, hρHat_on y hy,
        hρ_on y hy, hρ_on x_t hx_Ω]
    rw [bdecDensityRHS_apply] at h1
    rw [hdiv_congr, hbd_congr, hmh_congr, hρ_on x_t hx_Ω, ← bdecDensityRHS_apply] at h1
    exact h1
  rw [hd_eq, hRHS_eq, mul_div_cancel_left₀ _ (S.π_pos x_t hx_Ω).ne']

/-- Minimum density ratio differential inequality $G'(t) \ge \tau_2 \widehat{G}_t (1 - G_t)$ for
$t > 0$ along `S : BDECSolution d` (Eq. (17) of `BDEC.tex`), proved from `pde_density`,
`eucGrad_g_minimizer_eq_zero`, and `eucLaplacian_g_minimizer_nonneg`. -/
theorem BDECSolution.deriv_G_ge (S : BDECSolution d) {t : ℝ} (ht : 0 < t) :
    S.τ₂ * infDensityRatio S.Ω S.π (S.ρHat t) * (1 - S.G t) ≤ deriv S.G t := by
  rw [S.deriv_G_eq_bdecRelativeRHS ht]
  set g := relativeDensity S.π (S.ρ t)
  set gHat := relativeDensity S.π (S.ρHat t)
  set x_t := S.minimizer t
  have hx_t : x_t ∈ S.Ω_t t := S.minimizer_mem t ht
  have hx_Ω : x_t ∈ S.Ω := S.Ω_t_subset t ht.le hx_t
  have hg_zero : ∀ y ∈ S.Ω \ S.Ω_t t, g y = 0 := fun y hy ↦ by
    simp [g, relativeDensity_apply, S.ρ_zero_outside t ht.le y hy]
  have hmean_eq : meanRelativeDensitySq S.Ω S.π g = meanRelativeDensitySq (S.Ω_t t) S.π g :=
    meanRelativeDensitySq_eq_setIntegral_support S.measurableSet_Ω (S.measurableSet_Ω_t ht.le)
      (S.Ω_t_subset t ht.le) hg_zero
  have hG_le_mean : S.G t ≤ meanRelativeDensitySq S.Ω S.π g := by
    rw [hmean_eq]; exact S.G_le_meanRelativeDensitySq ht.le
  rcases eq_or_lt_of_le S.τ₂_nonneg with hτ₂_zero | hτ₂_pos
  · rw [← hτ₂_zero, zero_mul, zero_mul]
    exact bdecRelativeRHS_at_minimizer_ge_of_tau2_eq_zero S.τ₁_nonneg rfl
      (S.G_nonneg ht.le) hG_le_mean (S.minimizer_eq t ht)
      (S.eucGrad_g_minimizer_eq_zero ht) (S.eucLaplacian_g_minimizer_nonneg ht)
  · have hρ_eq : ∀ y ∈ S.Ω, S.ρ t y = g y * S.π y := fun y hy ↦
      (relativeDensity_mul_cancel (S.π_pos y hy).ne').symm
    have hg1_int : IntegrableOn (fun y ↦ g y * S.π y) S.Ω volume :=
      (S.ρ_integrableOn t ht.le).congr_fun hρ_eq S.measurableSet_Ω
    have hg1_mass : ∫ y in S.Ω, g y * S.π y ∂volume = 1 := by
      have hρ_mass_Ω : ∫ y in S.Ω, S.ρ t y ∂volume = 1 := by
        rw [setIntegral_eq_of_subset_of_eq_zero_diff S.measurableSet_Ω (S.measurableSet_Ω_t ht.le)
          (S.Ω_t_subset t ht.le) (S.ρ_zero_outside t ht.le), S.ρ_mass t ht.le]
      rw [← hρ_mass_Ω]
      exact setIntegral_congr_fun S.measurableSet_Ω fun y hy ↦ (hρ_eq y hy).symm
    have hg_ge : ∀ y ∈ S.Ω, S.G t ≤ g y := fun y hy ↦
      (mul_le_mul_iff_right₀ hτ₂_pos).mp (S.g_global_ge t ht y hy)
    have hgHat_ge : ∀ y ∈ S.Ω, infDensityRatio S.Ω S.π (S.ρHat t) ≤ gHat y := fun y hy ↦ by
      dsimp only [gHat]; rw [relativeDensity_apply]
      exact infDensityRatio_le_of_nonneg hy fun z hz ↦
        div_nonneg (S.ρHat_nonneg t ht.le z hz) (S.π_pos z hz).le
    have hmh_int : IntegrableOn (fun y ↦ min (gHat x_t) (gHat y) * (g y - g x_t) * S.π y)
        S.Ω volume :=
      S.mh_inner_integrable t ht.le x_t hx_Ω
    exact bdecRelativeRHS_at_minimizer_ge S.measurableSet_Ω S.τ₁_nonneg S.τ₂_nonneg
      (S.G_nonneg ht.le) hG_le_mean (S.minimizer_eq t ht) hg_ge (hgHat_ge x_t hx_Ω) hgHat_ge
      (S.eucGrad_g_minimizer_eq_zero ht) (S.eucLaplacian_g_minimizer_nonneg ht)
      (fun y hy ↦ (S.π_pos y hy).le) S.π_integrableOn hg1_int hmh_int S.π_mass hg1_mass

/-- Along any `S : BDECSolution d`, $\bar{g}_t = \int_\Omega g_t^2 \pi\,dx \ge 1$ for
$t \ge 0$. -/
theorem BDECSolution.one_le_meanRelativeDensitySq (S : BDECSolution d) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ meanRelativeDensitySq S.Ω S.π (relativeDensity S.π (S.ρ t)) := by
  have h0 : 0 ≤ S.D t + 1 - 1 / explorationRate (S.Ω_t t) S.π :=
    S.zero_le_D_add_one_sub_inv_explorationRate ht
  have hZ_inv : 1 ≤ 1 / explorationRate (S.Ω_t t) S.π :=
    (le_div_iff₀ (S.explorationRate_pos t ht)).mpr (by linarith [S.explorationRate_le_one ht])
  have hD_eq : S.D t + 1 = meanRelativeDensitySq S.Ω S.π (relativeDensity S.π (S.ρ t)) := by
    rw [BDECSolution.D_def,
      chiSqDivergence_of_eq_mul_pi S.measurableSet_Ω (fun x hx ↦ (S.π_pos x hx).ne')
        fun x hx ↦ (relativeDensity_mul_cancel (S.π_pos x hx).ne').symm]
    ring
  linarith

/-- Logistic minimum-ratio differential inequality
$\tau_1 (1 - G_t) G_t + \tau_2 \widehat{G}_t (1 - G_t) \le G'(t)$ for $t > 0$ along
`S : BDECSolution d`. -/
theorem BDECSolution.deriv_G_ge_logistic (S : BDECSolution d) {t : ℝ} (ht : 0 < t) :
    S.τ₁ * (1 - S.G t) * S.G t + S.τ₂ * infDensityRatio S.Ω S.π (S.ρHat t) * (1 - S.G t) ≤
      deriv S.G t := by
  rw [S.deriv_G_eq_bdecRelativeRHS ht]
  set g := relativeDensity S.π (S.ρ t)
  set gHat := relativeDensity S.π (S.ρHat t)
  set x_t := S.minimizer t
  have hx_Ω : x_t ∈ S.Ω := S.Ω_t_subset t ht.le (S.minimizer_mem t ht)
  have hmean : 1 ≤ meanRelativeDensitySq S.Ω S.π g := S.one_le_meanRelativeDensitySq ht.le
  rcases eq_or_lt_of_le S.τ₂_nonneg with hτ₂_zero | hτ₂_pos
  · rw [← hτ₂_zero, zero_mul, zero_mul, add_zero]
    exact bdecRelativeRHS_at_minimizer_ge_of_tau2_eq_zero_logistic S.τ₁_nonneg rfl
      (S.G_nonneg ht.le) hmean (S.minimizer_eq t ht)
      (S.eucGrad_g_minimizer_eq_zero ht) (S.eucLaplacian_g_minimizer_nonneg ht)
  · have hρ_eq : ∀ y ∈ S.Ω, S.ρ t y = g y * S.π y := fun y hy ↦
      (relativeDensity_mul_cancel (S.π_pos y hy).ne').symm
    have hg1_int : IntegrableOn (fun y ↦ g y * S.π y) S.Ω volume :=
      (S.ρ_integrableOn t ht.le).congr_fun hρ_eq S.measurableSet_Ω
    have hg1_mass : ∫ y in S.Ω, g y * S.π y ∂volume = 1 := by
      have hρ_mass_Ω : ∫ y in S.Ω, S.ρ t y ∂volume = 1 := by
        rw [setIntegral_eq_of_subset_of_eq_zero_diff S.measurableSet_Ω (S.measurableSet_Ω_t ht.le)
          (S.Ω_t_subset t ht.le) (S.ρ_zero_outside t ht.le), S.ρ_mass t ht.le]
      rw [← hρ_mass_Ω]
      exact setIntegral_congr_fun S.measurableSet_Ω fun y hy ↦ (hρ_eq y hy).symm
    have hg_ge : ∀ y ∈ S.Ω, S.G t ≤ g y := fun y hy ↦
      (mul_le_mul_iff_right₀ hτ₂_pos).mp (S.g_global_ge t ht y hy)
    have hgHat_ge : ∀ y ∈ S.Ω, infDensityRatio S.Ω S.π (S.ρHat t) ≤ gHat y := fun y hy ↦ by
      dsimp only [gHat]; rw [relativeDensity_apply]
      exact infDensityRatio_le_of_nonneg hy fun z hz ↦
        div_nonneg (S.ρHat_nonneg t ht.le z hz) (S.π_pos z hz).le
    exact bdecRelativeRHS_at_minimizer_ge_logistic S.measurableSet_Ω S.τ₁_nonneg S.τ₂_nonneg
      (S.G_nonneg ht.le) hmean (S.minimizer_eq t ht) hg_ge (hgHat_ge x_t hx_Ω) hgHat_ge
      (S.eucGrad_g_minimizer_eq_zero ht) (S.eucLaplacian_g_minimizer_nonneg ht)
      (fun y hy ↦ (S.π_pos y hy).le) S.π_integrableOn hg1_int
      (S.mh_inner_integrable t ht.le x_t hx_Ω) S.π_mass hg1_mass

end DerivedPDEBounds

/-! ### 3. Main Exponential Convergence Theorems (`v2` and `v1` Sections 3.1–3.2) -/

section MainConvergenceTheorems

/-- Intermediate Grönwall differential inequality anchored at $0 \le t_0 < t$:
$\frac{d D_t}{dt} \le -(2\tau_1 G_t + 2\tau_2 \widehat{G}_t)(D_t + 1 - 1 / Z_{t_0})$. -/
theorem chiSqDivergence_deriv_le_of_lt (S : BDECSolution d) {t₀ t : ℝ} (ht₀ : 0 ≤ t₀)
    (ht : t₀ < t) :
    deriv S.D t ≤
      -(2 * S.τ₁ * S.G t + 2 * S.τ₂ * infDensityRatio S.Ω S.π (S.ρHat t)) *
        (S.D t + 1 - 1 / explorationRate (S.Ω_t t₀) S.π) := by
  have ht_pos : 0 < t := lt_of_le_of_lt ht₀ ht
  have h1 := S.deriv_D_le ht_pos
  have hZ_mono : explorationRate (S.Ω_t t₀) S.π ≤ explorationRate (S.Ω_t t) S.π :=
    S.explorationRate_mono ht₀ ht.le
  have hZ_inv : 1 / explorationRate (S.Ω_t t) S.π ≤ 1 / explorationRate (S.Ω_t t₀) S.π :=
    one_div_le_one_div_of_le (S.explorationRate_pos t₀ ht₀) hZ_mono
  have hD_le : S.D t + 1 - 1 / explorationRate (S.Ω_t t₀) S.π ≤
      S.D t + 1 - 1 / explorationRate (S.Ω_t t) S.π := by linarith
  have hrate_nonneg : 0 ≤ 2 * S.τ₁ * S.G t + 2 * S.τ₂ * infDensityRatio S.Ω S.π (S.ρHat t) := by
    have hG := S.G_nonneg ht_pos.le
    have hGh := S.infDensityRatio_ρHat_nonneg ht_pos.le
    have hτ₁ := S.τ₁_nonneg; have hτ₂ := S.τ₂_nonneg; positivity
  nlinarith

/-- Exponential lower bound $G_t \ge 1 - (1 - G_{t_0}) e^{-\tau_2 c (t - t_0)}$ along BDEC for
all $0 \le t_0 \le t$ whenever $\widehat{G}_s \ge c$ for $s \ge t_0$. -/
theorem min_ratio_ge_one_sub_exp (S : BDECSolution d) {t₀ t c : ℝ} (ht₀ : 0 ≤ t₀)
    (hc_le : ∀ s ≥ t₀, c ≤ infDensityRatio S.Ω S.π (S.ρHat s)) (ht : t₀ ≤ t) :
    1 - (1 - S.G t₀) * Real.exp (-S.τ₂ * c * (t - t₀)) ≤ S.G t := by
  rcases eq_or_lt_of_le ht with rfl | ht_lt
  · simp
  · have hsub : Icc t₀ t ⊆ Ici 0 := fun s hs ↦ ht₀.trans hs.1
    refine min_ratio_lower_bound_of_deriv_ge ht (S.G_continuousOn.mono hsub)
      (fun s hs ↦ S.G_differentiable_pos s (lt_of_le_of_lt ht₀ hs.1)) (fun s hs ↦ ?_)
    have hs_pos : 0 < s := lt_of_le_of_lt ht₀ hs.1
    have h1 := S.deriv_G_ge hs_pos
    rcases eq_or_lt_of_le S.τ₂_nonneg with hτ₂_zero | hτ₂_pos
    · rw [← hτ₂_zero, zero_mul, zero_mul] at h1 ⊢; exact h1
    · have h1_sub_G : 0 ≤ 1 - S.G s := sub_nonneg.mpr (S.G_le_one_of_tau2_pos hτ₂_pos hs_pos)
      have hc_s : c ≤ infDensityRatio S.Ω S.π (S.ρHat s) := hc_le s hs.1.le
      have h2 : S.τ₂ * c * (1 - S.G s) ≤
          S.τ₂ * infDensityRatio S.Ω S.π (S.ρHat s) * (1 - S.G s) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_s S.τ₂_nonneg) h1_sub_G
      exact h2.trans h1

/-- Exponential time-threshold lower bound $G_t \ge e^{-M}$ along BDEC once
$t \ge t_0 - (c \tau_2)^{-1} \log(1 - e^{-M})$ (Lemma 3.3 part 2 / Eq. `\label{eq:inf_g}`). -/
theorem min_ratio_ge_exp_neg (S : BDECSolution d) {t₀ t c M : ℝ} (hτ₂ : 0 < S.τ₂)
    (ht₀ : 0 ≤ t₀) (hc : 0 < c) (hM : 0 < M)
    (hc_le : ∀ s ≥ t₀, c ≤ infDensityRatio S.Ω S.π (S.ρHat s))
    (ht : t₀ - (c * S.τ₂)⁻¹ * Real.log (1 - Real.exp (-M)) ≤ t) :
    Real.exp (-M) ≤ S.G t := by
  have hexp_pos : 0 < Real.exp (-M) := Real.exp_pos (-M)
  have hexp_lt : Real.exp (-M) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hM)
  have h1m_pos : 0 < 1 - Real.exp (-M) := sub_pos.mpr hexp_lt
  have hlog_neg : Real.log (1 - Real.exp (-M)) < 0 :=
    Real.log_neg h1m_pos (sub_lt_self 1 hexp_pos)
  have hct_pos : 0 < c * S.τ₂ := mul_pos hc hτ₂
  have ht₀_le : t₀ ≤ t := by
    have hneg : (c * S.τ₂)⁻¹ * Real.log (1 - Real.exp (-M)) < 0 :=
      mul_neg_of_pos_of_neg (inv_pos.mpr hct_pos) hlog_neg
    linarith
  have hmin := min_ratio_ge_one_sub_exp S ht₀ hc_le ht₀_le
  have hexp_bound : Real.exp (-S.τ₂ * c * (t - t₀)) ≤ 1 - Real.exp (-M) := by
    have hmul : -Real.log (1 - Real.exp (-M)) ≤ (c * S.τ₂) * (t - t₀) := by
      have h1 : -((c * S.τ₂)⁻¹ * Real.log (1 - Real.exp (-M))) ≤ t - t₀ := by linarith
      calc -Real.log (1 - Real.exp (-M))
          = (c * S.τ₂) * -((c * S.τ₂)⁻¹ * Real.log (1 - Real.exp (-M))) := by
              field_simp [hct_pos.ne']
        _ ≤ (c * S.τ₂) * (t - t₀) := mul_le_mul_of_nonneg_left h1 hct_pos.le
    have harg : -S.τ₂ * c * (t - t₀) ≤ Real.log (1 - Real.exp (-M)) := by linarith
    simpa only [Real.exp_log h1m_pos] using Real.exp_le_exp.mpr harg
  have hG0 : 1 - S.G t₀ ≤ 1 := by linarith [S.G_nonneg ht₀]
  have hprod : (1 - S.G t₀) * Real.exp (-S.τ₂ * c * (t - t₀)) ≤
      Real.exp (-S.τ₂ * c * (t - t₀)) :=
    mul_le_of_le_one_left (Real.exp_nonneg _) hG0
  linarith

/-- Logistic minimum-ratio lower bound $G_t \ge \frac{1}{e^{-(t - t_1)}(e^M - 1) + 1}$
for $t \ge t_1 \ge 0$ when $\tau_1 = 1$, $M \ge 0$, and $G_{t_1} \ge e^{-M}$
(Lemma 3.4 `\label{lem:G_t_lower_2}`). -/
theorem min_ratio_logistic_lower_bound (S : BDECSolution d) {t₁ t M : ℝ}
    (hτ₁ : S.τ₁ = 1) (ht₁ : 0 ≤ t₁) (hM : 0 ≤ M) (hG₁ : Real.exp (-M) ≤ S.G t₁)
    (ht : t₁ ≤ t) :
    1 / (Real.exp (-(t - t₁)) * (Real.exp M - 1) + 1) ≤ S.G t := by
  have hsub : Icc t₁ t ⊆ Ici 0 := fun s hs ↦ ht₁.trans hs.1
  refine min_ratio_logistic_lower_bound_of_deriv_ge ht hM hG₁
    (fun s hs ↦ S.G_nonneg (hsub hs)) (S.G_continuousOn.mono hsub)
    (fun s hs ↦ S.G_differentiable_pos s (lt_of_le_of_lt ht₁ hs.1)) fun s hs ↦ ?_
  have hs_pos : 0 < s := lt_of_le_of_lt ht₁ hs.1
  have h1 := S.deriv_G_ge_logistic hs_pos
  rw [hτ₁, one_mul] at h1
  rcases eq_or_lt_of_le S.τ₂_nonneg with hτ₂_zero | hτ₂_pos
  · rw [← hτ₂_zero, zero_mul, zero_mul, add_zero] at h1
    linarith
  · have h1_sub_G : 0 ≤ 1 - S.G s := sub_nonneg.mpr (S.G_le_one_of_tau2_pos hτ₂_pos hs_pos)
    have hGh : 0 ≤ infDensityRatio S.Ω S.π (S.ρHat s) := S.infDensityRatio_ρHat_nonneg hs_pos.le
    have hmh_nn : 0 ≤ S.τ₂ * infDensityRatio S.Ω S.π (S.ρHat s) * (1 - S.G s) := by positivity
    linarith

/-- **Local exponential convergence of the exploration-adjusted $\chi^2$-divergence along BDEC**
(Theorem 1 / Eq. (20) of `BDEC.tex`, sharp exponent):
for any `S : BDECSolution d` with $\tau_1, \tau_2 > 0$, $t_0 \ge 0$, and $c > 0$ satisfying
$\widehat{G}_s \ge c$ for all $s \ge t_0$, every $t \ge t_0$ satisfies
$D_t + 1 - 1 / Z_{t_0} \le (D_{t_0} + 1 - 1 / Z_{t_0})
\exp(-\kappa_1 (t - t_0) - \kappa_2 e^{-c \tau_2 (t - t_0)} + \kappa_2)$. -/
theorem chiSqDivergence_local_exponential_decay (S : BDECSolution d) {t₀ t : ℝ} (c : ℝ)
    (hτ₁ : 0 < S.τ₁) (hτ₂ : 0 < S.τ₂) (ht₀ : 0 ≤ t₀) (hc : 0 < c)
    (hc_le : ∀ s ≥ t₀, c ≤ infDensityRatio S.Ω S.π (S.ρHat s)) (ht : t₀ ≤ t) :
    S.D t + 1 - 1 / explorationRate (S.Ω_t t₀) S.π ≤
      (S.D t₀ + 1 - 1 / explorationRate (S.Ω_t t₀) S.π) *
        Real.exp (-bdecKappa1 S.τ₁ S.τ₂ c * (t - t₀) -
          bdecKappa2 S.τ₁ S.τ₂ c (S.G t₀) * Real.exp (-c * S.τ₂ * (t - t₀)) +
          bdecKappa2 S.τ₁ S.τ₂ c (S.G t₀)) := by
  set κ₁ := bdecKappa1 S.τ₁ S.τ₂ c
  set κ₂ := bdecKappa2 S.τ₁ S.τ₂ c (S.G t₀)
  set Z₀ := explorationRate (S.Ω_t t₀) S.π
  let r_low : ℝ → ℝ := fun s ↦ κ₁ - 2 * S.τ₁ * (1 - S.G t₀) * Real.exp (-c * S.τ₂ * (s - t₀))
  let Φ : ℝ → ℝ := fun s ↦ κ₁ * (s - t₀) + κ₂ * Real.exp (-c * S.τ₂ * (s - t₀)) - κ₂
  let H : ℝ → ℝ := fun s ↦ (S.D s + 1 - 1 / Z₀) * Real.exp (Φ s)
  have hΦ_t₀ : Φ t₀ = 0 := by
    dsimp only [Φ]; rw [sub_self, mul_zero, mul_zero, Real.exp_zero, mul_one, zero_add, sub_self]
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ (r_low s) s := fun s ↦ by
    have hd1 : HasDerivAt (fun u ↦ κ₁ * (u - t₀)) (κ₁ * 1) s :=
      ((hasDerivAt_id s).sub_const t₀).const_mul κ₁
    have hd_lin : HasDerivAt (fun u ↦ -c * S.τ₂ * (u - t₀)) (-c * S.τ₂ * 1) s :=
      ((hasDerivAt_id s).sub_const t₀).const_mul (-c * S.τ₂)
    have hd2 : HasDerivAt (fun u ↦ κ₂ * Real.exp (-c * S.τ₂ * (u - t₀)))
        (κ₂ * (Real.exp (-c * S.τ₂ * (s - t₀)) * (-c * S.τ₂ * 1))) s :=
      hd_lin.exp.const_mul κ₂
    have hd := (hd1.add hd2).sub_const κ₂
    convert hd using 1
    dsimp only [r_low, κ₂]; rw [bdecKappa2_def]
    have hτ₂_ne : S.τ₂ ≠ 0 := hτ₂.ne'; have hc_ne : c ≠ 0 := hc.ne'
    field_simp [hτ₂_ne, hc_ne]; ring
  have hH_deriv : ∀ s > 0, HasDerivAt H
      ((deriv S.D s + r_low s * (S.D s + 1 - 1 / Z₀)) * Real.exp (Φ s)) s := fun s hs_pos ↦ by
    have hdD : HasDerivAt (fun u ↦ S.D u + 1 - 1 / Z₀) (deriv S.D s) s := by
      have hd := (S.hasDerivAt_D hs_pos).add_const (1 : ℝ) |>.sub_const (1 / Z₀)
      simpa only [(S.hasDerivAt_D hs_pos).deriv] using hd
    have hmul := hdD.mul (hΦ_deriv s).exp
    convert hmul using 1; ring
  have hsub : Icc t₀ t ⊆ Ici 0 := fun s hs ↦ ht₀.trans hs.1
  have hH_cont : ContinuousOn H (Icc t₀ t) :=
    ((S.D_continuousOn.mono hsub).add continuousOn_const |>.sub
      continuousOn_const).mul (Real.continuous_exp.comp
        ((continuous_const.mul (continuous_id.sub continuous_const)).add
          (continuous_const.mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_id.sub continuous_const))))
          |>.sub continuous_const)).continuousOn
  have hH_anti : AntitoneOn H (Icc t₀ t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) hH_cont (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact (hH_deriv s (lt_of_le_of_lt ht₀ hs.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      have hs_ge : t₀ ≤ s := hs.1.le
      have hs_pos : 0 < s := lt_of_le_of_lt ht₀ hs.1
      rw [(hH_deriv s hs_pos).deriv]
      have hG_bound : 1 - (1 - S.G t₀) * Real.exp (-S.τ₂ * c * (s - t₀)) ≤ S.G s :=
        min_ratio_ge_one_sub_exp S ht₀ hc_le hs_ge
      have hexp_eq : Real.exp (-S.τ₂ * c * (s - t₀)) = Real.exp (-c * S.τ₂ * (s - t₀)) := by
        congr 1; ring
      rw [hexp_eq] at hG_bound
      have hexp_le_one : Real.exp (-c * S.τ₂ * (s - t₀)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have h1 : 0 ≤ c * S.τ₂ * (s - t₀) :=
          mul_nonneg (mul_nonneg hc.le hτ₂.le) (sub_nonneg.mpr hs_ge)
        linarith
      have h1_sub_G0_le : 1 - S.G t₀ ≤ 1 := by linarith [S.G_nonneg ht₀]
      have hprod_le_one : (1 - S.G t₀) * Real.exp (-c * S.τ₂ * (s - t₀)) ≤ 1 := by
        have h0 : 0 ≤ Real.exp (-c * S.τ₂ * (s - t₀)) := Real.exp_nonneg _
        nlinarith
      have hr_low_eq : r_low s =
          2 * S.τ₁ * (1 - (1 - S.G t₀) * Real.exp (-c * S.τ₂ * (s - t₀))) + 2 * c * S.τ₂ := by
        dsimp only [r_low, κ₁]; rw [bdecKappa1_def]; ring
      have hr_low_nonneg : 0 ≤ r_low s := by
        rw [hr_low_eq]
        have h1 : 0 ≤ 1 - (1 - S.G t₀) * Real.exp (-c * S.τ₂ * (s - t₀)) :=
          sub_nonneg.mpr hprod_le_one
        positivity
      have hc_s : c ≤ infDensityRatio S.Ω S.π (S.ρHat s) := hc_le s hs_ge
      have hr_low_le :
          r_low s ≤ 2 * S.τ₁ * S.G s + 2 * S.τ₂ * infDensityRatio S.Ω S.π (S.ρHat s) := by
        rw [hr_low_eq]; nlinarith
      have hZ_mono : Z₀ ≤ explorationRate (S.Ω_t s) S.π := S.explorationRate_mono ht₀ hs_ge
      have hZ_inv : 1 / explorationRate (S.Ω_t s) S.π ≤ 1 / Z₀ :=
        one_div_le_one_div_of_le (S.explorationRate_pos t₀ ht₀) hZ_mono
      have hD_le : S.D s + 1 - 1 / Z₀ ≤ S.D s + 1 - 1 / explorationRate (S.Ω_t s) S.π := by
        linarith
      have hD_nonneg : 0 ≤ S.D s + 1 - 1 / explorationRate (S.Ω_t s) S.π :=
        S.zero_le_D_add_one_sub_inv_explorationRate hs_pos.le
      have hmul1 : r_low s * (S.D s + 1 - 1 / Z₀) ≤
          r_low s * (S.D s + 1 - 1 / explorationRate (S.Ω_t s) S.π) :=
        mul_le_mul_of_nonneg_left hD_le hr_low_nonneg
      have hmul2 : r_low s * (S.D s + 1 - 1 / explorationRate (S.Ω_t s) S.π) ≤
          (2 * S.τ₁ * S.G s + 2 * S.τ₂ * infDensityRatio S.Ω S.π (S.ρHat s)) *
            (S.D s + 1 - 1 / explorationRate (S.Ω_t s) S.π) :=
        mul_le_mul_of_nonneg_right hr_low_le hD_nonneg
      have hderiv_D := S.deriv_D_le hs_pos
      have hsum_nonpos : deriv S.D s + r_low s * (S.D s + 1 - 1 / Z₀) ≤ 0 := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg hsum_nonpos (Real.exp_nonneg _)
  have hle : H t ≤ H t₀ := hH_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [H] at hle
  rw [hΦ_t₀, Real.exp_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (-Φ t))
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  have hexp_neg : -Φ t = -κ₁ * (t - t₀) - κ₂ * Real.exp (-c * S.τ₂ * (t - t₀)) + κ₂ := by
    dsimp only [Φ]; ring
  rw [hexp_neg] at hmul; exact hmul

/-- **Asymptotic exponential convergence of $\chi^2$-divergence** once $\Omega_{t_0} = \Omega$
(Corollary 1 / Eq. (13) of `BDEC.tex`):
$D_t \le D_{t_0} \exp(-\kappa_1 (t - t_0) - \kappa_2 e^{-c \tau_2 (t - t_0)} + \kappa_2)$. -/
theorem chiSqDivergence_asymptotic_exponential_decay (S : BDECSolution d) {t₀ t : ℝ} (c : ℝ)
    (hτ₁ : 0 < S.τ₁) (hτ₂ : 0 < S.τ₂) (ht₀ : 0 ≤ t₀) (hc : 0 < c)
    (hsupp : S.Ω_t t₀ = S.Ω) (hc_le : ∀ s ≥ t₀, c ≤ infDensityRatio S.Ω S.π (S.ρHat s))
    (ht : t₀ ≤ t) :
    S.D t ≤ S.D t₀ * Real.exp (-bdecKappa1 S.τ₁ S.τ₂ c * (t - t₀) -
      bdecKappa2 S.τ₁ S.τ₂ c (S.G t₀) * Real.exp (-c * S.τ₂ * (t - t₀)) +
      bdecKappa2 S.τ₁ S.τ₂ c (S.G t₀)) := by
  have hloc := chiSqDivergence_local_exponential_decay S c hτ₁ hτ₂ ht₀ hc hc_le ht
  have hZ₀ : explorationRate (S.Ω_t t₀) S.π = 1 := by
    rw [hsupp, explorationRate_self_eq_one S.π_mass]
  rw [hZ₀, div_one, add_sub_cancel_right, add_sub_cancel_right] at hloc
  exact hloc

/-- **Pure Birth–Death Langevin ($\tau_2 = 0$) decay of the adjusted $\chi^2$-divergence**
(sharp Remark 1.4 of `BDEC.tex`): when $\tau_1 > 0$ and $\tau_2 = 0$, $G_s$ is nondecreasing for
$s \ge t_0 \ge 0$ and
$D_t + 1 - 1 / Z_{t_0} \le (D_{t_0} + 1 - 1 / Z_{t_0}) e^{-2 \tau_1 G_{t_0} (t - t_0)}$
for all $t \ge t_0$. -/
theorem chiSqDivergence_decay_of_tau2_eq_zero (S : BDECSolution d) {t₀ t : ℝ} (hτ₁ : 0 < S.τ₁)
    (hτ₂ : S.τ₂ = 0) (ht₀ : 0 ≤ t₀) (ht : t₀ ≤ t) :
    S.D t + 1 - 1 / explorationRate (S.Ω_t t₀) S.π ≤
      (S.D t₀ + 1 - 1 / explorationRate (S.Ω_t t₀) S.π) *
        Real.exp (-2 * S.τ₁ * S.G t₀ * (t - t₀)) := by
  have hG_mono : ∀ s ∈ Icc t₀ t, S.G t₀ ≤ S.G s := fun s hs ↦ by
    have h := min_ratio_ge_one_sub_exp S (c := 0) ht₀ (fun u hu ↦
      S.infDensityRatio_ρHat_nonneg (ht₀.trans hu)) hs.1
    rw [hτ₂, neg_zero, zero_mul, zero_mul, Real.exp_zero, mul_one, sub_sub_cancel] at h
    exact h
  set Z₀ := explorationRate (S.Ω_t t₀) S.π
  set r := 2 * S.τ₁ * S.G t₀
  let H : ℝ → ℝ := fun s ↦ (S.D s + 1 - 1 / Z₀) * Real.exp (r * (s - t₀))
  have hH_deriv : ∀ s > 0, HasDerivAt H
      ((deriv S.D s + r * (S.D s + 1 - 1 / Z₀)) * Real.exp (r * (s - t₀))) s := fun s hs_pos ↦ by
    have hdD : HasDerivAt (fun u ↦ S.D u + 1 - 1 / Z₀) (deriv S.D s) s := by
      have hd := (S.hasDerivAt_D hs_pos).add_const (1 : ℝ) |>.sub_const (1 / Z₀)
      simpa only [(S.hasDerivAt_D hs_pos).deriv] using hd
    have hdE : HasDerivAt (fun u ↦ r * (u - t₀)) (r * 1) s :=
      ((hasDerivAt_id s).sub_const t₀).const_mul r
    have hmul := hdD.mul hdE.exp
    convert hmul using 1; ring
  have hsub : Icc t₀ t ⊆ Ici 0 := fun s hs ↦ ht₀.trans hs.1
  have hH_cont : ContinuousOn H (Icc t₀ t) :=
    ((S.D_continuousOn.mono hsub).add continuousOn_const |>.sub
      continuousOn_const).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hH_anti : AntitoneOn H (Icc t₀ t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ t) hH_cont (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact (hH_deriv s (lt_of_le_of_lt ht₀ hs.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      have hs_ge : t₀ ≤ s := hs.1.le
      have hs_pos : 0 < s := lt_of_le_of_lt ht₀ hs.1
      rw [(hH_deriv s hs_pos).deriv]
      have hGs : S.G t₀ ≤ S.G s := hG_mono s ⟨hs.1.le, hs.2.le⟩
      have hr_nonneg : 0 ≤ r := mul_nonneg (by positivity) (S.G_nonneg ht₀)
      have hr_le : r ≤ 2 * S.τ₁ * S.G s + 2 * S.τ₂ * infDensityRatio S.Ω S.π (S.ρHat s) := by
        rw [hτ₂, mul_zero, zero_mul, add_zero]
        exact mul_le_mul_of_nonneg_left hGs (by positivity)
      have hZ_mono : Z₀ ≤ explorationRate (S.Ω_t s) S.π := S.explorationRate_mono ht₀ hs_ge
      have hZ_inv : 1 / explorationRate (S.Ω_t s) S.π ≤ 1 / Z₀ :=
        one_div_le_one_div_of_le (S.explorationRate_pos t₀ ht₀) hZ_mono
      have hD_le : S.D s + 1 - 1 / Z₀ ≤ S.D s + 1 - 1 / explorationRate (S.Ω_t s) S.π := by
        linarith
      have hD_nonneg : 0 ≤ S.D s + 1 - 1 / explorationRate (S.Ω_t s) S.π :=
        S.zero_le_D_add_one_sub_inv_explorationRate hs_pos.le
      have hmul1 : r * (S.D s + 1 - 1 / Z₀) ≤
          r * (S.D s + 1 - 1 / explorationRate (S.Ω_t s) S.π) :=
        mul_le_mul_of_nonneg_left hD_le hr_nonneg
      have hmul2 : r * (S.D s + 1 - 1 / explorationRate (S.Ω_t s) S.π) ≤
          (2 * S.τ₁ * S.G s + 2 * S.τ₂ * infDensityRatio S.Ω S.π (S.ρHat s)) *
            (S.D s + 1 - 1 / explorationRate (S.Ω_t s) S.π) :=
        mul_le_mul_of_nonneg_right hr_le hD_nonneg
      have hderiv_D := S.deriv_D_le hs_pos
      have hsum_nonpos : deriv S.D s + r * (S.D s + 1 - 1 / Z₀) ≤ 0 := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg hsum_nonpos (Real.exp_nonneg _)
  have hle : H t ≤ H t₀ := hH_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [H] at hle
  rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (-(r * (t - t₀))))
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  have hexp_eq : -(r * (t - t₀)) = -2 * S.τ₁ * S.G t₀ * (t - t₀) := by dsimp only [r]; ring
  rw [hexp_eq] at hmul; exact hmul

private lemma log_exp_sub_one_sub_log_pos {M δ : ℝ} (hM : 0 < M)
    (hδ : δ ∈ Ioo (0 : ℝ) (1 - Real.exp (-M))) :
    0 < Real.log (Real.exp M - 1) - Real.log δ := by
  have hlt : δ < Real.exp M - 1 := by
    have h1 : δ * Real.exp M < (1 - Real.exp (-M)) * Real.exp M :=
      mul_lt_mul_of_pos_right hδ.2 (Real.exp_pos M)
    have h2 : (1 - Real.exp (-M)) * Real.exp M = Real.exp M - 1 := by
      rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 : δ < δ * Real.exp M := lt_mul_of_one_lt_right hδ.1 (Real.one_lt_exp_iff.mpr hM)
    linarith
  exact sub_pos.mpr (Real.log_lt_log hδ.1 hlt)

private lemma min_ratio_ge_one_sub_delta_of_logistic (S : BDECSolution d) {t₁ t M δ : ℝ}
    (hτ₁ : S.τ₁ = 1) (ht₁ : 0 ≤ t₁) (hM : 0 < M) (hG₁ : Real.exp (-M) ≤ S.G t₁)
    (hδ : δ ∈ Ioo (0 : ℝ) (1 - Real.exp (-M)))
    (ht : t₁ + Real.log (Real.exp M - 1) - Real.log δ ≤ t) :
    1 - δ ≤ S.G t := by
  have hpos_wait : 0 < Real.log (Real.exp M - 1) - Real.log δ :=
    log_exp_sub_one_sub_log_pos hM hδ
  have ht₁_le : t₁ ≤ t := by linarith
  have hlog := min_ratio_logistic_lower_bound S hτ₁ ht₁ hM.le hG₁ ht₁_le
  have hem_pos : 0 < Real.exp M - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hM)
  have hexp_le : Real.exp (-(t - t₁)) * (Real.exp M - 1) ≤ δ := by
    have harg : -(t - t₁) ≤ Real.log δ - Real.log (Real.exp M - 1) := by linarith
    have hexp := Real.exp_le_exp.mpr harg
    rw [Real.exp_sub, Real.exp_log hδ.1, Real.exp_log hem_pos] at hexp
    exact (le_div_iff₀ hem_pos).mp hexp
  have hden_pos : 0 < Real.exp (-(t - t₁)) * (Real.exp M - 1) + 1 := by positivity
  have h1_δ_le : 1 - δ ≤ 1 / (1 + δ) :=
    (le_div_iff₀ (by linarith [hδ.1])).mpr (by nlinarith [sq_nonneg δ])
  have hinv_le : 1 / (1 + δ) ≤ 1 / (Real.exp (-(t - t₁)) * (Real.exp M - 1) + 1) :=
    one_div_le_one_div_of_le hden_pos (by linarith)
  exact h1_δ_le.trans (hinv_le.trans hlog)

private lemma chiSqDivergence_decay_of_min_ratio_ge (S : BDECSolution d) {tStar t c δ : ℝ}
    (htStar : 0 ≤ tStar) (ht : tStar ≤ t) (hc : 0 ≤ c) (hδ : δ ≤ 1)
    (hc_le : ∀ s ≥ tStar, c ≤ infDensityRatio S.Ω S.π (S.ρHat s))
    (hG_le : ∀ s ≥ tStar, 1 - δ ≤ S.G s) :
    S.D t + 1 - 1 / explorationRate (S.Ω_t tStar) S.π ≤
      (S.D tStar + 1 - 1 / explorationRate (S.Ω_t tStar) S.π) *
        Real.exp (-2 * (S.τ₂ * c + S.τ₁ * (1 - δ)) * (t - tStar)) := by
  set Z₀ := explorationRate (S.Ω_t tStar) S.π
  set r := 2 * (S.τ₂ * c + S.τ₁ * (1 - δ))
  let H : ℝ → ℝ := fun s ↦ (S.D s + 1 - 1 / Z₀) * Real.exp (r * (s - tStar))
  have hH_deriv : ∀ s > 0, HasDerivAt H
      ((deriv S.D s + r * (S.D s + 1 - 1 / Z₀)) * Real.exp (r * (s - tStar))) s :=
    fun s hs_pos ↦ by
      have hdD : HasDerivAt (fun u ↦ S.D u + 1 - 1 / Z₀) (deriv S.D s) s := by
        have hd := (S.hasDerivAt_D hs_pos).add_const (1 : ℝ) |>.sub_const (1 / Z₀)
        simpa only [(S.hasDerivAt_D hs_pos).deriv] using hd
      have hdE : HasDerivAt (fun u ↦ r * (u - tStar)) (r * 1) s :=
        ((hasDerivAt_id s).sub_const tStar).const_mul r
      have hmul := hdD.mul hdE.exp
      convert hmul using 1; ring
  have hsub : Icc tStar t ⊆ Ici 0 := fun s hs ↦ htStar.trans hs.1
  have hH_cont : ContinuousOn H (Icc tStar t) :=
    ((S.D_continuousOn.mono hsub).add continuousOn_const |>.sub
      continuousOn_const).mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn
  have hH_anti : AntitoneOn H (Icc tStar t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc tStar t) hH_cont (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      exact (hH_deriv s (lt_of_le_of_lt htStar hs.1)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hs
      have hs_ge : tStar ≤ s := hs.1.le
      have hs_pos : 0 < s := lt_of_le_of_lt htStar hs.1
      rw [(hH_deriv s hs_pos).deriv]
      have hr_nonneg : 0 ≤ r := by
        have hτ₁ := S.τ₁_nonneg; have hτ₂ := S.τ₂_nonneg; have h1δ : 0 ≤ 1 - δ := by linarith
        positivity
      have hr_le : r ≤ 2 * S.τ₁ * S.G s + 2 * S.τ₂ * infDensityRatio S.Ω S.π (S.ρHat s) := by
        have hGs := hG_le s hs_ge
        have hcs := hc_le s hs_ge
        have hτ₁ := S.τ₁_nonneg; have hτ₂ := S.τ₂_nonneg
        dsimp only [r]; nlinarith
      have hZ_mono : Z₀ ≤ explorationRate (S.Ω_t s) S.π := S.explorationRate_mono htStar hs_ge
      have hZ_inv : 1 / explorationRate (S.Ω_t s) S.π ≤ 1 / Z₀ :=
        one_div_le_one_div_of_le (S.explorationRate_pos tStar htStar) hZ_mono
      have hD_le : S.D s + 1 - 1 / Z₀ ≤ S.D s + 1 - 1 / explorationRate (S.Ω_t s) S.π := by
        linarith
      have hD_nonneg : 0 ≤ S.D s + 1 - 1 / explorationRate (S.Ω_t s) S.π :=
        S.zero_le_D_add_one_sub_inv_explorationRate hs_pos.le
      have hmul1 : r * (S.D s + 1 - 1 / Z₀) ≤
          r * (S.D s + 1 - 1 / explorationRate (S.Ω_t s) S.π) :=
        mul_le_mul_of_nonneg_left hD_le hr_nonneg
      have hmul2 : r * (S.D s + 1 - 1 / explorationRate (S.Ω_t s) S.π) ≤
          (2 * S.τ₁ * S.G s + 2 * S.τ₂ * infDensityRatio S.Ω S.π (S.ρHat s)) *
            (S.D s + 1 - 1 / explorationRate (S.Ω_t s) S.π) :=
        mul_le_mul_of_nonneg_right hr_le hD_nonneg
      have hderiv_D := S.deriv_D_le hs_pos
      have hsum_nonpos : deriv S.D s + r * (S.D s + 1 - 1 / Z₀) ≤ 0 := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg hsum_nonpos (Real.exp_nonneg _)
  have hle : H t ≤ H tStar := hH_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp only [H] at hle
  rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_nonneg (-(r * (t - tStar))))
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul
  have hexp_eq : -(r * (t - tStar)) = -2 * (S.τ₂ * c + S.τ₁ * (1 - δ)) * (t - tStar) := by
    dsimp only [r]; ring
  rw [hexp_eq] at hmul; exact hmul

/-- **Asymptotic exponential convergence of $\chi^2$-divergence** once $\Omega_{t_0} = \Omega$
and $\tau_1 = 1$, $\tau_2 > 0$ (Theorem 3.5 part 2 / Eq. `\label{eq:The4.1}`, `main.tex:534–540`):
for any $\delta \in (0, 1 - \tau_2 c)$ and all $t \ge t_*$,
$D_t \le D_{t_*} \exp(-2 (\tau_2 c + 1 - \delta) (t - t_*))$. -/
theorem chiSqDivergence_theorem_main_asymptotic (S : BDECSolution d) {t₀ t c δ : ℝ}
    (hτ₁ : S.τ₁ = 1) (hτ₂ : 0 < S.τ₂) (ht₀ : 0 ≤ t₀) (hc : 0 < c)
    (hsupp : S.Ω_t t₀ = S.Ω) (hc_le : ∀ s ≥ t₀, c ≤ infDensityRatio S.Ω S.π (S.ρHat s))
    (hδ : δ ∈ Ioo (0 : ℝ) (1 - S.τ₂ * c))
    (ht : t₀ - Real.log δ + (S.τ₂ * c)⁻¹ * Real.log (1 / (S.τ₂ * c)) -
      ((S.τ₂ * c)⁻¹ - 1) * Real.log ((S.τ₂ * c)⁻¹ - 1) ≤ t) :
    let tStar := t₀ - Real.log δ + (S.τ₂ * c)⁻¹ * Real.log (1 / (S.τ₂ * c)) -
      ((S.τ₂ * c)⁻¹ - 1) * Real.log ((S.τ₂ * c)⁻¹ - 1)
    S.D t ≤ S.D tStar * Real.exp (-2 * (S.τ₂ * c + 1 - δ) * (t - tStar)) := by
  intro tStar
  set p := S.τ₂ * c
  have hp_pos : 0 < p := mul_pos hτ₂ hc
  have hp_lt_one : p < 1 := by linarith [hδ.1, hδ.2]
  have hM_pos : 0 < -Real.log p := neg_pos.mpr (Real.log_neg hp_pos hp_lt_one)
  set M := -Real.log p
  have hexp_neg_M : Real.exp (-M) = p := by dsimp only [M]; rw [neg_neg, Real.exp_log hp_pos]
  have hexp_M : Real.exp M = p⁻¹ := by
    dsimp only [M]; rw [Real.exp_neg, Real.exp_log hp_pos]
  have hδ_M : δ ∈ Ioo (0 : ℝ) (1 - Real.exp (-M)) := by rwa [hexp_neg_M]
  set t₁ := t₀ - (c * S.τ₂)⁻¹ * Real.log (1 - Real.exp (-M))
  have hct_eq : c * S.τ₂ = p := by dsimp only [p]; ring
  have h1m_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have ht₀_le_t₁ : t₀ ≤ t₁ := by
    dsimp only [t₁]
    have hlog_neg : Real.log (1 - Real.exp (-M)) < 0 := by
      rw [hexp_neg_M]; exact Real.log_neg h1m_pos (sub_lt_self 1 hp_pos)
    have hmul_neg : (c * S.τ₂)⁻¹ * Real.log (1 - Real.exp (-M)) < 0 :=
      mul_neg_of_pos_of_neg (inv_pos.mpr (mul_pos hc hτ₂)) hlog_neg
    linarith
  have ht₁ : 0 ≤ t₁ := ht₀.trans ht₀_le_t₁
  have hG₁ : Real.exp (-M) ≤ S.G t₁ :=
    min_ratio_ge_exp_neg S hτ₂ ht₀ hc hM_pos hc_le le_rfl
  have hpm1_pos : 0 < p⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hp_pos).mpr hp_lt_one)
  have htStar_eq : tStar = t₁ + Real.log (Real.exp M - 1) - Real.log δ := by
    have h1m_eq : 1 - p = p * (p⁻¹ - 1) := by field_simp [hp_pos.ne']
    have hlog_1m : Real.log (1 - p) = Real.log p + Real.log (p⁻¹ - 1) := by
      rw [h1m_eq, Real.log_mul hp_pos.ne' hpm1_pos.ne']
    have hlog_inv : Real.log (1 / p) = -Real.log p := by rw [one_div, Real.log_inv]
    dsimp only [tStar, t₁]
    rw [hct_eq, hexp_neg_M, hexp_M, hlog_1m, hlog_inv]
    dsimp only [p]; ring
  have ht₁_le_tStar : t₁ ≤ tStar := by
    rw [htStar_eq]; linarith [log_exp_sub_one_sub_log_pos hM_pos hδ_M]
  have ht₀_le_tStar : t₀ ≤ tStar := ht₀_le_t₁.trans ht₁_le_tStar
  have htStar : 0 ≤ tStar := ht₀.trans ht₀_le_tStar
  have hG_ge : ∀ s ≥ tStar, 1 - δ ≤ S.G s := fun s hs ↦
    min_ratio_ge_one_sub_delta_of_logistic S hτ₁ ht₁ hM_pos hG₁ hδ_M (htStar_eq ▸ hs)
  have hdec := chiSqDivergence_decay_of_min_ratio_ge S htStar ht hc.le
    (by linarith [hδ.2, hp_pos]) (fun s hs ↦ hc_le s (ht₀_le_tStar.trans hs)) hG_ge
  have hsupp_tStar : S.Ω_t tStar = S.Ω :=
    Set.Subset.antisymm (S.Ω_t_subset tStar htStar)
      (hsupp ▸ S.Ω_t_mono t₀ tStar ht₀ ht₀_le_tStar)
  have hZ : explorationRate (S.Ω_t tStar) S.π = 1 := by
    rw [hsupp_tStar, explorationRate_self_eq_one S.π_mass]
  rw [hZ, div_one, add_sub_cancel_right, add_sub_cancel_right, hτ₁] at hdec
  have hexp_eq : -2 * (S.τ₂ * c + 1 * (1 - δ)) * (t - tStar) =
      -2 * (S.τ₂ * c + 1 - δ) * (t - tStar) := by ring
  rwa [hexp_eq] at hdec

/-- **Pure Birth–Death Langevin ($\tau_2 = 0$) asymptotic convergence bound**
(Remark 3.6 `\label{rm:tau}`, `main.tex:661–668`): when $\tau_1 = 1$, $\tau_2 = 0$, $t_1 \ge 0$,
$M > 0$, $G_{t_1} \ge e^{-M}$, and $\delta \in (0, 1 - e^{-M})$, every
$t \ge t_* := t_1 + \log(e^M - 1) - \log \delta$ satisfies
$D_t + 1 - 1 / Z_{t_*} \le (D_{t_*} + 1 - 1 / Z_{t_*}) e^{-2(1 - \delta)(t - t_*)}$. -/
theorem chiSqDivergence_asymptotic_decay_of_tau2_eq_zero (S : BDECSolution d) {t₁ t M δ : ℝ}
    (hτ₁ : S.τ₁ = 1) (hτ₂ : S.τ₂ = 0) (ht₁ : 0 ≤ t₁) (hM : 0 < M)
    (hG₁ : Real.exp (-M) ≤ S.G t₁) (hδ : δ ∈ Ioo (0 : ℝ) (1 - Real.exp (-M)))
    (ht : t₁ + Real.log (Real.exp M - 1) - Real.log δ ≤ t) :
    let tStar := t₁ + Real.log (Real.exp M - 1) - Real.log δ
    S.D t + 1 - 1 / explorationRate (S.Ω_t tStar) S.π ≤
      (S.D tStar + 1 - 1 / explorationRate (S.Ω_t tStar) S.π) *
        Real.exp (-2 * (1 - δ) * (t - tStar)) := by
  intro tStar
  have ht₁_le_tStar : t₁ ≤ tStar := by
    dsimp only [tStar]; linarith [log_exp_sub_one_sub_log_pos hM hδ]
  have htStar : 0 ≤ tStar := ht₁.trans ht₁_le_tStar
  have hdec := chiSqDivergence_decay_of_min_ratio_ge S htStar ht le_rfl
    (by linarith [hδ.2, Real.exp_pos (-M)])
    (fun s hs ↦ S.infDensityRatio_ρHat_nonneg (htStar.trans hs))
    (fun s hs ↦ min_ratio_ge_one_sub_delta_of_logistic S hτ₁ ht₁ hM hG₁ hδ hs)
  rwa [hτ₂, zero_mul, zero_add, hτ₁, one_mul] at hdec

/-- Full-support specialization of `chiSqDivergence_asymptotic_decay_of_tau2_eq_zero` when
$\Omega_{t_1} = \Omega$: $D_t \le D_{t_*} e^{-2(1 - \delta)(t - t_*)}$
(Remark 3.6 `\label{rm:tau}`, `main.tex:661–668`). -/
theorem chiSqDivergence_asymptotic_decay_of_tau2_eq_zero_of_full_support (S : BDECSolution d)
    {t₁ t M δ : ℝ} (hτ₁ : S.τ₁ = 1) (hτ₂ : S.τ₂ = 0) (ht₁ : 0 ≤ t₁) (hM : 0 < M)
    (hG₁ : Real.exp (-M) ≤ S.G t₁) (hsupp : S.Ω_t t₁ = S.Ω)
    (hδ : δ ∈ Ioo (0 : ℝ) (1 - Real.exp (-M)))
    (ht : t₁ + Real.log (Real.exp M - 1) - Real.log δ ≤ t) :
    let tStar := t₁ + Real.log (Real.exp M - 1) - Real.log δ
    S.D t ≤ S.D tStar * Real.exp (-2 * (1 - δ) * (t - tStar)) := by
  intro tStar
  have ht₁_le_tStar : t₁ ≤ tStar := by
    dsimp only [tStar]; linarith [log_exp_sub_one_sub_log_pos hM hδ]
  have htStar : 0 ≤ tStar := ht₁.trans ht₁_le_tStar
  have hdec : S.D t + 1 - 1 / explorationRate (S.Ω_t tStar) S.π ≤
      (S.D tStar + 1 - 1 / explorationRate (S.Ω_t tStar) S.π) *
        Real.exp (-2 * (1 - δ) * (t - tStar)) :=
    chiSqDivergence_asymptotic_decay_of_tau2_eq_zero S hτ₁ hτ₂ ht₁ hM hG₁ hδ ht
  have hsupp_tStar : S.Ω_t tStar = S.Ω :=
    Set.Subset.antisymm (S.Ω_t_subset tStar htStar)
      (hsupp ▸ S.Ω_t_mono t₁ tStar ht₁ ht₁_le_tStar)
  have hZ : explorationRate (S.Ω_t tStar) S.π = 1 := by
    rw [hsupp_tStar, explorationRate_self_eq_one S.π_mass]
  rwa [hZ, div_one, add_sub_cancel_right, add_sub_cancel_right] at hdec

/-- Refutation of the printed constantless bound in Theorem 3.5 part 1 (`main.tex:532`):
$D_t \le D_{t_0} \exp(-2(\tau_2 c + 1)(t - t_0) - \frac{2}{\tau_2 c} e^{-\tau_2 c (t - t_0)})$
fails instantaneously at $t = t_0$ whenever $\tau_2 > 0$, $c > 0$, and $D_{t_0} > 0$. -/
theorem not_theorem_main_bound1_without_const_of_pos (S : BDECSolution d) {t₀ c : ℝ}
    (hτ₂ : 0 < S.τ₂) (hc : 0 < c) (hD : 0 < S.D t₀) :
    ¬ (∀ t ≥ t₀, S.D t ≤ S.D t₀ * Real.exp (-2 * (S.τ₂ * c + 1) * (t - t₀) -
      (2 / (S.τ₂ * c)) * Real.exp (-S.τ₂ * c * (t - t₀)))) := by
  intro h
  have ht₀ := h t₀ le_rfl
  simp only [sub_self, mul_zero, zero_sub, Real.exp_zero, mul_one] at ht₀
  have hneg : -(2 / (S.τ₂ * c)) < 0 := neg_lt_zero.mpr (div_pos two_pos (mul_pos hτ₂ hc))
  have hexp_lt : Real.exp (-(2 / (S.τ₂ * c))) < 1 := Real.exp_lt_one_iff.mpr hneg
  have hstrict : S.D t₀ * Real.exp (-(2 / (S.τ₂ * c))) < S.D t₀ := by nlinarith
  linarith

end MainConvergenceTheorems

end Papers.arxiv_2305_05529
