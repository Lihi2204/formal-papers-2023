module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Y. Mohamed, A. Ahmedou, M. S. B. Elemine Vall,
"Stability analysis of SIR and SIRS models with non monotone incidence function and various
mortality rates", arXiv:2304.12864 (v1), https://arxiv.org/abs/2304.12864v1. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2304_12864/README.md.
-/

public import Papers.arxiv_2304_12864.SIRSReduction
public import Papers.arxiv_2304_12864.DiseaseFreeLocal
public import Papers.arxiv_2304_12864.DiseaseFreeGlobal
public import Papers.arxiv_2304_12864.EndemicLocal
public import Papers.arxiv_2304_12864.EndemicDulac
public import Papers.arxiv_2304_12864.EndemicLyapunov
public import Papers.arxiv_2304_12864.EndemicGlobal

/-!
# SIRS Model Stability Analysis via Parameter Shift and Concrete Epidemiological Benchmarks

Deduced domain invariance, local and global stability of the disease-free and endemic equilibria,
Dulac curve exclusion, periodic-orbit exclusion, and immunity-loss prevalence comparison for the
SIRS epidemic system with non-monotone incidence $g(I) S = \frac{\beta S I}{1 + \alpha I^2}$,
compartment-specific mortality rates $\mu_1, \mu_2, \mu_3$, and immunity-loss rate $\rho$ via the
parameter-shift isomorphism $\mu_3 \mapsto \mu_3 + \rho$ established in
`Papers.arxiv_2304_12864.SIRSReduction`, together with concrete numerical benchmarks across the
subcritical ($R_0 < 1$), critical ($R_0 = 1$), and supercritical ($R_0 > 1$) regimes.

## Main declarations

* **SIRS domain invariance and disease-free equilibrium stability**:
  `Papers.arxiv_2304_12864.isPositivelyInvariant_sirsPlanarField_sirBiologicalDomain`,
  `Papers.arxiv_2304_12864.isPositivelyInvariant_sirsPlanarField_sirPositiveDomain`,
  `Papers.arxiv_2304_12864.exists_globalForwardODESol_sirsPlanarField_sirBiologicalDomain`,
  `Papers.arxiv_2304_12864.sirsPlanarField_sirDFE`,
  `Papers.arxiv_2304_12864.eq_sirsDFE_iff`,
  `Papers.arxiv_2304_12864.isLocallyAsymptoticallyStable_sirsDFE_iff`,
  `Papers.arxiv_2304_12864.isLyapunovStable_sirsDFE_iff`,
  `Papers.arxiv_2304_12864.not_isLyapunovStable_sirsDFE_of_one_le`,
  `Papers.arxiv_2304_12864.isGloballyAsymptoticallyStableIn_sirsDFE`,
  `Papers.arxiv_2304_12864.tendsto_sirsDFE_of_mem_sirBiologicalDomain_of_eq_one`.
* **SIRS endemic equilibrium, Dulac exclusion, Lyapunov global stability, and immunity-loss shift**:
  `Papers.arxiv_2304_12864.sirsEndemicEquilibrium`,
  `Papers.arxiv_2304_12864.sirsEndemicEquilibrium_def`,
  `Papers.arxiv_2304_12864.sirsEndemicEquilibrium_fst`,
  `Papers.arxiv_2304_12864.sirsEndemicEquilibrium_snd`,
  `Papers.arxiv_2304_12864.sirsEndemicEquilibrium_mem_sirPositiveDomain`,
  `Papers.arxiv_2304_12864.sirsEndemicEquilibrium_mem_sirBiologicalDomain`,
  `Papers.arxiv_2304_12864.sirsEndemicEquilibrium_mem_interior_sirBiologicalDomain`,
  `Papers.arxiv_2304_12864.sirsPlanarField_sirsEndemicEquilibrium`,
  `Papers.arxiv_2304_12864.sirsEndemicEquilibrium_ne_sirDFE`,
  `Papers.arxiv_2304_12864.eq_sirsEndemicEquilibrium_of_pos_snd`,
  `Papers.arxiv_2304_12864.not_exists_pos_equilibrium_sirsPlanarField_of_le_one`,
  `Papers.arxiv_2304_12864.sirsPlanarField_eq_zero_mem_sirBiologicalDomain_iff`,
  `Papers.arxiv_2304_12864.isLocallyAsymptoticallyStable_sirsEndemicEquilibrium`,
  `Papers.arxiv_2304_12864.planarDivergence_sirsDulacMultiplier_eq`,
  `Papers.arxiv_2304_12864.planarDivergence_sirsDulacMultiplier_neg`,
  `Papers.arxiv_2304_12864.not_simpleClosed_tangent_sirsPlanarField_of_mem_sirBiologicalDomain`,
  `Papers.arxiv_2304_12864.sirsEndemicLyapunov`,
  `Papers.arxiv_2304_12864.sirsEndemicLyapunov_def`,
  `Papers.arxiv_2304_12864.sirsEndemicLyapunovDeriv`,
  `Papers.arxiv_2304_12864.sirsEndemicLyapunovDeriv_def`,
  `Papers.arxiv_2304_12864.hasDerivWithinAt_sirsEndemicLyapunov_comp`,
  `not_isGloballyAsymptoticallyStableIn_sirBiologicalDomain_sirsEndemicEquilibrium`,
  `Papers.arxiv_2304_12864.tendsto_sirsEndemicEquilibrium_of_mem_sirPositiveDomain`,
  `isGloballyAsymptoticallyStableIn_sirsEndemicEquilibrium_sirPositiveDomain`,
  `Papers.arxiv_2304_12864.isGloballyAsymptoticallyStableIn_sirsEndemicEquilibrium_interior`,
  `Papers.arxiv_2304_12864.eq_const_of_periodic_sirsPlanarField_in_sirBiologicalDomain`,
  `Papers.arxiv_2304_12864.lt_snd_sirsEndemicEquilibrium_of_pos_rho`,
  `Papers.arxiv_2304_12864.sirsEndemicEquilibrium_ne_sirEndemicEquilibrium`.
* **Concrete epidemiological benchmarks ($R_0 < 1$, $R_0 = 1$, $R_0 > 1$)**:
  `Papers.arxiv_2304_12864.sir_sirs_subcritical_benchmark`,
  `Papers.arxiv_2304_12864.sir_critical_threshold_benchmark`,
  `Papers.arxiv_2304_12864.sir_sirs_supercritical_benchmark`.

## Source correspondence

* Source file: `Stability_Analysis_2023.tex` (`arXiv:2304.12864v1`).
* Section 1 (line 116) and Section 7 (lines 324–341): three-dimensional SIRS system `\eqref{SIRS}`,
  balanced-recruitment reduction `\eqref{reduitSIRS}`, exact parameter-shift equivalence with
  `\eqref{b}` upon replacing $\mu_3$ by $\mu_3 + \rho$ (line 341), and deduced local and global
  stability properties for the SIRS disease-free and endemic equilibria.

## Formalization Notes

* **Domain of global SIRS endemic stability**: as for the SIR model in
  `Papers.arxiv_2304_12864.EndemicGlobal`, global asymptotic stability of the SIRS endemic
  equilibrium for $R_0 > 1$ holds on `Papers.arxiv_2304_12864.sirPositiveDomain` (and on
  `interior Papers.arxiv_2304_12864.sirBiologicalDomain` when $\gamma > 0$) rather than on all of
  `Papers.arxiv_2304_12864.sirBiologicalDomain`, because the disease-free boundary
  $\{I = 0\} \cap D$ is forward invariant and converges to
  `Papers.arxiv_2304_12864.sirDFE = (1, 0)`. This boundary statement discrepancy and the
  corresponding infective-domain global stability theorems are formalized in
  `not_isGloballyAsymptoticallyStableIn_sirBiologicalDomain_sirsEndemicEquilibrium`,
  `isGloballyAsymptoticallyStableIn_sirsEndemicEquilibrium_sirPositiveDomain`, and
  `Papers.arxiv_2304_12864.isGloballyAsymptoticallyStableIn_sirsEndemicEquilibrium_interior`.
-/

public section

namespace Papers.arxiv_2304_12864

open Filter MeasureTheory Metric ODE Set TauCeti Topology

/-! ### Deduced SIRS Domain Invariance, Equilibria, and Local/Global Stability -/

/-- Positive invariance of the compact biological simplex $D$ under
`Papers.arxiv_2304_12864.sirsPlanarField` when $\mu_2 \ge 0$, $\mu_3 + \rho \ge 0$,
$\gamma \ge 0$, $\beta \ge 0$, and $\alpha > 0$. -/
theorem isPositivelyInvariant_sirsPlanarField_sirBiologicalDomain {μ₂ μ₃ γ β α ρ : ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ρ : 0 ≤ μ₃ + ρ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hα : 0 < α) :
    IsPositivelyInvariant (sirsPlanarField μ₂ μ₃ γ β α ρ) sirBiologicalDomain := by
  rw [sirsPlanarField_eq_sirPlanarField]
  exact isPositivelyInvariant_sirBiologicalDomain hμ₂ hμ₃ρ hγ hβ hα

/-- Positive invariance of the infective domain $D_+ = \{(S, I) \in D \mid I > 0\}$ under
`Papers.arxiv_2304_12864.sirsPlanarField` when $\mu_2 \ge 0$, $\mu_3 + \rho \ge 0$,
$\gamma \ge 0$, $\beta \ge 0$, and $\alpha > 0$. -/
theorem isPositivelyInvariant_sirsPlanarField_sirPositiveDomain {μ₂ μ₃ γ β α ρ : ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ρ : 0 ≤ μ₃ + ρ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hα : 0 < α) :
    IsPositivelyInvariant (sirsPlanarField μ₂ μ₃ γ β α ρ) sirPositiveDomain := by
  rw [sirsPlanarField_eq_sirPlanarField]
  exact isPositivelyInvariant_sirPositiveDomain hμ₂ hμ₃ρ hγ hβ hα

/-- Global forward existence inside the compact biological simplex $D$ for
`Papers.arxiv_2304_12864.sirsPlanarField` when $\mu_2 \ge 0$, $\mu_3 + \rho \ge 0$,
$\gamma \ge 0$, $\beta \ge 0$, $\alpha > 0$, and $x_0 \in D$. -/
theorem exists_globalForwardODESol_sirsPlanarField_sirBiologicalDomain {μ₂ μ₃ γ β α ρ : ℝ}
    {x₀ : ℝ × ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ρ : 0 ≤ μ₃ + ρ) (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hα : 0 < α)
    (hx₀ : x₀ ∈ sirBiologicalDomain) :
    ∃ x : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol (sirsPlanarField μ₂ μ₃ γ β α ρ) univ x₀ x ∧
      ∀ t ≥ 0, x t ∈ sirBiologicalDomain := by
  rw [sirsPlanarField_eq_sirPlanarField]
  exact exists_globalForwardODESol_sirBiologicalDomain hμ₂ hμ₃ρ hγ hβ hα hx₀

/-- The disease-free equilibrium $x_{\mathrm{DFE}} = (1, 0)$ is an equilibrium of
`Papers.arxiv_2304_12864.sirsPlanarField`. -/
@[simp, grind =] theorem sirsPlanarField_sirDFE (μ₂ μ₃ γ β α ρ : ℝ) :
    sirsPlanarField μ₂ μ₃ γ β α ρ sirDFE = 0 := by
  rw [sirsPlanarField_eq_sirPlanarField, sirPlanarField_sirDFE]

/-- When $\mu_3 + \rho > 0$, a point $p = (S, I) \in \mathbb{R}^2$ is an equilibrium of
`Papers.arxiv_2304_12864.sirsPlanarField` with $I = 0$ if and only if
$p = x_{\mathrm{DFE}} = (1, 0)$. -/
theorem eq_sirsDFE_iff {μ₂ μ₃ γ β α ρ : ℝ} {p : ℝ × ℝ} (hμ₃ρ : 0 < μ₃ + ρ) :
    (p.2 = 0 ∧ sirsPlanarField μ₂ μ₃ γ β α ρ p = 0) ↔ p = sirDFE := by
  rw [sirsPlanarField_eq_sirPlanarField]
  exact eq_sirDFE_iff hμ₃ρ

/-- Necessary and sufficient threshold characterization of local asymptotic stability of
$x_{\mathrm{DFE}} = (1, 0)$ for `Papers.arxiv_2304_12864.sirsPlanarField` when
$\mu_2 + \gamma > 0$, $\mu_3 + \rho > 0$, $\gamma \ge 0$, and $\alpha > 0$: $x_{\mathrm{DFE}}$ is
locally asymptotically stable if and only if $R_0 < 1$. -/
theorem isLocallyAsymptoticallyStable_sirsDFE_iff {μ₂ μ₃ γ β α ρ : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ρ : 0 < μ₃ + ρ) (hγ : 0 ≤ γ) (hα : 0 < α) :
    IsLocallyAsymptoticallyStable (sirsPlanarField μ₂ μ₃ γ β α ρ) sirDFE ↔
      sirBasicReproductionNumber μ₂ γ β < 1 := by
  rw [sirsPlanarField_eq_sirPlanarField]
  exact isLocallyAsymptoticallyStable_sirDFE_iff hμγ hμ₃ρ hγ hα

/-- Necessary and sufficient threshold characterization of Lyapunov stability of
$x_{\mathrm{DFE}} = (1, 0)$ for `Papers.arxiv_2304_12864.sirsPlanarField` when
$\mu_2 + \gamma > 0$, $\mu_3 + \rho > 0$, $\gamma \ge 0$, and $\alpha > 0$: $x_{\mathrm{DFE}}$ is
Lyapunov stable if and only if $R_0 < 1$. -/
theorem isLyapunovStable_sirsDFE_iff {μ₂ μ₃ γ β α ρ : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ρ : 0 < μ₃ + ρ) (hγ : 0 ≤ γ) (hα : 0 < α) :
    IsLyapunovStable (sirsPlanarField μ₂ μ₃ γ β α ρ) sirDFE ↔
      sirBasicReproductionNumber μ₂ γ β < 1 := by
  rw [sirsPlanarField_eq_sirPlanarField]
  exact isLyapunovStable_sirDFE_iff hμγ hμ₃ρ hγ hα

/-- Whenever $\mu_2 + \gamma > 0$, $\mu_3 + \rho > 0$, $\gamma \ge 0$, $\alpha > 0$, and
$R_0 \ge 1$, the disease-free equilibrium $x_{\mathrm{DFE}} = (1, 0)$ is not Lyapunov stable for
`Papers.arxiv_2304_12864.sirsPlanarField`. -/
theorem not_isLyapunovStable_sirsDFE_of_one_le {μ₂ μ₃ γ β α ρ : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ρ : 0 < μ₃ + ρ) (hγ : 0 ≤ γ) (hα : 0 < α)
    (hR₀ : 1 ≤ sirBasicReproductionNumber μ₂ γ β) :
    ¬ IsLyapunovStable (sirsPlanarField μ₂ μ₃ γ β α ρ) sirDFE := by
  rw [sirsPlanarField_eq_sirPlanarField]
  exact not_isLyapunovStable_sirDFE_of_one_le hμγ hμ₃ρ hγ hα hR₀

/-- Global asymptotic stability of the disease-free equilibrium $x_{\mathrm{DFE}} = (1, 0)$ in the
biological simplex $D$ for `Papers.arxiv_2304_12864.sirsPlanarField` when $\mu_2 \ge 0$,
$\mu_3 + \rho > 0$, $\gamma \ge 0$, $\mu_2 + \gamma > 0$, $\beta \ge 0$, $\alpha > 0$, and
$R_0 < 1$. -/
theorem isGloballyAsymptoticallyStableIn_sirsDFE {μ₂ μ₃ γ β α ρ : ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ρ : 0 < μ₃ + ρ) (hγ : 0 ≤ γ) (hμγ : 0 < μ₂ + γ)
    (hβ : 0 ≤ β) (hα : 0 < α) (hR₀ : sirBasicReproductionNumber μ₂ γ β < 1) :
    IsGloballyAsymptoticallyStableIn (sirsPlanarField μ₂ μ₃ γ β α ρ)
      sirBiologicalDomain sirDFE := by
  rw [sirsPlanarField_eq_sirPlanarField]
  exact isGloballyAsymptoticallyStableIn_sirDFE hμ₂ hμ₃ρ hγ hμγ hβ hα hR₀

/-- Global forward attractivity inside the biological simplex $D$ at the critical threshold
$R_0 = 1$ for `Papers.arxiv_2304_12864.sirsPlanarField`: when $\mu_2 \ge 0$, $\mu_3 + \rho > 0$,
$\gamma \ge 0$, $\mu_2 + \gamma > 0$, and $\alpha > 0$, every global forward solution
starting in $D$ converges to $x_{\mathrm{DFE}} = (1, 0)$ as $t \to +\infty$. -/
theorem tendsto_sirsDFE_of_mem_sirBiologicalDomain_of_eq_one {μ₂ μ₃ γ β α ρ : ℝ} {x : ℝ → ℝ × ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ρ : 0 < μ₃ + ρ) (hγ : 0 ≤ γ) (hμγ : 0 < μ₂ + γ) (hα : 0 < α)
    (hR₀ : sirBasicReproductionNumber μ₂ γ β = 1)
    (hx : IsGlobalForwardODESol (sirsPlanarField μ₂ μ₃ γ β α ρ) univ (x 0) x)
    (hx₀ : x 0 ∈ sirBiologicalDomain) :
    Tendsto x atTop (𝓝 sirDFE) := by
  rw [sirsPlanarField_eq_sirPlanarField] at hx
  exact tendsto_sirDFE_of_mem_sirBiologicalDomain_of_eq_one hμ₂ hμ₃ρ hγ hμγ hα hR₀ hx hx₀

/-- Endemic equilibrium $x^*_{\mathrm{SIRS}} = (S^*_{\mathrm{SIRS}}, I^*_{\mathrm{SIRS}})$ of
`Papers.arxiv_2304_12864.sirsPlanarField`, obtained from
`Papers.arxiv_2304_12864.sirEndemicEquilibrium` via the parameter shift
$\mu_3 \mapsto \mu_3 + \rho$. -/
noncomputable def sirsEndemicEquilibrium (μ₂ μ₃ γ β α ρ : ℝ) : ℝ × ℝ :=
  sirEndemicEquilibrium μ₂ (μ₃ + ρ) γ β α

theorem sirsEndemicEquilibrium_def (μ₂ μ₃ γ β α ρ : ℝ) :
    sirsEndemicEquilibrium μ₂ μ₃ γ β α ρ = sirEndemicEquilibrium μ₂ (μ₃ + ρ) γ β α := by rfl

@[simp, grind =] theorem sirsEndemicEquilibrium_fst (μ₂ μ₃ γ β α ρ : ℝ) :
    (sirsEndemicEquilibrium μ₂ μ₃ γ β α ρ).1 = sirEndemicS μ₂ (μ₃ + ρ) γ β α := by
  rw [sirsEndemicEquilibrium_def, sirEndemicEquilibrium_fst]

@[simp, grind =] theorem sirsEndemicEquilibrium_snd (μ₂ μ₃ γ β α ρ : ℝ) :
    (sirsEndemicEquilibrium μ₂ μ₃ γ β α ρ).2 = sirEndemicI μ₂ (μ₃ + ρ) γ β α := by
  rw [sirsEndemicEquilibrium_def, sirEndemicEquilibrium_snd]

/-- For $\mu_3 + \rho > 0$, $\gamma \ge 0$, $\alpha > 0$, and $R_0 > 1$, the SIRS endemic
equilibrium lies in the infective domain $D_+$. -/
theorem sirsEndemicEquilibrium_mem_sirPositiveDomain {μ₂ μ₃ γ β α ρ : ℝ}
    (hμ₃ρ : 0 < μ₃ + ρ) (hγ : 0 ≤ γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    sirsEndemicEquilibrium μ₂ μ₃ γ β α ρ ∈ sirPositiveDomain := by
  rw [sirsEndemicEquilibrium_def]
  exact sirEndemicEquilibrium_mem_sirPositiveDomain hμ₃ρ hγ hα hR₀

/-- For $\mu_3 + \rho > 0$, $\gamma \ge 0$, $\alpha > 0$, and $R_0 > 1$, the SIRS endemic
equilibrium lies in the biological simplex $D$. -/
theorem sirsEndemicEquilibrium_mem_sirBiologicalDomain {μ₂ μ₃ γ β α ρ : ℝ}
    (hμ₃ρ : 0 < μ₃ + ρ) (hγ : 0 ≤ γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    sirsEndemicEquilibrium μ₂ μ₃ γ β α ρ ∈ sirBiologicalDomain := by
  rw [sirsEndemicEquilibrium_def]
  exact sirEndemicEquilibrium_mem_sirBiologicalDomain hμ₃ρ hγ hα hR₀

/-- For $\mu_3 + \rho > 0$, $\gamma > 0$, $\alpha > 0$, and $R_0 > 1$, the SIRS endemic equilibrium
lies in the topological interior $\mathrm{int}(D)$ of the biological simplex. -/
theorem sirsEndemicEquilibrium_mem_interior_sirBiologicalDomain {μ₂ μ₃ γ β α ρ : ℝ}
    (hμ₃ρ : 0 < μ₃ + ρ) (hγ : 0 < γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    sirsEndemicEquilibrium μ₂ μ₃ γ β α ρ ∈ interior sirBiologicalDomain := by
  rw [sirsEndemicEquilibrium_def]
  exact sirEndemicEquilibrium_mem_interior_sirBiologicalDomain hμ₃ρ hγ hα hR₀

/-- For $\mu_2 + \gamma > 0$, $\mu_3 + \rho > 0$, $\alpha > 0$, and $R_0 > 1$,
`Papers.arxiv_2304_12864.sirsEndemicEquilibrium` is an equilibrium of
`Papers.arxiv_2304_12864.sirsPlanarField`. -/
theorem sirsPlanarField_sirsEndemicEquilibrium {μ₂ μ₃ γ β α ρ : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ρ : 0 < μ₃ + ρ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    sirsPlanarField μ₂ μ₃ γ β α ρ (sirsEndemicEquilibrium μ₂ μ₃ γ β α ρ) = 0 := by
  rw [sirsPlanarField_eq_sirPlanarField, sirsEndemicEquilibrium_def]
  exact sirPlanarField_sirEndemicEquilibrium hμγ hμ₃ρ hα hR₀

/-- For $\mu_3 + \rho > 0$, $\alpha > 0$, and $R_0 > 1$,
`Papers.arxiv_2304_12864.sirsEndemicEquilibrium` is distinct from the disease-free equilibrium
$(1, 0)$. -/
theorem sirsEndemicEquilibrium_ne_sirDFE {μ₂ μ₃ γ β α ρ : ℝ}
    (hμ₃ρ : 0 < μ₃ + ρ) (hα : 0 < α) (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    sirsEndemicEquilibrium μ₂ μ₃ γ β α ρ ≠ sirDFE := by
  rw [sirsEndemicEquilibrium_def]
  exact sirEndemicEquilibrium_ne_sirDFE hμ₃ρ hα hR₀

/-- Any equilibrium $p = (S, I)$ of `Papers.arxiv_2304_12864.sirsPlanarField` with $I > 0$ (for
$\mu_2 + \gamma > 0$, $\mu_3 + \rho > 0$, $\gamma \ge 0$, $\beta > 0$, and $\alpha > 0$) forces
$R_0 > 1$ and coincides with `Papers.arxiv_2304_12864.sirsEndemicEquilibrium`. -/
theorem eq_sirsEndemicEquilibrium_of_pos_snd {μ₂ μ₃ γ β α ρ : ℝ} {p : ℝ × ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ρ : 0 < μ₃ + ρ) (hγ : 0 ≤ γ) (hβ : 0 < β) (hα : 0 < α)
    (hp : 0 < p.2) (hf : sirsPlanarField μ₂ μ₃ γ β α ρ p = 0) :
    1 < sirBasicReproductionNumber μ₂ γ β ∧ p = sirsEndemicEquilibrium μ₂ μ₃ γ β α ρ := by
  rw [sirsPlanarField_eq_sirPlanarField] at hf
  rw [sirsEndemicEquilibrium_def]
  exact eq_sirEndemicEquilibrium_of_pos_snd hμγ hμ₃ρ hγ hβ hα hp hf

/-- When $R_0 \le 1$ (with $\mu_2 + \gamma > 0$, $\mu_3 + \rho > 0$, $\gamma \ge 0$, $\beta > 0$,
and $\alpha > 0$), `Papers.arxiv_2304_12864.sirsPlanarField` admits no equilibrium with strictly
positive infected coordinate $I > 0$. -/
theorem not_exists_pos_equilibrium_sirsPlanarField_of_le_one {μ₂ μ₃ γ β α ρ : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ρ : 0 < μ₃ + ρ) (hγ : 0 ≤ γ) (hβ : 0 < β) (hα : 0 < α)
    (hR₀ : sirBasicReproductionNumber μ₂ γ β ≤ 1) :
    ¬ ∃ p : ℝ × ℝ, 0 < p.2 ∧ sirsPlanarField μ₂ μ₃ γ β α ρ p = 0 := by
  rw [sirsPlanarField_eq_sirPlanarField]
  exact not_exists_pos_equilibrium_of_le_one hμγ hμ₃ρ hγ hβ hα hR₀

/-- Complete classification of equilibria of `Papers.arxiv_2304_12864.sirsPlanarField` in the
biological simplex $D$ (for $\mu_2 + \gamma > 0$, $\mu_3 + \rho > 0$, $\gamma \ge 0$, $\beta > 0$,
and $\alpha > 0$): a point $p \in D$ is an equilibrium if and only if $p = x_{\mathrm{DFE}}$ or
($R_0 > 1$ and $p = x^*_{\mathrm{SIRS}}$). -/
theorem sirsPlanarField_eq_zero_mem_sirBiologicalDomain_iff {μ₂ μ₃ γ β α ρ : ℝ} {p : ℝ × ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ρ : 0 < μ₃ + ρ) (hγ : 0 ≤ γ) (hβ : 0 < β) (hα : 0 < α)
    (hp : p ∈ sirBiologicalDomain) :
    sirsPlanarField μ₂ μ₃ γ β α ρ p = 0 ↔
      p = sirDFE ∨
        (1 < sirBasicReproductionNumber μ₂ γ β ∧ p = sirsEndemicEquilibrium μ₂ μ₃ γ β α ρ) := by
  rw [sirsPlanarField_eq_sirPlanarField, sirsEndemicEquilibrium_def]
  exact sirPlanarField_eq_zero_mem_sirBiologicalDomain_iff hμγ hμ₃ρ hγ hβ hα hp

/-- Local asymptotic stability of the SIRS endemic equilibrium: when $\mu_2 + \gamma > 0$,
$\mu_3 + \rho > 0$, $\gamma \ge 0$, $\alpha > 0$, and $R_0 > 1$,
`Papers.arxiv_2304_12864.sirsEndemicEquilibrium` is locally asymptotically stable for
`Papers.arxiv_2304_12864.sirsPlanarField`. -/
theorem isLocallyAsymptoticallyStable_sirsEndemicEquilibrium {μ₂ μ₃ γ β α ρ : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ρ : 0 < μ₃ + ρ) (hγ : 0 ≤ γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    IsLocallyAsymptoticallyStable (sirsPlanarField μ₂ μ₃ γ β α ρ)
      (sirsEndemicEquilibrium μ₂ μ₃ γ β α ρ) := by
  rw [sirsPlanarField_eq_sirPlanarField, sirsEndemicEquilibrium_def]
  exact isLocallyAsymptoticallyStable_sirEndemicEquilibrium hμγ hμ₃ρ hγ hα hR₀

/-- Exact Dulac divergence identity for `Papers.arxiv_2304_12864.sirDulacMultiplier` and
`Papers.arxiv_2304_12864.sirsPlanarField` when $\beta \ne 0$, $\alpha > 0$, $S \ne 0$, and
$I \ne 0$. -/
theorem planarDivergence_sirsDulacMultiplier_eq {μ₂ μ₃ γ β α ρ S I : ℝ}
    (hβ : β ≠ 0) (hα : 0 < α) (hS : S ≠ 0) (hI : I ≠ 0) :
    planarDivergence
      (fun s i ↦ sirDulacMultiplier β α (s, i) * (sirsPlanarField μ₂ μ₃ γ β α ρ (s, i)).1)
      (fun s i ↦ sirDulacMultiplier β α (s, i) * (sirsPlanarField μ₂ μ₃ γ β α ρ (s, i)).2)
      S I =
      -μ₂ * (1 + α * I ^ 2) / (β * S ^ 2) - 2 * α * I * (μ₂ + γ) / (β * S) +
        (μ₃ + ρ) * (1 + α * I ^ 2) / (β * S ^ 2) * (1 - 1 / I) := by
  rw [sirsPlanarField_eq_sirPlanarField]
  exact planarDivergence_sirDulacMultiplier_eq hβ hα hS hI

/-- Strict negativity of the Dulac divergence for `Papers.arxiv_2304_12864.sirsPlanarField` on
the strip $\{S > 0,\; 0 < I < 1\}$ when $\mu_2 \ge 0$, $\mu_3 + \rho > 0$, $\gamma \ge 0$,
$\beta > 0$, and $\alpha > 0$. -/
theorem planarDivergence_sirsDulacMultiplier_neg {μ₂ μ₃ γ β α ρ S I : ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ρ : 0 < μ₃ + ρ) (hγ : 0 ≤ γ) (hβ : 0 < β) (hα : 0 < α)
    (hS : 0 < S) (hI : 0 < I) (hI1 : I < 1) :
    planarDivergence
      (fun s i ↦ sirDulacMultiplier β α (s, i) * (sirsPlanarField μ₂ μ₃ γ β α ρ (s, i)).1)
      (fun s i ↦ sirDulacMultiplier β α (s, i) * (sirsPlanarField μ₂ μ₃ γ β α ρ (s, i)).2)
      S I < 0 := by
  rw [sirsPlanarField_eq_sirPlanarField]
  exact planarDivergence_sirDulacMultiplier_neg hμ₂ hμ₃ρ hγ hβ hα hS hI hI1

/-- **Bendixson–Dulac Jordan curve exclusion for `Papers.arxiv_2304_12864.sirsPlanarField`**: if
a simple closed absolutely continuous curve $c : \mathbb{R} \to \mathbb{C}$ on $[a, b]$ ($a < b$)
has trace inside $D \cap \{\mathrm{Re}(z) > 0,\; \mathrm{Im}(z) > 0\}$, then $c$ cannot be tangent
to `Papers.arxiv_2304_12864.sirsPlanarField` almost everywhere on $(a, b)$ (when $\mu_2 \ge 0$,
$\mu_3 + \rho > 0$, $\gamma \ge 0$, $\beta > 0$, and $\alpha > 0$). -/
theorem not_simpleClosed_tangent_sirsPlanarField_of_mem_sirBiologicalDomain
    {μ₂ μ₃ γ β α ρ a b : ℝ} {c : ℝ → ℂ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ρ : 0 < μ₃ + ρ) (hγ : 0 ≤ γ) (hβ : 0 < β) (hα : 0 < α)
    (hab : a < b) (hc : AbsolutelyContinuousOnInterval c a b)
    (hclosed : c a = c b) (hinj : InjOn c (Ico a b))
    (hmem : ∀ t ∈ uIcc a b,
      ((c t).re, (c t).im) ∈ sirBiologicalDomain ∧ 0 < (c t).re ∧ 0 < (c t).im) :
    ¬ (∀ᵐ t ∂volume.restrict (Ioo a b),
        (sirsPlanarField μ₂ μ₃ γ β α ρ ((c t).re, (c t).im)).1 * (deriv c t).im -
          (sirsPlanarField μ₂ μ₃ γ β α ρ ((c t).re, (c t).im)).2 * (deriv c t).re = 0) := by
  rw [sirsPlanarField_eq_sirPlanarField]
  exact not_simpleClosed_tangent_sirPlanarField_of_mem_sirBiologicalDomain
    hμ₂ hμ₃ρ hγ hβ hα hab hc hclosed hinj hmem

/-- Quadratic–Volterra Lyapunov function for the SIRS endemic equilibrium, obtained from
`Papers.arxiv_2304_12864.sirEndemicLyapunov` via the parameter shift
$\mu_3 \mapsto \mu_3 + \rho$. -/
noncomputable def sirsEndemicLyapunov (μ₂ μ₃ γ β α ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  sirEndemicLyapunov μ₂ (μ₃ + ρ) γ β α p

theorem sirsEndemicLyapunov_def (μ₂ μ₃ γ β α ρ : ℝ) (p : ℝ × ℝ) :
    sirsEndemicLyapunov μ₂ μ₃ γ β α ρ p = sirEndemicLyapunov μ₂ (μ₃ + ρ) γ β α p := by rfl

/-- Explicit Lie derivative expression of `Papers.arxiv_2304_12864.sirsEndemicLyapunov` along
`Papers.arxiv_2304_12864.sirsPlanarField`, obtained from
`Papers.arxiv_2304_12864.sirEndemicLyapunovDeriv` via $\mu_3 \mapsto \mu_3 + \rho$. -/
noncomputable def sirsEndemicLyapunovDeriv (μ₂ μ₃ γ β α ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  sirEndemicLyapunovDeriv μ₂ (μ₃ + ρ) γ β α p

theorem sirsEndemicLyapunovDeriv_def (μ₂ μ₃ γ β α ρ : ℝ) (p : ℝ × ℝ) :
    sirsEndemicLyapunovDeriv μ₂ μ₃ γ β α ρ p =
      sirEndemicLyapunovDeriv μ₂ (μ₃ + ρ) γ β α p := by rfl

/-- Chain-rule derivative of `Papers.arxiv_2304_12864.sirsEndemicLyapunov` along any curve
`x : ℝ → ℝ × ℝ` tangent to `Papers.arxiv_2304_12864.sirsPlanarField` within `s` at `t` with
`(x t).2 > 0`, assuming $\mu_2 + \gamma > 0$, $\mu_3 + \rho > 0$, $\alpha > 0$, and $R_0 > 1$. -/
theorem hasDerivWithinAt_sirsEndemicLyapunov_comp {μ₂ μ₃ γ β α ρ : ℝ}
    {x : ℝ → ℝ × ℝ} {s : Set ℝ} {t : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ρ : 0 < μ₃ + ρ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β)
    (hx : HasDerivWithinAt x (sirsPlanarField μ₂ μ₃ γ β α ρ (x t)) s t) (hI : 0 < (x t).2) :
    HasDerivWithinAt (fun τ ↦ sirsEndemicLyapunov μ₂ μ₃ γ β α ρ (x τ))
      (sirsEndemicLyapunovDeriv μ₂ μ₃ γ β α ρ (x t)) s t := by
  rw [sirsPlanarField_eq_sirPlanarField] at hx
  rw [show (fun τ ↦ sirsEndemicLyapunov μ₂ μ₃ γ β α ρ (x τ)) =
      (fun τ ↦ sirEndemicLyapunov μ₂ (μ₃ + ρ) γ β α (x τ)) from
    funext fun τ ↦ sirsEndemicLyapunov_def μ₂ μ₃ γ β α ρ (x τ),
    sirsEndemicLyapunovDeriv_def]
  exact hasDerivWithinAt_sirEndemicLyapunov_comp hμγ hμ₃ρ hα hR₀ hx hI

/-- Disproof of global asymptotic stability of the SIRS endemic equilibrium on the full closed
biological simplex $D$: whenever $\mu_3 + \rho > 0$, $\alpha > 0$, and $R_0 > 1$, trajectories
starting on the disease-free boundary $\{I = 0\} \cap D$ converge to
$x_{\mathrm{DFE}} = (1, 0) \neq x^*_{\mathrm{SIRS}}$, so
`Papers.arxiv_2304_12864.sirsEndemicEquilibrium` is not globally asymptotically stable in
`Papers.arxiv_2304_12864.sirBiologicalDomain`. -/
theorem not_isGloballyAsymptoticallyStableIn_sirBiologicalDomain_sirsEndemicEquilibrium
    {μ₂ μ₃ γ β α ρ : ℝ} (hμ₃ρ : 0 < μ₃ + ρ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    ¬ IsGloballyAsymptoticallyStableIn (sirsPlanarField μ₂ μ₃ γ β α ρ) sirBiologicalDomain
        (sirsEndemicEquilibrium μ₂ μ₃ γ β α ρ) := by
  rw [sirsPlanarField_eq_sirPlanarField, sirsEndemicEquilibrium_def]
  exact not_isGloballyAsymptoticallyStableIn_sirBiologicalDomain_sirEndemicEquilibrium
    hμ₃ρ hα hR₀

/-- Global forward convergence on the infective domain $D_+ = \{(S, I) \in D \mid I > 0\}$: for
$\mu_2 \ge 0$, $\mu_3 + \rho > 0$, $\gamma \ge 0$, $\mu_2 + \gamma > 0$, $\alpha > 0$, and
$R_0 > 1$, every global forward solution of `Papers.arxiv_2304_12864.sirsPlanarField` starting
in $D_+$ converges to `Papers.arxiv_2304_12864.sirsEndemicEquilibrium` as $t \to +\infty$. -/
theorem tendsto_sirsEndemicEquilibrium_of_mem_sirPositiveDomain {μ₂ μ₃ γ β α ρ : ℝ}
    {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ρ : 0 < μ₃ + ρ) (hγ : 0 ≤ γ) (hμγ : 0 < μ₂ + γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β)
    (hx : IsGlobalForwardODESol (sirsPlanarField μ₂ μ₃ γ β α ρ) univ x₀ x)
    (hx₀ : x₀ ∈ sirPositiveDomain) :
    Tendsto x atTop (𝓝 (sirsEndemicEquilibrium μ₂ μ₃ γ β α ρ)) := by
  rw [sirsPlanarField_eq_sirPlanarField] at hx
  rw [sirsEndemicEquilibrium_def]
  exact tendsto_sirEndemicEquilibrium_of_mem_sirPositiveDomain hμ₂ hμ₃ρ hγ hμγ hα hR₀ hx hx₀

/-- Sharp global asymptotic stability of the SIRS endemic equilibrium on the infective domain
$D_+ = \{(S, I) \in D \mid I > 0\}$: when $\mu_2 \ge 0$, $\mu_3 + \rho > 0$, $\gamma \ge 0$,
$\mu_2 + \gamma > 0$, $\alpha > 0$, and $R_0 > 1$,
`Papers.arxiv_2304_12864.sirsEndemicEquilibrium` is globally asymptotically stable in
`Papers.arxiv_2304_12864.sirPositiveDomain`. -/
theorem isGloballyAsymptoticallyStableIn_sirsEndemicEquilibrium_sirPositiveDomain
    {μ₂ μ₃ γ β α ρ : ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ρ : 0 < μ₃ + ρ) (hγ : 0 ≤ γ) (hμγ : 0 < μ₂ + γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    IsGloballyAsymptoticallyStableIn (sirsPlanarField μ₂ μ₃ γ β α ρ) sirPositiveDomain
      (sirsEndemicEquilibrium μ₂ μ₃ γ β α ρ) := by
  rw [sirsPlanarField_eq_sirPlanarField, sirsEndemicEquilibrium_def]
  exact isGloballyAsymptoticallyStableIn_sirPositiveDomain hμ₂ hμ₃ρ hγ hμγ hα hR₀

/-- Global asymptotic stability of the SIRS endemic equilibrium on the open biological interior
$\mathrm{int}(D) = \{(S, I) \in \mathbb{R}^2 \mid S > 0,\; I > 0,\; S + I < 1\}$ when $\mu_2 \ge 0$,
$\mu_3 + \rho > 0$, $\gamma > 0$, $\alpha > 0$, and $R_0 > 1$. -/
theorem isGloballyAsymptoticallyStableIn_sirsEndemicEquilibrium_interior {μ₂ μ₃ γ β α ρ : ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ρ : 0 < μ₃ + ρ) (hγ : 0 < γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    IsGloballyAsymptoticallyStableIn (sirsPlanarField μ₂ μ₃ γ β α ρ)
      (interior sirBiologicalDomain) (sirsEndemicEquilibrium μ₂ μ₃ γ β α ρ) := by
  rw [sirsPlanarField_eq_sirPlanarField, sirsEndemicEquilibrium_def]
  exact isGloballyAsymptoticallyStableIn_interior_sirBiologicalDomain hμ₂ hμ₃ρ hγ hα hR₀

/-- Unconditional exclusion of non-constant periodic trajectories of
`Papers.arxiv_2304_12864.sirsPlanarField` in the biological simplex $D$: for $\mu_2 \ge 0$,
$\mu_3 + \rho > 0$, $\gamma \ge 0$, $\mu_2 + \gamma > 0$, $\beta > 0$, $\alpha > 0$, and any
period $T > 0$, every local forward solution starting at $x_0 \in D$ with $x(T) = x_0$ is constant
on $[0, T]$, and $x_0$ is either $x_{\mathrm{DFE}}$ or (with $R_0 > 1$)
`Papers.arxiv_2304_12864.sirsEndemicEquilibrium`. -/
theorem eq_const_of_periodic_sirsPlanarField_in_sirBiologicalDomain {μ₂ μ₃ γ β α ρ T : ℝ}
    {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ρ : 0 < μ₃ + ρ) (hγ : 0 ≤ γ) (hμγ : 0 < μ₂ + γ)
    (hβ : 0 < β) (hα : 0 < α) (hT : 0 < T)
    (hx : IsLocalForwardODESol (sirsPlanarField μ₂ μ₃ γ β α ρ) univ x₀ T x)
    (hx₀ : x₀ ∈ sirBiologicalDomain) (hper : x T = x₀) :
    (x₀ = sirDFE ∨
      (1 < sirBasicReproductionNumber μ₂ γ β ∧ x₀ = sirsEndemicEquilibrium μ₂ μ₃ γ β α ρ)) ∧
      ∀ t ∈ Icc 0 T, x t = x₀ := by
  rw [sirsPlanarField_eq_sirPlanarField] at hx
  rw [sirsEndemicEquilibrium_def]
  exact eq_const_of_periodic_in_sirBiologicalDomain hμ₂ hμ₃ρ hγ hμγ hβ hα hT hx hx₀ hper

/-- Strict endemic prevalence increase under positive immunity loss: when $\mu_3 > 0$, $\gamma > 0$,
$\alpha > 0$, $R_0 > 1$, and $\rho > 0$, the SIRS endemic infected fraction strictly exceeds the
SIR endemic infected fraction. -/
theorem lt_snd_sirsEndemicEquilibrium_of_pos_rho {μ₂ μ₃ γ β α ρ : ℝ}
    (hμ₃ : 0 < μ₃) (hγ : 0 < γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) (hρ : 0 < ρ) :
    (sirEndemicEquilibrium μ₂ μ₃ γ β α).2 <
      (sirsEndemicEquilibrium μ₂ μ₃ γ β α ρ).2 := by
  rw [sirEndemicEquilibrium_snd, sirsEndemicEquilibrium_snd]
  have hμ₃ρ : 0 < μ₃ + ρ := add_pos hμ₃ hρ
  set R₀ := sirBasicReproductionNumber μ₂ γ β
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans hR₀
  set I₁ := sirEndemicI μ₂ μ₃ γ β α
  set I₂ := sirEndemicI μ₂ (μ₃ + ρ) γ β α
  have hI₁ : 0 < I₁ := sirEndemicI_pos hμ₃ hα hR₀
  have hI₂ : 0 < I₂ := sirEndemicI_pos hμ₃ρ hα hR₀
  have hq₁ := sirEndemicI_quad_eq hμ₃ hα hR₀
  have hq₂ := sirEndemicI_quad_eq hμ₃ρ hα hR₀
  have hrel : (μ₃ * (μ₃ + ρ) * (α * (I₂ + I₁) + R₀) + μ₃ * γ * R₀) * (I₂ - I₁) =
      γ * ρ * R₀ * I₁ := by
    linear_combination μ₃ * hq₂ - (μ₃ + ρ) * hq₁
  have hfac_pos : 0 < μ₃ * (μ₃ + ρ) * (α * (I₂ + I₁) + R₀) + μ₃ * γ * R₀ := by positivity
  have hrhs_pos : 0 < γ * ρ * R₀ * I₁ := by positivity
  have hdiff_pos : 0 < I₂ - I₁ :=
    pos_of_mul_pos_right (by linarith : 0 < (μ₃ * (μ₃ + ρ) * (α * (I₂ + I₁) + R₀) +
      μ₃ * γ * R₀) * (I₂ - I₁)) hfac_pos.le
  linarith

/-- Nonzero immunity loss $\rho \neq 0$ (with $\mu_3 > 0$, $\mu_3 + \rho > 0$, $\gamma > 0$,
$\alpha > 0$, and $R_0 > 1$) genuinely shifts the endemic equilibrium:
`Papers.arxiv_2304_12864.sirsEndemicEquilibrium` is distinct from
`Papers.arxiv_2304_12864.sirEndemicEquilibrium`. -/
theorem sirsEndemicEquilibrium_ne_sirEndemicEquilibrium {μ₂ μ₃ γ β α ρ : ℝ}
    (hμ₃ : 0 < μ₃) (hμ₃ρ : 0 < μ₃ + ρ) (hγ : 0 < γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) (hρ : ρ ≠ 0) :
    sirsEndemicEquilibrium μ₂ μ₃ γ β α ρ ≠ sirEndemicEquilibrium μ₂ μ₃ γ β α := by
  intro heq
  have hS : sirEndemicS μ₂ (μ₃ + ρ) γ β α = sirEndemicS μ₂ μ₃ γ β α := by
    have h1 := congrArg Prod.fst heq
    rwa [sirsEndemicEquilibrium_fst, sirEndemicEquilibrium_fst] at h1
  have hI : sirEndemicI μ₂ (μ₃ + ρ) γ β α = sirEndemicI μ₂ μ₃ γ β α := by
    have h2 := congrArg Prod.snd heq
    rwa [sirsEndemicEquilibrium_snd, sirEndemicEquilibrium_snd] at h2
  have hlin₁ := sirEndemic_linear_eq hμ₃ hα hR₀
  have hlin₂ := sirEndemic_linear_eq hμ₃ρ hα hR₀
  rw [hS, hI] at hlin₂
  have hmul : ρ * (1 - sirEndemicS μ₂ μ₃ γ β α - sirEndemicI μ₂ μ₃ γ β α) = 0 := by
    linear_combination hlin₂ - hlin₁
  have hgap : 0 < 1 - sirEndemicS μ₂ μ₃ γ β α - sirEndemicI μ₂ μ₃ γ β α := by
    linarith [sirEndemic_sum_lt_one hμ₃ hγ hα hR₀]
  exact hρ ((mul_eq_zero.mp hmul).resolve_right hgap.ne')

/-! ### Concrete Intended-Domain Epidemiological Benchmarks -/

/-- **Subcritical SIR and SIRS benchmark ($R_0 = \frac{1}{2} < 1$)**: at concrete strictly positive
rates $\mu_1 = \frac{1}{10}$, $\mu_2 = \frac{1}{5}$, $\mu_3 = \frac{1}{10}$, $\gamma = \frac{4}{5}$,
$\beta = \frac{1}{2}$, $\alpha = 2$, and $\rho = \frac{1}{4}$ from the interior initial state
$x_0 = \left(\frac{3}{5}, \frac{1}{5}\right) \in \mathrm{int}(D)$, both the SIR and SIRS systems
have locally and globally asymptotically stable disease-free equilibrium $x_{\mathrm{DFE}} = (1, 0)$
in $D$, admit no positive equilibrium, and possess global forward trajectories in $D$ starting at
$\left(\frac{3}{5}, \frac{1}{5}\right)$ that converge to $x_{\mathrm{DFE}}$. -/
theorem sir_sirs_subcritical_benchmark :
    sirBasicReproductionNumber (1 / 5) (4 / 5) (1 / 2) = 1 / 2 ∧
    ((3 / 5 : ℝ), (1 / 5 : ℝ)) ∈ interior sirBiologicalDomain ∧
    IsLocallyAsymptoticallyStable (sirPlanarField (1 / 5) (1 / 10) (4 / 5) (1 / 2) 2) sirDFE ∧
    IsGloballyAsymptoticallyStableIn (sirPlanarField (1 / 5) (1 / 10) (4 / 5) (1 / 2) 2)
      sirBiologicalDomain sirDFE ∧
    (¬ ∃ p : ℝ × ℝ, 0 < p.2 ∧ sirPlanarField (1 / 5) (1 / 10) (4 / 5) (1 / 2) 2 p = 0) ∧
    (∃ x : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol (sirPlanarField (1 / 5) (1 / 10) (4 / 5) (1 / 2) 2) univ
        (3 / 5, 1 / 5) x ∧
      (∀ t ≥ 0, x t ∈ sirBiologicalDomain) ∧
      Tendsto x atTop (𝓝 sirDFE)) ∧
    sirsField3D (sirRecruitment (1 / 10) (1 / 5) (1 / 10) (3 / 5) (1 / 5) (1 / 5))
        (1 / 10) (1 / 5) (1 / 10) (4 / 5) (1 / 2) 2 (1 / 4) (3 / 5, 1 / 5, 1 / 5) =
      sirsBalancedField3D (1 / 5) (1 / 10) (4 / 5) (1 / 2) 2 (1 / 4) (3 / 5, 1 / 5, 1 / 5) ∧
    IsLocallyAsymptoticallyStable
      (sirsPlanarField (1 / 5) (1 / 10) (4 / 5) (1 / 2) 2 (1 / 4)) sirDFE ∧
    IsGloballyAsymptoticallyStableIn
      (sirsPlanarField (1 / 5) (1 / 10) (4 / 5) (1 / 2) 2 (1 / 4))
      sirBiologicalDomain sirDFE ∧
    (¬ ∃ p : ℝ × ℝ, 0 < p.2 ∧
      sirsPlanarField (1 / 5) (1 / 10) (4 / 5) (1 / 2) 2 (1 / 4) p = 0) ∧
    (∃ x : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol (sirsPlanarField (1 / 5) (1 / 10) (4 / 5) (1 / 2) 2 (1 / 4)) univ
        (3 / 5, 1 / 5) x ∧
      (∀ t ≥ 0, x t ∈ sirBiologicalDomain) ∧
      Tendsto x atTop (𝓝 sirDFE)) := by
  have hR₀ : sirBasicReproductionNumber (1 / 5) (4 / 5) (1 / 2) = 1 / 2 := by
    rw [sirBasicReproductionNumber_def]; norm_num
  have hR₀_lt : sirBasicReproductionNumber (1 / 5) (4 / 5) (1 / 2) < 1 := by linarith
  have hx₀_int : ((3 / 5 : ℝ), (1 / 5 : ℝ)) ∈ interior sirBiologicalDomain := by
    rw [interior_sirBiologicalDomain]; norm_num
  have hx₀_D : ((3 / 5 : ℝ), (1 / 5 : ℝ)) ∈ sirBiologicalDomain := interior_subset hx₀_int
  have hgas_sir : IsGloballyAsymptoticallyStableIn
      (sirPlanarField (1 / 5) (1 / 10) (4 / 5) (1 / 2) 2) sirBiologicalDomain sirDFE :=
    isGloballyAsymptoticallyStableIn_sirDFE (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hR₀_lt
  have hgas_sirs : IsGloballyAsymptoticallyStableIn
      (sirsPlanarField (1 / 5) (1 / 10) (4 / 5) (1 / 2) 2 (1 / 4)) sirBiologicalDomain sirDFE :=
    isGloballyAsymptoticallyStableIn_sirsDFE (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hR₀_lt
  obtain ⟨x₁, hx₁, hx₁D⟩ := exists_globalForwardODESol_sirBiologicalDomain
    (μ₂ := 1 / 5) (μ₃ := 1 / 10) (γ := 4 / 5) (β := 1 / 2) (α := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀_D
  obtain ⟨x₂, hx₂, hx₂D⟩ := exists_globalForwardODESol_sirsPlanarField_sirBiologicalDomain
    (μ₂ := 1 / 5) (μ₃ := 1 / 10) (γ := 4 / 5) (β := 1 / 2) (α := 2) (ρ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀_D
  refine ⟨hR₀, hx₀_int,
    (isLocallyAsymptoticallyStable_sirDFE_iff (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr hR₀_lt,
    hgas_sir,
    not_exists_pos_equilibrium_of_le_one (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hR₀_lt.le,
    ⟨x₁, hx₁, hx₁D, (isGloballyAsymptoticallyStableIn_iff.mp hgas_sir).2.2 x₁
      (hx₁.apply_zero.symm ▸ hx₁) (hx₁.apply_zero.symm ▸ hx₀_D)⟩,
    sirsField3D_eq_sirsBalancedField3D rfl,
    (isLocallyAsymptoticallyStable_sirsDFE_iff (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr hR₀_lt,
    hgas_sirs,
    not_exists_pos_equilibrium_sirsPlanarField_of_le_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hR₀_lt.le,
    ⟨x₂, hx₂, hx₂D, (isGloballyAsymptoticallyStableIn_iff.mp hgas_sirs).2.2 x₂
      (hx₂.apply_zero.symm ▸ hx₂) (hx₂.apply_zero.symm ▸ hx₀_D)⟩⟩

/-- **Critical threshold benchmark ($R_0 = 1$)**: at $\mu_2 = \frac{1}{5}$, $\mu_3 = \frac{1}{10}$,
$\gamma = \frac{4}{5}$, $\beta = 1$, $\alpha = 2$, and $\rho = \frac{1}{4}$, the disease-free
equilibrium $x_{\mathrm{DFE}} = (1, 0)$ fails ambient Lyapunov stability in
$\mathbb{R} \times \mathbb{R}$, yet every global forward solution starting in the biological simplex
$D$ (including from $\left(\frac{3}{5}, \frac{1}{5}\right) \in \mathrm{int}(D)$) converges to
$x_{\mathrm{DFE}}$ as $t \to +\infty$, for both the SIR and SIRS systems. -/
theorem sir_critical_threshold_benchmark :
    sirBasicReproductionNumber (1 / 5) (4 / 5) 1 = 1 ∧
    ¬ IsLyapunovStable (sirPlanarField (1 / 5) (1 / 10) (4 / 5) 1 2) sirDFE ∧
    (∀ x : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol (sirPlanarField (1 / 5) (1 / 10) (4 / 5) 1 2) univ (x 0) x →
      x 0 ∈ sirBiologicalDomain →
      Tendsto x atTop (𝓝 sirDFE)) ∧
    (∃ x : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol (sirPlanarField (1 / 5) (1 / 10) (4 / 5) 1 2) univ
        (3 / 5, 1 / 5) x ∧
      (∀ t ≥ 0, x t ∈ sirBiologicalDomain) ∧
      Tendsto x atTop (𝓝 sirDFE)) ∧
    ¬ IsLyapunovStable (sirsPlanarField (1 / 5) (1 / 10) (4 / 5) 1 2 (1 / 4)) sirDFE ∧
    (∀ x : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol (sirsPlanarField (1 / 5) (1 / 10) (4 / 5) 1 2 (1 / 4)) univ
        (x 0) x →
      x 0 ∈ sirBiologicalDomain →
      Tendsto x atTop (𝓝 sirDFE)) := by
  have hR₀ : sirBasicReproductionNumber (1 / 5) (4 / 5) 1 = 1 := by
    rw [sirBasicReproductionNumber_def]; norm_num
  have hx₀_D : ((3 / 5 : ℝ), (1 / 5 : ℝ)) ∈ sirBiologicalDomain := by
    rw [mem_sirBiologicalDomain_iff]; norm_num
  have hattr_sir : ∀ x : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol (sirPlanarField (1 / 5) (1 / 10) (4 / 5) 1 2) univ (x 0) x →
      x 0 ∈ sirBiologicalDomain → Tendsto x atTop (𝓝 sirDFE) :=
    fun _ hx hx₀ ↦ tendsto_sirDFE_of_mem_sirBiologicalDomain_of_eq_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR₀ hx hx₀
  obtain ⟨x₁, hx₁, hx₁D⟩ := exists_globalForwardODESol_sirBiologicalDomain
    (μ₂ := 1 / 5) (μ₃ := 1 / 10) (γ := 4 / 5) (β := 1) (α := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀_D
  refine ⟨hR₀,
    not_isLyapunovStable_sirDFE_of_one_le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hR₀.ge,
    hattr_sir,
    ⟨x₁, hx₁, hx₁D, hattr_sir x₁ (hx₁.apply_zero.symm ▸ hx₁) (hx₁.apply_zero.symm ▸ hx₀_D)⟩,
    not_isLyapunovStable_sirsDFE_of_one_le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hR₀.ge,
    fun _ hx hx₀ ↦ tendsto_sirsDFE_of_mem_sirBiologicalDomain_of_eq_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR₀ hx hx₀⟩

/-- **Supercritical SIR and SIRS benchmark ($R_0 = 2 > 1$)**: at concrete strictly positive rates
$\mu_2 = \frac{1}{5}$, $\mu_3 = \frac{1}{10}$, $\gamma = \frac{4}{5}$, $\beta = 2$, $\alpha = 2$,
and $\rho = \frac{1}{4}$ from $x_0 = \left(\frac{3}{5}, \frac{1}{5}\right) \in \mathrm{int}(D)$,
both the SIR and SIRS systems exhibit Lyapunov instability of $x_{\mathrm{DFE}}$, a unique interior
endemic equilibrium that is locally asymptotically stable, not globally asymptotically stable on all
of $D$, and globally asymptotically stable on both $D_+$ and $\mathrm{int}(D)$, global trajectory
convergence from $\left(\frac{3}{5}, \frac{1}{5}\right)$, absence of non-constant periodic orbits in
$D$, and a strict shift $x^*_{\mathrm{SIRS}} \neq x^*_{\mathrm{SIR}}$ with
$I^*_{\mathrm{SIRS}} > I^*_{\mathrm{SIR}}$ induced by immunity loss $\rho = \frac{1}{4} > 0$. -/
theorem sir_sirs_supercritical_benchmark :
    sirBasicReproductionNumber (1 / 5) (4 / 5) 2 = 2 ∧
    ¬ IsLyapunovStable (sirPlanarField (1 / 5) (1 / 10) (4 / 5) 2 2) sirDFE ∧
    sirEndemicEquilibrium (1 / 5) (1 / 10) (4 / 5) 2 2 ∈ interior sirBiologicalDomain ∧
    IsLocallyAsymptoticallyStable (sirPlanarField (1 / 5) (1 / 10) (4 / 5) 2 2)
      (sirEndemicEquilibrium (1 / 5) (1 / 10) (4 / 5) 2 2) ∧
    ¬ IsGloballyAsymptoticallyStableIn (sirPlanarField (1 / 5) (1 / 10) (4 / 5) 2 2)
        sirBiologicalDomain (sirEndemicEquilibrium (1 / 5) (1 / 10) (4 / 5) 2 2) ∧
    IsGloballyAsymptoticallyStableIn (sirPlanarField (1 / 5) (1 / 10) (4 / 5) 2 2)
      sirPositiveDomain (sirEndemicEquilibrium (1 / 5) (1 / 10) (4 / 5) 2 2) ∧
    IsGloballyAsymptoticallyStableIn (sirPlanarField (1 / 5) (1 / 10) (4 / 5) 2 2)
      (interior sirBiologicalDomain) (sirEndemicEquilibrium (1 / 5) (1 / 10) (4 / 5) 2 2) ∧
    (∃ x : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol (sirPlanarField (1 / 5) (1 / 10) (4 / 5) 2 2) univ
        (3 / 5, 1 / 5) x ∧
      (∀ t ≥ 0, x t ∈ sirBiologicalDomain) ∧
      Tendsto x atTop (𝓝 (sirEndemicEquilibrium (1 / 5) (1 / 10) (4 / 5) 2 2))) ∧
    (∀ (T : ℝ) (x₀ : ℝ × ℝ) (x : ℝ → ℝ × ℝ), 0 < T →
      IsLocalForwardODESol (sirPlanarField (1 / 5) (1 / 10) (4 / 5) 2 2) univ x₀ T x →
      x₀ ∈ sirBiologicalDomain → x T = x₀ → ∀ t ∈ Icc 0 T, x t = x₀) ∧
    ¬ IsLyapunovStable (sirsPlanarField (1 / 5) (1 / 10) (4 / 5) 2 2 (1 / 4)) sirDFE ∧
    sirsEndemicEquilibrium (1 / 5) (1 / 10) (4 / 5) 2 2 (1 / 4) ∈
      interior sirBiologicalDomain ∧
    IsLocallyAsymptoticallyStable (sirsPlanarField (1 / 5) (1 / 10) (4 / 5) 2 2 (1 / 4))
      (sirsEndemicEquilibrium (1 / 5) (1 / 10) (4 / 5) 2 2 (1 / 4)) ∧
    ¬ IsGloballyAsymptoticallyStableIn
        (sirsPlanarField (1 / 5) (1 / 10) (4 / 5) 2 2 (1 / 4)) sirBiologicalDomain
        (sirsEndemicEquilibrium (1 / 5) (1 / 10) (4 / 5) 2 2 (1 / 4)) ∧
    IsGloballyAsymptoticallyStableIn (sirsPlanarField (1 / 5) (1 / 10) (4 / 5) 2 2 (1 / 4))
      sirPositiveDomain (sirsEndemicEquilibrium (1 / 5) (1 / 10) (4 / 5) 2 2 (1 / 4)) ∧
    IsGloballyAsymptoticallyStableIn (sirsPlanarField (1 / 5) (1 / 10) (4 / 5) 2 2 (1 / 4))
      (interior sirBiologicalDomain)
      (sirsEndemicEquilibrium (1 / 5) (1 / 10) (4 / 5) 2 2 (1 / 4)) ∧
    (∃ x : ℝ → ℝ × ℝ,
      IsGlobalForwardODESol (sirsPlanarField (1 / 5) (1 / 10) (4 / 5) 2 2 (1 / 4)) univ
        (3 / 5, 1 / 5) x ∧
      (∀ t ≥ 0, x t ∈ sirBiologicalDomain) ∧
      Tendsto x atTop (𝓝 (sirsEndemicEquilibrium (1 / 5) (1 / 10) (4 / 5) 2 2 (1 / 4)))) ∧
    (∀ (T : ℝ) (x₀ : ℝ × ℝ) (x : ℝ → ℝ × ℝ), 0 < T →
      IsLocalForwardODESol (sirsPlanarField (1 / 5) (1 / 10) (4 / 5) 2 2 (1 / 4)) univ
        x₀ T x →
      x₀ ∈ sirBiologicalDomain → x T = x₀ → ∀ t ∈ Icc 0 T, x t = x₀) ∧
    (sirEndemicEquilibrium (1 / 5) (1 / 10) (4 / 5) 2 2).2 <
      (sirsEndemicEquilibrium (1 / 5) (1 / 10) (4 / 5) 2 2 (1 / 4)).2 ∧
    sirsEndemicEquilibrium (1 / 5) (1 / 10) (4 / 5) 2 2 (1 / 4) ≠
      sirEndemicEquilibrium (1 / 5) (1 / 10) (4 / 5) 2 2 := by
  have hR₀ : sirBasicReproductionNumber (1 / 5) (4 / 5) 2 = 2 := by
    rw [sirBasicReproductionNumber_def]; norm_num
  have hR₀_gt : 1 < sirBasicReproductionNumber (1 / 5) (4 / 5) 2 := by linarith
  have hx₀_int : ((3 / 5 : ℝ), (1 / 5 : ℝ)) ∈ interior sirBiologicalDomain := by
    rw [interior_sirBiologicalDomain]; norm_num
  have hx₀_pos : ((3 / 5 : ℝ), (1 / 5 : ℝ)) ∈ sirPositiveDomain :=
    interior_sirBiologicalDomain_subset_sirPositiveDomain hx₀_int
  have hx₀_D : ((3 / 5 : ℝ), (1 / 5 : ℝ)) ∈ sirBiologicalDomain := interior_subset hx₀_int
  obtain ⟨x₁, hx₁, hx₁D⟩ := exists_globalForwardODESol_sirBiologicalDomain
    (μ₂ := 1 / 5) (μ₃ := 1 / 10) (γ := 4 / 5) (β := 2) (α := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀_D
  obtain ⟨x₂, hx₂, hx₂D⟩ := exists_globalForwardODESol_sirsPlanarField_sirBiologicalDomain
    (μ₂ := 1 / 5) (μ₃ := 1 / 10) (γ := 4 / 5) (β := 2) (α := 2) (ρ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx₀_D
  refine ⟨hR₀,
    not_isLyapunovStable_sirDFE_of_one_le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hR₀_gt.le,
    sirEndemicEquilibrium_mem_interior_sirBiologicalDomain (by norm_num) (by norm_num)
      (by norm_num) hR₀_gt,
    isLocallyAsymptoticallyStable_sirEndemicEquilibrium (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hR₀_gt,
    not_isGloballyAsymptoticallyStableIn_sirBiologicalDomain_sirEndemicEquilibrium
      (by norm_num) (by norm_num) hR₀_gt,
    isGloballyAsymptoticallyStableIn_sirPositiveDomain (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hR₀_gt,
    isGloballyAsymptoticallyStableIn_interior_sirBiologicalDomain (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hR₀_gt,
    ⟨x₁, hx₁, hx₁D, tendsto_sirEndemicEquilibrium_of_mem_sirPositiveDomain
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR₀_gt hx₁ hx₀_pos⟩,
    fun _ _ _ hT hx hx₀ hper ↦ (eq_const_of_periodic_in_sirBiologicalDomain
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hT hx hx₀ hper).2,
    not_isLyapunovStable_sirsDFE_of_one_le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hR₀_gt.le,
    sirsEndemicEquilibrium_mem_interior_sirBiologicalDomain (by norm_num) (by norm_num)
      (by norm_num) hR₀_gt,
    isLocallyAsymptoticallyStable_sirsEndemicEquilibrium (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hR₀_gt,
    not_isGloballyAsymptoticallyStableIn_sirBiologicalDomain_sirsEndemicEquilibrium
      (by norm_num) (by norm_num) hR₀_gt,
    isGloballyAsymptoticallyStableIn_sirsEndemicEquilibrium_sirPositiveDomain
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR₀_gt,
    isGloballyAsymptoticallyStableIn_sirsEndemicEquilibrium_interior
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR₀_gt,
    ⟨x₂, hx₂, hx₂D, tendsto_sirsEndemicEquilibrium_of_mem_sirPositiveDomain
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hR₀_gt hx₂ hx₀_pos⟩,
    fun _ _ _ hT hx hx₀ hper ↦ (eq_const_of_periodic_sirsPlanarField_in_sirBiologicalDomain
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hT hx hx₀ hper).2,
    lt_snd_sirsEndemicEquilibrium_of_pos_rho (by norm_num) (by norm_num) (by norm_num)
      hR₀_gt (by norm_num),
    sirsEndemicEquilibrium_ne_sirEndemicEquilibrium (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hR₀_gt (by norm_num)⟩

end Papers.arxiv_2304_12864

end
