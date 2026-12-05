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

public import Papers.arxiv_2304_12864.EndemicLyapunov
public import Papers.arxiv_2304_12864.SimplexWellPosedness

import PaperLib.Analysis.ODE.LyapunovComparison

/-!
# Global Endemic Stability via Quadratic–Volterra Lyapunov Function and Periodic-Orbit Exclusion

Formalization (under standard Lean axioms) of the global asymptotic stability analysis of the
endemic equilibrium $x^* = (S^*, I^*)$ for the normalized planar SIR epidemic system with
non-monotone incidence $\frac{\beta S I}{1 + \alpha I^2}$ and compartment-specific mortality rates,
together with the boundary disproof on the full biological simplex $D$, the sharp global asymptotic
stability theorems on the infective domain $D_+ = \{(S, I) \in D \mid I > 0\}$ and on the open
interior $\mathrm{int}(D)$, and unconditional exclusion of non-constant periodic orbits in $D$.

## Main declarations

* **Boundary disproof on $D$ and global asymptotic stability on $D_+$ and $\mathrm{int}(D)$**:
  `not_isGloballyAsymptoticallyStableIn_sirBiologicalDomain_sirEndemicEquilibrium`,
  `tendsto_sirEndemicEquilibrium_of_mem_sirPositiveDomain`,
  `isGloballyAsymptoticallyStableIn_sirPositiveDomain`,
  `isGloballyAsymptoticallyStableIn_interior_sirBiologicalDomain`.
* **Unconditional absence of non-constant periodic orbits in $D$**:
  `eq_const_of_periodic_in_sirBiologicalDomain`.

## Source correspondence

* Source file: `Stability_Analysis_2023.tex` (`arXiv:2304.12864v1`).
* Section 6, Subsection 6.2 (lines 288–290 and 303–323): global asymptotic stability of $x^*$
  via the quadratic–Volterra Lyapunov function from
  `Papers.arxiv_2304_12864.EndemicLyapunov`.
* Section 6, Subsection 6.1 (line 299): absence of non-constant periodic trajectories in $D$.

## Formalization Notes

* **Domain of global endemic stability (Section 6, lines 288–290 and 322)**: the source text states
  global asymptotic stability of the endemic equilibrium $x^*$ on the entire closed simplex $D$ when
  $R_0 > 1$. Because the disease-free boundary $\{(S, 0) \mid S \in [0, 1]\} \subseteq D$ is
  forward invariant and every trajectory starting on $\{I = 0\}$ converges to $x_{\mathrm{DFE}} =
  (1, 0) \neq x^*$ (where $\ln(I / I^*)$ is also singular), global asymptotic stability cannot hold
  on all of $D$; this statement discrepancy is recorded in
  `not_isGloballyAsymptoticallyStableIn_sirBiologicalDomain_sirEndemicEquilibrium`.
  On the maximal infective domain $D_+ = \{(S, I) \in D \mid I > 0\}$ (and on $\mathrm{int}(D)$ when
  $\gamma > 0$), $V$ is smooth, nonnegative, and strictly dissipative away from $x^*$, yielding
  `isGloballyAsymptoticallyStableIn_sirPositiveDomain` and
  `isGloballyAsymptoticallyStableIn_interior_sirBiologicalDomain`.
-/

public section

namespace Papers.arxiv_2304_12864

open Filter Metric ODE Set Topology

private lemma beta_pos_of_one_lt_R₀ {μ₂ γ β : ℝ} (hμγ : 0 < μ₂ + γ)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) : 0 < β := by
  rw [sirBasicReproductionNumber_def] at hR₀
  linarith [(one_lt_div hμγ).mp hR₀]

/-! ### Part B. Boundary Counterexample on $D$ and Global Asymptotic Stability on $D_+$ -/

/-- Disproof of global asymptotic stability of the endemic equilibrium on the full closed biological
simplex $D$: whenever $\mu_3 > 0$, $\alpha > 0$, and $R_0 > 1$, trajectories starting on the
disease-free boundary $\{I = 0\} \cap D$ converge to $x_{\mathrm{DFE}} = (1, 0) \neq x^*$, so $x^*$
is not globally asymptotically stable in `Papers.arxiv_2304_12864.sirBiologicalDomain`. -/
theorem not_isGloballyAsymptoticallyStableIn_sirBiologicalDomain_sirEndemicEquilibrium
    {μ₂ μ₃ γ β α : ℝ} (hμ₃ : 0 < μ₃) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    ¬ IsGloballyAsymptoticallyStableIn (sirPlanarField μ₂ μ₃ γ β α) sirBiologicalDomain
        (sirEndemicEquilibrium μ₂ μ₃ γ β α) := by
  intro hgas
  obtain ⟨_, _, hattr⟩ := isGloballyAsymptoticallyStableIn_iff.mp hgas
  let x : ℝ → ℝ × ℝ := sirDiseaseFreeTrajectory μ₃ 1
  have hx0 : x 0 = sirDFE := by
    dsimp only [x]
    rw [sirDiseaseFreeTrajectory_zero, sirDFE_def]
  have hx_sol : IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ (x 0) x := by
    dsimp only [x]
    rw [sirDiseaseFreeTrajectory_zero]
    exact isGlobalForwardODESol_sirDiseaseFreeTrajectory μ₂ μ₃ γ β α 1
  have hlim_end : Tendsto x atTop (𝓝 (sirEndemicEquilibrium μ₂ μ₃ γ β α)) :=
    hattr x hx_sol (hx0 ▸ sirDFE_mem_sirBiologicalDomain)
  have hlim_dfe : Tendsto x atTop (𝓝 sirDFE) := by
    rw [sirDFE_def]
    exact tendsto_sirDiseaseFreeTrajectory hμ₃
  exact sirEndemicEquilibrium_ne_sirDFE hμ₃ hα hR₀ (tendsto_nhds_unique hlim_end hlim_dfe)

private lemma continuous_sirEndemicLyapunovDeriv {μ₂ μ₃ γ β α : ℝ} (hα : 0 < α) :
    Continuous (sirEndemicLyapunovDeriv μ₂ μ₃ γ β α) := by
  have hden : ∀ p : ℝ × ℝ, 1 + α * p.2 ^ 2 ≠ 0 := fun p ↦
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα.le (sq_nonneg p.2))).ne'
  have heq : sirEndemicLyapunovDeriv μ₂ μ₃ γ β α = fun p : ℝ × ℝ ↦
      -μ₃ * (p.1 - sirEndemicS μ₂ μ₃ γ β α) ^ 2 -
        (μ₃ + γ) * (p.2 - sirEndemicI μ₂ μ₃ γ β α) ^ 2 -
        (2 * μ₃ + γ) * α * p.1 * (sirEndemicI μ₂ μ₃ γ β α + p.2) / (1 + α * p.2 ^ 2) *
          (p.2 - sirEndemicI μ₂ μ₃ γ β α) ^ 2 :=
    funext (sirEndemicLyapunovDeriv_def μ₂ μ₃ γ β α)
  rw [heq]
  fun_prop (disch := exact hden _)

/-- Global forward convergence on the infective domain $D_+ = \{(S, I) \in D \mid I > 0\}$: for
$\mu_2 \ge 0$, $\mu_3 > 0$, $\gamma \ge 0$, $\mu_2 + \gamma > 0$, $\alpha > 0$, and $R_0 > 1$,
every global forward solution of `Papers.arxiv_2304_12864.sirPlanarField` starting in $D_+$
converges to `Papers.arxiv_2304_12864.sirEndemicEquilibrium` as $t \to +\infty$. -/
theorem tendsto_sirEndemicEquilibrium_of_mem_sirPositiveDomain {μ₂ μ₃ γ β α : ℝ}
    {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hμγ : 0 < μ₂ + γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β)
    (hx : IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ x₀ x)
    (hx₀ : x₀ ∈ sirPositiveDomain) :
    Tendsto x atTop (𝓝 (sirEndemicEquilibrium μ₂ μ₃ γ β α)) := by
  have hβ : 0 < β := beta_pos_of_one_lt_R₀ hμγ hR₀
  have hinv := isPositivelyInvariant_iff.mp
    (isPositivelyInvariant_sirPositiveDomain hμ₂ hμ₃.le hγ hβ.le hα)
    x (hx.apply_zero.symm ▸ hx) (hx.apply_zero.symm ▸ hx₀)
  have hxD : ∀ t ≥ 0, x t ∈ sirBiologicalDomain :=
    fun t ht ↦ (mem_sirPositiveDomain_iff.mp (hinv t ht)).1
  have hxI : ∀ t ≥ 0, 0 < (x t).2 :=
    fun t ht ↦ (mem_sirPositiveDomain_iff.mp (hinv t ht)).2
  let g : ℝ → ℝ := fun t ↦ sirEndemicLyapunov μ₂ μ₃ γ β α (x t)
  let g' : ℝ → ℝ := fun t ↦ sirEndemicLyapunovDeriv μ₂ μ₃ γ β α (x t)
  have hg_d0 : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt g (g' t) (Ici 0) t := fun t ht ↦
    hasDerivWithinAt_sirEndemicLyapunov_comp hμγ hμ₃ hα hR₀ (hx.hasDerivWithinAt ht) (hxI t ht)
  have hg_cont : ContinuousOn g (Ici 0) := fun t ht ↦ (hg_d0 t ht).continuousWithinAt
  have hg_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt g (g' t) (Ici t) t := fun t ht ↦
    (hg_d0 t ht).mono (Ici_subset_Ici.mpr ht)
  have hg'_nonpos : ∀ t ≥ (0 : ℝ), g' t ≤ 0 := fun t ht ↦
    sirEndemicLyapunovDeriv_nonpos hμ₃ hγ hα hR₀ (mem_sirBiologicalDomain_iff.mp (hxD t ht)).1
      (mem_sirBiologicalDomain_iff.mp (hxD t ht)).2.1
  have hanti : AntitoneOn g (Ici 0) := fun a ha _ _ hab ↦ by
    simpa using le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
      (hg_cont.mono (fun _ hs ↦ ha.trans hs)) (fun s hs ↦ hg_deriv s (ha.trans hs))
      (fun s hs ↦ by simpa using hg'_nonpos s (ha.trans hs)) hab
  have hbdd : BddBelow (g '' Ici 0) :=
    ⟨0, fun _ ⟨t, ht, hgt⟩ ↦ hgt ▸ sirEndemicLyapunov_nonneg hμγ hμ₃ hγ hα hR₀ (hxI t ht)⟩
  let L : ℝ := sInf (g '' Ici 0)
  have hg_lim : Tendsto g atTop (𝓝 L) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    have hne : (g '' Ici (0 : ℝ)).Nonempty := Set.Nonempty.image g ⟨0, self_mem_Ici⟩
    obtain ⟨_, ⟨T, hT0, rfl⟩, hTL⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right L hε)
    refine ⟨max T 0, fun s hs ↦ ?_⟩
    have hs0 : 0 ≤ s := (le_max_right T 0).trans hs
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (csInf_le hbdd ⟨s, hs0, rfl⟩))]
    linarith [hanti hT0 hs0 ((le_max_left T 0).trans hs)]
  have hf_cont : Continuous (sirPlanarField μ₂ μ₃ γ β α) :=
    (contDiff_sirPlanarField hα).continuous
  obtain ⟨M, hM⟩ := (isCompact_sirBiologicalDomain.image hf_cont).isBounded.exists_norm_le
  have hx_uc : UniformContinuousOn x (Ici 0) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    refine ⟨ε / (max M 0 + 1), div_pos hε (by positivity), fun s hs t ht hst ↦ ?_⟩
    have hlip := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr ↦ hx.hasDerivWithinAt hr)
      (fun r hr ↦ (hM _ ⟨x r, hxD r hr, rfl⟩).trans (le_max_left M 0)) ht hs
    rw [dist_eq_norm] at hst ⊢
    calc ‖x s - x t‖ ≤ max M 0 * ‖s - t‖ := hlip
      _ ≤ (max M 0 + 1) * ‖s - t‖ := by nlinarith [norm_nonneg (s - t)]
      _ < (max M 0 + 1) * (ε / (max M 0 + 1)) :=
          mul_lt_mul_of_pos_left hst (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity : (0 : ℝ) < max M 0 + 1).ne'
  have hg'_uc : UniformContinuousOn g' (Ici 0) :=
    (isCompact_sirBiologicalDomain.uniformContinuousOn_of_continuous
      (continuous_sirEndemicLyapunovDeriv hα).continuousOn).comp hx_uc hxD
  have hg'_zero : Tendsto g' atTop (𝓝 0) :=
    tendsto_zero_of_uniformContinuousOn_of_hasDerivWithinAt hg_cont hg_lim hg_deriv hg'_uc
  have hS_sq : Tendsto (fun t ↦ ((x t).1 - sirEndemicS μ₂ μ₃ γ β α) ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ by
        have hq := sirEndemicLyapunovDeriv_le_quad hμ₃ hγ hα hR₀
          (mem_sirBiologicalDomain_iff.mp (hxD t ht)).1
          (mem_sirBiologicalDomain_iff.mp (hxD t ht)).2.1
        change ((x t).1 - sirEndemicS μ₂ μ₃ γ β α) ^ 2 ≤ (-1 / μ₃) * g' t
        rw [div_mul_eq_mul_div, le_div_iff₀ hμ₃]
        nlinarith [sq_nonneg ((x t).2 - sirEndemicI μ₂ μ₃ γ β α)])
      (by simpa using hg'_zero.const_mul (-1 / μ₃))
  have hI_sq : Tendsto (fun t ↦ ((x t).2 - sirEndemicI μ₂ μ₃ γ β α) ^ 2) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ by
        have hq := sirEndemicLyapunovDeriv_le_quad hμ₃ hγ hα hR₀
          (mem_sirBiologicalDomain_iff.mp (hxD t ht)).1
          (mem_sirBiologicalDomain_iff.mp (hxD t ht)).2.1
        change ((x t).2 - sirEndemicI μ₂ μ₃ γ β α) ^ 2 ≤ (-1 / (μ₃ + γ)) * g' t
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < μ₃ + γ)]
        nlinarith [sq_nonneg ((x t).1 - sirEndemicS μ₂ μ₃ γ β α)])
      (by simpa using hg'_zero.const_mul (-1 / (μ₃ + γ)))
  have hS_lim : Tendsto (fun t ↦ (x t).1) atTop (𝓝 (sirEndemicS μ₂ μ₃ γ β α)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hS_sq
  have hI_lim : Tendsto (fun t ↦ (x t).2) atTop (𝓝 (sirEndemicI μ₂ μ₃ γ β α)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hI_sq
  rw [sirEndemicEquilibrium_def]
  exact hS_lim.prodMk_nhds hI_lim

private lemma sirEndemicLyapunov_quad_lower {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    ∃ κ > (0 : ℝ), ∀ p : ℝ × ℝ,
      ‖p - sirEndemicEquilibrium μ₂ μ₃ γ β α‖ ≤ sirEndemicI μ₂ μ₃ γ β α / 2 →
      κ * ‖p - sirEndemicEquilibrium μ₂ μ₃ γ β α‖ ^ 2 ≤ sirEndemicLyapunov μ₂ μ₃ γ β α p := by
  have hβ : 0 < β := beta_pos_of_one_lt_R₀ hμγ hR₀
  set Sstar := sirEndemicS μ₂ μ₃ γ β α
  set Istar := sirEndemicI μ₂ μ₃ γ β α
  have hIstar : 0 < Istar := sirEndemicI_pos hμ₃ hα hR₀
  let cV : ℝ := (2 * μ₃ + γ) / β * (1 + α * Istar ^ 2)
  have hcV : 0 < cV := mul_pos (div_pos (by linarith) hβ) (by positivity)
  let K : ℝ := cV / (9 * Istar)
  have hK : 0 < K := div_pos hcV (by positivity)
  let κ : ℝ := min (1 / 4) (K / 3)
  refine ⟨κ, lt_min (by norm_num) (by positivity), fun p hp ↦ ?_⟩
  have hp2_abs : |p.2 - Istar| ≤ Istar / 2 := by
    have h2 : |p.2 - (sirEndemicEquilibrium μ₂ μ₃ γ β α).2| ≤
        ‖p - sirEndemicEquilibrium μ₂ μ₃ γ β α‖ := le_max_right _ _
    rw [sirEndemicEquilibrium_snd] at h2
    exact h2.trans hp
  have hp2_pos : 0 < p.2 := by linarith [(abs_le.mp hp2_abs).1]
  have hp2_ub : p.2 ≤ 4 * Istar := by linarith [(abs_le.mp hp2_abs).2]
  have hv := sirVolterraTerm_ge_sq_div hIstar hp2_pos hp2_ub
  have hlyap_ge : (1 / 2) * ((p.1 - Sstar) + (p.2 - Istar)) ^ 2 + K * (p.2 - Istar) ^ 2 ≤
      sirEndemicLyapunov μ₂ μ₃ γ β α p := by
    rw [sirEndemicLyapunov_eq_volterra]
    have hmul : K * (p.2 - Istar) ^ 2 ≤ cV * sirVolterraTerm Istar p.2 := by
      calc K * (p.2 - Istar) ^ 2 = cV * ((p.2 - Istar) ^ 2 / (9 * Istar)) := by dsimp [K]; ring
        _ ≤ cV * sirVolterraTerm Istar p.2 := mul_le_mul_of_nonneg_left hv hcV.le
    linarith
  have hκ1 : κ ≤ 1 / 4 := min_le_left _ _
  have hκ2 : κ ≤ K / 3 := min_le_right _ _
  have hnorm_sq : ‖p - sirEndemicEquilibrium μ₂ μ₃ γ β α‖ ^ 2 ≤
      (p.1 - Sstar) ^ 2 + (p.2 - Istar) ^ 2 := by
    rw [sirEndemicEquilibrium_def]
    change max |p.1 - Sstar| |p.2 - Istar| ^ 2 ≤ (p.1 - Sstar) ^ 2 + (p.2 - Istar) ^ 2
    rcases max_cases |p.1 - Sstar| |p.2 - Istar| with ⟨hm, _⟩ | ⟨hm, _⟩ <;>
      rw [hm, sq_abs] <;> nlinarith [sq_nonneg (p.1 - Sstar), sq_nonneg (p.2 - Istar)]
  have hquad_id : 2 * ((p.1 - Sstar) + (p.2 - Istar)) ^ 2 + 3 * (p.2 - Istar) ^ 2 =
      ((p.1 - Sstar) + 2 * (p.2 - Istar)) ^ 2 + (p.1 - Sstar) ^ 2 + (p.2 - Istar) ^ 2 := by ring
  have hκ_pos : 0 < κ := lt_min (by norm_num) (by positivity)
  nlinarith [sq_nonneg ((p.1 - Sstar) + (p.2 - Istar)), sq_nonneg (p.2 - Istar),
    sq_nonneg ((p.1 - Sstar) + 2 * (p.2 - Istar))]

private lemma continuousAt_sirEndemicLyapunov_equilibrium {μ₂ μ₃ γ β α : ℝ}
    (hμ₃ : 0 < μ₃) (hα : 0 < α) (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    ContinuousAt (sirEndemicLyapunov μ₂ μ₃ γ β α) (sirEndemicEquilibrium μ₂ μ₃ γ β α) := by
  have hIstar : 0 < sirEndemicI μ₂ μ₃ γ β α := sirEndemicI_pos hμ₃ hα hR₀
  have hdiv_ne : (sirEndemicEquilibrium μ₂ μ₃ γ β α).2 / sirEndemicI μ₂ μ₃ γ β α ≠ 0 := by
    rw [sirEndemicEquilibrium_snd]
    exact div_ne_zero hIstar.ne' hIstar.ne'
  have heq : sirEndemicLyapunov μ₂ μ₃ γ β α = fun p : ℝ × ℝ ↦
      (1 / 2) * (p.1 - sirEndemicS μ₂ μ₃ γ β α + p.2 - sirEndemicI μ₂ μ₃ γ β α) ^ 2 +
        (2 * μ₃ + γ) / β * (1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2) *
          (p.2 - sirEndemicI μ₂ μ₃ γ β α -
            sirEndemicI μ₂ μ₃ γ β α * Real.log (p.2 / sirEndemicI μ₂ μ₃ γ β α)) :=
    funext (sirEndemicLyapunov_def μ₂ μ₃ γ β α)
  rw [heq]
  fun_prop (disch := exact hdiv_ne)

private lemma isLyapunovStable_sirEndemicEquilibrium_aux {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    IsLyapunovStable (sirPlanarField μ₂ μ₃ γ β α) (sirEndemicEquilibrium μ₂ μ₃ γ β α) := by
  rw [isLyapunovStable_iff]
  refine ⟨sirPlanarField_sirEndemicEquilibrium hμγ hμ₃ hα hR₀, fun ε hε ↦ ?_⟩
  set xstar := sirEndemicEquilibrium μ₂ μ₃ γ β α
  have hSstar : 0 < sirEndemicS μ₂ μ₃ γ β α := sirEndemicS_pos hα hR₀
  have hIstar : 0 < sirEndemicI μ₂ μ₃ γ β α := sirEndemicI_pos hμ₃ hα hR₀
  obtain ⟨κ, hκ, hlow⟩ := sirEndemicLyapunov_quad_lower hμγ hμ₃ hγ hα hR₀
  let r : ℝ := min (min ε (sirEndemicS μ₂ μ₃ γ β α)) (sirEndemicI μ₂ μ₃ γ β α / 2)
  have hr : 0 < r := lt_min (lt_min hε hSstar) (half_pos hIstar)
  have hcont := continuousAt_sirEndemicLyapunov_equilibrium hμ₃ hα hR₀
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ₁, hδ₁, hVδ⟩ := hcont (κ * (r / 2) ^ 2) (mul_pos hκ (sq_pos_of_pos (half_pos hr)))
  rw [sirEndemicLyapunov_sirEndemicEquilibrium hμ₃ hα hR₀] at hVδ
  let δ : ℝ := min δ₁ (r / 2)
  refine ⟨δ, lt_min hδ₁ (half_pos hr), fun T _ x hx h0 t ht ↦ ?_⟩
  have hr_ε : r ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  suffices hlt : ‖x t - xstar‖ < r / 2 from hlt.trans ((half_lt_self hr).trans_le hr_ε)
  by_contra hnot
  push Not at hnot
  let S : Set ℝ := {s ∈ Icc 0 t | r / 2 ≤ ‖x s - xstar‖}
  have hnorm_cont : ContinuousOn (fun s ↦ ‖x s - xstar‖) (Icc 0 t) :=
    ((hx.continuousOn.mono (Icc_subset_Icc_right ht.2)).sub continuousOn_const).norm
  have hS_closed : IsClosed S :=
    hnorm_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  let tstar := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have h0_lt : ‖x 0 - xstar‖ < r / 2 := h0.trans_le (min_le_right _ _)
  have htstar_pos : 0 < tstar :=
    lt_of_le_of_ne hmem.1.1 (fun h ↦ by linarith [h ▸ hmem.2, h0_lt])
  have hbefore : ∀ s ∈ Ico 0 tstar, ‖x s - xstar‖ < r / 2 := fun s hs ↦ by
    by_contra hge
    push Not at hge
    exact not_le_of_gt hs.2 (csInf_le ⟨0, fun _ hr' ↦ hr'.1.1⟩
      ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hge⟩)
  have htstar_le : ‖x tstar - xstar‖ ≤ r / 2 := by
    have hc : ContinuousWithinAt (fun s ↦ ‖x s - xstar‖) (Ico 0 tstar) tstar :=
      (hnorm_cont tstar hmem.1).mono (fun s hs ↦ ⟨hs.1, hs.2.le.trans hmem.1.2⟩)
    have hne : (𝓝[Ico 0 tstar] tstar).NeBot := by
      rw [nhdsWithin_Ico_eq_nhdsLT htstar_pos]; infer_instance
    exact le_of_tendsto hc (eventually_nhdsWithin_of_forall fun s hs ↦ (hbefore s hs).le)
  have hball : ∀ s ∈ Icc 0 tstar, ‖x s - xstar‖ ≤ r := fun s hs ↦ by
    rcases hs.2.eq_or_lt with rfl | hlt_s
    · exact htstar_le.trans (half_le_self hr.le)
    · exact (hbefore s ⟨hs.1, hlt_s⟩).le.trans (half_le_self hr.le)
  have hs_pos2 : ∀ s ∈ Icc 0 tstar, 0 < (x s).2 := fun s hs ↦ by
    have h2 : |(x s).2 - sirEndemicI μ₂ μ₃ γ β α| ≤ r := by
      have hm : |(x s).2 - xstar.2| ≤ ‖x s - xstar‖ := le_max_right _ _
      rw [sirEndemicEquilibrium_snd] at hm
      exact hm.trans (hball s hs)
    have hrI : r ≤ sirEndemicI μ₂ μ₃ γ β α / 2 := min_le_right _ _
    linarith [(abs_le.mp h2).1]
  have hs_nn1 : ∀ s ∈ Icc 0 tstar, 0 ≤ (x s).1 := fun s hs ↦ by
    have h1 : |(x s).1 - sirEndemicS μ₂ μ₃ γ β α| ≤ r := by
      have hm : |(x s).1 - xstar.1| ≤ ‖x s - xstar‖ := le_max_left _ _
      rw [sirEndemicEquilibrium_fst] at hm
      exact hm.trans (hball s hs)
    have hrS : r ≤ sirEndemicS μ₂ μ₃ γ β α := (min_le_left _ _).trans (min_le_right _ _)
    linarith [(abs_le.mp h1).1]
  let V : ℝ → ℝ := fun s ↦ sirEndemicLyapunov μ₂ μ₃ γ β α (x s)
  let V' : ℝ → ℝ := fun s ↦ sirEndemicLyapunovDeriv μ₂ μ₃ γ β α (x s)
  have hV_cont : ContinuousOn V (Icc 0 tstar) := fun s hs ↦
    (hasDerivWithinAt_sirEndemicLyapunov_comp hμγ hμ₃ hα hR₀
      ((hx.hasDerivWithinAt ⟨hs.1, hs.2.trans (hmem.1.2.trans ht.2)⟩).mono
        (Icc_subset_Icc_right (hmem.1.2.trans ht.2)))
      (hs_pos2 s hs)).continuousWithinAt
  have hV_d : ∀ s ∈ Ico 0 tstar, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    hasDerivWithinAt_sirEndemicLyapunov_comp hμγ hμ₃ hα hR₀
      (hx.hasDerivWithinAt_Ici ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩)
      (hs_pos2 s (Ico_subset_Icc_self hs))
  have hV_le := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0) hV_cont hV_d
    (fun s hs ↦ by
      have hs' := Ico_subset_Icc_self hs
      simpa using sirEndemicLyapunovDeriv_nonpos hμ₃ hγ hα hR₀
        (hs_nn1 s hs') (hs_pos2 s hs').le)
    ⟨htstar_pos.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hV_le
  have hV0_lt : V 0 < κ * (r / 2) ^ 2 := by
    have hd0 : dist (x 0) xstar < δ₁ := by
      rw [dist_eq_norm]; exact h0.trans_le (min_le_left _ _)
    have hv := hVδ hd0
    rw [Real.dist_eq, sub_zero] at hv
    exact (le_abs_self (V 0)).trans_lt hv
  have hVtstar_ge : κ * (r / 2) ^ 2 ≤ V tstar := by
    have hrI : r ≤ sirEndemicI μ₂ μ₃ γ β α / 2 := min_le_right _ _
    have h1 := hlow (x tstar) (htstar_le.trans ((half_le_self hr.le).trans hrI))
    have hsq : (r / 2) ^ 2 ≤ ‖x tstar - xstar‖ ^ 2 :=
      pow_le_pow_left₀ (half_pos hr).le hmem.2 2
    exact (mul_le_mul_of_nonneg_left hsq hκ.le).trans h1
  linarith

/-- Sharp global asymptotic stability of the endemic equilibrium on the infective domain
$D_+ = \{(S, I) \in D \mid I > 0\}$: when $\mu_2 \ge 0$, $\mu_3 > 0$, $\gamma \ge 0$,
$\mu_2 + \gamma > 0$, $\alpha > 0$, and $R_0 > 1$, `Papers.arxiv_2304_12864.sirEndemicEquilibrium`
is globally asymptotically stable in `Papers.arxiv_2304_12864.sirPositiveDomain`. -/
theorem isGloballyAsymptoticallyStableIn_sirPositiveDomain {μ₂ μ₃ γ β α : ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hμγ : 0 < μ₂ + γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    IsGloballyAsymptoticallyStableIn (sirPlanarField μ₂ μ₃ γ β α) sirPositiveDomain
      (sirEndemicEquilibrium μ₂ μ₃ γ β α) := by
  rw [isGloballyAsymptoticallyStableIn_iff]
  exact ⟨sirEndemicEquilibrium_mem_sirPositiveDomain hμ₃ hγ hα hR₀,
    isLyapunovStable_sirEndemicEquilibrium_aux hμγ hμ₃ hγ hα hR₀,
    fun x hx hx0 ↦
      tendsto_sirEndemicEquilibrium_of_mem_sirPositiveDomain hμ₂ hμ₃ hγ hμγ hα hR₀ hx hx0⟩

/-- Global asymptotic stability of the endemic equilibrium on the open biological interior
$\mathrm{int}(D) = \{(S, I) \in \mathbb{R}^2 \mid S > 0,\; I > 0,\; S + I < 1\}$ when $\mu_2 \ge 0$,
$\mu_3 > 0$, $\gamma > 0$, $\alpha > 0$, and $R_0 > 1$. -/
theorem isGloballyAsymptoticallyStableIn_interior_sirBiologicalDomain {μ₂ μ₃ γ β α : ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) (hγ : 0 < γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    IsGloballyAsymptoticallyStableIn (sirPlanarField μ₂ μ₃ γ β α) (interior sirBiologicalDomain)
      (sirEndemicEquilibrium μ₂ μ₃ γ β α) := by
  have hmem_int : sirEndemicEquilibrium μ₂ μ₃ γ β α ∈ interior sirBiologicalDomain := by
    rw [interior_sirBiologicalDomain, sirEndemicEquilibrium_def]
    exact ⟨sirEndemicS_pos hα hR₀, sirEndemicI_pos hμ₃ hα hR₀,
      sirEndemic_sum_lt_one hμ₃ hγ hα hR₀⟩
  have hgas := isGloballyAsymptoticallyStableIn_iff.mp
    (isGloballyAsymptoticallyStableIn_sirPositiveDomain hμ₂ hμ₃ hγ.le
      (add_pos_of_nonneg_of_pos hμ₂ hγ) hα hR₀)
  rw [isGloballyAsymptoticallyStableIn_iff]
  exact ⟨hmem_int, hgas.2.1,
    fun x hx hx0 ↦ hgas.2.2 x hx (interior_sirBiologicalDomain_subset_sirPositiveDomain hx0)⟩

/-! ### Part C. Unconditional Absence of Non-Constant Periodic Orbits in $D$ -/

/-- Unconditional exclusion of non-constant periodic trajectories in the biological simplex $D$:
for $\mu_2 \ge 0$, $\mu_3 > 0$, $\gamma \ge 0$, $\mu_2 + \gamma > 0$, $\beta > 0$, $\alpha > 0$,
and any period $T > 0$, every local forward solution of `Papers.arxiv_2304_12864.sirPlanarField`
starting at $x_0 \in D$ with $x(T) = x_0$ is constant on $[0, T]$, and $x_0$ is either the
disease-free equilibrium $x_{\mathrm{DFE}} = (1, 0)$ or (with $R_0 > 1$) the endemic equilibrium
$x^*$. -/
theorem eq_const_of_periodic_in_sirBiologicalDomain {μ₂ μ₃ γ β α T : ℝ}
    {x₀ : ℝ × ℝ} {x : ℝ → ℝ × ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hμγ : 0 < μ₂ + γ) (hβ : 0 < β) (hα : 0 < α)
    (hT : 0 < T) (hx : IsLocalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ x₀ T x)
    (hx₀ : x₀ ∈ sirBiologicalDomain) (hper : x T = x₀) :
    (x₀ = sirDFE ∨
      (1 < sirBasicReproductionNumber μ₂ γ β ∧ x₀ = sirEndemicEquilibrium μ₂ μ₃ γ β α)) ∧
      ∀ t ∈ Icc 0 T, x t = x₀ := by
  obtain ⟨y, hy, hyD⟩ :=
    exists_globalForwardODESol_sirBiologicalDomain hμ₂ hμ₃.le hγ hβ.le hα hx₀
  have hxy : EqOn x y (Icc 0 T) :=
    eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_sirPlanarField hα) hx (hy.restrict_Icc hT.le)
  have hyT : y T = x₀ := (hxy ⟨hT.le, le_rfl⟩).symm.trans hper
  rcases (mem_sirBiologicalDomain_iff.mp hx₀).2.1.eq_or_lt with hx₀2 | hx₀2
  · -- Case 1: Disease-free boundary `x₀.2 = 0`
    have hx₀_pair : (x₀.1, (0 : ℝ)) = x₀ := Prod.ext rfl hx₀2
    have hz : IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ x₀
        (sirDiseaseFreeTrajectory μ₃ x₀.1) := by
      rw [← hx₀_pair]
      exact isGlobalForwardODESol_sirDiseaseFreeTrajectory μ₂ μ₃ γ β α x₀.1
    have hyz : EqOn y (sirDiseaseFreeTrajectory μ₃ x₀.1) (Ici 0) :=
      eqOn_Ici_of_isGlobalForwardODESol_sirPlanarField hα hy hz
    have hT_eq : sirDiseaseFreeTrajectory μ₃ x₀.1 T = x₀ := (hyz hT.le).symm.trans hyT
    have hfst := congrArg Prod.fst hT_eq
    rw [sirDiseaseFreeTrajectory_def] at hfst
    dsimp only at hfst
    have hexp_lt : Real.exp (-μ₃ * T) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hprod : (x₀.1 - 1) * (1 - Real.exp (-μ₃ * T)) = 0 := by linarith
    have hx₀1 : x₀.1 = 1 := by
      linarith [(mul_eq_zero.mp hprod).resolve_right (by linarith)]
    have hx₀_dfe : x₀ = sirDFE := by
      rw [sirDFE_def]
      exact Prod.ext hx₀1 hx₀2.symm
    refine ⟨Or.inl hx₀_dfe, fun t ht ↦ ?_⟩
    rw [hxy ht, hyz ht.1, sirDiseaseFreeTrajectory_def, hx₀1, hx₀_dfe, sirDFE_def]
    simp
  · -- Infective interior/boundary `0 < x₀.2`
    have hyI : ∀ t ≥ 0, 0 < (y t).2 :=
      pos_snd_of_isGlobalForwardODESol_sirPlanarField hα hy hx₀2
    rcases le_or_gt (sirBasicReproductionNumber μ₂ γ β) 1 with hR₀ | hR₀
    · -- Case 2: `R₀ ≤ 1`, `I'(t) < 0` on `(0, T)`, contradicting Rolle's theorem
      exfalso
      have hβ_le : β ≤ μ₂ + γ := by
        rw [sirBasicReproductionNumber_def] at hR₀
        exact (div_le_one hμγ).mp hR₀
      have hf_cont : ContinuousOn (fun t ↦ (y t).2) (Icc 0 T) :=
        continuous_snd.comp_continuousOn (hy.continuousOn.mono Icc_subset_Ici_self)
      have hf_eq : (y 0).2 = (y T).2 := by rw [hy.apply_zero, hyT]
      obtain ⟨c, hc, hderiv0⟩ := exists_deriv_eq_zero hT hf_cont hf_eq
      have hc_d : HasDerivAt (fun t ↦ (y t).2) (sirPlanarField μ₂ μ₃ γ β α (y c)).2 c :=
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt c (hy.hasDerivAt hc.1)
      have hcD := mem_sirBiologicalDomain_iff.mp (hyD c hc.1.le)
      have hcI : 0 < (y c).2 := hyI c hc.1.le
      have hcS_lt : (y c).1 < 1 := by linarith [hcD.2.2]
      have hden_ge : 1 ≤ 1 + α * (y c).2 ^ 2 :=
        le_add_of_nonneg_right (mul_nonneg hα.le (sq_nonneg _))
      have hden_pos : 0 < 1 + α * (y c).2 ^ 2 := by linarith
      have hfrac_le : β * (y c).1 * (y c).2 / (1 + α * (y c).2 ^ 2) ≤ β * (y c).1 * (y c).2 :=
        div_le_self (mul_nonneg (mul_nonneg hβ.le hcD.1) hcI.le) hden_ge
      have hmul_lt : β * (y c).1 * (y c).2 < (μ₂ + γ) * (y c).2 := by
        calc β * (y c).1 * (y c).2 < β * 1 * (y c).2 :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hcS_lt hβ) hcI
          _ ≤ (μ₂ + γ) * (y c).2 := by nlinarith
      have hneg : (sirPlanarField μ₂ μ₃ γ β α (y c)).2 < 0 := by
        rw [sirPlanarField_snd]; linarith
      linarith [hc_d.deriv]
    · -- Case 3: `1 < R₀`, `V ∘ y` is antitone with `V(y T) = V(y 0)`, forcing `V'(x₀) = 0`
      let g : ℝ → ℝ := fun t ↦ sirEndemicLyapunov μ₂ μ₃ γ β α (y t)
      let g' : ℝ → ℝ := fun t ↦ sirEndemicLyapunovDeriv μ₂ μ₃ γ β α (y t)
      have hg_d0 : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt g (g' t) (Ici 0) t := fun t ht ↦
        hasDerivWithinAt_sirEndemicLyapunov_comp hμγ hμ₃ hα hR₀ (hy.hasDerivWithinAt ht)
          (hyI t ht)
      have hg_cont : ContinuousOn g (Ici 0) := fun t ht ↦ (hg_d0 t ht).continuousWithinAt
      have hg_deriv : ∀ t ≥ (0 : ℝ), HasDerivWithinAt g (g' t) (Ici t) t := fun t ht ↦
        (hg_d0 t ht).mono (Ici_subset_Ici.mpr ht)
      have hg'_nonpos : ∀ t ≥ (0 : ℝ), g' t ≤ 0 := fun t ht ↦
        sirEndemicLyapunovDeriv_nonpos hμ₃ hγ hα hR₀
          (mem_sirBiologicalDomain_iff.mp (hyD t ht)).1
          (mem_sirBiologicalDomain_iff.mp (hyD t ht)).2.1
      have hanti : AntitoneOn g (Ici 0) := fun a ha _ _ hab ↦ by
        simpa using le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
          (hg_cont.mono (fun _ hs ↦ ha.trans hs)) (fun s hs ↦ hg_deriv s (ha.trans hs))
          (fun s hs ↦ by simpa using hg'_nonpos s (ha.trans hs)) hab
      have hx₀_eq : x₀ = sirEndemicEquilibrium μ₂ μ₃ γ β α := by
        by_contra hne
        have hx₀D := mem_sirBiologicalDomain_iff.mp hx₀
        have hg'0_ne : g' 0 ≠ 0 := by
          dsimp [g']
          rw [hy.apply_zero]
          exact mt (sirEndemicLyapunovDeriv_eq_zero_iff hμ₃ hγ hα hR₀ hx₀D.1 hx₀D.2.1).mp hne
        have hg'0_neg : g' 0 < 0 := lt_of_le_of_ne (hg'_nonpos 0 le_rfl) hg'0_ne
        have hslope : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 (g' 0)) :=
          (hasDerivWithinAt_iff_tendsto_slope.mp (hg_deriv 0 le_rfl)).mono_left
            (nhdsWithin_mono 0 fun _ (hs : 0 < _) ↦ ⟨hs.le, hs.ne'⟩)
        obtain ⟨t₁, ht₁_neg, ht₁_mem⟩ :=
          ((hslope.eventually (Iio_mem_nhds hg'0_neg)).and (Ioo_mem_nhdsGT hT)).exists
        have hdiv_neg : (g t₁ - g 0) / t₁ < 0 := by
          simpa [slope_def_field] using ht₁_neg
        have hgt₁ : g t₁ < g 0 := by
          have := (div_neg_iff.mp hdiv_neg).resolve_left (fun h ↦ by linarith [ht₁_mem.1, h.2])
          linarith [this.1]
        have hgT_le : g T ≤ g t₁ := hanti ht₁_mem.1.le hT.le ht₁_mem.2.le
        have hgT_eq : g T = g 0 := by
          dsimp [g]; rw [hyT, hy.apply_zero]
        linarith
      have hconst_sol : IsLocalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ x₀ T
          (fun _ ↦ x₀) := by
        refine ⟨hT.le, rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
        rw [hx₀_eq, sirPlanarField_sirEndemicEquilibrium hμγ hμ₃ hα hR₀]
        exact hasDerivWithinAt_const t (Icc 0 T) (sirEndemicEquilibrium μ₂ μ₃ γ β α)
      refine ⟨Or.inr ⟨hR₀, hx₀_eq⟩, fun t ht ↦ ?_⟩
      exact eqOn_Icc_of_locallyLipschitzOn (locallyLipschitzOn_sirPlanarField hα) hx hconst_sol ht

end Papers.arxiv_2304_12864

end
