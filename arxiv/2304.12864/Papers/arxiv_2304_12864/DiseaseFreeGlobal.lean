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

public import Papers.arxiv_2304_12864.DiseaseFreeLocal
public import Papers.arxiv_2304_12864.SimplexWellPosedness

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Global Asymptotic Stability of the Disease-Free Equilibrium (`arXiv:2304.12864v1`)

Global stability analysis of the disease-free equilibrium $x_{\mathrm{DFE}} = (1, 0)$ in the
compact biological simplex $D = \{(S, I) \in \mathbb{R}_+^2 \mid S + I \le 1\}$ for the
normalized planar SIR system with non-monotone incidence rate
$g(I) S = \frac{\beta S I}{1 + \alpha I^2}$ and differential mortality rates $\mu_2, \mu_3$ from
Section 4 of Y. Mohamed, A. Ahmedou, and M. S. B. Elemine Vall, *Stability analysis of SIR and
SIRS models with non monotone incidence function and various mortality rates*, `arXiv:2304.12864v1`
(`Stability_Analysis_2023.tex`):

1. **Linear Lyapunov function and dissipation bounds**: using $V(S, I) = I$
   (`Papers.arxiv_2304_12864.sirDFELyapunov`), we establish nonnegativity on $D$, the orbital
   derivative inequalities $I' \le (\mu_2 + \gamma)(R_0 S - 1) I \le (\mu_2 + \gamma)(R_0 - 1) I$,
   nonpositivity for $R_0 \le 1$, and exact characterization $\{p \in D \mid I' = 0\} = \{I = 0\}$.
2. **Invariant-set reduction to $x_{\mathrm{DFE}}$**: any global two-sided integral curve or
   two-sided invariant subset contained in the zero-dissipation locus $\{p \in D \mid I' = 0\}$
   collapses to $\{x_{\mathrm{DFE}}\}$ via backward-time exponential blowup off $S = 1$.
3. **Global asymptotic stability in $D$ for $R_0 < 1$ and critical attractivity at $R_0 = 1$**:
   exponential decay of $I(t)$ and damped linear forcing for $S(t) - 1$ yield global asymptotic
   stability of $x_{\mathrm{DFE}}$ in $D$ for $R_0 < 1$, while a composite quadratic-linear
   Lyapunov-Barbalat argument yields forward attractivity in $D$ at the critical threshold
   $R_0 = 1$.

## Main declarations

* **Lyapunov function and dissipation bounds**: `Papers.arxiv_2304_12864.sirDFELyapunov`,
  `Papers.arxiv_2304_12864.sirDFELyapunov_nonneg_of_mem_sirBiologicalDomain`,
  `Papers.arxiv_2304_12864.sirDFELyapunovDeriv_le`,
  `Papers.arxiv_2304_12864.sirDFELyapunovDeriv_le_mul_sub_one`,
  `Papers.arxiv_2304_12864.sirDFELyapunovDeriv_nonpos`,
  `Papers.arxiv_2304_12864.sirDFELyapunovDeriv_eq_zero_iff_snd_eq_zero`,
  `Papers.arxiv_2304_12864.snd_eq_zero_of_mem_sirBiologicalDomain_of_snd_field_eq_zero`.
* **Zero-dissipation invariant-set reduction**:
  `Papers.arxiv_2304_12864.eq_sirDFE_of_isIntegralCurve_mem_zero_dissipation`,
  `Papers.arxiv_2304_12864.eq_sirDFE_of_mem_twoSidedInvariant_zero_dissipation`,
  `Papers.arxiv_2304_12864.eq_singleton_sirDFE_iff_twoSidedInvariant_zero_dissipation`.
* **Global stability in $D$ and critical attractivity**:
  `Papers.arxiv_2304_12864.isGloballyAsymptoticallyStableIn_sirDFE`,
  `Papers.arxiv_2304_12864.tendsto_sirDFE_of_mem_sirBiologicalDomain_of_eq_one`.

## Source correspondence

* Source file: `Stability_Analysis_2023.tex` (`arXiv:2304.12864v1`).
* Section 4 (lines 223–240): Lyapunov function $V(S, I) = I$, derivative inequality
  $V'(S, I) \le (\mu_2 + \gamma)(R_0 S - 1) I \le 0$, zero-dissipation invariant-set reduction to
  $x_{\mathrm{DFE}}$, and global asymptotic stability of $x_{\mathrm{DFE}}$ in $D$ for $R_0 < 1$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_12864

open Filter Metric ODE Set Topology

/-! ### Global Asymptotic Stability of $x_{\mathrm{DFE}}$ in $D$ -/

/-- Linear Lyapunov function $V(S, I) = I$ for global stability of the disease-free equilibrium on
the biological simplex $D$. -/
def sirDFELyapunov (p : ℝ × ℝ) : ℝ := p.2

theorem sirDFELyapunov_def (p : ℝ × ℝ) : sirDFELyapunov p = p.2 := by rfl

@[simp, grind =] theorem sirDFELyapunov_sirDFE : sirDFELyapunov sirDFE = 0 := by
  rw [sirDFELyapunov_def, sirDFE_snd]

/-- Nonnegativity of `Papers.arxiv_2304_12864.sirDFELyapunov` on
`Papers.arxiv_2304_12864.sirBiologicalDomain`. -/
theorem sirDFELyapunov_nonneg_of_mem_sirBiologicalDomain {p : ℝ × ℝ}
    (hp : p ∈ sirBiologicalDomain) : 0 ≤ sirDFELyapunov p := by
  rw [sirDFELyapunov_def]
  exact (mem_sirBiologicalDomain_iff.mp hp).2.1

/-- Orbital derivative bound for $V(S, I) = I$ on
`Papers.arxiv_2304_12864.sirBiologicalDomain` when $\mu_2 + \gamma > 0$, $\beta \ge 0$, and
$\alpha > 0$: $I' \le (\mu_2 + \gamma)(R_0 S - 1) I$. -/
theorem sirDFELyapunovDeriv_le {μ₂ μ₃ γ β α : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ sirBiologicalDomain) (hμγ : 0 < μ₂ + γ) (hβ : 0 ≤ β) (hα : 0 < α) :
    (sirPlanarField μ₂ μ₃ γ β α p).2 ≤
      (μ₂ + γ) * (sirBasicReproductionNumber μ₂ γ β * p.1 - 1) * p.2 := by
  obtain ⟨hp1, hp2, _⟩ := mem_sirBiologicalDomain_iff.mp hp
  have hden : 1 ≤ 1 + α * p.2 ^ 2 := le_add_of_nonneg_right (mul_nonneg hα.le (sq_nonneg p.2))
  have hfrac : β * p.1 * p.2 / (1 + α * p.2 ^ 2) ≤ β * p.1 * p.2 :=
    div_le_self (by positivity) hden
  have hR₀ : (μ₂ + γ) * (sirBasicReproductionNumber μ₂ γ β * p.1 - 1) * p.2 =
      β * p.1 * p.2 - (μ₂ + γ) * p.2 := by
    rw [sirBasicReproductionNumber_def]
    field_simp [hμγ.ne']
  rw [sirPlanarField_snd, hR₀]
  linarith

/-- Uniform linear dissipation bound $I' \le (\mu_2 + \gamma)(R_0 - 1) I$ across
`Papers.arxiv_2304_12864.sirBiologicalDomain` when $\mu_2 + \gamma > 0$, $\beta \ge 0$, and
$\alpha > 0$. -/
theorem sirDFELyapunovDeriv_le_mul_sub_one {μ₂ μ₃ γ β α : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ sirBiologicalDomain) (hμγ : 0 < μ₂ + γ) (hβ : 0 ≤ β) (hα : 0 < α) :
    (sirPlanarField μ₂ μ₃ γ β α p).2 ≤
      (μ₂ + γ) * (sirBasicReproductionNumber μ₂ γ β - 1) * p.2 := by
  have h1 := sirDFELyapunovDeriv_le (μ₃ := μ₃) hp hμγ hβ hα
  obtain ⟨_, hp2, hsum⟩ := mem_sirBiologicalDomain_iff.mp hp
  have hp1_le : p.1 ≤ 1 := by linarith
  have hR₀_nn : 0 ≤ sirBasicReproductionNumber μ₂ γ β := by
    rw [sirBasicReproductionNumber_def]
    exact div_nonneg hβ hμγ.le
  have hmul : sirBasicReproductionNumber μ₂ γ β * p.1 ≤ sirBasicReproductionNumber μ₂ γ β :=
    mul_le_of_le_one_right hR₀_nn hp1_le
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hmul 1) hμγ.le) hp2)

/-- Nonpositivity of the orbital derivative of $V(S, I) = I$ on
`Papers.arxiv_2304_12864.sirBiologicalDomain` whenever $\mu_2 + \gamma > 0$, $\beta \ge 0$,
$\alpha > 0$, and $R_0 \le 1$. -/
theorem sirDFELyapunovDeriv_nonpos {μ₂ μ₃ γ β α : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ sirBiologicalDomain) (hμγ : 0 < μ₂ + γ) (hβ : 0 ≤ β) (hα : 0 < α)
    (hR₀ : sirBasicReproductionNumber μ₂ γ β ≤ 1) :
    (sirPlanarField μ₂ μ₃ γ β α p).2 ≤ 0 := by
  have h1 := sirDFELyapunovDeriv_le_mul_sub_one (μ₃ := μ₃) hp hμγ hβ hα
  obtain ⟨_, hp2, _⟩ := mem_sirBiologicalDomain_iff.mp hp
  have hle : (μ₂ + γ) * (sirBasicReproductionNumber μ₂ γ β - 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hμγ.le (sub_nonpos.mpr hR₀)
  exact h1.trans (mul_nonpos_of_nonpos_of_nonneg hle hp2)

/-- On `Papers.arxiv_2304_12864.sirBiologicalDomain` with $\mu_2 + \gamma > 0$, $\beta \ge 0$,
$\alpha > 0$, and $R_0 \le 1$, the orbital derivative $V'(S, I) = I'$ vanishes if and only if
$I = 0$. -/
theorem sirDFELyapunovDeriv_eq_zero_iff_snd_eq_zero {μ₂ μ₃ γ β α : ℝ} {p : ℝ × ℝ}
    (hp : p ∈ sirBiologicalDomain) (hμγ : 0 < μ₂ + γ) (hβ : 0 ≤ β) (hα : 0 < α)
    (hR₀ : sirBasicReproductionNumber μ₂ γ β ≤ 1) :
    (sirPlanarField μ₂ μ₃ γ β α p).2 = 0 ↔ p.2 = 0 := by
  constructor
  · intro h0
    obtain ⟨hp1, hp2, hsum⟩ := mem_sirBiologicalDomain_iff.mp hp
    by_contra hne
    have hp2_pos : 0 < p.2 := lt_of_le_of_ne hp2 (Ne.symm hne)
    have hp1_lt : p.1 < 1 := by linarith
    have hβ_le : β ≤ μ₂ + γ := (div_le_one hμγ).mp (by rwa [← sirBasicReproductionNumber_def])
    have hβS_lt : β * p.1 < μ₂ + γ := by
      rcases hβ.eq_or_lt with rfl | hβ_pos
      · simpa using hμγ
      · exact (mul_lt_of_lt_one_right hβ_pos hp1_lt).trans_le hβ_le
    have hden_gt : 1 < 1 + α * p.2 ^ 2 := lt_add_of_pos_right 1 (by positivity)
    have hden_pos : 0 < 1 + α * p.2 ^ 2 := zero_lt_one.trans hden_gt
    have hfrac_lt : β * p.1 / (1 + α * p.2 ^ 2) < μ₂ + γ := by
      rw [div_lt_iff₀ hden_pos]
      nlinarith
    have hneg : (sirPlanarField μ₂ μ₃ γ β α p).2 < 0 := by
      rw [sirPlanarField_snd]
      have hfac : β * p.1 * p.2 / (1 + α * p.2 ^ 2) - (μ₂ + γ) * p.2 =
          (β * p.1 / (1 + α * p.2 ^ 2) - (μ₂ + γ)) * p.2 := by ring
      rw [hfac]
      exact mul_neg_of_neg_of_pos (sub_neg.mpr hfrac_lt) hp2_pos
    linarith
  · intro hp2
    rw [sirPlanarField_snd, hp2]
    ring

/-- When $R_0 < 1$ (with $\mu_2 + \gamma > 0$, $\beta \ge 0$, and $\alpha > 0$), any point
$p \in D$ with vanishing second vector-field component satisfies $p.2 = 0$. -/
theorem snd_eq_zero_of_mem_sirBiologicalDomain_of_snd_field_eq_zero {μ₂ μ₃ γ β α : ℝ}
    {p : ℝ × ℝ} (hp : p ∈ sirBiologicalDomain) (hμγ : 0 < μ₂ + γ) (hβ : 0 ≤ β) (hα : 0 < α)
    (hR₀ : sirBasicReproductionNumber μ₂ γ β < 1)
    (hf2 : (sirPlanarField μ₂ μ₃ γ β α p).2 = 0) :
    p.2 = 0 :=
  (sirDFELyapunovDeriv_eq_zero_iff_snd_eq_zero hp hμγ hβ hα hR₀.le).mp hf2

private lemma isGlobalForwardODESol_neg_sirDiseaseFreeTrajectory
    (μ₂ μ₃ γ β α S₀ : ℝ) :
    IsGlobalForwardODESol (-sirPlanarField μ₂ μ₃ γ β α) univ (S₀, 0)
      (fun t ↦ (1 + (S₀ - 1) * Real.exp (μ₃ * t), 0)) := by
  refine ⟨by simp, fun _ _ ↦ mem_univ _, fun t _ ↦ ?_⟩
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (μ₃ * s)) (μ₃ * Real.exp (μ₃ * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul μ₃).exp
  have h1 := (hexp.const_mul (S₀ - 1)).const_add 1
  refine ((h1.prodMk (hasDerivAt_const t (0 : ℝ))).congr_deriv ?_).hasDerivWithinAt
  simp only [Pi.neg_apply, sirPlanarField_def, Prod.neg_mk, Prod.mk.injEq]
  exact ⟨by ring, by ring⟩

private lemma eq_one_of_backward_diseaseFree_mem_sirBiologicalDomain {μ₃ S₀ : ℝ}
    (hμ₃ : 0 < μ₃)
    (hmem : ∀ s ≥ 0, (1 + (S₀ - 1) * Real.exp (μ₃ * s), (0 : ℝ)) ∈ sirBiologicalDomain) :
    S₀ = 1 := by
  have h0 : S₀ ≤ 1 := by
    have hm0 := (mem_sirBiologicalDomain_iff.mp (hmem 0 le_rfl)).2.2
    simp only [mul_zero, Real.exp_zero, mul_one, add_zero] at hm0
    linarith
  by_contra hne
  have hlt : S₀ < 1 := lt_of_le_of_ne h0 hne
  let d : ℝ := 1 - S₀
  have hd : 0 < d := sub_pos.mpr hlt
  let s : ℝ := (1 / d + 1) / μ₃
  have hs : 0 ≤ s := by positivity
  have hms := (mem_sirBiologicalDomain_iff.mp (hmem s hs)).1
  have hexp : 1 + (1 / d + 1) ≤ Real.exp (μ₃ * s) := by
    have hμs : μ₃ * s = 1 / d + 1 := by dsimp [s]; field_simp [hμ₃.ne']
    rw [hμs]
    linarith [Real.add_one_le_exp (1 / d + 1)]
  have hprod : 2 * d + 1 ≤ d * Real.exp (μ₃ * s) := by
    have h1 := mul_le_mul_of_nonneg_left hexp hd.le
    have h2 : d * (1 + (1 / d + 1)) = 2 * d + 1 := by field_simp [hd.ne']; ring
    linarith
  dsimp [d] at hprod
  linarith

private lemma locallyLipschitzOn_neg_sirPlanarField {μ₂ μ₃ γ β α : ℝ} (hα : 0 < α) :
    LocallyLipschitzOn univ (-sirPlanarField μ₂ μ₃ γ β α) := fun p _ ↦
  let ⟨K, U, hU, hK⟩ :=
    (((contDiff_sirPlanarField (μ₂ := μ₂) (μ₃ := μ₃) (γ := γ) (β := β) hα).neg.of_le
      le_top : ContDiff ℝ 1 _).contDiffAt (x := p)).exists_lipschitzOnWith
  ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

/-- Any global two-sided integral curve of `Papers.arxiv_2304_12864.sirPlanarField` remaining in
the zero-dissipation subset $\{p \in D \mid I' = 0\}$ for all $t \in \mathbb{R}$ (with $\mu_3 > 0$,
$\mu_2 + \gamma > 0$, $\beta \ge 0$, $\alpha > 0$, and $R_0 \le 1$) is identically equal to
$x_{\mathrm{DFE}} = (1, 0)$. -/
theorem eq_sirDFE_of_isIntegralCurve_mem_zero_dissipation {μ₂ μ₃ γ β α : ℝ} {γc : ℝ → ℝ × ℝ}
    (hμ₃ : 0 < μ₃) (hμγ : 0 < μ₂ + γ) (hβ : 0 ≤ β) (hα : 0 < α)
    (hR₀ : sirBasicReproductionNumber μ₂ γ β ≤ 1)
    (hγ : IsIntegralCurve γc (fun _ ↦ sirPlanarField μ₂ μ₃ γ β α))
    (hmem : ∀ t : ℝ, γc t ∈ {p ∈ sirBiologicalDomain | (sirPlanarField μ₂ μ₃ γ β α p).2 = 0}) :
    ∀ t : ℝ, γc t = sirDFE := fun t ↦ by
  have hp2 : ∀ r : ℝ, (γc r).2 = 0 := fun r ↦
    (sirDFELyapunovDeriv_eq_zero_iff_snd_eq_zero (hmem r).1 hμγ hβ hα hR₀).mp (hmem r).2
  let x_back : ℝ → ℝ × ℝ := fun s ↦ γc (t - s)
  have hx_back_sol :
      IsGlobalForwardODESol (-sirPlanarField μ₂ μ₃ γ β α) univ ((γc t).1, 0) x_back := by
    refine ⟨by dsimp [x_back]; rw [sub_zero]; ext <;> [rfl; exact hp2 t],
      fun _ _ ↦ mem_univ _, fun s _ ↦ ?_⟩
    have hd := (hγ (t - s)).scomp s ((hasDerivAt_const s t).fun_sub (hasDerivAt_id' s))
    exact (hd.congr_deriv (by simp [x_back])).hasDerivWithinAt
  have heq := eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_neg_sirPlanarField hα) hx_back_sol
    (isGlobalForwardODESol_neg_sirDiseaseFreeTrajectory μ₂ μ₃ γ β α (γc t).1)
  have hp1 : (γc t).1 = 1 :=
    eq_one_of_backward_diseaseFree_mem_sirBiologicalDomain hμ₃ fun s hs ↦ by
      have hs_eq : γc (t - s) = (1 + ((γc t).1 - 1) * Real.exp (μ₃ * s), 0) := heq hs
      rw [← hs_eq]
      exact (hmem (t - s)).1
  ext
  · rw [sirDFE_fst]; exact hp1
  · rw [sirDFE_snd]; exact hp2 t

/-- Any subset $M \subseteq \{p \in D \mid I' = 0\}$ that is negatively invariant under
`Papers.arxiv_2304_12864.sirPlanarField` (with $\mu_3 > 0$, $\mu_2 + \gamma > 0$, $\beta \ge 0$,
$\alpha > 0$, and $R_0 \le 1$) contains at most the disease-free equilibrium
$x_{\mathrm{DFE}}$. -/
theorem eq_sirDFE_of_mem_twoSidedInvariant_zero_dissipation {μ₂ μ₃ γ β α : ℝ}
    {M : Set (ℝ × ℝ)}
    (hμ₃ : 0 < μ₃) (hμγ : 0 < μ₂ + γ) (hβ : 0 ≤ β) (hα : 0 < α)
    (hR₀ : sirBasicReproductionNumber μ₂ γ β ≤ 1)
    (hM : M ⊆ {p ∈ sirBiologicalDomain | (sirPlanarField μ₂ μ₃ γ β α p).2 = 0})
    (hneg : IsPositivelyInvariant (-sirPlanarField μ₂ μ₃ γ β α) M)
    {p : ℝ × ℝ} (hp : p ∈ M) :
    p = sirDFE := by
  have hp_zero := hM hp
  have hp2 : p.2 = 0 :=
    (sirDFELyapunovDeriv_eq_zero_iff_snd_eq_zero hp_zero.1 hμγ hβ hα hR₀).mp hp_zero.2
  have hp_eq : p = (p.1, 0) := by ext <;> [rfl; exact hp2]
  let y : ℝ → ℝ × ℝ := fun t ↦ (1 + (p.1 - 1) * Real.exp (μ₃ * t), 0)
  have htraj : IsGlobalForwardODESol (-sirPlanarField μ₂ μ₃ γ β α) univ (p.1, 0) y :=
    isGlobalForwardODESol_neg_sirDiseaseFreeTrajectory μ₂ μ₃ γ β α p.1
  have hp1 : p.1 = 1 :=
    eq_one_of_backward_diseaseFree_mem_sirBiologicalDomain hμ₃ fun s hs ↦
      (hM ((isPositivelyInvariant_iff.mp hneg) y (by rwa [htraj.apply_zero])
        (by rw [htraj.apply_zero, ← hp_eq]; exact hp) s hs)).1
  ext
  · rw [sirDFE_fst]; exact hp1
  · rw [sirDFE_snd]; exact hp2

/-- Invariant-set reduction in $\{p \in D \mid I' = 0\}$: for $\mu_3 > 0$, $\mu_2 + \gamma > 0$,
$\beta \ge 0$, $\alpha > 0$, and $R_0 \le 1$, a nonempty subset $M$ of the zero-dissipation set
$\{p \in D \mid I' = 0\}$ is two-sided invariant under `Papers.arxiv_2304_12864.sirPlanarField`
if and only if $M = \{x_{\mathrm{DFE}}\}$. -/
theorem eq_singleton_sirDFE_iff_twoSidedInvariant_zero_dissipation {μ₂ μ₃ γ β α : ℝ}
    {M : Set (ℝ × ℝ)}
    (hμ₃ : 0 < μ₃) (hμγ : 0 < μ₂ + γ) (hβ : 0 ≤ β) (hα : 0 < α)
    (hR₀ : sirBasicReproductionNumber μ₂ γ β ≤ 1) :
    (M.Nonempty ∧
      M ⊆ {p ∈ sirBiologicalDomain | (sirPlanarField μ₂ μ₃ γ β α p).2 = 0} ∧
      IsPositivelyInvariant (sirPlanarField μ₂ μ₃ γ β α) M ∧
      IsPositivelyInvariant (-sirPlanarField μ₂ μ₃ γ β α) M) ↔
      M = {sirDFE} := by
  constructor
  · rintro ⟨⟨p₀, hp₀⟩, hM, _, hneg⟩
    refine Subset.antisymm (fun p hp ↦ ?_) ?_
    · rw [mem_singleton_iff]
      exact eq_sirDFE_of_mem_twoSidedInvariant_zero_dissipation hμ₃ hμγ hβ hα hR₀ hM hneg hp
    · rw [singleton_subset_iff]
      have hp₀_eq :=
        eq_sirDFE_of_mem_twoSidedInvariant_zero_dissipation hμ₃ hμγ hβ hα hR₀ hM hneg hp₀
      rwa [← hp₀_eq]
  · rintro rfl
    have hconst_pos :
        IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ sirDFE (fun _ ↦ sirDFE) :=
      ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ by
        rw [sirPlanarField_sirDFE]
        exact hasDerivWithinAt_const t (Ici 0) sirDFE⟩
    have hconst_neg :
        IsGlobalForwardODESol (-sirPlanarField μ₂ μ₃ γ β α) univ sirDFE (fun _ ↦ sirDFE) :=
      ⟨rfl, fun _ _ ↦ mem_univ _, fun t _ ↦ by
        rw [Pi.neg_apply, sirPlanarField_sirDFE, neg_zero]
        exact hasDerivWithinAt_const t (Ici 0) sirDFE⟩
    refine ⟨singleton_nonempty sirDFE,
      singleton_subset_iff.mpr ⟨sirDFE_mem_sirBiologicalDomain, by simp⟩,
      isPositivelyInvariant_iff.mpr fun x hx hx0 t ht ↦ ?_,
      isPositivelyInvariant_iff.mpr fun x hx hx0 t ht ↦ ?_⟩
    · rw [mem_singleton_iff] at hx0 ⊢
      exact eqOn_Ici_of_isGlobalForwardODESol_sirPlanarField hα (by rwa [← hx0]) hconst_pos ht
    · rw [mem_singleton_iff] at hx0 ⊢
      exact eqOn_Ici_of_locallyLipschitzOn (locallyLipschitzOn_neg_sirPlanarField hα)
        (by rwa [← hx0]) hconst_neg ht

/-- Exponentially damped scalar forcing helper: if $u' = -\mu u + h(t)$ on $[0, \infty)$ with
$\mu > 0$ and $h(t) \to 0$ as $t \to +\infty$, then $u(t) \to 0$ as $t \to +\infty$. -/
private lemma tendsto_zero_of_hasDerivWithinAt_neg_mul_add_tendsto_zero {u h : ℝ → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hu_cont : ContinuousOn u (Ici 0))
    (hu_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u (-μ * u s + h s) (Ici s) s)
    (hh_lim : Tendsto h atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hh_lim (μ * ε / 2) (by positivity)
  let T : ℝ := max T₀ 0
  have hT_nonneg : 0 ≤ T := le_max_right _ _
  have hh_bd : ∀ s ∈ Ici T, |h s| ≤ μ * ε / 2 := fun s hs ↦ by
    have hlt := hT₀ s ((le_max_left T₀ 0).trans hs)
    rw [Real.dist_eq, sub_zero] at hlt
    exact hlt.le
  have hcoef : (μ * ε / 2) / μ = ε / 2 := by field_simp [hμ.ne']
  have habs_le : ∀ t ≥ T, |u t| ≤ |u T| * Real.exp (-μ * (t - T)) + ε / 2 := fun t ht ↦ by
    have hexp_nn : 0 ≤ Real.exp (-μ * (t - T)) := (Real.exp_pos _).le
    have h1_sub : 1 - Real.exp (-μ * (t - T)) ≤ 1 := by linarith
    have hup := le_affine_exp_of_hasDerivWithinAt_le (c := μ * ε / 2) hμ
      (hu_cont.mono (Ici_subset_Ici.mpr hT_nonneg))
      (fun s hs ↦ hu_deriv s (hT_nonneg.trans hs))
      (fun s hs ↦ by linarith [(abs_le.mp (hh_bd s hs)).2]) ht
    have hlow := le_affine_exp_of_hasDerivWithinAt_le (V := fun s ↦ -u s)
      (V' := fun s ↦ -(-μ * u s + h s)) (c := μ * ε / 2) hμ
      ((hu_cont.mono (Ici_subset_Ici.mpr hT_nonneg)).neg)
      (fun s hs ↦ (hu_deriv s (hT_nonneg.trans hs)).fun_neg)
      (fun s hs ↦ by linarith [(abs_le.mp (hh_bd s hs)).1]) ht
    rw [hcoef] at hup hlow
    have huT_up : u T * Real.exp (-μ * (t - T)) ≤ |u T| * Real.exp (-μ * (t - T)) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hexp_nn
    have huT_low : (-u T) * Real.exp (-μ * (t - T)) ≤ |u T| * Real.exp (-μ * (t - T)) :=
      mul_le_mul_of_nonneg_right (neg_le_abs _) hexp_nn
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hexp_lim : Tendsto (fun t : ℝ ↦ |u T| * Real.exp (-μ * (t - T))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ μ * (t - T)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (-T) tendsto_id).const_mul_atTop hμ
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-μ * (t - T))) atTop (𝓝 0) := by
      simpa only [Function.comp_def, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
    simpa only [mul_zero] using tendsto_const_nhds.mul hexp0
  obtain ⟨T₁, hT₁⟩ := Metric.tendsto_atTop.mp hexp_lim (ε / 2) (half_pos hε)
  refine ⟨max T T₁, fun t ht ↦ ?_⟩
  have htT : T ≤ t := (le_max_left _ _).trans ht
  have hlt1 := hT₁ t ((le_max_right _ _).trans ht)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt1
  rw [Real.dist_eq, sub_zero]
  linarith [habs_le t htT]

/-- Global asymptotic stability of the disease-free equilibrium $x_{\mathrm{DFE}} = (1, 0)$ in the
biological simplex $D$: when $\mu_2 \ge 0$, $\mu_3 > 0$, $\gamma \ge 0$, $\mu_2 + \gamma > 0$,
$\beta \ge 0$, $\alpha > 0$, and $R_0 < 1$, $x_{\mathrm{DFE}}$ is Lyapunov stable and attracts
every global forward solution of `Papers.arxiv_2304_12864.sirPlanarField` starting in $D$. -/
theorem isGloballyAsymptoticallyStableIn_sirDFE {μ₂ μ₃ γ β α : ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hμγ : 0 < μ₂ + γ)
    (hβ : 0 ≤ β) (hα : 0 < α) (hR₀ : sirBasicReproductionNumber μ₂ γ β < 1) :
    IsGloballyAsymptoticallyStableIn (sirPlanarField μ₂ μ₃ γ β α) sirBiologicalDomain sirDFE := by
  rw [isGloballyAsymptoticallyStableIn_iff]
  refine ⟨sirDFE_mem_sirBiologicalDomain,
    (isLocallyAsymptoticallyStable_sirDFE_of_lt_one hμγ hμ₃ hα hR₀).isLyapunovStable,
    fun x hx hx0 ↦ ?_⟩
  have hxD : ∀ t ≥ 0, x t ∈ sirBiologicalDomain :=
    isPositivelyInvariant_sirBiologicalDomain hμ₂ hμ₃.le hγ hβ hα x hx hx0
  let rate : ℝ := (μ₂ + γ) * (1 - sirBasicReproductionNumber μ₂ γ β)
  have hrate : 0 < rate := mul_pos hμγ (sub_pos.mpr hR₀)
  have hI_cont : ContinuousOn (fun t ↦ (x t).2) (Ici 0) :=
    continuous_snd.comp_continuousOn hx.continuousOn
  have hI_deriv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun t ↦ (x t).2) ((sirPlanarField μ₂ μ₃ γ β α (x s)).2) (Ici s) s :=
    fun s hs ↦ (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hx.hasDerivWithinAt_Ici hs)
  have hI_le : ∀ t ≥ 0, (x t).2 ≤ (x 0).2 * Real.exp (-rate * t) := fun t ht ↦ by
    have hgr := le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := rate) hI_cont hI_deriv
      (fun s hs ↦ by
        have h1 := sirDFELyapunovDeriv_le_mul_sub_one (μ₃ := μ₃) (hxD s hs) hμγ hβ hα
        exact h1.trans_eq (by simp only [rate]; ring)) ht
    rwa [sub_zero] at hgr
  have hI_lim : Tendsto (fun t ↦ (x t).2) atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun t : ℝ ↦ (x 0).2 * Real.exp (-rate * t)) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-rate * t)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, id_eq, neg_mul] using
          Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hrate)
      simpa only [mul_zero] using tendsto_const_nhds.mul hexp0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (mem_sirBiologicalDomain_iff.mp (hxD t ht)).2.1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hI_le t ht
  let u : ℝ → ℝ := fun t ↦ (x t).1 - 1
  let h : ℝ → ℝ := fun t ↦
    (μ₂ - μ₃) * (x t).2 - β * (x t).1 * (x t).2 / (1 + α * (x t).2 ^ 2)
  have hu_cont : ContinuousOn u (Ici 0) :=
    (continuous_fst.comp_continuousOn hx.continuousOn).sub continuousOn_const
  have hu_deriv : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt u (-μ₃ * u s + h s) (Ici s) s := fun s hs ↦ by
    have hd1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s
      (hx.hasDerivWithinAt_Ici hs)
    refine (hd1.sub_const 1).congr_deriv ?_
    simp only [ContinuousLinearMap.coe_fst', sirPlanarField_fst, u, h]
    ring
  have hh_lim : Tendsto h atTop (𝓝 0) := by
    let C : ℝ := |μ₂ - μ₃| + β
    have hbd : ∀ᶠ t in atTop, ‖h t‖ ≤ C * (x t).2 := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      obtain ⟨hS0, hI0, hSI⟩ := mem_sirBiologicalDomain_iff.mp (hxD t ht)
      have hS1 : (x t).1 ≤ 1 := by linarith
      have hden : 1 ≤ 1 + α * (x t).2 ^ 2 :=
        le_add_of_nonneg_right (mul_nonneg hα.le (sq_nonneg _))
      have hfr_nn : 0 ≤ β * (x t).1 * (x t).2 / (1 + α * (x t).2 ^ 2) := by positivity
      have hfr_le : β * (x t).1 * (x t).2 / (1 + α * (x t).2 ^ 2) ≤ β * (x t).2 :=
        (div_le_self (by positivity) hden).trans
          (by nlinarith [mul_le_mul_of_nonneg_left hS1 hβ])
      rw [Real.norm_eq_abs]
      have habs1 : |(μ₂ - μ₃) * (x t).2| = |μ₂ - μ₃| * (x t).2 := by
        rw [abs_mul, abs_of_nonneg hI0]
      have habs2 : |-(β * (x t).1 * (x t).2 / (1 + α * (x t).2 ^ 2))| ≤ β * (x t).2 := by
        rw [abs_neg, abs_of_nonneg hfr_nn]; exact hfr_le
      have htri := abs_add_le ((μ₂ - μ₃) * (x t).2)
        (-(β * (x t).1 * (x t).2 / (1 + α * (x t).2 ^ 2)))
      rw [← sub_eq_add_neg] at htri
      dsimp [h, C]
      linarith
    have hC_lim : Tendsto (fun t ↦ C * (x t).2) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hI_lim
    exact squeeze_zero_norm' hbd hC_lim
  have hu_lim : Tendsto u atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivWithinAt_neg_mul_add_tendsto_zero hμ₃ hu_cont hu_deriv hh_lim
  have hS_lim : Tendsto (fun t ↦ (x t).1) atTop (𝓝 1) := by
    have hadd := hu_lim.add_const (1 : ℝ)
    simpa only [u, sub_add_cancel, zero_add] using hadd
  rw [sirDFE_def]
  exact Tendsto.prodMk_nhds hS_lim hI_lim

/-- Direct right-derivative Barbalat dissipation helper: if $v, q \ge 0$ on $[0, \infty)$ satisfy
$v' \le -q$ and $|q'| \le L$ ($L > 0$), then $q(t) \to 0$ as $t \to +\infty$. -/
private lemma tendsto_zero_of_dissipation_bounded_deriv {v v' q q' : ℝ → ℝ} {L : ℝ}
    (hL : 0 < L)
    (hv_cont : ContinuousOn v (Ici 0)) (hv_nn : ∀ t ≥ 0, 0 ≤ v t)
    (hv_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v (v' t) (Ici t) t)
    (hv_le : ∀ t ≥ 0, v' t ≤ -q t)
    (hq_cont : ContinuousOn q (Ici 0)) (hq_nn : ∀ t ≥ 0, 0 ≤ q t)
    (hq_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt q (q' t) (Ici t) t)
    (hq'_bd : ∀ t ≥ 0, |q' t| ≤ L) :
    Tendsto q atTop (𝓝 0) := by
  have hv_anti : AntitoneOn v (Ici 0) := fun a ha _ _ hab ↦ by
    have hgr := le_mul_exp_of_hasDerivWithinAt_le_neg_mul (lam := 0)
      (hv_cont.mono (Ici_subset_Ici.mpr ha)) (fun s hs ↦ hv_deriv s (ha.trans hs))
      (fun s hs ↦ by
        have h0 := hq_nn s (ha.trans hs)
        have h1 := hv_le s (ha.trans hs)
        simp only [neg_zero, zero_mul]
        linarith) hab
    simpa using hgr
  let m : ℝ := sInf (v '' Ici 0)
  have hbdd : BddBelow (v '' Ici 0) := ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact hv_nn s hs⟩
  have hne : (v '' Ici 0).Nonempty := ⟨v 0, 0, le_rfl, rfl⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * L)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨_, ⟨T, hT0, rfl⟩, hTm⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right m (by positivity : 0 < ε * δ / 4))
  refine ⟨T, fun t ht ↦ ?_⟩
  have ht0 : 0 ≤ t := hT0.trans ht
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hq_nn t ht0)]
  by_contra hge
  push Not at hge
  have hvt_lt : v t < m + ε * δ / 4 := (hv_anti hT0 ht0 ht).trans_lt hTm
  have hvtδ_ge : m ≤ v (t + δ) := csInf_le hbdd ⟨t + δ, mem_Ici.mpr (by positivity), rfl⟩
  have hq_low : ∀ s ∈ Icc t (t + δ), ε / 2 ≤ q s := fun s hs ↦ by
    have hsub : Icc t (t + δ) ⊆ Ici 0 := fun _ hr ↦ ht0.trans hr.1
    have hgr := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V := fun r ↦ -(q r + L * r)) (V' := fun r ↦ -(q' r + L)) (lam := 0)
      (((hq_cont.mono hsub).add (continuousOn_const.mul continuousOn_id)).neg)
      (fun r hr ↦ ((hq_deriv r (ht0.trans hr.1)).fun_add
        ((((hasDerivAt_id' r).const_mul L).congr_deriv (mul_one _)).hasDerivWithinAt)).fun_neg)
      (fun r hr ↦ by
        have h1 := (abs_le.mp (hq'_bd r (ht0.trans hr.1))).1
        simp only [neg_zero, zero_mul]
        linarith) hs
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hgr
    have hLδ : L * (s - t) ≤ ε / 2 := by
      have hs_le : s - t ≤ δ := by linarith [hs.2]
      have hmul := mul_le_mul_of_nonneg_left hs_le hL.le
      have heq : L * δ = ε / 2 := by dsimp [δ]; field_simp [hL.ne']
      linarith
    linarith
  have hv_drop : v (t + δ) + ε / 2 * (t + δ) ≤ v t + ε / 2 * t := by
    have hsub : Icc t (t + δ) ⊆ Ici 0 := fun _ hr ↦ ht0.trans hr.1
    have hgr := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc
      (V := fun r ↦ v r + ε / 2 * r) (V' := fun r ↦ v' r + ε / 2) (lam := 0)
      ((hv_cont.mono hsub).add (continuousOn_const.mul continuousOn_id))
      (fun r hr ↦ (hv_deriv r (ht0.trans hr.1)).fun_add
        ((((hasDerivAt_id' r).const_mul (ε / 2)).congr_deriv (mul_one _)).hasDerivWithinAt))
      (fun r hr ↦ by
        have h1 := hv_le r (ht0.trans hr.1)
        have h2 := hq_low r (Ico_subset_Icc_self hr)
        simp only [neg_zero, zero_mul]
        linarith) ⟨by linarith, le_rfl⟩
    simpa using hgr
  nlinarith [mul_pos hε hδ]

/-- Global forward attractivity inside the biological simplex $D$ at the critical threshold
$R_0 = 1$: although $x_{\mathrm{DFE}} = (1, 0)$ is not Lyapunov stable in ambient
$\mathbb{R} \times \mathbb{R}$ when $R_0 = 1$, for $\mu_2 \ge 0$, $\mu_3 > 0$, $\gamma \ge 0$,
$\mu_2 + \gamma > 0$, and $\alpha > 0$ every global forward solution of
`Papers.arxiv_2304_12864.sirPlanarField` starting in $D$ still converges to $x_{\mathrm{DFE}}$
as $t \to +\infty$. -/
theorem tendsto_sirDFE_of_mem_sirBiologicalDomain_of_eq_one {μ₂ μ₃ γ β α : ℝ} {x : ℝ → ℝ × ℝ}
    (hμ₂ : 0 ≤ μ₂) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hμγ : 0 < μ₂ + γ) (hα : 0 < α)
    (hR₀ : sirBasicReproductionNumber μ₂ γ β = 1)
    (hx : IsGlobalForwardODESol (sirPlanarField μ₂ μ₃ γ β α) univ (x 0) x)
    (hx₀ : x 0 ∈ sirBiologicalDomain) :
    Tendsto x atTop (𝓝 sirDFE) := by
  have hβ_eq : β = μ₂ + γ := by
    rw [sirBasicReproductionNumber_def, div_eq_one_iff_eq hμγ.ne'] at hR₀
    exact hR₀
  have hβ : 0 < β := hβ_eq ▸ hμγ
  have hxD : ∀ t ≥ 0, x t ∈ sirBiologicalDomain :=
    isPositivelyInvariant_sirBiologicalDomain hμ₂ hμ₃.le hγ hβ.le hα x hx hx₀
  let f := sirPlanarField μ₂ μ₃ γ β α
  let κ : ℝ := (2 * μ₃ + γ) / β
  have hκ : 0 < κ := by positivity
  let v : ℝ → ℝ := fun t ↦ (1 / 2) * ((x t).1 - 1 + (x t).2) ^ 2 + κ * (x t).2
  let v' : ℝ → ℝ := fun t ↦
    ((x t).1 - 1 + (x t).2) * ((f (x t)).1 + (f (x t)).2) + κ * (f (x t)).2
  let q : ℝ → ℝ := fun t ↦ μ₃ * ((x t).1 - 1) ^ 2 + (μ₃ + γ) * (x t).2 ^ 2
  let q' : ℝ → ℝ := fun t ↦
    2 * μ₃ * ((x t).1 - 1) * (f (x t)).1 + 2 * (μ₃ + γ) * (x t).2 * (f (x t)).2
  have hS_cont : ContinuousOn (fun t ↦ (x t).1) (Ici 0) :=
    continuous_fst.comp_continuousOn hx.continuousOn
  have hI_cont : ContinuousOn (fun t ↦ (x t).2) (Ici 0) :=
    continuous_snd.comp_continuousOn hx.continuousOn
  have hv_cont : ContinuousOn v (Ici 0) :=
    (continuousOn_const.mul (((hS_cont.sub continuousOn_const).add hI_cont).pow 2)).add
      (continuousOn_const.mul hI_cont)
  have hq_cont : ContinuousOn q (Ici 0) :=
    (continuousOn_const.mul ((hS_cont.sub continuousOn_const).pow 2)).add
      (continuousOn_const.mul (hI_cont.pow 2))
  have hv_nn : ∀ t ≥ 0, 0 ≤ v t := fun t ht ↦ by
    have hI0 := (mem_sirBiologicalDomain_iff.mp (hxD t ht)).2.1
    dsimp [v]
    positivity
  have hq_nn : ∀ t ≥ 0, 0 ≤ q t := fun t _ ↦ by dsimp [q]; positivity
  have hv_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt v (v' t) (Ici t) t := fun t ht ↦ by
    have hd := hx.hasDerivWithinAt_Ici ht
    have hd1 : HasDerivWithinAt (fun r ↦ (x r).1) (f (x t)).1 (Ici t) t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
    have hd2 : HasDerivWithinAt (fun r ↦ (x r).2) (f (x t)).2 (Ici t) t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
    have hsum : HasDerivWithinAt (fun r ↦ (x r).1 - 1 + (x r).2)
        ((f (x t)).1 + (f (x t)).2) (Ici t) t := (hd1.sub_const 1).fun_add hd2
    have hsq : HasDerivWithinAt (fun r ↦ ((x r).1 - 1 + (x r).2) ^ 2)
        (2 * ((x t).1 - 1 + (x t).2) * ((f (x t)).1 + (f (x t)).2)) (Ici t) t := by
      simpa only [sq] using (hsum.fun_mul hsum).congr_deriv (by ring)
    exact ((hsq.const_mul (1 / 2)).fun_add (hd2.const_mul κ)).congr_deriv (by
      simp only [v']; ring)
  have hq_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt q (q' t) (Ici t) t := fun t ht ↦ by
    have hd := hx.hasDerivWithinAt_Ici ht
    have hd1 : HasDerivWithinAt (fun r ↦ (x r).1) (f (x t)).1 (Ici t) t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
    have hd2 : HasDerivWithinAt (fun r ↦ (x r).2) (f (x t)).2 (Ici t) t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd
    have h1 : HasDerivWithinAt (fun r ↦ (x r).1 - 1) (f (x t)).1 (Ici t) t := hd1.sub_const 1
    have hsq1 : HasDerivWithinAt (fun r ↦ ((x r).1 - 1) ^ 2)
        (2 * ((x t).1 - 1) * (f (x t)).1) (Ici t) t := by
      simpa only [sq] using (h1.fun_mul h1).congr_deriv (by ring)
    have hsq2 : HasDerivWithinAt (fun r ↦ (x r).2 ^ 2)
        (2 * (x t).2 * (f (x t)).2) (Ici t) t := by
      simpa only [sq] using (hd2.fun_mul hd2).congr_deriv (by ring)
    exact ((hsq1.const_mul μ₃).fun_add (hsq2.const_mul (μ₃ + γ))).congr_deriv (by
      simp only [q']; ring)
  have hv_le : ∀ t ≥ 0, v' t ≤ -q t := fun t ht ↦ by
    obtain ⟨hS0, hI0, _⟩ := mem_sirBiologicalDomain_iff.mp (hxD t ht)
    have hsum_eq := sirPlanarField_add_eq μ₂ μ₃ γ β α (x t)
    have hden : 1 ≤ 1 + α * (x t).2 ^ 2 :=
      le_add_of_nonneg_right (mul_nonneg hα.le (sq_nonneg _))
    have hf2_le : (f (x t)).2 ≤ β * ((x t).1 - 1) * (x t).2 := by
      simp only [f, sirPlanarField_snd, ← hβ_eq]
      have hfr : β * (x t).1 * (x t).2 / (1 + α * (x t).2 ^ 2) ≤ β * (x t).1 * (x t).2 :=
        div_le_self (by positivity) hden
      linarith
    have hκ_mul : κ * (f (x t)).2 ≤ (2 * μ₃ + γ) * ((x t).1 - 1) * (x t).2 := by
      have h1 := mul_le_mul_of_nonneg_left hf2_le hκ.le
      have h2 : κ * (β * ((x t).1 - 1) * (x t).2) = (2 * μ₃ + γ) * ((x t).1 - 1) * (x t).2 := by
        dsimp [κ]; field_simp [hβ.ne']
      linarith
    simp only [v', q, f]
    rw [hsum_eq]
    linarith [show ((x t).1 - 1 + (x t).2) * (μ₃ * (1 - (x t).1) - (μ₃ + γ) * (x t).2) =
      -μ₃ * ((x t).1 - 1) ^ 2 - (2 * μ₃ + γ) * ((x t).1 - 1) * (x t).2 -
        (μ₃ + γ) * (x t).2 ^ 2 by ring, hκ_mul]
  obtain ⟨M₀, hM₀⟩ := isCompact_sirBiologicalDomain.exists_bound_of_continuousOn
    (show Continuous fun p : ℝ × ℝ ↦
        2 * μ₃ * (p.1 - 1) * (f p).1 + 2 * (μ₃ + γ) * p.2 * (f p).2 by
      have hf : Continuous f := (contDiff_sirPlanarField hα).continuous
      fun_prop).continuousOn
  let L : ℝ := max M₀ 0 + 1
  have hL : 0 < L := by dsimp [L]; positivity
  have hq'_bd : ∀ t ≥ 0, |q' t| ≤ L := fun t ht ↦ by
    have hbd := hM₀ (x t) (hxD t ht)
    rw [Real.norm_eq_abs] at hbd
    exact hbd.trans ((le_max_left M₀ 0).trans (le_add_of_nonneg_right zero_le_one))
  have hq_lim : Tendsto q atTop (𝓝 0) :=
    tendsto_zero_of_dissipation_bounded_deriv hL hv_cont hv_nn hv_deriv hv_le
      hq_cont hq_nn hq_deriv hq'_bd
  have hS_sq_lim : Tendsto (fun t ↦ ((x t).1 - 1) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [zero_div] using hq_lim.div_const μ₃)
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun t ↦ ?_)
    rw [le_div_iff₀ hμ₃]
    dsimp [q]
    nlinarith [sq_nonneg (x t).2]
  have hI_sq_lim : Tendsto (fun t ↦ (x t).2 ^ 2) atTop (𝓝 0) := by
    have hμ3γ : 0 < μ₃ + γ := by linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [zero_div] using hq_lim.div_const (μ₃ + γ))
      (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall fun t ↦ ?_)
    rw [le_div_iff₀ hμ3γ]
    dsimp [q]
    nlinarith [sq_nonneg ((x t).1 - 1)]
  have hS_lim : Tendsto (fun t ↦ (x t).1) atTop (𝓝 1) := by
    have habs_lim : Tendsto (fun t ↦ |(x t).1 - 1|) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hS_sq_lim
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs] using habs_lim
  have hI_lim : Tendsto (fun t ↦ (x t).2) atTop (𝓝 0) := by
    have habs_lim : Tendsto (fun t ↦ |(x t).2|) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp hI_sq_lim
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [sub_zero, Real.norm_eq_abs] using habs_lim
  rw [sirDFE_def]
  exact Tendsto.prodMk_nhds hS_lim hI_lim

end Papers.arxiv_2304_12864

end
