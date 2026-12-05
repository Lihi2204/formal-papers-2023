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

public import Papers.arxiv_2304_12864.ModelReduction
public import Papers.arxiv_2304_12864.SimplexWellPosedness

/-!
# Local Stability and Threshold Characterization of the Endemic Equilibrium

Uniqueness and threshold characterization of the endemic equilibrium $x^* = (S^*, I^*)$ inside
the biological simplex $D$ and its topological interior $\mathrm{int}(D)$, together with Jacobian
linearization $J(x^*)$, trace and determinant sign conditions, Hurwitz root bounds, and local
asymptotic stability for $R_0 > 1$ in the normalized planar SIR model with non-monotone incidence
$\frac{\beta S I}{1 + \alpha I^2}$ and differential mortality rates $\mu_2, \mu_3$.

In the intermediate matrix notation of Section 5, the auxiliary symbol $Y$ displayed in the proof
carries a typographical factor of $\frac{1}{2}$ in place of $2$ from the preceding rational
simplification; using the exact entry quantity
$Y = \frac{2 \alpha \beta S^* (I^*)^2}{(1 + \alpha (I^*)^2)^2}$ (`sirEndemicJacY`), all four
entries of $J(x^*)$ as well as $\mathrm{tr}(J(x^*)) < 0$, $\det(J(x^*)) > 0$, and the local
asymptotic stability conclusion hold strictly.

## Main declarations

* **Endemic equilibrium membership, uniqueness, and threshold dichotomy**:
  `sirEndemicEquilibrium_mem_interior_sirBiologicalDomain`, `eq_sirEndemicEquilibrium_of_pos_snd`,
  `not_exists_pos_equilibrium_of_le_one`, `sirPlanarField_eq_zero_mem_sirBiologicalDomain_iff`.
* **Endemic Jacobian entries, Hurwitz conditions, and local asymptotic stability**:
  `sirEndemicJacX`, `sirEndemicJacX_def`, `sirEndemicJacX_zero_beta`, `sirEndemicJacX_pos`,
  `sirEndemicJacY`, `sirEndemicJacY_def`, `sirEndemicJacY_zero_beta`, `sirEndemicJacY_pos`,
  `sirJacobian_sirEndemicEquilibrium_zero_zero`, `sirJacobian_sirEndemicEquilibrium_zero_one`,
  `sirJacobian_sirEndemicEquilibrium_one_zero`, `sirJacobian_sirEndemicEquilibrium_one_one`,
  `trace_sirJacobian_sirEndemicEquilibrium_eq`, `trace_sirJacobian_sirEndemicEquilibrium_neg`,
  `det_sirJacobian_sirEndemicEquilibrium_eq`, `det_sirJacobian_sirEndemicEquilibrium_pos`,
  `forall_re_neg_charpoly_sirJacobian_sirEndemicEquilibrium`,
  `isLocallyAsymptoticallyStable_sirEndemicEquilibrium`.

## Source correspondence

* Source file: `Stability_Analysis_2023.tex` (`arXiv:2304.12864v1`).
* Section 5: interior membership of $x^* = (S^*, I^*)$ for $\gamma > 0$,
  algebraic uniqueness and $R_0 > 1$ threshold of $x^*$, Jacobian matrix $J(x^*)$, trace and
  determinant sign conditions, negative real parts of the characteristic roots of $J(x^*)$, and
  local asymptotic stability of $x^*$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_12864

open Filter Matrix Metric ODE Set Topology

/-! ### Part A. Uniqueness and Threshold Dichotomy of the Endemic Equilibrium -/

/-- For $\mu_3 > 0$, $\gamma > 0$, $\alpha > 0$, and $R_0 > 1$, the endemic equilibrium lies in the
topological interior $\mathrm{int}(D)$ of the biological simplex. -/
theorem sirEndemicEquilibrium_mem_interior_sirBiologicalDomain {μ₂ μ₃ γ β α : ℝ}
    (hμ₃ : 0 < μ₃) (hγ : 0 < γ) (hα : 0 < α) (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    sirEndemicEquilibrium μ₂ μ₃ γ β α ∈ interior sirBiologicalDomain := by
  rw [interior_sirBiologicalDomain]
  simp only [mem_ofPred_eq, sirEndemicEquilibrium_fst, sirEndemicEquilibrium_snd]
  exact ⟨sirEndemicS_pos hα hR₀, sirEndemicI_pos hμ₃ hα hR₀,
    sirEndemic_sum_lt_one hμ₃ hγ hα hR₀⟩

/-- Any equilibrium $p = (S, I)$ of `sirPlanarField` with $I > 0$ (for $\mu_2 + \gamma > 0$,
$\mu_3 > 0$, $\gamma \ge 0$, $\beta > 0$, and $\alpha > 0$) forces $R_0 > 1$ and coincides with
`sirEndemicEquilibrium`. -/
theorem eq_sirEndemicEquilibrium_of_pos_snd {μ₂ μ₃ γ β α : ℝ} {p : ℝ × ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hβ : 0 < β) (hα : 0 < α)
    (hp : 0 < p.2) (hf : sirPlanarField μ₂ μ₃ γ β α p = 0) :
    1 < sirBasicReproductionNumber μ₂ γ β ∧ p = sirEndemicEquilibrium μ₂ μ₃ γ β α := by
  set R₀ := sirBasicReproductionNumber μ₂ γ β
  have hR₀_pos : 0 < R₀ := sirBasicReproductionNumber_pos hμγ hβ
  have hden_pos : 0 < 1 + α * p.2 ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα.le (sq_nonneg p.2))
  have hf1 : (sirPlanarField μ₂ μ₃ γ β α p).1 = 0 := by rw [hf]; rfl
  have hf2 : (sirPlanarField μ₂ μ₃ γ β α p).2 = 0 := by rw [hf]; rfl
  have hsum : μ₃ * (1 - p.1) = (μ₃ + γ) * p.2 := by
    have h := sirPlanarField_add_eq μ₂ μ₃ γ β α p
    rw [hf1, hf2, add_zero] at h
    linarith
  rw [sirPlanarField_snd] at hf2
  have hcontact : β * p.1 / (1 + α * p.2 ^ 2) = μ₂ + γ := by
    have hmul : (β * p.1 / (1 + α * p.2 ^ 2) - (μ₂ + γ)) * p.2 = 0 := by
      linear_combination hf2
    linarith [(mul_eq_zero.mp hmul).resolve_right hp.ne']
  have hp1_eq : p.1 = (1 + α * p.2 ^ 2) / R₀ := by
    have hR₀_def : R₀ = β / (μ₂ + γ) := sirBasicReproductionNumber_def μ₂ γ β
    have hβp1 : β * p.1 = (μ₂ + γ) * (1 + α * p.2 ^ 2) :=
      (div_eq_iff hden_pos.ne').mp hcontact
    rw [eq_div_iff hR₀_pos.ne', hR₀_def]
    field_simp [hμγ.ne']
    linarith
  have hp1_lt_one : p.1 < 1 := by
    have hrhs_pos : 0 < (μ₃ + γ) * p.2 := mul_pos (by linarith) hp
    have h1 : 0 < 1 - p.1 := pos_of_mul_pos_right (by linarith) hμ₃.le
    linarith
  have hR₀_gt_one : 1 < R₀ := by
    have hlt : 1 + α * p.2 ^ 2 < 1 * R₀ := (div_lt_iff₀ hR₀_pos).mp (hp1_eq ▸ hp1_lt_one)
    have hαp : 0 < α * p.2 ^ 2 := mul_pos hα (sq_pos_of_pos hp)
    linarith
  have hp2_quad : α * μ₃ * p.2 ^ 2 + (μ₃ + γ) * R₀ * p.2 - μ₃ * (R₀ - 1) = 0 := by
    have hsub := hsum
    rw [hp1_eq] at hsub
    field_simp [hR₀_pos.ne'] at hsub
    linarith
  let Istar := sirEndemicI μ₂ μ₃ γ β α
  have hIstar_pos : 0 < Istar := sirEndemicI_pos hμ₃ hα hR₀_gt_one
  have hIstar_quad : α * μ₃ * Istar ^ 2 + (μ₃ + γ) * R₀ * Istar - μ₃ * (R₀ - 1) = 0 :=
    sirEndemicI_quad_eq hμ₃ hα hR₀_gt_one
  have hfac : (p.2 - Istar) * (α * μ₃ * (p.2 + Istar) + (μ₃ + γ) * R₀) = 0 := by
    linear_combination hp2_quad - hIstar_quad
  have hpos_fac : 0 < α * μ₃ * (p.2 + Istar) + (μ₃ + γ) * R₀ :=
    add_pos (mul_pos (mul_pos hα hμ₃) (add_pos hp hIstar_pos)) (mul_pos (by linarith) hR₀_pos)
  have hp2_eq : p.2 = Istar := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hpos_fac.ne')
  refine ⟨hR₀_gt_one, ?_⟩
  rw [sirEndemicEquilibrium_def]
  ext
  · rw [hp1_eq, hp2_eq, sirEndemicS_def]
  · exact hp2_eq

/-- When $R_0 \le 1$ (with $\mu_2 + \gamma > 0$, $\mu_3 > 0$, $\gamma \ge 0$, $\beta > 0$, and
$\alpha > 0$), `sirPlanarField` admits no equilibrium with strictly positive infected coordinate
$I > 0$. -/
theorem not_exists_pos_equilibrium_of_le_one {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hβ : 0 < β) (hα : 0 < α)
    (hR₀ : sirBasicReproductionNumber μ₂ γ β ≤ 1) :
    ¬ ∃ p : ℝ × ℝ, 0 < p.2 ∧ sirPlanarField μ₂ μ₃ γ β α p = 0 := by
  rintro ⟨p, hp2, hf⟩
  exact not_lt_of_ge hR₀ (eq_sirEndemicEquilibrium_of_pos_snd hμγ hμ₃ hγ hβ hα hp2 hf).1

/-- Complete classification of equilibria of `sirPlanarField` in the biological simplex $D$
(for $\mu_2 + \gamma > 0$, $\mu_3 > 0$, $\gamma \ge 0$, $\beta > 0$, and $\alpha > 0$): a point
$p \in D$ is an equilibrium if and only if $p = x_{\mathrm{DFE}}$ or ($R_0 > 1$ and $p = x^*$). -/
theorem sirPlanarField_eq_zero_mem_sirBiologicalDomain_iff {μ₂ μ₃ γ β α : ℝ} {p : ℝ × ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hβ : 0 < β) (hα : 0 < α)
    (hp : p ∈ sirBiologicalDomain) :
    sirPlanarField μ₂ μ₃ γ β α p = 0 ↔
      p = sirDFE ∨
        (1 < sirBasicReproductionNumber μ₂ γ β ∧ p = sirEndemicEquilibrium μ₂ μ₃ γ β α) := by
  constructor
  · intro hf
    rcases eq_or_lt_of_le (mem_sirBiologicalDomain_iff.mp hp).2.1 with hp2_zero | hp2_pos
    · left
      have hf1 : (sirPlanarField μ₂ μ₃ γ β α p).1 = 0 := by rw [hf]; rfl
      rw [sirPlanarField_fst, ← hp2_zero] at hf1
      simp only [mul_zero, sub_zero, zero_div] at hf1
      have hsub : μ₃ * (1 - p.1) = 0 := by linarith
      have hp1 : p.1 = 1 := by linarith [(mul_eq_zero.mp hsub).resolve_left hμ₃.ne']
      rw [sirDFE_def]
      exact Prod.ext hp1 hp2_zero.symm
    · exact Or.inr (eq_sirEndemicEquilibrium_of_pos_snd hμγ hμ₃ hγ hβ hα hp2_pos hf)
  · rintro (rfl | ⟨hR₀, rfl⟩)
    · exact sirPlanarField_sirDFE μ₂ μ₃ γ β α
    · exact sirPlanarField_sirEndemicEquilibrium hμγ hμ₃ hα hR₀

/-! ### Part B. Endemic Jacobian Linearization and Local Asymptotic Stability -/

private lemma beta_pos_of_one_lt_sirBasicReproductionNumber {μ₂ γ β : ℝ}
    (hμγ : 0 < μ₂ + γ) (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) : 0 < β := by
  rw [sirBasicReproductionNumber_def, one_lt_div hμγ] at hR₀
  linarith

/-- Positive off-diagonal Jacobian quantity
$X = \frac{\beta I^*}{1 + \alpha (I^*)^2}$ at the endemic equilibrium. -/
noncomputable def sirEndemicJacX (μ₂ μ₃ γ β α : ℝ) : ℝ :=
  β * sirEndemicI μ₂ μ₃ γ β α / (1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2)

theorem sirEndemicJacX_def (μ₂ μ₃ γ β α : ℝ) :
    sirEndemicJacX μ₂ μ₃ γ β α =
      β * sirEndemicI μ₂ μ₃ γ β α / (1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2) := by rfl

@[simp, grind =] theorem sirEndemicJacX_zero_beta (μ₂ μ₃ γ α : ℝ) :
    sirEndemicJacX μ₂ μ₃ γ 0 α = 0 := by
  simp [sirEndemicJacX_def]

/-- Strict positivity of `sirEndemicJacX` when $\mu_2 + \gamma > 0$, $\mu_3 > 0$, $\alpha > 0$,
and $R_0 > 1$. -/
theorem sirEndemicJacX_pos {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    0 < sirEndemicJacX μ₂ μ₃ γ β α := by
  have hβ : 0 < β := beta_pos_of_one_lt_sirBasicReproductionNumber hμγ hR₀
  have hI : 0 < sirEndemicI μ₂ μ₃ γ β α := sirEndemicI_pos hμ₃ hα hR₀
  rw [sirEndemicJacX_def]
  exact div_pos (mul_pos hβ hI)
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα.le (sq_nonneg _)))

/-- Positive diagonal Jacobian damping quantity
$Y = \frac{2 \alpha \beta S^* (I^*)^2}{(1 + \alpha (I^*)^2)^2}$ at the endemic equilibrium. -/
noncomputable def sirEndemicJacY (μ₂ μ₃ γ β α : ℝ) : ℝ :=
  2 * α * β * sirEndemicS μ₂ μ₃ γ β α * sirEndemicI μ₂ μ₃ γ β α ^ 2 /
    (1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2) ^ 2

theorem sirEndemicJacY_def (μ₂ μ₃ γ β α : ℝ) :
    sirEndemicJacY μ₂ μ₃ γ β α =
      2 * α * β * sirEndemicS μ₂ μ₃ γ β α * sirEndemicI μ₂ μ₃ γ β α ^ 2 /
        (1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2) ^ 2 := by rfl

@[simp, grind =] theorem sirEndemicJacY_zero_beta (μ₂ μ₃ γ α : ℝ) :
    sirEndemicJacY μ₂ μ₃ γ 0 α = 0 := by
  simp [sirEndemicJacY_def]

/-- Strict positivity of `sirEndemicJacY` when $\mu_2 + \gamma > 0$, $\mu_3 > 0$, $\alpha > 0$,
and $R_0 > 1$. -/
theorem sirEndemicJacY_pos {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    0 < sirEndemicJacY μ₂ μ₃ γ β α := by
  have hβ : 0 < β := beta_pos_of_one_lt_sirBasicReproductionNumber hμγ hR₀
  have hS : 0 < sirEndemicS μ₂ μ₃ γ β α := sirEndemicS_pos hα hR₀
  have hI : 0 < sirEndemicI μ₂ μ₃ γ β α := sirEndemicI_pos hμ₃ hα hR₀
  have hden : 0 < 1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2 :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα.le (sq_nonneg _))
  rw [sirEndemicJacY_def]
  positivity

/-- Top-left entry $J(x^*)_{0, 0} = -\mu_3 - X$ of the Jacobian matrix at the endemic
equilibrium. -/
theorem sirJacobian_sirEndemicEquilibrium_zero_zero (μ₂ μ₃ γ β α : ℝ) :
    sirJacobian μ₂ μ₃ γ β α (sirEndemicEquilibrium μ₂ μ₃ γ β α) 0 0 =
      -μ₃ - sirEndemicJacX μ₂ μ₃ γ β α := by
  rw [sirJacobian_zero_zero, sirEndemicEquilibrium_snd, sirEndemicJacX_def]

/-- Top-right entry $J(x^*)_{0, 1} = Y - \frac{\mu_3}{I^*}(1 - S^*)$ of the Jacobian matrix at the
endemic equilibrium for $\mu_2 + \gamma > 0$, $\mu_3 > 0$, $\alpha > 0$, and $R_0 > 1$. -/
theorem sirJacobian_sirEndemicEquilibrium_zero_one {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    sirJacobian μ₂ μ₃ γ β α (sirEndemicEquilibrium μ₂ μ₃ γ β α) 0 1 =
      sirEndemicJacY μ₂ μ₃ γ β α -
        μ₃ / sirEndemicI μ₂ μ₃ γ β α * (1 - sirEndemicS μ₂ μ₃ γ β α) := by
  have hf1 : (sirPlanarField μ₂ μ₃ γ β α (sirEndemicEquilibrium μ₂ μ₃ γ β α)).1 = 0 := by
    rw [sirPlanarField_sirEndemicEquilibrium hμγ hμ₃ hα hR₀]; rfl
  rw [sirPlanarField_fst, sirEndemicEquilibrium_fst, sirEndemicEquilibrium_snd] at hf1
  have hI_ne : sirEndemicI μ₂ μ₃ γ β α ≠ 0 := (sirEndemicI_pos hμ₃ hα hR₀).ne'
  have hden_ne : 1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα.le (sq_nonneg _))).ne'
  rw [sirJacobian_zero_one, sirEndemicEquilibrium_fst, sirEndemicEquilibrium_snd,
    sirEndemicJacY_def]
  field_simp [hI_ne, hden_ne] at hf1 ⊢
  linear_combination (1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2) * hf1

/-- Bottom-left entry $J(x^*)_{1, 0} = X$ of the Jacobian matrix at the endemic equilibrium. -/
theorem sirJacobian_sirEndemicEquilibrium_one_zero (μ₂ μ₃ γ β α : ℝ) :
    sirJacobian μ₂ μ₃ γ β α (sirEndemicEquilibrium μ₂ μ₃ γ β α) 1 0 =
      sirEndemicJacX μ₂ μ₃ γ β α := by
  rw [sirJacobian_one_zero, sirEndemicEquilibrium_snd, sirEndemicJacX_def]

/-- Bottom-right entry $J(x^*)_{1, 1} = -Y$ of the Jacobian matrix at the endemic equilibrium for
$\mu_2 + \gamma > 0$, $\alpha > 0$, and $R_0 > 1$. -/
theorem sirJacobian_sirEndemicEquilibrium_one_one {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    sirJacobian μ₂ μ₃ γ β α (sirEndemicEquilibrium μ₂ μ₃ γ β α) 1 1 =
      -sirEndemicJacY μ₂ μ₃ γ β α := by
  have hβ : 0 < β := beta_pos_of_one_lt_sirBasicReproductionNumber hμγ hR₀
  have hcontact := sirEndemic_contact_eq (μ₃ := μ₃) hμγ hβ hα
  have hden_ne : 1 + α * sirEndemicI μ₂ μ₃ γ β α ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hα.le (sq_nonneg _))).ne'
  rw [sirJacobian_one_one, sirEndemicEquilibrium_fst, sirEndemicEquilibrium_snd,
    ← hcontact, sirEndemicJacY_def]
  field_simp [hden_ne]
  ring

/-- Trace formula $\mathrm{tr}(J(x^*)) = -\mu_3 - X - Y$ at the endemic equilibrium for
$\mu_2 + \gamma > 0$, $\alpha > 0$, and $R_0 > 1$. -/
theorem trace_sirJacobian_sirEndemicEquilibrium_eq {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    (sirJacobian μ₂ μ₃ γ β α (sirEndemicEquilibrium μ₂ μ₃ γ β α)).trace =
      -μ₃ - sirEndemicJacX μ₂ μ₃ γ β α - sirEndemicJacY μ₂ μ₃ γ β α := by
  rw [Matrix.trace_fin_two, sirJacobian_sirEndemicEquilibrium_zero_zero,
    sirJacobian_sirEndemicEquilibrium_one_one hμγ hα hR₀]
  ring

/-- Strict negativity $\mathrm{tr}(J(x^*)) < 0$ of the Jacobian trace at the endemic equilibrium
when $\mu_2 + \gamma > 0$, $\mu_3 > 0$, $\alpha > 0$, and $R_0 > 1$. -/
theorem trace_sirJacobian_sirEndemicEquilibrium_neg {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    (sirJacobian μ₂ μ₃ γ β α (sirEndemicEquilibrium μ₂ μ₃ γ β α)).trace < 0 := by
  rw [trace_sirJacobian_sirEndemicEquilibrium_eq hμγ hα hR₀]
  linarith [sirEndemicJacX_pos hμγ hμ₃ hα hR₀, sirEndemicJacY_pos hμγ hμ₃ hα hR₀]

/-- Determinant formula $\det(J(x^*)) = \mu_3 Y + \frac{\mu_3}{I^*}(1 - S^*) X$ at the endemic
equilibrium for $\mu_2 + \gamma > 0$, $\mu_3 > 0$, $\alpha > 0$, and $R_0 > 1$. -/
theorem det_sirJacobian_sirEndemicEquilibrium_eq {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    (sirJacobian μ₂ μ₃ γ β α (sirEndemicEquilibrium μ₂ μ₃ γ β α)).det =
      μ₃ * sirEndemicJacY μ₂ μ₃ γ β α +
        μ₃ / sirEndemicI μ₂ μ₃ γ β α * (1 - sirEndemicS μ₂ μ₃ γ β α) *
          sirEndemicJacX μ₂ μ₃ γ β α := by
  rw [Matrix.det_fin_two, sirJacobian_sirEndemicEquilibrium_zero_zero,
    sirJacobian_sirEndemicEquilibrium_zero_one hμγ hμ₃ hα hR₀,
    sirJacobian_sirEndemicEquilibrium_one_zero,
    sirJacobian_sirEndemicEquilibrium_one_one hμγ hα hR₀]
  ring

/-- Strict positivity $\det(J(x^*)) > 0$ of the Jacobian determinant at the endemic equilibrium
when $\mu_2 + \gamma > 0$, $\mu_3 > 0$, $\gamma \ge 0$, $\alpha > 0$, and $R_0 > 1$. -/
theorem det_sirJacobian_sirEndemicEquilibrium_pos {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    0 < (sirJacobian μ₂ μ₃ γ β α (sirEndemicEquilibrium μ₂ μ₃ γ β α)).det := by
  rw [det_sirJacobian_sirEndemicEquilibrium_eq hμγ hμ₃ hα hR₀]
  have hX : 0 < sirEndemicJacX μ₂ μ₃ γ β α := sirEndemicJacX_pos hμγ hμ₃ hα hR₀
  have hY : 0 < sirEndemicJacY μ₂ μ₃ γ β α := sirEndemicJacY_pos hμγ hμ₃ hα hR₀
  have hI : 0 < sirEndemicI μ₂ μ₃ γ β α := sirEndemicI_pos hμ₃ hα hR₀
  have hS : 0 < 1 - sirEndemicS μ₂ μ₃ γ β α := sub_pos.mpr (sirEndemicS_lt_one hμ₃ hγ hα hR₀)
  positivity

/-- Every complex root of the characteristic polynomial of $J(x^*)$ has strictly negative real part
when $\mu_2 + \gamma > 0$, $\mu_3 > 0$, $\gamma \ge 0$, $\alpha > 0$, and $R_0 > 1$. -/
theorem forall_re_neg_charpoly_sirJacobian_sirEndemicEquilibrium {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    ∀ μ : ℂ,
      ((sirJacobian μ₂ μ₃ γ β α (sirEndemicEquilibrium μ₂ μ₃ γ β α)).map
        Complex.ofReal).charpoly.eval μ = 0 → μ.re < 0 :=
  (forall_re_neg_of_charpoly_finTwo_iff _).mpr
    ⟨trace_sirJacobian_sirEndemicEquilibrium_neg hμγ hμ₃ hα hR₀,
     det_sirJacobian_sirEndemicEquilibrium_pos hμγ hμ₃ hγ hα hR₀⟩

/-- Local asymptotic stability of the endemic equilibrium $x^*$: when $\mu_2 + \gamma > 0$,
$\mu_3 > 0$, $\gamma \ge 0$, $\alpha > 0$, and $R_0 > 1$, `sirEndemicEquilibrium` is locally
asymptotically stable for `sirPlanarField`. -/
theorem isLocallyAsymptoticallyStable_sirEndemicEquilibrium {μ₂ μ₃ γ β α : ℝ}
    (hμγ : 0 < μ₂ + γ) (hμ₃ : 0 < μ₃) (hγ : 0 ≤ γ) (hα : 0 < α)
    (hR₀ : 1 < sirBasicReproductionNumber μ₂ γ β) :
    IsLocallyAsymptoticallyStable (sirPlanarField μ₂ μ₃ γ β α)
      (sirEndemicEquilibrium μ₂ μ₃ γ β α) :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
    (sirPlanarField_sirEndemicEquilibrium hμγ hμ₃ hα hR₀)
    (hasFDerivAt_sirPlanarField hα)
    (trace_sirJacobian_sirEndemicEquilibrium_neg hμγ hμ₃ hα hR₀)
    (det_sirJacobian_sirEndemicEquilibrium_pos hμγ hμ₃ hγ hα hR₀)

end Papers.arxiv_2304_12864

end
