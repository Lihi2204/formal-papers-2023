module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alissen Peterson, Jhoana P. Romero-Leiton,
   Pablo Aguirre, Kamal R. Acharya, Bouchra Nasri, "Assessing the Impact of Mutations and
   Horizontal Gene Transfer on the AMR Control: A Mathematical Model", arXiv:2302.02280,
   https://arxiv.org/abs/2302.02280. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_02280.ModelAndInvariance

/-!
# Epidemiological Thresholds and Equilibrium Classification

Formalization of epidemiological thresholds, the threshold form of the dimensionless ODE,
existence and classification of equilibrium points in $\Omega$, the coexistence quadratic, and
boundary equilibrium characterizations and counterexamples for the autonomous dimensionless
antimicrobial resistance (AMR) model, under standard Lean axioms.

## Main declarations

* **Thresholds and threshold form**: `thresholdRr`, `thresholdRs`, `thresholdHs`,
  `thresholdHr1`, `thresholdHr2`, `amrThresholdField`,
  `amrThresholdField_snd_eq_amrDimlessField_snd`, `amrThresholdField_eq_amrDimlessField`.
* **Equilibria and coexistence quadratic**: `eqP0`, `eqP1`, `eqPSensitive`, `yMax`, `xFromY`,
  `quadA2`, `quadA1`, `quadA0`, `coexistPoly`, `coexistPoly_yMax_eq`, `coexistPoly_yMax_neg_iff`,
  `yStar`, `xStar`, `eqPStar`, `eqPStar_isEquilibrium_case1`,
  `amrDimlessField_eq_zero_mem_omegaRegion_iff`.
* **Boundary equilibrium characterizations and counterexamples**: `theorem2_case2_counterexample`,
  `eqPSensitive_isEquilibrium`, `four_equilibria_h1_eq_one_witness`, `eqPStar_case2_iff`,
  `theorem2_h2_eq_one_counterexample`, `coexistence_h2_eq_one_iff`.

## Source correspondence

* `Main.tex` (`arXiv:2302.02280v2`):
  * Section 3 (Eqs. (5)–(6)): thresholds and threshold ODE.
  * Section 3.1 (Theorem 2, Eqs. (10)–(15)) and Appendix A.2: equilibria
    $\mathbf{P}_0, \mathbf{P}_1, \mathbf{P}^*$.
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped Topology

namespace Papers.arxiv_2302_02280

/-! ## 1. Epidemiological Thresholds and Threshold Form -/

section Thresholds

/-- Resistant basic reproduction threshold $R_r = \beta_r / \gamma$. -/
noncomputable def thresholdRr (betar gamma : ℝ) : ℝ := betar / gamma

/-- Sensitive basic reproduction threshold $R_s = \beta_s / (\alpha + \gamma + q(1 - h_1))$. -/
noncomputable def thresholdRs (betas alpha gamma q h1 : ℝ) : ℝ :=
  betas / (alpha + gamma + q * (1 - h1))

/-- Uncontrolled HGT threshold $h_s = (1 - h_2) / (\alpha + \gamma + q(1 - h_1))$. -/
noncomputable def thresholdHs (alpha gamma q h1 h2 : ℝ) : ℝ :=
  (1 - h2) / (alpha + gamma + q * (1 - h1))

/-- Uncontrolled mutation ratio $h_{r1} = (1 - h_1) / \gamma$. -/
noncomputable def thresholdHr1 (gamma h1 : ℝ) : ℝ := (1 - h1) / gamma

/-- Uncontrolled HGT ratio $h_{r2} = (1 - h_2) / \gamma$. -/
noncomputable def thresholdHr2 (gamma h2 : ℝ) : ℝ := (1 - h2) / gamma

@[grind =] theorem thresholdRr_def (betar gamma : ℝ) :
    thresholdRr betar gamma = betar / gamma := rfl

@[grind =] theorem thresholdRs_def (betas alpha gamma q h1 : ℝ) :
    thresholdRs betas alpha gamma q h1 = betas / (alpha + gamma + q * (1 - h1)) := rfl

@[grind =] theorem thresholdHs_def (alpha gamma q h1 h2 : ℝ) :
    thresholdHs alpha gamma q h1 h2 = (1 - h2) / (alpha + gamma + q * (1 - h1)) := rfl

@[grind =] theorem thresholdHr1_def (gamma h1 : ℝ) :
    thresholdHr1 gamma h1 = (1 - h1) / gamma := rfl

@[grind =] theorem thresholdHr2_def (gamma h2 : ℝ) :
    thresholdHr2 gamma h2 = (1 - h2) / gamma := rfl

private lemma denom_pos {alpha gamma q h1 : ℝ}
    (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 ≤ q) (hh1 : h1 ≤ 1) :
    0 < alpha + gamma + q * (1 - h1) :=
  lt_add_of_lt_of_nonneg (add_pos ha hg) (mul_nonneg hq (sub_nonneg.mpr hh1))

/-- Positivity of $R_r$ when $\beta_r > 0$ and $\gamma > 0$. -/
theorem thresholdRr_pos {betar gamma : ℝ} (hbr : 0 < betar) (hg : 0 < gamma) :
    0 < thresholdRr betar gamma := div_pos hbr hg

/-- Positivity of $R_s$ when $\beta_s > 0$, $\alpha > 0$, $\gamma > 0$, $q \ge 0$, $h_1 \le 1$. -/
theorem thresholdRs_pos {betas alpha gamma q h1 : ℝ} (hbs : 0 < betas) (ha : 0 < alpha)
    (hg : 0 < gamma) (hq : 0 ≤ q) (hh1 : h1 ≤ 1) :
    0 < thresholdRs betas alpha gamma q h1 := div_pos hbs (denom_pos ha hg hq hh1)

/-- Nonnegativity of $h_s$ when $\alpha > 0$, $\gamma > 0$, $q \ge 0$, $h_1, h_2 \le 1$. -/
theorem thresholdHs_nonneg {alpha gamma q h1 h2 : ℝ} (ha : 0 < alpha) (hg : 0 < gamma)
    (hq : 0 ≤ q) (hh1 : h1 ≤ 1) (hh2 : h2 ≤ 1) : 0 ≤ thresholdHs alpha gamma q h1 h2 :=
  div_nonneg (sub_nonneg.mpr hh2) (denom_pos ha hg hq hh1).le

/-- Strict positivity of $h_s$ when $h_2 < 1$ under positive clearance parameters. -/
theorem thresholdHs_pos {alpha gamma q h1 h2 : ℝ} (ha : 0 < alpha) (hg : 0 < gamma)
    (hq : 0 ≤ q) (hh1 : h1 ≤ 1) (hh2 : h2 < 1) : 0 < thresholdHs alpha gamma q h1 h2 :=
  div_pos (sub_pos.mpr hh2) (denom_pos ha hg hq hh1)

/-- Characterization $h_s = 0 \iff h_2 = 1$ under positive clearance parameters. -/
theorem thresholdHs_eq_zero_iff {alpha gamma q h1 h2 : ℝ} (ha : 0 < alpha) (hg : 0 < gamma)
    (hq : 0 ≤ q) (hh1 : h1 ≤ 1) : thresholdHs alpha gamma q h1 h2 = 0 ↔ h2 = 1 := by
  rw [thresholdHs_def, div_eq_zero_iff, sub_eq_zero, or_iff_left (denom_pos ha hg hq hh1).ne']
  exact eq_comm

/-- Nonnegativity of $h_{r1}$ when $\gamma > 0$ and $h_1 \le 1$. -/
theorem thresholdHr1_nonneg {gamma h1 : ℝ} (hg : 0 < gamma) (hh1 : h1 ≤ 1) :
    0 ≤ thresholdHr1 gamma h1 := div_nonneg (sub_nonneg.mpr hh1) hg.le

/-- Strict positivity of $h_{r1}$ when $\gamma > 0$ and $h_1 < 1$. -/
theorem thresholdHr1_pos {gamma h1 : ℝ} (hg : 0 < gamma) (hh1 : h1 < 1) :
    0 < thresholdHr1 gamma h1 := div_pos (sub_pos.mpr hh1) hg

/-- Characterization $h_{r1} = 0 \iff h_1 = 1$ when $\gamma \ne 0$. -/
theorem thresholdHr1_eq_zero_iff {gamma h1 : ℝ} (hg : gamma ≠ 0) :
    thresholdHr1 gamma h1 = 0 ↔ h1 = 1 := by
  rw [thresholdHr1_def, div_eq_zero_iff, sub_eq_zero, or_iff_left hg]; exact eq_comm

/-- Nonnegativity of $h_{r2}$ when $\gamma > 0$ and $h_2 \le 1$. -/
theorem thresholdHr2_nonneg {gamma h2 : ℝ} (hg : 0 < gamma) (hh2 : h2 ≤ 1) :
    0 ≤ thresholdHr2 gamma h2 := div_nonneg (sub_nonneg.mpr hh2) hg.le

/-- Strict positivity of $h_{r2}$ when $\gamma > 0$ and $h_2 < 1$. -/
theorem thresholdHr2_pos {gamma h2 : ℝ} (hg : 0 < gamma) (hh2 : h2 < 1) :
    0 < thresholdHr2 gamma h2 := div_pos (sub_pos.mpr hh2) hg

/-- Characterization $h_{r2} = 0 \iff h_2 = 1$ when $\gamma \ne 0$. -/
theorem thresholdHr2_eq_zero_iff {gamma h2 : ℝ} (hg : gamma ≠ 0) :
    thresholdHr2 gamma h2 = 0 ↔ h2 = 1 := by
  rw [thresholdHr2_def, div_eq_zero_iff, sub_eq_zero, or_iff_left hg]; exact eq_comm

/-- Threshold-parametrized dimensionless AMR vector field on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def amrThresholdField (betas betar alpha gamma q h1 h2 : ℝ) (p : ℝ × ℝ) :
    ℝ × ℝ :=
  let Rr := thresholdRr betar gamma; let Rs := thresholdRs betas alpha gamma q h1
  let hs := thresholdHs alpha gamma q h1 h2; let hr1 := thresholdHr1 gamma h1
  let hr2 := thresholdHr2 gamma h2
  (p.1 * ((gamma * hr2 / hs) * (Rs * (1 - (p.1 + p.2)) - 1 - hs * p.2)),
   gamma * (Rr * p.2 * (1 - (p.1 + p.2)) + hr1 * q * p.1 + hr2 * p.1 * p.2 - p.2))

theorem amrThresholdField_def (betas betar alpha gamma q h1 h2 : ℝ) (p : ℝ × ℝ) :
    amrThresholdField betas betar alpha gamma q h1 h2 p =
      (p.1 * ((gamma * thresholdHr2 gamma h2 / thresholdHs alpha gamma q h1 h2) *
          (thresholdRs betas alpha gamma q h1 * (1 - (p.1 + p.2)) - 1 -
            thresholdHs alpha gamma q h1 h2 * p.2)),
       gamma * (thresholdRr betar gamma * p.2 * (1 - (p.1 + p.2)) +
          thresholdHr1 gamma h1 * q * p.1 + thresholdHr2 gamma h2 * p.1 * p.2 - p.2)) := rfl

@[simp, grind =] theorem amrThresholdField_fst (betas betar alpha gamma q h1 h2 : ℝ) (p : ℝ × ℝ) :
    (amrThresholdField betas betar alpha gamma q h1 h2 p).1 =
      p.1 * ((gamma * thresholdHr2 gamma h2 / thresholdHs alpha gamma q h1 h2) *
        (thresholdRs betas alpha gamma q h1 * (1 - (p.1 + p.2)) - 1 -
          thresholdHs alpha gamma q h1 h2 * p.2)) := rfl

@[simp, grind =] theorem amrThresholdField_snd (betas betar alpha gamma q h1 h2 : ℝ) (p : ℝ × ℝ) :
    (amrThresholdField betas betar alpha gamma q h1 h2 p).2 =
      gamma * (thresholdRr betar gamma * p.2 * (1 - (p.1 + p.2)) +
        thresholdHr1 gamma h1 * q * p.1 + thresholdHr2 gamma h2 * p.1 * p.2 - p.2) := rfl

/-- Unconditional second-component equality between `amrThresholdField` and `amrDimlessField`
when $\gamma \ne 0$. -/
theorem amrThresholdField_snd_eq_amrDimlessField_snd
    {betas betar alpha gamma q h1 h2 : ℝ} (hg : gamma ≠ 0) (p : ℝ × ℝ) :
    (amrThresholdField betas betar alpha gamma q h1 h2 p).2 =
      (amrDimlessField betas betar alpha gamma q h1 h2 p).2 := by
  simp only [amrThresholdField_snd, amrDimlessField_snd, thresholdRr_def, thresholdHr1_def,
    thresholdHr2_def]
  field_simp [hg]

/-- Equivalence of `amrThresholdField` and `amrDimlessField` whenever $\alpha > 0$, $\gamma > 0$,
$q \ge 0$, $h_1 \le 1$, and $h_2 \ne 1$. -/
theorem amrThresholdField_eq_amrDimlessField
    {betas betar alpha gamma q h1 h2 : ℝ} (ha : 0 < alpha) (hg : 0 < gamma)
    (hq : 0 ≤ q) (hh1 : h1 ≤ 1) (hh2 : h2 ≠ 1) (p : ℝ × ℝ) :
    amrThresholdField betas betar alpha gamma q h1 h2 p =
      amrDimlessField betas betar alpha gamma q h1 h2 p := by
  have hD := (denom_pos ha hg hq hh1).ne'; have h12 : 1 - h2 ≠ 0 := sub_ne_zero.mpr (Ne.symm hh2)
  ext
  · simp only [amrThresholdField_fst, amrDimlessField_fst, thresholdRs_def, thresholdHs_def,
      thresholdHr2_def]
    field_simp [hg.ne', hD, h12]; ring
  · exact amrThresholdField_snd_eq_amrDimlessField_snd hg.ne' p

end Thresholds

/-! ## 2. Equilibria, Coexistence Quadratic, and Boundary Analyses -/

section EquilibriaAndCoexistence

/-- Infection-free equilibrium $\mathbf{P}_0 = (0, 0)$. -/
def eqP0 : ℝ × ℝ := (0, 0)

theorem eqP0_def : eqP0 = (0, 0) := rfl

@[simp] theorem amrDimlessField_eqP0 (betas betar alpha gamma q h1 h2 : ℝ) :
    amrDimlessField betas betar alpha gamma q h1 h2 eqP0 = (0, 0) := by ext <;> simp [eqP0]

theorem eqP0_mem_omegaRegion : eqP0 ∈ omegaRegion := zero_mem_omegaRegion

/-- Resistant-only equilibrium $\mathbf{P}_1 = (0, (R_r - 1) / R_r)$. -/
noncomputable def eqP1 (betar gamma : ℝ) : ℝ × ℝ :=
  (0, (thresholdRr betar gamma - 1) / thresholdRr betar gamma)

theorem eqP1_def (betar gamma : ℝ) :
    eqP1 betar gamma = (0, (thresholdRr betar gamma - 1) / thresholdRr betar gamma) := rfl

@[simp, grind =] theorem eqP1_fst (betar gamma : ℝ) : (eqP1 betar gamma).1 = 0 := rfl

@[simp, grind =] theorem eqP1_snd (betar gamma : ℝ) :
    (eqP1 betar gamma).2 = (thresholdRr betar gamma - 1) / thresholdRr betar gamma := rfl

/-- $\mathbf{P}_1$ is an equilibrium of `amrDimlessField` when $\beta_r \ne 0, \gamma \ne 0$. -/
theorem amrDimlessField_eqP1 (betas alpha q h1 h2 : ℝ) {betar gamma : ℝ}
    (hbr : betar ≠ 0) (hg : gamma ≠ 0) :
    amrDimlessField betas betar alpha gamma q h1 h2 (eqP1 betar gamma) = (0, 0) := by
  ext
  · simp [eqP1]
  · simp only [amrDimlessField_snd, eqP1_fst, eqP1_snd, thresholdRr_def]
    field_simp [hbr, hg]; ring

/-- For $\beta_r > 0, \gamma > 0$, $\mathbf{P}_1 \in \Omega$ with $p_2 > 0$ iff $R_r > 1$. -/
theorem eqP1_mem_omegaRegion_and_snd_pos_iff {betar gamma : ℝ} (hbr : 0 < betar) (hg : 0 < gamma) :
    (eqP1 betar gamma ∈ omegaRegion ∧ 0 < (eqP1 betar gamma).2) ↔
      1 < thresholdRr betar gamma := by
  have hRr := thresholdRr_pos hbr hg
  rw [mem_omegaRegion_iff_simplex, eqP1_fst, eqP1_snd, zero_add]
  refine ⟨fun ⟨_, hp⟩ ↦ sub_pos.mp ((div_pos_iff_of_pos_right hRr).mp hp), fun hgt ↦ ?_⟩
  have hp : 0 < (thresholdRr betar gamma - 1) / thresholdRr betar gamma :=
    div_pos (sub_pos.mpr hgt) hRr
  exact ⟨⟨le_rfl, hp.le, (div_le_one hRr).mpr (by linarith)⟩, hp⟩

/-- For $\beta_r > 0, \gamma > 0$, $\mathbf{P}_1 \in \Omega \setminus \{\mathbf{P}_0\}$ iff
$R_r > 1$. -/
theorem eqP1_mem_omegaRegion_and_ne_eqP0_iff {betar gamma : ℝ} (hbr : 0 < betar) (hg : 0 < gamma) :
    (eqP1 betar gamma ∈ omegaRegion ∧ eqP1 betar gamma ≠ eqP0) ↔
      1 < thresholdRr betar gamma := by
  rw [← eqP1_mem_omegaRegion_and_snd_pos_iff hbr hg]
  refine ⟨fun ⟨hm, hne⟩ ↦ ⟨hm, lt_of_le_of_ne (mem_omegaRegion_iff_simplex.mp hm).2.1
    fun h0 ↦ hne (by ext <;> [simp [eqP0]; exact h0.symm])⟩,
    fun ⟨hm, hp⟩ ↦ ⟨hm, fun heq ↦ by
      have h0 := congrArg Prod.snd heq; simp only [eqP0] at h0; linarith⟩⟩

/-- Sensitive-only boundary equilibrium $((R_s - 1) / R_s, 0)$ at $h_1 = 1$. -/
noncomputable def eqPSensitive (betas alpha gamma : ℝ) : ℝ × ℝ :=
  ((thresholdRs betas alpha gamma 0 1 - 1) / thresholdRs betas alpha gamma 0 1, 0)

theorem eqPSensitive_def (betas alpha gamma : ℝ) :
    eqPSensitive betas alpha gamma =
      ((thresholdRs betas alpha gamma 0 1 - 1) / thresholdRs betas alpha gamma 0 1, 0) := rfl

/-- At $h_1 = 1$, `eqPSensitive` is an equilibrium and lies in $\Omega \setminus \{\mathbf{P}_0\}$
iff $R_s > 1$. -/
theorem eqPSensitive_isEquilibrium {betas betar alpha gamma q h2 : ℝ}
    (hbs : 0 < betas) (ha : 0 < alpha) (hg : 0 < gamma) :
    amrDimlessField betas betar alpha gamma q 1 h2 (eqPSensitive betas alpha gamma) = (0, 0) ∧
      ((eqPSensitive betas alpha gamma ∈ omegaRegion ∧
          eqPSensitive betas alpha gamma ≠ eqP0) ↔ 1 < thresholdRs betas alpha gamma q 1) := by
  have hRs1 : thresholdRs betas alpha gamma 0 1 = thresholdRs betas alpha gamma q 1 := by
    simp [thresholdRs]
  have hRs : 0 < thresholdRs betas alpha gamma q 1 :=
    hRs1 ▸ thresholdRs_pos hbs ha hg (q := 0) le_rfl le_rfl
  refine ⟨?_, ?_⟩
  · ext
    · simp only [amrDimlessField_fst, eqPSensitive, thresholdRs_def]
      field_simp [hbs.ne', (add_pos ha hg).ne']; ring
    · simp [eqPSensitive]
  · rw [eqPSensitive_def, hRs1, mem_omegaRegion_iff_simplex, add_zero]
    refine ⟨fun ⟨⟨hx0, _⟩, hne⟩ ↦ sub_pos.mp ((div_pos_iff_of_pos_right hRs).mp
      (lt_of_le_of_ne hx0 fun h0 ↦ hne (by ext <;> [exact h0.symm; simp [eqP0]]))), fun hgt ↦ ?_⟩
    have hx := div_pos (sub_pos.mpr hgt) hRs
    exact ⟨⟨hx.le, le_rfl, (div_le_one hRs).mpr (by linarith)⟩, fun heq ↦ by
      have h0 := congrArg Prod.fst heq; simp only [eqP0] at h0; linarith⟩

/-- Upper bound $y_{\max} = (R_s - 1) / (R_s + h_s)$ for positive coexistence equilibria. -/
noncomputable def yMax (betas alpha gamma q h1 h2 : ℝ) : ℝ :=
  (thresholdRs betas alpha gamma q h1 - 1) /
    (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2)

/-- Susceptible equilibrium coordinate $x(y) = (R_s - 1) / R_s - ((R_s + h_s) / R_s) y$. -/
noncomputable def xFromY (betas alpha gamma q h1 h2 y : ℝ) : ℝ :=
  (thresholdRs betas alpha gamma q h1 - 1) / thresholdRs betas alpha gamma q h1 -
    ((thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) /
      thresholdRs betas alpha gamma q h1) * y

/-- Leading quadratic coefficient $a_2 = h_{r2} (R_s + h_s) - h_s R_r$. -/
noncomputable def quadA2 (betas betar alpha gamma q h1 h2 : ℝ) : ℝ :=
  thresholdHr2 gamma h2 * (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) -
    thresholdHs alpha gamma q h1 h2 * thresholdRr betar gamma

/-- Linear quadratic coefficient $a_1 = h_{r2}(R_s - 1) - h_{r1} q (R_s + h_s) + R_r - R_s$. -/
noncomputable def quadA1 (betas betar alpha gamma q h1 h2 : ℝ) : ℝ :=
  thresholdHr2 gamma h2 * (thresholdRs betas alpha gamma q h1 - 1) -
    thresholdHr1 gamma h1 * q *
      (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) +
    thresholdRr betar gamma - thresholdRs betas alpha gamma q h1

/-- Constant quadratic coefficient $a_0 = h_{r1} q (R_s - 1)$. -/
noncomputable def quadA0 (betas alpha gamma q h1 : ℝ) : ℝ :=
  thresholdHr1 gamma h1 * q * (thresholdRs betas alpha gamma q h1 - 1)

/-- Coexistence quadratic polynomial $p(y) = -a_2 y^2 + a_1 y + a_0$. -/
noncomputable def coexistPoly (betas betar alpha gamma q h1 h2 y : ℝ) : ℝ :=
  -(quadA2 betas betar alpha gamma q h1 h2) * y ^ 2 +
    quadA1 betas betar alpha gamma q h1 h2 * y + quadA0 betas alpha gamma q h1

theorem yMax_def (betas alpha gamma q h1 h2 : ℝ) :
    yMax betas alpha gamma q h1 h2 = (thresholdRs betas alpha gamma q h1 - 1) /
      (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) := rfl

theorem xFromY_def (betas alpha gamma q h1 h2 y : ℝ) :
    xFromY betas alpha gamma q h1 h2 y =
      (thresholdRs betas alpha gamma q h1 - 1) / thresholdRs betas alpha gamma q h1 -
        ((thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) /
          thresholdRs betas alpha gamma q h1) * y := rfl

theorem quadA2_def (betas betar alpha gamma q h1 h2 : ℝ) :
    quadA2 betas betar alpha gamma q h1 h2 = thresholdHr2 gamma h2 *
      (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) -
      thresholdHs alpha gamma q h1 h2 * thresholdRr betar gamma := rfl

theorem quadA1_def (betas betar alpha gamma q h1 h2 : ℝ) :
    quadA1 betas betar alpha gamma q h1 h2 =
      thresholdHr2 gamma h2 * (thresholdRs betas alpha gamma q h1 - 1) -
        thresholdHr1 gamma h1 * q *
          (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) +
        thresholdRr betar gamma - thresholdRs betas alpha gamma q h1 := rfl

theorem quadA0_def (betas alpha gamma q h1 : ℝ) :
    quadA0 betas alpha gamma q h1 =
      thresholdHr1 gamma h1 * q * (thresholdRs betas alpha gamma q h1 - 1) := rfl

theorem coexistPoly_def (betas betar alpha gamma q h1 h2 y : ℝ) :
    coexistPoly betas betar alpha gamma q h1 h2 y =
      -(quadA2 betas betar alpha gamma q h1 h2) * y ^ 2 +
        quadA1 betas betar alpha gamma q h1 h2 * y + quadA0 betas alpha gamma q h1 := rfl

/-- Decomposition $a_2 = \frac{h_{r2}}{\alpha + \gamma + q(1 - h_1)}(\beta_s - \beta_r) +
h_{r2} h_s$. -/
theorem quadA2_eq {betas betar alpha gamma q h1 h2 : ℝ}
    (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 ≤ q) (hh1 : h1 ≤ 1) :
    quadA2 betas betar alpha gamma q h1 h2 =
      thresholdHr2 gamma h2 / (alpha + gamma + q * (1 - h1)) * (betas - betar) +
        thresholdHr2 gamma h2 * thresholdHs alpha gamma q h1 h2 := by
  have hD := (denom_pos ha hg hq hh1).ne'
  simp only [quadA2_def, thresholdHr2_def, thresholdRs_def, thresholdHs_def, thresholdRr_def]
  field_simp [hg.ne', hD]; ring

/-- Positivity $a_2 > 0$ when $\beta_r \le \beta_s$, $h_2 < 1$, and clearance parameters are
positive. -/
theorem quadA2_pos {betas betar alpha gamma q h1 h2 : ℝ} (hbeta : betar ≤ betas)
    (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 ≤ q) (hh1 : h1 ≤ 1) (hh2 : h2 < 1) :
    0 < quadA2 betas betar alpha gamma q h1 h2 := by
  rw [quadA2_eq ha hg hq hh1]
  have hhr2 := thresholdHr2_pos hg hh2; have hhs := thresholdHs_pos ha hg hq hh1 hh2
  linarith [mul_nonneg (div_nonneg hhr2.le (denom_pos ha hg hq hh1).le) (sub_nonneg.mpr hbeta),
    mul_pos hhr2 hhs]

/-- Positivity $a_0 > 0$ when $R_s > 1$, $\gamma > 0$, $q > 0$, and $h_1 < 1$. -/
theorem quadA0_pos {betas alpha gamma q h1 : ℝ} (hg : 0 < gamma) (hq : 0 < q) (hh1 : h1 < 1)
    (hRs : 1 < thresholdRs betas alpha gamma q h1) : 0 < quadA0 betas alpha gamma q h1 :=
  mul_pos (mul_pos (thresholdHr1_pos hg hh1) hq) (sub_pos.mpr hRs)

private lemma xFromY_eq_sub_yMax {betas alpha gamma q h1 h2 y : ℝ}
    (hbs : 0 < betas) (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 ≤ q) (hh1 : h1 ≤ 1)
    (hh2 : h2 ≤ 1) :
    xFromY betas alpha gamma q h1 h2 y =
      (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) *
        (yMax betas alpha gamma q h1 h2 - y) / thresholdRs betas alpha gamma q h1 := by
  have hRs := thresholdRs_pos hbs ha hg hq hh1
  have hhs := thresholdHs_nonneg ha hg hq hh1 hh2
  simp only [xFromY_def, yMax_def]
  field_simp [hRs.ne', (by linarith : thresholdRs betas alpha gamma q h1 +
    thresholdHs alpha gamma q h1 h2 ≠ 0)]

private lemma xFromY_add_eq {betas alpha gamma q h1 h2 y : ℝ}
    (hbs : 0 < betas) (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 ≤ q) (hh1 : h1 ≤ 1) :
    xFromY betas alpha gamma q h1 h2 y + y =
      1 - (1 + thresholdHs alpha gamma q h1 h2 * y) / thresholdRs betas alpha gamma q h1 := by
  have hRs := (thresholdRs_pos hbs ha hg hq hh1).ne'
  simp only [xFromY_def]; field_simp [hRs]; ring

private lemma amrDimlessField_xFromY_fst {betas betar alpha gamma q h1 h2 y : ℝ}
    (hbs : 0 < betas) (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 ≤ q) (hh1 : h1 ≤ 1) :
    (amrDimlessField betas betar alpha gamma q h1 h2 (xFromY betas alpha gamma q h1 h2 y, y)).1 =
      0 := by
  have hD := (denom_pos ha hg hq hh1).ne'
  simp only [amrDimlessField_fst, xFromY_def, thresholdRs_def, thresholdHs_def]
  field_simp [hbs.ne', hD]; ring

private lemma amrDimlessField_xFromY_snd {betas betar alpha gamma q h1 h2 y : ℝ}
    (hbs : 0 < betas) (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 ≤ q) (hh1 : h1 ≤ 1) :
    (amrDimlessField betas betar alpha gamma q h1 h2 (xFromY betas alpha gamma q h1 h2 y, y)).2 =
      (gamma / thresholdRs betas alpha gamma q h1) *
        coexistPoly betas betar alpha gamma q h1 h2 y := by
  have hD := (denom_pos ha hg hq hh1).ne'
  simp only [amrDimlessField_snd, coexistPoly_def, quadA2_def, quadA1_def, quadA0_def,
    xFromY_def, thresholdRr_def, thresholdRs_def, thresholdHs_def, thresholdHr1_def,
    thresholdHr2_def]
  field_simp [hbs.ne', hg.ne', hD]; ring

/-- Closed-form evaluation of `coexistPoly` at $y_{\max}$. -/
theorem coexistPoly_yMax_eq {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 ≤ q)
    (hh1 : h1 ≤ 1) (hh2 : h2 ≤ 1) :
    coexistPoly betas betar alpha gamma q h1 h2 (yMax betas alpha gamma q h1 h2) =
      ((thresholdRs betas alpha gamma q h1 - 1) * thresholdRs betas alpha gamma q h1 /
          (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) ^ 2) *
        (thresholdRr betar gamma * (thresholdHs alpha gamma q h1 h2 + 1) -
          (thresholdHs alpha gamma q h1 h2 + thresholdRs betas alpha gamma q h1)) := by
  have hRs := thresholdRs_pos hbs ha hg hq hh1
  have hhs := thresholdHs_nonneg ha hg hq hh1 hh2
  simp only [coexistPoly_def, yMax_def, quadA2_def, quadA1_def, quadA0_def]
  field_simp [(by linarith : thresholdRs betas alpha gamma q h1 +
    thresholdHs alpha gamma q h1 h2 ≠ 0)]; ring

/-- Sign equivalence $p(y_{\max}) < 0 \iff R_r (h_s + 1) < h_s + R_s$ when $R_s > 1$. -/
theorem coexistPoly_yMax_neg_iff {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 ≤ q)
    (hh1 : h1 ≤ 1) (hh2 : h2 ≤ 1) (hRs : 1 < thresholdRs betas alpha gamma q h1) :
    coexistPoly betas betar alpha gamma q h1 h2 (yMax betas alpha gamma q h1 h2) < 0 ↔
      thresholdRr betar gamma * (thresholdHs alpha gamma q h1 h2 + 1) <
        thresholdHs alpha gamma q h1 h2 + thresholdRs betas alpha gamma q h1 := by
  rw [coexistPoly_yMax_eq hbs ha hg hq hh1 hh2]
  have hRs_pos := thresholdRs_pos hbs ha hg hq hh1
  have hhs := thresholdHs_nonneg ha hg hq hh1 hh2
  have hfac : 0 < (thresholdRs betas alpha gamma q h1 - 1) * thresholdRs betas alpha gamma q h1 /
      (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) ^ 2 := by positivity
  rw [mul_neg_iff, eq_false (not_lt.mpr hfac.le), false_and, or_false, and_iff_right hfac, sub_neg]

/-- Positive quadratic root $y^* = (a_1 + \sqrt{a_1^2 + 4 a_2 a_0}) / (2 a_2)$. -/
noncomputable def yStar (betas betar alpha gamma q h1 h2 : ℝ) : ℝ :=
  let a2 := quadA2 betas betar alpha gamma q h1 h2
  let a1 := quadA1 betas betar alpha gamma q h1 h2
  (a1 + Real.sqrt (a1 ^ 2 + 4 * a2 * quadA0 betas alpha gamma q h1)) / (2 * a2)

/-- Coexistence susceptible equilibrium coordinate $x^* = x(y^*)$. -/
noncomputable def xStar (betas betar alpha gamma q h1 h2 : ℝ) : ℝ :=
  xFromY betas alpha gamma q h1 h2 (yStar betas betar alpha gamma q h1 h2)

/-- Coexistence equilibrium $\mathbf{P}^* = (x^*, y^*)$. -/
noncomputable def eqPStar (betas betar alpha gamma q h1 h2 : ℝ) : ℝ × ℝ :=
  (xStar betas betar alpha gamma q h1 h2, yStar betas betar alpha gamma q h1 h2)

theorem yStar_def (betas betar alpha gamma q h1 h2 : ℝ) :
    yStar betas betar alpha gamma q h1 h2 = (quadA1 betas betar alpha gamma q h1 h2 +
      Real.sqrt (quadA1 betas betar alpha gamma q h1 h2 ^ 2 +
        4 * quadA2 betas betar alpha gamma q h1 h2 * quadA0 betas alpha gamma q h1)) /
      (2 * quadA2 betas betar alpha gamma q h1 h2) := rfl

theorem xStar_def (betas betar alpha gamma q h1 h2 : ℝ) :
    xStar betas betar alpha gamma q h1 h2 =
      xFromY betas alpha gamma q h1 h2 (yStar betas betar alpha gamma q h1 h2) := rfl

theorem eqPStar_def (betas betar alpha gamma q h1 h2 : ℝ) :
    eqPStar betas betar alpha gamma q h1 h2 =
      (xStar betas betar alpha gamma q h1 h2, yStar betas betar alpha gamma q h1 h2) := rfl

@[simp, grind =] theorem eqPStar_fst (betas betar alpha gamma q h1 h2 : ℝ) :
    (eqPStar betas betar alpha gamma q h1 h2).1 = xStar betas betar alpha gamma q h1 h2 := rfl

@[simp, grind =] theorem eqPStar_snd (betas betar alpha gamma q h1 h2 : ℝ) :
    (eqPStar betas betar alpha gamma q h1 h2).2 = yStar betas betar alpha gamma q h1 h2 := rfl

private lemma coexistPoly_factor {betas betar alpha gamma q h1 h2 y : ℝ}
    (ha2 : 0 < quadA2 betas betar alpha gamma q h1 h2)
    (ha0 : 0 ≤ quadA0 betas alpha gamma q h1) :
    let a2 := quadA2 betas betar alpha gamma q h1 h2
    let a1 := quadA1 betas betar alpha gamma q h1 h2
    let s := Real.sqrt (a1 ^ 2 + 4 * a2 * quadA0 betas alpha gamma q h1)
    coexistPoly betas betar alpha gamma q h1 h2 y =
      -a2 * (y - (a1 - s) / (2 * a2)) * (y - yStar betas betar alpha gamma q h1 h2) := by
  intro a2 a1 s
  have hs := Real.sq_sqrt (by nlinarith [sq_nonneg a1] :
    0 ≤ a1 ^ 2 + 4 * a2 * quadA0 betas alpha gamma q h1)
  have h2a : (2 : ℝ) * a2 ≠ 0 := by positivity
  have h4a : (4 : ℝ) * a2 ≠ 0 := by positivity
  have ha2_ne : a2 ≠ 0 := ha2.ne'
  rw [coexistPoly_def, yStar_def]
  change -a2 * y ^ 2 + a1 * y + quadA0 betas alpha gamma q h1 =
    -a2 * (y - (a1 - s) / (2 * a2)) * (y - (a1 + s) / (2 * a2))
  calc -a2 * y ^ 2 + a1 * y + quadA0 betas alpha gamma q h1
      = (-(4 * a2 ^ 2 * y ^ 2) + 4 * a2 * a1 * y + (s ^ 2 - a1 ^ 2)) / (4 * a2) := by
        rw [hs]; field_simp [ha2_ne]; ring
    _ = -a2 * (y - (a1 - s) / (2 * a2)) * (y - (a1 + s) / (2 * a2)) := by
        field_simp [ha2_ne]; ring

private lemma coexistPoly_yStar {betas betar alpha gamma q h1 h2 : ℝ}
    (ha2 : 0 < quadA2 betas betar alpha gamma q h1 h2)
    (ha0 : 0 ≤ quadA0 betas alpha gamma q h1) :
    coexistPoly betas betar alpha gamma q h1 h2 (yStar betas betar alpha gamma q h1 h2) = 0 := by
  rw [coexistPoly_factor ha2 ha0, sub_self, mul_zero]

private lemma yStar_pos_of_pos {betas betar alpha gamma q h1 h2 : ℝ}
    (ha2 : 0 < quadA2 betas betar alpha gamma q h1 h2)
    (_ha0 : 0 ≤ quadA0 betas alpha gamma q h1)
    (hpos : 0 < quadA0 betas alpha gamma q h1 ∨ 0 < quadA1 betas betar alpha gamma q h1 h2) :
    0 < yStar betas betar alpha gamma q h1 h2 := by
  rw [yStar_def]; refine div_pos ?_ (by linarith)
  set a1 := quadA1 betas betar alpha gamma q h1 h2; set a2 := quadA2 betas betar alpha gamma q h1 h2
  rcases hpos with ha0_pos | ha1_pos
  · have hlt : |a1| < Real.sqrt (a1 ^ 2 + 4 * a2 * quadA0 betas alpha gamma q h1) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg a1) (by nlinarith)
    linarith [neg_le_abs a1]
  · linarith [Real.sqrt_nonneg (a1 ^ 2 + 4 * a2 * quadA0 betas alpha gamma q h1)]

private lemma yStar_lt_yMax_iff {betas betar alpha gamma q h1 h2 : ℝ}
    (ha2 : 0 < quadA2 betas betar alpha gamma q h1 h2)
    (ha0 : 0 ≤ quadA0 betas alpha gamma q h1)
    (hyMax : 0 < yMax betas alpha gamma q h1 h2) :
    yStar betas betar alpha gamma q h1 h2 < yMax betas alpha gamma q h1 h2 ↔
      coexistPoly betas betar alpha gamma q h1 h2 (yMax betas alpha gamma q h1 h2) < 0 := by
  rw [coexistPoly_factor ha2 ha0]
  set a1 := quadA1 betas betar alpha gamma q h1 h2; set a2 := quadA2 betas betar alpha gamma q h1 h2
  set s := Real.sqrt (a1 ^ 2 + 4 * a2 * quadA0 betas alpha gamma q h1)
  have hs : a1 ≤ s := (le_abs_self a1).trans
    ((Real.sqrt_sq_eq_abs a1).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith)))
  have hdiv : (a1 - s) / (2 * a2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hpos_fac : 0 < a2 * (yMax betas alpha gamma q h1 h2 - (a1 - s) / (2 * a2)) :=
    mul_pos ha2 (by linarith)
  have heq : -a2 * (yMax betas alpha gamma q h1 h2 - (a1 - s) / (2 * a2)) *
      (yMax betas alpha gamma q h1 h2 - yStar betas betar alpha gamma q h1 h2) =
      -(a2 * (yMax betas alpha gamma q h1 h2 - (a1 - s) / (2 * a2))) *
        (yMax betas alpha gamma q h1 h2 - yStar betas betar alpha gamma q h1 h2) := by ring
  rw [heq, mul_neg_iff, eq_false (not_lt.mpr (neg_neg_of_pos hpos_fac).le), false_and, false_or,
    and_iff_right (neg_neg_of_pos hpos_fac), sub_pos]

private lemma eq_yStar_of_coexistPoly_eq_zero {betas betar alpha gamma q h1 h2 y : ℝ}
    (ha2 : 0 < quadA2 betas betar alpha gamma q h1 h2)
    (ha0 : 0 ≤ quadA0 betas alpha gamma q h1) (ha0_pos : 0 < quadA0 betas alpha gamma q h1)
    (hpoly : coexistPoly betas betar alpha gamma q h1 h2 y = 0) (hy0 : 0 ≤ y) :
    y = yStar betas betar alpha gamma q h1 h2 := by
  rw [coexistPoly_factor ha2 ha0, mul_eq_zero, mul_eq_zero, neg_eq_zero] at hpoly
  rcases hpoly with (hz | hminus) | hplus
  · linarith
  · exfalso
    set a1 := quadA1 betas betar alpha gamma q h1 h2
    set a2 := quadA2 betas betar alpha gamma q h1 h2
    have hlt : |a1| < Real.sqrt (a1 ^ 2 + 4 * a2 * quadA0 betas alpha gamma q h1) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg a1) (by nlinarith)
    have : y < 0 := (sub_eq_zero.mp hminus) ▸
      div_neg_of_neg_of_pos (by linarith [le_abs_self a1]) (by linarith)
    linarith
  · exact sub_eq_zero.mp hplus

private lemma omegaRegion_mem_nhds_of_pos_sum_lt_one {p : ℝ × ℝ}
    (hp1 : 0 < p.1) (hp2 : 0 < p.2) (hsum : p.1 + p.2 < 1) : omegaRegion ∈ 𝓝 p :=
  mem_of_superset (((isOpen_lt continuous_const continuous_fst).inter <|
    (isOpen_lt continuous_const continuous_snd).inter <|
      isOpen_lt (continuous_fst.add continuous_snd) continuous_const).mem_nhds
        ⟨hp1, hp2, hsum⟩) fun _ ⟨h1, h2, hs⟩ ↦ mem_omegaRegion_iff_simplex.mpr ⟨h1.le, h2.le, hs.le⟩

/-- Existence and interior simplex membership of $\mathbf{P}^*$ in Case 1 ($R_s > 1$,
$h_1, h_2 < 1$, $R_r(h_s + 1) < h_s + R_s$, and $\beta_r \le \beta_s$). -/
theorem eqPStar_isEquilibrium_case1 {betas betar alpha gamma q h1 h2 : ℝ}
    (hbs : 0 < betas) (hbeta : betar ≤ betas)
    (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 < q)
    (hh1₁ : h1 < 1) (hh2₁ : h2 < 1)
    (hRs : 1 < thresholdRs betas alpha gamma q h1)
    (hcond : thresholdRr betar gamma * (thresholdHs alpha gamma q h1 h2 + 1) <
      thresholdHs alpha gamma q h1 h2 + thresholdRs betas alpha gamma q h1) :
    amrDimlessField betas betar alpha gamma q h1 h2 (eqPStar betas betar alpha gamma q h1 h2) =
        (0, 0) ∧
      eqPStar betas betar alpha gamma q h1 h2 ∈ omegaRegion ∧
      0 < (eqPStar betas betar alpha gamma q h1 h2).1 ∧
      0 < (eqPStar betas betar alpha gamma q h1 h2).2 ∧
      (eqPStar betas betar alpha gamma q h1 h2).1 +
        (eqPStar betas betar alpha gamma q h1 h2).2 < 1 := by
  have ha2 := quadA2_pos hbeta ha hg hq.le hh1₁.le hh2₁
  have ha0 := quadA0_pos hg hq hh1₁ hRs
  have hy_pos := yStar_pos_of_pos ha2 ha0.le (Or.inl ha0)
  have hRs_pos := thresholdRs_pos hbs ha hg hq.le hh1₁.le
  have hhs_pos := thresholdHs_pos ha hg hq.le hh1₁.le hh2₁
  have hy_lt := (yStar_lt_yMax_iff ha2 ha0.le (div_pos (sub_pos.mpr hRs)
    (add_pos hRs_pos hhs_pos))).mpr
    ((coexistPoly_yMax_neg_iff hbs ha hg hq.le hh1₁.le hh2₁.le hRs).mpr hcond)
  have hx_pos : 0 < xStar betas betar alpha gamma q h1 h2 := by
    rw [xStar_def, xFromY_eq_sub_yMax hbs ha hg hq.le hh1₁.le hh2₁.le]
    exact div_pos (mul_pos (add_pos hRs_pos hhs_pos) (sub_pos.mpr hy_lt)) hRs_pos
  have hsum_lt : xStar betas betar alpha gamma q h1 h2 +
      yStar betas betar alpha gamma q h1 h2 < 1 := by
    rw [xStar_def, xFromY_add_eq hbs ha hg hq.le hh1₁.le]
    have hnum : 0 < 1 + thresholdHs alpha gamma q h1 h2 * yStar betas betar alpha gamma q h1 h2 :=
      by nlinarith
    linarith [div_pos hnum hRs_pos]
  refine ⟨?_, mem_omegaRegion_iff_simplex.mpr ⟨hx_pos.le, hy_pos.le, hsum_lt.le⟩,
    hx_pos, hy_pos, hsum_lt⟩
  ext
  · exact amrDimlessField_xFromY_fst hbs ha hg hq.le hh1₁.le
  · rw [eqPStar_def, xStar_def, amrDimlessField_xFromY_snd hbs ha hg hq.le hh1₁.le,
      coexistPoly_yStar ha2 ha0.le, mul_zero]

/-- Exhaustive equilibrium classification in `omegaRegion` for $h_1, h_2 < 1$ and
$\beta_r \le \beta_s$. -/
theorem amrDimlessField_eq_zero_mem_omegaRegion_iff
    {betas betar alpha gamma q h1 h2 : ℝ} {p : ℝ × ℝ}
    (hbs : 0 < betas) (hbr : 0 < betar) (hbeta : betar ≤ betas)
    (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 < q)
    (hh1₁ : h1 < 1) (hh2₁ : h2 < 1) (hp : p ∈ omegaRegion) :
    amrDimlessField betas betar alpha gamma q h1 h2 p = (0, 0) ↔
      p = eqP0 ∨ (1 < thresholdRr betar gamma ∧ p = eqP1 betar gamma) ∨
        (1 < thresholdRs betas alpha gamma q h1 ∧
          thresholdRr betar gamma * (thresholdHs alpha gamma q h1 h2 + 1) <
            thresholdHs alpha gamma q h1 h2 + thresholdRs betas alpha gamma q h1 ∧
          p = eqPStar betas betar alpha gamma q h1 h2) := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · obtain ⟨hx0, hy0, _⟩ := mem_omegaRegion_iff_simplex.mp hp
    rcases hx0.eq_or_lt with hx_zero | hx_pos
    · rcases hy0.eq_or_lt with hy_zero | hy_pos
      · left; ext <;> [exact hx_zero.symm; exact hy_zero.symm]
      · right; left
        have h2 := congrArg Prod.snd heq
        simp only [amrDimlessField_snd, ← hx_zero, mul_zero, add_zero, zero_add] at h2
        have hfac : betar * (1 - p.2) - gamma = 0 :=
          (mul_eq_zero.mp (by linarith)).resolve_left hy_pos.ne'
        have hp2 : p.2 = (thresholdRr betar gamma - 1) / thresholdRr betar gamma := by
          rw [thresholdRr_def]; field_simp [hbr.ne', hg.ne']; linarith
        have hRr : 1 < thresholdRr betar gamma := by
          rw [hp2] at hy_pos
          exact sub_pos.mp ((div_pos_iff_of_pos_right (thresholdRr_pos hbr hg)).mp hy_pos)
        exact ⟨hRr, by ext <;> [exact hx_zero.symm; exact hp2]⟩
    · right; right
      have hf1 := congrArg Prod.fst heq; simp only [amrDimlessField_fst] at hf1
      have hfac1 : betas * (1 - (p.1 + p.2)) - (alpha + gamma) - (1 - h1) * q -
          (1 - h2) * p.2 = 0 := (mul_eq_zero.mp (by linarith)).resolve_left hx_pos.ne'
      have hD := denom_pos ha hg hq.le hh1₁.le
      have hx_eq : p.1 = xFromY betas alpha gamma q h1 h2 p.2 := by
        simp only [xFromY_def, thresholdRs_def, thresholdHs_def]; field_simp [hbs.ne', hD.ne']
        linarith
      have hRs_pos := thresholdRs_pos hbs ha hg hq.le hh1₁.le
      have hhs_pos := thresholdHs_pos ha hg hq.le hh1₁.le hh2₁
      have hRs_gt : 1 < thresholdRs betas alpha gamma q h1 := by
        have hsub : thresholdRs betas alpha gamma q h1 - 1 =
            thresholdRs betas alpha gamma q h1 * p.1 +
              (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) * p.2 := by
          rw [hx_eq, xFromY_def]; field_simp [hRs_pos.ne']; ring
        nlinarith [mul_pos hRs_pos hx_pos, mul_nonneg (add_pos hRs_pos hhs_pos).le hy0]
      have hf2 := congrArg Prod.snd heq
      have hpeq : p = (xFromY betas alpha gamma q h1 h2 p.2, p.2) := by ext <;> [exact hx_eq; rfl]
      rw [hpeq, amrDimlessField_xFromY_snd hbs ha hg hq.le hh1₁.le, mul_eq_zero] at hf2
      have ha2 := quadA2_pos hbeta ha hg hq.le hh1₁.le hh2₁
      have ha0 := quadA0_pos hg hq hh1₁ hRs_gt
      have hy_star := eq_yStar_of_coexistPoly_eq_zero ha2 ha0.le ha0
        (hf2.resolve_left (div_pos hg hRs_pos).ne') hy0
      have hy_lt : yStar betas betar alpha gamma q h1 h2 < yMax betas alpha gamma q h1 h2 := by
        rw [← hy_star]
        rw [hx_eq, xFromY_eq_sub_yMax hbs ha hg hq.le hh1₁.le hh2₁.le] at hx_pos
        exact sub_pos.mp ((mul_pos_iff_of_pos_left (add_pos hRs_pos hhs_pos)).mp
          ((div_pos_iff_of_pos_right hRs_pos).mp hx_pos))
      refine ⟨hRs_gt, (coexistPoly_yMax_neg_iff hbs ha hg hq.le hh1₁.le hh2₁.le hRs_gt).mp
        ((yStar_lt_yMax_iff ha2 ha0.le (div_pos (sub_pos.mpr hRs_gt)
          (add_pos hRs_pos hhs_pos))).mp hy_lt), ?_⟩
      ext <;> [rw [eqPStar_fst, xStar_def, ← hy_star, hx_eq]; rw [eqPStar_snd, hy_star]]
  · rintro (rfl | ⟨_, rfl⟩ | ⟨hRs, hcond, rfl⟩)
    · exact amrDimlessField_eqP0 _ _ _ _ _ _ _
    · exact amrDimlessField_eqP1 _ _ _ _ _ hbr.ne' hg.ne'
    · exact (eqPStar_isEquilibrium_case1 hbs hbeta ha hg hq hh1₁ hh2₁ hRs hcond).1

/-- Counterexample to the printed Case 2 ($h_1 = 1, 0 < h_2 < 1$) coexistence claim at
$\beta_S = 4, \beta_R = 7/2, \bar{\alpha} = \Lambda = \bar{\gamma} = \bar{q} = a = K = 1$,
$h_1 = 1, h_2 = 1/2$: all stated Case 2 hypotheses hold, yet $\mathbf{P}^* = (-17/2, 8) \notin
\Omega$ and no strictly positive equilibrium exists in $\Omega$. -/
theorem theorem2_case2_counterexample :
    let betaS : ℝ := 4; let betaR : ℝ := 7 / 2; let alphaBar : ℝ := 1; let Lambda : ℝ := 1
    let gammaBar : ℝ := 1; let qBar : ℝ := 1; let a : ℝ := 1; let K : ℝ := 1
    let h1 : ℝ := 1; let h2 : ℝ := 1 / 2
    let betas := dimlessBetaS betaS a K; let betar := dimlessBetaR betaR a K
    let alpha := dimlessAlpha alphaBar Lambda a K; let gamma := dimlessGamma gammaBar a K
    let q := dimlessQ qBar Lambda a K
    0 < betaS ∧ 0 < betaR ∧ betaR ≤ betaS ∧ 0 < alphaBar ∧ 0 < Lambda ∧ 0 < gammaBar ∧
      0 < qBar ∧ 0 < a ∧ 0 < K ∧ 0 < h2 ∧ h2 < 1 ∧
      1 < thresholdRs betas alpha gamma q h1 ∧
      0 < thresholdHr2 gamma h2 * (thresholdRs betas alpha gamma q h1 - 1) +
        thresholdRr betar gamma - thresholdRs betas alpha gamma q h1 ∧
      eqPStar betas betar alpha gamma q h1 h2 = (-17 / 2, 8) ∧
      eqPStar betas betar alpha gamma q h1 h2 ∉ omegaRegion ∧
      ¬ ∃ p ∈ omegaRegion, 0 < p.1 ∧ 0 < p.2 ∧
        amrDimlessField betas betar alpha gamma q h1 h2 p = (0, 0) := by
  intro betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 betas betar alpha gamma q
  have hval : betas = 4 ∧ betar = 7 / 2 ∧ alpha = 1 ∧ gamma = 1 ∧ q = 1 := by
    simp only [betas, betar, alpha, gamma, q, dimlessBetaS_def, dimlessBetaR_def, dimlessAlpha_def,
      dimlessGamma_def, dimlessQ_def, betaS, betaR, alphaBar, Lambda, gammaBar, qBar, a, K]
    norm_num
  rcases hval with ⟨hbs, hbr, hal, hga, hq_eq⟩
  have hRs : thresholdRs betas alpha gamma q h1 = 2 := by
    rw [hbs, hal, hga, hq_eq]; norm_num [thresholdRs, h1]
  have hRr : thresholdRr betar gamma = 7 / 2 := by rw [hbr, hga]; norm_num [thresholdRr]
  have hhs : thresholdHs alpha gamma q h1 h2 = 1 / 4 := by
    rw [hal, hga, hq_eq]; norm_num [thresholdHs, h1, h2]
  have hhr1 : thresholdHr1 gamma h1 = 0 := by rw [hga]; norm_num [thresholdHr1, h1]
  have hhr2 : thresholdHr2 gamma h2 = 1 / 2 := by rw [hga]; norm_num [thresholdHr2, h2]
  have ha2 : quadA2 betas betar alpha gamma q h1 h2 = 1 / 4 := by
    rw [quadA2_def, hhr2, hRs, hhs, hRr]; norm_num
  have ha1 : quadA1 betas betar alpha gamma q h1 h2 = 2 := by
    rw [quadA1_def, hhr2, hRs, hhr1, hhs, hRr, hq_eq]; norm_num
  have ha0 : quadA0 betas alpha gamma q h1 = 0 := by rw [quadA0_def, hhr1]; norm_num
  have hy : yStar betas betar alpha gamma q h1 h2 = 8 := by
    rw [yStar_def, ha2, ha1, ha0, show (2 : ℝ) ^ 2 + 4 * (1 / 4) * 0 = 2 ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hx : xStar betas betar alpha gamma q h1 h2 = -17 / 2 := by
    rw [xStar_def, xFromY_def, hRs, hhs, hy]; norm_num
  have heqP : eqPStar betas betar alpha gamma q h1 h2 = (-17 / 2, 8) := by
    ext <;> [exact hx; exact hy]
  refine ⟨by norm_num [betaS], by norm_num [betaR], by norm_num [betaS, betaR],
    by norm_num [alphaBar], by norm_num [Lambda], by norm_num [gammaBar], by norm_num [qBar],
    by norm_num [a], by norm_num [K], by norm_num [h2], by norm_num [h2],
    by rw [hRs]; norm_num, by rw [hhr2, hRs, hRr]; norm_num, heqP,
    by rw [heqP, mem_omegaRegion_iff_simplex]; norm_num, ?_⟩
  rintro ⟨p, _, hp1, hp2, hf⟩
  have h1c := congrArg Prod.fst hf; have h2c := congrArg Prod.snd hf
  simp only [amrDimlessField_fst, amrDimlessField_snd, hbs, hbr, hal, hga, hq_eq, h1, h2] at h1c h2c
  have heq1 : 4 * (1 - (p.1 + p.2)) - 2 - (1 / 2 : ℝ) * p.2 = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left hp1.ne'
  have heq2 : (7 / 2 : ℝ) * (1 - (p.1 + p.2)) + (1 / 2 : ℝ) * p.1 - 1 = 0 :=
    (mul_eq_zero.mp (by linarith)).resolve_left hp2.ne'
  linarith

/-- Concrete four-equilibria witness at $h_1 = 1$: $\beta_s = 4, \beta_r = 7/4, \alpha = \gamma
= q = 1, h_1 = 1, h_2 = 1/2$ exhibits four distinct equilibria in `omegaRegion`. -/
theorem four_equilibria_h1_eq_one_witness :
    let betas : ℝ := 4; let betar : ℝ := 7 / 4; let alpha : ℝ := 1; let gamma : ℝ := 1
    let q : ℝ := 1; let h1 : ℝ := 1; let h2 : ℝ := 1 / 2
    let f := amrDimlessField betas betar alpha gamma q h1 h2
    let p2 := eqPSensitive betas alpha gamma; let pstar := eqPStar betas betar alpha gamma q h1 h2
    eqP0 ∈ omegaRegion ∧ eqP1 betar gamma ∈ omegaRegion ∧ p2 ∈ omegaRegion ∧
      pstar ∈ omegaRegion ∧ f eqP0 = (0, 0) ∧ f (eqP1 betar gamma) = (0, 0) ∧
      f p2 = (0, 0) ∧ f pstar = (0, 0) ∧
      eqP0 ≠ eqP1 betar gamma ∧ eqP0 ≠ p2 ∧ eqP0 ≠ pstar ∧
      eqP1 betar gamma ≠ p2 ∧ eqP1 betar gamma ≠ pstar ∧ p2 ≠ pstar := by
  intro betas betar alpha gamma q h1 h2 f p2 pstar
  have hRs : thresholdRs betas alpha gamma q h1 = 2 := by
    norm_num [thresholdRs, betas, alpha, gamma, q, h1]
  have hRr : thresholdRr betar gamma = 7 / 4 := by norm_num [thresholdRr, betar, gamma]
  have hhs : thresholdHs alpha gamma q h1 h2 = 1 / 4 := by
    norm_num [thresholdHs, alpha, gamma, q, h1, h2]
  have hhr1 : thresholdHr1 gamma h1 = 0 := by norm_num [thresholdHr1, gamma, h1]
  have hhr2 : thresholdHr2 gamma h2 = 1 / 2 := by norm_num [thresholdHr2, gamma, h2]
  have hp1 : eqP1 betar gamma = (0, 3 / 7) := by rw [eqP1_def, hRr]; norm_num
  have hp2 : p2 = (1 / 2, 0) := by
    simp only [p2, eqPSensitive_def, thresholdRs_def, betas, alpha, gamma]; norm_num
  have ha2 : quadA2 betas betar alpha gamma q h1 h2 = 11 / 16 := by
    rw [quadA2_def, hhr2, hRs, hhs, hRr]; norm_num
  have ha1 : quadA1 betas betar alpha gamma q h1 h2 = 1 / 4 := by
    rw [quadA1_def, hhr2, hRs, hhr1, hhs, hRr]; norm_num
  have ha0 : quadA0 betas alpha gamma q h1 = 0 := by rw [quadA0_def, hhr1]; norm_num
  have hys : yStar betas betar alpha gamma q h1 h2 = 4 / 11 := by
    rw [yStar_def, ha2, ha1, ha0, show (1 / 4 : ℝ) ^ 2 + 4 * (11 / 16) * 0 = (1 / 4) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]; norm_num
  have hxs : xStar betas betar alpha gamma q h1 h2 = 1 / 11 := by
    rw [xStar_def, xFromY_def, hRs, hhs, hys]; norm_num
  have hpstar : pstar = (1 / 11, 4 / 11) := by ext <;> [exact hxs; exact hys]
  rw [hp1, hp2, hpstar]
  refine ⟨eqP0_mem_omegaRegion, by rw [mem_omegaRegion_iff_simplex]; norm_num,
    by rw [mem_omegaRegion_iff_simplex]; norm_num, by rw [mem_omegaRegion_iff_simplex]; norm_num,
    amrDimlessField_eqP0 _ _ _ _ _ _ _,
    by ext <;> simp [f, betas, betar, alpha, gamma, q, h1, h2]; norm_num,
    by ext <;> simp [f, betas, alpha, gamma, q, h1, h2]; norm_num,
    by ext <;> simp [f, betas, betar, alpha, gamma, q, h1, h2]; all_goals norm_num, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have hf := congrArg Prod.fst h <;> have hs := congrArg Prod.snd h <;>
    simp only [eqP0] at hf hs <;> (try norm_num at hf); norm_num at hs

/-- Exact coexistence characterization at $h_1 = 1$, $h_2 < 1$: $\mathbf{P}^*$ is a strictly
positive equilibrium in $\Omega$ iff $R_s > 1$, $h_{r2}(R_s - 1) + R_r - R_s > 0$, and
$R_r (h_s + 1) < h_s + R_s$. -/
theorem eqPStar_case2_iff {betas betar alpha gamma q h2 : ℝ}
    (hbs : 0 < betas) (hbeta : betar ≤ betas)
    (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 < q) (hh2₁ : h2 < 1) :
    (amrDimlessField betas betar alpha gamma q 1 h2 (eqPStar betas betar alpha gamma q 1 h2) =
        (0, 0) ∧
      eqPStar betas betar alpha gamma q 1 h2 ∈ omegaRegion ∧
      0 < (eqPStar betas betar alpha gamma q 1 h2).1 ∧
      0 < (eqPStar betas betar alpha gamma q 1 h2).2) ↔
      1 < thresholdRs betas alpha gamma q 1 ∧
      0 < thresholdHr2 gamma h2 * (thresholdRs betas alpha gamma q 1 - 1) +
        thresholdRr betar gamma - thresholdRs betas alpha gamma q 1 ∧
      thresholdRr betar gamma * (thresholdHs alpha gamma q 1 h2 + 1) <
        thresholdHs alpha gamma q 1 h2 + thresholdRs betas alpha gamma q 1 := by
  have ha2 := quadA2_pos hbeta ha hg hq.le le_rfl hh2₁
  have ha0 : quadA0 betas alpha gamma q 1 = 0 := by simp [quadA0_def, thresholdHr1_def]
  have ha1_eq : quadA1 betas betar alpha gamma q 1 h2 =
      thresholdHr2 gamma h2 * (thresholdRs betas alpha gamma q 1 - 1) +
        thresholdRr betar gamma - thresholdRs betas alpha gamma q 1 := by
    simp [quadA1_def, thresholdHr1_def]
  have hRs_pos := thresholdRs_pos hbs ha hg hq.le le_rfl
  have hhs_pos := thresholdHs_pos ha hg hq.le le_rfl hh2₁
  constructor
  · rintro ⟨_, _, hx_pos, hy_pos⟩
    have ha1_pos : 0 < quadA1 betas betar alpha gamma q 1 h2 := by
      by_contra hle; push Not at hle
      have h0 : yStar betas betar alpha gamma q 1 h2 = 0 := by
        rw [yStar_def, ha0, mul_zero, add_zero, Real.sqrt_sq_eq_abs, abs_of_nonpos hle]; ring
      rw [eqPStar_snd, h0] at hy_pos; exact lt_irrefl 0 hy_pos
    have hRs_gt : 1 < thresholdRs betas alpha gamma q 1 := by
      rw [eqPStar_fst, xStar_def, xFromY_def] at hx_pos
      have hy' : 0 < yStar betas betar alpha gamma q 1 h2 := by simpa [eqPStar_snd] using hy_pos
      have hm := mul_pos (div_pos (add_pos hRs_pos hhs_pos) hRs_pos) hy'
      exact sub_pos.mp ((div_pos_iff_of_pos_right hRs_pos).mp (by linarith))
    have hy_lt : yStar betas betar alpha gamma q 1 h2 < yMax betas alpha gamma q 1 h2 := by
      rw [eqPStar_fst, xStar_def, xFromY_eq_sub_yMax hbs ha hg hq.le le_rfl hh2₁.le] at hx_pos
      exact sub_pos.mp ((mul_pos_iff_of_pos_left (add_pos hRs_pos hhs_pos)).mp
        ((div_pos_iff_of_pos_right hRs_pos).mp hx_pos))
    exact ⟨hRs_gt, ha1_eq ▸ ha1_pos, (coexistPoly_yMax_neg_iff hbs ha hg hq.le le_rfl hh2₁.le
      hRs_gt).mp ((yStar_lt_yMax_iff ha2 ha0.ge (div_pos (sub_pos.mpr hRs_gt)
        (add_pos hRs_pos hhs_pos))).mp hy_lt)⟩
  · rintro ⟨hRs, ha1_gt, hcond⟩
    have hy_pos := yStar_pos_of_pos ha2 ha0.ge (Or.inr (ha1_eq ▸ ha1_gt))
    have hy_lt := (yStar_lt_yMax_iff ha2 ha0.ge (div_pos (sub_pos.mpr hRs)
      (add_pos hRs_pos hhs_pos))).mpr
      ((coexistPoly_yMax_neg_iff hbs ha hg hq.le le_rfl hh2₁.le hRs).mpr hcond)
    have hx_pos : 0 < xStar betas betar alpha gamma q 1 h2 := by
      rw [xStar_def, xFromY_eq_sub_yMax hbs ha hg hq.le le_rfl hh2₁.le]
      exact div_pos (mul_pos (add_pos hRs_pos hhs_pos) (sub_pos.mpr hy_lt)) hRs_pos
    have hsum_le : xStar betas betar alpha gamma q 1 h2 +
        yStar betas betar alpha gamma q 1 h2 ≤ 1 := by
      rw [xStar_def, xFromY_add_eq hbs ha hg hq.le le_rfl]
      have : 0 ≤ (1 + thresholdHs alpha gamma q 1 h2 * yStar betas betar alpha gamma q 1 h2) /
          thresholdRs betas alpha gamma q 1 := by positivity
      linarith
    refine ⟨?_, mem_omegaRegion_iff_simplex.mpr ⟨hx_pos.le, hy_pos.le, hsum_le⟩, hx_pos, hy_pos⟩
    ext
    · exact amrDimlessField_xFromY_fst hbs ha hg hq.le le_rfl
    · rw [eqPStar_def, xStar_def, amrDimlessField_xFromY_snd hbs ha hg hq.le le_rfl,
        coexistPoly_yStar ha2 ha0.ge, mul_zero]

/-- Counterexample to the printed $h_2 = 1$ coexistence clause: for $\beta_S = 5, \beta_R = 9/2$,
$\bar{\alpha} = 2$, $\Lambda = \bar{\gamma} = \bar{q} = a = K = 1$, $h_1 = 1/2$, $h_2 = 1$, all
stated $h_2 = 1$ conditions hold, yet $(x(a_0/a_1), a_0/a_1)$ is not an equilibrium and no
equilibrium in $\Omega$ with $x > 0$ exists. -/
theorem theorem2_h2_eq_one_counterexample :
    let betaS : ℝ := 5; let betaR : ℝ := 9 / 2; let alphaBar : ℝ := 2; let Lambda : ℝ := 1
    let gammaBar : ℝ := 1; let qBar : ℝ := 1; let a : ℝ := 1; let K : ℝ := 1
    let h1 : ℝ := 1 / 2; let h2 : ℝ := 1
    let betas := dimlessBetaS betaS a K; let betar := dimlessBetaR betaR a K
    let alpha := dimlessAlpha alphaBar Lambda a K; let gamma := dimlessGamma gammaBar a K
    let q := dimlessQ qBar Lambda a K
    let yCand := quadA0 betas alpha gamma q h1 / quadA1 betas betar alpha gamma q h1 h2
    0 < betaS ∧ 0 < betaR ∧ betaR ≤ betaS ∧ 0 < alphaBar ∧ 0 < Lambda ∧ 0 < gammaBar ∧
      0 < qBar ∧ 0 < a ∧ 0 < K ∧ 0 < h1 ∧ h1 < 1 ∧
      1 < thresholdRs betas alpha gamma q h1 ∧
      0 < -thresholdHr1 gamma h1 * q *
          (thresholdRs betas alpha gamma q h1 + thresholdHs alpha gamma q h1 h2) +
        thresholdRr betar gamma - thresholdRs betas alpha gamma q h1 ∧
      amrDimlessField betas betar alpha gamma q h1 h2
        (xFromY betas alpha gamma q h1 h2 yCand, yCand) ≠ (0, 0) ∧
      ¬ ∃ p ∈ omegaRegion, 0 < p.1 ∧
        amrDimlessField betas betar alpha gamma q h1 h2 p = (0, 0) := by
  intro betaS betaR alphaBar Lambda gammaBar qBar a K h1 h2 betas betar alpha gamma q yCand
  have hval : betas = 5 ∧ betar = 9 / 2 ∧ alpha = 2 ∧ gamma = 1 ∧ q = 1 := by
    simp only [betas, betar, alpha, gamma, q, dimlessBetaS_def, dimlessBetaR_def, dimlessAlpha_def,
      dimlessGamma_def, dimlessQ_def, betaS, betaR, alphaBar, Lambda, gammaBar, qBar, a, K]
    norm_num
  rcases hval with ⟨hbs, hbr, hal, hga, hq_eq⟩
  have hRs : thresholdRs betas alpha gamma q h1 = 10 / 7 := by
    rw [hbs, hal, hga, hq_eq]; norm_num [thresholdRs, h1]
  have hRr : thresholdRr betar gamma = 9 / 2 := by rw [hbr, hga]; norm_num [thresholdRr]
  have hhs : thresholdHs alpha gamma q h1 h2 = 0 := by
    rw [hal, hga, hq_eq]; norm_num [thresholdHs, h1, h2]
  have hhr1 : thresholdHr1 gamma h1 = 1 / 2 := by rw [hga]; norm_num [thresholdHr1, h1]
  have hhr2 : thresholdHr2 gamma h2 = 0 := by rw [hga]; norm_num [thresholdHr2, h2]
  have ha2 : quadA2 betas betar alpha gamma q h1 h2 = 0 := by
    rw [quadA2_def, hhr2, hhs]; norm_num
  have ha1 : quadA1 betas betar alpha gamma q h1 h2 = 33 / 14 := by
    rw [quadA1_def, hhr2, hhr1, hRs, hhs, hRr, hq_eq]; norm_num
  have ha0 : quadA0 betas alpha gamma q h1 = 3 / 14 := by
    rw [quadA0_def, hhr1, hRs, hq_eq]; norm_num
  have hyCand : yCand = 1 / 11 := by simp only [yCand, ha0, ha1]; norm_num
  refine ⟨by norm_num [betaS], by norm_num [betaR], by norm_num [betaS, betaR],
    by norm_num [alphaBar], by norm_num [Lambda], by norm_num [gammaBar], by norm_num [qBar],
    by norm_num [a], by norm_num [K], by norm_num [h1], by norm_num [h1],
    by rw [hRs]; norm_num, by rw [hhr1, hRs, hhs, hRr, hq_eq]; norm_num, ?_, ?_⟩
  · intro heq
    have h2c := congrArg Prod.snd heq
    rw [amrDimlessField_xFromY_snd (by linarith) (by linarith) (by linarith) (by linarith)
      (by norm_num [h1]), coexistPoly_def, ha2, ha1, ha0, hyCand, hRs, hga] at h2c
    norm_num at h2c
  · rintro ⟨p, hp, hp1, heq⟩
    have hy0 := (mem_omegaRegion_iff_simplex.mp hp).2.1
    have h1c := congrArg Prod.fst heq; have h2c := congrArg Prod.snd heq
    simp only [amrDimlessField_fst, amrDimlessField_snd, hbs, hbr, hal, hga, hq_eq, h1, h2]
      at h1c h2c
    have hsum : p.1 + p.2 = 3 / 10 := by
      have : p.1 * (5 * (1 - (p.1 + p.2)) - 3 - (1 / 2 : ℝ)) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left hp1.ne']
    have hmul : 9 / 2 * p.2 * (1 - (p.1 + p.2)) + 1 / 2 * p.1 - p.2 = 0 := by linarith
    rw [hsum] at hmul; linarith

/-- Exact boundary characterization at $h_2 = 1$: under $h_1 < 1$ and $R_s > 1$, an equilibrium in
$\Omega$ with $x > 0$ exists iff $R_r < R_s$, uniquely given by $(x(-a_0 / a_1), -a_0 / a_1)$ with
$p_2 > 0$. -/
theorem coexistence_h2_eq_one_iff {betas betar alpha gamma q h1 : ℝ}
    (hbs : 0 < betas) (ha : 0 < alpha) (hg : 0 < gamma) (hq : 0 < q)
    (hh1₁ : h1 < 1) (hRs : 1 < thresholdRs betas alpha gamma q h1) :
    (∃ p ∈ omegaRegion, 0 < p.1 ∧ amrDimlessField betas betar alpha gamma q h1 1 p = (0, 0)) ↔
      thresholdRr betar gamma < thresholdRs betas alpha gamma q h1 ∧
      let ystar := -quadA0 betas alpha gamma q h1 / quadA1 betas betar alpha gamma q h1 1
      let pstar := (xFromY betas alpha gamma q h1 1 ystar, ystar)
      pstar ∈ omegaRegion ∧ 0 < pstar.1 ∧ 0 < pstar.2 ∧
        amrDimlessField betas betar alpha gamma q h1 1 pstar = (0, 0) ∧
        ∀ p ∈ omegaRegion, 0 < p.1 →
          amrDimlessField betas betar alpha gamma q h1 1 p = (0, 0) → p = pstar := by
  have hD := denom_pos ha hg hq.le hh1₁.le
  have hRs_pos := thresholdRs_pos hbs ha hg hq.le hh1₁.le
  have hhs0 : thresholdHs alpha gamma q h1 1 = 0 := by simp [thresholdHs_def]
  have hhr20 : thresholdHr2 gamma 1 = 0 := by simp [thresholdHr2_def]
  have ha20 : quadA2 betas betar alpha gamma q h1 1 = 0 := by rw [quadA2_def, hhr20, hhs0]; ring
  have ha0_pos := quadA0_pos hg hq hh1₁ hRs
  have ha1_eq : quadA1 betas betar alpha gamma q h1 1 =
      -(thresholdHr1 gamma h1 * q * thresholdRs betas alpha gamma q h1) +
        (thresholdRr betar gamma - thresholdRs betas alpha gamma q h1) := by
    rw [quadA1_def, hhr20, hhs0]; ring
  have hroot : ∀ p ∈ omegaRegion, 0 < p.1 →
      amrDimlessField betas betar alpha gamma q h1 1 p = (0, 0) →
      quadA1 betas betar alpha gamma q h1 1 * p.2 + quadA0 betas alpha gamma q h1 = 0 ∧
        p.1 = xFromY betas alpha gamma q h1 1 p.2 := by
    intro p _ hp1 heq
    have hf1 := congrArg Prod.fst heq; simp only [amrDimlessField_fst, sub_self, zero_mul, sub_zero]
      at hf1
    have hfac : betas * (1 - (p.1 + p.2)) - (alpha + gamma) - (1 - h1) * q = 0 :=
      (mul_eq_zero.mp (by linarith)).resolve_left hp1.ne'
    have hx : p.1 = xFromY betas alpha gamma q h1 1 p.2 := by
      simp only [xFromY_def, thresholdRs_def, hhs0, add_zero]; field_simp [hbs.ne', hD.ne']
      linarith
    have hf2 := congrArg Prod.snd heq
    rw [show p = (xFromY betas alpha gamma q h1 1 p.2, p.2) from by ext <;> [exact hx; rfl],
      amrDimlessField_xFromY_snd hbs ha hg hq.le hh1₁.le, coexistPoly_def, ha20, neg_zero,
      zero_mul, zero_add, mul_eq_zero] at hf2
    exact ⟨hf2.resolve_left (div_pos hg hRs_pos).ne', hx⟩
  refine ⟨?_, fun ⟨_, hm, hx, _, heq, _⟩ ↦ ⟨_, hm, hx, heq⟩⟩
  rintro ⟨p, hp, hp1, heq⟩
  obtain ⟨hlin, hx⟩ := hroot p hp hp1 heq
  have ha1_neg : quadA1 betas betar alpha gamma q h1 1 < 0 := by
    by_contra hnn; push Not at hnn
    linarith [mul_nonneg hnn (mem_omegaRegion_iff_simplex.mp hp).2.1, ha0_pos]
  have hpy : p.2 = -quadA0 betas alpha gamma q h1 / quadA1 betas betar alpha gamma q h1 1 :=
    eq_div_of_mul_eq ha1_neg.ne (by linarith)
  have hlt_ymax : p.2 < yMax betas alpha gamma q h1 1 := by
    rw [hx, xFromY_eq_sub_yMax hbs ha hg hq.le hh1₁.le le_rfl] at hp1
    have := (div_pos_iff_of_pos_right hRs_pos).mp hp1; rw [hhs0, add_zero] at this
    exact sub_pos.mp ((mul_pos_iff_of_pos_left hRs_pos).mp this)
  have hRr_lt : thresholdRr betar gamma < thresholdRs betas alpha gamma q h1 := by
    rw [hpy, yMax_def, hhs0, add_zero] at hlt_ymax
    have hmul := mul_lt_mul_of_pos_right hlt_ymax (mul_pos (neg_pos.mpr ha1_neg) hRs_pos)
    have h2 : quadA0 betas alpha gamma q h1 * thresholdRs betas alpha gamma q h1 <
        -(quadA1 betas betar alpha gamma q h1 1) * (thresholdRs betas alpha gamma q h1 - 1) := by
      calc quadA0 betas alpha gamma q h1 * thresholdRs betas alpha gamma q h1
          = (-quadA0 betas alpha gamma q h1 / quadA1 betas betar alpha gamma q h1 1) *
              (-quadA1 betas betar alpha gamma q h1 1 * thresholdRs betas alpha gamma q h1) := by
            field_simp [ha1_neg.ne]
        _ < (thresholdRs betas alpha gamma q h1 - 1) / thresholdRs betas alpha gamma q h1 *
              (-quadA1 betas betar alpha gamma q h1 1 * thresholdRs betas alpha gamma q h1) := hmul
        _ = -(quadA1 betas betar alpha gamma q h1 1) *
              (thresholdRs betas alpha gamma q h1 - 1) := by field_simp [hRs_pos.ne']
    rw [quadA0_def, ha1_eq] at h2
    exact sub_pos.mp (pos_of_mul_pos_left (by linarith) (sub_pos.mpr hRs).le)
  have hpeq : p = (xFromY betas alpha gamma q h1 1
        (-quadA0 betas alpha gamma q h1 / quadA1 betas betar alpha gamma q h1 1),
      -quadA0 betas alpha gamma q h1 / quadA1 betas betar alpha gamma q h1 1) := by
    ext <;> [rw [hx, hpy]; exact hpy]
  refine ⟨hRr_lt, ?_⟩
  have hpy_pos : 0 < -quadA0 betas alpha gamma q h1 / quadA1 betas betar alpha gamma q h1 1 :=
    div_pos_of_neg_of_neg (neg_neg_of_pos ha0_pos) ha1_neg
  change (xFromY betas alpha gamma q h1 1
      (-quadA0 betas alpha gamma q h1 / quadA1 betas betar alpha gamma q h1 1),
    -quadA0 betas alpha gamma q h1 / quadA1 betas betar alpha gamma q h1 1) ∈ omegaRegion ∧ _
  rw [← hpeq]
  refine ⟨hp, hp1, hpy ▸ hpy_pos, heq, fun qpt hqm hq1 hq_eq ↦ ?_⟩
  obtain ⟨_, hxq⟩ := hroot qpt hqm hq1 hq_eq
  have hqy : qpt.2 = -quadA0 betas alpha gamma q h1 / quadA1 betas betar alpha gamma q h1 1 :=
    eq_div_of_mul_eq ha1_neg.ne (by linarith)
  ext <;> [rw [hxq, hqy, ← hpy, ← hx]; rw [hqy, ← hpy]]

end EquilibriaAndCoexistence

end Papers.arxiv_2302_02280

end
