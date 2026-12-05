module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chami Kariyapperuma, Kushani De Silva,
   "Bilingualism beyond a transitional state and its societal stability", arXiv:2306.09041
   (v1), https://arxiv.org/abs/2306.09041v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09041.Foundations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Equilibria and Simplex Classification of the Bilingual Competition Model

This module formalizes the seven equilibria $E_1, \dots, E_7$ listed in Section 4
(`LD_preprint.tex`, ), their membership in the probability simplex $\Delta_2$,
uniqueness of the interior equilibrium $E_7$, classification of all equilibria on $\Delta_2$, and
the $\dot b = 0$ nullcline equation in Section 4.2 (`LD_preprint.tex`, line 371):

1. **The seven equilibria** (`eqE1`, `eqE2`, `eqE3`, `eqE4`, `eqE5`, `eqE6`, `eqE7`):
   all seven equilibria belong to the closed simplex $\Delta_2$, $E_7$ lies in the open
   simplex $\Delta_2^\circ$, and every equilibrium satisfies `vecField p E_k = 0` (`vecField_eqE1`,
   `vecField_eqE2`, `vecField_eqE3`, `vecField_eqE4`, `vecField_eqE5`, `vecField_eqE6`,
   `vecField_eqE7`).
2. **Uniqueness, classification, and the $\dot b = 0$ nullcline**:
   when $\alpha - \beta \ne 1$, $E_7$ is the unique point in the open simplex $\Delta_2^\circ$
   at which `vecField p x = 0` (`interior_equilibrium_unique`), and when $\alpha - \beta = 1$, no
   interior equilibrium exists unless $s_{M_1} = s_B = s_{M_2}$
   (`no_interior_equilibrium_at_threshold`). All equilibria on $\Delta_2$ are classified in
   `simplex_equilibrium_classification`, and `rhsB_eq_zero_iff_of_openSimplex` characterizes the
   interior $\dot b = 0$ nullcline.

Monotonicity in $s_B$ and $\alpha - \beta \to 1^-$ limiting behavior are formalized in
`Papers.arxiv_2306_09041.EquilibriumAsymptotics`.

## Source correspondence

- `LD_preprint.tex` (`arXiv:2306.09041v1`):
  - Section 4, : `Papers.arxiv_2306_09041.eqE1`–`eqE7`,
    `Papers.arxiv_2306_09041.vecField_eqE1`–`vecField_eqE7`,
    `Papers.arxiv_2306_09041.interior_equilibrium_unique`,
    `Papers.arxiv_2306_09041.no_interior_equilibrium_at_threshold`,
    `Papers.arxiv_2306_09041.simplex_equilibrium_classification`.
  - Section 4.2, line 371 ($\dot b = 0$ nullcline):
    `Papers.arxiv_2306_09041.rhsB_eq_zero_iff_of_openSimplex`.
-/

public section

namespace Papers.arxiv_2306_09041

open Set

/-! ### 1. The Exponent $\delta$ and the Seven Equilibria -/

section EquilibriaDefs

/-- The trade-off exponent $\delta = 1 / (-\alpha + \beta + 1)$. -/
@[expose] noncomputable def deltaExp (p : ModelParams) : ℝ := 1 / (-p.alpha + p.beta + 1)

theorem deltaExp_def (p : ModelParams) : deltaExp p = 1 / (-p.alpha + p.beta + 1) := rfl

/-- When $\alpha - \beta < 1$, the exponent $\delta$ is strictly positive. -/
theorem deltaExp_pos {p : ModelParams} (h : p.alpha - p.beta < 1) : 0 < deltaExp p := by
  rw [deltaExp_def]
  exact div_pos one_pos (by linarith)

/-- When $\alpha - \beta > 1$, the exponent $\delta$ is strictly negative. -/
theorem deltaExp_neg {p : ModelParams} (h : 1 < p.alpha - p.beta) : deltaExp p < 0 := by
  rw [deltaExp_def]
  exact div_neg_of_pos_of_neg one_pos (by linarith)

/-- When $\alpha - \beta \ne 1$, the exponent $\delta$ is nonzero. -/
theorem deltaExp_ne_zero {p : ModelParams} (h : p.alpha - p.beta ≠ 1) : deltaExp p ≠ 0 := by
  rw [deltaExp_def, one_div]
  exact inv_ne_zero fun heq ↦ h (by linarith)

/-- When $\alpha - \beta \ne 1$, $(-\alpha + \beta + 1) \cdot \delta = 1$. -/
theorem mul_deltaExp_eq_one {p : ModelParams} (h : p.alpha - p.beta ≠ 1) :
    (-p.alpha + p.beta + 1) * deltaExp p = 1 := by
  rw [deltaExp_def]
  have hne : -p.alpha + p.beta + 1 ≠ 0 := fun heq ↦ h (by linarith)
  exact mul_one_div_cancel hne

/-- Equilibrium $E_1 = (1, 0, 0)$ (monolingual $M_1$ dominance). -/
@[expose] def eqE1 : Fin 3 → ℝ := ![1, 0, 0]

/-- Equilibrium $E_2 = (0, 1, 0)$ (monolingual $M_2$ dominance). -/
@[expose] def eqE2 : Fin 3 → ℝ := ![0, 1, 0]

/-- Equilibrium $E_3 = (0, 0, 1)$ (purely bilingual society). -/
@[expose] def eqE3 : Fin 3 → ℝ := ![0, 0, 1]

/-- Equilibrium family $E_4(m_1^*) = (m_1^*, 1 - m_1^*, 0)$ (bilingual extinction). -/
@[expose] def eqE4 (m₁ : ℝ) : Fin 3 → ℝ := ![m₁, 1 - m₁, 0]

/-- Equilibrium $E_5$ (monolingual $M_2$ extinction, $m_2^* = 0$). -/
@[expose] noncomputable def eqE5 (p : ModelParams) : Fin 3 → ℝ :=
  let r₁ := (p.sM1 / p.sB) ^ deltaExp p
  ![r₁ / (1 + r₁), 0, 1 / (1 + r₁)]

/-- Equilibrium $E_6$ (monolingual $M_1$ extinction, $m_1^* = 0$). -/
@[expose] noncomputable def eqE6 (p : ModelParams) : Fin 3 → ℝ :=
  let r₂ := (p.sM2 / p.sB) ^ deltaExp p
  ![0, r₂ / (1 + r₂), 1 / (1 + r₂)]

/-- Interior coexistence equilibrium $E_7$. -/
@[expose] noncomputable def eqE7 (p : ModelParams) : Fin 3 → ℝ :=
  let r₁ := (p.sM1 / p.sB) ^ deltaExp p
  let r₂ := (p.sM2 / p.sB) ^ deltaExp p
  let d := 1 + r₁ + r₂
  ![r₁ / d, r₂ / d, 1 / d]

theorem eqE1_def : eqE1 = ![1, 0, 0] := rfl
theorem eqE2_def : eqE2 = ![0, 1, 0] := rfl
theorem eqE3_def : eqE3 = ![0, 0, 1] := rfl
theorem eqE4_def (m₁ : ℝ) : eqE4 m₁ = ![m₁, 1 - m₁, 0] := rfl

theorem eqE5_def (p : ModelParams) :
    eqE5 p = ![((p.sM1 / p.sB) ^ deltaExp p) / (1 + (p.sM1 / p.sB) ^ deltaExp p), 0,
      1 / (1 + (p.sM1 / p.sB) ^ deltaExp p)] := rfl

theorem eqE6_def (p : ModelParams) :
    eqE6 p = ![0, ((p.sM2 / p.sB) ^ deltaExp p) / (1 + (p.sM2 / p.sB) ^ deltaExp p),
      1 / (1 + (p.sM2 / p.sB) ^ deltaExp p)] := rfl

theorem eqE7_def (p : ModelParams) :
    eqE7 p =
      ![((p.sM1 / p.sB) ^ deltaExp p) /
          (1 + (p.sM1 / p.sB) ^ deltaExp p + (p.sM2 / p.sB) ^ deltaExp p),
        ((p.sM2 / p.sB) ^ deltaExp p) /
          (1 + (p.sM1 / p.sB) ^ deltaExp p + (p.sM2 / p.sB) ^ deltaExp p),
        1 / (1 + (p.sM1 / p.sB) ^ deltaExp p + (p.sM2 / p.sB) ^ deltaExp p)] := rfl

@[simp, grind =] theorem eqE1_zero : eqE1 0 = 1 := rfl
@[simp, grind =] theorem eqE1_one : eqE1 1 = 0 := rfl
@[simp, grind =] theorem eqE1_two : eqE1 2 = 0 := rfl
@[simp, grind =] theorem eqE2_zero : eqE2 0 = 0 := rfl
@[simp, grind =] theorem eqE2_one : eqE2 1 = 1 := rfl
@[simp, grind =] theorem eqE2_two : eqE2 2 = 0 := rfl
@[simp, grind =] theorem eqE3_zero : eqE3 0 = 0 := rfl
@[simp, grind =] theorem eqE3_one : eqE3 1 = 0 := rfl
@[simp, grind =] theorem eqE3_two : eqE3 2 = 1 := rfl
@[simp, grind =] theorem eqE4_zero (m₁ : ℝ) : eqE4 m₁ 0 = m₁ := rfl
@[simp, grind =] theorem eqE4_one (m₁ : ℝ) : eqE4 m₁ 1 = 1 - m₁ := rfl
@[simp, grind =] theorem eqE4_two (m₁ : ℝ) : eqE4 m₁ 2 = 0 := rfl

/-- The $M_1$-monolingual equilibrium $E_1 = (1, 0, 0)$ lies in `simplex`. -/
theorem eqE1_mem_simplex : eqE1 ∈ simplex := by
  simp only [mem_simplex_iff, eqE1_zero, eqE1_one, eqE1_two]
  norm_num

/-- The $M_2$-monolingual equilibrium $E_2 = (0, 1, 0)$ lies in `simplex`. -/
theorem eqE2_mem_simplex : eqE2 ∈ simplex := by
  simp only [mem_simplex_iff, eqE2_zero, eqE2_one, eqE2_two]
  norm_num

/-- The purely bilingual equilibrium $E_3 = (0, 0, 1)$ lies in `simplex`. -/
theorem eqE3_mem_simplex : eqE3 ∈ simplex := by
  simp only [mem_simplex_iff, eqE3_zero, eqE3_one, eqE3_two]
  norm_num

/-- Every bilingual-extinction point $E_4(m_1^*)$ with $m_1^* \in [0, 1]$ lies in `simplex`. -/
theorem eqE4_mem_simplex {m₁ : ℝ} (hm₁ : m₁ ∈ Icc (0 : ℝ) 1) : eqE4 m₁ ∈ simplex := by
  simp only [mem_simplex_iff, eqE4_zero, eqE4_one, eqE4_two]
  refine ⟨hm₁.1, sub_nonneg.mpr hm₁.2, le_rfl, by ring⟩

/-- The $M_2$-extinction boundary equilibrium $E_5$ lies in `simplex`. -/
theorem eqE5_mem_simplex (p : ModelParams) : eqE5 p ∈ simplex := by
  have hr₁ : 0 < (p.sM1 / p.sB) ^ deltaExp p :=
    Real.rpow_pos_of_pos (div_pos p.sM1_pos p.sB_pos) _
  have hd : 0 < 1 + (p.sM1 / p.sB) ^ deltaExp p := by positivity
  simp only [eqE5_def, mem_simplex_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  refine ⟨(div_pos hr₁ hd).le, le_rfl, (div_pos one_pos hd).le, ?_⟩
  field_simp [hd.ne']
  ring

/-- The $M_1$-extinction boundary equilibrium $E_6$ lies in `simplex`. -/
theorem eqE6_mem_simplex (p : ModelParams) : eqE6 p ∈ simplex := by
  have hr₂ : 0 < (p.sM2 / p.sB) ^ deltaExp p :=
    Real.rpow_pos_of_pos (div_pos p.sM2_pos p.sB_pos) _
  have hd : 0 < 1 + (p.sM2 / p.sB) ^ deltaExp p := by positivity
  simp only [eqE6_def, mem_simplex_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  refine ⟨le_rfl, (div_pos hr₂ hd).le, (div_pos one_pos hd).le, ?_⟩
  field_simp [hd.ne']
  ring

/-- The interior coexistence equilibrium $E_7$ lies in the open simplex $\Delta_2^\circ$. -/
theorem eqE7_mem_openSimplex (p : ModelParams) : eqE7 p ∈ openSimplex := by
  have hr₁ : 0 < (p.sM1 / p.sB) ^ deltaExp p :=
    Real.rpow_pos_of_pos (div_pos p.sM1_pos p.sB_pos) _
  have hr₂ : 0 < (p.sM2 / p.sB) ^ deltaExp p :=
    Real.rpow_pos_of_pos (div_pos p.sM2_pos p.sB_pos) _
  have hd : 0 < 1 + (p.sM1 / p.sB) ^ deltaExp p + (p.sM2 / p.sB) ^ deltaExp p := by positivity
  simp only [eqE7_def, mem_openSimplex_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  refine ⟨div_pos hr₁ hd, div_pos hr₂ hd, div_pos one_pos hd, ?_⟩
  field_simp [hd.ne']
  ring

/-- The interior coexistence equilibrium $E_7$ lies in the closed simplex $\Delta_2$. -/
theorem eqE7_mem_simplex (p : ModelParams) : eqE7 p ∈ simplex :=
  openSimplex_subset_simplex (eqE7_mem_openSimplex p)

end EquilibriaDefs

/-! ### 2. Verification of Equilibrium Equations, Classification, and Nullcline -/

section EquilibriumVerification

private lemma rhs_zero_of_zero_left (p : ModelParams) (b : ℝ) :
    rhsM1 p 0 b = 0 := by
  rw [rhsM1_def, transitionProb_apply, transitionProb_apply,
    Real.zero_rpow (by linarith [p.one_le_alpha])]
  ring

private lemma rhsM2_zero_of_zero_left (p : ModelParams) (b : ℝ) :
    rhsM2 p 0 b = 0 := by
  rw [rhsM2_def, transitionProb_apply, transitionProb_apply,
    Real.zero_rpow (by linarith [p.one_le_alpha])]
  ring

private lemma rhsM1_zero_of_zero_right (p : ModelParams) (m₁ : ℝ) :
    rhsM1 p m₁ 0 = 0 := by
  have hα : p.alpha ≠ 0 := by linarith [p.one_le_alpha]
  have hβ : p.beta ≠ 0 := by linarith [p.one_le_beta]
  rw [rhsM1_def, transitionProb_apply, transitionProb_apply,
    Real.zero_rpow hα, Real.zero_rpow hβ]
  ring

private lemma rhsM2_zero_of_zero_right (p : ModelParams) (m₂ : ℝ) :
    rhsM2 p m₂ 0 = 0 := by
  have hα : p.alpha ≠ 0 := by linarith [p.one_le_alpha]
  have hβ : p.beta ≠ 0 := by linarith [p.one_le_beta]
  rw [rhsM2_def, transitionProb_apply, transitionProb_apply,
    Real.zero_rpow hα, Real.zero_rpow hβ]
  ring

/-- Key balancing lemma: when $s > 0$, $b > 0$, $\alpha - \beta \ne 1$, and
$m / b = (s / s_B)^\delta$, the net inflow $b P_{B,M} - m P_{M,B}$ vanishes. -/
private lemma balanced_flow_zero {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1)
    {s m b : ℝ} (hs : 0 < s) (hb : 0 < b)
    (hmb : m = (s / p.sB) ^ deltaExp p * b) :
    b * transitionProb p s m b - m * transitionProb p p.sB b m = 0 := by
  rw [transitionProb_apply, transitionProb_apply, hmb]
  have h1 : -p.alpha + p.beta + 1 ≠ 0 := by intro h; apply hαβ; linarith
  have hr : ((s / p.sB) ^ deltaExp p) ^ (p.beta + 1 - p.alpha) = s / p.sB := by
    rw [← Real.rpow_mul (div_pos hs p.sB_pos).le, deltaExp_def]
    have hexp : 1 / (-p.alpha + p.beta + 1) * (p.beta + 1 - p.alpha) = 1 := by
      field_simp [h1]; ring
    rw [hexp, Real.rpow_one]
  have hmul :
      b * (p.rate * s * ((s / p.sB) ^ deltaExp p * b) ^ p.alpha * b ^ p.beta) =
        ((s / p.sB) ^ deltaExp p * b) *
          (p.rate * p.sB * b ^ p.alpha * ((s / p.sB) ^ deltaExp p * b) ^ p.beta) := by
    have hpow_a : ((s / p.sB) ^ deltaExp p * b) ^ p.alpha =
        ((s / p.sB) ^ deltaExp p) ^ p.alpha * b ^ p.alpha :=
      Real.mul_rpow (Real.rpow_nonneg (div_pos hs p.sB_pos).le _) hb.le
    have hpow_b : ((s / p.sB) ^ deltaExp p * b) ^ p.beta =
        ((s / p.sB) ^ deltaExp p) ^ p.beta * b ^ p.beta :=
      Real.mul_rpow (Real.rpow_nonneg (div_pos hs p.sB_pos).le _) hb.le
    rw [hpow_a, hpow_b]
    set r := (s / p.sB) ^ deltaExp p
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hs p.sB_pos) _
    have hs_eq : s * r ^ p.alpha = p.sB * (r * r ^ p.beta) := by
      have hdiv : r ^ (p.beta + 1 - p.alpha) = r * r ^ p.beta / r ^ p.alpha := by
        rw [Real.rpow_sub hr_pos, Real.rpow_add_one hr_pos.ne']
        ring
      rw [hdiv] at hr
      have ha_ne : r ^ p.alpha ≠ 0 := (Real.rpow_pos_of_pos hr_pos _).ne'
      have hsB_ne : p.sB ≠ 0 := p.sB_pos.ne'
      field_simp [ha_ne, hsB_ne] at hr ⊢
      linarith [hr]
    calc
      b * (p.rate * s * (r ^ p.alpha * b ^ p.alpha) * b ^ p.beta)
          = p.rate * (s * r ^ p.alpha) * b * b ^ p.alpha * b ^ p.beta := by ring
      _ = p.rate * (p.sB * (r * r ^ p.beta)) * b * b ^ p.alpha * b ^ p.beta := by rw [hs_eq]
      _ = r * b * (p.rate * p.sB * b ^ p.alpha * (r ^ p.beta * b ^ p.beta)) := by ring
  linarith

private lemma vecField_zero_of_components {p : ModelParams} {x : Fin 3 → ℝ}
    (h0 : rhsM1 p (x 0) (x 2) = 0) (h1 : rhsM2 p (x 1) (x 2) = 0) :
    vecField p x = 0 := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · change vecField p x 2 = 0
    rw [vecField_two, rhsB_eq_neg_add, h0, h1]
    ring

/-- $E_1 = (1, 0, 0)$ is an equilibrium of `vecField p` for all parameters. -/
theorem vecField_eqE1 (p : ModelParams) : vecField p eqE1 = 0 :=
  vecField_zero_of_components (rhsM1_zero_of_zero_right p 1) (rhsM2_zero_of_zero_right p 0)

/-- $E_2 = (0, 1, 0)$ is an equilibrium of `vecField p` for all parameters. -/
theorem vecField_eqE2 (p : ModelParams) : vecField p eqE2 = 0 :=
  vecField_zero_of_components (rhsM1_zero_of_zero_right p 0) (rhsM2_zero_of_zero_right p 1)

/-- $E_3 = (0, 0, 1)$ is an equilibrium of `vecField p` for all parameters. -/
theorem vecField_eqE3 (p : ModelParams) : vecField p eqE3 = 0 :=
  vecField_zero_of_components (rhs_zero_of_zero_left p 1) (rhsM2_zero_of_zero_left p 1)

/-- Every point $E_4(m_1^*) = (m_1^*, 1 - m_1^*, 0)$ is an equilibrium of `vecField p`. -/
theorem vecField_eqE4 (p : ModelParams) (m₁ : ℝ) : vecField p (eqE4 m₁) = 0 :=
  vecField_zero_of_components (rhsM1_zero_of_zero_right p m₁) (rhsM2_zero_of_zero_right p (1 - m₁))

/-- $E_5$ is an equilibrium of `vecField p` whenever $\alpha - \beta \ne 1$. -/
theorem vecField_eqE5 {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1) :
    vecField p (eqE5 p) = 0 := by
  have hr₁ : 0 < (p.sM1 / p.sB) ^ deltaExp p :=
    Real.rpow_pos_of_pos (div_pos p.sM1_pos p.sB_pos) _
  have hd : 0 < 1 + (p.sM1 / p.sB) ^ deltaExp p := by positivity
  refine vecField_zero_of_components ?_ (rhsM2_zero_of_zero_left p _)
  rw [rhsM1_def]
  simp only [eqE5_def, Matrix.cons_val_zero, Matrix.cons_val]
  refine balanced_flow_zero hαβ p.sM1_pos (div_pos one_pos hd) ?_
  ring

/-- $E_6$ is an equilibrium of `vecField p` whenever $\alpha - \beta \ne 1$. -/
theorem vecField_eqE6 {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1) :
    vecField p (eqE6 p) = 0 := by
  have hr₂ : 0 < (p.sM2 / p.sB) ^ deltaExp p :=
    Real.rpow_pos_of_pos (div_pos p.sM2_pos p.sB_pos) _
  have hd : 0 < 1 + (p.sM2 / p.sB) ^ deltaExp p := by positivity
  refine vecField_zero_of_components (rhs_zero_of_zero_left p _) ?_
  rw [rhsM2_def]
  simp only [eqE6_def, Matrix.cons_val_one, Matrix.cons_val]
  refine balanced_flow_zero hαβ p.sM2_pos (div_pos one_pos hd) ?_
  ring

/-- $E_7$ is an equilibrium of `vecField p` whenever $\alpha - \beta \ne 1$. -/
theorem vecField_eqE7 {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1) :
    vecField p (eqE7 p) = 0 := by
  have hr₁ : 0 < (p.sM1 / p.sB) ^ deltaExp p :=
    Real.rpow_pos_of_pos (div_pos p.sM1_pos p.sB_pos) _
  have hr₂ : 0 < (p.sM2 / p.sB) ^ deltaExp p :=
    Real.rpow_pos_of_pos (div_pos p.sM2_pos p.sB_pos) _
  have hd : 0 < 1 + (p.sM1 / p.sB) ^ deltaExp p + (p.sM2 / p.sB) ^ deltaExp p := by positivity
  refine vecField_zero_of_components ?_ ?_
  · rw [rhsM1_def]
    simp only [eqE7_def, Matrix.cons_val_zero, Matrix.cons_val]
    refine balanced_flow_zero hαβ p.sM1_pos (div_pos one_pos hd) ?_
    ring
  · rw [rhsM2_def]
    simp only [eqE7_def, Matrix.cons_val_one, Matrix.cons_val]
    refine balanced_flow_zero hαβ p.sM2_pos (div_pos one_pos hd) ?_
    ring

/-- Factoring out positive powers from `rhsM1` / `rhsM2` on `m > 0, b > 0`:
$b P_{B,M} - m P_{M,B} = \lambda s_B m^\alpha b^\alpha ((s/s_B) b^{\beta + 1 - \alpha} -
m^{\beta + 1 - \alpha})$. -/
lemma flow_eq_zero_iff_ratio {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1)
    {s m b : ℝ} (hs : 0 < s) (hm : 0 < m) (hb : 0 < b) :
    b * transitionProb p s m b - m * transitionProb p p.sB b m = 0 ↔
      m = (s / p.sB) ^ deltaExp p * b := by
  constructor
  · intro heq
    have heq' : b * transitionProb p s m b = m * transitionProb p p.sB b m := sub_eq_zero.mp heq
    rw [transitionProb_apply, transitionProb_apply] at heq'
    have hpow : (m / b) ^ (-p.alpha + p.beta + 1) = s / p.sB := by
      have hm_exp : m ^ (-p.alpha + p.beta + 1) = m * m ^ p.beta / m ^ p.alpha := by
        have hsum : -p.alpha + p.beta + 1 = (p.beta + 1) + (-p.alpha) := by ring
        rw [hsum, Real.rpow_add hm, Real.rpow_add_one hm.ne', Real.rpow_neg hm.le]
        ring
      have hb_exp : b ^ (-p.alpha + p.beta + 1) = b * b ^ p.beta / b ^ p.alpha := by
        have hsum : -p.alpha + p.beta + 1 = (p.beta + 1) + (-p.alpha) := by ring
        rw [hsum, Real.rpow_add hb, Real.rpow_add_one hb.ne', Real.rpow_neg hb.le]
        ring
      have h1 : m * b ^ p.alpha * m ^ p.beta = b * m ^ p.alpha * b ^ p.beta *
          (m / b) ^ (-p.alpha + p.beta + 1) := by
        rw [Real.div_rpow hm.le hb.le, hm_exp, hb_exp]
        have hma : m ^ p.alpha ≠ 0 := (Real.rpow_pos_of_pos hm _).ne'
        have hba : b ^ p.alpha ≠ 0 := (Real.rpow_pos_of_pos hb _).ne'
        field_simp [hma, hba]
      have hfac_pos : 0 < p.rate * (b * m ^ p.alpha * b ^ p.beta) := by positivity [p.rate_pos]
      have heq2 : p.rate * s * (b * m ^ p.alpha * b ^ p.beta) =
          p.rate * p.sB * (m * b ^ p.alpha * m ^ p.beta) := by linarith
      rw [h1] at heq2
      have heq3 : (p.rate * (b * m ^ p.alpha * b ^ p.beta)) * s =
          (p.rate * (b * m ^ p.alpha * b ^ p.beta)) *
            (p.sB * (m / b) ^ (-p.alpha + p.beta + 1)) := by
        linarith
      have hs_eq : s = p.sB * (m / b) ^ (-p.alpha + p.beta + 1) :=
        mul_left_cancel₀ hfac_pos.ne' heq3
      exact (div_eq_of_eq_mul p.sB_pos.ne' (by linarith)).symm
    have hexp_ne : -p.alpha + p.beta + 1 ≠ 0 := fun h ↦ hαβ (by linarith)
    have hmb_eq : m / b = (s / p.sB) ^ deltaExp p := by
      have h := congrArg (fun u : ℝ ↦ u ^ deltaExp p) hpow
      rw [← Real.rpow_mul (div_pos hm hb).le, deltaExp_def,
        mul_one_div_cancel hexp_ne, Real.rpow_one] at h
      exact h
    exact (div_eq_iff hb.ne').mp hmb_eq
  · exact balanced_flow_zero hαβ hs hb

/-- **Uniqueness of the interior equilibrium $E_7$**: for $\alpha - \beta \ne 1$, the unique
point in the open simplex $\Delta_2^\circ$ at which `vecField p x = 0` is `eqE7 p`. -/
theorem interior_equilibrium_unique {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1)
    {x : Fin 3 → ℝ} (hx : x ∈ openSimplex) (hzero : vecField p x = 0) :
    x = eqE7 p := by
  rw [mem_openSimplex_iff] at hx
  obtain ⟨hx0, hx1, hx2, hsum⟩ := hx
  have h0 : rhsM1 p (x 0) (x 2) = 0 := by rw [← vecField_zero]; exact congrFun hzero 0
  have h1 : rhsM2 p (x 1) (x 2) = 0 := by rw [← vecField_one]; exact congrFun hzero 1
  rw [rhsM1_def, flow_eq_zero_iff_ratio hαβ p.sM1_pos hx0 hx2] at h0
  rw [rhsM2_def, flow_eq_zero_iff_ratio hαβ p.sM2_pos hx1 hx2] at h1
  set r₁ := (p.sM1 / p.sB) ^ deltaExp p
  set r₂ := (p.sM2 / p.sB) ^ deltaExp p
  have hd : 0 < 1 + r₁ + r₂ := by
    have : 0 < r₁ := Real.rpow_pos_of_pos (div_pos p.sM1_pos p.sB_pos) _
    have : 0 < r₂ := Real.rpow_pos_of_pos (div_pos p.sM2_pos p.sB_pos) _
    positivity
  have hx2_eq : x 2 = 1 / (1 + r₁ + r₂) := by
    have : (1 + r₁ + r₂) * x 2 = 1 := by linarith
    exact eq_div_of_mul_eq hd.ne' (by linarith)
  ext i
  fin_cases i
  · simp [eqE7_def, r₁, r₂, h0, hx2_eq]; ring
  · simp [eqE7_def, r₁, r₂, h1, hx2_eq]; ring
  · simp [eqE7_def, r₁, r₂, hx2_eq]

/-- At the critical threshold $\alpha - \beta = 1$, an interior point `x ∈ openSimplex` is an
equilibrium if and only if $s_{M_1} = s_B = s_{M_2}$. -/
theorem no_interior_equilibrium_at_threshold {p : ModelParams} (hαβ : p.alpha - p.beta = 1)
    {x : Fin 3 → ℝ} (hx : x ∈ openSimplex) :
    vecField p x = 0 ↔ p.sM1 = p.sB ∧ p.sM2 = p.sB := by
  rw [mem_openSimplex_iff] at hx
  obtain ⟨hx0, hx1, hx2, _⟩ := hx
  have hβ1 : p.beta + 1 = p.alpha := by linarith
  have h0_iff : rhsM1 p (x 0) (x 2) = 0 ↔ p.sM1 = p.sB := by
    rw [rhsM1_eq_rpow p hx0.le hx2.le, hβ1]
    have hfac : p.rate * x 0 ^ p.alpha * x 2 ^ p.alpha ≠ 0 := by
      have : 0 < x 0 ^ p.alpha := Real.rpow_pos_of_pos hx0 _
      have : 0 < x 2 ^ p.alpha := Real.rpow_pos_of_pos hx2 _
      positivity [p.rate_pos]
    have hmul :
        p.rate * p.sM1 * x 0 ^ p.alpha * x 2 ^ p.alpha -
            p.rate * p.sB * x 2 ^ p.alpha * x 0 ^ p.alpha =
          (p.rate * x 0 ^ p.alpha * x 2 ^ p.alpha) * (p.sM1 - p.sB) := by ring
    rw [hmul, mul_eq_zero, or_iff_right hfac, sub_eq_zero]
  have h1_iff : rhsM2 p (x 1) (x 2) = 0 ↔ p.sM2 = p.sB := by
    rw [rhsM2_eq_rpow p hx1.le hx2.le, hβ1]
    have hfac : p.rate * x 1 ^ p.alpha * x 2 ^ p.alpha ≠ 0 := by
      have : 0 < x 1 ^ p.alpha := Real.rpow_pos_of_pos hx1 _
      have : 0 < x 2 ^ p.alpha := Real.rpow_pos_of_pos hx2 _
      positivity [p.rate_pos]
    have hmul :
        p.rate * p.sM2 * x 1 ^ p.alpha * x 2 ^ p.alpha -
            p.rate * p.sB * x 2 ^ p.alpha * x 1 ^ p.alpha =
          (p.rate * x 1 ^ p.alpha * x 2 ^ p.alpha) * (p.sM2 - p.sB) := by ring
    rw [hmul, mul_eq_zero, or_iff_right hfac, sub_eq_zero]
  constructor
  · intro hz
    have hz0 : rhsM1 p (x 0) (x 2) = 0 := by rw [← vecField_zero]; exact congrFun hz 0
    have hz1 : rhsM2 p (x 1) (x 2) = 0 := by rw [← vecField_one]; exact congrFun hz 1
    exact ⟨h0_iff.mp hz0, h1_iff.mp hz1⟩
  · rintro ⟨hs1, hs2⟩
    exact vecField_zero_of_components (h0_iff.mpr hs1) (h1_iff.mpr hs2)

/-- **Complete classification of equilibria on the closed simplex $\Delta_2$** for
$\alpha - \beta \ne 1$: every equilibrium `x ∈ simplex` with `vecField p x = 0` is one of
$E_1, E_2, E_3, E_4(m_1^*), E_5, E_6$, or $E_7$. -/
theorem simplex_equilibrium_classification {p : ModelParams} (hαβ : p.alpha - p.beta ≠ 1)
    {x : Fin 3 → ℝ} (hx : x ∈ simplex) (hzero : vecField p x = 0) :
    x = eqE1 ∨ x = eqE2 ∨ x = eqE3 ∨ (∃ m₁ ∈ Icc (0 : ℝ) 1, x = eqE4 m₁) ∨
      x = eqE5 p ∨ x = eqE6 p ∨ x = eqE7 p := by
  rw [mem_simplex_iff] at hx
  obtain ⟨hx0, hx1, hx2, hsum⟩ := hx
  by_cases hb : x 2 = 0
  · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨x 0, ⟨hx0, by linarith⟩, ?_⟩)))
    ext i
    fin_cases i
    · rfl
    · change x 1 = eqE4 (x 0) 1
      rw [eqE4_one]
      linarith
    · change x 2 = eqE4 (x 0) 2
      rw [eqE4_two, hb]
  · have hb_pos : 0 < x 2 := lt_of_le_of_ne hx2 (Ne.symm hb)
    by_cases hm₁ : x 0 = 0 <;> by_cases hm₂ : x 1 = 0
    · refine Or.inr (Or.inr (Or.inl ?_))
      ext i; fin_cases i <;> simp [eqE3, hm₁, hm₂]; linarith
    · have hm₂_pos : 0 < x 1 := lt_of_le_of_ne hx1 (Ne.symm hm₂)
      have h1 : rhsM2 p (x 1) (x 2) = 0 := by rw [← vecField_one]; exact congrFun hzero 1
      rw [rhsM2_def, flow_eq_zero_iff_ratio hαβ p.sM2_pos hm₂_pos hb_pos] at h1
      set r₂ := (p.sM2 / p.sB) ^ deltaExp p
      have hd : 0 < 1 + r₂ := by
        have : 0 < r₂ := Real.rpow_pos_of_pos (div_pos p.sM2_pos p.sB_pos) _
        positivity
      have hx2_eq : x 2 = 1 / (1 + r₂) := by
        have : (1 + r₂) * x 2 = 1 := by linarith
        exact eq_div_of_mul_eq hd.ne' (by linarith)
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_)))))
      ext i; fin_cases i
      · simp [eqE6_def, hm₁]
      · simp [eqE6_def, r₂, h1, hx2_eq]; ring
      · simp [eqE6_def, r₂, hx2_eq]
    · have hm₁_pos : 0 < x 0 := lt_of_le_of_ne hx0 (Ne.symm hm₁)
      have h0 : rhsM1 p (x 0) (x 2) = 0 := by rw [← vecField_zero]; exact congrFun hzero 0
      rw [rhsM1_def, flow_eq_zero_iff_ratio hαβ p.sM1_pos hm₁_pos hb_pos] at h0
      set r₁ := (p.sM1 / p.sB) ^ deltaExp p
      have hd : 0 < 1 + r₁ := by
        have : 0 < r₁ := Real.rpow_pos_of_pos (div_pos p.sM1_pos p.sB_pos) _
        positivity
      have hx2_eq : x 2 = 1 / (1 + r₁) := by
        have : (1 + r₁) * x 2 = 1 := by linarith
        exact eq_div_of_mul_eq hd.ne' (by linarith)
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
      ext i; fin_cases i
      · simp [eqE5_def, r₁, h0, hx2_eq]; ring
      · simp [eqE5_def, hm₂]
      · simp [eqE5_def, r₁, hx2_eq]
    · have hm₁_pos : 0 < x 0 := lt_of_le_of_ne hx0 (Ne.symm hm₁)
      have hm₂_pos : 0 < x 1 := lt_of_le_of_ne hx1 (Ne.symm hm₂)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (interior_equilibrium_unique hαβ
          (mem_openSimplex_iff.mpr ⟨hm₁_pos, hm₂_pos, hb_pos, hsum⟩) hzero))))))

/-- Characterization of the $\dot b = 0$ nullcline inside the open simplex $\Delta_2^\circ$
(Section 4.2, `LD_preprint.tex`, line 371): for $x = (m_1, m_2, b) \in \Delta_2^\circ$,
$\dot b = 0$ if and only if
$s_B (m_1^{\beta + 1} + m_2^{\beta + 1}) = b^{\beta + 1 - \alpha} (s_{M_1} m_1^\alpha +
s_{M_2} m_2^\alpha)$. -/
theorem rhsB_eq_zero_iff_of_openSimplex (p : ModelParams) {x : Fin 3 → ℝ}
    (hx : x ∈ openSimplex) :
    vecField p x 2 = 0 ↔
      p.sB * (x 0 ^ (p.beta + 1) + x 1 ^ (p.beta + 1)) =
        x 2 ^ (p.beta + 1 - p.alpha) * (p.sM1 * x 0 ^ p.alpha + p.sM2 * x 1 ^ p.alpha) := by
  rw [mem_openSimplex_iff] at hx
  obtain ⟨hx0, hx1, hx2, _⟩ := hx
  rw [vecField_two, rhsB_eq_rpow p hx0.le hx1.le hx2.le]
  have hb_split : x 2 ^ (p.beta + 1) = x 2 ^ p.alpha * x 2 ^ (p.beta + 1 - p.alpha) := by
    rw [← Real.rpow_add hx2]
    congr 1
    ring
  have hfac : p.rate * x 2 ^ p.alpha ≠ 0 := by
    have : 0 < x 2 ^ p.alpha := Real.rpow_pos_of_pos hx2 _
    positivity [p.rate_pos]
  have hmul :
      p.rate * p.sB * x 2 ^ p.alpha * x 0 ^ (p.beta + 1) +
          p.rate * p.sB * x 2 ^ p.alpha * x 1 ^ (p.beta + 1) -
          p.rate * p.sM1 * x 0 ^ p.alpha * x 2 ^ (p.beta + 1) -
          p.rate * p.sM2 * x 1 ^ p.alpha * x 2 ^ (p.beta + 1) =
        (p.rate * x 2 ^ p.alpha) *
          (p.sB * (x 0 ^ (p.beta + 1) + x 1 ^ (p.beta + 1)) -
            x 2 ^ (p.beta + 1 - p.alpha) *
              (p.sM1 * x 0 ^ p.alpha + p.sM2 * x 1 ^ p.alpha)) := by
    rw [hb_split]
    ring
  rw [hmul, mul_eq_zero, or_iff_right hfac, sub_eq_zero]

end EquilibriumVerification

end Papers.arxiv_2306_09041
