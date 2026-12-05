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

public import Papers.arxiv_2306_09041.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Bilingual Language-Competition Model: Basic Properties, Parameter Witnesses, and Conservation

This module develops basic algebraic properties, canonical parameter witnesses, and simplex
conservation laws for the definitions in `Papers.arxiv_2306_09041.Defs`, formalizing C.
Kariyapperuma and K. De Silva, *Bilingualism beyond a transitional state and its societal
stability* (`arXiv:2306.09041v1`), Sections 3–4.

## Source correspondence

- `LD_preprint.tex` (`arXiv:2306.09041v1`), Sections 3–4:
  - Section 3, Eqs. (8)–(9) (`\eqref{com1}`–`\eqref{com2}`) and Table 4 (`\ref{table2}`):
    `Papers.arxiv_2306_09041.mutuality_comm`, `Papers.arxiv_2306_09041.mutuality_mem_Icc`,
    `Papers.arxiv_2306_09041.mutuality_pos`, `Papers.arxiv_2306_09041.table4_mutuality`.
  - Section 3, Eq. (10) (`\eqref{bi_equation}`): `Papers.arxiv_2306_09041.bilingualStatus_pos`,
    `Papers.arxiv_2306_09041.bilingualStatus_le_add`,
    `Papers.arxiv_2306_09041.bilingualStatus_mem_Ioc`,
    `Papers.arxiv_2306_09041.bilingualStatus_perfect`,
    `Papers.arxiv_2306_09041.ModelParams.ofCompetencies`.
  - Section 3, Eqs. (11)–(13) (`\eqref{ref:model_eq_1}`–`\eqref{ref:model_eq_2}`) and Section 4,
    Table 5 (`\ref{table:fix para}`): `Papers.arxiv_2306_09041.coexistenceWitnessParams`,
    `Papers.arxiv_2306_09041.bistableWitnessParams`, `Papers.arxiv_2306_09041.rhsM1_eq_rpow`,
    `Papers.arxiv_2306_09041.rhsM2_eq_rpow`, `Papers.arxiv_2306_09041.rhsB_eq_rpow`,
    `Papers.arxiv_2306_09041.rhsM1_add_rhsM2_add_rhsB`,
    `Papers.arxiv_2306_09041.rhsB_eq_neg_add`, `Papers.arxiv_2306_09041.vecField_sum_zero`,
    `Papers.arxiv_2306_09041.openSimplex_subset_simplex`,
    `Papers.arxiv_2306_09041.writtenEq13_not_conserved`.

## Formalization notes

- Displayed Eq. (13) (`\eqref{ref:model_eq_2}`, Section 3.3, `LD_preprint.tex`, lines 268–270)
  contains three status-index typos relative to Eqs. (11)–(12) (`\eqref{ref:model_eq_1}` and
  `\eqref{trans_prob_func}`): $s_{M_2}$ and $s_{M_1}$ appear in place of $s_B$ in the withdrawal
  terms of $\dot m_1$ and $\dot m_2$, and $s_{M_2}$ appears in place of $s_{M_1}$ in the first
  withdrawal term of $\dot b$. Consequently, the literal expanded right-hand side does not
  preserve $m_1 + m_2 + b = 1$ (see `Papers.arxiv_2306_09041.writtenEq13_not_conserved`). The
  equilibria and Jacobian matrices in Section 4 and Appendices 1–2 use the consistent expansion
  from Eqs. (11)–(12), formalized via `Papers.arxiv_2306_09041.vecField`.
-/

public section

namespace Papers.arxiv_2306_09041

/-! ### 1. Vocabulary Mutuality and Bilingual Social Status -/

section CompetencyStatus

/-- Mutuality is symmetric in the two speakers. -/
theorem mutuality_comm (c₁ c₂ : ℝ) : mutuality c₁ c₂ = mutuality c₂ c₁ := min_comm c₁ c₂

/-- Mutuality of competencies in `[0, 1]` lies in `[0, 1]`. -/
theorem mutuality_mem_Icc {c₁ c₂ : ℝ} (h₁ : c₁ ∈ Set.Icc (0 : ℝ) 1)
    (h₂ : c₂ ∈ Set.Icc (0 : ℝ) 1) : mutuality c₁ c₂ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min h₁.1 h₂.1, min_le_of_left_le h₁.2⟩

/-- Mutuality of strictly positive competencies is strictly positive. -/
theorem mutuality_pos {c₁ c₂ : ℝ} (h₁ : 0 < c₁) (h₂ : 0 < c₂) : 0 < mutuality c₁ c₂ :=
  lt_min h₁ h₂

/-- Numerical mutuality witness: two bilinguals with competencies `(0.8, 0.5)` and `(0.6, 0.7)`
have mutuality `0.6` in $M_1$ and `0.5` in $M_2$. -/
theorem table4_mutuality :
    mutuality (0.8 : ℝ) 0.6 = 0.6 ∧ mutuality (0.5 : ℝ) 0.7 = 0.5 := by
  simp only [mutuality_apply]
  norm_num

/-- When monolingual statuses and mutualities are positive, the bilingual status is positive. -/
theorem bilingualStatus_pos {sM1 sM2 xM1 xM2 : ℝ} (hs1 : 0 < sM1) (hs2 : 0 < sM2)
    (hx1 : 0 < xM1) (hx2 : 0 < xM2) : 0 < bilingualStatus sM1 sM2 xM1 xM2 := by
  rw [bilingualStatus_def]
  positivity

/-- When mutualities lie in `[0, 1]` and monolingual statuses are nonnegative, bilingual status
is bounded above by `sM1 + sM2`. -/
theorem bilingualStatus_le_add {sM1 sM2 xM1 xM2 : ℝ} (hs1 : 0 ≤ sM1) (hs2 : 0 ≤ sM2)
    (hx1 : xM1 ≤ 1) (hx2 : xM2 ≤ 1) : bilingualStatus sM1 sM2 xM1 xM2 ≤ sM1 + sM2 := by
  rw [bilingualStatus_def]
  nlinarith

/-- When monolingual statuses are positive with `sM1 + sM2 ≤ 1`, mutualities lie in `[0, 1]`,
and at least one mutuality is strictly positive, `bilingualStatus sM1 sM2 xM1 xM2` lies in
`(0, 1]`. -/
theorem bilingualStatus_mem_Ioc {sM1 sM2 xM1 xM2 : ℝ} (hs1 : 0 < sM1) (hs2 : 0 < sM2)
    (hsum : sM1 + sM2 ≤ 1) (hx1 : xM1 ∈ Set.Icc (0 : ℝ) 1) (hx2 : xM2 ∈ Set.Icc (0 : ℝ) 1)
    (hpos : 0 < xM1 ∨ 0 < xM2) :
    bilingualStatus sM1 sM2 xM1 xM2 ∈ Set.Ioc (0 : ℝ) 1 := by
  refine ⟨?_, (bilingualStatus_le_add hs1.le hs2.le hx1.2 hx2.2).trans hsum⟩
  rw [bilingualStatus_def]
  rcases hpos with h1 | h2
  · have hmul1 : 0 < sM1 * xM1 := mul_pos hs1 h1
    have hmul2 : 0 ≤ sM2 * xM2 := mul_nonneg hs2.le hx2.1
    linarith
  · have hmul1 : 0 ≤ sM1 * xM1 := mul_nonneg hs1.le hx1.1
    have hmul2 : 0 < sM2 * xM2 := mul_pos hs2 h2
    linarith

/-- For perfect bilinguals ($x_{M_1} = x_{M_2} = 1$), the bilingual status equals `sM1 + sM2`,
hence equals `1` whenever `sM1 + sM2 = 1` and strictly exceeds both `sM1` and `sM2` when both
monolingual statuses are positive. -/
theorem bilingualStatus_perfect {sM1 sM2 : ℝ} (hsum : sM1 + sM2 = 1) (hs1 : 0 < sM1)
    (hs2 : 0 < sM2) :
    bilingualStatus sM1 sM2 1 1 = 1 ∧ sM1 < bilingualStatus sM1 sM2 1 1 ∧
      sM2 < bilingualStatus sM1 sM2 1 1 := by
  rw [bilingualStatus_def]
  refine ⟨by linarith, by linarith, by linarith⟩

end CompetencyStatus

/-! ### 2. Model Parameter Constructors and Witnesses -/

section ParameterWitnesses

/-- Construct a `ModelParams` from scaling rate `rate > 0`, monolingual statuses
`sM1, sM2 ∈ (0, 1)` with `sM1 + sM2 ≤ 1`, speaker competency levels
`c11, c12, c21, c22 ∈ [0, 1]` having at least one positive mutuality, and exponents
`alpha, beta ≥ 1`, setting `sB := bilingualStatus sM1 sM2 (mutuality c11 c21) (mutuality c12 c22)`
(Eqs. (8)–(10)). -/
def ModelParams.ofCompetencies (rate sM1 sM2 c11 c12 c21 c22 alpha beta : ℝ)
    (hrate : 0 < rate) (hsM1 : sM1 ∈ Set.Ioo (0 : ℝ) 1) (hsM2 : sM2 ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : sM1 + sM2 ≤ 1)
    (hc11 : c11 ∈ Set.Icc (0 : ℝ) 1) (hc12 : c12 ∈ Set.Icc (0 : ℝ) 1)
    (hc21 : c21 ∈ Set.Icc (0 : ℝ) 1) (hc22 : c22 ∈ Set.Icc (0 : ℝ) 1)
    (hmut : 0 < mutuality c11 c21 ∨ 0 < mutuality c12 c22)
    (hα : 1 ≤ alpha) (hβ : 1 ≤ beta) : ModelParams where
  rate := rate
  sM1 := sM1
  sM2 := sM2
  sB := bilingualStatus sM1 sM2 (mutuality c11 c21) (mutuality c12 c22)
  alpha := alpha
  beta := beta
  rate_pos := hrate
  sM1_pos := hsM1.1
  sM1_lt_one := hsM1.2
  sM2_pos := hsM2.1
  sM2_lt_one := hsM2.2
  sB_pos :=
    (bilingualStatus_mem_Ioc hsM1.1 hsM2.1 hsum
      (mutuality_mem_Icc hc11 hc21) (mutuality_mem_Icc hc12 hc22) hmut).1
  sB_le_one :=
    (bilingualStatus_mem_Ioc hsM1.1 hsM2.1 hsum
      (mutuality_mem_Icc hc11 hc21) (mutuality_mem_Icc hc12 hc22) hmut).2
  one_le_alpha := hα
  one_le_beta := hβ

@[simp, grind =]
theorem ModelParams.ofCompetencies_rate (rate sM1 sM2 c11 c12 c21 c22 alpha beta : ℝ)
    (hrate : 0 < rate) (hsM1 : sM1 ∈ Set.Ioo (0 : ℝ) 1) (hsM2 : sM2 ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : sM1 + sM2 ≤ 1)
    (hc11 : c11 ∈ Set.Icc (0 : ℝ) 1) (hc12 : c12 ∈ Set.Icc (0 : ℝ) 1)
    (hc21 : c21 ∈ Set.Icc (0 : ℝ) 1) (hc22 : c22 ∈ Set.Icc (0 : ℝ) 1)
    (hmut : 0 < mutuality c11 c21 ∨ 0 < mutuality c12 c22)
    (hα : 1 ≤ alpha) (hβ : 1 ≤ beta) :
    (ModelParams.ofCompetencies rate sM1 sM2 c11 c12 c21 c22 alpha beta
      hrate hsM1 hsM2 hsum hc11 hc12 hc21 hc22 hmut hα hβ).rate = rate := by rfl

@[simp, grind =]
theorem ModelParams.ofCompetencies_sM1 (rate sM1 sM2 c11 c12 c21 c22 alpha beta : ℝ)
    (hrate : 0 < rate) (hsM1 : sM1 ∈ Set.Ioo (0 : ℝ) 1) (hsM2 : sM2 ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : sM1 + sM2 ≤ 1)
    (hc11 : c11 ∈ Set.Icc (0 : ℝ) 1) (hc12 : c12 ∈ Set.Icc (0 : ℝ) 1)
    (hc21 : c21 ∈ Set.Icc (0 : ℝ) 1) (hc22 : c22 ∈ Set.Icc (0 : ℝ) 1)
    (hmut : 0 < mutuality c11 c21 ∨ 0 < mutuality c12 c22)
    (hα : 1 ≤ alpha) (hβ : 1 ≤ beta) :
    (ModelParams.ofCompetencies rate sM1 sM2 c11 c12 c21 c22 alpha beta
      hrate hsM1 hsM2 hsum hc11 hc12 hc21 hc22 hmut hα hβ).sM1 = sM1 := by rfl

@[simp, grind =]
theorem ModelParams.ofCompetencies_sM2 (rate sM1 sM2 c11 c12 c21 c22 alpha beta : ℝ)
    (hrate : 0 < rate) (hsM1 : sM1 ∈ Set.Ioo (0 : ℝ) 1) (hsM2 : sM2 ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : sM1 + sM2 ≤ 1)
    (hc11 : c11 ∈ Set.Icc (0 : ℝ) 1) (hc12 : c12 ∈ Set.Icc (0 : ℝ) 1)
    (hc21 : c21 ∈ Set.Icc (0 : ℝ) 1) (hc22 : c22 ∈ Set.Icc (0 : ℝ) 1)
    (hmut : 0 < mutuality c11 c21 ∨ 0 < mutuality c12 c22)
    (hα : 1 ≤ alpha) (hβ : 1 ≤ beta) :
    (ModelParams.ofCompetencies rate sM1 sM2 c11 c12 c21 c22 alpha beta
      hrate hsM1 hsM2 hsum hc11 hc12 hc21 hc22 hmut hα hβ).sM2 = sM2 := by rfl

@[simp, grind =]
theorem ModelParams.ofCompetencies_sB (rate sM1 sM2 c11 c12 c21 c22 alpha beta : ℝ)
    (hrate : 0 < rate) (hsM1 : sM1 ∈ Set.Ioo (0 : ℝ) 1) (hsM2 : sM2 ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : sM1 + sM2 ≤ 1)
    (hc11 : c11 ∈ Set.Icc (0 : ℝ) 1) (hc12 : c12 ∈ Set.Icc (0 : ℝ) 1)
    (hc21 : c21 ∈ Set.Icc (0 : ℝ) 1) (hc22 : c22 ∈ Set.Icc (0 : ℝ) 1)
    (hmut : 0 < mutuality c11 c21 ∨ 0 < mutuality c12 c22)
    (hα : 1 ≤ alpha) (hβ : 1 ≤ beta) :
    (ModelParams.ofCompetencies rate sM1 sM2 c11 c12 c21 c22 alpha beta
      hrate hsM1 hsM2 hsum hc11 hc12 hc21 hc22 hmut hα hβ).sB =
      bilingualStatus sM1 sM2 (mutuality c11 c21) (mutuality c12 c22) := by rfl

@[simp, grind =]
theorem ModelParams.ofCompetencies_alpha (rate sM1 sM2 c11 c12 c21 c22 alpha beta : ℝ)
    (hrate : 0 < rate) (hsM1 : sM1 ∈ Set.Ioo (0 : ℝ) 1) (hsM2 : sM2 ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : sM1 + sM2 ≤ 1)
    (hc11 : c11 ∈ Set.Icc (0 : ℝ) 1) (hc12 : c12 ∈ Set.Icc (0 : ℝ) 1)
    (hc21 : c21 ∈ Set.Icc (0 : ℝ) 1) (hc22 : c22 ∈ Set.Icc (0 : ℝ) 1)
    (hmut : 0 < mutuality c11 c21 ∨ 0 < mutuality c12 c22)
    (hα : 1 ≤ alpha) (hβ : 1 ≤ beta) :
    (ModelParams.ofCompetencies rate sM1 sM2 c11 c12 c21 c22 alpha beta
      hrate hsM1 hsM2 hsum hc11 hc12 hc21 hc22 hmut hα hβ).alpha = alpha := by rfl

@[simp, grind =]
theorem ModelParams.ofCompetencies_beta (rate sM1 sM2 c11 c12 c21 c22 alpha beta : ℝ)
    (hrate : 0 < rate) (hsM1 : sM1 ∈ Set.Ioo (0 : ℝ) 1) (hsM2 : sM2 ∈ Set.Ioo (0 : ℝ) 1)
    (hsum : sM1 + sM2 ≤ 1)
    (hc11 : c11 ∈ Set.Icc (0 : ℝ) 1) (hc12 : c12 ∈ Set.Icc (0 : ℝ) 1)
    (hc21 : c21 ∈ Set.Icc (0 : ℝ) 1) (hc22 : c22 ∈ Set.Icc (0 : ℝ) 1)
    (hmut : 0 < mutuality c11 c21 ∨ 0 < mutuality c12 c22)
    (hα : 1 ≤ alpha) (hβ : 1 ≤ beta) :
    (ModelParams.ofCompetencies rate sM1 sM2 c11 c12 c21 c22 alpha beta
      hrate hsM1 hsM2 hsum hc11 hc12 hc21 hc22 hmut hα hβ).beta = beta := by rfl

/-- Coexistence baseline parameter tuple:
$s_{M_1} = 0.3, s_{M_2} = 0.7, s_B = 0.1, \lambda = 400, \alpha = 1.1, \beta = 3.6$
($\alpha - \beta = -2.5 < 1$). -/
@[expose] noncomputable def coexistenceWitnessParams : ModelParams :=
  simulationParams (1 / 10) (11 / 10) (36 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem coexistenceWitnessParams_def :
    coexistenceWitnessParams =
      simulationParams (1 / 10) (11 / 10) (36 / 10) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) := rfl

@[simp, grind =]
theorem coexistenceWitnessParams_rate : coexistenceWitnessParams.rate = 400 := rfl

@[simp, grind =]
theorem coexistenceWitnessParams_sM1 : coexistenceWitnessParams.sM1 = 3 / 10 := rfl

@[simp, grind =]
theorem coexistenceWitnessParams_sM2 : coexistenceWitnessParams.sM2 = 7 / 10 := rfl

@[simp, grind =]
theorem coexistenceWitnessParams_sB : coexistenceWitnessParams.sB = 1 / 10 := rfl

@[simp, grind =]
theorem coexistenceWitnessParams_alpha : coexistenceWitnessParams.alpha = 11 / 10 := rfl

@[simp, grind =]
theorem coexistenceWitnessParams_beta : coexistenceWitnessParams.beta = 36 / 10 := rfl

/-- Bistable baseline parameter tuple:
$s_{M_1} = 0.3, s_{M_2} = 0.7, s_B = 0.1, \lambda = 400, \alpha = 4, \beta = 1.1$
($\alpha - \beta = 2.9 > 1$). -/
@[expose] noncomputable def bistableWitnessParams : ModelParams :=
  simulationParams (1 / 10) 4 (11 / 10) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

theorem bistableWitnessParams_def :
    bistableWitnessParams =
      simulationParams (1 / 10) 4 (11 / 10) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) := rfl

@[simp, grind =]
theorem bistableWitnessParams_rate : bistableWitnessParams.rate = 400 := rfl

@[simp, grind =]
theorem bistableWitnessParams_sM1 : bistableWitnessParams.sM1 = 3 / 10 := rfl

@[simp, grind =]
theorem bistableWitnessParams_sM2 : bistableWitnessParams.sM2 = 7 / 10 := rfl

@[simp, grind =]
theorem bistableWitnessParams_sB : bistableWitnessParams.sB = 1 / 10 := rfl

@[simp, grind =]
theorem bistableWitnessParams_alpha : bistableWitnessParams.alpha = 4 := rfl

@[simp, grind =]
theorem bistableWitnessParams_beta : bistableWitnessParams.beta = 11 / 10 := rfl

end ParameterWitnesses

/-! ### 3. Power-Law Expansions, Simplex Conservation, and Eq. (13) Discrepancy -/

section Conservation

/-- Explicit power-law expansion of `rhsM1` for nonnegative populations `m₁, b ≥ 0`. -/
theorem rhsM1_eq_rpow (p : ModelParams) {m₁ b : ℝ} (hm₁ : 0 ≤ m₁) (hb : 0 ≤ b) :
    rhsM1 p m₁ b =
      p.rate * p.sM1 * m₁ ^ p.alpha * b ^ (p.beta + 1) -
        p.rate * p.sB * b ^ p.alpha * m₁ ^ (p.beta + 1) := by
  rw [rhsM1_def, transitionProb_apply, transitionProb_apply,
    Real.rpow_add_one' hb (by linarith [p.one_le_beta]),
    Real.rpow_add_one' hm₁ (by linarith [p.one_le_beta])]
  ring

/-- Explicit power-law expansion of `rhsM2` for nonnegative populations `m₂, b ≥ 0`. -/
theorem rhsM2_eq_rpow (p : ModelParams) {m₂ b : ℝ} (hm₂ : 0 ≤ m₂) (hb : 0 ≤ b) :
    rhsM2 p m₂ b =
      p.rate * p.sM2 * m₂ ^ p.alpha * b ^ (p.beta + 1) -
        p.rate * p.sB * b ^ p.alpha * m₂ ^ (p.beta + 1) := by
  rw [rhsM2_def, transitionProb_apply, transitionProb_apply,
    Real.rpow_add_one' hb (by linarith [p.one_le_beta]),
    Real.rpow_add_one' hm₂ (by linarith [p.one_le_beta])]
  ring

/-- Explicit power-law expansion of `rhsB` for nonnegative populations `m₁, m₂, b ≥ 0`. -/
theorem rhsB_eq_rpow (p : ModelParams) {m₁ m₂ b : ℝ} (hm₁ : 0 ≤ m₁) (hm₂ : 0 ≤ m₂) (hb : 0 ≤ b) :
    rhsB p m₁ m₂ b =
      p.rate * p.sB * b ^ p.alpha * m₁ ^ (p.beta + 1) +
        p.rate * p.sB * b ^ p.alpha * m₂ ^ (p.beta + 1) -
        p.rate * p.sM1 * m₁ ^ p.alpha * b ^ (p.beta + 1) -
        p.rate * p.sM2 * m₂ ^ p.alpha * b ^ (p.beta + 1) := by
  rw [rhsB_def, transitionProb_apply, transitionProb_apply, transitionProb_apply,
    transitionProb_apply,
    Real.rpow_add_one' hb (by linarith [p.one_le_beta]),
    Real.rpow_add_one' hm₁ (by linarith [p.one_le_beta]),
    Real.rpow_add_one' hm₂ (by linarith [p.one_le_beta])]
  ring

/-- Exact population conservation: $\dot m_1 + \dot m_2 + \dot b = 0$ identically. -/
@[simp, grind =]
theorem rhsM1_add_rhsM2_add_rhsB (p : ModelParams) (m₁ m₂ b : ℝ) :
    rhsM1 p m₁ b + rhsM2 p m₂ b + rhsB p m₁ m₂ b = 0 := by
  rw [rhsM1_def, rhsM2_def, rhsB_def]
  ring

/-- Equivalently, $\dot b = -(\dot m_1 + \dot m_2)$. -/
theorem rhsB_eq_neg_add (p : ModelParams) (m₁ m₂ b : ℝ) :
    rhsB p m₁ m₂ b = -(rhsM1 p m₁ b + rhsM2 p m₂ b) := by
  linarith [rhsM1_add_rhsM2_add_rhsB p m₁ m₂ b]

/-- The sum of the three components of `Papers.arxiv_2306_09041.vecField` vanishes identically. -/
@[grind =]
theorem vecField_sum_zero (p : ModelParams) (x : Fin 3 → ℝ) :
    vecField p x 0 + vecField p x 1 + vecField p x 2 = 0 :=
  rhsM1_add_rhsM2_add_rhsB p (x 0) (x 1) (x 2)

/-- Every point of `openSimplex` belongs to `simplex`. -/
theorem openSimplex_subset_simplex : openSimplex ⊆ simplex := by
  intro x hx
  rw [mem_openSimplex_iff] at hx
  rw [mem_simplex_iff]
  exact ⟨hx.1.le, hx.2.1.le, hx.2.2.1.le, hx.2.2.2⟩

/-- Counterexample witnessing that substituting $s_{M_2}$ and $s_{M_1}$ in place of $s_B$ and
$s_{M_1}$ in the expanded right-hand sides fails to preserve $m_1 + m_2 + b = 1$ on the baseline
simulation parameter set ($s_{M_1} = 0.3, s_{M_2} = 0.7, s_B = 0.1, \lambda = 400, \alpha = 1,
\beta = 1$) at $(m_1, m_2, b) = (1/2, 1/4, 1/4)$. -/
theorem writtenEq13_not_conserved :
    let p := simulationParams (1 / 10) 1 1 (by norm_num) (by norm_num) le_rfl le_rfl
    let m₁ : ℝ := 1 / 2
    let m₂ : ℝ := 1 / 4
    let b : ℝ := 1 / 4
    let dm₁Written := p.rate * p.sM1 * m₁ ^ p.alpha * b ^ (p.beta + 1) -
      p.rate * p.sM2 * b ^ p.alpha * m₁ ^ (p.beta + 1)
    let dm₂Written := p.rate * p.sM2 * m₂ ^ p.alpha * b ^ (p.beta + 1) -
      p.rate * p.sM1 * b ^ p.alpha * m₂ ^ (p.beta + 1)
    let dbWritten := p.rate * p.sB * b ^ p.alpha * m₁ ^ (p.beta + 1) +
      p.rate * p.sB * b ^ p.alpha * m₂ ^ (p.beta + 1) -
      p.rate * p.sM2 * m₁ ^ p.alpha * b ^ (p.beta + 1) -
      p.rate * p.sM2 * m₂ ^ p.alpha * b ^ (p.beta + 1)
    dm₁Written + dm₂Written + dbWritten ≠ 0 := by
  intro p m₁ m₂ b dm₁Written dm₂Written dbWritten
  dsimp only [dm₁Written, dm₂Written, dbWritten, p, m₁, m₂, b]
  simp only [simulationParams_rate, simulationParams_sM1, simulationParams_sM2,
    simulationParams_sB, simulationParams_alpha, simulationParams_beta]
  norm_num

end Conservation

end Papers.arxiv_2306_09041
