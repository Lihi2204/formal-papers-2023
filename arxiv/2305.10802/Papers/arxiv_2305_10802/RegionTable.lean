module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Ruggeri, Shigeru Taniguchi, "Effect
   of the dynamic pressure on the shock structure and sub-shocks formation in a mixture of
   polyatomic gases", arXiv:2305.10802 (v1), https://arxiv.org/abs/2305.10802v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_10802.Model
public import Papers.arxiv_2305_10802.Equilibrium
public import Papers.arxiv_2305_10802.RankineHugoniot
public import Papers.arxiv_2305_10802.SubshockCurve

import Papers.arxiv_2305_10802.CaseClassification
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sub-Shock Classification Table, Section 5 Numerical Points, and Case B$_3$ Analysis

Formalizes Table 1, Figures 1–7, and the Section 5 numerical
parameters and circles I–XI (`\label{sec:Numerical}`, lines 503–668) of Ruggeri–Taniguchi
(`arXiv:2305.10802v1`), proved entirely under standard Lean axioms.

## Main declarations

- `SubshockPossibility`, `ClassificationOutcome`, `classifySubshock`, `table1Outcome`,
  `table1Outcome_injective`: formalization of the sub-shock classification decision rule and the
  19 regions of Table 1.
- `classifySubshock_s1_ne_maybe`, `classifySubshock_s2_ne_yes`,
  `classifySubshock_s1_yes_imp_s1E_yes`,
  `classifySubshock_s2E_maybe_imp_s2_maybe`, `classifySubshock_caseA4_equiv`,
  `classifySubshock_caseB_s1_yes_imp_s2_maybe`: structural laws explaining the entries and
  region inclusions across Cases A$_1$–A$_4$ and B$_1$–B$_3$.
- `region_realized`: realization of all 19 regions of Table 1 using rational parameter points
  from Figures 1, 5, 6, and 7.
- `numerical_stability_params`, `circleI_region10`–`circleXI_region18_text`: verification of
  the Section 5 stability parameters and all 11 circles I–XI from Figure 2 and Figures 8–12.
- `exists_caseB3_outside_table1_no_maybe_no_yes`,
  `exists_caseB3_outside_table1_yes_maybe_no_yes`: proof that Case B$_3$ ($\mu > \gamma_1 /
  \gamma_2$) admits two physically valid parameter tuples whose classification outcomes lie
  outside Table 1.

## Source correspondence

- `arXiv_shock_binary_ET6.tex` (`arXiv:2305.10802v1`):
  - Table 1 (`\label{tbl:classification}`, lines 503–530) and Figures 1–7 (lines 418–501):
    `SubshockPossibility`, `ClassificationOutcome`, `classifySubshock`, `table1Outcome`,
    `table1Outcome_injective`, `region_realized`, and structural laws.
  - Section 5 (`\label{sec:Numerical}`, lines 562–668) and Figures 8–12:
    `numerical_stability_params`, `circleI_region10`–`circleXI_region18_text`.

## Formalization Notes

- Section 5 prose (line 651) writes $c_0 = 0.7$ for circles X and XI whereas the Figure 12
  caption (line 665) and Figure 2 plot write $c_0 = 0.75$; both $c_0 = 3/4$ and $c_0 = 7/10$ yield
  Region 17 at $M_0 = 3/2$ and Region 18 at $M_0 = 17/10$ (`circleX_region17_fig12`,
  `circleX_region17_text`, `circleXI_region18_fig12`, `circleXI_region18_text`).
- Table 1 omits two physically valid classification tuples that
  arise in Case B$_3$ ($\mu > \gamma_1 / \gamma_2$): `(no, maybe, no, yes)` and
  `(yes, maybe, no, yes)` (`exists_caseB3_outside_table1_no_maybe_no_yes`,
  `exists_caseB3_outside_table1_yes_maybe_no_yes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_10802

section ClassificationOutcomeAndTable1

/-- Possibility of sub-shock formation for a constituent in a shock profile. -/
inductive SubshockPossibility
  /-- Sub-shock formation is excluded. -/
  | no
  /-- Necessary condition holds, not in general sufficient (`0/0` apparent singularity
  possible). -/
  | maybe
  /-- Necessary and sufficient condition holds. -/
  | yes
  deriving DecidableEq, Repr

/-- Four-component sub-shock classification outcome `(S₁, S₂, S₁^(E), S₂^(E))` comparing the
RET$_6$ theory against the Eulerian binary mixture theory. -/
@[ext]
structure ClassificationOutcome where
  /-- Sub-shock possibility for light constituent 1 in RET$_6$. -/
  s1 : SubshockPossibility
  /-- Sub-shock possibility for heavy constituent 2 in RET$_6$. -/
  s2 : SubshockPossibility
  /-- Sub-shock possibility for light constituent 1 in the Eulerian mixture theory. -/
  s1E : SubshockPossibility
  /-- Sub-shock possibility for heavy constituent 2 in the Eulerian mixture theory. -/
  s2E : SubshockPossibility
  deriving DecidableEq, Repr

/-- Sub-shock classification decision rule as a function of $(\gamma_1, \gamma_2, \mu, c_0, M_0)$.
-/
def classifySubshock (γ₁ γ₂ μ c₀ M₀ : ℝ) : ClassificationOutcome :=
  let γ₀ := mixGamma γ₁ γ₂ μ c₀
  let s1 := if m10 μ γ₀ c₀ < M₀ then .yes else .no
  let s2 := if m20 μ γ₀ c₀ < M₀ ∧ M₀ < m2I μ γ₀ c₀ M₀ then .maybe else .no
  let s1E :=
    if μ ≤ γ₁ / γ₂ then
      if m10E μ γ₀ γ₁ c₀ < M₀ then .yes else .no
    else
      if m10E μ γ₀ γ₁ c₀ < M₀ ∧ M₀ < m1IE μ γ₀ γ₁ c₀ M₀ then .maybe else .no
  let s2E :=
    if μ < γ₁ / γ₂ then
      if m20E μ γ₀ γ₂ c₀ < M₀ ∧ M₀ < m2IE μ γ₀ γ₂ c₀ M₀ then .maybe else .no
    else
      if m20E μ γ₀ γ₂ c₀ < M₀ then .yes else .no
  ⟨s1, s2, s1E, s2E⟩

/-- Defining equation of `classifySubshock`. -/
theorem classifySubshock_def (γ₁ γ₂ μ c₀ M₀ : ℝ) :
    classifySubshock γ₁ γ₂ μ c₀ M₀ =
      let γ₀ := mixGamma γ₁ γ₂ μ c₀
      ⟨if m10 μ γ₀ c₀ < M₀ then .yes else .no,
       if m20 μ γ₀ c₀ < M₀ ∧ M₀ < m2I μ γ₀ c₀ M₀ then .maybe else .no,
       if μ ≤ γ₁ / γ₂ then
         if m10E μ γ₀ γ₁ c₀ < M₀ then .yes else .no
       else
         if m10E μ γ₀ γ₁ c₀ < M₀ ∧ M₀ < m1IE μ γ₀ γ₁ c₀ M₀ then .maybe else .no,
       if μ < γ₁ / γ₂ then
         if m20E μ γ₀ γ₂ c₀ < M₀ ∧ M₀ < m2IE μ γ₀ γ₂ c₀ M₀ then .maybe else .no
       else
         if m20E μ γ₀ γ₂ c₀ < M₀ then .yes else .no⟩ := by
  rfl

/-- Component `s1` of `classifySubshock`. -/
@[simp, grind =]
theorem classifySubshock_s1 (γ₁ γ₂ μ c₀ M₀ : ℝ) :
    (classifySubshock γ₁ γ₂ μ c₀ M₀).s1 =
      if m10 μ (mixGamma γ₁ γ₂ μ c₀) c₀ < M₀ then .yes else .no := by rfl

/-- Component `s2` of `classifySubshock`. -/
@[simp, grind =]
theorem classifySubshock_s2 (γ₁ γ₂ μ c₀ M₀ : ℝ) :
    (classifySubshock γ₁ γ₂ μ c₀ M₀).s2 =
      if m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ < M₀ ∧
          M₀ < m2I μ (mixGamma γ₁ γ₂ μ c₀) c₀ M₀ then .maybe else .no := by rfl

/-- Component `s1E` of `classifySubshock`. -/
@[simp, grind =]
theorem classifySubshock_s1E (γ₁ γ₂ μ c₀ M₀ : ℝ) :
    (classifySubshock γ₁ γ₂ μ c₀ M₀).s1E =
      let γ₀ := mixGamma γ₁ γ₂ μ c₀
      if μ ≤ γ₁ / γ₂ then
        if m10E μ γ₀ γ₁ c₀ < M₀ then .yes else .no
      else
        if m10E μ γ₀ γ₁ c₀ < M₀ ∧ M₀ < m1IE μ γ₀ γ₁ c₀ M₀ then .maybe else .no := by rfl

/-- Component `s2E` of `classifySubshock`. -/
@[simp, grind =]
theorem classifySubshock_s2E (γ₁ γ₂ μ c₀ M₀ : ℝ) :
    (classifySubshock γ₁ γ₂ μ c₀ M₀).s2E =
      let γ₀ := mixGamma γ₁ γ₂ μ c₀
      if μ < γ₁ / γ₂ then
        if m20E μ γ₀ γ₂ c₀ < M₀ ∧ M₀ < m2IE μ γ₀ γ₂ c₀ M₀ then .maybe else .no
      else
        if m20E μ γ₀ γ₂ c₀ < M₀ then .yes else .no := by rfl

/-- Component `s1E` when $\mu \le \gamma_1 / \gamma_2$. -/
theorem classifySubshock_s1E_of_le {γ₁ γ₂ μ c₀ M₀ : ℝ} (hμ : μ ≤ γ₁ / γ₂) :
    (classifySubshock γ₁ γ₂ μ c₀ M₀).s1E =
      if m10E μ (mixGamma γ₁ γ₂ μ c₀) γ₁ c₀ < M₀ then .yes else .no := by
  rw [classifySubshock_s1E]; dsimp only
  exact ite_eq_left_iff.mpr fun h ↦ absurd hμ h

/-- Component `s1E` when $\gamma_1 / \gamma_2 < \mu$. -/
theorem classifySubshock_s1E_of_gt {γ₁ γ₂ μ c₀ M₀ : ℝ} (hμ : γ₁ / γ₂ < μ) :
    (classifySubshock γ₁ γ₂ μ c₀ M₀).s1E =
      let γ₀ := mixGamma γ₁ γ₂ μ c₀
      if m10E μ γ₀ γ₁ c₀ < M₀ ∧ M₀ < m1IE μ γ₀ γ₁ c₀ M₀ then .maybe else .no := by
  rw [classifySubshock_s1E]; dsimp only
  exact ite_eq_right_iff.mpr fun h ↦ absurd hμ (not_lt.mpr h)

/-- Component `s2E` when $\mu < \gamma_1 / \gamma_2$. -/
theorem classifySubshock_s2E_of_lt {γ₁ γ₂ μ c₀ M₀ : ℝ} (hμ : μ < γ₁ / γ₂) :
    (classifySubshock γ₁ γ₂ μ c₀ M₀).s2E =
      let γ₀ := mixGamma γ₁ γ₂ μ c₀
      if m20E μ γ₀ γ₂ c₀ < M₀ ∧ M₀ < m2IE μ γ₀ γ₂ c₀ M₀ then .maybe else .no := by
  rw [classifySubshock_s2E]; dsimp only
  exact ite_eq_left_iff.mpr fun h ↦ absurd hμ h

/-- Component `s2E` when $\gamma_1 / \gamma_2 \le \mu$. -/
theorem classifySubshock_s2E_of_ge {γ₁ γ₂ μ c₀ M₀ : ℝ} (hμ : γ₁ / γ₂ ≤ μ) :
    (classifySubshock γ₁ γ₂ μ c₀ M₀).s2E =
      if m20E μ (mixGamma γ₁ γ₂ μ c₀) γ₂ c₀ < M₀ then .yes else .no := by
  rw [classifySubshock_s2E]; dsimp only
  exact ite_eq_right_iff.mpr fun h ↦ absurd hμ (not_le.mpr h)

/-- Lookup table encoding Regions 1–19 (indices `0`–`18`) of Table 1
(`\label{tbl:classification}`, lines 511–529). -/
def table1Outcome (r : Fin 19) : ClassificationOutcome :=
  match r with
  | ⟨0, _⟩ => ⟨.no, .no, .no, .no⟩
  | ⟨1, _⟩ => ⟨.no, .no, .no, .maybe⟩
  | ⟨2, _⟩ => ⟨.no, .no, .no, .yes⟩
  | ⟨3, _⟩ => ⟨.no, .no, .maybe, .no⟩
  | ⟨4, _⟩ => ⟨.no, .no, .maybe, .yes⟩
  | ⟨5, _⟩ => ⟨.no, .no, .yes, .no⟩
  | ⟨6, _⟩ => ⟨.no, .no, .yes, .maybe⟩
  | ⟨7, _⟩ => ⟨.no, .no, .yes, .yes⟩
  | ⟨8, _⟩ => ⟨.no, .maybe, .no, .no⟩
  | ⟨9, _⟩ => ⟨.no, .maybe, .no, .maybe⟩
  | ⟨10, _⟩ => ⟨.no, .maybe, .maybe, .yes⟩
  | ⟨11, _⟩ => ⟨.no, .maybe, .yes, .no⟩
  | ⟨12, _⟩ => ⟨.no, .maybe, .yes, .maybe⟩
  | ⟨13, _⟩ => ⟨.no, .maybe, .yes, .yes⟩
  | ⟨14, _⟩ => ⟨.yes, .no, .yes, .no⟩
  | ⟨15, _⟩ => ⟨.yes, .maybe, .maybe, .yes⟩
  | ⟨16, _⟩ => ⟨.yes, .maybe, .yes, .no⟩
  | ⟨17, _⟩ => ⟨.yes, .maybe, .yes, .maybe⟩
  | ⟨18, _⟩ => ⟨.yes, .maybe, .yes, .yes⟩
  | ⟨_ + 19, h⟩ => absurd h (by omega)

/-- Defining equation of `table1Outcome`. -/
theorem table1Outcome_def (r : Fin 19) :
    table1Outcome r = match r with
      | ⟨0, _⟩ => ⟨.no, .no, .no, .no⟩
      | ⟨1, _⟩ => ⟨.no, .no, .no, .maybe⟩
      | ⟨2, _⟩ => ⟨.no, .no, .no, .yes⟩
      | ⟨3, _⟩ => ⟨.no, .no, .maybe, .no⟩
      | ⟨4, _⟩ => ⟨.no, .no, .maybe, .yes⟩
      | ⟨5, _⟩ => ⟨.no, .no, .yes, .no⟩
      | ⟨6, _⟩ => ⟨.no, .no, .yes, .maybe⟩
      | ⟨7, _⟩ => ⟨.no, .no, .yes, .yes⟩
      | ⟨8, _⟩ => ⟨.no, .maybe, .no, .no⟩
      | ⟨9, _⟩ => ⟨.no, .maybe, .no, .maybe⟩
      | ⟨10, _⟩ => ⟨.no, .maybe, .maybe, .yes⟩
      | ⟨11, _⟩ => ⟨.no, .maybe, .yes, .no⟩
      | ⟨12, _⟩ => ⟨.no, .maybe, .yes, .maybe⟩
      | ⟨13, _⟩ => ⟨.no, .maybe, .yes, .yes⟩
      | ⟨14, _⟩ => ⟨.yes, .no, .yes, .no⟩
      | ⟨15, _⟩ => ⟨.yes, .maybe, .maybe, .yes⟩
      | ⟨16, _⟩ => ⟨.yes, .maybe, .yes, .no⟩
      | ⟨17, _⟩ => ⟨.yes, .maybe, .yes, .maybe⟩
      | ⟨18, _⟩ => ⟨.yes, .maybe, .yes, .yes⟩
      | ⟨_ + 19, h⟩ => absurd h (by omega) := by
  rfl

/-- All 19 rows of Table 1 are pairwise distinct. -/
theorem table1Outcome_injective : Function.Injective table1Outcome := by
  intro a b h
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide)

/-- In RET$_6$, constituent 1 never takes the `maybe` sub-shock outcome. -/
theorem classifySubshock_s1_ne_maybe (γ₁ γ₂ μ c₀ M₀ : ℝ) :
    (classifySubshock γ₁ γ₂ μ c₀ M₀).s1 ≠ .maybe := by
  rw [classifySubshock_s1]; split_ifs <;> decide

/-- In RET$_6$, constituent 2 never takes the `yes` sub-shock outcome. -/
theorem classifySubshock_s2_ne_yes (γ₁ γ₂ μ c₀ M₀ : ℝ) :
    (classifySubshock γ₁ γ₂ μ c₀ M₀).s2 ≠ .yes := by
  rw [classifySubshock_s2]; split_ifs <;> decide

/-- When $\mu \le \gamma_1 / \gamma_2$, a constituent-1 sub-shock in RET$_6$ forces a
constituent-1 sub-shock in the Eulerian theory (since $M_{10}^{(E)} < M_{10}$). -/
theorem classifySubshock_s1_yes_imp_s1E_yes {γ₁ γ₂ μ c₀ M₀ : ℝ}
    (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3) (hγ₂ : 1 < γ₂) (hμ₀ : 0 < μ)
    (hμ_le : μ ≤ γ₁ / γ₂) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1)
    (hs1 : (classifySubshock γ₁ γ₂ μ c₀ M₀).s1 = .yes) :
    (classifySubshock γ₁ γ₂ μ c₀ M₀).s1E = .yes := by
  rw [classifySubshock_s1] at hs1
  split_ifs at hs1 with hlt
  have hγ₀ : 0 < mixGamma γ₁ γ₂ μ c₀ :=
    zero_lt_one.trans (mixGamma_gt_one hγ₁ hγ₂ hμ₀ hc₀ hc₁)
  have hm : m10E μ (mixGamma γ₁ γ₂ μ c₀) γ₁ c₀ < m10 μ (mixGamma γ₁ γ₂ μ c₀) c₀ :=
    m10E_lt_m10 hμ₀ hγ₀ hγ₁' hc₀ hc₁
  rw [classifySubshock_s1E_of_le hμ_le]
  split_ifs with hE
  · rfl
  · exact absurd (hm.trans hlt) hE

/-- When $\mu < \gamma_1 / \gamma_2$ and $M_{20} < M_0$, an Eulerian `maybe` outcome for
constituent 2 implies a RET$_6$ `maybe` outcome for constituent 2 (since $M_{2\mathrm{I}}^{(E)}
< M_{2\mathrm{I}}$). -/
theorem classifySubshock_s2E_maybe_imp_s2_maybe {γ₁ γ₂ μ c₀ M₀ : ℝ}
    (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ₀ : 0 < μ)
    (hμ_lt : μ < γ₁ / γ₂) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hM₀ : 1 ≤ M₀)
    (hm20 : m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ < M₀)
    (hs2E : (classifySubshock γ₁ γ₂ μ c₀ M₀).s2E = .maybe) :
    (classifySubshock γ₁ γ₂ μ c₀ M₀).s2 = .maybe := by
  rw [classifySubshock_s2E_of_lt hμ_lt] at hs2E
  dsimp only at hs2E
  split_ifs at hs2E with hE
  have hγ₀ : 1 < mixGamma γ₁ γ₂ μ c₀ := mixGamma_gt_one hγ₁ hγ₂ hμ₀ hc₀ hc₁
  have hlt := m2IE_lt_m2I hμ₀ hγ₀ hγ₂' hc₀ hc₁ hM₀
  rw [classifySubshock_s2]
  split_ifs with h2
  · rfl
  · exact absurd ⟨hm20, hE.2.trans hlt⟩ h2

/-- In Case A$_4$ ($\mu = \frac{3}{5}\gamma_1$), the curve $M_{20}$ coincides with
$M_{10}^{(E)}$ and $M_{20} \ge 1$ on $[0, 1]$, so `s2 = .maybe ↔ s1E = .yes` (explaining why
only Regions 1, 2, 12, 13, 18 appear in Figure 4). -/
theorem classifySubshock_caseA4_equiv {γ₁ γ₂ μ c₀ M₀ : ℝ}
    (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3)
    (hμ : μ = 3 / 5 * γ₁) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    (classifySubshock γ₁ γ₂ μ c₀ M₀).s2 = .maybe ↔
      (classifySubshock γ₁ γ₂ μ c₀ M₀).s1E = .yes := by
  have hμ₀ : 0 < μ := by linarith
  have hμ_le : μ ≤ γ₁ / γ₂ := by
    have hinv : (3 / 5 : ℝ) < γ₂⁻¹ := by
      rw [lt_inv_comm₀ (by positivity) (by positivity)]; linarith
    have hmul : 3 / 5 * γ₁ < γ₂⁻¹ * γ₁ := mul_lt_mul_of_pos_right hinv (by linarith)
    rw [div_eq_mul_inv]; linarith
  have hm_eq : m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ = m10E μ (mixGamma γ₁ γ₂ μ c₀) γ₁ c₀ := by
    rw [m20_def, m10E_def, hμ]; congr 1
    rw [mul_assoc 3, div_mul_eq_div_div, show 5 * (3 / 5 * γ₁) / 3 = γ₁ by ring]
  have hm20_ge : 1 ≤ m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ := by
    rcases hc₁.eq_or_lt with rfl | hlt
    · have hc := m20_c0Star_eq_one hγ₁ hγ₂ hγ₂' hμ₀ hμ.le
      rw [c0Star_eq_one hμ] at hc
      exact hc.ge
    · exact (m20_gt_one_of_ge_caseA_threshold hγ₁ hγ₂ hγ₂' hμ.ge ⟨hc₀, hlt⟩).le
  rw [classifySubshock_s2, classifySubshock_s1E_of_le hμ_le]
  constructor
  · intro hs2
    split_ifs at hs2 with h2
    split_ifs with hE
    · rfl
    · exact absurd (hm_eq ▸ h2.1) hE
  · intro hs1E
    split_ifs at hs1E with hE
    have hm20_lt : m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ < M₀ := hm_eq.symm ▸ hE
    have hM₀ : 1 < M₀ := lt_of_le_of_lt hm20_ge hm20_lt
    have hm2I := m2I_gt_self_of_one_le_m20 hγ₁ hγ₂ hμ₀ hc₀ hc₁ hm20_ge hM₀
    split_ifs with h2
    · rfl
    · exact absurd ⟨hm20_lt, hm2I⟩ h2

/-- For $\frac{3}{5}\gamma_1 \le \mu \le 1$, a constituent-1 sub-shock in RET$_6$ implies a
possible constituent-2 sub-shock in RET$_6$. -/
theorem classifySubshock_caseB_s1_yes_imp_s2_maybe {γ₁ γ₂ μ c₀ M₀ : ℝ}
    (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ₁ : μ ≤ 1)
    (hμ_ge : 3 / 5 * γ₁ ≤ μ) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hM₀ : 1 < M₀)
    (hs1 : (classifySubshock γ₁ γ₂ μ c₀ M₀).s1 = .yes) :
    (classifySubshock γ₁ γ₂ μ c₀ M₀).s2 = .maybe := by
  have hμ₀ : 0 < μ := by linarith
  have hγ₀ : 1 < mixGamma γ₁ γ₂ μ c₀ := mixGamma_gt_one hγ₁ hγ₂ hμ₀ hc₀ hc₁
  have hm20_ge : 1 ≤ m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ := by
    rcases hc₁.eq_or_lt with rfl | hlt
    · rw [m20_def, mixGamma_one hγ₁.ne']
      apply Real.le_sqrt_of_sq_le
      rw [one_pow, le_div_iff₀ (by positivity)]
      linarith
    · exact (m20_gt_one_of_ge_caseA_threshold hγ₁ hγ₂ hγ₂' hμ_ge ⟨hc₀, hlt⟩).le
  rw [classifySubshock_s1] at hs1
  split_ifs at hs1 with h1
  have hm20_le : m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ ≤ m10 μ (mixGamma γ₁ γ₂ μ c₀) c₀ :=
    m20_le_m10 hμ₀.le hμ₁ (by linarith) hc₀ hc₁
  have hm20_lt : m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ < M₀ := lt_of_le_of_lt hm20_le h1
  have hm2I := m2I_gt_self_of_one_le_m20 hγ₁ hγ₂ hμ₀ hc₀ hc₁ hm20_ge hM₀
  rw [classifySubshock_s2]
  split_ifs with h2
  · rfl
  · exact absurd ⟨hm20_lt, hm2I⟩ h2

end ClassificationOutcomeAndTable1

section RationalEvaluationHelper

private lemma classifySubshock_rat_eq {γ₁ γ₂ μ c₀ M₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hμ : 0 < μ) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hM₀ : 1 ≤ M₀) :
    let D := c₀ + (1 - c₀) * μ
    let γ₀ := 1 + D / (c₀ / (γ₁ - 1) + (1 - c₀) * μ / (γ₂ - 1))
    let q10 := 5 / (3 * γ₀ * D)
    let q20 := 5 * μ / (3 * γ₀ * D)
    let q10E := γ₁ / (γ₀ * D)
    let q20E := γ₂ * μ / (γ₀ * D)
    let postGt (q : ℝ) : Prop := (γ₀ - 1) * q + 2 < (2 * γ₀ * q - γ₀ + 1) * M₀ ^ 2
    classifySubshock γ₁ γ₂ μ c₀ M₀ =
      ⟨if q10 < M₀ ^ 2 then .yes else .no,
       if q20 < M₀ ^ 2 ∧ postGt q20 then .maybe else .no,
       if μ ≤ γ₁ / γ₂ then
         if q10E < M₀ ^ 2 then .yes else .no
       else
         if q10E < M₀ ^ 2 ∧ postGt q10E then .maybe else .no,
       if μ < γ₁ / γ₂ then
         if q20E < M₀ ^ 2 ∧ postGt q20E then .maybe else .no
       else
         if q20E < M₀ ^ 2 then .yes else .no⟩ := by
  have hD : 0 < c₀ + (1 - c₀) * μ := by rcases hc₀.eq_or_lt with rfl | hc <;> nlinarith
  have hγ₀_gt : 1 < mixGamma γ₁ γ₂ μ c₀ := mixGamma_gt_one hγ₁ hγ₂ hμ hc₀ hc₁
  have hγ₀_pos : 0 < mixGamma γ₁ γ₂ μ c₀ := by linarith
  have hM₀_pos : 0 < M₀ := by linarith
  have hγ₀_eq : mixGamma γ₁ γ₂ μ c₀ =
      1 + (c₀ + (1 - c₀) * μ) / (c₀ / (γ₁ - 1) + (1 - c₀) * μ / (γ₂ - 1)) :=
    mixGamma_def γ₁ γ₂ μ c₀
  have hm10_iff : m10 μ (mixGamma γ₁ γ₂ μ c₀) c₀ < M₀ ↔
      5 / (3 * mixGamma γ₁ γ₂ μ c₀ * (c₀ + (1 - c₀) * μ)) < M₀ ^ 2 := by
    rw [m10_def, Real.sqrt_lt' hM₀_pos]
  have hm20_iff : m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ < M₀ ↔
      5 * μ / (3 * mixGamma γ₁ γ₂ μ c₀ * (c₀ + (1 - c₀) * μ)) < M₀ ^ 2 := by
    rw [m20_def, Real.sqrt_lt' hM₀_pos]
  have hm10E_iff : m10E μ (mixGamma γ₁ γ₂ μ c₀) γ₁ c₀ < M₀ ↔
      γ₁ / (mixGamma γ₁ γ₂ μ c₀ * (c₀ + (1 - c₀) * μ)) < M₀ ^ 2 := by
    rw [m10E_def, Real.sqrt_lt' hM₀_pos]
  have hm20E_iff : m20E μ (mixGamma γ₁ γ₂ μ c₀) γ₂ c₀ < M₀ ↔
      γ₂ * μ / (mixGamma γ₁ γ₂ μ c₀ * (c₀ + (1 - c₀) * μ)) < M₀ ^ 2 := by
    rw [m20E_def, Real.sqrt_lt' hM₀_pos]
  have hm20_nn : 0 ≤ m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ := by
    rw [m20_def]; exact Real.sqrt_nonneg _
  have hm20_sq : m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ ^ 2 =
      5 * μ / (3 * mixGamma γ₁ γ₂ μ c₀ * (c₀ + (1 - c₀) * μ)) := by
    rw [m20_def]; exact Real.sq_sqrt (by positivity)
  have hm10E_nn : 0 ≤ m10E μ (mixGamma γ₁ γ₂ μ c₀) γ₁ c₀ := by
    rw [m10E_def]; exact Real.sqrt_nonneg _
  have hm10E_sq : m10E μ (mixGamma γ₁ γ₂ μ c₀) γ₁ c₀ ^ 2 =
      γ₁ / (mixGamma γ₁ γ₂ μ c₀ * (c₀ + (1 - c₀) * μ)) := by
    rw [m10E_def]; exact Real.sq_sqrt (by positivity)
  have hm20E_nn : 0 ≤ m20E μ (mixGamma γ₁ γ₂ μ c₀) γ₂ c₀ := by
    rw [m20E_def]; exact Real.sqrt_nonneg _
  have hm20E_sq : m20E μ (mixGamma γ₁ γ₂ μ c₀) γ₂ c₀ ^ 2 =
      γ₂ * μ / (mixGamma γ₁ γ₂ μ c₀ * (c₀ + (1 - c₀) * μ)) := by
    rw [m20E_def]; exact Real.sq_sqrt (by positivity)
  have hm2I_iff : M₀ < m2I μ (mixGamma γ₁ γ₂ μ c₀) c₀ M₀ ↔
      (mixGamma γ₁ γ₂ μ c₀ - 1) *
          (5 * μ / (3 * mixGamma γ₁ γ₂ μ c₀ * (c₀ + (1 - c₀) * μ))) + 2 <
        (2 * mixGamma γ₁ γ₂ μ c₀ *
          (5 * μ / (3 * mixGamma γ₁ γ₂ μ c₀ * (c₀ + (1 - c₀) * μ))) -
          mixGamma γ₁ γ₂ μ c₀ + 1) * M₀ ^ 2 := by
    rw [m2I_eq_postShockCharMach hμ hγ₀_pos hc₀ hc₁,
      postShockCharMach_gt_self_iff hm20_nn hγ₀_gt hM₀, hm20_sq]
  have hm1IE_iff : M₀ < m1IE μ (mixGamma γ₁ γ₂ μ c₀) γ₁ c₀ M₀ ↔
      (mixGamma γ₁ γ₂ μ c₀ - 1) *
          (γ₁ / (mixGamma γ₁ γ₂ μ c₀ * (c₀ + (1 - c₀) * μ))) + 2 <
        (2 * mixGamma γ₁ γ₂ μ c₀ *
          (γ₁ / (mixGamma γ₁ γ₂ μ c₀ * (c₀ + (1 - c₀) * μ))) -
          mixGamma γ₁ γ₂ μ c₀ + 1) * M₀ ^ 2 := by
    rw [m1IE_eq_postShockCharMach hμ hγ₀_pos (by linarith) hc₀ hc₁,
      postShockCharMach_gt_self_iff hm10E_nn hγ₀_gt hM₀, hm10E_sq]
  have hm2IE_iff : M₀ < m2IE μ (mixGamma γ₁ γ₂ μ c₀) γ₂ c₀ M₀ ↔
      (mixGamma γ₁ γ₂ μ c₀ - 1) *
          (γ₂ * μ / (mixGamma γ₁ γ₂ μ c₀ * (c₀ + (1 - c₀) * μ))) + 2 <
        (2 * mixGamma γ₁ γ₂ μ c₀ *
          (γ₂ * μ / (mixGamma γ₁ γ₂ μ c₀ * (c₀ + (1 - c₀) * μ))) -
          mixGamma γ₁ γ₂ μ c₀ + 1) * M₀ ^ 2 := by
    rw [m2IE_eq_postShockCharMach hμ hγ₀_pos (by linarith) hc₀ hc₁,
      postShockCharMach_gt_self_iff hm20E_nn hγ₀_gt hM₀, hm20E_sq]
  rw [classifySubshock_def]
  simp only [hm10_iff, hm20_iff, hm10E_iff, hm20E_iff, hm2I_iff, hm1IE_iff, hm2IE_iff, ← hγ₀_eq]

private lemma classifySubshock_eval {γ₁ γ₂ μ c₀ M₀ : ℝ} {out : ClassificationOutcome}
    (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hμ : 0 < μ) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hM₀ : 1 ≤ M₀)
    (h : let D := c₀ + (1 - c₀) * μ
      let γ₀ := 1 + D / (c₀ / (γ₁ - 1) + (1 - c₀) * μ / (γ₂ - 1))
      let q10 := 5 / (3 * γ₀ * D)
      let q20 := 5 * μ / (3 * γ₀ * D)
      let q10E := γ₁ / (γ₀ * D)
      let q20E := γ₂ * μ / (γ₀ * D)
      let postGt (q : ℝ) : Prop := (γ₀ - 1) * q + 2 < (2 * γ₀ * q - γ₀ + 1) * M₀ ^ 2
      ⟨if q10 < M₀ ^ 2 then .yes else .no,
       if q20 < M₀ ^ 2 ∧ postGt q20 then .maybe else .no,
       if μ ≤ γ₁ / γ₂ then
         if q10E < M₀ ^ 2 then .yes else .no
       else
         if q10E < M₀ ^ 2 ∧ postGt q10E then .maybe else .no,
       if μ < γ₁ / γ₂ then
         if q20E < M₀ ^ 2 ∧ postGt q20E then .maybe else .no
       else
         if q20E < M₀ ^ 2 then .yes else .no⟩ = out) :
    classifySubshock γ₁ γ₂ μ c₀ M₀ = out :=
  (classifySubshock_rat_eq hγ₁ hγ₂ hμ hc₀ hc₁ hM₀).trans h

end RationalEvaluationHelper

section Table1Realizations

private lemma realize_witness {γ₁ γ₂ μ c₀ M₀ : ℝ} {r : Fin 19}
    (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3)
    (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1) (hc₀ : c₀ ∈ Set.Ioo 0 1) (hM₀ : 1 < M₀)
    (hcls : classifySubshock γ₁ γ₂ μ c₀ M₀ = table1Outcome r) :
    ∃ γ₁ γ₂ μ c₀ M₀, 1 < γ₁ ∧ γ₁ < 5 / 3 ∧ 1 < γ₂ ∧ γ₂ < 5 / 3 ∧
      0 < μ ∧ μ ≤ 1 ∧ c₀ ∈ Set.Ioo 0 1 ∧ 1 < M₀ ∧
      classifySubshock γ₁ γ₂ μ c₀ M₀ = table1Outcome r :=
  ⟨γ₁, γ₂, μ, c₀, M₀, hγ₁, hγ₁', hγ₂, hγ₂', hμ₀, hμ₁, hc₀, hM₀, hcls⟩

/-- All 19 regions of Table 1 are realized by physically valid
parameter tuples `(γ₁, γ₂, μ, c₀, M₀)` from Figures 1, 5, 6, and 7. -/
theorem region_realized :
    ∀ r : Fin 19, ∃ γ₁ γ₂ μ c₀ M₀,
      1 < γ₁ ∧ γ₁ < 5 / 3 ∧ 1 < γ₂ ∧ γ₂ < 5 / 3 ∧
      0 < μ ∧ μ ≤ 1 ∧ c₀ ∈ Set.Ioo 0 1 ∧ 1 < M₀ ∧
      classifySubshock γ₁ γ₂ μ c₀ M₀ = table1Outcome r := by
  intro r
  fin_cases r
  · refine realize_witness (γ₁ := 7 / 5) (γ₂ := 9 / 7) (μ := 1 / 10) (c₀ := 1 / 50)
      (M₀ := 101 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ?_
    exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)
  · refine realize_witness (γ₁ := 7 / 5) (γ₂ := 9 / 7) (μ := 1 / 10) (c₀ := 1 / 200)
      (M₀ := 103 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ?_
    exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)
  · refine realize_witness (γ₁ := 7 / 6) (γ₂ := 7 / 5) (μ := 9 / 10) (c₀ := 1 / 50)
      (M₀ := 101 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ?_
    exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)
  · refine realize_witness (γ₁ := 7 / 6) (γ₂ := 7 / 5) (μ := 9 / 10) (c₀ := 4 / 25)
      (M₀ := 51 / 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ?_
    exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)
  · refine realize_witness (γ₁ := 7 / 6) (γ₂ := 7 / 5) (μ := 9 / 10) (c₀ := 1 / 50)
      (M₀ := 26 / 25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ?_
    exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)
  · refine realize_witness (γ₁ := 7 / 5) (γ₂ := 9 / 7) (μ := 1 / 10) (c₀ := 13 / 50)
      (M₀ := 44 / 25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ?_
    exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)
  · refine realize_witness (γ₁ := 7 / 6) (γ₂ := 7 / 5) (μ := 3 / 4) (c₀ := 1 / 50)
      (M₀ := 53 / 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ?_
    exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)
  · refine realize_witness (γ₁ := 7 / 6) (γ₂ := 7 / 5) (μ := 5 / 6) (c₀ := 1 / 50)
      (M₀ := 101 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ?_
    exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)
  · refine realize_witness (γ₁ := 7 / 5) (γ₂ := 9 / 7) (μ := 1 / 10) (c₀ := 1 / 50)
      (M₀ := 21 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ?_
    exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)
  · refine realize_witness (γ₁ := 7 / 5) (γ₂ := 9 / 7) (μ := 1 / 10) (c₀ := 1 / 50)
      (M₀ := 11 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ?_
    exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)
  · refine realize_witness (γ₁ := 7 / 6) (γ₂ := 7 / 5) (μ := 9 / 10) (c₀ := 1 / 50)
      (M₀ := 11 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ?_
    exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)
  · refine realize_witness (γ₁ := 7 / 5) (γ₂ := 9 / 7) (μ := 1 / 10) (c₀ := 1 / 5)
      (M₀ := 48 / 25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ?_
    exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)
  · refine realize_witness (γ₁ := 7 / 5) (γ₂ := 9 / 7) (μ := 1 / 10) (c₀ := 2 / 25)
      (M₀ := 62 / 25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ?_
    exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)
  · refine realize_witness (γ₁ := 7 / 6) (γ₂ := 7 / 5) (μ := 5 / 6) (c₀ := 1 / 50)
      (M₀ := 11 / 10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ?_
    exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)
  · refine realize_witness (γ₁ := 7 / 5) (γ₂ := 9 / 7) (μ := 1 / 10) (c₀ := 7 / 25)
      (M₀ := 93 / 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ?_
    exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)
  · refine realize_witness (γ₁ := 7 / 6) (γ₂ := 7 / 5) (μ := 9 / 10) (c₀ := 1 / 50)
      (M₀ := 29 / 25) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ?_
    exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)
  · refine realize_witness (γ₁ := 7 / 5) (γ₂ := 9 / 7) (μ := 1 / 10) (c₀ := 11 / 50)
      (M₀ := 203 / 100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ?_
    exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)
  · refine realize_witness (γ₁ := 7 / 5) (γ₂ := 9 / 7) (μ := 1 / 10) (c₀ := 3 / 25)
      (M₀ := 49 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ?_
    exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)
  · refine realize_witness (γ₁ := 7 / 6) (γ₂ := 7 / 5) (μ := 5 / 6) (c₀ := 1 / 50)
      (M₀ := 6 / 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ⟨by norm_num, by norm_num⟩ (by norm_num) ?_
    exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)

end Table1Realizations

section Section5NumericalPoints

/-- Verification that the dimensionless phenomenological parameters chosen in Section 5 satisfy
the thermodynamic stability and positive relaxation-time conditions. -/
theorem numerical_stability_params :
    let ψHat : ℝ := 1 / 5
    let θHat : ℝ := 1 / 5
    let κHat : ℝ := 1 / 5
    let φHat : ℝ := 3 / 10
    let τHat₁ : ℝ := 1
    let τHat₂ : ℝ := 2
    0 < ψHat ∧ 0 < θHat ∧ 0 < θHat * φHat - κHat ^ 2 ∧
      (stabilityMatrix θHat κHat φHat).PosDef ∧ 0 < τHat₁ ∧ 0 < τHat₂ := by
  dsimp only
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num⟩
  rw [stabilityMatrix_posDef_iff]
  norm_num

/-- Circle I of Figure 2 and Figure 8: $(c_0, M_0) = (0.1, 1.2)$ lies in Region 10. -/
theorem circleI_region10 :
    classifySubshock (7 / 5) (9 / 7) (2 / 5) (1 / 10) (6 / 5) = table1Outcome 9 :=
  classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)

/-- Circle II of Figure 2 and Figure 8: $(c_0, M_0) = (0.1, 1.3)$ lies in Region 10. -/
theorem circleII_region10 :
    classifySubshock (7 / 5) (9 / 7) (2 / 5) (1 / 10) (13 / 10) = table1Outcome 9 :=
  classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)

/-- Circle III of Figure 2 and Figure 8: $(c_0, M_0) = (0.1, 1.9)$ lies in Region 18. -/
theorem circleIII_region18 :
    classifySubshock (7 / 5) (9 / 7) (2 / 5) (1 / 10) (19 / 10) = table1Outcome 17 :=
  classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)

/-- Circle IV of Figure 2 and Figure 9: $(c_0, M_0) = (0.15, 1.06)$ lies in Region 9. -/
theorem circleIV_region9 :
    classifySubshock (7 / 5) (9 / 7) (2 / 5) (3 / 20) (53 / 50) = table1Outcome 8 :=
  classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)

/-- Circle V of Figure 2 and Figure 9: $(c_0, M_0) = (0.15, 1.2)$ lies in Region 10. -/
theorem circleV_region10 :
    classifySubshock (7 / 5) (9 / 7) (2 / 5) (3 / 20) (6 / 5) = table1Outcome 9 :=
  classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)

/-- Circle VI of Figure 2 and Figure 10: $(c_0, M_0) = (0.3, 1.2)$ lies in Region 9. -/
theorem circleVI_region9 :
    classifySubshock (7 / 5) (9 / 7) (2 / 5) (3 / 10) (6 / 5) = table1Outcome 8 :=
  classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)

/-- Circle VII of Figure 2 and Figure 10: $(c_0, M_0) = (0.3, 1.3)$ lies in Region 10. -/
theorem circleVII_region10 :
    classifySubshock (7 / 5) (9 / 7) (2 / 5) (3 / 10) (13 / 10) = table1Outcome 9 :=
  classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)

/-- Circle VIII of Figure 2 and Figure 11: $(c_0, M_0) = (0.45, 1.21)$ lies in Region 9. -/
theorem circleVIII_region9 :
    classifySubshock (7 / 5) (9 / 7) (2 / 5) (9 / 20) (121 / 100) = table1Outcome 8 :=
  classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)

/-- Circle IX of Figure 2 and Figure 11: $(c_0, M_0) = (0.45, 1.3)$ lies in Region 12. -/
theorem circleIX_region12 :
    classifySubshock (7 / 5) (9 / 7) (2 / 5) (9 / 20) (13 / 10) = table1Outcome 11 :=
  classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)

/-- Circle X at the Figure 12 caption value $(c_0, M_0) = (0.75, 1.5)$ lies in Region 17. -/
theorem circleX_region17_fig12 :
    classifySubshock (7 / 5) (9 / 7) (2 / 5) (3 / 4) (3 / 2) = table1Outcome 16 :=
  classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)

/-- Circle X at the Section 5 text value $(c_0, M_0) = (0.7, 1.5)$ also lies in Region 17. -/
theorem circleX_region17_text :
    classifySubshock (7 / 5) (9 / 7) (2 / 5) (7 / 10) (3 / 2) = table1Outcome 16 :=
  classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)

/-- Circle XI at the Figure 12 caption value $(c_0, M_0) = (0.75, 1.7)$ lies in Region 18. -/
theorem circleXI_region18_fig12 :
    classifySubshock (7 / 5) (9 / 7) (2 / 5) (3 / 4) (17 / 10) = table1Outcome 17 :=
  classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)

/-- Circle XI at the Section 5 text value $(c_0, M_0) = (0.7, 1.7)$ also lies in Region 18. -/
theorem circleXI_region18_text :
    classifySubshock (7 / 5) (9 / 7) (2 / 5) (7 / 10) (17 / 10) = table1Outcome 17 :=
  classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by rw [table1Outcome_def]; norm_num)

end Section5NumericalPoints

section OutsideTable1CaseB3

/-- Case B$_3$ ($\mu > \gamma_1 / \gamma_2$) admits physically valid parameters producing the
classification tuple `(no, maybe, no, yes)`, which does not appear in Table 1. -/
theorem exists_caseB3_outside_table1_no_maybe_no_yes :
    ∃ γ₁ γ₂ μ c₀ M₀,
      1 < γ₁ ∧ γ₁ < 5 / 3 ∧ 1 < γ₂ ∧ γ₂ < 5 / 3 ∧
      0 < μ ∧ μ ≤ 1 ∧ γ₁ / γ₂ < μ ∧ c₀ ∈ Set.Ioo 0 1 ∧ 1 < M₀ ∧
      classifySubshock γ₁ γ₂ μ c₀ M₀ = ⟨.no, .maybe, .no, .yes⟩ ∧
      ∀ r : Fin 19, table1Outcome r ≠ ⟨.no, .maybe, .no, .yes⟩ := by
  refine ⟨16 / 15, 23 / 15, 19 / 20, 1 / 20, 11 / 10,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_⟩
  · exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · intro r; fin_cases r <;> decide

/-- Case B$_3$ ($\mu > \gamma_1 / \gamma_2$) admits physically valid parameters producing the
classification tuple `(yes, maybe, no, yes)`, which does not appear in Table 1. -/
theorem exists_caseB3_outside_table1_yes_maybe_no_yes :
    ∃ γ₁ γ₂ μ c₀ M₀,
      1 < γ₁ ∧ γ₁ < 5 / 3 ∧ 1 < γ₂ ∧ γ₂ < 5 / 3 ∧
      0 < μ ∧ μ ≤ 1 ∧ γ₁ / γ₂ < μ ∧ c₀ ∈ Set.Ioo 0 1 ∧ 1 < M₀ ∧
      classifySubshock γ₁ γ₂ μ c₀ M₀ = ⟨.yes, .maybe, .no, .yes⟩ ∧
      ∀ r : Fin 19, table1Outcome r ≠ ⟨.yes, .maybe, .no, .yes⟩ := by
  refine ⟨11 / 10, 47 / 30, 19 / 20, 1 / 20, 11 / 10,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_⟩
  · exact classifySubshock_eval (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
  · intro r; fin_cases r <;> decide

end OutsideTable1CaseB3

end Papers.arxiv_2305_10802
