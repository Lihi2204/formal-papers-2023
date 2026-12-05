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

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sub-Shock Topology Classification ($\mathrm{A}_1$–$\mathrm{A}_4$, $\mathrm{B}_1$–$\mathrm{B}_3$)

Formalizes Section 4 (`\label{sezione4}`, `\eqref{state}`, Sections 4.1–4.2, lines 334–501)
of Ruggeri–Taniguchi (`arXiv:2305.10802v1`).

## Main declarations

- `DimensionalStateBridges`: `charVelOne_lt_iff_m10_lt`, `charVelTwo_eq_eqCharVel_iff`,
  `charVelTwo_lt_iff_m20_lt`, `charVelTwo_rh_eq_self_iff`, `self_lt_charVelTwo_rh_iff`.
- `TopologyCases`: `asymThreshold`, `intersectThreshold`, `caseABThreshold`, `eulerEqThreshold`,
  `thresholds_strict_ordering`, `SubshockTopologyCase`, `classifyTopologyCase` (`_eq_*_iff`),
  `caseB2_requires_le_gamma`, `caseB3_requires_lt_gamma`.
- `CaseAProperties`: `continuousOn_*`, `m20Star_c0Star_*`, `m10_lt_m20Star_one_iff`,
  `m20Star_one_*`, and Cases $\mathrm{A}_1$–$\mathrm{A}_4$ asymptote/intersection results.
- `CaseBAndEulerian`: `m20E_lt_m10E_iff`, `m10E_*_one_*`, `m20E_gt_one_of_gt_eulerEqThreshold`,
  `m2IE_lt_m2I`, `m20StarE`, `m20Star_lt_m20StarE`, `caseB1_summary`–`caseB3_summary`.

## Source correspondence

- `arXiv_shock_binary_ET6.tex` (`arXiv:2305.10802v1`):
  Section 4 (lines 334–392) $\to$ `DimensionalStateBridges`; Section 4.1 (lines 395–453) $\to$
  `TopologyCases`, `CaseAProperties`; Section 4.2 (lines 456–501) $\to$ `CaseBAndEulerian`.

## Formalization Notes

None in this module (Sections 4.1–4.2; see `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_10802

private lemma mixDen_pos {μ c₀ : ℝ} (hμ : 0 < μ) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    0 < c₀ + (1 - c₀) * μ := by rcases hc₀.eq_or_lt with rfl | hc <;> nlinarith

private lemma mixEnergy_pos {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hμ : 0 < μ)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) : 0 < (γ₁ - 1)⁻¹ * c₀ + (γ₂ - 1)⁻¹ * (1 - c₀) * μ := by
  have := sub_pos.mpr hγ₁; have := sub_pos.mpr hγ₂; have := sub_nonneg.mpr hc₁
  rcases hc₀.eq_or_lt with rfl | hc <;> [simp only [sub_zero, mul_zero, zero_add]; skip]
    <;> positivity

private lemma avg_soundSpeed_pos {kB m₁ m₂ γ₁ γ₂ T₀ c₀ : ℝ} (hkB : 0 < kB) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hT₀ : 0 < T₀) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    0 < soundSpeed kB (avgMass m₁ m₂ c₀) (avgGamma m₁ m₂ γ₁ γ₂ c₀) T₀ :=
  soundSpeed_pos hkB (avgMass_pos hm₁ hm₂ hc₀ hc₁)
    (zero_lt_one.trans (avgGamma_gt_one hm₁ hm₂ hγ₁ hγ₂ hc₀ hc₁)) hT₀

private lemma mixGamma_eq_div {γ₁ γ₂ μ c₀ : ℝ}
    (hE : (γ₁ - 1)⁻¹ * c₀ + (γ₂ - 1)⁻¹ * (1 - c₀) * μ ≠ 0) :
    let D := c₀ + (1 - c₀) * μ; let E := (γ₁ - 1)⁻¹ * c₀ + (γ₂ - 1)⁻¹ * (1 - c₀) * μ
    mixGamma γ₁ γ₂ μ c₀ = (D + E) / E := by
  dsimp only; rw [mixGamma_def, show c₀ / (γ₁ - 1) + (1 - c₀) * μ / (γ₂ - 1) =
    (γ₁ - 1)⁻¹ * c₀ + (γ₂ - 1)⁻¹ * (1 - c₀) * μ by ring, one_add_div hE]; congr 1; ring

section DimensionalStateBridges

/-- Dimensional-to-dimensionless equivalence $\lambda_{10} < s \iff M_{10} < M_0$. -/
theorem charVelOne_lt_iff_m10_lt {kB m₁ m₂ γ₁ γ₂ T₀ c₀ s : ℝ}
    (hkB : 0 < kB) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hT₀ : 0 < T₀) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    let γ₀ := avgGamma m₁ m₂ γ₁ γ₂ c₀; let a₀ := soundSpeed kB (avgMass m₁ m₂ c₀) γ₀ T₀
    charVelOne kB m₁ 0 T₀ < s ↔ m10 (m₁ / m₂) γ₀ c₀ < machNumber s 0 a₀ := by
  dsimp only; have ha₀ := avg_soundSpeed_pos hkB hm₁ hm₂ hγ₁ hγ₂ hT₀ hc₀ hc₁
  rw [machNumber_zero, ← charVelOne_zero_div_soundSpeed hkB hm₁ hm₂ hγ₁ hγ₂ hT₀ hc₀ hc₁,
    div_lt_div_iff_of_pos_right ha₀]

/-- Sonic equivalence $\lambda_{20} = \bar{\lambda}_0 \iff M_{20} = 1$. -/
theorem charVelTwo_eq_eqCharVel_iff {kB m₁ m₂ γ₁ γ₂ T₀ c₀ : ℝ}
    (hkB : 0 < kB) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hT₀ : 0 < T₀) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    let m₀ := avgMass m₁ m₂ c₀; let γ₀ := avgGamma m₁ m₂ γ₁ γ₂ c₀
    charVelTwo kB m₂ 0 T₀ = eqCharVel kB m₀ γ₀ 0 T₀ ↔ m20 (m₁ / m₂) γ₀ c₀ = 1 := by
  dsimp only; have ha₀ := avg_soundSpeed_pos hkB hm₁ hm₂ hγ₁ hγ₂ hT₀ hc₀ hc₁
  rw [eqCharVel_zero_eq_soundSpeed,
    ← charVelTwo_zero_div_soundSpeed hkB hm₁ hm₂ hγ₁ hγ₂ hT₀ hc₀ hc₁, div_eq_one_iff_eq ha₀.ne']

/-- Dimensional-to-dimensionless equivalence $\lambda_{20} < s \iff M_{20} < M_0$. -/
theorem charVelTwo_lt_iff_m20_lt {kB m₁ m₂ γ₁ γ₂ T₀ c₀ s : ℝ}
    (hkB : 0 < kB) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hT₀ : 0 < T₀) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    let γ₀ := avgGamma m₁ m₂ γ₁ γ₂ c₀; let a₀ := soundSpeed kB (avgMass m₁ m₂ c₀) γ₀ T₀
    charVelTwo kB m₂ 0 T₀ < s ↔ m20 (m₁ / m₂) γ₀ c₀ < machNumber s 0 a₀ := by
  dsimp only; have ha₀ := avg_soundSpeed_pos hkB hm₁ hm₂ hγ₁ hγ₂ hT₀ hc₀ hc₁
  rw [machNumber_zero, ← charVelTwo_zero_div_soundSpeed hkB hm₁ hm₂ hγ₁ hγ₂ hT₀ hc₀ hc₁,
    div_lt_div_iff_of_pos_right ha₀]

/-- Equivalence $\lambda_{2\mathrm{I}}(M_0 a_0) = M_0 a_0 \iff M_{2\mathrm{I}}(M_0) = M_0$. -/
theorem charVelTwo_rh_eq_self_iff {kB m₁ m₂ γ₁ γ₂ T₀ c₀ M₀ : ℝ}
    (hkB : 0 < kB) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hT₀ : 0 < T₀) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hM₀ : 1 ≤ M₀) :
    let γ₀ := avgGamma m₁ m₂ γ₁ γ₂ c₀; let a₀ := soundSpeed kB (avgMass m₁ m₂ c₀) γ₀ T₀
    charVelTwo kB m₂ (rhVelocity γ₀ M₀ a₀) (rhTemperature γ₀ T₀ M₀) = M₀ * a₀ ↔
      m2I (m₁ / m₂) γ₀ c₀ M₀ = M₀ := by
  dsimp only; have ha₀ := avg_soundSpeed_pos hkB hm₁ hm₂ hγ₁ hγ₂ hT₀ hc₀ hc₁
  rw [← charVelTwo_rh_div_soundSpeed hkB hm₁ hm₂ hγ₁ hγ₂ hT₀ hc₀ hc₁ hM₀, div_eq_iff ha₀.ne']

/-- Equivalence $M_0 a_0 < \lambda_{2\mathrm{I}}(M_0 a_0) \iff M_0 < M_{2\mathrm{I}}(M_0)$. -/
theorem self_lt_charVelTwo_rh_iff {kB m₁ m₂ γ₁ γ₂ T₀ c₀ M₀ : ℝ}
    (hkB : 0 < kB) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hT₀ : 0 < T₀) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hM₀ : 1 ≤ M₀) :
    let γ₀ := avgGamma m₁ m₂ γ₁ γ₂ c₀; let a₀ := soundSpeed kB (avgMass m₁ m₂ c₀) γ₀ T₀
    M₀ * a₀ < charVelTwo kB m₂ (rhVelocity γ₀ M₀ a₀) (rhTemperature γ₀ T₀ M₀) ↔
      M₀ < m2I (m₁ / m₂) γ₀ c₀ M₀ := by
  dsimp only; have ha₀ := avg_soundSpeed_pos hkB hm₁ hm₂ hγ₁ hγ₂ hT₀ hc₀ hc₁
  rw [← charVelTwo_rh_div_soundSpeed hkB hm₁ hm₂ hγ₁ hγ₂ hT₀ hc₀ hc₁ hM₀, lt_div_iff₀ ha₀]

end DimensionalStateBridges

section TopologyCases

/-- Asymptote threshold $\frac{3}{10}(\gamma_1 - 1)$ separating $\mathrm{A}_1, \mathrm{A}_2$. -/
def asymThreshold (γ₁ : ℝ) : ℝ := 3 / 10 * (γ₁ - 1)
/-- Defining equation of `asymThreshold`. -/
theorem asymThreshold_def (γ₁ : ℝ) : asymThreshold γ₁ = 3 / 10 * (γ₁ - 1) := by rfl

/-- Threshold $(15 - 33\gamma_1)/(15\gamma_1 - 65)$ between $\mathrm{A}_2$ and $\mathrm{A}_3$. -/
def intersectThreshold (γ₁ : ℝ) : ℝ := (15 - 33 * γ₁) / (15 * γ₁ - 65)
/-- Defining equation of `intersectThreshold`. -/
theorem intersectThreshold_def (γ₁ : ℝ) :
    intersectThreshold γ₁ = (15 - 33 * γ₁) / (15 * γ₁ - 65) := by rfl
/-- Positive-denominator form of `intersectThreshold`. -/
theorem intersectThreshold_eq (γ₁ : ℝ) :
    intersectThreshold γ₁ = (33 * γ₁ - 15) / (65 - 15 * γ₁) := by
  rw [intersectThreshold_def, ← neg_div_neg_eq]; congr 1 <;> ring

/-- Case A / Case B boundary threshold $\frac{3}{5}\gamma_1$. -/
def caseABThreshold (γ₁ : ℝ) : ℝ := 3 / 5 * γ₁
/-- Defining equation of `caseABThreshold`. -/
theorem caseABThreshold_def (γ₁ : ℝ) : caseABThreshold γ₁ = 3 / 5 * γ₁ := by rfl

/-- Eulerian threshold $\gamma_1 / \gamma_2$ separating $\mathrm{B}_1$–$\mathrm{B}_3$. -/
def eulerEqThreshold (γ₁ γ₂ : ℝ) : ℝ := γ₁ / γ₂
/-- Defining equation of `eulerEqThreshold`. -/
theorem eulerEqThreshold_def (γ₁ γ₂ : ℝ) : eulerEqThreshold γ₁ γ₂ = γ₁ / γ₂ := by rfl

private lemma asymThreshold_lt_intersectThreshold {γ₁ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3) :
    asymThreshold γ₁ < intersectThreshold γ₁ := by
  rw [asymThreshold_def, intersectThreshold_eq, lt_div_iff₀ (by linarith)]
  nlinarith [mul_pos (by linarith : 0 < γ₁ + 1) (by linarith : 0 < γ₁ + 1)]

private lemma intersectThreshold_lt_caseABThreshold {γ₁ : ℝ} (hγ₁ : 1 < γ₁)
    (hγ₁' : γ₁ < 5 / 3) : intersectThreshold γ₁ < caseABThreshold γ₁ := by
  rw [intersectThreshold_eq, caseABThreshold_def, div_lt_iff₀ (by linarith)]
  nlinarith [mul_pos (by linarith : 0 < 5 - 3 * γ₁) (by linarith : 0 < γ₁ + 1)]

private lemma caseABThreshold_lt_eulerEqThreshold {γ₁ γ₂ : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hγ₂' : γ₂ < 5 / 3) : caseABThreshold γ₁ < eulerEqThreshold γ₁ γ₂ := by
  rw [caseABThreshold_def, eulerEqThreshold_def, lt_div_iff₀ hγ₂]; nlinarith

/-- Strict ordering of topological thresholds for $1 < \gamma_1, \gamma_2 < 5/3$. -/
theorem thresholds_strict_ordering {γ₁ γ₂ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) :
    0 < asymThreshold γ₁ ∧ asymThreshold γ₁ < intersectThreshold γ₁ ∧
      intersectThreshold γ₁ < caseABThreshold γ₁ ∧ caseABThreshold γ₁ < 1 ∧
      caseABThreshold γ₁ < eulerEqThreshold γ₁ γ₂ :=
  ⟨by rw [asymThreshold_def]; linarith, asymThreshold_lt_intersectThreshold hγ₁ hγ₁',
    intersectThreshold_lt_caseABThreshold hγ₁ hγ₁', by rw [caseABThreshold_def]; linarith,
    caseABThreshold_lt_eulerEqThreshold (zero_lt_one.trans hγ₁) (zero_lt_one.trans hγ₂) hγ₂'⟩

/-- Seven topological classes $\mathrm{A}_1$–$\mathrm{A}_4$, $\mathrm{B}_1$–$\mathrm{B}_3$. -/
inductive SubshockTopologyCase | A1 | A2 | A3 | A4 | B1 | B2 | B3 deriving DecidableEq, Repr

/-- Classification of $(\gamma_1, \gamma_2, \mu)$ into topological cases. -/
def classifyTopologyCase (γ₁ γ₂ μ : ℝ) : SubshockTopologyCase :=
  if μ ≤ asymThreshold γ₁ then .A1 else if μ < intersectThreshold γ₁ then .A2 else
  if μ < caseABThreshold γ₁ then .A3 else if μ = caseABThreshold γ₁ then .A4 else
  if μ < eulerEqThreshold γ₁ γ₂ then .B1 else if μ = eulerEqThreshold γ₁ γ₂ then .B2 else .B3

/-- Defining equation of `classifyTopologyCase`. -/
theorem classifyTopologyCase_def (γ₁ γ₂ μ : ℝ) :
    classifyTopologyCase γ₁ γ₂ μ = if μ ≤ asymThreshold γ₁ then .A1 else
      if μ < intersectThreshold γ₁ then .A2 else if μ < caseABThreshold γ₁ then .A3 else
      if μ = caseABThreshold γ₁ then .A4 else if μ < eulerEqThreshold γ₁ γ₂ then .B1 else
      if μ = eulerEqThreshold γ₁ γ₂ then .B2 else .B3 := by rfl

/-- Characterization of Case $\mathrm{A}_1$. -/
theorem classifyTopologyCase_eq_A1_iff (γ₁ γ₂ μ : ℝ) :
    classifyTopologyCase γ₁ γ₂ μ = .A1 ↔ μ ≤ asymThreshold γ₁ := by
  rw [classifyTopologyCase_def]; split_ifs with h1 <;>
    try exact ⟨False.elim, fun h ↦ absurd h h1⟩
  exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩

/-- Characterization of Case $\mathrm{A}_2$. -/
theorem classifyTopologyCase_eq_A2_iff (γ₁ γ₂ μ : ℝ) :
    classifyTopologyCase γ₁ γ₂ μ = .A2 ↔ asymThreshold γ₁ < μ ∧ μ < intersectThreshold γ₁ := by
  rw [classifyTopologyCase_def]; split_ifs with h1 h2 <;>
    try exact ⟨False.elim, fun h ↦ by linarith⟩
  exact ⟨fun _ ↦ ⟨not_le.mp h1, h2⟩, fun _ ↦ rfl⟩

/-- Characterization of Case $\mathrm{A}_3$. -/
theorem classifyTopologyCase_eq_A3_iff {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3) :
    classifyTopologyCase γ₁ γ₂ μ = .A3 ↔
      intersectThreshold γ₁ ≤ μ ∧ μ < caseABThreshold γ₁ := by
  have := asymThreshold_lt_intersectThreshold hγ₁ hγ₁'; rw [classifyTopologyCase_def]
  split_ifs with h1 h2 h3 <;> try exact ⟨False.elim, fun h ↦ by linarith⟩
  exact ⟨fun _ ↦ ⟨not_lt.mp h2, h3⟩, fun _ ↦ rfl⟩

/-- Characterization of Case $\mathrm{A}_4$. -/
theorem classifyTopologyCase_eq_A4_iff {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3) :
    classifyTopologyCase γ₁ γ₂ μ = .A4 ↔ μ = caseABThreshold γ₁ := by
  have := asymThreshold_lt_intersectThreshold hγ₁ hγ₁'
  have := intersectThreshold_lt_caseABThreshold hγ₁ hγ₁'; rw [classifyTopologyCase_def]
  split_ifs with h1 h2 h3 h4 <;>
    try exact ⟨False.elim, fun h ↦ by first | linarith | exact absurd h h4⟩
  exact ⟨fun _ ↦ h4, fun _ ↦ rfl⟩

/-- Characterization of Case $\mathrm{B}_1$. -/
theorem classifyTopologyCase_eq_B1_iff {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) :
    classifyTopologyCase γ₁ γ₂ μ = .B1 ↔
      caseABThreshold γ₁ < μ ∧ μ < eulerEqThreshold γ₁ γ₂ := by
  rcases thresholds_strict_ordering hγ₁ hγ₁' hγ₂ hγ₂' with ⟨_, h12, h23, _, h34⟩
  rw [classifyTopologyCase_def]; split_ifs with h1 h2 h3 h4 h5 <;>
    try exact ⟨False.elim, fun h ↦ by linarith⟩
  exact ⟨fun _ ↦ ⟨lt_of_le_of_ne (not_lt.mp h3) (Ne.symm h4), h5⟩, fun _ ↦ rfl⟩

/-- Characterization of Case $\mathrm{B}_2$. -/
theorem classifyTopologyCase_eq_B2_iff {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) :
    classifyTopologyCase γ₁ γ₂ μ = .B2 ↔ μ = eulerEqThreshold γ₁ γ₂ := by
  rcases thresholds_strict_ordering hγ₁ hγ₁' hγ₂ hγ₂' with ⟨_, h12, h23, _, h34⟩
  rw [classifyTopologyCase_def]; split_ifs with h1 h2 h3 h4 h5 h6 <;>
    try exact ⟨False.elim, fun h ↦ by first | linarith | exact absurd h h6⟩
  exact ⟨fun _ ↦ h6, fun _ ↦ rfl⟩

/-- Characterization of Case $\mathrm{B}_3$. -/
theorem classifyTopologyCase_eq_B3_iff {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) :
    classifyTopologyCase γ₁ γ₂ μ = .B3 ↔ eulerEqThreshold γ₁ γ₂ < μ := by
  rcases thresholds_strict_ordering hγ₁ hγ₁' hγ₂ hγ₂' with ⟨_, h12, h23, _, h34⟩
  rw [classifyTopologyCase_def]; split_ifs with h1 h2 h3 h4 h5 h6 <;>
    try exact ⟨False.elim, fun h ↦ by linarith⟩
  exact ⟨fun _ ↦ lt_of_le_of_ne (not_lt.mp h5) (Ne.symm h6), fun _ ↦ rfl⟩

/-- Case $\mathrm{B}_2$ with $\mu \le 1$ requires $\gamma_1 \le \gamma_2$. -/
theorem caseB2_requires_le_gamma {γ₁ γ₂ μ : ℝ} (hμ : μ ≤ 1) (hγ₂ : 0 < γ₂)
    (hB2 : μ = eulerEqThreshold γ₁ γ₂) : γ₁ ≤ γ₂ := by
  rw [eulerEqThreshold_def] at hB2; exact (div_le_one hγ₂).mp (hB2 ▸ hμ)

/-- Case $\mathrm{B}_3$ with $\mu \le 1$ requires $\gamma_1 < \gamma_2$. -/
theorem caseB3_requires_lt_gamma {γ₁ γ₂ μ : ℝ} (hμ : μ ≤ 1) (hγ₂ : 0 < γ₂)
    (hB3 : eulerEqThreshold γ₁ γ₂ < μ) : γ₁ < γ₂ := by
  rw [eulerEqThreshold_def] at hB3; exact (div_lt_one hγ₂).mp (lt_of_lt_of_le hB3 hμ)

end TopologyCases

section CaseAProperties

/-- Continuity of `mixGamma γ₁ γ₂ μ` on `[0, 1]` for `1 < γ₁`, `1 < γ₂`, and `0 < μ`. -/
theorem continuousOn_mixGamma {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hμ : 0 < μ) :
    ContinuousOn (fun c₀ ↦ mixGamma γ₁ γ₂ μ c₀) (Set.Icc 0 1) := by
  simp_rw [mixGamma_def]
  refine continuousOn_const.add (ContinuousOn.div (by fun_prop) (by fun_prop) fun c₀ hc₀ ↦ ?_)
  rw [show c₀ / (γ₁ - 1) + (1 - c₀) * μ / (γ₂ - 1) =
    (γ₁ - 1)⁻¹ * c₀ + (γ₂ - 1)⁻¹ * (1 - c₀) * μ by ring]
  exact (mixEnergy_pos hγ₁ hγ₂ hμ hc₀.1 hc₀.2).ne'

/-- Continuity of $c_0 \mapsto M_{10}(\mu, \gamma_0(c_0), c_0)$ on $[0, 1]$. -/
theorem continuousOn_m10 {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hμ : 0 < μ) :
    ContinuousOn (fun c₀ ↦ m10 μ (mixGamma γ₁ γ₂ μ c₀) c₀) (Set.Icc 0 1) := by
  simp_rw [m10_def]; have hγ := continuousOn_mixGamma hγ₁ hγ₂ hμ
  refine ContinuousOn.sqrt (continuousOn_const.div (by fun_prop) fun c₀ hc₀ ↦ ?_)
  have := zero_lt_one.trans (mixGamma_gt_one hγ₁ hγ₂ hμ hc₀.1 hc₀.2)
  have := mixDen_pos hμ hc₀.1 hc₀.2; positivity

/-- Continuity of $M_{20}^*$ on $s \subseteq [0, 1]$ where $q_{\mathrm{asym}} > 0$. -/
theorem continuousOn_m20Star {γ₁ γ₂ μ : ℝ} {s : Set ℝ} (hs : s ⊆ Set.Icc (0 : ℝ) 1)
    (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hμ : 0 < μ) (hq : ∀ c₀ ∈ s, 0 < qAsym γ₁ γ₂ μ c₀) :
    ContinuousOn (fun c₀ ↦ m20Star γ₁ γ₂ μ c₀) s := by
  simp_rw [m20Star_def, m20StarSq_def]
  have hγ := (continuousOn_mixGamma hγ₁ hγ₂ hμ).mono hs
  have hr : ContinuousOn (fun c₀ ↦ μ / (c₀ + (1 - c₀) * μ)) s := continuousOn_const.div
    (by fun_prop) fun c₀ hc₀ ↦ (mixDen_pos hμ (hs hc₀).1 (hs hc₀).2).ne'
  refine ContinuousOn.sqrt (ContinuousOn.div (by fun_prop) (by fun_prop) fun c₀ hc₀ ↦ ?_)
  have hc := hs hc₀; have hγ₀ := zero_lt_one.trans (mixGamma_gt_one hγ₁ hγ₂ hμ hc.1 hc.2)
  have hten := ten_mul_massRatio_sub_eq hγ₁ hγ₂ hμ hc.1 hc.2; dsimp only at hten; rw [hten]
  exact mul_ne_zero hγ₀.ne' (div_pos (hq c₀ hc₀)
    (mul_pos (mixDen_pos hμ hc.1 hc.2) (mixEnergy_pos hγ₁ hγ₂ hμ hc.1 hc.2))).ne'

private lemma c0Star_mem_Icc {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3)
    (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 3 / 5 * γ₁) : c0Star γ₁ γ₂ μ ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hμ₁.eq_or_lt with hEq | hlt
  · rw [c0Star_eq_one hEq]; exact ⟨zero_le_one, le_rfl⟩
  · have hm := c0Star_mem_Ioo hγ₁ hγ₂ hγ₂' hμ₀ hlt; exact ⟨hm.1.le, hm.2.le⟩

/-- At $c_0 = c_0^*(\mu)$, $M_{20}^*(c_0^*) = 1$. -/
theorem m20Star_c0Star_eq_one {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3)
    (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 3 / 5 * γ₁) : m20Star γ₁ γ₂ μ (c0Star γ₁ γ₂ μ) = 1 := by
  have hc₀ := c0Star_mem_Icc hγ₁ hγ₂ hγ₂' hμ₀ hμ₁
  have hD := mixDen_pos hμ₀ hc₀.1 hc₀.2; have hE := mixEnergy_pos hγ₁ hγ₂ hμ₀ hc₀.1 hc₀.2
  have hqM : qM20 γ₁ γ₂ μ (c0Star γ₁ γ₂ μ) = 0 := by
    have hsq := m20_sq_sub_one_eq hγ₁ hγ₂ hμ₀ hc₀.1 hc₀.2; dsimp only at hsq
    rw [m20_c0Star_eq_one hγ₁ hγ₂ hγ₂' hμ₀ hμ₁, one_pow, sub_self, eq_comm, div_eq_zero_iff]
      at hsq
    exact hsq.resolve_right (by positivity)
  have hqA := lt_of_eq_of_lt hqM.symm (qAsym_gt_qM20 hγ₁ hγ₂ hμ₀ hc₀.1 hc₀.2)
  have hstar := m20StarSq_sub_one_eq hγ₁ hγ₂ hμ₀ hc₀.1 hc₀.2 hqA.ne'
  rw [hqM, mul_zero, zero_div, sub_eq_zero] at hstar; rw [m20Star_def, hstar, Real.sqrt_one]

/-- At $c_0 = c_0^*(\mu)$, $M_{20}^*(c_0^*) < M_{10}(c_0^*)$ since $1 < M_{10}$. -/
theorem m20Star_c0Star_lt_m10 {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 3 / 5 * γ₁) :
    m20Star γ₁ γ₂ μ (c0Star γ₁ γ₂ μ) <
      m10 μ (mixGamma γ₁ γ₂ μ (c0Star γ₁ γ₂ μ)) (c0Star γ₁ γ₂ μ) := by
  have hc₀ := c0Star_mem_Icc hγ₁ hγ₂ hγ₂' hμ₀ hμ₁
  rw [m20Star_c0Star_eq_one hγ₁ hγ₂ hγ₂' hμ₀ hμ₁]
  exact m10_gt_one hμ₀ (by linarith) (mixGamma_gt_one hγ₁ hγ₂ hμ₀ hc₀.1 hc₀.2)
    (mixGamma_lt_five_thirds hγ₁ hγ₁' hγ₂ hγ₂' hμ₀ hc₀.1 hc₀.2) hc₀.1 hc₀.2

private lemma m20Star_one_diff_sign {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hμ : asymThreshold γ₁ < μ) :
    let m1 := m10 μ (mixGamma γ₁ γ₂ μ 1) 1; let m2s := m20Star γ₁ γ₂ μ 1
    let D := 3 * γ₁ * (10 * μ - 3 * (γ₁ - 1))
    0 < m1 ∧ 0 < m2s ∧ 0 < D ∧
      m2s ^ 2 - m1 ^ 2 = ((33 * γ₁ - 15) - (65 - 15 * γ₁) * μ) / D := by
  dsimp only; rw [asymThreshold_def] at hμ
  have hden1 : 0 < 10 * μ - 3 * (γ₁ - 1) := by linarith
  have hγ₁' : 0 < γ₁ - 1 := sub_pos.mpr hγ₁; have hμ₀ : 0 < μ := by linarith
  have hsq2 : m20StarSq γ₁ γ₂ μ 1 =
      (5 * (γ₁ - 1) * μ + 6 * γ₁) / (γ₁ * (10 * μ - 3 * (γ₁ - 1))) := by
    rw [m20StarSq_def, mixGamma_one hγ₁.ne']; simp only [sub_self, zero_mul, add_zero, div_one]
  have hsq2_pos : 0 < m20StarSq γ₁ γ₂ μ 1 := by rw [hsq2]; positivity
  refine ⟨by rw [m10_def, mixGamma_one hγ₁.ne', show 1 + (1 - 1) * μ = 1 by ring]; positivity,
    by rw [m20Star_def]; exact Real.sqrt_pos.mpr hsq2_pos, by positivity, ?_⟩
  rw [m20Star_def, Real.sq_sqrt hsq2_pos.le, hsq2, m10_def, mixGamma_one hγ₁.ne',
    Real.sq_sqrt (by positivity), show 1 + (1 - 1) * μ = 1 by ring, mul_one,
    div_sub_div _ _ (by positivity) (by positivity),
    show (5 * (γ₁ - 1) * μ + 6 * γ₁) * (3 * γ₁) - γ₁ * (10 * μ - 3 * (γ₁ - 1)) * 5 =
      γ₁ * ((33 * γ₁ - 15) - (65 - 15 * γ₁) * μ) by ring,
    show γ₁ * (10 * μ - 3 * (γ₁ - 1)) * (3 * γ₁) =
      γ₁ * (3 * γ₁ * (10 * μ - 3 * (γ₁ - 1))) by ring]
  exact mul_div_mul_left _ _ (zero_lt_one.trans hγ₁).ne'

/-- At $c_0 = 1$, $M_{10}(1) < M_{20}^*(1)$ iff $\mu < (15 - 33\gamma_1) / (15\gamma_1 - 65)$. -/
theorem m10_lt_m20Star_one_iff {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hμ : asymThreshold γ₁ < μ) :
    m10 μ (mixGamma γ₁ γ₂ μ 1) 1 < m20Star γ₁ γ₂ μ 1 ↔ μ < intersectThreshold γ₁ := by
  rcases m20Star_one_diff_sign (γ₂ := γ₂) hγ₁ hμ with ⟨hm1, hm2, hD, hdiff⟩
  rw [← sq_lt_sq₀ hm1.le hm2.le, ← sub_pos, hdiff, div_pos_iff_of_pos_right hD, sub_pos,
    intersectThreshold_eq, lt_div_iff₀ (by linarith : 0 < 65 - 15 * γ₁), mul_comm]

/-- Endpoint equality at $c_0 = 1$ when $\mu = \frac{15 - 33\gamma_1}{15\gamma_1 - 65}$. -/
theorem m20Star_one_eq_m10 {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hμ : μ = intersectThreshold γ₁) : m20Star γ₁ γ₂ μ 1 = m10 μ (mixGamma γ₁ γ₂ μ 1) 1 := by
  have hlt : asymThreshold γ₁ < μ := hμ ▸ asymThreshold_lt_intersectThreshold hγ₁ hγ₁'
  rcases m20Star_one_diff_sign (γ₂ := γ₂) hγ₁ hlt with ⟨hm1, hm2, _, hdiff⟩
  have hnum : (33 * γ₁ - 15) - (65 - 15 * γ₁) * μ = 0 := by
    rw [hμ, intersectThreshold_eq, mul_div_cancel₀ _ (by linarith), sub_self]
  rw [hnum, zero_div, sub_eq_zero, sq_eq_sq₀ hm2.le hm1.le] at hdiff; exact hdiff

/-- Endpoint inequality $M_{20}^*(1) < M_{10}(1)$ past the intersection threshold. -/
theorem m20Star_one_lt_m10 {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hμ : intersectThreshold γ₁ < μ) : m20Star γ₁ γ₂ μ 1 < m10 μ (mixGamma γ₁ γ₂ μ 1) 1 := by
  have hlt : asymThreshold γ₁ < μ := lt_trans (asymThreshold_lt_intersectThreshold hγ₁ hγ₁') hμ
  rcases m20Star_one_diff_sign (γ₂ := γ₂) hγ₁ hlt with ⟨hm1, hm2, hD, hdiff⟩
  rw [← sq_lt_sq₀ hm2.le hm1.le, ← sub_neg, hdiff]
  refine div_neg_of_neg_of_pos (sub_neg.mpr ?_) hD
  rw [intersectThreshold_eq, div_lt_iff₀ (by linarith : 0 < 65 - 15 * γ₁)] at hμ; linarith

/-- In Case $\mathrm{A}_1$, $M_{20}^*(c_0) \to +\infty$ as $c_0 \to c_{\mathrm{asym}}^-$. -/
theorem caseA1_tendsto_m20Star_atTop {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ asymThreshold γ₁) :
    Filter.Tendsto (fun c₀ ↦ m20Star γ₁ γ₂ μ c₀)
      (nhdsWithin (cAsym γ₁ γ₂ μ) (Set.Iio (cAsym γ₁ γ₂ μ))) Filter.atTop := by
  rw [asymThreshold_def] at hμ₁; set cA := cAsym γ₁ γ₂ μ
  have hcA := cAsym_mem_Ioc hγ₁ hγ₂ hγ₂' hμ₀ hμ₁
  let num : ℝ → ℝ := fun c₀ ↦
    5 * (mixGamma γ₁ γ₂ μ c₀ - 1) * (μ / (c₀ + (1 - c₀) * μ)) + 6 * mixGamma γ₁ γ₂ μ c₀
  let den : ℝ → ℝ := fun c₀ ↦
    mixGamma γ₁ γ₂ μ c₀ * (10 * (μ / (c₀ + (1 - c₀) * μ)) - 3 * (mixGamma γ₁ γ₂ μ c₀ - 1))
  have hIoo := Ioo_mem_nhdsLT hcA.1; have hγ := continuousOn_mixGamma hγ₁ hγ₂ hμ₀
  have hsub : Set.Ioo 0 cA ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans hcA.2⟩
  have hr : ContinuousOn (fun c₀ ↦ μ / (c₀ + (1 - c₀) * μ)) (Set.Icc 0 1) :=
    continuousOn_const.div (by fun_prop) fun c₀ hc ↦ (mixDen_pos hμ₀ hc.1 hc.2).ne'
  have hle := nhdsWithin_le_of_mem (Filter.mem_of_superset hIoo hsub)
  have hden_lim : den cA = 0 := by
    have hten := ten_mul_massRatio_sub_eq hγ₁ hγ₂ hμ₀ hcA.1.le hcA.2; dsimp only at hten
    dsimp only [den]; rw [hten, qAsym_cAsym_eq_zero hγ₁ hγ₂ hγ₂' hμ₀ hμ₁, zero_div, mul_zero]
  have hden_tend : Filter.Tendsto den (nhdsWithin cA (Set.Iio cA))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨hden_lim ▸ ((by dsimp only [den]; fun_prop : ContinuousOn den (Set.Icc 0 1))
      cA ⟨hcA.1.le, hcA.2⟩).mono_left hle, ?_⟩
    filter_upwards [hIoo] with c₀ hc₀
    have hc := hsub hc₀; have hten := ten_mul_massRatio_sub_eq hγ₁ hγ₂ hμ₀ hc.1 hc.2
    dsimp only [den] at hten ⊢; rw [hten]
    exact mul_pos (zero_lt_one.trans (mixGamma_gt_one hγ₁ hγ₂ hμ₀ hc.1 hc.2)) (div_pos
      (qAsym_pos_of_lt_cAsym hγ₁ hγ₁' hγ₂ hγ₂' hμ₀ hμ₁ ⟨hc₀.1.le, hc₀.2⟩)
      (mul_pos (mixDen_pos hμ₀ hc.1 hc.2) (mixEnergy_pos hγ₁ hγ₂ hμ₀ hc.1 hc.2)))
  have hnum_pos : 0 < num cA := by
    have hγc := mixGamma_gt_one hγ₁ hγ₂ hμ₀ hcA.1.le hcA.2
    have := sub_pos.mpr hγc; have := mixDen_pos hμ₀ hcA.1.le hcA.2; dsimp only [num]; positivity
  have hprod := (((by dsimp only [num]; fun_prop : ContinuousOn num (Set.Icc 0 1))
    cA ⟨hcA.1.le, hcA.2⟩).mono_left hle).pos_mul_atTop hnum_pos
    (tendsto_inv_nhdsGT_zero.comp hden_tend)
  exact ((Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨max b 0 ^ 2, fun _ hx ↦
    le_trans (le_max_left b 0) (Real.le_sqrt_of_sq_le hx)⟩).comp hprod).congr fun c₀ ↦ by
    dsimp only [Function.comp_def, num, den]; rw [m20Star_def, m20StarSq_def]
    exact congrArg Real.sqrt (div_eq_mul_inv _ _).symm

/-- In Case $\mathrm{A}_1$, $M_{20}^*$ intersects $M_{10}$ on $(c_0^*, c_{\mathrm{asym}})$. -/
theorem caseA1_exists_intersection {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ asymThreshold γ₁) :
    ∃ c₀ ∈ Set.Ioo (c0Star γ₁ γ₂ μ) (cAsym γ₁ γ₂ μ),
      m20Star γ₁ γ₂ μ c₀ = m10 μ (mixGamma γ₁ γ₂ μ c₀) c₀ := by
  have hμA : μ ≤ 3 / 10 * (γ₁ - 1) := asymThreshold_def γ₁ ▸ hμ₁
  have hμ_lt_AB : μ < 3 / 5 * γ₁ := by linarith
  set cStar := c0Star γ₁ γ₂ μ; set cA := cAsym γ₁ γ₂ μ
  have hcStar := c0Star_mem_Ioo hγ₁ hγ₂ hγ₂' hμ₀ hμ_lt_AB
  obtain ⟨b, hbgt, hbIoo⟩ := (((caseA1_tendsto_m20Star_atTop hγ₁ hγ₁' hγ₂ hγ₂' hμ₀ hμ₁).eventually
    (Filter.eventually_gt_atTop (Real.sqrt (5 / (3 * μ)) + 1))).and
    (Ioo_mem_nhdsLT (c0Star_lt_cAsym hγ₁ hγ₂ hγ₂' hμ₀ hμA))).exists
  have hb_cc : b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(hcStar.1.trans hbIoo.1).le, hbIoo.2.le.trans (cAsym_mem_Ioc hγ₁ hγ₂ hγ₂' hμ₀ hμA).2⟩
  have hm10_ub : m10 μ (mixGamma γ₁ γ₂ μ b) b ≤ Real.sqrt (5 / (3 * μ)) := by
    rw [m10_def]; have hγ₀ := mixGamma_gt_one hγ₁ hγ₂ hμ₀ hb_cc.1 hb_cc.2
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by
      nlinarith [mul_nonneg hb_cc.1 (by linarith : 0 ≤ 1 - μ),
        mul_pos (by linarith : 0 < 3 * mixGamma γ₁ γ₂ μ b) (sub_pos.mpr hγ₀)]))
  have hsub : Set.Icc cStar b ⊆ Set.Icc (0 : ℝ) 1 :=
    fun _ hx ↦ ⟨hcStar.1.le.trans hx.1, hx.2.trans hb_cc.2⟩
  have hf_cont : ContinuousOn (fun c₀ ↦ m20Star γ₁ γ₂ μ c₀ - m10 μ (mixGamma γ₁ γ₂ μ c₀) c₀)
      (Set.Icc cStar b) :=
    (continuousOn_m20Star hsub hγ₁ hγ₂ hμ₀ fun c₀ hc₀ ↦ qAsym_pos_of_lt_cAsym hγ₁ hγ₁' hγ₂ hγ₂'
      hμ₀ hμA ⟨(hsub hc₀).1, lt_of_le_of_lt hc₀.2 hbIoo.2⟩).sub
      ((continuousOn_m10 hγ₁ hγ₂ hμ₀).mono hsub)
  obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := intermediate_value_Ioo hbIoo.1.le hf_cont
    ⟨sub_neg.mpr (m20Star_c0Star_lt_m10 hγ₁ hγ₁' hγ₂ hγ₂' hμ₀ hμ_lt_AB.le), by linarith⟩
  exact ⟨c₀, ⟨hc₀_mem.1, hc₀_mem.2.trans hbIoo.2⟩, sub_eq_zero.mp hc₀_eq⟩

/-- In Case $\mathrm{A}_1$, $M_{2\mathrm{I}}(M_0) < M_0$ for $c_0 \in [c_{\mathrm{asym}}, 1)$. -/
theorem caseA1_no_subshock2_ge_cAsym {γ₁ γ₂ μ c₀ M₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hγ₂' : γ₂ < 5 / 3) (hμ₀ : 0 < μ) (hμ₁ : μ ≤ asymThreshold γ₁)
    (hc₀ : c₀ ∈ Set.Ico (cAsym γ₁ γ₂ μ) 1) (hM₀ : 1 ≤ M₀) :
    m2I μ (mixGamma γ₁ γ₂ μ c₀) c₀ M₀ < M₀ := by
  rw [asymThreshold_def] at hμ₁; have hcA := cAsym_mem_Ioc hγ₁ hγ₂ hγ₂' hμ₀ hμ₁
  have hq : qAsym γ₁ γ₂ μ c₀ ≤ 0 := by
    rcases hμ₁.eq_or_lt with hEq | hlt
    · rw [cAsym_eq_one hEq] at hc₀; linarith [hc₀.1, hc₀.2]
    · rcases hc₀.1.eq_or_lt with rfl | hlt_c
      · exact (qAsym_cAsym_eq_zero hγ₁ hγ₂ hγ₂' hμ₀ hμ₁).le
      · exact (qAsym_neg_of_cAsym_lt hγ₁ hγ₂ hγ₂' hμ₀ hlt ⟨hlt_c, hc₀.2.le⟩).le
  exact m2I_lt_self_of_qAsym_nonpos hγ₁ hγ₂ hμ₀ (hcA.1.le.trans hc₀.1) hc₀.2.le hq hM₀

/-- In Case $\mathrm{A}_2$, $q_{\mathrm{asym}} > 0$ on $[0, 1]$, giving no asymptote. -/
theorem caseA2_no_asymptote {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ : asymThreshold γ₁ < μ)
    (hc₀ : c₀ ∈ Set.Icc (0 : ℝ) 1) : 0 < qAsym γ₁ γ₂ μ c₀ :=
  qAsym_pos_of_gt_asymThreshold hγ₁ hγ₁' hγ₂ hγ₂' (asymThreshold_def γ₁ ▸ hμ) hc₀

/-- In Case $\mathrm{A}_2$, $M_{20}^*$ intersects $M_{10}$ on $(c_0^*, 1)$. -/
theorem caseA2_exists_intersection {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ₀ : asymThreshold γ₁ < μ)
    (hμ₁ : μ < intersectThreshold γ₁) :
    ∃ c₀ ∈ Set.Ioo (c0Star γ₁ γ₂ μ) 1,
      m20Star γ₁ γ₂ μ c₀ = m10 μ (mixGamma γ₁ γ₂ μ c₀) c₀ := by
  have hμ_pos : 0 < μ := lt_trans (by rw [asymThreshold_def]; linarith) hμ₀
  have hμ_lt_AB : μ < 3 / 5 * γ₁ :=
    lt_trans hμ₁ (caseABThreshold_def γ₁ ▸ intersectThreshold_lt_caseABThreshold hγ₁ hγ₁')
  set cStar := c0Star γ₁ γ₂ μ; have hcStar := c0Star_mem_Ioo hγ₁ hγ₂ hγ₂' hμ_pos hμ_lt_AB
  have hsub : Set.Icc cStar 1 ⊆ Set.Icc (0 : ℝ) 1 := fun _ hx ↦ ⟨hcStar.1.le.trans hx.1, hx.2⟩
  have hf_cont : ContinuousOn (fun c₀ ↦ m20Star γ₁ γ₂ μ c₀ - m10 μ (mixGamma γ₁ γ₂ μ c₀) c₀)
      (Set.Icc cStar 1) :=
    (continuousOn_m20Star hsub hγ₁ hγ₂ hμ_pos fun c₀ hc₀ ↦
      caseA2_no_asymptote hγ₁ hγ₁' hγ₂ hγ₂' hμ₀ (hsub hc₀)).sub
      ((continuousOn_m10 hγ₁ hγ₂ hμ_pos).mono hsub)
  obtain ⟨c₀, hc₀_mem, hc₀_eq⟩ := intermediate_value_Ioo hcStar.2.le hf_cont
    ⟨sub_neg.mpr (m20Star_c0Star_lt_m10 hγ₁ hγ₁' hγ₂ hγ₂' hμ_pos hμ_lt_AB.le),
      sub_pos.mpr ((m10_lt_m20Star_one_iff (γ₂ := γ₂) hγ₁ hγ₁' hμ₀).mpr hμ₁)⟩
  exact ⟨c₀, hc₀_mem, sub_eq_zero.mp hc₀_eq⟩

/-- In Case $\mathrm{A}_3$, $q_{\mathrm{asym}} > 0$ on $[0, 1]$, giving no asymptote. -/
theorem caseA3_no_asymptote {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ : intersectThreshold γ₁ ≤ μ)
    (hc₀ : c₀ ∈ Set.Icc (0 : ℝ) 1) : 0 < qAsym γ₁ γ₂ μ c₀ :=
  caseA2_no_asymptote hγ₁ hγ₁' hγ₂ hγ₂'
    (lt_of_lt_of_le (asymThreshold_lt_intersectThreshold hγ₁ hγ₁') hμ) hc₀

private lemma pint_alg_id {D E μ : ℝ} (hD : D ≠ 0) (hE : E ≠ 0) (hDE : D + E ≠ 0)
    (hden : 10 * (μ / D) - 3 * ((D + E) / E - 1) ≠ 0) :
    5 / (3 * ((D + E) / E) * D) - (5 * (((D + E) / E) - 1) * (μ / D) + 6 * ((D + E) / E)) /
      (((D + E) / E) * (10 * (μ / D) - 3 * (((D + E) / E) - 1))) =
      (50 * μ * E - 3 * D ^ 2 * (5 + 5 * μ + 6 * D + 6 * E)) /
        (3 * ((D + E) / E) * D ^ 2 * E * (10 * (μ / D) - 3 * ((D + E) / E - 1))) := by
  have h1 : (D + E) / E - 1 = D / E := by rw [add_div, div_self hE, add_sub_cancel_right]
  rw [h1] at hden ⊢; set K := 10 * μ * E - 3 * D ^ 2
  have hden_eq : 10 * (μ / D) - 3 * (D / E) = K / (D * E) := by dsimp only [K]; field_simp
  have hK : K ≠ 0 := by intro hz; apply hden; rw [hden_eq, hz, zero_div]
  rw [hden_eq]; field_simp [hD, hE, hDE, hK]; dsimp only [K]; ring

private lemma m20Star_lt_m10_of_ge_intersect {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ₀ : intersectThreshold γ₁ ≤ μ) (hμ₁ : μ < 1)
    (hc₀ : c₀ ∈ Set.Icc (0 : ℝ) 1) (hstrict : intersectThreshold γ₁ < μ ∨ c₀ < 1) :
    m20Star γ₁ γ₂ μ c₀ < m10 μ (mixGamma γ₁ γ₂ μ c₀) c₀ := by
  have hμ_pos : 0 < μ := lt_trans (by rw [asymThreshold_def]; linarith)
    (lt_of_lt_of_le (asymThreshold_lt_intersectThreshold hγ₁ hγ₁') hμ₀)
  have hγ1p := sub_pos.mpr hγ₁; have hγ2p := sub_pos.mpr hγ₂
  set A := (γ₁ - 1)⁻¹; set B := (γ₂ - 1)⁻¹
  have hA' : 0 < A - 3 / 2 := sub_pos.mpr ((lt_inv_comm₀ (by positivity) hγ1p).mpr (by linarith))
  have hB' : 0 < B - 3 / 2 := sub_pos.mpr ((lt_inv_comm₀ (by positivity) hγ2p).mpr (by linarith))
  set D := c₀ + (1 - c₀) * μ; set E := A * c₀ + B * (1 - c₀) * μ
  have hD := mixDen_pos hμ_pos hc₀.1 hc₀.2; have hE := mixEnergy_pos hγ₁ hγ₂ hμ_pos hc₀.1 hc₀.2
  have hγ₀ := mixGamma_gt_one hγ₁ hγ₂ hμ_pos hc₀.1 hc₀.2
  have hγ₀_pos := zero_lt_one.trans hγ₀; have hγ₀_sub := sub_pos.mpr hγ₀
  have hqA := caseA3_no_asymptote hγ₁ hγ₁' hγ₂ hγ₂' hμ₀ hc₀
  have hten := ten_mul_massRatio_sub_eq hγ₁ hγ₂ hμ_pos hc₀.1 hc₀.2; dsimp only at hten
  have hden_pos : 0 < 10 * (μ / D) - 3 * (mixGamma γ₁ γ₂ μ c₀ - 1) := by rw [hten]; positivity
  set c30 := 50 * A * μ - 18 * A - 15 * μ - 33
  set c21 := 64 * A * μ + 50 * B * μ ^ 2 - 18 * B * μ - 30 * μ ^ 2 - 99 * μ - 15
  set c12 := -18 * A * μ ^ 2 + 50 * A * μ + 64 * B * μ ^ 2 - 15 * μ ^ 3 - 99 * μ ^ 2 - 30 * μ
  set c03 := -18 * B * μ ^ 3 + 50 * B * μ ^ 2 - 33 * μ ^ 3 - 15 * μ ^ 2
  set Pint := 50 * μ * E - 3 * D ^ 2 * (5 + 5 * μ + 6 * D + 6 * E)
  have hmix : mixGamma γ₁ γ₂ μ c₀ = (D + E) / E := mixGamma_eq_div hE.ne'
  have hdiff_id : m10 μ (mixGamma γ₁ γ₂ μ c₀) c₀ ^ 2 - m20Star γ₁ γ₂ μ c₀ ^ 2 =
      Pint / (3 * mixGamma γ₁ γ₂ μ c₀ * D ^ 2 * E *
        (10 * (μ / D) - 3 * (mixGamma γ₁ γ₂ μ c₀ - 1))) := by
    rw [m10_def, Real.sq_sqrt (by positivity), m20Star_def,
      Real.sq_sqrt (by rw [m20StarSq_def]; dsimp only; positivity), m20StarSq_def, hmix]
    exact pint_alg_id hD.ne' hE.ne' (add_pos hD hE).ne' (by rw [← hmix]; exact hden_pos.ne')
  have h65 : 0 < 65 - 15 * γ₁ := by linarith
  have hc30_eq : c30 = ((65 - 15 * γ₁) * μ - (33 * γ₁ - 15)) / (γ₁ - 1) := by
    dsimp only [c30, A]; field_simp [hγ1p.ne']; ring
  have hμ_ge := hμ₀; rw [intersectThreshold_eq, div_le_iff₀ h65] at hμ_ge
  have hc30_nn : 0 ≤ c30 := by rw [hc30_eq]; exact div_nonneg (by linarith) hγ1p.le
  have h18_lt : 18 / 50 < μ := by by_contra h; nlinarith
  have h1μ : 0 < 1 - μ := sub_pos.mpr hμ₁; have h25 : 0 < 25 - 9 * μ := by linarith
  have h25b : 0 < 25 * μ - 9 := (by linarith); have h103 : 0 < 103 - 75 * μ := by linarith
  have hc21_pos : 0 < c21 := by
    rw [show c21 = 64 / 50 * c30 + 576 / 25 * (A - 3 / 2) + 2 * μ * (25 * μ - 9) * (B - 3 / 2)
      + 3 / 5 * (1 - μ) * (103 - 75 * μ) by dsimp only [c21, c30]; ring]; positivity
  have hc12_pos : 0 < c12 := by rw [show c12 = 2 * μ * (25 - 9 * μ) * (A - 3 / 2) +
    64 * μ ^ 2 * (B - 3 / 2) + 15 * μ * (1 - μ) * (3 + μ) by dsimp only [c12]; ring]; positivity
  have hc03_pos : 0 < c03 := by rw [show c03 = 2 * μ ^ 2 * (25 - 9 * μ) * (B - 3 / 2) +
    60 * μ ^ 2 * (1 - μ) by dsimp only [c03]; ring]; positivity
  have hPint_eq : Pint = c30 * c₀ ^ 3 + c21 * c₀ ^ 2 * (1 - c₀) + c12 * c₀ * (1 - c₀) ^ 2 +
      c03 * (1 - c₀) ^ 3 := by dsimp only [Pint, D, E, c30, c21, c12, c03]; ring
  have hPint_pos : 0 < Pint := by
    rw [hPint_eq]; have hc0_nn := hc₀.1; have hv_nn := sub_nonneg.mpr hc₀.2
    rcases hstrict with hlt_μ | hlt_c
    · rw [intersectThreshold_eq, div_lt_iff₀ h65] at hlt_μ
      have hc30_pos : 0 < c30 := by rw [hc30_eq]; exact div_pos (by linarith) hγ1p
      rcases hc₀.2.eq_or_lt with rfl | hc1 <;>
        [positivity; (have := sub_pos.mpr hc1; positivity)]
    · have := sub_pos.mpr hlt_c; positivity
  rw [← sq_lt_sq₀ (by rw [m20Star_def]; exact Real.sqrt_nonneg _)
    (by rw [m10_def]; exact Real.sqrt_nonneg _), ← sub_pos, hdiff_id]; positivity

/-- In Case $\mathrm{A}_3$, $M_{20}^*(c_0) < M_{10}(c_0)$ for all $c_0 \in [0, 1)$. -/
theorem caseA3_m20Star_lt_m10 {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ₀ : intersectThreshold γ₁ ≤ μ)
    (hμ₁ : μ < caseABThreshold γ₁) (hc₀ : c₀ ∈ Set.Ico (0 : ℝ) 1) :
    m20Star γ₁ γ₂ μ c₀ < m10 μ (mixGamma γ₁ γ₂ μ c₀) c₀ :=
  m20Star_lt_m10_of_ge_intersect hγ₁ hγ₁' hγ₂ hγ₂' hμ₀
    (lt_trans hμ₁ (by rw [caseABThreshold_def]; linarith)) ⟨hc₀.1, hc₀.2.le⟩ (Or.inr hc₀.2)

/-- In Case $\mathrm{A}_3$, $M_{20}^*$ does not intersect $M_{10}$ on $(c_0^*, 1)$. -/
theorem caseA3_no_intersection {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ₀ : intersectThreshold γ₁ ≤ μ)
    (hμ₁ : μ < caseABThreshold γ₁) (hc₀ : c₀ ∈ Set.Ioo (c0Star γ₁ γ₂ μ) 1) :
    m20Star γ₁ γ₂ μ c₀ ≠ m10 μ (mixGamma γ₁ γ₂ μ c₀) c₀ := by
  have hμ_pos : 0 < μ := lt_of_lt_of_le (lt_trans (by rw [asymThreshold_def]; linarith)
    (asymThreshold_lt_intersectThreshold hγ₁ hγ₁')) hμ₀
  have hcStar := c0Star_mem_Ioo hγ₁ hγ₂ hγ₂' hμ_pos (caseABThreshold_def γ₁ ▸ hμ₁)
  exact (caseA3_m20Star_lt_m10 hγ₁ hγ₁' hγ₂ hγ₂' hμ₀ hμ₁ ⟨(hcStar.1.trans hc₀.1).le, hc₀.2⟩).ne

/-- In Case $\mathrm{A}_4$ ($\mu = \frac{3}{5}\gamma_1$), the sonic threshold hits $c_0^* = 1$. -/
theorem caseA4_c0Star_eq_one {γ₁ γ₂ μ : ℝ} (hμ : μ = caseABThreshold γ₁) :
    c0Star γ₁ γ₂ μ = 1 := c0Star_eq_one (caseABThreshold_def γ₁ ▸ hμ)

/-- In Case $\mathrm{A}_4$, $M_{20}$ coincides with the Eulerian curve $M_{10}^{(E)}$. -/
theorem caseA4_m20_eq_m10E {γ₀ γ₁ μ c₀ : ℝ} (hμ : μ = caseABThreshold γ₁) :
    m20 μ γ₀ c₀ = m10E μ γ₀ γ₁ c₀ := by
  rw [caseABThreshold_def] at hμ; rw [m20_def, m10E_def, hμ,
    ← mul_div_mul_left γ₁ _ (by norm_num : (3 : ℝ) ≠ 0)]; congr 2 <;> ring

/-- In Case $\mathrm{A}_4$, $M_{20}(c_0, \mu) > 1$ for all $c_0 \in [0, 1)$. -/
theorem caseA4_m20_gt_one {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3)
    (hμ : μ = caseABThreshold γ₁) (hc₀ : c₀ ∈ Set.Ico (0 : ℝ) 1) :
    1 < m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ :=
  m20_gt_one_of_ge_caseA_threshold hγ₁ hγ₂ hγ₂' (caseABThreshold_def γ₁ ▸ hμ).ge hc₀

/-- In Case $\mathrm{A}_4$, $M_{20}^*(c_0) < M_{10}(c_0)$ for all $c_0 \in [0, 1]$. -/
theorem caseA4_m20Star_lt_m10 {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ : μ = caseABThreshold γ₁)
    (hc₀ : c₀ ∈ Set.Icc (0 : ℝ) 1) : m20Star γ₁ γ₂ μ c₀ < m10 μ (mixGamma γ₁ γ₂ μ c₀) c₀ := by
  have hlt := hμ ▸ intersectThreshold_lt_caseABThreshold hγ₁ hγ₁'
  exact m20Star_lt_m10_of_ge_intersect hγ₁ hγ₁' hγ₂ hγ₂' hlt.le
    (by rw [hμ, caseABThreshold_def]; linarith) hc₀ (Or.inl hlt)

end CaseAProperties

section CaseBAndEulerian

/-- Eulerian ordering $M_{20}^{(E)} < M_{10}^{(E)}$ iff $\mu < \gamma_1 / \gamma_2$. -/
theorem m20E_lt_m10E_iff {μ γ₀ γ₁ γ₂ c₀ : ℝ} (hγ₀ : 0 < γ₀) (hγ₂ : 0 < γ₂)
    (hμ : 0 < μ) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    m20E μ γ₀ γ₂ c₀ < m10E μ γ₀ γ₁ c₀ ↔ μ < eulerEqThreshold γ₁ γ₂ := by
  have hK := mul_pos hγ₀ (mixDen_pos hμ hc₀ hc₁)
  rw [m20E_def, m10E_def, Real.sqrt_lt_sqrt_iff (div_nonneg (mul_nonneg hγ₂.le hμ.le) hK.le),
    div_lt_div_iff_of_pos_right hK, eulerEqThreshold_def, lt_div_iff₀ hγ₂, mul_comm μ γ₂]

/-- Eulerian coincidence $M_{20}^{(E)} = M_{10}^{(E)}$ iff $\mu = \gamma_1 / \gamma_2$. -/
theorem m20E_eq_m10E_iff {μ γ₀ γ₁ γ₂ c₀ : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hμ : 0 < μ) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    m20E μ γ₀ γ₂ c₀ = m10E μ γ₀ γ₁ c₀ ↔ μ = eulerEqThreshold γ₁ γ₂ := by
  have hK := mul_pos hγ₀ (mixDen_pos hμ hc₀ hc₁)
  rw [m20E_def, m10E_def, Real.sqrt_inj (by positivity) (by positivity),
    div_left_inj₀ hK.ne', eulerEqThreshold_def, eq_div_iff hγ₂.ne', mul_comm μ γ₂]

/-- Eulerian ordering $M_{10}^{(E)} < M_{20}^{(E)}$ iff $\gamma_1 / \gamma_2 < \mu$. -/
theorem m10E_lt_m20E_iff {μ γ₀ γ₁ γ₂ c₀ : ℝ} (hγ₀ : 0 < γ₀) (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hμ : 0 < μ) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    m10E μ γ₀ γ₁ c₀ < m20E μ γ₀ γ₂ c₀ ↔ eulerEqThreshold γ₁ γ₂ < μ := by
  have hK := mul_pos hγ₀ (mixDen_pos hμ hc₀ hc₁)
  rw [m10E_def, m20E_def, Real.sqrt_lt_sqrt_iff (div_nonneg hγ₁.le hK.le),
    div_lt_div_iff_of_pos_right hK, eulerEqThreshold_def, div_lt_iff₀ hγ₂, mul_comm μ γ₂]

private lemma ratio_div_mix_sub_one {x D E : ℝ} (hD : D ≠ 0) (hDE : D + E ≠ 0) :
    x / ((D + E) / E * D) - 1 = (x * E - D * (D + E)) / (D * (D + E)) := by
  rw [div_mul_eq_mul_div, div_div_eq_mul_div, mul_comm (D + E) D,
    div_sub_one (mul_ne_zero hD hDE)]

private lemma gamma_eq_inv_succ {γ : ℝ} (hγ : 1 < γ) : γ = ((γ - 1)⁻¹ + 1) / (γ - 1)⁻¹ := by
  field_simp [(sub_pos.mpr hγ).ne']; ring

private lemma eulerEqThreshold_inv_eq {γ₁ γ₂ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) :
    eulerEqThreshold γ₁ γ₂ =
      ((γ₁ - 1)⁻¹ + 1) * (γ₂ - 1)⁻¹ / ((γ₁ - 1)⁻¹ * ((γ₂ - 1)⁻¹ + 1)) := by
  rw [eulerEqThreshold_def]; field_simp [(sub_pos.mpr hγ₁).ne', (sub_pos.mpr hγ₂).ne']; ring

private lemma euler_L1_alg {A B μ : ℝ} (hA : A ≠ 0) (hB1 : B + 1 ≠ 0) :
    A * (B + 1) * ((A * (A + 1) - (A ^ 2 + 2 * A - B) * μ) / A) = (A + 1) * (A - B) ^ 2 / A +
      (B + 1) * (A ^ 2 + 2 * A - B) * ((A + 1) * B / (A * (B + 1)) - μ) := by field_simp; ring

private lemma m10E_num_alg {γ₁ γ₂ A B μ c₀ : ℝ} (h1 : γ₁ = (A + 1) / A)
    (h2 : γ₂ = (B + 1) / B) (hA : A ≠ 0) (hB : B ≠ 0) :
    let D := c₀ + (1 - c₀) * μ; let E := A * c₀ + B * (1 - c₀) * μ
    γ₁ * E - D * (D + E) = c₀ * (1 - c₀) * ((A * (A + 1) - (A ^ 2 + 2 * A - B) * μ) / A) +
      (1 - c₀) ^ 2 * (μ * B * (γ₁ - γ₂ * μ)) := by subst h1 h2; dsimp only; field_simp; ring

private lemma m20E_num_alg {γ₁ γ₂ A B μ c₀ : ℝ} (h1 : γ₂ = (B + 1) / B)
    (h2 : γ₁ / γ₂ = (A + 1) * B / (A * (B + 1))) (hA : A ≠ 0) (hB : B ≠ 0) (hB1 : B + 1 ≠ 0) :
    let D := c₀ + (1 - c₀) * μ; let E := A * c₀ + B * (1 - c₀) * μ
    γ₂ * μ * E - D * (D + E) = c₀ ^ 2 * (A * (B + 1) / B * (μ - γ₁ / γ₂)) +
      c₀ * (1 - c₀) * (μ / B * (B * (B + 1) * (μ - γ₁ / γ₂) + (A - B) ^ 2 / A)) := by
  subst h1; rw [h2]; dsimp only; field_simp; ring

private lemma m10E_sq_sub_one_eq {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hμ : 0 < μ)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    let A := (γ₁ - 1)⁻¹; let B := (γ₂ - 1)⁻¹
    let D := c₀ + (1 - c₀) * μ; let E := A * c₀ + B * (1 - c₀) * μ
    let L₁ := (A * (A + 1) - (A ^ 2 + 2 * A - B) * μ) / A; let Q₁ := μ * B * (γ₁ - γ₂ * μ)
    m10E μ (mixGamma γ₁ γ₂ μ c₀) γ₁ c₀ ^ 2 - 1 =
      (c₀ * (1 - c₀) * L₁ + (1 - c₀) ^ 2 * Q₁) / (D * (D + E)) := by
  dsimp only; have hD := mixDen_pos hμ hc₀ hc₁; have hE := mixEnergy_pos hγ₁ hγ₂ hμ hc₀ hc₁
  have hγ₀ := zero_lt_one.trans (mixGamma_gt_one hγ₁ hγ₂ hμ hc₀ hc₁)
  rw [m10E_def, Real.sq_sqrt (by positivity), mixGamma_eq_div hE.ne',
    ratio_div_mix_sub_one (x := γ₁) hD.ne' (add_pos hD hE).ne']
  exact congrArg (· / _) (m10E_num_alg (gamma_eq_inv_succ hγ₁) (gamma_eq_inv_succ hγ₂)
    (inv_pos.mpr (sub_pos.mpr hγ₁)).ne' (inv_pos.mpr (sub_pos.mpr hγ₂)).ne')

private lemma euler_L1_bounds {γ₁ γ₂ μ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hμ₀ : 0 < μ)
    (hμ₁ : μ ≤ eulerEqThreshold γ₁ γ₂) :
    let A := (γ₁ - 1)⁻¹; let B := (γ₂ - 1)⁻¹
    let L₁ := (A * (A + 1) - (A ^ 2 + 2 * A - B) * μ) / A
    0 ≤ L₁ ∧ ((μ < eulerEqThreshold γ₁ γ₂ ∨ γ₁ ≠ γ₂) → 0 < L₁) := by
  dsimp only; set A := (γ₁ - 1)⁻¹; set B := (γ₂ - 1)⁻¹
  have hA := inv_pos.mpr (sub_pos.mpr hγ₁); have hB := inv_pos.mpr (sub_pos.mpr hγ₂)
  have hAB : 0 < A * (B + 1) := by positivity
  have hid := euler_L1_alg (μ := μ) hA.ne' (by positivity : B + 1 ≠ 0)
  rw [← eulerEqThreshold_inv_eq hγ₁ hγ₂] at hid
  by_cases hsign : A ^ 2 + 2 * A - B ≤ 0
  · have hpos : 0 < (A * (A + 1) - (A ^ 2 + 2 * A - B) * μ) / A :=
      div_pos (by nlinarith [mul_pos hA (by linarith : 0 < A + 1)]) hA
    exact ⟨hpos.le, fun _ ↦ hpos⟩
  · push Not at hsign; have h_diff := sub_nonneg.mpr hμ₁
    refine ⟨(mul_nonneg_iff_of_pos_left hAB).mp (by rw [hid]; positivity), fun hstrict ↦
      (mul_pos_iff_of_pos_left hAB).mp (by
        rw [hid]; rcases hstrict with hlt | hne
        · have := sub_pos.mpr hlt; positivity
        · have : A - B ≠ 0 := sub_ne_zero.mpr fun (h : A = B) ↦ hne (by linarith [inv_inj.mp h])
          positivity)⟩

private lemma euler_Q1_nonneg {γ₁ γ₂ μ : ℝ} (hγ₂ : 1 < γ₂) (hμ₀ : 0 < μ)
    (hμ₁ : μ ≤ eulerEqThreshold γ₁ γ₂) : 0 ≤ μ * (γ₂ - 1)⁻¹ * (γ₁ - γ₂ * μ) := by
  have : γ₂ * μ ≤ γ₁ := by
    rw [mul_comm, ← le_div_iff₀ (zero_lt_one.trans hγ₂)]; exact eulerEqThreshold_def γ₁ γ₂ ▸ hμ₁
  have := (inv_pos.mpr (sub_pos.mpr hγ₂)).le; have := sub_nonneg.mpr this; positivity

private lemma m10E_gt_one_of_num_pos {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hμ₀ : 0 < μ) (hc₀ : c₀ ∈ Set.Icc (0 : ℝ) 1)
    (hnum : let A := (γ₁ - 1)⁻¹; let B := (γ₂ - 1)⁻¹
      let L₁ := (A * (A + 1) - (A ^ 2 + 2 * A - B) * μ) / A; let Q₁ := μ * B * (γ₁ - γ₂ * μ)
      0 < c₀ * (1 - c₀) * L₁ + (1 - c₀) ^ 2 * Q₁) :
    1 < m10E μ (mixGamma γ₁ γ₂ μ c₀) γ₁ c₀ := by
  have hD := mixDen_pos hμ₀ hc₀.1 hc₀.2; have hE := mixEnergy_pos hγ₁ hγ₂ hμ₀ hc₀.1 hc₀.2
  rw [← sq_lt_sq₀ zero_le_one (by rw [m10E_def]; exact Real.sqrt_nonneg _), one_pow,
    ← sub_pos, m10E_sq_sub_one_eq hγ₁ hγ₂ hμ₀ hc₀.1 hc₀.2]; exact div_pos hnum (by positivity)

/-- Whenever $\mu \le \gamma_1 / \gamma_2$, $1 \le M_{10}^{(E)}$ on all of $[0, 1]$. -/
theorem m10E_ge_one_of_le_eulerEqThreshold {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hμ₀ : 0 < μ) (hμ₁ : μ ≤ eulerEqThreshold γ₁ γ₂) (hc₀ : c₀ ∈ Set.Icc (0 : ℝ) 1) :
    1 ≤ m10E μ (mixGamma γ₁ γ₂ μ c₀) γ₁ c₀ := by
  have hD := mixDen_pos hμ₀ hc₀.1 hc₀.2; have hE := mixEnergy_pos hγ₁ hγ₂ hμ₀ hc₀.1 hc₀.2
  have hL1 := (euler_L1_bounds hγ₁ hγ₂ hμ₀ hμ₁).1; have hQ1 := euler_Q1_nonneg hγ₂ hμ₀ hμ₁
  have h1c := sub_nonneg.mpr hc₀.2; have hc0_nn := hc₀.1
  rw [← sq_le_sq₀ zero_le_one (by rw [m10E_def]; exact Real.sqrt_nonneg _), one_pow,
    ← sub_nonneg, m10E_sq_sub_one_eq hγ₁ hγ₂ hμ₀ hc₀.1 hc₀.2]; positivity

/-- When $0 < \mu < \gamma_1 / \gamma_2$, $1 < M_{10}^{(E)}$ on all of $[0, 1)$. -/
theorem m10E_gt_one_of_lt_eulerEqThreshold {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hμ₀ : 0 < μ) (hμ₁ : μ < eulerEqThreshold γ₁ γ₂) (hc₀ : c₀ ∈ Set.Ico (0 : ℝ) 1) :
    1 < m10E μ (mixGamma γ₁ γ₂ μ c₀) γ₁ c₀ := by
  refine m10E_gt_one_of_num_pos hγ₁ hγ₂ hμ₀ ⟨hc₀.1, hc₀.2.le⟩ ?_; dsimp only
  have hL1 := (euler_L1_bounds hγ₁ hγ₂ hμ₀ hμ₁.le).1
  rw [eulerEqThreshold_def, lt_div_iff₀ (zero_lt_one.trans hγ₂)] at hμ₁
  have := inv_pos.mpr (sub_pos.mpr hγ₂); have : 0 < γ₁ - γ₂ * μ := by linarith
  have := sub_pos.mpr hc₀.2; have := hc₀.1; positivity

/-- Strict bound $1 < M_{10}^{(E)}$ on $(0, 1)$ under strict case or $\gamma_1 \ne \gamma_2$. -/
theorem m10E_gt_one_of_le_eulerEqThreshold {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hμ₀ : 0 < μ) (hμ₁ : μ ≤ eulerEqThreshold γ₁ γ₂) (hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hstrict : μ < eulerEqThreshold γ₁ γ₂ ∨ γ₁ ≠ γ₂) :
    1 < m10E μ (mixGamma γ₁ γ₂ μ c₀) γ₁ c₀ := by
  refine m10E_gt_one_of_num_pos hγ₁ hγ₂ hμ₀ ⟨hc₀.1.le, hc₀.2.le⟩ ?_; dsimp only
  have := (euler_L1_bounds hγ₁ hγ₂ hμ₀ hμ₁).2 hstrict; have := euler_Q1_nonneg hγ₂ hμ₀ hμ₁
  have := hc₀.1; have := sub_pos.mpr hc₀.2; positivity

/-- When $\mu > \gamma_1 / \gamma_2$, $1 < M_{20}^{(E)}$ on $(0, 1]$. -/
theorem m20E_gt_one_of_gt_eulerEqThreshold {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂)
    (hμ : eulerEqThreshold γ₁ γ₂ < μ) (hc₀ : c₀ ∈ Set.Ioc (0 : ℝ) 1) :
    1 < m20E μ (mixGamma γ₁ γ₂ μ c₀) γ₂ c₀ := by
  have hμ₀ := lt_trans (div_pos (zero_lt_one.trans hγ₁) (zero_lt_one.trans hγ₂)) hμ
  have hA := inv_pos.mpr (sub_pos.mpr hγ₁); have hB := inv_pos.mpr (sub_pos.mpr hγ₂)
  have hD := mixDen_pos hμ₀ hc₀.1.le hc₀.2; have hE := mixEnergy_pos hγ₁ hγ₂ hμ₀ hc₀.1.le hc₀.2
  have hγ₀ := zero_lt_one.trans (mixGamma_gt_one hγ₁ hγ₂ hμ₀ hc₀.1.le hc₀.2)
  have hnum := m20E_num_alg (μ := μ) (c₀ := c₀) (gamma_eq_inv_succ hγ₂)
    (eulerEqThreshold_def γ₁ γ₂ ▸ eulerEqThreshold_inv_eq hγ₁ hγ₂) hA.ne' hB.ne' (by positivity)
  dsimp only at hnum; rw [← eulerEqThreshold_def γ₁ γ₂] at hnum
  have hμ_sub := sub_pos.mpr hμ; have := hc₀.1; have := sub_nonneg.mpr hc₀.2
  rw [← sq_lt_sq₀ zero_le_one (by rw [m20E_def]; exact Real.sqrt_nonneg _), one_pow,
    ← sub_pos, m20E_def, Real.sq_sqrt (by positivity), mixGamma_eq_div hE.ne',
    ratio_div_mix_sub_one (x := γ₂ * μ) hD.ne' (add_pos hD hE).ne', hnum]; positivity

/-- Post-shock comparison $M_{2\mathrm{I}}^{(E)}(M_0) < M_{2\mathrm{I}}(M_0)$. -/
theorem m2IE_lt_m2I {μ γ₀ γ₂ c₀ M₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 1 < γ₀) (hγ₂' : γ₂ < 5 / 3)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hM₀ : 1 ≤ M₀) : m2IE μ γ₀ γ₂ c₀ M₀ < m2I μ γ₀ c₀ M₀ := by
  have hD := mixDen_pos hμ hc₀ hc₁; have hγ₀_sub := sub_pos.mpr hγ₀
  have hfac1 : 0 < 2 + (γ₀ - 1) * M₀ ^ 2 := by positivity
  have hfac2 : 0 < 1 + γ₀ * (2 * M₀ ^ 2 - 1) := by nlinarith [one_le_pow₀ hM₀ (n := 2)]
  have hden : 0 < γ₀ * (γ₀ + 1) ^ 2 * M₀ ^ 2 * (c₀ + (1 - c₀) * μ) := by positivity
  rw [m2IE_def, m2I_def, add_lt_add_iff_left]; by_cases hnonneg : 0 ≤ γ₂
  · refine Real.sqrt_lt_sqrt (by positivity) ?_; rw [div_lt_div_iff₀ hden (by positivity)]
    have hK : 0 < μ * (2 + (γ₀ - 1) * M₀ ^ 2) * (1 + γ₀ * (2 * M₀ ^ 2 - 1)) *
        (γ₀ * (γ₀ + 1) ^ 2 * M₀ ^ 2 * (c₀ + (1 - c₀) * μ)) := by positivity
    linarith [mul_lt_mul_of_pos_right (show 3 * γ₂ < 5 by linarith) hK]
  · rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by
      nlinarith [mul_pos hμ (mul_pos hfac1 hfac2)]) hden.le)]
    exact Real.sqrt_pos.mpr (by positivity)

/-- If $M_0 < M_{2\mathrm{I}}^{(E)}(M_0)$, then $M_0 < M_{2\mathrm{I}}(M_0)$. -/
theorem lt_m2I_of_lt_m2IE {μ γ₀ γ₂ c₀ M₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 1 < γ₀) (hγ₂' : γ₂ < 5 / 3)
    (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hM₀ : 1 ≤ M₀)
    (hE : M₀ < m2IE μ γ₀ γ₂ c₀ M₀) : M₀ < m2I μ γ₀ c₀ M₀ :=
  lt_trans hE (m2IE_lt_m2I hμ hγ₀ hγ₂' hc₀ hc₁ hM₀)

/-- Eulerian post-shock sonic curve $M_{20}^{*(E)}(c_0)$. -/
def m20StarE (γ₁ γ₂ μ c₀ : ℝ) : ℝ :=
  let γ₀ := mixGamma γ₁ γ₂ μ c₀; let mE := m20E μ γ₀ γ₂ c₀
  Real.sqrt (((γ₀ - 1) * mE ^ 2 + 2) / (2 * γ₀ * mE ^ 2 - γ₀ + 1))

/-- Defining equation of `m20StarE`. -/
theorem m20StarE_def (γ₁ γ₂ μ c₀ : ℝ) : m20StarE γ₁ γ₂ μ c₀ =
    let γ₀ := mixGamma γ₁ γ₂ μ c₀; let mE := m20E μ γ₀ γ₂ c₀
    Real.sqrt (((γ₀ - 1) * mE ^ 2 + 2) / (2 * γ₀ * mE ^ 2 - γ₀ + 1)) := by rfl

/-- Strict ordering $M_{20}^*(c_0) < M_{20}^{*(E)}(c_0)$ where both curves are defined. -/
theorem m20Star_lt_m20StarE {γ₁ γ₂ μ c₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3)
    (hμ : 0 < μ) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) (hAsym : 0 < qAsym γ₁ γ₂ μ c₀)
    (hm20 : m20 μ (mixGamma γ₁ γ₂ μ c₀) c₀ < 1)
    (hden : 0 < 2 * mixGamma γ₁ γ₂ μ c₀ * m20E μ (mixGamma γ₁ γ₂ μ c₀) γ₂ c₀ ^ 2 -
      mixGamma γ₁ γ₂ μ c₀ + 1) :
    m20Star γ₁ γ₂ μ c₀ < m20StarE γ₁ γ₂ μ c₀ := by
  set γ₀ := mixGamma γ₁ γ₂ μ c₀; set Mstar := m20Star γ₁ γ₂ μ c₀
  have hγ₀ := mixGamma_gt_one hγ₁ hγ₂ hμ hc₀ hc₁
  have hMstar := one_lt_m20Star hγ₁ hγ₂ hμ hc₀ hc₁ hAsym hm20
  have hlt_E := lt_of_lt_of_eq (m2IE_lt_m2I hμ hγ₀ hγ₂' hc₀ hc₁ hMstar.le)
    (m2I_m20Star_eq_self hγ₁ hγ₂ hμ hc₀ hc₁ hAsym hm20)
  rw [m2IE_eq_postShockCharMach hμ (zero_lt_one.trans hγ₀) (zero_lt_one.trans hγ₂).le hc₀ hc₁,
    postShockCharMach_lt_self_iff (by rw [m20E_def]; exact Real.sqrt_nonneg _) hγ₀ hMstar.le]
    at hlt_E
  rw [m20StarE_def]; exact Real.lt_sqrt_of_sq_lt ((lt_div_iff₀ hden).mpr (by linarith))

private lemma m10E_lt_m20_of_caseABThreshold_lt {γ₀ γ₁ μ c₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hμ_pos : 0 < μ) (hμ : caseABThreshold γ₁ < μ) (hc₀ : 0 ≤ c₀) (hc₁ : c₀ ≤ 1) :
    m10E μ γ₀ γ₁ c₀ < m20 μ γ₀ c₀ := by
  rw [caseABThreshold_def] at hμ; have hD := mixDen_pos hμ_pos hc₀ hc₁
  have hden := mul_pos hγ₀ hD; rw [m10E_def, m20_def]; by_cases hγ₁_nn : 0 ≤ γ₁
  · refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [show 5 * μ / (3 * γ₀ * (c₀ + (1 - c₀) * μ)) =
      (5 * μ) / (3 * (γ₀ * (c₀ + (1 - c₀) * μ))) by ring, div_lt_div_iff₀ hden (by positivity)]
    linarith [mul_lt_mul_of_pos_right (show 3 * γ₁ < 5 * μ by linarith) hden]
  · rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le)]
    exact Real.sqrt_pos.mpr (by positivity)

private lemma caseB_common {γ₁ γ₂ μ c₀ M₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3)
    (hμ_low : caseABThreshold γ₁ < μ) (hμ_le : μ ≤ 1) (hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hM₀ : 1 < M₀) :
    let γ₀ := mixGamma γ₁ γ₂ μ c₀
    0 < μ ∧ 0 < γ₀ ∧ m20 μ γ₀ c₀ ≤ m10 μ γ₀ c₀ ∧
      ((m20 μ γ₀ c₀ < M₀ ∧ M₀ < m2I μ γ₀ c₀ M₀) ↔ m20 μ γ₀ c₀ < M₀) := by
  have hμ₀ : 0 < μ := lt_trans (by rw [caseABThreshold_def]; positivity) hμ_low
  have hγ₀p := zero_lt_one.trans (mixGamma_gt_one hγ₁ hγ₂ hμ₀ hc₀.1.le hc₀.2.le)
  exact ⟨hμ₀, hγ₀p, m20_le_m10 hμ₀.le hμ_le hγ₀p.le hc₀.1.le hc₀.2.le,
    caseB_subshock2_crossing_iff hγ₁ hγ₂ hγ₂' (caseABThreshold_def γ₁ ▸ hμ_low) hc₀ hM₀⟩

/-- Summary of Case $\mathrm{B}_1$ ($3\gamma_1/5 < \mu < \gamma_1/\gamma_2$, $\mu \le 1$). -/
theorem caseB1_summary {γ₁ γ₂ μ c₀ M₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ_low : caseABThreshold γ₁ < μ)
    (hμ_high : μ < eulerEqThreshold γ₁ γ₂) (hμ_le : μ ≤ 1)
    (hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1) (hM₀ : 1 < M₀) :
    let γ₀ := mixGamma γ₁ γ₂ μ c₀
    classifyTopologyCase γ₁ γ₂ μ = .B1 ∧ 1 < m10E μ γ₀ γ₁ c₀ ∧
      m20E μ γ₀ γ₂ c₀ < m10E μ γ₀ γ₁ c₀ ∧ m10E μ γ₀ γ₁ c₀ < m20 μ γ₀ c₀ ∧
      m20 μ γ₀ c₀ ≤ m10 μ γ₀ c₀ ∧
      ((m20 μ γ₀ c₀ < M₀ ∧ M₀ < m2I μ γ₀ c₀ M₀) ↔ m20 μ γ₀ c₀ < M₀) := by
  dsimp only; rcases caseB_common hγ₁ hγ₂ hγ₂' hμ_low hμ_le hc₀ hM₀ with ⟨hμ₀, hγ₀p, hm20, hcross⟩
  exact ⟨(classifyTopologyCase_eq_B1_iff hγ₁ hγ₁' hγ₂ hγ₂').mpr ⟨hμ_low, hμ_high⟩,
    m10E_gt_one_of_lt_eulerEqThreshold hγ₁ hγ₂ hμ₀ hμ_high ⟨hc₀.1.le, hc₀.2⟩,
    (m20E_lt_m10E_iff hγ₀p (zero_lt_one.trans hγ₂) hμ₀ hc₀.1.le hc₀.2.le).mpr hμ_high,
    m10E_lt_m20_of_caseABThreshold_lt hγ₀p hμ₀ hμ_low hc₀.1.le hc₀.2.le, hm20, hcross⟩

/-- Summary of Case $\mathrm{B}_2$ ($\mu = \frac{\gamma_1}{\gamma_2} \le 1$). -/
theorem caseB2_summary {γ₁ γ₂ μ c₀ M₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ : μ = eulerEqThreshold γ₁ γ₂)
    (hμ_le : μ ≤ 1) (hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1) (hM₀ : 1 < M₀) :
    let γ₀ := mixGamma γ₁ γ₂ μ c₀
    classifyTopologyCase γ₁ γ₂ μ = .B2 ∧ γ₁ ≤ γ₂ ∧ 1 ≤ m10E μ γ₀ γ₁ c₀ ∧
      m20E μ γ₀ γ₂ c₀ = m10E μ γ₀ γ₁ c₀ ∧ m10E μ γ₀ γ₁ c₀ < m20 μ γ₀ c₀ ∧
      m20 μ γ₀ c₀ ≤ m10 μ γ₀ c₀ ∧
      ((m20 μ γ₀ c₀ < M₀ ∧ M₀ < m2I μ γ₀ c₀ M₀) ↔ m20 μ γ₀ c₀ < M₀) := by
  dsimp only; have hγ₁p := zero_lt_one.trans hγ₁; have hγ₂p := zero_lt_one.trans hγ₂
  have hμ_low := hμ ▸ caseABThreshold_lt_eulerEqThreshold hγ₁p hγ₂p hγ₂'
  rcases caseB_common hγ₁ hγ₂ hγ₂' hμ_low hμ_le hc₀ hM₀ with ⟨hμ₀, hγ₀p, hm20, hcross⟩
  exact ⟨(classifyTopologyCase_eq_B2_iff hγ₁ hγ₁' hγ₂ hγ₂').mpr hμ,
    caseB2_requires_le_gamma hμ_le hγ₂p hμ,
    m10E_ge_one_of_le_eulerEqThreshold hγ₁ hγ₂ hμ₀ hμ.le ⟨hc₀.1.le, hc₀.2.le⟩,
    (m20E_eq_m10E_iff hγ₀p hγ₁p hγ₂p hμ₀ hc₀.1.le hc₀.2.le).mpr hμ,
    m10E_lt_m20_of_caseABThreshold_lt hγ₀p hμ₀ hμ_low hc₀.1.le hc₀.2.le, hm20, hcross⟩

/-- Summary of Case $\mathrm{B}_3$ ($\frac{\gamma_1}{\gamma_2} < \mu \le 1$). -/
theorem caseB3_summary {γ₁ γ₂ μ c₀ M₀ : ℝ} (hγ₁ : 1 < γ₁) (hγ₁' : γ₁ < 5 / 3)
    (hγ₂ : 1 < γ₂) (hγ₂' : γ₂ < 5 / 3) (hμ : eulerEqThreshold γ₁ γ₂ < μ)
    (hμ_le : μ ≤ 1) (hc₀ : c₀ ∈ Set.Ioo (0 : ℝ) 1) (hM₀ : 1 < M₀) :
    let γ₀ := mixGamma γ₁ γ₂ μ c₀
    classifyTopologyCase γ₁ γ₂ μ = .B3 ∧ γ₁ < γ₂ ∧ 1 < m20E μ γ₀ γ₂ c₀ ∧
      m10E μ γ₀ γ₁ c₀ < m20E μ γ₀ γ₂ c₀ ∧ m20E μ γ₀ γ₂ c₀ < m20 μ γ₀ c₀ ∧
      m20 μ γ₀ c₀ ≤ m10 μ γ₀ c₀ ∧
      ((m20 μ γ₀ c₀ < M₀ ∧ M₀ < m2I μ γ₀ c₀ M₀) ↔ m20 μ γ₀ c₀ < M₀) := by
  dsimp only; have hγ₁p := zero_lt_one.trans hγ₁; have hγ₂p := zero_lt_one.trans hγ₂
  have hμ_low := lt_trans (caseABThreshold_lt_eulerEqThreshold hγ₁p hγ₂p hγ₂') hμ
  rcases caseB_common hγ₁ hγ₂ hγ₂' hμ_low hμ_le hc₀ hM₀ with ⟨hμ₀, hγ₀p, hm20, hcross⟩
  exact ⟨(classifyTopologyCase_eq_B3_iff hγ₁ hγ₁' hγ₂ hγ₂').mpr hμ,
    caseB3_requires_lt_gamma hμ_le hγ₂p hμ,
    m20E_gt_one_of_gt_eulerEqThreshold hγ₁ hγ₂ hμ ⟨hc₀.1, hc₀.2.le⟩,
    (m10E_lt_m20E_iff hγ₀p hγ₁p hγ₂p hμ₀ hc₀.1.le hc₀.2.le).mpr hμ,
    m20E_lt_m20 hμ₀ hγ₀p hγ₂' hc₀.1.le hc₀.2.le, hm20, hcross⟩

end CaseBAndEulerian

end Papers.arxiv_2305_10802
