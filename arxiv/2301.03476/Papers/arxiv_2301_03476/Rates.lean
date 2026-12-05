module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Pierre, Guy Vallet, "A mathematical
   model of marine mucilage, the case of the liga on the Basque coast", arXiv:2301.03476 (v1),
   https://arxiv.org/abs/2301.03476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Papers.arxiv_2301_03476.Defs

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Biological Rates, Chemostat Vector Fields, Solution Predicates, and Witnesses

Uptake, Droop–Liebig growth, consumption, and mucilage secretion rates, vector fields $F(t, X)$
and $F(t, X^+)$, Carathéodory and maximal-solution predicates for `(S)` and `(S+)`, Picard integral
and classical derivative equivalences, and witnesses for Charles Pierre and Guy Vallet,
*A mathematical model of marine mucilage, the case of the liga on the Basque coast*
(`arXiv:2301.03476v1`, 2023-01-09), under standard Lean axioms.

## Source correspondence (`arXiv:2301.03476v1`, `hal_2023_01.tex`)
- **Section 3.2** (`\eqref{tau_N}`–`\eqref{sigma_M}`, `\eqref{eq:system-S}`, lines 580–690):
  `uptakeN`, `uptakeC`, `growthRateD`, `secretionRateM`, `consumptionRateN`, `consumptionRateM`,
  `consumptionRateC`, `mucilageField`.
- **Section 4 & 4.1** (Definition 1 `\label{def_solution}`, Theorem 1(1)–(2)
  `\label{theo:main-result}`, `\eqref{eq:system-S+}`, lines 725–743, 806–814):
  `mucilageFieldPosPart`, `continuousOn_mucilageField`, `continuousOn_mucilageFieldPosPart`,
  `IsMucilageSolutionOn`, `IsMucilageSolutionGlobal`, `IsMucilageSolutionIco`,
  `IsMaximalMucilageSolution`, `IsPosPartSolutionOn`, `IsPosPartSolutionGlobal`,
  `IsMaximalPosPartSolution`.
- **Section 5.1** (Table 2 `\label{tab:medel-param}`, line 1790): `table2ParamVec`,
  `table2InitState`, `steadyChemostatParamVec`, `steadyChemostatState`.
-/

public section

namespace Papers.arxiv_2301_03476

open Filter Function intervalIntegral MeasureTheory Metric ODE Real Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ## 1. Biological Uptake, Growth, Secretion, and Consumption Rates -/

section RateDefs
variable (P : MucilageParameters) (t : ℝ)
/-- Michaelis–Menten nitrogen uptake rate $\tau_N(t, N) = V_{\max}^N(t) \frac{N}{K_N(t) + N}$. -/
noncomputable def uptakeN (N : ℝ) : ℝ := P.VNmax t * (N / (P.KN t + N))
theorem uptakeN_def (N : ℝ) : uptakeN P t N = P.VNmax t * (N / (P.KN t + N)) := by rfl
/-- Michaelis–Menten carbon uptake rate $\tau_C(t, C) = V_{\max}^C(t) \frac{C}{K_C(t) + C}$. -/
noncomputable def uptakeC (C : ℝ) : ℝ := P.VCmax t * (C / (P.KC t + C))
theorem uptakeC_def (C : ℝ) : uptakeC P t C = P.VCmax t * (C / (P.KC t + C)) := by rfl
/-- Diatom division rate $\tau_D = \mu_D(t) \mathbb{A}(Q_{\mathrm{min}}^C, Q_C,
Q_{\mathrm{min}}^N, Q_N)$. -/
noncomputable def growthRateD (QC QN : ℝ) : ℝ := P.μD t * auxA P.QCMin QC P.QNMin QN
theorem growthRateD_def (QC QN : ℝ) :
    growthRateD P t QC QN = P.μD t * auxA P.QCMin QC P.QNMin QN := by rfl
/-- Extracellular mucilage secretion rate $\tau_M = \mu_M(t) \mathbb{A}(Q_{\mathrm{min}}^C, Q_C,
\alpha Q_N^+, Q_C)$. -/
noncomputable def secretionRateM (QC QN : ℝ) : ℝ := P.μM t * auxA P.QCMin QC (P.α * max QN 0) QC
theorem secretionRateM_def (QC QN : ℝ) :
    secretionRateM P t QC QN = P.μM t * auxA P.QCMin QC (P.α * max QN 0) QC := by rfl
/-- Nitrogen quota consumption rate $\sigma_N = \Theta_D(t) \mathbb{A}(Q_{\mathrm{min}}^C, Q_C,
Q_{\mathrm{min}}^N, Q_N)$. -/
noncomputable def consumptionRateN (QC QN : ℝ) : ℝ := P.θD t * auxA P.QCMin QC P.QNMin QN
theorem consumptionRateN_def (QC QN : ℝ) :
    consumptionRateN P t QC QN = P.θD t * auxA P.QCMin QC P.QNMin QN := by rfl
/-- Carbon quota consumption rate for mucilage release $\sigma_M = \Theta_M(t)
\mathbb{A}(Q_{\mathrm{min}}^C, Q_C, \alpha Q_N^+, Q_C)$. -/
noncomputable def consumptionRateM (QC QN : ℝ) : ℝ := P.θM t * auxA P.QCMin QC (P.α * max QN 0) QC
theorem consumptionRateM_def (QC QN : ℝ) :
    consumptionRateM P t QC QN = P.θM t * auxA P.QCMin QC (P.α * max QN 0) QC := by rfl
/-- Total carbon quota consumption rate $\sigma_C = \alpha \sigma_N + \sigma_M$. -/
noncomputable def consumptionRateC (QC QN : ℝ) : ℝ :=
  P.α * consumptionRateN P t QC QN + consumptionRateM P t QC QN
theorem consumptionRateC_def (QC QN : ℝ) : consumptionRateC P t QC QN =
    P.α * consumptionRateN P t QC QN + consumptionRateM P t QC QN := by rfl
end RateDefs

section RateProperties
variable {P : MucilageParameters}
/-- Equivalence of `growthRateD` with the Droop–Liebig minimum formula for positive quotas. -/
theorem growthRateD_eq_min_pos (hQCMin : 0 ≤ P.QCMin) (hQNMin : 0 ≤ P.QNMin) (t : ℝ) {QC QN : ℝ}
    (hQC : 0 < QC) (hQN : 0 < QN) : growthRateD P t QC QN =
      P.μD t * min (max (1 - P.QCMin / QC) 0) (max (1 - P.QNMin / QN) 0) := by
  rw [growthRateD_def, auxA_eq_min_of_pos hQCMin hQC hQNMin hQN]
/-- Equivalence of `secretionRateM` with $\mu_M \min((1 - Q_{\mathrm{min}}^C / Q_C)^+,
(1 - \alpha Q_N / Q_C)^+)$ for $Q_C > 0$ and $Q_N \ge 0$. -/
theorem secretionRateM_eq_min_pos (hQCMin : 0 ≤ P.QCMin) (hα : 0 ≤ P.α) (t : ℝ) {QC QN : ℝ}
    (hQC : 0 < QC) (hQN : 0 ≤ QN) : secretionRateM P t QC QN =
      P.μM t * min (max (1 - P.QCMin / QC) 0) (max (1 - P.α * QN / QC) 0) := by
  rw [secretionRateM_def, max_eq_left hQN, auxA_eq_min_of_pos hQCMin hQC (mul_nonneg hα hQN) hQC]
/-- Equivalence of `consumptionRateN` with the Droop–Liebig minimum formula for positive quotas. -/
theorem consumptionRateN_eq_min_pos (hQCMin : 0 ≤ P.QCMin) (hQNMin : 0 ≤ P.QNMin) (t : ℝ)
    {QC QN : ℝ} (hQC : 0 < QC) (hQN : 0 < QN) : consumptionRateN P t QC QN =
      P.θD t * min (max (1 - P.QCMin / QC) 0) (max (1 - P.QNMin / QN) 0) := by
  rw [consumptionRateN_def, auxA_eq_min_of_pos hQCMin hQC hQNMin hQN]
/-- Equivalence of `consumptionRateM` with $\Theta_M \min((1 - Q_{\mathrm{min}}^C / Q_C)^+,
(1 - \alpha Q_N / Q_C)^+)$ for $Q_C > 0$ and $Q_N \ge 0$. -/
theorem consumptionRateM_eq_min_pos (hQCMin : 0 ≤ P.QCMin) (hα : 0 ≤ P.α) (t : ℝ) {QC QN : ℝ}
    (hQC : 0 < QC) (hQN : 0 ≤ QN) : consumptionRateM P t QC QN =
      P.θM t * min (max (1 - P.QCMin / QC) 0) (max (1 - P.α * QN / QC) 0) := by
  rw [consumptionRateM_def, max_eq_left hQN, auxA_eq_min_of_pos hQCMin hQC (mul_nonneg hα hQN) hQC]
/-- Equivalence of `consumptionRateC` with the Droop–Liebig and excess-carbon formula for positive
quotas. -/
theorem consumptionRateC_eq_min_pos (hQCMin : 0 ≤ P.QCMin) (hQNMin : 0 ≤ P.QNMin) (hα : 0 ≤ P.α)
    (t : ℝ) {QC QN : ℝ} (hQC : 0 < QC) (hQN : 0 < QN) : consumptionRateC P t QC QN =
      P.α * (P.θD t * min (max (1 - P.QCMin / QC) 0) (max (1 - P.QNMin / QN) 0)) +
      P.θM t * min (max (1 - P.QCMin / QC) 0) (max (1 - P.α * QN / QC) 0) := by
  rw [consumptionRateC_def, consumptionRateN_eq_min_pos hQCMin hQNMin t hQC hQN,
    consumptionRateM_eq_min_pos hQCMin hα t hQC hQN.le]

section RateBounds
variable {M t : ℝ}
theorem uptakeN_nonneg (hP : P.HasBounds M) {N : ℝ} (ht : 0 ≤ t) (hN : 0 ≤ N) :
    0 ≤ uptakeN P t N :=
  mul_nonneg (hP.VNmax_pos ht).le (div_nonneg hN (add_pos_of_pos_of_nonneg (hP.KN_pos ht) hN).le)
theorem uptakeN_le (hP : P.HasBounds M) {N : ℝ} (ht : 0 ≤ t) (hN : 0 ≤ N) :
    uptakeN P t N ≤ P.VNmax t := mul_le_of_le_one_right (hP.VNmax_pos ht).le
  ((div_le_one (add_pos_of_pos_of_nonneg (hP.KN_pos ht) hN)).mpr (by linarith [hP.KN_pos ht]))
theorem uptakeC_nonneg (hP : P.HasBounds M) {C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) :
    0 ≤ uptakeC P t C :=
  mul_nonneg (hP.VCmax_pos ht).le (div_nonneg hC (add_pos_of_pos_of_nonneg (hP.KC_pos ht) hC).le)
theorem uptakeC_le (hP : P.HasBounds M) {C : ℝ} (ht : 0 ≤ t) (hC : 0 ≤ C) :
    uptakeC P t C ≤ P.VCmax t := mul_le_of_le_one_right (hP.VCmax_pos ht).le
  ((div_le_one (add_pos_of_pos_of_nonneg (hP.KC_pos ht) hC)).mpr (by linarith [hP.KC_pos ht]))
theorem growthRateD_nonneg (hP : P.HasBounds M) (ht : 0 ≤ t) (QC QN : ℝ) :
    0 ≤ growthRateD P t QC QN := mul_nonneg (hP.μD_pos ht).le (auxA_nonneg _ _ _ _)
theorem growthRateD_le (hP : P.HasBounds M) (ht : 0 ≤ t) (QC QN : ℝ) :
    growthRateD P t QC QN ≤ P.μD t := mul_le_of_le_one_right (hP.μD_pos ht).le (auxA_le_one _ _ _ _)
theorem secretionRateM_nonneg (hP : P.HasBounds M) (ht : 0 ≤ t) (QC QN : ℝ) :
    0 ≤ secretionRateM P t QC QN := mul_nonneg (hP.μM_pos ht).le (auxA_nonneg _ _ _ _)
theorem secretionRateM_le (hP : P.HasBounds M) (ht : 0 ≤ t) (QC QN : ℝ) :
    secretionRateM P t QC QN ≤ P.μM t :=
  mul_le_of_le_one_right (hP.μM_pos ht).le (auxA_le_one _ _ _ _)
theorem consumptionRateN_nonneg (hP : P.HasBounds M) (ht : 0 ≤ t) (QC QN : ℝ) :
    0 ≤ consumptionRateN P t QC QN := mul_nonneg (hP.θD_pos ht).le (auxA_nonneg _ _ _ _)
theorem consumptionRateN_le (hP : P.HasBounds M) (ht : 0 ≤ t) (QC QN : ℝ) :
    consumptionRateN P t QC QN ≤ P.θD t :=
  mul_le_of_le_one_right (hP.θD_pos ht).le (auxA_le_one _ _ _ _)
theorem consumptionRateM_nonneg (hP : P.HasBounds M) (ht : 0 ≤ t) (QC QN : ℝ) :
    0 ≤ consumptionRateM P t QC QN := mul_nonneg (hP.θM_pos ht).le (auxA_nonneg _ _ _ _)
theorem consumptionRateM_le (hP : P.HasBounds M) (ht : 0 ≤ t) (QC QN : ℝ) :
    consumptionRateM P t QC QN ≤ P.θM t :=
  mul_le_of_le_one_right (hP.θM_pos ht).le (auxA_le_one _ _ _ _)
theorem consumptionRateC_nonneg (hP : P.HasBounds M) (ht : 0 ≤ t) (QC QN : ℝ) :
    0 ≤ consumptionRateC P t QC QN :=
  add_nonneg (mul_nonneg hP.α_pos.le (consumptionRateN_nonneg hP ht QC QN))
    (consumptionRateM_nonneg hP ht QC QN)
theorem consumptionRateC_le (hP : P.HasBounds M) (ht : 0 ≤ t) (QC QN : ℝ) :
    consumptionRateC P t QC QN ≤ P.α * P.θD t + P.θM t :=
  add_le_add (mul_le_mul_of_nonneg_left (consumptionRateN_le hP ht QC QN) hP.α_pos.le)
    (consumptionRateM_le hP ht QC QN)
end RateBounds

theorem growthRateD_eq_zero_of_le_QCMin (hQCMin : 0 < P.QCMin) (t : ℝ) {QC : ℝ}
    (hQC : QC ≤ P.QCMin) (QN : ℝ) : growthRateD P t QC QN = 0 := by
  rw [growthRateD_def, auxA_eq_zero_of_le_left hQCMin hQC, mul_zero]
theorem growthRateD_eq_zero_of_le_QNMin (hQNMin : 0 < P.QNMin) (t QC : ℝ) {QN : ℝ}
    (hQN : QN ≤ P.QNMin) : growthRateD P t QC QN = 0 := by
  rw [growthRateD_def, auxA_eq_zero_of_le_right hQNMin hQN, mul_zero]
theorem consumptionRateN_eq_zero_of_le_QCMin (hQCMin : 0 < P.QCMin) (t : ℝ) {QC : ℝ}
    (hQC : QC ≤ P.QCMin) (QN : ℝ) : consumptionRateN P t QC QN = 0 := by
  rw [consumptionRateN_def, auxA_eq_zero_of_le_left hQCMin hQC, mul_zero]
theorem consumptionRateN_eq_zero_of_le_QNMin (hQNMin : 0 < P.QNMin) (t QC : ℝ) {QN : ℝ}
    (hQN : QN ≤ P.QNMin) : consumptionRateN P t QC QN = 0 := by
  rw [consumptionRateN_def, auxA_eq_zero_of_le_right hQNMin hQN, mul_zero]
theorem consumptionRateM_eq_zero_of_le_QCMin (hQCMin : 0 < P.QCMin) (t : ℝ) {QC : ℝ}
    (hQC : QC ≤ P.QCMin) (QN : ℝ) : consumptionRateM P t QC QN = 0 := by
  rw [consumptionRateM_def, auxA_eq_zero_of_le_left hQCMin hQC, mul_zero]
theorem secretionRateM_eq_zero_of_le_QCMin (hQCMin : 0 < P.QCMin) (t : ℝ) {QC : ℝ}
    (hQC : QC ≤ P.QCMin) (QN : ℝ) : secretionRateM P t QC QN = 0 := by
  rw [secretionRateM_def, auxA_eq_zero_of_le_left hQCMin hQC, mul_zero]
end RateProperties

/-! ## 2. Chemostat Vector Fields $F(t, X)$ and $F(t, X^+)$ and Joint Continuity -/

section VectorFields
section FieldDefs
variable (P : MucilageParameters) (t : ℝ) (X : EuclideanSpace ℝ (Fin 6))
/-- Right-hand side vector field $F(t, X)$ of the two-nutrient marine mucilage chemostat ODE
for state $X = (N, C, Q_N, Q_C, D, M) \in \mathbb{R}^6$. -/
noncomputable def mucilageField : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2
  ![P.a * (P.Nin t - X idxN) - uptakeN P t (X idxN) * X idxD,
    P.a * (P.Cin t - X idxC) - uptakeC P t (X idxC) * X idxD,
    uptakeN P t (X idxN) - consumptionRateN P t (X idxQC) (X idxQN) -
      growthRateD P t (X idxQC) (X idxQN) * X idxQN,
    uptakeC P t (X idxC) - consumptionRateC P t (X idxQC) (X idxQN) -
      growthRateD P t (X idxQC) (X idxQN) * X idxQC,
    growthRateD P t (X idxQC) (X idxQN) * X idxD - (P.a + P.mD t) * X idxD,
    secretionRateM P t (X idxQC) (X idxQN) * X idxD - P.a * X idxM]
theorem mucilageField_def : mucilageField P t X = WithLp.toLp 2
  ![P.a * (P.Nin t - X idxN) - uptakeN P t (X idxN) * X idxD,
    P.a * (P.Cin t - X idxC) - uptakeC P t (X idxC) * X idxD,
    uptakeN P t (X idxN) - consumptionRateN P t (X idxQC) (X idxQN) -
      growthRateD P t (X idxQC) (X idxQN) * X idxQN,
    uptakeC P t (X idxC) - consumptionRateC P t (X idxQC) (X idxQN) -
      growthRateD P t (X idxQC) (X idxQN) * X idxQC,
    growthRateD P t (X idxQC) (X idxQN) * X idxD - (P.a + P.mD t) * X idxD,
    secretionRateM P t (X idxQC) (X idxQN) * X idxD - P.a * X idxM] := by rfl
@[simp] theorem mucilageField_apply_0 :
    mucilageField P t X 0 = P.a * (P.Nin t - X 0) - uptakeN P t (X 0) * X 4 := by rfl
@[simp] theorem mucilageField_apply_1 :
    mucilageField P t X 1 = P.a * (P.Cin t - X 1) - uptakeC P t (X 1) * X 4 := by rfl
@[simp] theorem mucilageField_apply_2 : mucilageField P t X 2 =
    uptakeN P t (X 0) - consumptionRateN P t (X 3) (X 2) - growthRateD P t (X 3) (X 2) * X 2 := by
  rfl
@[simp] theorem mucilageField_apply_3 : mucilageField P t X 3 =
    uptakeC P t (X 1) - consumptionRateC P t (X 3) (X 2) - growthRateD P t (X 3) (X 2) * X 3 := by
  rfl
@[simp] theorem mucilageField_apply_4 :
    mucilageField P t X 4 = growthRateD P t (X 3) (X 2) * X 4 - (P.a + P.mD t) * X 4 := by rfl
@[simp] theorem mucilageField_apply_5 :
    mucilageField P t X 5 = secretionRateM P t (X 3) (X 2) * X 4 - P.a * X 5 := by rfl
/-- Positive-part regularized vector field $F(t, X^+)$ on $\mathbb{R} \times \mathbb{R}^6$. -/
noncomputable def mucilageFieldPosPart : EuclideanSpace ℝ (Fin 6) :=
  mucilageField P t (posPartVec X)
theorem mucilageFieldPosPart_def :
    mucilageFieldPosPart P t X = mucilageField P t (posPartVec X) := by rfl
@[simp] theorem mucilageFieldPosPart_apply (i : Fin 6) :
    mucilageFieldPosPart P t X i = mucilageField P t (posPartVec X) i := by rfl
end FieldDefs

/-- On nonnegative states, `mucilageFieldPosPart` coincides with `mucilageField`. -/
theorem mucilageFieldPosPart_eq_of_nonneg {P : MucilageParameters} {t : ℝ}
    {X : EuclideanSpace ℝ (Fin 6)} (hX : IsNonnegState X) :
    mucilageFieldPosPart P t X = mucilageField P t X := by
  rw [mucilageFieldPosPart_def, posPartVec_eq_self hX]

private lemma prod_abs_sub_le (q p : ℝ × ℝ) : |q.1 - p.1| ≤ dist q p ∧ |q.2 - p.2| ≤ dist q p := by
  simp only [← Real.dist_eq, Prod.dist_eq]; exact ⟨le_max_left _ _, le_max_right _ _⟩

private lemma continuous_auxA_growth (P : MucilageParameters)
    (hQCMin : 0 < P.QCMin) (hQNMin : 0 < P.QNMin) :
    Continuous (fun p : ℝ × ℝ ↦ auxA P.QCMin p.1 P.QNMin p.2) := by
  refine Metric.continuous_iff.mpr fun p ε hε ↦ ?_
  set δ := min P.QCMin P.QNMin; have hδ : 0 < δ := lt_min hQCMin hQNMin
  refine ⟨ε * δ / 2, by positivity, fun q hq ↦ ?_⟩; rw [Real.dist_eq]
  have hlip := abs_auxA_sub_auxA_le (a₁ := P.QCMin) (b₁ := q.1) (c₁ := P.QNMin) (d₁ := q.2)
    (a₂ := P.QCMin) (b₂ := p.1) (c₂ := P.QNMin) (d₂ := p.2)
    hδ (min_le_left _ _) (min_le_left _ _) (min_le_right _ _) (min_le_right _ _)
  simp only [sub_self, abs_zero, add_zero, mul_zero, zero_div, zero_add] at hlip
  exact hlip.trans_lt ((div_le_div_of_nonneg_right
    (add_le_add (prod_abs_sub_le q p).1 (prod_abs_sub_le q p).2) hδ.le).trans_lt
    ((show (ε * δ / 2 + ε * δ / 2) / δ = ε by field_simp [hδ.ne']; ring) ▸
      div_lt_div_of_pos_right (add_lt_add hq hq) hδ))

private lemma continuous_auxA_secretion (P : MucilageParameters) (hQCMin : 0 < P.QCMin) :
    Continuous (fun p : ℝ × ℝ ↦ auxA P.QCMin p.1 (P.α * max p.2 0) p.1) := by
  refine Metric.continuous_iff.mpr fun p ε hε ↦ ?_
  set C := 2 * (|P.α| + 1) / P.QCMin; have hC : 0 < C := by positivity
  refine ⟨ε / C, div_pos hε hC, fun q hq ↦ ?_⟩; rw [Real.dist_eq]
  have hlip := abs_auxA_sub_auxA_same_le (a₁ := P.QCMin) (b₁ := q.1) (c₁ := P.α * max q.2 0)
    (a₂ := P.QCMin) (b₂ := p.1) (c₂ := P.α * max p.2 0) hQCMin le_rfl le_rfl
  simp only [sub_self, abs_zero, zero_add] at hlip
  have hα : |P.α * max q.2 0 - P.α * max p.2 0| ≤ |P.α| * |q.2 - p.2| := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_posPart_sub_le q.2 p.2) (abs_nonneg _)
  have hnum : 2 * (|P.α * max q.2 0 - P.α * max p.2 0| + |q.1 - p.1|) ≤
      2 * (|P.α| * dist q p + dist q p) := by
    linarith [mul_le_mul_of_nonneg_left (prod_abs_sub_le q p).2 (abs_nonneg P.α),
      (prod_abs_sub_le q p).1]
  refine (hlip.trans (div_le_div_of_nonneg_right hnum hQCMin.le)).trans_lt ?_
  rw [show 2 * (|P.α| * dist q p + dist q p) / P.QCMin = C * dist q p by dsimp only [C]; ring]
  exact (mul_lt_mul_of_pos_left hq hC).trans_eq (mul_div_cancel₀ ε hC.ne')

/-- Joint continuity of `(t, X) ↦ mucilageField P t X` on `[0, +∞) × ODE.nonnegOrthant (Fin 6)`. -/
theorem continuousOn_mucilageField {P : MucilageParameters} {M : ℝ} (hP : P.HasBounds M) :
    ContinuousOn (uncurry (mucilageField P)) (Ici 0 ×ˢ ODE.nonnegOrthant (Fin 6)) := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin 6)) := Ici 0 ×ˢ ODE.nonnegOrthant (Fin 6)
  have hparam {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) : ContinuousOn (fun p ↦ f p.1) S :=
    hf.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hcoord (j : Fin 6) : ContinuousOn (fun p ↦ p.2 j) S :=
    ((EuclideanSpace.proj j).continuous.comp continuous_snd).continuousOn
  have hτN : ContinuousOn (fun p ↦ uptakeN P p.1 (p.2 0)) S :=
    (hparam hP.continuousOn_VNmax).mul ((hcoord 0).div ((hparam hP.continuousOn_KN).add (hcoord 0))
      fun p hp ↦ (add_pos_of_pos_of_nonneg (hP.KN_pos hp.1) (hp.2 0)).ne')
  have hτC : ContinuousOn (fun p ↦ uptakeC P p.1 (p.2 1)) S :=
    (hparam hP.continuousOn_VCmax).mul ((hcoord 1).div ((hparam hP.continuousOn_KC).add (hcoord 1))
      fun p hp ↦ (add_pos_of_pos_of_nonneg (hP.KC_pos hp.1) (hp.2 1)).ne')
  have hA1 := (continuous_auxA_growth P hP.QCMin_pos hP.QNMin_pos).continuousOn.comp
    ((hcoord 3).prodMk (hcoord 2)) (mapsTo_univ _ _)
  have hA2 := (continuous_auxA_secretion P hP.QCMin_pos).continuousOn.comp
    ((hcoord 3).prodMk (hcoord 2)) (mapsTo_univ _ _)
  have hτD := (hparam hP.continuousOn_μD).mul hA1; have hτM := (hparam hP.continuousOn_μM).mul hA2
  have hσN := (hparam hP.continuousOn_θD).mul hA1; have hσM := (hparam hP.continuousOn_θM).mul hA2
  have hσC := ((continuousOn_const (c := P.α)).mul hσN).add hσM
  have heq : uncurry (mucilageField P) =
      fun p ↦ WithLp.toLp 2 (fun i ↦ mucilageField P p.1 p.2 i) := rfl
  rw [heq]; refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.mpr ?_)
  rintro ⟨_ | _ | _ | _ | _ | _ | _, hi⟩
  · exact (continuousOn_const.fun_mul ((hparam hP.continuousOn_Nin).fun_sub (hcoord 0))).fun_sub
      (hτN.fun_mul (hcoord 4))
  · exact (continuousOn_const.fun_mul ((hparam hP.continuousOn_Cin).fun_sub (hcoord 1))).fun_sub
      (hτC.fun_mul (hcoord 4))
  · exact (hτN.fun_sub hσN).fun_sub (hτD.fun_mul (hcoord 2))
  · exact (hτC.fun_sub hσC).fun_sub (hτD.fun_mul (hcoord 3))
  · exact (hτD.fun_mul (hcoord 4)).fun_sub
      ((continuousOn_const.fun_add (hparam hP.continuousOn_mD)).fun_mul (hcoord 4))
  · exact (hτM.fun_mul (hcoord 4)).fun_sub (continuousOn_const.fun_mul (hcoord 5))
  · omega
/-- Joint continuity of `(t, X) ↦ mucilageFieldPosPart P t X` on `[0, +∞) × ℝ⁶`. -/
theorem continuousOn_mucilageFieldPosPart {P : MucilageParameters} {M : ℝ} (hP : P.HasBounds M) :
    ContinuousOn (uncurry (mucilageFieldPosPart P)) (Ici 0 ×ˢ univ) := by
  have heq : uncurry (mucilageFieldPosPart P) =
      fun p : ℝ × EuclideanSpace ℝ (Fin 6) ↦ uncurry (mucilageField P) (p.1, posPartVec p.2) := by
    ext p i; simp [uncurry]
  rw [heq]; exact (continuousOn_mucilageField hP).comp
    (continuous_fst.prodMk (continuous_posPartVec.comp continuous_snd)).continuousOn
    fun p hp ↦ ⟨hp.1, posPartVec_mem_nonnegOrthant p.2⟩
/-- Continuity of `t ↦ mucilageField P t (X t)` on `[a, b]` when $0 \le a$ and $X \ge 0$ is
continuous. -/
theorem continuousOn_mucilageField_comp {P : MucilageParameters} {M a b : ℝ}
    (hP : P.HasBounds M) (ha : 0 ≤ a) {X : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hX_cont : ContinuousOn X (Icc a b)) (hX_nonneg : ∀ t ∈ Icc a b, IsNonnegState (X t)) :
    ContinuousOn (fun t ↦ mucilageField P t (X t)) (Icc a b) :=
  (continuousOn_mucilageField hP).comp (continuousOn_id.prodMk hX_cont)
    fun t ht ↦ ⟨ha.trans ht.1, (hX_nonneg t ht).mem_nonnegOrthant⟩
/-- Continuity of `t ↦ mucilageFieldPosPart P t (X t)` on `[a, b]` when $0 \le a$ and $X$ is
continuous. -/
theorem continuousOn_mucilageFieldPosPart_comp {P : MucilageParameters} {M a b : ℝ}
    (hP : P.HasBounds M) (ha : 0 ≤ a) {X : ℝ → EuclideanSpace ℝ (Fin 6)}
    (hX_cont : ContinuousOn X (Icc a b)) :
    ContinuousOn (fun t ↦ mucilageFieldPosPart P t (X t)) (Icc a b) :=
  (continuousOn_mucilageFieldPosPart hP).comp (continuousOn_id.prodMk hX_cont)
    fun _ ht ↦ ⟨ha.trans ht.1, trivial⟩
end VectorFields

/-! ## 3. Solution Predicates and Equivalences for Systems `(S+)` and `(S)` -/

section Solutions
section SolutionDefs
variable (P : MucilageParameters) (X₀ : EuclideanSpace ℝ (Fin 6))
  (X : ℝ → EuclideanSpace ℝ (Fin 6))
/-- Solution on `[0, T]` to the positive-part ODE $X'(t) = F(t, X(t)^+)$, $X(0) = X_0$. -/
def IsPosPartSolutionOn (T : ℝ) : Prop :=
  0 ≤ T ∧ X 0 = X₀ ∧ AbsolutelyContinuousOnInterval X 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt X (mucilageFieldPosPart P t (X t)) t
theorem isPosPartSolutionOn_def (T : ℝ) :
    IsPosPartSolutionOn P X₀ X T = (0 ≤ T ∧ X 0 = X₀ ∧ AbsolutelyContinuousOnInterval X 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt X (mucilageFieldPosPart P t (X t)) t) := by rfl
/-- Global solution on $[0, +\infty)$ to $X'(t) = F(t, X(t)^+)$, $X(0) = X_0$. -/
def IsPosPartSolutionGlobal : Prop := ∀ T ≥ 0, IsPosPartSolutionOn P X₀ X T
theorem isPosPartSolutionGlobal_def :
    IsPosPartSolutionGlobal P X₀ X = ∀ T ≥ 0, IsPosPartSolutionOn P X₀ X T := by rfl
/-- Maximal solution on $[0, T_{\max})$ ($T_{\max} \in (0, +\infty]$) to $X'(t) = F(t, X(t)^+)$,
$X(0) = X_0$. -/
def IsMaximalPosPartSolution (Tmax : ℝ≥0∞) : Prop :=
  0 < Tmax ∧ (∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < Tmax → IsPosPartSolutionOn P X₀ X T) ∧
    ∀ Y T, IsPosPartSolutionOn P X₀ Y T → ENNReal.ofReal T < Tmax ∧ EqOn Y X (Icc 0 T)
theorem isMaximalPosPartSolution_def (Tmax : ℝ≥0∞) : IsMaximalPosPartSolution P X₀ X Tmax =
    (0 < Tmax ∧ (∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < Tmax → IsPosPartSolutionOn P X₀ X T) ∧
      ∀ Y T, IsPosPartSolutionOn P X₀ Y T → ENNReal.ofReal T < Tmax ∧ EqOn Y X (Icc 0 T)) := by rfl
/-- Nonnegative absolutely continuous solution on `[0, T]` to $X'(t) = F(t, X(t))$, $X(0) = X_0$. -/
def IsMucilageSolutionOn (T : ℝ) : Prop :=
  0 ≤ T ∧ X 0 = X₀ ∧ (∀ t ∈ Icc 0 T, IsNonnegState (X t)) ∧ AbsolutelyContinuousOnInterval X 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt X (mucilageField P t (X t)) t
theorem isMucilageSolutionOn_def (T : ℝ) : IsMucilageSolutionOn P X₀ X T =
    (0 ≤ T ∧ X 0 = X₀ ∧ (∀ t ∈ Icc 0 T, IsNonnegState (X t)) ∧
      AbsolutelyContinuousOnInterval X 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt X (mucilageField P t (X t)) t) := by rfl
/-- Global nonnegative solution on $[0, +\infty)$ to $X'(t) = F(t, X(t))$. -/
def IsMucilageSolutionGlobal : Prop := ∀ T ≥ 0, IsMucilageSolutionOn P X₀ X T
theorem isMucilageSolutionGlobal_def :
    IsMucilageSolutionGlobal P X₀ X = ∀ T ≥ 0, IsMucilageSolutionOn P X₀ X T := by rfl
/-- Nonnegative solution on $[0, T_{\max})$ ($T_{\max} > 0$) to $X'(t) = F(t, X(t))$. -/
def IsMucilageSolutionIco (Tmax : ℝ) : Prop :=
  0 < Tmax ∧ ∀ T ∈ Ico 0 Tmax, IsMucilageSolutionOn P X₀ X T
theorem isMucilageSolutionIco_def (Tmax : ℝ) : IsMucilageSolutionIco P X₀ X Tmax =
    (0 < Tmax ∧ ∀ T ∈ Ico 0 Tmax, IsMucilageSolutionOn P X₀ X T) := by rfl
/-- Maximal nonnegative solution on $[0, T_{\max})$ ($T_{\max} \in (0, +\infty]$) to
$X'(t) = F(t, X(t))$, $X(0) = X_0$. -/
def IsMaximalMucilageSolution (Tmax : ℝ≥0∞) : Prop :=
  0 < Tmax ∧ (∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < Tmax → IsMucilageSolutionOn P X₀ X T) ∧
    ∀ Y T, IsMucilageSolutionOn P X₀ Y T → ENNReal.ofReal T < Tmax ∧ EqOn Y X (Icc 0 T)
theorem isMaximalMucilageSolution_def (Tmax : ℝ≥0∞) : IsMaximalMucilageSolution P X₀ X Tmax =
    (0 < Tmax ∧ (∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < Tmax → IsMucilageSolutionOn P X₀ X T) ∧
      ∀ Y T, IsMucilageSolutionOn P X₀ Y T → ENNReal.ofReal T < Tmax ∧ EqOn Y X (Icc 0 T)) := by rfl
end SolutionDefs

theorem isPosPartSolutionOn_iff {P X₀ X T} :
    IsPosPartSolutionOn P X₀ X T ↔ 0 ≤ T ∧ X 0 = X₀ ∧ AbsolutelyContinuousOnInterval X 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt X (mucilageFieldPosPart P t (X t)) t := Iff.rfl
theorem isPosPartSolutionGlobal_iff {P X₀ X} :
    IsPosPartSolutionGlobal P X₀ X ↔ ∀ T ≥ 0, IsPosPartSolutionOn P X₀ X T := Iff.rfl
theorem isMaximalPosPartSolution_iff {P X₀ X Tmax} : IsMaximalPosPartSolution P X₀ X Tmax ↔
    0 < Tmax ∧ (∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < Tmax → IsPosPartSolutionOn P X₀ X T) ∧
      ∀ Y T, IsPosPartSolutionOn P X₀ Y T → ENNReal.ofReal T < Tmax ∧ EqOn Y X (Icc 0 T) := Iff.rfl
theorem isMucilageSolutionOn_iff {P X₀ X T} :
    IsMucilageSolutionOn P X₀ X T ↔ 0 ≤ T ∧ X 0 = X₀ ∧ (∀ t ∈ Icc 0 T, IsNonnegState (X t)) ∧
      AbsolutelyContinuousOnInterval X 0 T ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt X (mucilageField P t (X t)) t := Iff.rfl
theorem isMucilageSolutionGlobal_iff {P X₀ X} :
    IsMucilageSolutionGlobal P X₀ X ↔ ∀ T ≥ 0, IsMucilageSolutionOn P X₀ X T := Iff.rfl
theorem isMucilageSolutionIco_iff {P X₀ X Tmax} : IsMucilageSolutionIco P X₀ X Tmax ↔
    0 < Tmax ∧ ∀ T ∈ Ico 0 Tmax, IsMucilageSolutionOn P X₀ X T := Iff.rfl
theorem isMaximalMucilageSolution_iff {P X₀ X Tmax} : IsMaximalMucilageSolution P X₀ X Tmax ↔
    0 < Tmax ∧ (∀ T : ℝ, 0 ≤ T → ENNReal.ofReal T < Tmax → IsMucilageSolutionOn P X₀ X T) ∧
      ∀ Y T, IsMucilageSolutionOn P X₀ Y T → ENNReal.ofReal T < Tmax ∧ EqOn Y X (Icc 0 T) := Iff.rfl
/-- Characterization of `IsMaximalPosPartSolution` at $T_{\max} = \top$. -/
theorem isMaximalPosPartSolution_top_iff {P X₀ X} : IsMaximalPosPartSolution P X₀ X ⊤ ↔
    IsPosPartSolutionGlobal P X₀ X ∧ ∀ Y T, IsPosPartSolutionOn P X₀ Y T → EqOn Y X (Icc 0 T) := by
  simp [isMaximalPosPartSolution_iff, isPosPartSolutionGlobal_iff]
/-- Characterization of `IsMaximalMucilageSolution` at $T_{\max} = \top$. -/
theorem isMaximalMucilageSolution_top_iff {P X₀ X} :
    IsMaximalMucilageSolution P X₀ X ⊤ ↔ IsMucilageSolutionGlobal P X₀ X ∧
      ∀ Y T, IsMucilageSolutionOn P X₀ Y T → EqOn Y X (Icc 0 T) := by
  simp [isMaximalMucilageSolution_iff, isMucilageSolutionGlobal_iff]
/-- Equivalence between `IsMucilageSolutionOn` and nonnegativity plus `IsPosPartSolutionOn`. -/
theorem isMucilageSolutionOn_iff_isPosPartSolutionOn {P X₀ X T} :
    IsMucilageSolutionOn P X₀ X T ↔
      (∀ t ∈ Icc 0 T, IsNonnegState (X t)) ∧ IsPosPartSolutionOn P X₀ X T := by
  rw [isMucilageSolutionOn_iff, isPosPartSolutionOn_iff]
  refine ⟨fun ⟨hT, h0, hnn, hac, hd⟩ ↦ ⟨hnn, hT, h0, hac, ?_⟩,
    fun ⟨hnn, hT, h0, hac, hd⟩ ↦ ⟨hT, h0, hnn, hac, ?_⟩⟩ <;>
  · rw [ae_restrict_iff' measurableSet_Icc] at hd ⊢; filter_upwards [hd] with t ht htI
    simpa only [mucilageFieldPosPart_eq_of_nonneg (hnn t htI)] using ht htI
/-- Global equivalence between `IsMucilageSolutionGlobal` and nonnegativity plus
`IsPosPartSolutionGlobal`. -/
theorem isMucilageSolutionGlobal_iff_isPosPartSolutionGlobal {P X₀ X} :
    IsMucilageSolutionGlobal P X₀ X ↔
      (∀ t ≥ 0, IsNonnegState (X t)) ∧ IsPosPartSolutionGlobal P X₀ X := by
  simp only [isMucilageSolutionGlobal_iff, isPosPartSolutionGlobal_iff,
    isMucilageSolutionOn_iff_isPosPartSolutionOn]
  exact ⟨fun h ↦ ⟨fun t ht ↦ (h t ht).1 t (right_mem_Icc.mpr ht), fun T hT ↦ (h T hT).2⟩,
    fun ⟨hnn, hsol⟩ T hT ↦ ⟨fun t ht ↦ hnn t ht.1, hsol T hT⟩⟩

section PosPartSolutionAPI
variable {P : MucilageParameters} {X₀ : EuclideanSpace ℝ (Fin 6)}
  {X Y : ℝ → EuclideanSpace ℝ (Fin 6)} {T T' : ℝ}
namespace IsPosPartSolutionOn
theorem nonneg_end (h : IsPosPartSolutionOn P X₀ X T) : 0 ≤ T := h.1
theorem init (h : IsPosPartSolutionOn P X₀ X T) : X 0 = X₀ := h.2.1
theorem absolutelyContinuousOnInterval (h : IsPosPartSolutionOn P X₀ X T) :
    AbsolutelyContinuousOnInterval X 0 T := h.2.2.1
theorem ae_hasDerivAt (h : IsPosPartSolutionOn P X₀ X T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt X (mucilageFieldPosPart P t (X t)) t := h.2.2.2
theorem continuousOn (h : IsPosPartSolutionOn P X₀ X T) : ContinuousOn X (Icc 0 T) := by
  simpa only [uIcc_of_le h.nonneg_end] using h.absolutelyContinuousOnInterval.continuousOn
theorem mono (h : IsPosPartSolutionOn P X₀ X T) (hT' : 0 ≤ T') (hT'T : T' ≤ T) :
    IsPosPartSolutionOn P X₀ X T' := by
  refine ⟨hT', h.init, ?_,
    ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hT'T) h.ae_hasDerivAt⟩
  refine h.absolutelyContinuousOnInterval.mono ?_
  rw [uIcc_of_le hT', uIcc_of_le h.nonneg_end]; exact Icc_subset_Icc_right hT'T
theorem congr (h : IsPosPartSolutionOn P X₀ X T) (hXY : EqOn X Y (Icc 0 T)) :
    IsPosPartSolutionOn P X₀ Y T := by
  refine ⟨h.nonneg_end, (hXY (left_mem_Icc.mpr h.nonneg_end)).symm.trans h.init,
    h.absolutelyContinuousOnInterval.congr (uIcc_of_le h.nonneg_end ▸ hXY), ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
  have hneT : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp h.ae_hasDerivAt, hne0, hneT]
    with t hdt ht0 htT ht
  exact hXY ht ▸ (hdt ht).congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Icc 0 T, Icc_mem_nhds (ht.1.lt_of_ne' ht0) (ht.2.lt_of_ne htT), hXY.symm⟩)
theorem integrableOn_comp {M : ℝ} (hP : P.HasBounds M) (h : IsPosPartSolutionOn P X₀ X T) :
    IntegrableOn (fun t ↦ mucilageFieldPosPart P t (X t)) (Icc 0 T) :=
  (continuousOn_mucilageFieldPosPart_comp hP le_rfl h.continuousOn).integrableOn_Icc
end IsPosPartSolutionOn
/-- Picard integral equivalence for `IsPosPartSolutionOn` under `P.HasBounds M`. -/
theorem isPosPartSolutionOn_iff_eq_add_intervalIntegral {P : MucilageParameters} {M : ℝ}
    (hP : P.HasBounds M) {X₀ X T} (hT : 0 ≤ T) : IsPosPartSolutionOn P X₀ X T ↔
      ContinuousOn X (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, X t = X₀ + ∫ s in (0 : ℝ)..t, mucilageFieldPosPart P s (X s) := by
  constructor
  · intro h
    have hpic := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hT (h.integrableOn_comp hP)).mp ⟨h.absolutelyContinuousOnInterval, h.ae_hasDerivAt⟩
    exact ⟨h.continuousOn, fun t ht ↦ by simpa only [h.init] using hpic t ht⟩
  · rintro ⟨hX_cont, hX_int⟩
    have hX0 : X 0 = X₀ := by simpa using hX_int 0 (left_mem_Icc.mpr hT)
    have hint : IntegrableOn (fun t ↦ mucilageFieldPosPart P t (X t)) (Icc 0 T) :=
      (continuousOn_mucilageFieldPosPart_comp hP le_rfl hX_cont).integrableOn_Icc
    have hsol := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := X) hT hint).mpr fun t ht ↦ by rw [hX0]; exact hX_int t ht
    exact ⟨hT, hX0, hsol.1, hsol.2⟩
private lemma eq_add_intervalIntegral_posPart_of_hasDerivAt_on {M : ℝ} (hP : P.HasBounds M)
    (hX_cont : ContinuousOn X (Icc 0 T)) (hX0 : X 0 = X₀)
    (hX_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt X (mucilageFieldPosPart P t (X t)) t) :
    ∀ t ∈ Icc 0 T, X t = X₀ + ∫ s in (0 : ℝ)..t, mucilageFieldPosPart P s (X s) := fun t ht ↦ by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hci := continuousOn_mucilageFieldPosPart_comp hP le_rfl (hX_cont.mono hsub)
  have hftc := integral_eq_of_hasDerivAt_off_countable_of_le
    X (fun s ↦ mucilageFieldPosPart P s (X s)) ht.1 countable_empty (hX_cont.mono hsub)
    (fun s hs ↦ hX_deriv s ⟨hs.1.1, hs.1.2.trans_le ht.2⟩) (hci.intervalIntegrable_of_Icc ht.1)
  rw [hX0] at hftc; rw [hftc, add_sub_cancel]
/-- Within-interval derivative equivalence (`HasDerivWithinAt`) for `IsPosPartSolutionOn`. -/
theorem isPosPartSolutionOn_iff_hasDerivWithinAt {P : MucilageParameters} {M : ℝ}
    (hP : P.HasBounds M) {X₀ X T} (hT : 0 ≤ T) : IsPosPartSolutionOn P X₀ X T ↔
      ContinuousOn X (Icc 0 T) ∧ X 0 = X₀ ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt X (mucilageFieldPosPart P t (X t)) (Icc 0 T) t := by
  rw [isPosPartSolutionOn_iff_eq_add_intervalIntegral hP hT]
  refine ⟨fun ⟨hX_cont, hX_int⟩ ↦ ?_, fun ⟨hX_cont, hX0, hX_deriv⟩ ↦ ⟨hX_cont,
    eq_add_intervalIntegral_posPart_of_hasDerivAt_on hP hX_cont hX0 fun s hs ↦
      (hX_deriv s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)⟩⟩
  refine ⟨hX_cont, by simpa using hX_int 0 (left_mem_Icc.mpr hT), fun t ht ↦ ?_⟩
  let g := fun s ↦ mucilageFieldPosPart P (projIcc 0 T hT s) (X (projIcc 0 T hT s))
  have hg : Continuous g :=
    (continuousOn_mucilageFieldPosPart_comp hP le_rfl hX_cont).comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc (h := hT))) fun s ↦ (projIcc 0 T hT s).2
  have hprim : HasDerivAt (fun r ↦ X₀ + ∫ s in (0 : ℝ)..r, g s)
      (mucilageFieldPosPart P t (X t)) t := by
    simpa only [g, projIcc_of_mem hT ht] using
      (hg.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add X₀
  have hEq : ∀ r ∈ Icc 0 T, X r = X₀ + ∫ s in (0 : ℝ)..r, g s := fun r hr ↦ (hX_int r hr).trans
    (congrArg (X₀ + ·) (intervalIntegral.integral_congr fun s hs ↦ by
      simp only [g, projIcc_of_mem hT (uIcc_subset_Icc (left_mem_Icc.mpr hT) hr hs)]))
  exact hprim.hasDerivWithinAt.congr hEq (hEq t ht)
/-- Interior derivative equivalence (`HasDerivAt` on `(0, T)`) for `IsPosPartSolutionOn`. -/
theorem isPosPartSolutionOn_iff_hasDerivAt {P : MucilageParameters} {M : ℝ}
    (hP : P.HasBounds M) {X₀ X T} (hT : 0 ≤ T) : IsPosPartSolutionOn P X₀ X T ↔
      ContinuousOn X (Icc 0 T) ∧ X 0 = X₀ ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt X (mucilageFieldPosPart P t (X t)) t := by
  refine ⟨fun h ↦ ?_, fun ⟨hc, h0, hd⟩ ↦ (isPosPartSolutionOn_iff_eq_add_intervalIntegral hP hT).mpr
    ⟨hc, eq_add_intervalIntegral_posPart_of_hasDerivAt_on hP hc h0 hd⟩⟩
  have hd := (isPosPartSolutionOn_iff_hasDerivWithinAt hP hT).mp h
  exact ⟨hd.1, hd.2.1, fun t ht ↦
    (hd.2.2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
namespace IsPosPartSolutionOn
theorem eq_add_intervalIntegral {M : ℝ} (hP : P.HasBounds M) (h : IsPosPartSolutionOn P X₀ X T)
    {t : ℝ} (ht : t ∈ Icc 0 T) : X t = X₀ + ∫ s in (0 : ℝ)..t, mucilageFieldPosPart P s (X s) :=
  ((isPosPartSolutionOn_iff_eq_add_intervalIntegral hP h.nonneg_end).mp h).2 t ht
theorem hasDerivWithinAt {M : ℝ} (hP : P.HasBounds M) (h : IsPosPartSolutionOn P X₀ X T)
    {t : ℝ} (ht : t ∈ Icc 0 T) : HasDerivWithinAt X (mucilageFieldPosPart P t (X t)) (Icc 0 T) t :=
  ((isPosPartSolutionOn_iff_hasDerivWithinAt hP h.nonneg_end).mp h).2.2 t ht
theorem hasDerivAt {M : ℝ} (hP : P.HasBounds M) (h : IsPosPartSolutionOn P X₀ X T)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt X (mucilageFieldPosPart P t (X t)) t :=
  ((isPosPartSolutionOn_iff_hasDerivAt hP h.nonneg_end).mp h).2.2 t ht
end IsPosPartSolutionOn
namespace IsPosPartSolutionGlobal
theorem «on» (h : IsPosPartSolutionGlobal P X₀ X) (hT : 0 ≤ T) : IsPosPartSolutionOn P X₀ X T :=
  h T hT
theorem init (h : IsPosPartSolutionGlobal P X₀ X) : X 0 = X₀ := (h.on le_rfl).init
theorem continuousOn (h : IsPosPartSolutionGlobal P X₀ X) : ContinuousOn X (Ici 0) := fun t ht ↦
  ((h.on (show 0 ≤ t + 1 by linarith [mem_Ici.mp ht])).continuousOn t
    ⟨mem_Ici.mp ht, by linarith⟩).mono_left (le_inf inf_le_left (le_principal_iff.mpr
      (mem_nhdsWithin.mpr ⟨Iio (t + 1), isOpen_Iio, lt_add_one t, fun _ hs ↦ ⟨hs.2, hs.1.le⟩⟩)))
end IsPosPartSolutionGlobal
/-- Picard integral equivalence for `IsPosPartSolutionGlobal` under `P.HasBounds M`. -/
theorem isPosPartSolutionGlobal_iff_eq_add_intervalIntegral {P : MucilageParameters} {M : ℝ}
    (hP : P.HasBounds M) {X₀ X} : IsPosPartSolutionGlobal P X₀ X ↔ ContinuousOn X (Ici 0) ∧
      ∀ t ≥ 0, X t = X₀ + ∫ s in (0 : ℝ)..t, mucilageFieldPosPart P s (X s) :=
  ⟨fun h ↦ ⟨h.continuousOn, fun _ ht ↦ (h.on ht).eq_add_intervalIntegral hP (right_mem_Icc.mpr ht)⟩,
   fun ⟨hc, hi⟩ _ hT ↦ (isPosPartSolutionOn_iff_eq_add_intervalIntegral hP hT).mpr
    ⟨hc.mono Icc_subset_Ici_self, fun t ht ↦ hi t ht.1⟩⟩
/-- Classical derivative equivalence on $(0, +\infty)$ for `IsPosPartSolutionGlobal`. -/
theorem isPosPartSolutionGlobal_iff_hasDerivAt {P : MucilageParameters} {M : ℝ}
    (hP : P.HasBounds M) {X₀ X} : IsPosPartSolutionGlobal P X₀ X ↔ ContinuousOn X (Ici 0) ∧
      X 0 = X₀ ∧ ∀ t > 0, HasDerivAt X (mucilageFieldPosPart P t (X t)) t :=
  ⟨fun h ↦ ⟨h.continuousOn, h.init, fun t ht ↦
    (h.on (show 0 ≤ t + 1 by linarith)).hasDerivAt hP ⟨ht, by linarith⟩⟩,
   fun ⟨hc, h0, hd⟩ _ hT ↦ (isPosPartSolutionOn_iff_hasDerivAt hP hT).mpr
    ⟨hc.mono Icc_subset_Ici_self, h0, fun t ht ↦ hd t ht.1⟩⟩
end PosPartSolutionAPI

section MucilageSolutionAPI
variable {P : MucilageParameters} {X₀ : EuclideanSpace ℝ (Fin 6)}
  {X Y : ℝ → EuclideanSpace ℝ (Fin 6)} {T T' Tmax : ℝ}
namespace IsMucilageSolutionOn
theorem nonneg_end (h : IsMucilageSolutionOn P X₀ X T) : 0 ≤ T := h.1
theorem init (h : IsMucilageSolutionOn P X₀ X T) : X 0 = X₀ := h.2.1
theorem nonneg_on (h : IsMucilageSolutionOn P X₀ X T) :
    ∀ t ∈ Icc 0 T, IsNonnegState (X t) := h.2.2.1
theorem init_nonneg (h : IsMucilageSolutionOn P X₀ X T) : IsNonnegState X₀ :=
  h.init ▸ h.nonneg_on 0 (left_mem_Icc.mpr h.nonneg_end)
theorem absolutelyContinuousOnInterval (h : IsMucilageSolutionOn P X₀ X T) :
    AbsolutelyContinuousOnInterval X 0 T := h.2.2.2.1
theorem ae_hasDerivAt (h : IsMucilageSolutionOn P X₀ X T) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T), HasDerivAt X (mucilageField P t (X t)) t := h.2.2.2.2
theorem isPosPartSolutionOn (h : IsMucilageSolutionOn P X₀ X T) : IsPosPartSolutionOn P X₀ X T :=
  (isMucilageSolutionOn_iff_isPosPartSolutionOn.mp h).2
theorem continuousOn (h : IsMucilageSolutionOn P X₀ X T) : ContinuousOn X (Icc 0 T) :=
  h.isPosPartSolutionOn.continuousOn
theorem mono (h : IsMucilageSolutionOn P X₀ X T) (hT' : 0 ≤ T') (hT'T : T' ≤ T) :
    IsMucilageSolutionOn P X₀ X T' := isMucilageSolutionOn_iff_isPosPartSolutionOn.mpr
  ⟨fun t ht ↦ h.nonneg_on t (Icc_subset_Icc_right hT'T ht), h.isPosPartSolutionOn.mono hT' hT'T⟩
theorem congr (h : IsMucilageSolutionOn P X₀ X T) (hXY : EqOn X Y (Icc 0 T)) :
    IsMucilageSolutionOn P X₀ Y T := isMucilageSolutionOn_iff_isPosPartSolutionOn.mpr
  ⟨fun t ht ↦ hXY ht ▸ h.nonneg_on t ht, h.isPosPartSolutionOn.congr hXY⟩
theorem integrableOn_comp {M : ℝ} (hP : P.HasBounds M) (h : IsMucilageSolutionOn P X₀ X T) :
    IntegrableOn (fun t ↦ mucilageField P t (X t)) (Icc 0 T) :=
  (continuousOn_mucilageField_comp hP le_rfl h.continuousOn h.nonneg_on).integrableOn_Icc
end IsMucilageSolutionOn
/-- Picard integral equivalence for `IsMucilageSolutionOn` under `P.HasBounds M`. -/
theorem isMucilageSolutionOn_iff_eq_add_intervalIntegral {P : MucilageParameters} {M : ℝ}
    (hP : P.HasBounds M) {X₀ X T} (hT : 0 ≤ T) : IsMucilageSolutionOn P X₀ X T ↔
      ContinuousOn X (Icc 0 T) ∧ (∀ t ∈ Icc 0 T, IsNonnegState (X t)) ∧
      ∀ t ∈ Icc 0 T, X t = X₀ + ∫ s in (0 : ℝ)..t, mucilageField P s (X s) := by
  rw [isMucilageSolutionOn_iff_isPosPartSolutionOn,
    isPosPartSolutionOn_iff_eq_add_intervalIntegral hP hT]
  refine ⟨fun ⟨hnn, hc, hi⟩ ↦ ⟨hc, hnn, fun t ht ↦ (hi t ht).trans (congrArg (X₀ + ·)
    (intervalIntegral.integral_congr fun s hs ↦ mucilageFieldPosPart_eq_of_nonneg
      (hnn s (uIcc_subset_Icc (left_mem_Icc.mpr hT) ht hs))))⟩,
    fun ⟨hc, hnn, hi⟩ ↦ ⟨hnn, hc, fun t ht ↦ (hi t ht).trans (congrArg (X₀ + ·)
      (intervalIntegral.integral_congr fun s hs ↦ (mucilageFieldPosPart_eq_of_nonneg
        (hnn s (uIcc_subset_Icc (left_mem_Icc.mpr hT) ht hs))).symm))⟩⟩
/-- Within-interval derivative equivalence (`HasDerivWithinAt`) for `IsMucilageSolutionOn`. -/
theorem isMucilageSolutionOn_iff_hasDerivWithinAt {P : MucilageParameters} {M : ℝ}
    (hP : P.HasBounds M) {X₀ X T} (hT : 0 ≤ T) : IsMucilageSolutionOn P X₀ X T ↔
      ContinuousOn X (Icc 0 T) ∧ X 0 = X₀ ∧ (∀ t ∈ Icc 0 T, IsNonnegState (X t)) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt X (mucilageField P t (X t)) (Icc 0 T) t := by
  rw [isMucilageSolutionOn_iff_isPosPartSolutionOn, isPosPartSolutionOn_iff_hasDerivWithinAt hP hT]
  refine ⟨fun ⟨hnn, hc, h0, hd⟩ ↦ ⟨hc, h0, hnn, fun t ht ↦ by
      simpa only [mucilageFieldPosPart_eq_of_nonneg (hnn t ht)] using hd t ht⟩,
    fun ⟨hc, h0, hnn, hd⟩ ↦ ⟨hnn, hc, h0, fun t ht ↦ by
      simpa only [mucilageFieldPosPart_eq_of_nonneg (hnn t ht)] using hd t ht⟩⟩
/-- Interior derivative equivalence (`HasDerivAt` on `(0, T)`) for `IsMucilageSolutionOn`. -/
theorem isMucilageSolutionOn_iff_hasDerivAt {P : MucilageParameters} {M : ℝ}
    (hP : P.HasBounds M) {X₀ X T} (hT : 0 ≤ T) : IsMucilageSolutionOn P X₀ X T ↔
      ContinuousOn X (Icc 0 T) ∧ X 0 = X₀ ∧ (∀ t ∈ Icc 0 T, IsNonnegState (X t)) ∧
      ∀ t ∈ Ioo 0 T, HasDerivAt X (mucilageField P t (X t)) t := by
  rw [isMucilageSolutionOn_iff_isPosPartSolutionOn, isPosPartSolutionOn_iff_hasDerivAt hP hT]
  refine ⟨fun ⟨hnn, hc, h0, hd⟩ ↦ ⟨hc, h0, hnn, fun t ht ↦ by
      simpa only [mucilageFieldPosPart_eq_of_nonneg (hnn t ⟨ht.1.le, ht.2.le⟩)] using hd t ht⟩,
    fun ⟨hc, h0, hnn, hd⟩ ↦ ⟨hnn, hc, h0, fun t ht ↦ by
      simpa only [mucilageFieldPosPart_eq_of_nonneg (hnn t ⟨ht.1.le, ht.2.le⟩)] using hd t ht⟩⟩
namespace IsMucilageSolutionOn
theorem eq_add_intervalIntegral {M : ℝ} (hP : P.HasBounds M) (h : IsMucilageSolutionOn P X₀ X T)
    {t : ℝ} (ht : t ∈ Icc 0 T) : X t = X₀ + ∫ s in (0 : ℝ)..t, mucilageField P s (X s) :=
  ((isMucilageSolutionOn_iff_eq_add_intervalIntegral hP h.nonneg_end).mp h).2.2 t ht
theorem hasDerivWithinAt {M : ℝ} (hP : P.HasBounds M) (h : IsMucilageSolutionOn P X₀ X T)
    {t : ℝ} (ht : t ∈ Icc 0 T) : HasDerivWithinAt X (mucilageField P t (X t)) (Icc 0 T) t :=
  ((isMucilageSolutionOn_iff_hasDerivWithinAt hP h.nonneg_end).mp h).2.2.2 t ht
theorem hasDerivAt {M : ℝ} (hP : P.HasBounds M) (h : IsMucilageSolutionOn P X₀ X T)
    {t : ℝ} (ht : t ∈ Ioo 0 T) : HasDerivAt X (mucilageField P t (X t)) t :=
  ((isMucilageSolutionOn_iff_hasDerivAt hP h.nonneg_end).mp h).2.2.2 t ht
end IsMucilageSolutionOn
namespace IsMucilageSolutionGlobal
theorem «on» (h : IsMucilageSolutionGlobal P X₀ X) (hT : 0 ≤ T) : IsMucilageSolutionOn P X₀ X T :=
  h T hT
theorem ico (h : IsMucilageSolutionGlobal P X₀ X) (hTmax : 0 < Tmax) :
    IsMucilageSolutionIco P X₀ X Tmax := ⟨hTmax, fun T hT ↦ h T hT.1⟩
theorem init (h : IsMucilageSolutionGlobal P X₀ X) : X 0 = X₀ := (h.on le_rfl).init
theorem init_nonneg (h : IsMucilageSolutionGlobal P X₀ X) : IsNonnegState X₀ :=
  (h.on le_rfl).init_nonneg
theorem nonneg_on (h : IsMucilageSolutionGlobal P X₀ X) {t : ℝ} (ht : 0 ≤ t) :
    IsNonnegState (X t) := (h.on ht).nonneg_on t (right_mem_Icc.mpr ht)
theorem isPosPartSolutionGlobal (h : IsMucilageSolutionGlobal P X₀ X) :
    IsPosPartSolutionGlobal P X₀ X := (isMucilageSolutionGlobal_iff_isPosPartSolutionGlobal.mp h).2
theorem continuousOn (h : IsMucilageSolutionGlobal P X₀ X) : ContinuousOn X (Ici 0) :=
  h.isPosPartSolutionGlobal.continuousOn
end IsMucilageSolutionGlobal
/-- Picard integral equivalence for `IsMucilageSolutionGlobal` under `P.HasBounds M`. -/
theorem isMucilageSolutionGlobal_iff_eq_add_intervalIntegral {P : MucilageParameters} {M : ℝ}
    (hP : P.HasBounds M) {X₀ X} :
    IsMucilageSolutionGlobal P X₀ X ↔ ContinuousOn X (Ici 0) ∧ (∀ t ≥ 0, IsNonnegState (X t)) ∧
      ∀ t ≥ 0, X t = X₀ + ∫ s in (0 : ℝ)..t, mucilageField P s (X s) :=
  ⟨fun h ↦ ⟨h.continuousOn, fun _ ht ↦ h.nonneg_on ht, fun _ ht ↦
    (h.on ht).eq_add_intervalIntegral hP (right_mem_Icc.mpr ht)⟩,
   fun ⟨hc, hnn, hi⟩ _ hT ↦ (isMucilageSolutionOn_iff_eq_add_intervalIntegral hP hT).mpr
    ⟨hc.mono Icc_subset_Ici_self, fun t ht ↦ hnn t ht.1, fun t ht ↦ hi t ht.1⟩⟩
/-- Classical derivative equivalence on `(0, +∞)` for `IsMucilageSolutionGlobal`. -/
theorem isMucilageSolutionGlobal_iff_hasDerivAt {P : MucilageParameters} {M : ℝ}
    (hP : P.HasBounds M) {X₀ X} : IsMucilageSolutionGlobal P X₀ X ↔
      ContinuousOn X (Ici 0) ∧ X 0 = X₀ ∧ (∀ t ≥ 0, IsNonnegState (X t)) ∧
      ∀ t > 0, HasDerivAt X (mucilageField P t (X t)) t :=
  ⟨fun h ↦ ⟨h.continuousOn, h.init, fun _ ht ↦ h.nonneg_on ht, fun t ht ↦
    (h.on (show 0 ≤ t + 1 by linarith)).hasDerivAt hP ⟨ht, by linarith⟩⟩,
   fun ⟨hc, h0, hnn, hd⟩ _ hT ↦ (isMucilageSolutionOn_iff_hasDerivAt hP hT).mpr
    ⟨hc.mono Icc_subset_Ici_self, h0, fun t ht ↦ hnn t ht.1, fun t ht ↦ hd t ht.1⟩⟩
namespace IsMucilageSolutionIco
theorem pos_end (h : IsMucilageSolutionIco P X₀ X Tmax) : 0 < Tmax := h.1
theorem «on» (h : IsMucilageSolutionIco P X₀ X Tmax) (hT : T ∈ Ico 0 Tmax) :
    IsMucilageSolutionOn P X₀ X T := h.2 T hT
theorem init (h : IsMucilageSolutionIco P X₀ X Tmax) : X 0 = X₀ := (h.on ⟨le_rfl, h.pos_end⟩).init
theorem init_nonneg (h : IsMucilageSolutionIco P X₀ X Tmax) : IsNonnegState X₀ :=
  (h.on ⟨le_rfl, h.pos_end⟩).init_nonneg
theorem nonneg_on (h : IsMucilageSolutionIco P X₀ X Tmax) {t : ℝ} (ht : t ∈ Ico 0 Tmax) :
    IsNonnegState (X t) := (h.on ht).nonneg_on t (right_mem_Icc.mpr ht.1)
theorem continuousOn (h : IsMucilageSolutionIco P X₀ X Tmax) : ContinuousOn X (Ico 0 Tmax) :=
    fun t ht ↦ by
  set T₁ := (t + Tmax) / 2
  have htT₁ : t < T₁ := by dsimp only [T₁]; linarith [ht.2]
  have hT₁T : T₁ < Tmax := by dsimp only [T₁]; linarith [ht.2]
  exact ((h.on ⟨ht.1.trans htT₁.le, hT₁T⟩).continuousOn t ⟨ht.1, htT₁.le⟩).mono_left
    (le_inf inf_le_left (le_principal_iff.mpr
      (mem_nhdsWithin.mpr ⟨Iio T₁, isOpen_Iio, htT₁, fun _ hs ↦ ⟨hs.2.1, hs.1.le⟩⟩)))
end IsMucilageSolutionIco
/-- Picard integral equivalence for `IsMucilageSolutionIco` under `P.HasBounds M`. -/
theorem isMucilageSolutionIco_iff_eq_add_intervalIntegral {P : MucilageParameters} {M : ℝ}
    (hP : P.HasBounds M) {X₀ X Tmax} (hTmax : 0 < Tmax) : IsMucilageSolutionIco P X₀ X Tmax ↔
      ContinuousOn X (Ico 0 Tmax) ∧ (∀ t ∈ Ico 0 Tmax, IsNonnegState (X t)) ∧
      ∀ t ∈ Ico 0 Tmax, X t = X₀ + ∫ s in (0 : ℝ)..t, mucilageField P s (X s) := by
  refine ⟨fun h ↦ ⟨h.continuousOn, fun _ ht ↦ h.nonneg_on ht, fun _ ht ↦
    (h.on ht).eq_add_intervalIntegral hP (right_mem_Icc.mpr ht.1)⟩, fun ⟨hc, hnn, hi⟩ ↦
    ⟨hTmax, fun T hT ↦ (isMucilageSolutionOn_iff_eq_add_intervalIntegral hP hT.1).mpr ?_⟩⟩
  have hsub : Icc 0 T ⊆ Ico 0 Tmax := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt hT.2⟩
  exact ⟨hc.mono hsub, fun t ht ↦ hnn t (hsub ht), fun t ht ↦ hi t (hsub ht)⟩
/-- Classical derivative equivalence on `(0, Tmax)` for `IsMucilageSolutionIco`. -/
theorem isMucilageSolutionIco_iff_hasDerivAt {P : MucilageParameters} {M : ℝ}
    (hP : P.HasBounds M) {X₀ X Tmax} (hTmax : 0 < Tmax) : IsMucilageSolutionIco P X₀ X Tmax ↔
      ContinuousOn X (Ico 0 Tmax) ∧ X 0 = X₀ ∧ (∀ t ∈ Ico 0 Tmax, IsNonnegState (X t)) ∧
      ∀ t ∈ Ioo 0 Tmax, HasDerivAt X (mucilageField P t (X t)) t := by
  refine ⟨fun h ↦ ⟨h.continuousOn, h.init, fun _ ht ↦ h.nonneg_on ht, fun t ht ↦
    (h.on ⟨by linarith [ht.1, ht.2], show (t + Tmax) / 2 < Tmax by linarith [ht.2]⟩).hasDerivAt
      hP ⟨ht.1, by linarith [ht.2]⟩⟩, fun ⟨hc, h0, hnn, hd⟩ ↦
    ⟨hTmax, fun T hT ↦ (isMucilageSolutionOn_iff_hasDerivAt hP hT.1).mpr ?_⟩⟩
  have hsub : Icc 0 T ⊆ Ico 0 Tmax := fun _ hs ↦ ⟨hs.1, hs.2.trans_lt hT.2⟩
  exact ⟨hc.mono hsub, h0, fun t ht ↦ hnn t (hsub ht), fun t ht ↦ hd t ⟨ht.1, ht.2.trans hT.2⟩⟩
end MucilageSolutionAPI
end Solutions

/-! ## 4. Intended-Domain Parameter and Trajectory Witnesses -/

section NonVacuity
/-- Realistic diatom chemostat parameter vector in $\mathbb{R}^{15}$ used for simulations. -/
noncomputable def table2ParamVec : EuclideanSpace ℝ (Fin 15) :=
  WithLp.toLp 2 ![0.59, 15, 2000, 70, 1.25, 400, 1.5, 0.5, 10, 16, 1.24, 8.2, 4.5, 1000, 0.1]
theorem table2ParamVec_def : table2ParamVec = WithLp.toLp 2
    ![0.59, 15, 2000, 70, 1.25, 400, 1.5, 0.5, 10, 16, 1.24, 8.2, 4.5, 1000, 0.1] := by rfl
/-- Membership of `table2ParamVec` in `paramBox 2001`. -/
theorem table2ParamVec_mem_paramBox : table2ParamVec ∈ paramBox 2001 := by
  rw [mem_paramBox_iff]; intro i; fin_cases i <;> simp [table2ParamVec_def] <;> norm_num
/-- Uniform parameter bounds `(MucilageParameters.ofConst table2ParamVec).HasBounds 2001`. -/
theorem hasBounds_table2ParamVec : (MucilageParameters.ofConst table2ParamVec).HasBounds 2001 :=
  hasBounds_ofConst_of_mem_paramBox (by norm_num) table2ParamVec_mem_paramBox
/-- Realistic nonnegative initial chemostat state in Table 1 units
($D$ in $10^9\,\mathrm{cell/L}$, so $D(0) = 10^5\,\mathrm{cell/L} = 10^{-4}$):
$(N_0, C_0, Q_{N,0}, Q_{C,0}, D_0, M_0) = (15, 2000, 10, 0.5, 10^{-4}, 0) \in \mathbb{R}^6$. -/
noncomputable def table2InitState : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![15, 2000, 10, 0.5, 1 / 10000, 0]
theorem table2InitState_def :
    table2InitState = WithLp.toLp 2 ![15, 2000, 10, 0.5, 1 / 10000, 0] := by rfl
/-- Coordinatewise nonnegativity of `table2InitState`. -/
theorem isNonnegState_table2InitState : IsNonnegState table2InitState := by
  rw [isNonnegState_iff]; intro i; fin_cases i <;> simp [table2InitState_def]; norm_num
/-- Constant parameter vector in $\mathbb{R}^{15}$ admitting a washout chemostat steady state. -/
noncomputable def steadyChemostatParamVec : EuclideanSpace ℝ (Fin 15) :=
  WithLp.toLp 2 ![1, 1, 1, 2, 1, 2, 1, 1 / 2, 1 / 2, 1, 1, 1, 1, 1, 1]
theorem steadyChemostatParamVec_def : steadyChemostatParamVec =
    WithLp.toLp 2 ![1, 1, 1, 2, 1, 2, 1, 1 / 2, 1 / 2, 1, 1, 1, 1, 1, 1] := by rfl
/-- Nonnegative chemostat equilibrium state $X_0 = (1, 1, 1, 1, 0, 0) \in \mathbb{R}^6$. -/
noncomputable def steadyChemostatState : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![1, 1, 1, 1, 0, 0]
theorem steadyChemostatState_def :
    steadyChemostatState = WithLp.toLp 2 ![1, 1, 1, 1, 0, 0] := by rfl
/-- Membership of `steadyChemostatParamVec` in `paramBox 3`. -/
theorem steadyChemostatParamVec_mem_paramBox : steadyChemostatParamVec ∈ paramBox 3 := by
  rw [mem_paramBox_iff]; intro i; fin_cases i <;> simp [steadyChemostatParamVec_def] <;> norm_num
/-- Equilibrium vanishing of `mucilageField` at `steadyChemostatState`. -/
theorem mucilageField_steadyChemostatState (t : ℝ) :
    mucilageField (MucilageParameters.ofConst steadyChemostatParamVec)
      t steadyChemostatState = 0 := by
  ext i
  have haux1 : auxA (1 / 2) 1 (1 / 2) 1 = 1 / 2 := by
    rw [auxA_eq_min_of_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  have haux2 : auxA (1 / 2) 1 1 1 = 0 := by
    rw [auxA_eq_min_of_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  fin_cases i <;> simp [uptakeN_def, uptakeC_def, growthRateD_def, secretionRateM_def,
    consumptionRateN_def, consumptionRateM_def, consumptionRateC_def, steadyChemostatParamVec_def,
    steadyChemostatState_def] <;> norm_num [haux1, haux2]
/-- The stationary trajectory `fun _ ↦ steadyChemostatState` is a global nonnegative solution to the
chemostat ODE for `MucilageParameters.ofConst steadyChemostatParamVec`. -/
theorem isMucilageSolutionGlobal_steadyChemostat :
    IsMucilageSolutionGlobal (MucilageParameters.ofConst steadyChemostatParamVec)
      steadyChemostatState (fun _ ↦ steadyChemostatState) := by
  have hP : (MucilageParameters.ofConst steadyChemostatParamVec).HasBounds 3 :=
    hasBounds_ofConst_of_mem_paramBox (by norm_num) steadyChemostatParamVec_mem_paramBox
  refine (isMucilageSolutionGlobal_iff_hasDerivAt hP).mpr
    ⟨continuousOn_const, rfl, fun _ _ ↦ isNonnegState_iff.mpr fun i ↦ ?_, fun t _ ↦ ?_⟩
  · fin_cases i <;> simp [steadyChemostatState_def]
  · rw [mucilageField_steadyChemostatState t]; exact hasDerivAt_const t steadyChemostatState
end NonVacuity
end Papers.arxiv_2301_03476
