module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Pierre, Guy Vallet, "A mathematical
   model of marine mucilage, the case of the liga on the Basque coast", arXiv:2301.03476 (v2),
   https://arxiv.org/abs/2301.03476. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.IntervalJetSpace
public import PaperLib.Analysis.Sobolev.PiecewiseChainRule.TimeParamSlicing
public import Papers.arxiv_2301_03476.PiecewiseField
public import Papers.arxiv_2301_03476.WellPosedness

import Mathlib.Analysis.Normed.Lp.ProdLp
import TauCeti.Analysis.ODE.Gronwall.TwoSided

/-!
# Parameter Stability and Space-Time Sobolev Regularity (`arXiv:2301.03476v2`)

Uniform trajectory bounds, repaired global Lipschitz regularity of the constant-parameter vector
field, space-time `W^{1,∞}` regularity of `(t, A) ↦ X(t, A)` and `∂_t X`, `C¹([0, T], ℝ⁶)`
Lipschitz dependence on `A`, and `C¹([0, T], C(closedParamBox M, ℝ⁶)) ∩ Lip([0, T], W^{1,∞})`
regularity for Charles Pierre and Guy Vallet, *A mathematical model of marine mucilage, the case of
the liga on the Basque coast* (`arXiv:2301.03476v2`, 2023-01-09, Section 4.3, `hal_2023_01.tex`),
proved under standard Lean axioms.

## Source correspondence (`arXiv:2301.03476v2`, `hal_2023_01.tex`)

- **Section 4.3** (lines 1202–1238): `constParamSol`, `trajectoryBound`, `norm_constParamSol_le`,
  `dtConstParamSol`.
- **Lemma 6** (`\label{lem:F-glob-lipschtz}`, lines 1239–1242, repaired via positive-part/clamped
  domain): `lipschitzOnWith_mucilageField_boxCube`,
  `lipschitzOnWith_mucilageFieldPosPart_boxCube_param`, `constFieldBound`.
- **Lemma 7** (`\label{lem:X-weak-differentiable}`, lines 1292–1300):
  `lipschitzOnWith_constParamSol_timeSpaceCyl`,
  `lipschitzOnWith_dtConstParamSol_timeSpaceCyl`, `constParamSolW1inf`,
  `dtConstParamSolW1inf`, `constParamSolC1`, `lipschitzOnWith_constParamSolC1`.
- **Lemma 8** (`\label{lem:stablilite}`, lines 1348–1352) and **Theorem 1(4)** (lines 756–770):
  `constParamSliceC0`, `contDiffOn_constParamSliceC0`, `constParamSliceW1inf`,
  `lipschitzOnWith_constParamSliceW1inf`.
-/

public section

namespace Papers.arxiv_2301_03476

open Filter Function intervalIntegral MeasureTheory Metric ODE PaperLib.Analysis Real Set
  TauCeti TopologicalSpace
open scoped ContDiff ENNReal NNReal Topology

/-! ## 1. Constant-Parameter Trajectories and Uniform Gronwall Bound -/

section ConstParamSol

/-- Solution trajectory $t \mapsto X(t, A)$ of the constant-parameter chemostat system with
initial data $X_0 \in \mathbb{R}^6$ and parameter vector $A \in \mathbb{R}^{15}$. -/
noncomputable def constParamSol (X₀ : EuclideanSpace ℝ (Fin 6))
    (A : EuclideanSpace ℝ (Fin 15)) (t : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  mucilageSol (MucilageParameters.ofConst A) X₀ t

theorem constParamSol_def (X₀ : EuclideanSpace ℝ (Fin 6)) (A : EuclideanSpace ℝ (Fin 15)) :
    constParamSol X₀ A = mucilageSol (MucilageParameters.ofConst A) X₀ := by rfl

/-- Evaluation of `constParamSol X₀ A` on $(-\infty, 0]$ equals $X_0$. -/
theorem constParamSol_of_nonpos (X₀ : EuclideanSpace ℝ (Fin 6)) (A : EuclideanSpace ℝ (Fin 15))
    {t : ℝ} (ht : t ≤ 0) : constParamSol X₀ A t = X₀ :=
  mucilageSol_of_nonpos (MucilageParameters.ofConst A) X₀ ht

/-- Initial condition `constParamSol X₀ A 0 = X₀`. -/
@[simp] theorem constParamSol_zero (X₀ : EuclideanSpace ℝ (Fin 6))
    (A : EuclideanSpace ℝ (Fin 15)) : constParamSol X₀ A 0 = X₀ :=
  mucilageSol_zero (MucilageParameters.ofConst A) X₀

/-- Global `(S+)` solution property for `constParamSol X₀ A` when $1 < M$ and
$A \in \overline{\mathcal{A}}$. -/
theorem isPosPartSolutionGlobal_constParamSol {M : ℝ} (hM : 1 < M)
    {A : EuclideanSpace ℝ (Fin 15)} (hA : A ∈ closedParamBox M)
    (X₀ : EuclideanSpace ℝ (Fin 6)) :
    IsPosPartSolutionGlobal (MucilageParameters.ofConst A) X₀ (constParamSol X₀ A) :=
  isPosPartSolutionGlobal_mucilageSol (hasBounds_ofConst_of_mem_closedParamBox hM hA) X₀

/-- Global nonnegative `(S)` solution property for `constParamSol X₀ A` when $1 < M$,
$A \in \overline{\mathcal{A}}$, and $X_0 \ge 0$. -/
theorem isMucilageSolutionGlobal_constParamSol {M : ℝ} (hM : 1 < M)
    {A : EuclideanSpace ℝ (Fin 15)} (hA : A ∈ closedParamBox M)
    {X₀ : EuclideanSpace ℝ (Fin 6)} (hX₀ : IsNonnegState X₀) :
    IsMucilageSolutionGlobal (MucilageParameters.ofConst A) X₀ (constParamSol X₀ A) :=
  isMucilageSolutionGlobal_mucilageSol (hasBounds_ofConst_of_mem_closedParamBox hM hA) hX₀

/-- Explicit uniform trajectory bound $\mathcal{K}(T, M, X_0) \ge 1$ for
`constParamSol X₀ A t` across $[0, T] \times \overline{\mathcal{A}}$. -/
noncomputable def trajectoryBound (T M : ℝ) (X₀ : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  max (Real.sqrt (Real.exp (gronwallConst (2 * M) * max T 0) *
    (‖X₀‖ ^ 2 + gronwallConst (2 * M) * max T 0))) 1

theorem trajectoryBound_def (T M : ℝ) (X₀ : EuclideanSpace ℝ (Fin 6)) :
    trajectoryBound T M X₀ = max (Real.sqrt (Real.exp (gronwallConst (2 * M) * max T 0) *
      (‖X₀‖ ^ 2 + gronwallConst (2 * M) * max T 0))) 1 := by rfl

/-- Lower bound `1 ≤ trajectoryBound T M X₀`. -/
theorem one_le_trajectoryBound (T M : ℝ) (X₀ : EuclideanSpace ℝ (Fin 6)) :
    1 ≤ trajectoryBound T M X₀ := le_max_right _ _

/-- Positivity `0 < trajectoryBound T M X₀`. -/
theorem trajectoryBound_pos (T M : ℝ) (X₀ : EuclideanSpace ℝ (Fin 6)) :
    0 < trajectoryBound T M X₀ := zero_lt_one.trans_le (one_le_trajectoryBound T M X₀)

/-- Reciprocal parameter bound `1 / M ≤ trajectoryBound T M X₀` for $1 < M$. -/
theorem inv_bound_le_trajectoryBound {M : ℝ} (hM : 1 < M) (T : ℝ)
    (X₀ : EuclideanSpace ℝ (Fin 6)) : 1 / M ≤ trajectoryBound T M X₀ :=
  ((div_lt_one (zero_lt_one.trans hM)).mpr hM).le.trans (one_le_trajectoryBound T M X₀)

/-- Norm bound `‖X₀‖ ≤ trajectoryBound T M X₀` at $t = 0$. -/
theorem norm_init_le_trajectoryBound (T M : ℝ) (X₀ : EuclideanSpace ℝ (Fin 6)) :
    ‖X₀‖ ≤ trajectoryBound T M X₀ := by
  have h1 : ‖X₀‖ ^ 2 ≤ Real.exp (gronwallConst (2 * M) * max T 0) *
      (‖X₀‖ ^ 2 + gronwallConst (2 * M) * max T 0) := by
    have hexp : 1 ≤ Real.exp (gronwallConst (2 * M) * max T 0) :=
      Real.one_le_exp (mul_nonneg (gronwallConst_nonneg _) (le_max_right _ _))
    have hnn : 0 ≤ ‖X₀‖ ^ 2 + gronwallConst (2 * M) * max T 0 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (gronwallConst_nonneg _) (le_max_right _ _))
    nlinarith [mul_le_mul_of_nonneg_right hexp hnn,
      mul_nonneg (gronwallConst_nonneg (2 * M)) (le_max_right T 0)]
  exact (Real.le_sqrt_of_sq_le h1).trans (le_max_left _ _)

/-- Uniform Euclidean norm bound `‖constParamSol X₀ A t‖ ≤ trajectoryBound T M X₀` for all
$t \in [0, T]$ and $A \in \overline{\mathcal{A}}$ when $1 < M$. -/
theorem norm_constParamSol_le {M T t : ℝ} (hM : 1 < M) {A : EuclideanSpace ℝ (Fin 15)}
    (hA : A ∈ closedParamBox M) (X₀ : EuclideanSpace ℝ (Fin 6)) (ht : t ∈ Icc 0 T) :
    ‖constParamSol X₀ A t‖ ≤ trajectoryBound T M X₀ := by
  have hP := hasBounds_ofConst_of_mem_closedParamBox hM hA
  have hsol := norm_mucilageSol_le hP X₀ ht.1
  have hC : 0 ≤ gronwallConst (2 * M) := gronwallConst_nonneg _
  have ht_max : t ≤ max T 0 := ht.2.trans (le_max_left _ _)
  have hsq : Real.exp (gronwallConst (2 * M) * t) * (‖X₀‖ ^ 2 + gronwallConst (2 * M) * t) ≤
      Real.exp (gronwallConst (2 * M) * max T 0) *
        (‖X₀‖ ^ 2 + gronwallConst (2 * M) * max T 0) :=
    mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_max hC))
      (by linarith [mul_le_mul_of_nonneg_left ht_max hC])
      (add_nonneg (sq_nonneg _) (mul_nonneg hC ht.1)) (Real.exp_pos _).le
  exact hsol.trans ((Real.sqrt_le_sqrt hsq).trans (le_max_left _ _))

/-- Hypercube enclosure `constParamSol X₀ A t ∈ [-K, K]⁶` for $t \in [0, T]$ and
$A \in \overline{\mathcal{A}}$. -/
theorem constParamSol_mem_boxCube_neg {M T t : ℝ} (hM : 1 < M) {A : EuclideanSpace ℝ (Fin 15)}
    (hA : A ∈ closedParamBox M) (X₀ : EuclideanSpace ℝ (Fin 6)) (ht : t ∈ Icc 0 T) :
    constParamSol X₀ A t ∈ ODE.boxCube (Fin 6) (-trajectoryBound T M X₀) (trajectoryBound T M X₀) :=
  ODE.mem_boxCube_iff.mpr fun i ↦ abs_le.mp <|
    (show |constParamSol X₀ A t i| ≤ ‖constParamSol X₀ A t‖ by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (constParamSol X₀ A t) i).trans
      (norm_constParamSol_le hM hA X₀ ht)

/-- Nonnegative hypercube enclosure `constParamSol X₀ A t ∈ [0, K]⁶` when $X_0 \ge 0$,
$t \in [0, T]$, and $A \in \overline{\mathcal{A}}$. -/
theorem constParamSol_mem_boxCube_nonneg {M T t : ℝ} (hM : 1 < M)
    {A : EuclideanSpace ℝ (Fin 15)} (hA : A ∈ closedParamBox M)
    {X₀ : EuclideanSpace ℝ (Fin 6)} (hX₀ : IsNonnegState X₀) (ht : t ∈ Icc 0 T) :
    constParamSol X₀ A t ∈ ODE.boxCube (Fin 6) 0 (trajectoryBound T M X₀) := by
  have hP := hasBounds_ofConst_of_mem_closedParamBox hM hA
  have hnn := isNonnegState_mucilageSol hP hX₀ t
  have hneg := ODE.mem_boxCube_iff.mp (constParamSol_mem_boxCube_neg hM hA X₀ ht)
  exact ODE.mem_boxCube_iff.mpr fun i ↦ ⟨hnn.coord_nonneg i, (hneg i).2⟩

/-- Time-derivative field $\partial_t X(t, A) = F((X(t, A))^+, A)$ for `constParamSol`. -/
noncomputable def dtConstParamSol (X₀ : EuclideanSpace ℝ (Fin 6)) (t : ℝ)
    (A : EuclideanSpace ℝ (Fin 15)) : EuclideanSpace ℝ (Fin 6) :=
  mucilageFieldPosPart (MucilageParameters.ofConst A) 0 (constParamSol X₀ A t)

theorem dtConstParamSol_def (X₀ : EuclideanSpace ℝ (Fin 6)) (t : ℝ)
    (A : EuclideanSpace ℝ (Fin 15)) :
    dtConstParamSol X₀ t A =
      mucilageFieldPosPart (MucilageParameters.ofConst A) 0 (constParamSol X₀ A t) := by rfl

private lemma mucilageField_ofConst_time_indep (A : EuclideanSpace ℝ (Fin 15)) (t : ℝ)
    (Y : EuclideanSpace ℝ (Fin 6)) :
    mucilageField (MucilageParameters.ofConst A) t Y =
      mucilageField (MucilageParameters.ofConst A) 0 Y := by
  ext i
  fin_cases i <;>
    simp [uptakeN_def, uptakeC_def, growthRateD_def, secretionRateM_def,
      consumptionRateN_def, consumptionRateM_def, consumptionRateC_def]

private lemma mucilageFieldPosPart_ofConst_time_indep (A : EuclideanSpace ℝ (Fin 15)) (t : ℝ)
    (Y : EuclideanSpace ℝ (Fin 6)) :
    mucilageFieldPosPart (MucilageParameters.ofConst A) t Y =
      mucilageFieldPosPart (MucilageParameters.ofConst A) 0 Y := by
  rw [mucilageFieldPosPart_def, mucilageFieldPosPart_def, mucilageField_ofConst_time_indep]

/-- On nonnegative initial data $X_0 \ge 0$, `dtConstParamSol` coincides with the un-regularized
chemostat field `mucilageField (MucilageParameters.ofConst A) 0 (constParamSol X₀ A t)`. -/
theorem dtConstParamSol_eq_mucilageField {M : ℝ} (hM : 1 < M) {A : EuclideanSpace ℝ (Fin 15)}
    (hA : A ∈ closedParamBox M) {X₀ : EuclideanSpace ℝ (Fin 6)} (hX₀ : IsNonnegState X₀)
    (t : ℝ) : dtConstParamSol X₀ t A =
      mucilageField (MucilageParameters.ofConst A) 0 (constParamSol X₀ A t) :=
  mucilageFieldPosPart_eq_of_nonneg
    (isNonnegState_mucilageSol (hasBounds_ofConst_of_mem_closedParamBox hM hA) hX₀ t)

/-- Identification of `dtConstParamSol` with `clampedConstField M (trajectoryBound T M X₀)` on
$[0, T] \times \overline{\mathcal{A}}$. -/
theorem dtConstParamSol_eq_clampedConstField {M T t : ℝ} (hM : 1 < M)
    {A : EuclideanSpace ℝ (Fin 15)} (hA : A ∈ closedParamBox M)
    (X₀ : EuclideanSpace ℝ (Fin 6)) (ht : t ∈ Icc 0 T) :
    dtConstParamSol X₀ t A = clampedConstField M (trajectoryBound T M X₀)
      (WithLp.toLp 2 (constParamSol X₀ A t, A)) :=
  (clampedConstField_eq_mucilageFieldPosPart (trajectoryBound_pos T M X₀).le
    (constParamSol_mem_boxCube_neg hM hA X₀ ht) hA).symm

/-- Within-interval derivative `HasDerivWithinAt (constParamSol X₀ A) (dtConstParamSol X₀ t A)`
on `[0, T]` for $A \in \overline{\mathcal{A}}$. -/
theorem hasDerivWithinAt_constParamSol {M T : ℝ} (hM : 1 < M) {A : EuclideanSpace ℝ (Fin 15)}
    (hA : A ∈ closedParamBox M) (X₀ : EuclideanSpace ℝ (Fin 6)) (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (constParamSol X₀ A) (dtConstParamSol X₀ t A) (Icc 0 T) t := by
  simpa only [dtConstParamSol_def, mucilageFieldPosPart_ofConst_time_indep] using
    ((isPosPartSolutionGlobal_constParamSol hM hA X₀).on hT).hasDerivWithinAt
      (hasBounds_ofConst_of_mem_closedParamBox hM hA) ht

/-- Interior derivative `HasDerivAt (constParamSol X₀ A) (dtConstParamSol X₀ t A)` on `(0, T)`
for $A \in \overline{\mathcal{A}}$. -/
theorem hasDerivAt_constParamSol {M T : ℝ} (hM : 1 < M) {A : EuclideanSpace ℝ (Fin 15)}
    (hA : A ∈ closedParamBox M) (X₀ : EuclideanSpace ℝ (Fin 6)) (hT : 0 ≤ T)
    {t : ℝ} (ht : t ∈ Ioo 0 T) :
    HasDerivAt (constParamSol X₀ A) (dtConstParamSol X₀ t A) t := by
  simpa only [dtConstParamSol_def, mucilageFieldPosPart_ofConst_time_indep] using
    ((isPosPartSolutionGlobal_constParamSol hM hA X₀).on hT).hasDerivAt
      (hasBounds_ofConst_of_mem_closedParamBox hM hA) ht

end ConstParamSol

/-! ## 2. Repaired Lemma 6: Global Lipschitz Regularity on $[0, K]^6 \times \overline{\mathcal{A}}$
-/

section RepairedLemma6

/-- Global Lipschitz regularity of the constant-parameter chemostat field `mucilageField` on
`[0, K]⁶ × closedParamBox M` for any $1 < M$ and $0 \le K$. -/
theorem lipschitzOnWith_mucilageField_boxCube {M K : ℝ} (hM : 1 < M) (hK : 0 ≤ K) :
    LipschitzOnWith (clampedFieldLipConst M K)
      (fun z : StateParamSpace ↦
        mucilageField (MucilageParameters.ofConst (WithLp.ofLp z).2) 0 (WithLp.ofLp z).1)
      {z : StateParamSpace | (WithLp.ofLp z).1 ∈ ODE.boxCube (Fin 6) 0 K ∧
        (WithLp.ofLp z).2 ∈ closedParamBox M} :=
  LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ by
    change dist (mucilageField (MucilageParameters.ofConst (WithLp.ofLp z₁).2) 0
        (WithLp.ofLp z₁).1)
        (mucilageField (MucilageParameters.ofConst (WithLp.ofLp z₂).2) 0
          (WithLp.ofLp z₂).1) ≤
      (clampedFieldLipConst M K : ℝ) * dist z₁ z₂
    rw [← clampedConstField_eq_mucilageField hz₁.1 hz₁.2,
      ← clampedConstField_eq_mucilageField hz₂.1 hz₂.2]
    exact (lipschitzWith_clampedConstField hM hK).dist_le_mul _ _

/-- Global Lipschitz regularity of `mucilageFieldPosPart` on `[-K, K]⁶ × closedParamBox M` for
any $1 < M$ and $0 \le K$. -/
theorem lipschitzOnWith_mucilageFieldPosPart_boxCube_param {M K : ℝ} (hM : 1 < M) (hK : 0 ≤ K) :
    LipschitzOnWith (clampedFieldLipConst M K)
      (fun z : StateParamSpace ↦
        mucilageFieldPosPart (MucilageParameters.ofConst (WithLp.ofLp z).2) 0 (WithLp.ofLp z).1)
      {z : StateParamSpace | (WithLp.ofLp z).1 ∈ ODE.boxCube (Fin 6) (-K) K ∧
        (WithLp.ofLp z).2 ∈ closedParamBox M} :=
  LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ by
    change dist (mucilageFieldPosPart (MucilageParameters.ofConst (WithLp.ofLp z₁).2) 0
        (WithLp.ofLp z₁).1)
        (mucilageFieldPosPart (MucilageParameters.ofConst (WithLp.ofLp z₂).2) 0
          (WithLp.ofLp z₂).1) ≤
      (clampedFieldLipConst M K : ℝ) * dist z₁ z₂
    rw [← clampedConstField_eq_mucilageFieldPosPart hK hz₁.1 hz₁.2,
      ← clampedConstField_eq_mucilageFieldPosPart hK hz₂.1 hz₂.2]
    exact (lipschitzWith_clampedConstField hM hK).dist_le_mul _ _

private lemma norm_withLp_pair_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (x : E₁) (y : E₂) : ‖WithLp.toLp 2 (x, y)‖ ≤ ‖x‖ + ‖y‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), WithLp.prod_norm_sq_eq_of_L2]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  nlinarith [norm_nonneg x, norm_nonneg y]

private lemma norm_clampedConstField_le {M K : ℝ} (hM : 1 < M) (hK : 0 ≤ K) :
    ∃ B : ℝ≥0, ∀ (Y : EuclideanSpace ℝ (Fin 6)) (A : EuclideanSpace ℝ (Fin 15)),
      Y ∈ ODE.boxCube (Fin 6) (-K) K → A ∈ closedParamBox M →
      ‖clampedConstField M K (WithLp.toLp 2 (Y, A))‖ ≤ B := by
  have hY_bdd : ∀ Y ∈ ODE.boxCube (Fin 6) (-K) K, ‖Y‖ ≤ 3 * K := fun Y hY ↦ by
    have hY' := ODE.mem_boxCube_iff.mp hY
    rw [← sq_le_sq₀ (norm_nonneg Y) (by positivity), EuclideanSpace.real_norm_sq_eq]
    refine ((Finset.sum_le_sum fun i _ ↦ ?_).trans_eq
      (by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] :
        ∑ _i : Fin 6, K ^ 2 = 6 * K ^ 2)).trans (by nlinarith [sq_nonneg K])
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr (hY' i)) 2
  obtain ⟨RA, hRA⟩ := isBounded_iff_forall_norm_le.mp (isBounded_closedParamBox M)
  set B : ℝ := ‖clampedConstField M K 0‖ + (clampedFieldLipConst M K : ℝ) * (3 * K + max RA 0)
  refine ⟨B.toNNReal, fun Y A hY hA ↦ ?_⟩
  have hB_nn : 0 ≤ B := add_nonneg (norm_nonneg _)
    (mul_nonneg (NNReal.coe_nonneg _) (by linarith [le_max_right RA 0]))
  rw [Real.coe_toNNReal B hB_nn]
  have hlip := (lipschitzWith_clampedConstField hM hK).norm_sub_le (WithLp.toLp 2 (Y, A)) 0
  rw [sub_zero] at hlip
  have hnormZ : ‖WithLp.toLp 2 (Y, A)‖ ≤ 3 * K + max RA 0 :=
    (norm_withLp_pair_le Y A).trans (add_le_add (hY_bdd Y hY) ((hRA A hA).trans (le_max_left _ _)))
  calc ‖clampedConstField M K (WithLp.toLp 2 (Y, A))‖
      ≤ ‖clampedConstField M K (WithLp.toLp 2 (Y, A)) - clampedConstField M K 0‖ +
          ‖clampedConstField M K 0‖ := norm_le_norm_sub_add _ _
    _ ≤ (clampedFieldLipConst M K : ℝ) * ‖WithLp.toLp 2 (Y, A)‖ +
          ‖clampedConstField M K 0‖ := add_le_add hlip le_rfl
    _ ≤ (clampedFieldLipConst M K : ℝ) * (3 * K + max RA 0) +
          ‖clampedConstField M K 0‖ := by gcongr
    _ = B := by dsimp only [B]; ring

/-- Uniform Euclidean norm bound for `dtConstParamSol X₀ t A` on
$[0, T] \times \overline{\mathcal{A}}$ when $1 < M$ and $0 \le T$. -/
noncomputable def constFieldBound (T M : ℝ) (X₀ : EuclideanSpace ℝ (Fin 6)) : ℝ≥0 :=
  @dite _ (1 < M ∧ 0 ≤ T) (Classical.propDecidable _)
    (fun h ↦ (norm_clampedConstField_le h.1 (trajectoryBound_pos T M X₀).le).choose) (fun _ ↦ 0)

/-- Uniform bound `‖dtConstParamSol X₀ t A‖ ≤ constFieldBound T M X₀` for $t \in [0, T]$ and
$A \in \overline{\mathcal{A}}$. -/
theorem norm_dtConstParamSol_le {M T t : ℝ} (hM : 1 < M) (hT : 0 ≤ T)
    {A : EuclideanSpace ℝ (Fin 15)} (hA : A ∈ closedParamBox M)
    (X₀ : EuclideanSpace ℝ (Fin 6)) (ht : t ∈ Icc 0 T) :
    ‖dtConstParamSol X₀ t A‖ ≤ constFieldBound T M X₀ := by
  rw [dtConstParamSol_eq_clampedConstField hM hA X₀ ht, constFieldBound]
  simp only [hM, hT, and_self, ↓reduceDIte]
  exact (norm_clampedConstField_le hM (trajectoryBound_pos T M X₀).le).choose_spec
    (constParamSol X₀ A t) A (constParamSol_mem_boxCube_neg hM hA X₀ ht) hA

end RepairedLemma6

/-! ## 3. Space-Time Lipschitz Bounds and Lemma 7 -/

section Lemma7

/-- Parameter Lipschitz constant for `constParamSol` on `[0, T] × closedParamBox M`. -/
noncomputable def constSolParamLipConst (T M : ℝ) (X₀ : EuclideanSpace ℝ (Fin 6)) : ℝ≥0 :=
  (clampedFieldLipConst M (trajectoryBound T M X₀) * (max T 0).toNNReal) *
    (Real.exp (clampedFieldLipConst M (trajectoryBound T M X₀) * max T 0)).toNNReal

/-- Parameter Lipschitz constant for `dtConstParamSol` on `[0, T] × closedParamBox M`. -/
noncomputable def dtConstSolParamLipConst (T M : ℝ) (X₀ : EuclideanSpace ℝ (Fin 6)) : ℝ≥0 :=
  clampedFieldLipConst M (trajectoryBound T M X₀) * (constSolParamLipConst T M X₀ + 1)

/-- Time Lipschitz constant for `dtConstParamSol` on `[0, T] × closedParamBox M`. -/
noncomputable def dtConstSolTimeLipConst (T M : ℝ) (X₀ : EuclideanSpace ℝ (Fin 6)) : ℝ≥0 :=
  clampedFieldLipConst M (trajectoryBound T M X₀) * constFieldBound T M X₀

/-- Time Lipschitz bound `dist (constParamSol X₀ A t) (constParamSol X₀ A s) ≤ BF * dist t s`
on `[0, T]` uniformly for $A \in \overline{\mathcal{A}}$. -/
theorem dist_constParamSol_time_le {M T : ℝ} (hM : 1 < M) (hT : 0 ≤ T)
    {A : EuclideanSpace ℝ (Fin 15)} (hA : A ∈ closedParamBox M)
    (X₀ : EuclideanSpace ℝ (Fin 6)) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    dist (constParamSol X₀ A t) (constParamSol X₀ A s) ≤
      (constFieldBound T M X₀ : ℝ) * dist t s := by
  have haux : ∀ {p q : ℝ}, p ∈ Icc 0 T → q ∈ Icc 0 T → p ≤ q →
      dist (constParamSol X₀ A q) (constParamSol X₀ A p) ≤
        (constFieldBound T M X₀ : ℝ) * dist q p := fun {p q} hp hq hpq ↦ by
    have hsol := (isPosPartSolutionGlobal_constParamSol hM hA X₀).on hT
    have hP := hasBounds_ofConst_of_mem_closedParamBox hM hA
    have hp_eq := hsol.eq_add_intervalIntegral hP hp
    have hq_eq := hsol.eq_add_intervalIntegral hP hq
    have hint := hsol.integrableOn_comp hP
    have hp_int : IntervalIntegrable (fun τ ↦ mucilageFieldPosPart (MucilageParameters.ofConst A) τ
        (constParamSol X₀ A τ)) volume 0 p :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hp.1).mpr
        (hint.mono_set (Icc_subset_Icc_right hp.2))
    have hq_int : IntervalIntegrable (fun τ ↦ mucilageFieldPosPart (MucilageParameters.ofConst A) τ
        (constParamSol X₀ A τ)) volume p q :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).mpr
        (hint.mono_set (Icc_subset_Icc hp.1 hq.2))
    rw [dist_eq_norm, hq_eq, hp_eq, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_add_adjacent_intervals hp_int hq_int, add_sub_cancel_left]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (constFieldBound T M X₀ : ℝ)) fun τ hτ ↦ ?_).trans_eq ?_
    · rw [uIoc_of_le hpq] at hτ
      have hτI : τ ∈ Icc 0 T := ⟨hp.1.trans hτ.1.le, hτ.2.trans hq.2⟩
      simpa only [dtConstParamSol_def, mucilageFieldPosPart_ofConst_time_indep] using
        norm_dtConstParamSol_le hM hT hA X₀ hτI
    · rw [Real.dist_eq]
  rcases le_total s t with hst | hts
  · exact haux hs ht hst
  · rw [dist_comm, dist_comm t s]; exact haux ht hs hts

/-- Parameter Lipschitz bound `dist (constParamSol X₀ A t) (constParamSol X₀ B t) ≤ LA * dist A B`
for $t \in [0, T]$ and $A, B \in \overline{\mathcal{A}}$. -/
theorem dist_constParamSol_param_le {M T : ℝ} (hM : 1 < M) (hT : 0 ≤ T)
    {A B : EuclideanSpace ℝ (Fin 15)} (hA : A ∈ closedParamBox M) (hB : B ∈ closedParamBox M)
    (X₀ : EuclideanSpace ℝ (Fin 6)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (constParamSol X₀ A t) (constParamSol X₀ B t) ≤
      (constSolParamLipConst T M X₀ : ℝ) * dist A B := by
  set K := trajectoryBound T M X₀
  set L := clampedFieldLipConst M K
  have hK : 0 ≤ K := (trajectoryBound_pos T M X₀).le
  have hA_sol := (isPosPartSolutionGlobal_constParamSol hM hA X₀).on hT
  have hB_sol := (isPosPartSolutionGlobal_constParamSol hM hB X₀).on hT
  let v₁ : ℝ → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) :=
    fun _ Y ↦ clampedConstField M K (WithLp.toLp 2 (Y, A))
  let v₂ : ℝ → EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6) :=
    fun _ Y ↦ clampedConstField M K (WithLp.toLp 2 (Y, B))
  have hgr := ODE.norm_sol_sub_le_of_perturbed (v₁ := v₁) (v₂ := v₂) (s := fun _ ↦ univ)
    (L := (L : ℝ)) (δ := (L : ℝ) * ‖A - B‖) hA_sol.continuousOn
    (fun r hr ↦ (hasDerivAt_constParamSol hM hA X₀ hT hr).congr_deriv
      (dtConstParamSol_eq_clampedConstField hM hA X₀ (Ioo_subset_Icc_self hr)))
    (fun _ _ ↦ trivial) hB_sol.continuousOn
    (fun r hr ↦ (hasDerivAt_constParamSol hM hB X₀ hT hr).congr_deriv
      (dtConstParamSol_eq_clampedConstField hM hB X₀ (Ioo_subset_Icc_self hr)))
    (fun _ _ ↦ trivial)
    (fun _ _ u _ w _ ↦ by
      have hlip := (lipschitzWith_clampedConstField hM hK).norm_sub_le
        (WithLp.toLp 2 (u, A)) (WithLp.toLp 2 (w, A))
      have hsub : WithLp.toLp 2 (u, A) - WithLp.toLp 2 (w, A) =
          WithLp.toLp 2 (u - w, (0 : EuclideanSpace ℝ (Fin 15))) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective (Prod.ext rfl (sub_self A))
      have hnorm : ‖WithLp.toLp 2 (u, A) - WithLp.toLp 2 (w, A)‖ = ‖u - w‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hsub, WithLp.prod_norm_sq_eq_of_L2]
        simp
      exact hnorm ▸ hlip)
    (fun r _ ↦ by
      have hlip := (lipschitzWith_clampedConstField hM hK).norm_sub_le
        (WithLp.toLp 2 (constParamSol X₀ B r, A)) (WithLp.toLp 2 (constParamSol X₀ B r, B))
      have hsub : WithLp.toLp 2 (constParamSol X₀ B r, A) -
            WithLp.toLp 2 (constParamSol X₀ B r, B) =
          WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 6)), A - B) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective (Prod.ext (sub_self _) rfl)
      have hnorm : ‖WithLp.toLp 2 (constParamSol X₀ B r, A) -
          WithLp.toLp 2 (constParamSol X₀ B r, B)‖ = ‖A - B‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hsub, WithLp.prod_norm_sq_eq_of_L2]
        simp
      exact hnorm ▸ hlip) t ht
  simp only [constParamSol_zero, sub_self, norm_zero, sub_zero] at hgr
  have hgr_le : gronwallBound 0 (L : ℝ) ((L : ℝ) * ‖A - B‖) t ≤
      ((L : ℝ) * ‖A - B‖) * t * Real.exp ((L : ℝ) * t) :=
    TauCeti.gronwallBound_zero_le_mul_exp (NNReal.coe_nonneg L)
      (mul_nonneg (NNReal.coe_nonneg L) (norm_nonneg _))
  have hexp_le : Real.exp ((L : ℝ) * t) ≤ Real.exp ((L : ℝ) * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (NNReal.coe_nonneg L))
  have hfin : ((L : ℝ) * ‖A - B‖) * t * Real.exp ((L : ℝ) * t) ≤
      ((L : ℝ) * T * Real.exp ((L : ℝ) * T)) * ‖A - B‖ := by
    have h1 : ((L : ℝ) * ‖A - B‖) * t * Real.exp ((L : ℝ) * t) ≤
        ((L : ℝ) * ‖A - B‖) * T * Real.exp ((L : ℝ) * T) := by
      gcongr; exact ht.2
    exact h1.trans_eq (by ring)
  rw [dist_eq_norm, dist_eq_norm]
  refine (hgr.trans (hgr_le.trans hfin)).trans_eq ?_
  simp only [constSolParamLipConst, K, L, max_eq_left hT, NNReal.coe_mul,
    Real.coe_toNNReal T hT, Real.coe_toNNReal _ (Real.exp_pos _).le]

/-- Combined parameter Lipschitz lemma `LipschitzOnWith` for `A ↦ constParamSol X₀ A t` on
`closedParamBox M`. -/
theorem lipschitzOnWith_constParamSol_param {M T t : ℝ} (hM : 1 < M) (hT : 0 ≤ T)
    (X₀ : EuclideanSpace ℝ (Fin 6)) (ht : t ∈ Icc 0 T) :
    LipschitzOnWith (constSolParamLipConst T M X₀)
      (fun A ↦ constParamSol X₀ A t) (closedParamBox M) :=
  LipschitzOnWith.of_dist_le_mul fun _ hA _ hB ↦ dist_constParamSol_param_le hM hT hA hB X₀ ht

/-- Parameter Lipschitz bound for `dtConstParamSol X₀ t` on `closedParamBox M`. -/
theorem dist_dtConstParamSol_param_le {M T : ℝ} (hM : 1 < M) (hT : 0 ≤ T)
    {A B : EuclideanSpace ℝ (Fin 15)} (hA : A ∈ closedParamBox M) (hB : B ∈ closedParamBox M)
    (X₀ : EuclideanSpace ℝ (Fin 6)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    dist (dtConstParamSol X₀ t A) (dtConstParamSol X₀ t B) ≤
      (dtConstSolParamLipConst T M X₀ : ℝ) * dist A B := by
  set K := trajectoryBound T M X₀
  set L := clampedFieldLipConst M K
  have hK : 0 ≤ K := (trajectoryBound_pos T M X₀).le
  rw [dtConstParamSol_eq_clampedConstField hM hA X₀ ht,
    dtConstParamSol_eq_clampedConstField hM hB X₀ ht, dist_eq_norm]
  have hlip := (lipschitzWith_clampedConstField hM hK).norm_sub_le
    (WithLp.toLp 2 (constParamSol X₀ A t, A)) (WithLp.toLp 2 (constParamSol X₀ B t, B))
  have hsub : WithLp.toLp 2 (constParamSol X₀ A t, A) -
        WithLp.toLp 2 (constParamSol X₀ B t, B) =
      WithLp.toLp 2 (constParamSol X₀ A t - constParamSol X₀ B t, A - B) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective (Prod.ext rfl rfl)
  have hZ : ‖WithLp.toLp 2 (constParamSol X₀ A t, A) -
      WithLp.toLp 2 (constParamSol X₀ B t, B)‖ ≤
      ‖constParamSol X₀ A t - constParamSol X₀ B t‖ + ‖A - B‖ := by
    rw [hsub]; exact norm_withLp_pair_le _ _
  have hX := dist_constParamSol_param_le hM hT hA hB X₀ ht
  rw [dist_eq_norm, dist_eq_norm] at hX
  rw [dist_eq_norm, dtConstSolParamLipConst, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one]
  calc ‖clampedConstField M K (WithLp.toLp 2 (constParamSol X₀ A t, A)) -
          clampedConstField M K (WithLp.toLp 2 (constParamSol X₀ B t, B))‖
      ≤ (L : ℝ) * ‖WithLp.toLp 2 (constParamSol X₀ A t, A) -
          WithLp.toLp 2 (constParamSol X₀ B t, B)‖ := hlip
    _ ≤ (L : ℝ) * (‖constParamSol X₀ A t - constParamSol X₀ B t‖ + ‖A - B‖) := by gcongr
    _ ≤ (L : ℝ) * ((constSolParamLipConst T M X₀ : ℝ) * ‖A - B‖ + ‖A - B‖) := by gcongr
    _ = (L : ℝ) * ((constSolParamLipConst T M X₀ : ℝ) + 1) * ‖A - B‖ := by ring

/-- Time Lipschitz bound for `dtConstParamSol X₀ · A` on `[0, T]` uniformly in
$A \in \overline{\mathcal{A}}$. -/
theorem dist_dtConstParamSol_time_le {M T : ℝ} (hM : 1 < M) (hT : 0 ≤ T)
    {A : EuclideanSpace ℝ (Fin 15)} (hA : A ∈ closedParamBox M)
    (X₀ : EuclideanSpace ℝ (Fin 6)) {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    dist (dtConstParamSol X₀ t A) (dtConstParamSol X₀ s A) ≤
      (dtConstSolTimeLipConst T M X₀ : ℝ) * dist t s := by
  set K := trajectoryBound T M X₀
  set L := clampedFieldLipConst M K
  have hK : 0 ≤ K := (trajectoryBound_pos T M X₀).le
  rw [dtConstParamSol_eq_clampedConstField hM hA X₀ ht,
    dtConstParamSol_eq_clampedConstField hM hA X₀ hs, dist_eq_norm]
  have hlip := (lipschitzWith_clampedConstField hM hK).norm_sub_le
    (WithLp.toLp 2 (constParamSol X₀ A t, A)) (WithLp.toLp 2 (constParamSol X₀ A s, A))
  have hsub : WithLp.toLp 2 (constParamSol X₀ A t, A) -
        WithLp.toLp 2 (constParamSol X₀ A s, A) =
      WithLp.toLp 2 (constParamSol X₀ A t - constParamSol X₀ A s,
        (0 : EuclideanSpace ℝ (Fin 15))) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective (Prod.ext rfl (sub_self A))
  have hZ : ‖WithLp.toLp 2 (constParamSol X₀ A t, A) -
      WithLp.toLp 2 (constParamSol X₀ A s, A)‖ =
      dist (constParamSol X₀ A t) (constParamSol X₀ A s) := by
    rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hsub,
      WithLp.prod_norm_sq_eq_of_L2]
    simp
  rw [hZ] at hlip
  rw [dtConstSolTimeLipConst, NNReal.coe_mul]
  exact hlip.trans ((mul_le_mul_of_nonneg_left
    (dist_constParamSol_time_le hM hT hA X₀ hs ht) (NNReal.coe_nonneg _)).trans_eq (by ring))

/-- Joint space-time Lipschitz regularity of `(t, A) ↦ constParamSol X₀ A t` on
`Sobolev.timeSpaceCyl 0 T (paramBox M)` (Lemma 7). -/
theorem lipschitzOnWith_constParamSol_timeSpaceCyl {M T : ℝ} (hM : 1 < M) (hT : 0 ≤ T)
    (X₀ : EuclideanSpace ℝ (Fin 6)) :
    LipschitzOnWith (constFieldBound T M X₀ + constSolParamLipConst T M X₀)
      (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 15)) ↦
        constParamSol X₀ (WithLp.ofLp p).2 (WithLp.ofLp p).1)
      (Sobolev.timeSpaceCyl 0 T (paramBox M)) :=
  Sobolev.lipschitzOnWith_timeSpaceCyl (paramBox_subset_closedParamBox M)
    fun _t ht s hs A hA _B hB ↦
      (dist_triangle _ (constParamSol X₀ A s) _).trans (add_le_add
        (dist_constParamSol_time_le hM hT hA X₀ hs ht)
        (dist_constParamSol_param_le hM hT hA hB X₀ hs))

/-- Joint space-time Lipschitz regularity of `(t, A) ↦ dtConstParamSol X₀ t A` on
`Sobolev.timeSpaceCyl 0 T (paramBox M)` (Lemma 7). -/
theorem lipschitzOnWith_dtConstParamSol_timeSpaceCyl {M T : ℝ} (hM : 1 < M) (hT : 0 ≤ T)
    (X₀ : EuclideanSpace ℝ (Fin 6)) :
    LipschitzOnWith (dtConstSolTimeLipConst T M X₀ + dtConstSolParamLipConst T M X₀)
      (fun p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 15)) ↦
        dtConstParamSol X₀ (WithLp.ofLp p).1 (WithLp.ofLp p).2)
      (Sobolev.timeSpaceCyl 0 T (paramBox M)) :=
  Sobolev.lipschitzOnWith_timeSpaceCyl (paramBox_subset_closedParamBox M)
    fun _t ht s hs A hA _B hB ↦
      (dist_triangle _ (dtConstParamSol X₀ s A) _).trans (add_le_add
        (dist_dtConstParamSol_time_le hM hT hA X₀ hs ht)
        (dist_dtConstParamSol_param_le hM hT hA hB X₀ hs))

/-- Canonical `W^{1,∞}((0, T) × \mathcal{A})` space-time Sobolev element for coordinate `k` of
`constParamSol`. -/
noncomputable def constParamSolW1inf (X₀ : EuclideanSpace ℝ (Fin 6)) {M T : ℝ} (hM : 1 < M)
    (hT : 0 ≤ T) (k : Fin 6) :
    W1p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 15))))
      (Sobolev.timeSpaceCyl 0 T (paramBox M)) ⊤ :=
  TauCeti.W1p.ofLipschitzOnWith
    (Sobolev.isBounded_timeSpaceCyl 0 T (isBounded_paramBox M))
    ((lipschitzOnWith_constParamSol_timeSpaceCyl hM hT X₀).euclidean_coord k)

/-- Canonical `W^{1,∞}((0, T) × \mathcal{A})` space-time Sobolev element for coordinate `k` of
$\partial_t X$. -/
noncomputable def dtConstParamSolW1inf (X₀ : EuclideanSpace ℝ (Fin 6)) {M T : ℝ} (hM : 1 < M)
    (hT : 0 ≤ T) (k : Fin 6) :
    W1p (volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 15))))
      (Sobolev.timeSpaceCyl 0 T (paramBox M)) ⊤ :=
  TauCeti.W1p.ofLipschitzOnWith
    (Sobolev.isBounded_timeSpaceCyl 0 T (isBounded_paramBox M))
    ((lipschitzOnWith_dtConstParamSol_timeSpaceCyl hM hT X₀).euclidean_coord k)

/-- Almost-everywhere identification of `W1p.value (constParamSolW1inf ...)` on
`(0, T) × \mathcal{A}`. -/
theorem value_constParamSolW1inf_ae (X₀ : EuclideanSpace ℝ (Fin 6)) {M T : ℝ} (hM : 1 < M)
    (hT : 0 ≤ T) (k : Fin 6) :
    W1p.value (constParamSolW1inf X₀ hM hT k)
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 15)))).restrict
        (Sobolev.timeSpaceCyl 0 T (paramBox M))]
      fun p ↦ constParamSol X₀ (WithLp.ofLp p).2 (WithLp.ofLp p).1 k :=
  W1p.value_ofLipschitzOnWith_ae _ _

/-- Almost-everywhere identification of `W1p.value (dtConstParamSolW1inf ...)` on
`(0, T) × \mathcal{A}`. -/
theorem value_dtConstParamSolW1inf_ae (X₀ : EuclideanSpace ℝ (Fin 6)) {M T : ℝ} (hM : 1 < M)
    (hT : 0 ≤ T) (k : Fin 6) :
    W1p.value (dtConstParamSolW1inf X₀ hM hT k)
      =ᵐ[(volume : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 15)))).restrict
        (Sobolev.timeSpaceCyl 0 T (paramBox M))]
      fun p ↦ dtConstParamSol X₀ (WithLp.ofLp p).1 (WithLp.ofLp p).2 k :=
  W1p.value_ofLipschitzOnWith_ae _ _

/-- $C^1([0, T], \mathbb{R}^6)$ regularity of $t \mapsto X(t, A)$ for $A \in \overline{\mathcal{A}}$
and $0 < T$. -/
theorem contDiffOn_constParamSol {M T : ℝ} (hM : 1 < M) {A : EuclideanSpace ℝ (Fin 15)}
    (hA : A ∈ closedParamBox M) (X₀ : EuclideanSpace ℝ (Fin 6)) (hT : 0 < T) :
    ContDiffOn ℝ 1 (constParamSol X₀ A) (Icc 0 T) := by
  rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from (zero_add 1).symm,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (uniqueDiffOn_Icc hT)]
  refine ⟨by simp, fun t ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (dtConstParamSol X₀ t A),
    ?_, fun t ht ↦ (hasDerivWithinAt_constParamSol hM hA X₀ hT.le ht).hasFDerivWithinAt⟩
  rw [contDiffOn_zero]
  have hdt_lip : LipschitzOnWith (dtConstSolTimeLipConst T M X₀)
      (fun t ↦ dtConstParamSol X₀ t A) (Icc 0 T) :=
    LipschitzOnWith.of_dist_le_mul fun _ ht _ hs ↦
      dist_dtConstParamSol_time_le hM hT.le hA X₀ hs ht
  exact (ContinuousLinearMap.smulRightL ℝ ℝ (EuclideanSpace ℝ (Fin 6))
    (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn hdt_lip.continuousOn

/-- Canonical map `A ↦ X(·, clampParamVec M A) ∈ ContDiff.ContDiffIccMap 1 0 T ℝ⁶`. -/
noncomputable def constParamSolC1 (X₀ : EuclideanSpace ℝ (Fin 6)) {M T : ℝ} (hM : 1 < M)
    (hT : 0 < T) (A : EuclideanSpace ℝ (Fin 15)) :
    ContDiff.ContDiffIccMap 1 0 T (EuclideanSpace ℝ (Fin 6)) :=
  ContDiff.ContDiffIccMap.ofContDiffOn (constParamSol X₀ (clampParamVec M A))
    (contDiffOn_constParamSol hM (clampParamVec_mem_closedParamBox hM A) X₀ hT)

@[simp] theorem constParamSolC1_apply (X₀ : EuclideanSpace ℝ (Fin 6)) {M T : ℝ} (hM : 1 < M)
    (hT : 0 < T) {A : EuclideanSpace ℝ (Fin 15)} (hA : A ∈ closedParamBox M) (t : Icc 0 T) :
    constParamSolC1 X₀ hM hT A t = constParamSol X₀ A t := by
  simp only [constParamSolC1, ContDiff.ContDiffIccMap.ofContDiffOn_apply,
    clampParamVec_eq_self hA]

/-- Lipschitz continuity of `A ↦ constParamSolC1 X₀ hM hT A ∈ C¹([0, T], ℝ⁶)` on
`closedParamBox M` (Lemma 7). -/
theorem lipschitzOnWith_constParamSolC1 {M T : ℝ} (hM : 1 < M) (hT : 0 < T)
    (X₀ : EuclideanSpace ℝ (Fin 6)) :
    LipschitzOnWith (max (constSolParamLipConst T M X₀) (dtConstSolParamLipConst T M X₀))
      (constParamSolC1 X₀ hM hT) (closedParamBox M) := by
  refine LipschitzOnWith.of_dist_le_mul fun A hA B hB ↦ ?_
  rw [dist_eq_norm, ContDiff.ContDiffIccMap.norm_le_iff (by positivity)]
  intro j; fin_cases j <;> dsimp only
  · rw [Fin.zero_eta, ContDiff.ContDiffIccMap.iteratedDerivMap_zero,
      ContinuousMap.norm_le _ (by positivity)]
    intro t
    simp only [ContDiff.ContDiffIccMap.toContinuousMap_sub, ContinuousMap.sub_apply,
      ContDiff.ContDiffIccMap.coe_toContinuousMap, constParamSolC1_apply X₀ hM hT hA,
      constParamSolC1_apply X₀ hM hT hB, ← dist_eq_norm]
    exact (dist_constParamSol_param_le hM hT.le hA hB X₀ t.2).trans
      (mul_le_mul_of_nonneg_right (mod_cast le_max_left _ _) dist_nonneg)
  · rw [Fin.mk_one, ContinuousMap.norm_le _ (by positivity)]
    intro t
    have heq : ContDiff.ContDiffIccMap.iteratedDerivMap 1
        (constParamSolC1 X₀ hM hT A - constParamSolC1 X₀ hM hT B) t =
        iteratedDerivWithin 1 (fun s ↦ constParamSol X₀ A s - constParamSol X₀ B s)
          (Icc 0 T) t :=
      ContDiff.ContDiffIccMap.iteratedDerivMap_apply_eq_iteratedDerivWithin 1 _
        (fun y ↦ by simp [constParamSolC1_apply X₀ hM hT hA, constParamSolC1_apply X₀ hM hT hB])
        t
    have hd : HasDerivWithinAt (fun s ↦ constParamSol X₀ A s - constParamSol X₀ B s)
        (dtConstParamSol X₀ t A - dtConstParamSol X₀ t B) (Icc 0 T) t :=
      (hasDerivWithinAt_constParamSol hM hA X₀ hT.le t.2).sub
        (hasDerivWithinAt_constParamSol hM hB X₀ hT.le t.2)
    rw [heq, iteratedDerivWithin_one, hd.derivWithin (uniqueDiffOn_Icc hT t t.2), ← dist_eq_norm]
    exact (dist_dtConstParamSol_param_le hM hT.le hA hB X₀ t.2).trans
      (mul_le_mul_of_nonneg_right (mod_cast le_max_right _ _) dist_nonneg)

end Lemma7

/-! ## 4. Time-Regularity in Banach & Sobolev Spaces (Lemma 8) -/

section Lemma8

/-- Compactness typeclass instance for `closedParamBox M` derived from
`isCompact_closedParamBox`. -/
scoped instance instCompactSpaceClosedParamBox (M : ℝ) : CompactSpace (closedParamBox M) :=
  isCompact_iff_compactSpace.mp (isCompact_closedParamBox M)

/-- Parameter slice $A \in \overline{\mathcal{A}} \mapsto X(t, A)$ in
$C(\overline{\mathcal{A}}, \mathbb{R}^6)$. -/
noncomputable def constParamSliceC0 (X₀ : EuclideanSpace ℝ (Fin 6)) {M : ℝ} (hM : 1 < M)
    (t : ℝ) : C(closedParamBox M, EuclideanSpace ℝ (Fin 6)) where
  toFun A := constParamSol X₀ A.1 t
  continuous_toFun := by
    have heq : (fun A : closedParamBox M ↦ constParamSol X₀ A.1 t) =
        fun A : closedParamBox M ↦ constParamSol X₀ A.1 (max t 0) := by
      ext A; rcases le_or_gt t 0 with ht | ht
      · rw [max_eq_right ht, constParamSol_of_nonpos _ _ ht, constParamSol_zero]
      · rw [max_eq_left ht.le]
    rw [heq]
    exact ((lipschitzOnWith_constParamSol_param hM (le_max_right t 0) X₀
      (right_mem_Icc.mpr (le_max_right t 0))).continuousOn.comp_continuous
      continuous_subtype_val fun A ↦ A.2)

@[simp] theorem constParamSliceC0_apply (X₀ : EuclideanSpace ℝ (Fin 6)) {M : ℝ} (hM : 1 < M)
    (t : ℝ) (A : closedParamBox M) :
    constParamSliceC0 X₀ hM t A = constParamSol X₀ A.1 t := by rfl

/-- Time-derivative slice $A \in \overline{\mathcal{A}} \mapsto \partial_t X(t, A)$ in
$C(\overline{\mathcal{A}}, \mathbb{R}^6)$. -/
noncomputable def dtConstParamSliceC0 (X₀ : EuclideanSpace ℝ (Fin 6)) {M : ℝ} (hM : 1 < M)
    (t : ℝ) : C(closedParamBox M, EuclideanSpace ℝ (Fin 6)) where
  toFun A := dtConstParamSol X₀ t A.1
  continuous_toFun := by
    have hlip : LipschitzOnWith (dtConstSolParamLipConst (max t 0) M X₀)
        (fun A ↦ dtConstParamSol X₀ t A) (closedParamBox M) := by
      rcases le_or_gt t 0 with ht | ht
      · refine LipschitzOnWith.of_dist_le_mul fun A hA B hB ↦ ?_
        have hdt : ∀ C, dtConstParamSol X₀ t C = dtConstParamSol X₀ 0 C := fun C ↦ by
          simp only [dtConstParamSol_def, constParamSol_of_nonpos _ _ ht, constParamSol_zero]
        rw [hdt A, hdt B]
        exact dist_dtConstParamSol_param_le hM (le_max_right t 0) hA hB X₀
          (left_mem_Icc.mpr (le_max_right t 0))
      · exact LipschitzOnWith.of_dist_le_mul fun A hA B hB ↦
          dist_dtConstParamSol_param_le hM (le_max_right t 0) hA hB X₀
            ⟨ht.le, le_max_left t 0⟩
    exact hlip.continuousOn.comp_continuous continuous_subtype_val fun A ↦ A.2

@[simp] theorem dtConstParamSliceC0_apply (X₀ : EuclideanSpace ℝ (Fin 6)) {M : ℝ} (hM : 1 < M)
    (t : ℝ) (A : closedParamBox M) :
    dtConstParamSliceC0 X₀ hM t A = dtConstParamSol X₀ t A.1 := by rfl

/-- Banach-space $C^1([0, T], C(\overline{\mathcal{A}}, \mathbb{R}^6))$ regularity of
`constParamSliceC0` with derivative `dtConstParamSliceC0` (Lemma 8). -/
theorem contDiffOn_constParamSliceC0 {M T : ℝ} (hM : 1 < M) (hT : 0 < T)
    (X₀ : EuclideanSpace ℝ (Fin 6)) :
    ContDiffOn ℝ 1 (constParamSliceC0 X₀ hM) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, HasDerivWithinAt (constParamSliceC0 X₀ hM)
        (dtConstParamSliceC0 X₀ hM t) (Icc 0 T) t := by
  have hderiv : ∀ t ∈ Icc 0 T, ∀ A : closedParamBox M,
      HasDerivWithinAt (fun s ↦ constParamSliceC0 X₀ hM s A) (dtConstParamSliceC0 X₀ hM t A)
        (Icc 0 T) t :=
    fun t ht A ↦ hasDerivWithinAt_constParamSol hM A.2 X₀ hT.le ht
  have hv_lip : ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, ∀ A : closedParamBox M,
      dist (dtConstParamSliceC0 X₀ hM t₁ A) (dtConstParamSliceC0 X₀ hM t₂ A) ≤
        (dtConstSolTimeLipConst T M X₀ : ℝ) * dist t₁ t₂ :=
    fun t₁ ht₁ t₂ ht₂ A ↦ dist_dtConstParamSol_time_le hM hT.le A.2 X₀ ht₂ ht₁
  exact ⟨Sobolev.contDiffOn_one_continuousMap_of_pointwise hT hderiv hv_lip,
    fun t ht ↦ Sobolev.hasDerivWithinAt_continuousMap_of_pointwise hderiv hv_lip ht⟩

/-- Parameter-slice curve $t \mapsto X(t, \cdot) \in (W^{1, \infty}(\mathcal{A}))^6$ clamped to
`[0, T]`. -/
noncomputable def constParamSliceW1inf (X₀ : EuclideanSpace ℝ (Fin 6)) {M T : ℝ} (hM : 1 < M)
    (hT : 0 ≤ T) (t : ℝ) (k : Fin 6) :
    W1p (volume : Measure (EuclideanSpace ℝ (Fin 15))) (paramBox M) ⊤ :=
  TauCeti.W1p.ofLipschitzOnWith (isBounded_paramBox M)
    (((lipschitzOnWith_constParamSol_param hM hT X₀ (projIcc 0 T hT t).2).mono
      (paramBox_subset_closedParamBox M)).euclidean_coord k)

theorem constParamSliceW1inf_def (X₀ : EuclideanSpace ℝ (Fin 6)) {M T : ℝ} (hM : 1 < M)
    (hT : 0 ≤ T) (t : ℝ) (k : Fin 6) :
    constParamSliceW1inf X₀ hM hT t k = TauCeti.W1p.ofLipschitzOnWith (isBounded_paramBox M)
      (((lipschitzOnWith_constParamSol_param hM hT X₀ (projIcc 0 T hT t).2).mono
        (paramBox_subset_closedParamBox M)).euclidean_coord k) := by rfl

/-- Characterization of `constParamSliceW1inf` for $t \in [0, T]$ without `projIcc`. -/
theorem constParamSliceW1inf_eq_ofLipschitzOnWith {M T : ℝ} (hM : 1 < M) (hT : 0 ≤ T)
    (X₀ : EuclideanSpace ℝ (Fin 6)) {t : ℝ} (ht : t ∈ Icc 0 T) (k : Fin 6) :
    constParamSliceW1inf X₀ hM hT t k = TauCeti.W1p.ofLipschitzOnWith (isBounded_paramBox M)
      (((lipschitzOnWith_constParamSol_param hM hT X₀ ht).mono
        (paramBox_subset_closedParamBox M)).euclidean_coord k) := by
  simp only [constParamSliceW1inf_def, projIcc_of_mem hT ht]

/-- Almost-everywhere evaluation of `W1p.value (constParamSliceW1inf ... t k)` for
$t \in [0, T]$. -/
theorem value_constParamSliceW1inf_ae (X₀ : EuclideanSpace ℝ (Fin 6)) {M T : ℝ} (hM : 1 < M)
    (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) (k : Fin 6) :
    W1p.value (constParamSliceW1inf X₀ hM hT t k)
      =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin 15))).restrict (paramBox M)]
      fun A ↦ constParamSol X₀ A t k := by
  simpa only [constParamSliceW1inf, projIcc_of_mem hT ht] using
    W1p.value_ofLipschitzOnWith_ae (μ := volume) (Ω := paramBox M) (p := ⊤)
      (isBounded_paramBox M)
      (((lipschitzOnWith_constParamSol_param hM hT X₀ (projIcc 0 T hT t).2).mono
        (paramBox_subset_closedParamBox M)).euclidean_coord k)

/-- Lipschitz continuity $t \mapsto X(t, \cdot) \in \mathrm{Lip}([0, T],
W^{1, \infty}(\mathcal{A})^6)$ (Lemma 8). -/
theorem lipschitzOnWith_constParamSliceW1inf {M T : ℝ} (hM : 1 < M) (hT : 0 ≤ T)
    (X₀ : EuclideanSpace ℝ (Fin 6)) :
    LipschitzOnWith (constFieldBound T M X₀ + dtConstSolParamLipConst T M X₀)
      (constParamSliceW1inf X₀ hM hT) (Icc 0 T) := by
  have hcoord (k : Fin 6) :
      LipschitzOnWith (constFieldBound T M X₀ + dtConstSolParamLipConst T M X₀)
        (fun t ↦ constParamSliceW1inf X₀ hM hT t k) (Icc 0 T) := by
    refine Sobolev.lipschitzOnWith_ofLipschitzOnWith_projIcc (μ := volume) (Ω := paramBox M)
      (isBounded_paramBox M) hT
      (u := fun t A ↦ constParamSol X₀ A t k)
      (v := fun t A ↦ dtConstParamSol X₀ t A k)
      (fun t ht ↦ ((lipschitzOnWith_constParamSol_param hM hT X₀ ht).mono
        (paramBox_subset_closedParamBox M)).euclidean_coord k)
      (fun A hA ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp_continuousOn
        (((isPosPartSolutionGlobal_constParamSol hM (paramBox_subset_closedParamBox M hA) X₀).on
          hT).continuousOn))
      (fun t ht A hA ↦
        (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt t
          (hasDerivAt_constParamSol hM (paramBox_subset_closedParamBox M hA) X₀ hT ht))
      (fun t ht A hA ↦
        (PiLp.norm_apply_le (dtConstParamSol X₀ t A) k).trans
          (norm_dtConstParamSol_le hM hT (paramBox_subset_closedParamBox M hA) X₀ ht))
      (fun t ht ↦ (LipschitzOnWith.of_dist_le_mul fun _ hA _ hB ↦
        dist_dtConstParamSol_param_le hM hT (paramBox_subset_closedParamBox M hA)
          (paramBox_subset_closedParamBox M hB) X₀ ht).euclidean_coord k)
  exact LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ by
    rw [dist_pi_le_iff (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)]
    exact fun k ↦ (hcoord k).dist_le_mul t₁ ht₁ t₂ ht₂

end Lemma8

end Papers.arxiv_2301_03476
