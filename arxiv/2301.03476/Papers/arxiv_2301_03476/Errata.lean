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

public import Papers.arxiv_2301_03476.Thresholds
public import Papers.arxiv_2301_03476.WellPosedness

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2301.03476v2`

Genuine-carrier counterexamples demonstrating two statement discrepancies in Charles Pierre and Guy
Vallet, *A mathematical model of marine mucilage, the case of the liga on the Basque coast*
(`arXiv:2301.03476v2`, 2023-01-09, `hal_2023_01.tex`), proved under standard Lean axioms while
respecting all standing assumptions `\eqref{bornes}`–`\eqref{bornes2}`:

1. **Remark (iii) after Lemma 5** (`hal_2023_01.tex:1165–1166`): under time-dependent mortality
   $m_D \in C([0, +\infty), (0, \mathcal{M}))$, the unintegrated formula $D(t) = D(0) e^{-(a+m_D)t}$
   fails for both $m_D(t)$ and $m_D(0)$ evaluations (`counterexample_remark_iii`); the exact law is
   $D(t) = D(0) \exp(-\int_0^t (a + m_D(s))\,\mathrm{d}s)$
   (`diatom_eq_mul_exp_neg_integral_of_limited`).
2. **Lemma 6** (`\label{lem:F-glob-lipschtz}`, `hal_2023_01.tex:1226–1242`):
   - The un-clamped vector field `mucilageField` fails to be globally Lipschitz (or continuous)
     on $[-\mathcal{K}, \mathcal{K}]^6 \times \overline{\mathcal{A}}$ whenever
     $\mathcal{K} > 1 / \mathcal{M}$ due to the Michaelis–Menten denominator pole $K_N + N = 0$
     (`not_lipschitzOnWith_mucilageField_negBox`).
   - Even when restricted to nonnegative states $[0, \mathcal{K}]^6 \times \overline{\mathcal{A}}$
     (or extended via `mucilageFieldPosPart`), neither the trajectory bound $\mathcal{K}$ nor the
     Lipschitz constant $\mathcal{L}$ can depend solely on $(T, \mathcal{M})$ uniformly over
     initial states $X_0 \ge 0$ (`not_lipschitzOnWith_uniform_in_init`).
-/

public section

namespace Papers.arxiv_2301_03476

open Filter Function intervalIntegral MeasureTheory Metric ODE Real Set
open scoped NNReal

/-! ## 1. Counterexample for Remark (iii) with Time-Dependent Mortality -/

section RemarkIII

/-- Parameter set satisfying all standing assumptions `\eqref{bornes}`–`\eqref{bornes2}` with
bound $M = 3$ and strictly positive time-dependent mortality $m_D(t) = 1 + \min(\max(t, 0), 1)$. -/
noncomputable def errataMortalityParams : MucilageParameters where
  a := 1
  QCMin := 1
  QNMin := 2
  α := 1
  Nin := fun _ ↦ 1
  Cin := fun _ ↦ 1
  VNmax := fun _ ↦ 1
  KN := fun _ ↦ 1
  VCmax := fun _ ↦ 1
  KC := fun _ ↦ 1
  μD := fun _ ↦ 1
  μM := fun _ ↦ 1
  θD := fun _ ↦ 1
  θM := fun _ ↦ 1
  mD := fun t ↦ 1 + min (max t 0) 1

theorem errataMortalityParams_def : errataMortalityParams =
    { a := 1, QCMin := 1, QNMin := 2, α := 1,
      Nin := fun _ ↦ 1, Cin := fun _ ↦ 1, VNmax := fun _ ↦ 1, KN := fun _ ↦ 1,
      VCmax := fun _ ↦ 1, KC := fun _ ↦ 1, μD := fun _ ↦ 1, μM := fun _ ↦ 1,
      θD := fun _ ↦ 1, θM := fun _ ↦ 1, mD := fun t ↦ 1 + min (max t 0) 1 } := by rfl

/-- `errataMortalityParams` satisfies `HasBounds 3` with strictly positive mortality
$0 < m_D(t) < 3$. -/
theorem hasBounds_errataMortalityParams :
    errataMortalityParams.HasBounds 3 ∧
      ∀ t ≥ 0, 0 < errataMortalityParams.mD t ∧ errataMortalityParams.mD t < 3 := by
  have h1 : (1 : ℝ) ∈ Ioo (1 / 3) 3 := by constructor <;> norm_num
  have h2 : (2 : ℝ) ∈ Ioo (1 / 3) 3 := by constructor <;> norm_num
  have hmDc : ContinuousOn errataMortalityParams.mD (Ici 0) :=
    (continuous_const.add ((continuous_id.max continuous_const).min continuous_const)).continuousOn
  have hmDb : ∀ t ≥ 0, 0 < errataMortalityParams.mD t ∧ errataMortalityParams.mD t < 3 := by
    intro t ht
    change 0 < 1 + min (max t 0) 1 ∧ 1 + min (max t 0) 1 < 3
    have h0 : 0 ≤ min (max t 0) 1 := le_min (le_max_right t 0) zero_le_one
    have hle : min (max t 0) 1 ≤ 1 := min_le_right _ _
    exact ⟨by linarith, by linarith⟩
  refine ⟨MucilageParameters.HasBounds.of_strictPosMortality (by norm_num) h1 h1 h2 h1
    hmDc hmDb continuousOn_const (fun _ _ ↦ h1) continuousOn_const (fun _ _ ↦ h1)
    continuousOn_const (fun _ _ ↦ h1) continuousOn_const (fun _ _ ↦ h1)
    continuousOn_const (fun _ _ ↦ h1) continuousOn_const (fun _ _ ↦ h1)
    continuousOn_const (fun _ _ ↦ h1) continuousOn_const (fun _ _ ↦ h1)
    continuousOn_const (fun _ _ ↦ h1) continuousOn_const (fun _ _ ↦ h1), hmDb⟩

/-- Nonnegative initial state $X_0 = (1, 1, 0, 1, 1, 0)$ with $Q_N(0) = 0 < Q_{\min}^N = 2$ and
$D(0) = 1 > 0$. -/
noncomputable def errataMortalityInit : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![1, 1, 0, 1, 1, 0]

theorem errataMortalityInit_def :
    errataMortalityInit = WithLp.toLp 2 ![1, 1, 0, 1, 1, 0] := by rfl

/-- Coordinatewise nonnegativity of `errataMortalityInit`. -/
theorem isNonnegState_errataMortalityInit : IsNonnegState errataMortalityInit := by
  rw [isNonnegState_iff]; intro i; fin_cases i <;> simp [errataMortalityInit_def]

/-- Genuine-carrier counterexample to the unintegrated exponential formula in Remark (iii)
(`hal_2023_01.tex:1165–1166`) under standing bounds `\eqref{bornes}`–`\eqref{bornes2}`:
on $(0, 1/2)$ we have $Q_N(s) \le Q_{\min}^N$ everywhere, $D(0) = 1 > 0$, yet at
$t = 1/4 \in (0, 1/2)$ neither $D(0) e^{-(a + m_D(t)) t}$ nor $D(0) e^{-(a + m_D(0)) t}$
equals $D(t)$. -/
theorem counterexample_remark_iii :
    ∃ (P : MucilageParameters) (M : ℝ) (X₀ : EuclideanSpace ℝ (Fin 6))
      (X : ℝ → EuclideanSpace ℝ (Fin 6)) (T t : ℝ),
      P.HasBounds M ∧ (∀ s ≥ 0, 0 < P.mD s ∧ P.mD s < M) ∧
        IsNonnegState X₀ ∧ 0 < X 0 idxD ∧ IsMucilageSolutionGlobal P X₀ X ∧ 0 < T ∧
        (∀ s ∈ Ioo 0 T, X s idxQN ≤ P.QNMin) ∧ t ∈ Ioo 0 T ∧
        X t idxD ≠ X 0 idxD * Real.exp (-(P.a + P.mD t) * t) ∧
        X t idxD ≠ X 0 idxD * Real.exp (-(P.a + P.mD 0) * t) := by
  obtain ⟨hP, hmDb⟩ := hasBounds_errataMortalityParams
  let X := mucilageSol errataMortalityParams errataMortalityInit
  have hsol : IsMucilageSolutionGlobal errataMortalityParams errataMortalityInit X :=
    isMucilageSolutionGlobal_mucilageSol hP isNonnegState_errataMortalityInit
  have hsol_half : IsMucilageSolutionOn errataMortalityParams errataMortalityInit X (1 / 2) :=
    hsol.on (by norm_num)
  have hT_bound : (1 / 2 : ℝ) ≤ (errataMortalityParams.QNMin - X 0 idxQN) / 3 := by
    rw [hsol_half.init, errataMortalityParams_def, errataMortalityInit_def]
    simp [idxQN_def]; norm_num
  have hQN_lim : ∀ s ∈ Ioo (0 : ℝ) (1 / 2), X s idxQN ≤ errataMortalityParams.QNMin :=
    fun s hs ↦ quotaN_le_QNMin_of_short_horizon hP hsol_half hT_bound (Ioo_subset_Icc_self hs)
  have hD_form := diatom_eq_mul_exp_neg_integral_of_limited hP hsol_half
    (fun s hs ↦ Or.inl (hQN_lim s hs)) (t := (1 / 4 : ℝ)) ⟨by norm_num, by norm_num⟩
  have hint_eq : ∫ s in (0 : ℝ)..(1 / 4 : ℝ),
      (errataMortalityParams.a + errataMortalityParams.mD s) = 17 / 32 := by
    have hcongr : ∀ s ∈ uIcc (0 : ℝ) (1 / 4 : ℝ),
        errataMortalityParams.a + errataMortalityParams.mD s = 2 + s := fun s hs ↦ by
      rw [uIcc_of_le (by norm_num)] at hs
      rw [errataMortalityParams_def]
      dsimp only
      rw [max_eq_left hs.1, min_eq_left (by linarith [hs.2])]
      ring
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add intervalIntegrable_const intervalIntegrable_id,
      intervalIntegral.integral_const, smul_eq_mul, integral_id]
    norm_num
  have hX0D : X 0 idxD = 1 := by
    rw [hsol_half.init, errataMortalityInit_def]; simp [idxD_def]
  have hmDt : errataMortalityParams.a + errataMortalityParams.mD (1 / 4) = 9 / 4 := by
    rw [errataMortalityParams_def]; dsimp only
    rw [max_eq_left (by norm_num), min_eq_left (by norm_num)]; norm_num
  have hmD0 : errataMortalityParams.a + errataMortalityParams.mD 0 = 2 := by
    rw [errataMortalityParams_def]; dsimp only
    rw [max_eq_left le_rfl, min_eq_left (by norm_num)]; norm_num
  refine ⟨errataMortalityParams, 3, errataMortalityInit, X, 1 / 2, 1 / 4,
    hP, hmDb, isNonnegState_errataMortalityInit, by rw [hX0D]; norm_num, hsol, by norm_num,
    hQN_lim, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [hD_form, hX0D, hint_eq, hmDt, one_mul, one_mul]
    exact fun h ↦ by have := Real.exp_injective h; norm_num at this
  · rw [hD_form, hX0D, hint_eq, hmD0, one_mul, one_mul]
    exact fun h ↦ by have := Real.exp_injective h; norm_num at this

end RemarkIII

/-! ## 2. Counterexamples for Lemma 6 -/

section Lemma6Errata

private noncomputable def constParamVecExcept (c : ℝ) (k : Fin 15) (v : ℝ) :
    EuclideanSpace ℝ (Fin 15) :=
  WithLp.toLp 2 (fun j ↦ if j = k then v else c)

private lemma mem_paramBox_constParamVecExcept {M c v : ℝ} (hc : c ∈ Ioo (1 / M) M)
    (hv : v ∈ Ioo (1 / M) M) (k : Fin 15) : constParamVecExcept c k v ∈ paramBox M := by
  rw [mem_paramBox_iff]; intro j; simp only [constParamVecExcept]
  split_ifs <;> [exact hv; exact hc]

private lemma dist_constParamVecExcept_const {c v₁ v₂ : ℝ} (k : Fin 15) :
    dist (constParamVecExcept c k v₁) (constParamVecExcept c k v₂) = |v₁ - v₂| := by
  rw [dist_eq_norm, ← Real.norm_eq_abs, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq]
  have hterm : ∀ j : Fin 15, (constParamVecExcept c k v₁ j - constParamVecExcept c k v₂ j) ^ 2 =
      if j = k then (v₁ - v₂) ^ 2 else 0 := fun j ↦ by
    simp only [constParamVecExcept]
    split_ifs <;> simp
  simp only [PiLp.sub_apply]
  simp [hterm]

private lemma dist_withLp_pair_fst {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (x₁ x₂ : E₁) (y : E₂) :
    dist (WithLp.toLp 2 (x₁, y)) (WithLp.toLp 2 (x₂, y)) = dist x₁ x₂ := by
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hsub : WithLp.toLp 2 (x₁, y) - WithLp.toLp 2 (x₂, y) = WithLp.toLp 2 (x₁ - x₂, (0 : E₂)) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).injective (Prod.ext rfl (sub_self y))
  rw [hsub, WithLp.prod_norm_sq_eq_of_L2]; simp

private lemma dist_withLp_pair_snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (x : E₁) (y₁ y₂ : E₂) :
    dist (WithLp.toLp 2 (x, y₁)) (WithLp.toLp 2 (x, y₂)) = dist y₁ y₂ := by
  rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hsub : WithLp.toLp 2 (x, y₁) - WithLp.toLp 2 (x, y₂) = WithLp.toLp 2 ((0 : E₁), y₁ - y₂) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ E₁ E₂).injective (Prod.ext (sub_self x) rfl)
  rw [hsub, WithLp.prod_norm_sq_eq_of_L2]; simp

/-- Failure of global Lipschitz continuity (and continuity) for the un-clamped vector field
`mucilageField` on $[-\mathcal{K}, \mathcal{K}]^6 \times \overline{\mathcal{A}}$ for any
$M > 1$ and $\mathcal{K} > 1 / M$: approaching the denominator singularity $N = -K_N \in (-K, K)$
with $K_N + N > 0$ drives the difference quotient to $+\infty$. -/
theorem not_lipschitzOnWith_mucilageField_negBox {M K : ℝ} (hM : 1 < M) (hK : 1 / M < K)
    (L : ℝ≥0) : ¬ LipschitzOnWith L
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 15)) ↦
        mucilageField (MucilageParameters.ofConst (WithLp.ofLp z).2) 0 (WithLp.ofLp z).1)
      {z | (WithLp.ofLp z).1 ∈ ODE.boxCube (Fin 6) (-K) K ∧
        (WithLp.ofLp z).2 ∈ closedParamBox M} := by
  intro hLip
  have hM0 : 0 < M := zero_lt_one.trans hM
  have hinv0 : 0 < 1 / M := one_div_pos.mpr hM0
  have hinv_lt_min : 1 / M < min K M := lt_min hK (((div_lt_one hM0).mpr hM).trans hM)
  set k₀ : ℝ := (1 / M + min K M) / 2
  have hk₀_gt : 1 / M < k₀ := by dsimp [k₀]; linarith
  have hk₀_lt_min : k₀ < min K M := by dsimp [k₀]; linarith
  have hk₀_lt_K : k₀ < K := hk₀_lt_min.trans_le (min_le_left _ _)
  have hk₀_lt_M : k₀ < M := hk₀_lt_min.trans_le (min_le_right _ _)
  have hk₀_pos : 0 < k₀ := hinv0.trans hk₀_gt
  have h1_mem : (1 : ℝ) ∈ Ioo (1 / M) M := ⟨(div_lt_one hM0).mpr hM, hM⟩
  let A : EuclideanSpace ℝ (Fin 15) := constParamVecExcept 1 4 k₀
  have hA : A ∈ closedParamBox M :=
    paramBox_subset_closedParamBox M (mem_paramBox_constParamVecExcept h1_mem ⟨hk₀_gt, hk₀_lt_M⟩ 4)
  set D₀ : ℝ := min K 1
  have hD₀_pos : 0 < D₀ := lt_min (hinv0.trans hK) zero_lt_one
  have hD₀_le_K : D₀ ≤ K := min_le_left _ _
  set ε : ℝ := min 1 (min ((K - k₀) / 4) (D₀ * k₀ / (2 * ((L : ℝ) + 1))))
  have hε_pos : 0 < ε := lt_min zero_lt_one (lt_min (by linarith) (by positivity))
  have hε_le_one : ε ≤ 1 := min_le_left _ _
  have hε_le_K : ε ≤ (K - k₀) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_le_L : ε ≤ D₀ * k₀ / (2 * ((L : ℝ) + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  let Y₁ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![-k₀ + ε, 0, 0, 0, D₀, 0]
  let Y₂ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![-k₀ + 2 * ε, 0, 0, 0, D₀, 0]
  have hY₁ : Y₁ ∈ ODE.boxCube (Fin 6) (-K) K := by
    rw [ODE.mem_boxCube_iff]; intro i
    fin_cases i <;> first
      | exact ⟨by change -K ≤ -k₀ + ε; linarith, by change -k₀ + ε ≤ K; linarith⟩
      | exact ⟨by change -K ≤ D₀; linarith, by change D₀ ≤ K; linarith⟩
      | exact ⟨by change -K ≤ (0 : ℝ); linarith, by change (0 : ℝ) ≤ K; linarith⟩
  have hY₂ : Y₂ ∈ ODE.boxCube (Fin 6) (-K) K := by
    rw [ODE.mem_boxCube_iff]; intro i
    fin_cases i <;> first
      | exact ⟨by change -K ≤ -k₀ + 2 * ε; linarith, by change -k₀ + 2 * ε ≤ K; linarith⟩
      | exact ⟨by change -K ≤ D₀; linarith, by change D₀ ≤ K; linarith⟩
      | exact ⟨by change -K ≤ (0 : ℝ); linarith, by change (0 : ℝ) ≤ K; linarith⟩
  have hdist_le := hLip.dist_le_mul (WithLp.toLp 2 (Y₁, A)) ⟨hY₁, hA⟩
    (WithLp.toLp 2 (Y₂, A)) ⟨hY₂, hA⟩
  have hdistZ : dist (WithLp.toLp 2 (Y₁, A)) (WithLp.toLp 2 (Y₂, A)) = ε := by
    rw [dist_withLp_pair_fst, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hε_pos.le,
      EuclideanSpace.real_norm_sq_eq]
    simp only [PiLp.sub_apply]
    have hsum : ∑ i : Fin 6, (Y₁ i - Y₂ i) ^ 2 = ε ^ 2 := by
      rw [Fin.sum_univ_six]; simp [Y₁, Y₂]; ring
    rw [hsum]
  have hcoord0 : |mucilageField (MucilageParameters.ofConst A) 0 Y₁ 0 -
      mucilageField (MucilageParameters.ofConst A) 0 Y₂ 0| = ε + D₀ * k₀ / (2 * ε) := by
    have hA0 : A 0 = 1 := by simp [A, constParamVecExcept]
    have hA1 : A 1 = 1 := by simp [A, constParamVecExcept]
    have hA3 : A 3 = 1 := by simp [A, constParamVecExcept]
    have hA4 : A 4 = k₀ := by simp [A, constParamVecExcept]
    have hdiff : mucilageField (MucilageParameters.ofConst A) 0 Y₁ 0 -
        mucilageField (MucilageParameters.ofConst A) 0 Y₂ 0 = ε + D₀ * k₀ / (2 * ε) := by
      simp only [mucilageField_apply_0, MucilageParameters.ofConst_a,
        MucilageParameters.ofConst_Nin, uptakeN_def, MucilageParameters.ofConst_VNmax,
        MucilageParameters.ofConst_KN, hA0, hA1, hA3, hA4]
      change 1 * (1 - (-k₀ + ε)) - 1 * ((-k₀ + ε) / (k₀ + (-k₀ + ε))) * D₀ -
        (1 * (1 - (-k₀ + 2 * ε)) - 1 * ((-k₀ + 2 * ε) / (k₀ + (-k₀ + 2 * ε))) * D₀) =
        ε + D₀ * k₀ / (2 * ε)
      field_simp [hε_pos.ne']
      ring
    rw [hdiff, abs_of_pos (by positivity)]
  have hcoord_le : |mucilageField (MucilageParameters.ofConst A) 0 Y₁ 0 -
      mucilageField (MucilageParameters.ofConst A) 0 Y₂ 0| ≤ (L : ℝ) * ε := by
    rw [← hdistZ]
    refine le_trans ?_ hdist_le
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (mucilageField (MucilageParameters.ofConst A) 0 Y₁ -
      mucilageField (MucilageParameters.ofConst A) 0 Y₂) 0
  have hbig : (L : ℝ) * ε < ε + D₀ * k₀ / (2 * ε) := by
    have hdiv : ((L : ℝ) + 1) ≤ D₀ * k₀ / (2 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      calc ((L : ℝ) + 1) * (2 * ε) = 2 * ((L : ℝ) + 1) * ε := by ring
        _ ≤ 2 * ((L : ℝ) + 1) * (D₀ * k₀ / (2 * ((L : ℝ) + 1))) := by gcongr
        _ = D₀ * k₀ := by field_simp
    have hLε : (L : ℝ) * ε ≤ (L : ℝ) := mul_le_of_le_one_right (NNReal.coe_nonneg L) hε_le_one
    linarith
  linarith

/-- Non-uniformity of the Lipschitz constant $\mathcal{L}$ in the initial condition $X_0 \ge 0$:
for any $M > 1$ and any proposed Lipschitz constant $L$ independent of $X_0$, there exists an
initial state $X_0 \ge 0$ such that on $[0, \|X_0\|]^6 \times \mathcal{A}$ (even on the nonnegative
region where `mucilageField` and `mucilageFieldPosPart` agree), $F$ fails to be $L$-Lipschitz. -/
theorem not_lipschitzOnWith_uniform_in_init {M : ℝ} (hM : 1 < M) (L : ℝ≥0) :
    ∃ X₀ : EuclideanSpace ℝ (Fin 6), IsNonnegState X₀ ∧ ¬ LipschitzOnWith L
      (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 6) × EuclideanSpace ℝ (Fin 15)) ↦
        mucilageField (MucilageParameters.ofConst (WithLp.ofLp z).2) 0 (WithLp.ofLp z).1)
      {z | (WithLp.ofLp z).1 ∈ ODE.boxCube (Fin 6) 0 ‖X₀‖ ∧
        (WithLp.ofLp z).2 ∈ (paramBox M : Set (EuclideanSpace ℝ (Fin 15)))} := by
  have hM0 : 0 < M := zero_lt_one.trans hM
  have h1_mem : (1 : ℝ) ∈ Ioo (1 / M) M := ⟨(div_lt_one hM0).mpr hM, hM⟩
  set p_hi : ℝ := (1 + M) / 2
  have hp_gt : 1 < p_hi := by dsimp [p_hi]; linarith
  have hp_mem : p_hi ∈ Ioo (1 / M) M := ⟨h1_mem.1.trans hp_gt, by dsimp [p_hi]; linarith⟩
  let A₁ : EuclideanSpace ℝ (Fin 15) := constParamVecExcept 1 3 1
  let A₂ : EuclideanSpace ℝ (Fin 15) := constParamVecExcept 1 3 p_hi
  have hA₁ : A₁ ∈ (paramBox M : Set (EuclideanSpace ℝ (Fin 15))) :=
    mem_paramBox_constParamVecExcept h1_mem h1_mem 3
  have hA₂ : A₂ ∈ (paramBox M : Set (EuclideanSpace ℝ (Fin 15))) :=
    mem_paramBox_constParamVecExcept h1_mem hp_mem 3
  set D₀ : ℝ := 4 * ((L : ℝ) + 1)
  have hD₀_pos : 0 < D₀ := by positivity
  let X₀ : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 ![1, 0, 0, 0, D₀, 0]
  have hX₀_nn : IsNonnegState X₀ := by
    rw [isNonnegState_iff]; intro i; fin_cases i <;> simp [X₀, hD₀_pos.le]
  refine ⟨X₀, hX₀_nn, fun hLip ↦ ?_⟩
  have hX₀_mem : X₀ ∈ ODE.boxCube (Fin 6) 0 ‖X₀‖ := by
    rw [ODE.mem_boxCube_iff]; intro i
    have hi_le : |X₀ i| ≤ ‖X₀‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le X₀ i
    exact ⟨hX₀_nn.coord_nonneg i, (le_abs_self (X₀ i)).trans hi_le⟩
  have hdist_le := hLip.dist_le_mul (WithLp.toLp 2 (X₀, A₁)) ⟨hX₀_mem, hA₁⟩
    (WithLp.toLp 2 (X₀, A₂)) ⟨hX₀_mem, hA₂⟩
  have hdistZ : dist (WithLp.toLp 2 (X₀, A₁)) (WithLp.toLp 2 (X₀, A₂)) = p_hi - 1 := by
    rw [dist_withLp_pair_snd, dist_constParamVecExcept_const, abs_of_neg (sub_neg.mpr hp_gt),
      neg_sub]
  have hcoord0 : |mucilageField (MucilageParameters.ofConst A₁) 0 X₀ 0 -
      mucilageField (MucilageParameters.ofConst A₂) 0 X₀ 0| = ((p_hi - 1) / 2) * D₀ := by
    have hA₁0 : A₁ 0 = 1 := by simp [A₁, constParamVecExcept]
    have hA₁1 : A₁ 1 = 1 := by simp [A₁, constParamVecExcept]
    have hA₁3 : A₁ 3 = 1 := by simp [A₁, constParamVecExcept]
    have hA₁4 : A₁ 4 = 1 := by simp [A₁, constParamVecExcept]
    have hA₂0 : A₂ 0 = 1 := by simp [A₂, constParamVecExcept]
    have hA₂1 : A₂ 1 = 1 := by simp [A₂, constParamVecExcept]
    have hA₂3 : A₂ 3 = p_hi := by simp [A₂, constParamVecExcept]
    have hA₂4 : A₂ 4 = 1 := by simp [A₂, constParamVecExcept]
    have hdiff : mucilageField (MucilageParameters.ofConst A₁) 0 X₀ 0 -
        mucilageField (MucilageParameters.ofConst A₂) 0 X₀ 0 = ((p_hi - 1) / 2) * D₀ := by
      simp only [mucilageField_apply_0, MucilageParameters.ofConst_a,
        MucilageParameters.ofConst_Nin, uptakeN_def, MucilageParameters.ofConst_VNmax,
        MucilageParameters.ofConst_KN, hA₁0, hA₁1, hA₁3, hA₁4, hA₂0, hA₂1, hA₂3, hA₂4]
      change 1 * (1 - 1) - 1 * (1 / (1 + 1)) * D₀ -
        (1 * (1 - 1) - p_hi * (1 / (1 + 1)) * D₀) = ((p_hi - 1) / 2) * D₀
      ring
    rw [hdiff, abs_of_pos (mul_pos (div_pos (sub_pos.mpr hp_gt) zero_lt_two) hD₀_pos)]
  have hcoord_le : |mucilageField (MucilageParameters.ofConst A₁) 0 X₀ 0 -
      mucilageField (MucilageParameters.ofConst A₂) 0 X₀ 0| ≤ (L : ℝ) * (p_hi - 1) := by
    rw [← hdistZ]
    refine le_trans ?_ hdist_le
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (mucilageField (MucilageParameters.ofConst A₁) 0 X₀ -
      mucilageField (MucilageParameters.ofConst A₂) 0 X₀) 0
  have hbig : (L : ℝ) * (p_hi - 1) < ((p_hi - 1) / 2) * D₀ := by
    rw [show ((p_hi - 1) / 2) * D₀ = 2 * ((L : ℝ) + 1) * (p_hi - 1) by dsimp [D₀]; ring]
    have hp_sub : 0 < p_hi - 1 := sub_pos.mpr hp_gt
    nlinarith [NNReal.coe_nonneg L]
  linarith

end Lemma6Errata

end Papers.arxiv_2301_03476
