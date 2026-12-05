module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Caravantes, J. Rafael Sendra, David
   Sevilla, Carlos Villarino, "Sufficient conditions for the surjectivity of radical curve
   parametrizations", arXiv:2303.00368, https://arxiv.org/abs/2303.00368, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.11.004. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00368.GuiltCriterion
public import Papers.arxiv_2303_00368.MainTheorem
public import Papers.arxiv_2303_00368.ProjectiveElimination

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Non-Suspicious Surjectivity Criterion, Optimality Examples, and Sharp Missing-Point Bounds

This module completes the formalization of `main.tex` by proving
Corollary `\label{cor-susp}`, analyzing the guiltiness and surjectivity of the running quadratic
radical examples (L344–350), establishing that none of the hypotheses of the main surjectivity
criterion are necessary (L609–629), and constructing the two-parameter radical curve family
achieving the missing-point bounds with properness (Example `\label{ex:cotas}`, L765–779):

1. **Non-suspicious surjectivity criterion** (`\label{cor-susp}`, L724–726):
   `RadicalParam.isSurjective_of_not_isSuspicious_of_deg_gt` replaces non-guiltiness by
   non-suspiciousness via `RadicalTower.not_isGuilty_of_not_isSuspicious`.
2. **Quadratic radical cancellation vs non-cancellation** (L344–350):
   for `ejEjeParam` (`(0, t - Δ₁)` over `Δ₁² = t² - 1`), `R(t - Δ₁) = 1` so `t - Δ₁` is guilty;
   shifting the radicand to `Δ₁² = t - 1` (`shiftedEjeTower`, `shiftedEjeParam`) gives
   `R(t - Δ₁) = t² - t + 1`, non-suspiciousness, non-guiltiness, trivial indetermination ideals,
   and surjectivity.
3. **Guilty yet surjective** (L609–615):
   `guiltySurjParam` (`x = y = t(√t - √(t + 1))`) has `deg(p₀) = 3/2`, `R(p₀) = t⁴`, so `p₀` is
   guilty (`4 < 6`), yet `G₁(x, t) = x⁴ - (2t² + 4t³)x² + t⁴` is monic of degree `4` in `t`,
   `X(P) = {(x₀, x₁) | x₀ = x₁}`, and `P` is surjective.
4. **Degree condition fails yet surjective** (L617–624):
   the rational parametrization `lemniscateParam` of the Bernoulli lemniscate
   `(x² + y²)² = x² - y²` has `deg(pᵢ) = 3 ≤ 4 = deg(qᵢ)` for both components yet covers the
   entire complex lemniscate and is surjective.
5. **Indetermination hypothesis fails yet surjective** (L626–628):
   `poleCancelParam` (`(t(Δ₀ - 1)/(t - 1), (t² + 1)/(t - 1))` over `Δ₀² = t`) has `(1, 1)` in the
   zero locus of `I₀(P)` so `I₀(P) ≠ ⊤`, yet component `1` satisfies hypothesis (1) and diverges at
   `t = 1`, making `P` surjective.
6. **Sharpness of missing-point bounds and properness** (`\label{ex:cotas}`, L765–778):
   for any `d₁, d₂ > 0`, `cotasParam d₁ d₂ hd₁ hd₂` parametrizes
   `{x₀^{d₁} - x₁^{d₂} + 1 = 0 ∧ x₀^{d₁} ≠ 1}` inside the closure `{x₀^{d₁} - x₁^{d₂} + 1 = 0}`,
   has `projAP = XP`, misses exactly the `d₁ * d₂` points `{x₀^{d₁} = 1 ∧ x₁^{d₂} = 2}` (matching
   both `eProd` and `∏ max(eᵢ, totalDegree gᵢ)`), and is globally injective on valid tower
   specializations (`cotasParam_unique_t_of_evalAt`).

## Main declarations

* `Papers.«arxiv-2303.00368».RadicalParam.isSurjective_of_not_isSuspicious_of_deg_gt`.
* `Papers.«arxiv-2303.00368».ejEje_normRem`, `Papers.«arxiv-2303.00368».ejEje_p_one_isGuilty`,
  `Papers.«arxiv-2303.00368».shiftedEjeTower`, `Papers.«arxiv-2303.00368».shiftedEjeParam`,
  `Papers.«arxiv-2303.00368».shiftedEje_normRem`,
  `Papers.«arxiv-2303.00368».shiftedEje_not_isSuspicious`,
  `Papers.«arxiv-2303.00368».shiftedEje_not_isGuilty`,
  `Papers.«arxiv-2303.00368».shiftedEje_indetIdeal_eq_top`,
  `Papers.«arxiv-2303.00368».shiftedEjeParam_isSurjective`.
* `Papers.«arxiv-2303.00368».guiltySurjTower`, `Papers.«arxiv-2303.00368».guiltySurjParam`,
  `Papers.«arxiv-2303.00368».guiltySurj_towerDeg`, `Papers.«arxiv-2303.00368».guiltySurj_G1_eq`,
  `Papers.«arxiv-2303.00368».guiltySurj_normRem`, `Papers.«arxiv-2303.00368».guiltySurj_isGuilty`,
  `Papers.«arxiv-2303.00368».guiltySurjParam_XP_eq`,
  `Papers.«arxiv-2303.00368».guiltySurjParam_isSurjective`.
* `Papers.«arxiv-2303.00368».lemniscateTower`, `Papers.«arxiv-2303.00368».lemniscateParam`,
  `Papers.«arxiv-2303.00368».lemniscate_deg_le`, `Papers.«arxiv-2303.00368».lemniscateParam_XP_eq`,
  `Papers.«arxiv-2303.00368».lemniscateParam_isSurjective`.
* `Papers.«arxiv-2303.00368».poleCancelTower`, `Papers.«arxiv-2303.00368».poleCancelParam`,
  `Papers.«arxiv-2303.00368».poleCancel_indetIdeal_ne_top`,
  `Papers.«arxiv-2303.00368».poleCancel_hyp1_holds`,
  `Papers.«arxiv-2303.00368».poleCancelParam_isSurjective`.
* `Papers.«arxiv-2303.00368».cotasTower`, `Papers.«arxiv-2303.00368».cotasParam`,
  `Papers.«arxiv-2303.00368».cotasParam_XP_eq`, `Papers.«arxiv-2303.00368».cotasParam_XPBar_eq`,
  `Papers.«arxiv-2303.00368».cotasParam_missingPoints_eq`,
  `Papers.«arxiv-2303.00368».cotasParam_ncard_missingPoints`,
  `Papers.«arxiv-2303.00368».cotasParam_projAP_eq_XP`,
  `Papers.«arxiv-2303.00368».cotasParam_unique_t_of_evalAt`.

## Source correspondence

* Section 3 (`\label{sec-suff}`), Example L344–350: `ejEje_normRem`, `ejEje_p_one_isGuilty`,
  `shiftedEjeTower`, `shiftedEjeParam`, `shiftedEje_normRem`, `shiftedEje_not_isGuilty`,
  `shiftedEjeParam_isSurjective`.
* Section 4 (`\label{sec-hypo}`), Examples L609–628 and Corollary `\label{cor-susp}` (L724–726):
  `RadicalParam.isSurjective_of_not_isSuspicious_of_deg_gt`, `guiltySurjTower`, `guiltySurjParam`,
  `guiltySurj_G1_eq`, `guiltySurjParam_isSurjective`, `lemniscateTower`, `lemniscateParam`,
  `lemniscateParam_isSurjective`, `poleCancelTower`, `poleCancelParam`,
  `poleCancelParam_isSurjective`.
* Section 5 (`\label{sec-miss}`), Example `\label{ex:cotas}` (L765–774) and Remark L776–778:
  `cotasTower`, `cotasParam`, `cotasParam_XP_eq`, `cotasParam_XPBar_eq`,
  `cotasParam_missingPoints_eq`, `cotasParam_ncard_missingPoints`, `cotasParam_projAP_eq_XP`,
  `cotasParam_unique_t_of_evalAt`.
-/

namespace Papers.arxiv_2303_00368

open MvPolynomial RadicalTower RadicalParam

public section

/-! ### 1. Non-suspicious surjectivity criterion (`\label{cor-susp}`, L724–726) -/

namespace RadicalParam

/-- **Corollary (`\label{cor-susp}`)**: if a radical curve parametrization `P` has at least one
component `i` with `P.p i` not suspicious and `deg(P.q i) < deg(P.p i)`, and every indetermination
ideal `P.indetIdeal j = ⟨E, p_j, q_j⟩` equals `⊤`, then `P` is surjective. -/
theorem isSurjective_of_not_isSuspicious_of_deg_gt {m n : ℕ} {T : RadicalTower m}
    (P : RadicalParam T n)
    (h1 : ∃ i : Fin n, ¬ T.IsSuspicious (P.p i) ∧ T.towerDeg (P.q i) < T.towerDeg (P.p i))
    (h2 : ∀ i : Fin n, P.indetIdeal i = ⊤) : P.IsSurjective := by
  obtain ⟨i, hns, hdeg⟩ := h1
  exact P.isSurjective_of_not_isGuilty_of_deg_gt
    ⟨i, T.not_isGuilty_of_not_isSuspicious hns, hdeg⟩ h2

end RadicalParam

/-! ### 2. Quadratic cancellation vs shifted non-guilty radical (L344–350) -/

private lemma rootOfUnity_two : rootOfUnity 2 = -1 := by
  have hsq : (rootOfUnity 2 - 1) * (rootOfUnity 2 + 1) = 0 := by
    calc (rootOfUnity 2 - 1) * (rootOfUnity 2 + 1) = rootOfUnity 2 ^ 2 - 1 := by ring
      _ = 1 - 1 := by rw [rootOfUnity_pow_self (by norm_num)]
      _ = 0 := sub_self 1
  have hne : rootOfUnity 2 - 1 ≠ 0 := sub_ne_zero.mpr <| by
    simpa using rootOfUnity_pow_ne_one_of_not_dvd (by norm_num : 0 < 2) (by decide : ¬ 2 ∣ 1)
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hsq).resolve_left hne)

private lemma conjProd_of_e_eq_two {m : ℕ} (T : RadicalTower m) (k : Fin m)
    (he : T.e k = 2) (f : MvPolynomial (TowerVar m) ℂ) :
    T.conjProd k f = T.conjVar k 1 f * f := by
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [T.conjProd_def, he, hIcc, Finset.prod_pair (by decide), ← he, T.conjVar_e]

private lemma normRem_t_sub_delta0_of_e_eq_two (T : RadicalTower 1) (he : T.e 0 = 2) :
    T.normRem (X (.t : TowerVar 1) - X (.delta 0 : TowerVar 1)) =
      Polynomial.X ^ 2 - toTPoly 1 (T.g 0) := by
  set f : MvPolynomial (TowerVar 1) ℂ := X (.t : TowerVar 1) - X (.delta 0 : TowerVar 1)
  have hconj : T.conjVar 0 1 f = X (.t : TowerVar 1) + X (.delta 0 : TowerVar 1) := by
    simp only [f, map_sub, T.conjVar_X_t, T.conjVar_X_delta_self, pow_one]
    rw [he, rootOfUnity_two, map_neg, map_one]; ring
  have hprod : T.conjProd 0 f = X (.t : TowerVar 1) ^ 2 - X (.delta 0 : TowerVar 1) ^ 2 := by
    rw [conjProd_of_e_eq_two T 0 he f, hconj]; simp only [f]; ring
  have hrem : T.remStep 0 (T.conjProd 0 f) = X (.t : TowerVar 1) ^ 2 - T.g 0 := by
    rw [hprod, T.remStep_eq_iff]
    refine ⟨?_, Ideal.mem_span_singleton.mpr ⟨-1, by rw [T.E_def, he]; ring⟩⟩
    rw [sub_eq_add_neg]
    refine lt_of_le_of_lt (degreeOf_add_le _ _ _) (max_lt ?_ ?_)
    · rw [show (X (.t : TowerVar 1) ^ 2 : MvPolynomial (TowerVar 1) ℂ) =
        liftTPoly 1 (Polynomial.X ^ 2) by simp, degreeOf_delta_liftTPoly]
      exact T.e_pos 0
    · rw [degreeOf_neg, T.g_vars 0 0 le_rfl]; exact T.e_pos 0
  rw [T.normRem_def, T.normRemStage_step (by norm_num : 0 < 1), T.normRemStage_self]
  change toTPoly 1 (T.remStep 0 (T.conjProd 0 f)) = _
  rw [hrem, map_sub, map_pow, toTPoly_X_t]

/-- Continuation of Example `\label{ej:eje2}` (L347): for `P(t, Δ₁) = (0, t - Δ₁)` over
`Δ₁² = t² - 1`, the normalized remainder `R(t - Δ₁)` equals `1`. -/
theorem ejEje_normRem : ejEjeTower.normRem (ejEjeParam.p 1) = 1 := by
  have he : ejEjeTower.e 0 = 2 := rfl
  have hg : ejEjeTower.g 0 = liftTPoly 1 (Polynomial.X ^ 2 - 1) := rfl
  have hp : ejEjeParam.p 1 = X (.t : TowerVar 1) - X (.delta 0 : TowerVar 1) := rfl
  rw [hp, normRem_t_sub_delta0_of_e_eq_two ejEjeTower he, hg, toTPoly_liftTPoly]; ring

/-- Continuation of Example `\label{ej:eje2}` (L349): `t - Δ₁` is guilty over `Δ₁² = t² - 1`
because `deg(R(t - Δ₁)) = deg(1) = 0 < 2 * 1`. -/
theorem ejEje_p_one_isGuilty : ejEjeTower.IsGuilty (ejEjeParam.p 1) := by
  rw [ejEjeTower.isGuilty_def, ejEje_normRem, map_one, ejEjeTower.towerDeg_one]
  have hq : ejEjeTower.towerDeg (ejEjeParam.q 1) = 0 := ejEjeTower.towerDeg_one
  have hp_pos : 0 < ejEjeTower.towerDeg (ejEjeParam.p 1) := by linarith [ejEje_degree_cond]
  exact mul_pos (Nat.cast_pos.mpr ejEjeTower.eProd_pos) hp_pos

/-- Radical tower `E₁ = Δ₀² - (t - 1)` for the shifted parametrization `y = t - √(t - 1)`
(L349–350). -/
@[expose]
noncomputable def shiftedEjeTower : RadicalTower 1 :=
  RadicalTower.ofUnnested (fun _ ↦ 2) (fun _ ↦ by norm_num) (fun _ ↦ Polynomial.X - 1)
    (fun _ h0 ↦ by have := congrArg (Polynomial.eval 0) h0; norm_num at this)

theorem shiftedEjeTower_def :
    shiftedEjeTower =
      RadicalTower.ofUnnested (fun _ ↦ 2) (fun _ ↦ by norm_num) (fun _ ↦ Polynomial.X - 1)
        (fun _ h0 ↦ by have := congrArg (Polynomial.eval 0) h0; norm_num at this) := rfl

@[simp] theorem shiftedEjeTower_e (i : Fin 1) : shiftedEjeTower.e i = 2 := rfl

@[simp] theorem shiftedEjeTower_g (i : Fin 1) :
    shiftedEjeTower.g i = X (.t : TowerVar 1) - 1 := by simp [shiftedEjeTower_def]

/-- Shifted radical parametrization `P(t, Δ₀) = (0, t - Δ₀)` over `Δ₀² = t - 1` (L349–350). -/
@[expose]
noncomputable def shiftedEjeParam : RadicalParam shiftedEjeTower 2 :=
  RadicalParam.mk ![0, X (.t : TowerVar 1) - X (.delta 0 : TowerVar 1)]
    (fun _ ↦ 1) (fun _ ↦ one_ne_zero)

theorem shiftedEjeParam_def :
    shiftedEjeParam =
      RadicalParam.mk ![0, X (.t : TowerVar 1) - X (.delta 0 : TowerVar 1)]
        (fun _ ↦ 1) (fun _ ↦ one_ne_zero) := rfl

@[simp] theorem shiftedEjeParam_p_zero : shiftedEjeParam.p 0 = 0 := rfl
@[simp] theorem shiftedEjeParam_p_one :
    shiftedEjeParam.p 1 = X (.t : TowerVar 1) - X (.delta 0 : TowerVar 1) := rfl
@[simp] theorem shiftedEjeParam_q (j : Fin 2) : shiftedEjeParam.q j = 1 := rfl

/-- Over `Δ₀² = t - 1`, the normalized remainder of `t - Δ₀` is `t² - t + 1` (L349–350). -/
theorem shiftedEje_normRem :
    shiftedEjeTower.normRem (shiftedEjeParam.p 1) = Polynomial.X ^ 2 - Polynomial.X + 1 := by
  rw [shiftedEjeParam_p_one, normRem_t_sub_delta0_of_e_eq_two shiftedEjeTower rfl,
    shiftedEjeTower_g, map_sub, toTPoly_X_t, map_one]; ring

private lemma shiftedEje_delta0_deg :
    shiftedEjeTower.towerDeg (X (.delta 0 : TowerVar 1)) = 1 / 2 := by
  have hp_ne : (Polynomial.X - 1 : Polynomial ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0; norm_num at this
  have hg_lift : shiftedEjeTower.g 0 = liftTPoly 1 (Polynomial.X - 1) := rfl
  rw [shiftedEjeTower.towerDeg_X_delta 0, hg_lift, shiftedEjeTower.towerDeg_liftTPoly hp_ne,
    show (Polynomial.X - 1 : Polynomial ℂ).natDegree = 1 by compute_degree!, shiftedEjeTower_e]
  norm_num

/-- Over `Δ₀² = t - 1`, `deg(q₁) = 0 < 1 = deg(p₁)`. -/
theorem shiftedEje_deg_gt :
    shiftedEjeTower.towerDeg (shiftedEjeParam.q 1) <
      shiftedEjeTower.towerDeg (shiftedEjeParam.p 1) := by
  rw [shiftedEjeParam_q, shiftedEjeTower.towerDeg_one, shiftedEjeParam_p_one, sub_eq_add_neg,
    shiftedEjeTower.towerDeg_add_of_gt
      (by rw [shiftedEjeTower.towerDeg_neg, shiftedEje_delta0_deg, shiftedEjeTower.towerDeg_X_t]
          norm_num), shiftedEjeTower.towerDeg_X_t]; norm_num

/-- Over `Δ₀² = t - 1`, `t - Δ₀` is not suspicious because its unique highest-degree term is `t`
(`deg(t) = 1 > 1/2 = deg(Δ₀)`). -/
theorem shiftedEje_not_isSuspicious :
    ¬ shiftedEjeTower.IsSuspicious (shiftedEjeParam.p 1) := by
  rw [shiftedEjeTower.not_isSuspicious_iff_exists_monomial]
  refine ⟨Finsupp.single (.t : TowerVar 1) 1, 1, ?_, fun _ _ ↦ by simp⟩
  rw [shiftedEjeParam_p_one, sub_eq_add_neg,
    shiftedEjeTower.topComp_add_of_gt
      (by rw [shiftedEjeTower.towerDeg_neg, shiftedEje_delta0_deg, shiftedEjeTower.towerDeg_X_t]
          norm_num), shiftedEjeTower.topComp_X, X]

/-- Over `Δ₀² = t - 1`, `t - Δ₀` is not guilty (L350). -/
theorem shiftedEje_not_isGuilty : ¬ shiftedEjeTower.IsGuilty (shiftedEjeParam.p 1) :=
  shiftedEjeTower.not_isGuilty_of_not_isSuspicious shiftedEje_not_isSuspicious

/-- Both indetermination ideals of `shiftedEjeParam` equal `⊤` because `qᵢ = 1`. -/
theorem shiftedEje_indetIdeal_eq_top : ∀ i : Fin 2, shiftedEjeParam.indetIdeal i = ⊤ := fun i ↦
  (Ideal.eq_top_iff_one _).mpr <| by
    rw [← shiftedEjeParam_q i, shiftedEjeParam.indetIdeal_def]
    exact Ideal.mem_sup_right (Ideal.subset_span (by simp))

/-- The shifted radical parametrization `P(t, Δ₀) = (0, t - Δ₀)` over `Δ₀² = t - 1` satisfies all
hypotheses of Corollary `\label{cor-susp}` (and Theorem `\label{th:main}`) and is surjective
(L350). -/
theorem shiftedEjeParam_isSurjective : shiftedEjeParam.IsSurjective :=
  shiftedEjeParam.isSurjective_of_not_isSuspicious_of_deg_gt
    ⟨1, shiftedEje_not_isSuspicious, shiftedEje_deg_gt⟩ shiftedEje_indetIdeal_eq_top

/-! ### 3. Guilty yet surjective (`x = y = t(√t - √(t + 1))`, L609–615) -/

/-- Radical tower `E₀ = Δ₀² - t`, `E₁ = Δ₁² - (t + 1)` of height `2` for Example L609–615. -/
@[expose]
noncomputable def guiltySurjTower : RadicalTower 2 :=
  RadicalTower.ofUnnested ![2, 2] (fun i ↦ by fin_cases i <;> norm_num)
    ![Polynomial.X, Polynomial.X + 1]
    (fun i ↦ by
      fin_cases i
      · exact Polynomial.X_ne_zero
      · exact fun h0 ↦ by have := congrArg (Polynomial.eval 0) h0; norm_num at this)

theorem guiltySurjTower_def :
    guiltySurjTower =
      RadicalTower.ofUnnested ![2, 2] (fun i ↦ by fin_cases i <;> norm_num)
        ![Polynomial.X, Polynomial.X + 1]
        (fun i ↦ by
          fin_cases i
          · exact Polynomial.X_ne_zero
          · exact fun h0 ↦ by have := congrArg (Polynomial.eval 0) h0; norm_num at this) := rfl

@[simp] theorem guiltySurjTower_e_zero : guiltySurjTower.e 0 = 2 := rfl
@[simp] theorem guiltySurjTower_e_one : guiltySurjTower.e 1 = 2 := rfl
@[simp] theorem guiltySurjTower_g_zero : guiltySurjTower.g 0 = X (.t : TowerVar 2) := by
  simp [guiltySurjTower_def]
@[simp] theorem guiltySurjTower_g_one : guiltySurjTower.g 1 = X (.t : TowerVar 2) + 1 := by
  simp [guiltySurjTower_def]

private lemma guiltySurjTower_eProd : guiltySurjTower.eProd = 4 := by
  rw [guiltySurjTower.eProd_def, Fin.prod_univ_two, guiltySurjTower_e_zero,
    guiltySurjTower_e_one]
  norm_num

/-- Radical parametrization `P(t, Δ₀, Δ₁) = (t(Δ₀ - Δ₁), t(Δ₀ - Δ₁))` over `Δ₀² = t`,
`Δ₁² = t + 1` (Example L609–615). -/
@[expose]
noncomputable def guiltySurjParam : RadicalParam guiltySurjTower 2 :=
  RadicalParam.mk
    (fun _ ↦ X (.t : TowerVar 2) * (X (.delta 0 : TowerVar 2) - X (.delta 1 : TowerVar 2)))
    (fun _ ↦ 1) (fun _ ↦ one_ne_zero)

theorem guiltySurjParam_def :
    guiltySurjParam =
      RadicalParam.mk
        (fun _ ↦ X (.t : TowerVar 2) * (X (.delta 0 : TowerVar 2) - X (.delta 1 : TowerVar 2)))
        (fun _ ↦ 1) (fun _ ↦ one_ne_zero) := rfl

@[simp] theorem guiltySurjParam_p (j : Fin 2) :
    guiltySurjParam.p j =
      X (.t : TowerVar 2) * (X (.delta 0 : TowerVar 2) - X (.delta 1 : TowerVar 2)) := rfl

@[simp] theorem guiltySurjParam_q (j : Fin 2) : guiltySurjParam.q j = 1 := rfl

/-- Example L613: `deg(t(Δ₀ - Δ₁)) = 3 / 2` over `Δ₀² = t`, `Δ₁² = t + 1`. -/
theorem guiltySurj_towerDeg :
    guiltySurjTower.towerDeg (guiltySurjParam.p 0) = 3 / 2 := by
  have hd0 : guiltySurjTower.towerDeg (X (.delta 0 : TowerVar 2)) = 1 / 2 := by
    rw [guiltySurjTower.towerDeg_X_delta 0, guiltySurjTower_g_zero, guiltySurjTower.towerDeg_X_t,
      guiltySurjTower_e_zero]; norm_num
  have hd1 : guiltySurjTower.towerDeg (X (.delta 1 : TowerVar 2)) = 1 / 2 := by
    have hp_ne : (Polynomial.X + 1 : Polynomial ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg (Polynomial.eval 0) h0; norm_num at this
    have hg1 : guiltySurjTower.g 1 = liftTPoly 2 (Polynomial.X + 1) := rfl
    rw [guiltySurjTower.towerDeg_X_delta 1, hg1, guiltySurjTower.towerDeg_liftTPoly hp_ne,
      show (Polynomial.X + 1 : Polynomial ℂ).natDegree = 1 by compute_degree!,
      guiltySurjTower_e_one]; norm_num
  have hdiff_ne :
      (X (.delta 0 : TowerVar 2) - X (.delta 1 : TowerVar 2) : MvPolynomial (TowerVar 2) ℂ) ≠ 0 :=
    fun h0 ↦ by simpa using congrArg (aeval (TowerVar.elim (0 : ℂ) ![1, 0])) h0
  have htop_ne : guiltySurjTower.topComp (X (.delta 0 : TowerVar 2)) +
      guiltySurjTower.topComp (-X (.delta 1 : TowerVar 2)) ≠ 0 := by
    rw [guiltySurjTower.topComp_X, guiltySurjTower.topComp_neg, guiltySurjTower.topComp_X,
      ← sub_eq_add_neg]; exact hdiff_ne
  have hdiff_deg :
      guiltySurjTower.towerDeg
        (X (.delta 0 : TowerVar 2) - X (.delta 1 : TowerVar 2)) = 1 / 2 := by
    rw [sub_eq_add_neg, guiltySurjTower.towerDeg_add_of_eq
      (by rw [guiltySurjTower.towerDeg_neg, hd0, hd1]) htop_ne, hd0]
  rw [guiltySurjParam_p, guiltySurjTower.towerDeg_mul (X_ne_zero _) hdiff_ne,
    guiltySurjTower.towerDeg_X_t, hdiff_deg]; norm_num

private lemma conjProdPoly_of_e_eq_two {m : ℕ} (T : RadicalTower m) (k : Fin m)
    (he : T.e k = 2) (P : Polynomial (MvPolynomial (TowerVar m) ℂ)) :
    T.conjProdPoly k P = T.conjVarPoly k 1 P * P := by
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [T.conjProdPoly_def, he, hIcc, Finset.prod_pair (by decide), ← he, T.conjVarPoly_e]

private lemma remStepPoly_eq_of_sub_eq_C_E_mul {m : ℕ} (T : RadicalTower m) (k : Fin m)
    {F R Q : Polynomial (MvPolynomial (TowerVar m) ℂ)}
    (hdeg : ∀ r : ℕ, (R.coeff r).degreeOf (.delta k) < T.e k)
    (hsub : F - R = Polynomial.C (T.E k) * Q) :
    T.remStepPoly k F = R := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun r ↦ ?_)
  rw [T.coeff_remStepPoly, T.remStep_eq_iff]
  refine ⟨hdeg r, Ideal.mem_span_singleton.mpr ⟨Q.coeff r, ?_⟩⟩
  have hr := congrArg (fun P ↦ P.coeff r) hsub
  simpa [Polynomial.coeff_C_mul] using hr

private lemma degreeOf_delta1_lift_mul_d0_pow (p : Polynomial ℂ) (k : ℕ) :
    (liftTPoly 2 p * X (.delta 0 : TowerVar 2) ^ k).degreeOf (.delta 1 : TowerVar 2) = 0 := by
  refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
  have hne : (TowerVar.delta 1 : TowerVar 2) ≠ .delta 0 := fun h ↦
    absurd (TowerVar.delta.inj h) (by decide)
  have h1 : (X (.delta 0 : TowerVar 2) ^ k : MvPolynomial (TowerVar 2) ℂ).degreeOf (.delta 1) = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans (by rw [degreeOf_X_of_ne hne, mul_zero]))
  rw [degreeOf_delta_liftTPoly, h1]

/-- Example L610–613: for `p₀ = t(Δ₀ - Δ₁)` and `q₀ = 1` over `Δ₀² = t`, `Δ₁² = t + 1`, the
eliminated relation `G₁(x, t) = R(x - p₀)` equals `x⁴ - (2t² + 4t³)x² + t⁴` (i.e.
`t⁴ - 4x²t³ - 2x²t² + x⁴`, monic of degree `4` in `t`). -/
theorem guiltySurj_G1_eq :
    guiltySurjTower.normRemPoly
        (Polynomial.X * Polynomial.C 1 - Polynomial.C (guiltySurjParam.p 0)) =
      Polynomial.X ^ 4 -
        Polynomial.C (2 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3) * Polynomial.X ^ 2 +
        Polynomial.C (Polynomial.X ^ 4) := by
  set t : MvPolynomial (TowerVar 2) ℂ := X (.t : TowerVar 2)
  set d0 : MvPolynomial (TowerVar 2) ℂ := X (.delta 0 : TowerVar 2)
  set d1 : MvPolynomial (TowerVar 2) ℂ := X (.delta 1 : TowerVar 2)
  set f2 : Polynomial (MvPolynomial (TowerVar 2) ℂ) :=
    Polynomial.X * Polynomial.C 1 - Polynomial.C (guiltySurjParam.p 0)
  have hf2 : f2 = Polynomial.X - Polynomial.C (t * (d0 - d1)) := by simp [f2, t, d0, d1]
  have hconj1 : guiltySurjTower.conjVarPoly 1 1 f2 =
      Polynomial.X - Polynomial.C (t * (d0 + d1)) := by
    rw [hf2, map_sub, guiltySurjTower.conjVarPoly_X, guiltySurjTower.conjVarPoly_C]
    refine congrArg (Polynomial.X - ·) (congrArg Polynomial.C ?_)
    simp only [t, d0, d1, map_mul, map_sub, guiltySurjTower.conjVar_X_t,
      guiltySurjTower.conjVar_X_delta_of_ne 1 1 (by decide : (0 : Fin 2) ≠ 1),
      guiltySurjTower.conjVar_X_delta_self, guiltySurjTower_e_one, pow_one, rootOfUnity_two,
      map_neg, map_one]; ring
  set R1 : Polynomial (MvPolynomial (TowerVar 2) ℂ) :=
    Polynomial.X ^ 2 - Polynomial.C (2 * t * d0) * Polynomial.X +
      Polynomial.C (t ^ 2 * d0 ^ 2 - t ^ 3 - t ^ 2)
  have hdeg_R1 : ∀ r : ℕ, (R1.coeff r).degreeOf (.delta 1) < guiltySurjTower.e 1 := fun r ↦ by
    have htd0 : (2 * t * d0).degreeOf (.delta 1) = 0 := by
      rw [show 2 * t * d0 = liftTPoly 2 (2 * Polynomial.X) * d0 ^ 1 by simp [t, map_ofNat]]
      exact degreeOf_delta1_lift_mul_d0_pow (2 * Polynomial.X) 1
    have hc0 : (t ^ 2 * d0 ^ 2 - t ^ 3 - t ^ 2).degreeOf (.delta 1) = 0 := by
      rw [show t ^ 2 * d0 ^ 2 - t ^ 3 - t ^ 2 = liftTPoly 2 (Polynomial.X ^ 2) * d0 ^ 2 +
        liftTPoly 2 (-(Polynomial.X ^ 3 + Polynomial.X ^ 2)) by simp [t]; ring]
      exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le
        (degreeOf_delta1_lift_mul_d0_pow (Polynomial.X ^ 2) 2).le
        (by rw [degreeOf_delta_liftTPoly])))
    have h0 : (R1.coeff r).degreeOf (.delta 1) = 0 := by
      simp only [R1, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_X, Polynomial.coeff_C]
      rcases r with _ | _ | _ | r
      · simpa using hc0
      · simpa [degreeOf_neg] using htd0
      all_goals simp
    rw [h0, guiltySurjTower_e_one]; norm_num
  have hsub1 : guiltySurjTower.conjProdPoly 1 f2 - R1 =
      Polynomial.C (guiltySurjTower.E 1) * Polynomial.C (-t ^ 2) := by
    rw [conjProdPoly_of_e_eq_two guiltySurjTower 1 rfl, hconj1, hf2, guiltySurjTower.E_def,
      guiltySurjTower_e_one, guiltySurjTower_g_one]
    simp only [R1, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]; ring
  have hstage1 : guiltySurjTower.normRemPolyStage 1 (by norm_num) f2 = R1 := by
    rw [guiltySurjTower.normRemPolyStage_step (by norm_num : 1 < 2),
      guiltySurjTower.normRemPolyStage_self]
    exact remStepPoly_eq_of_sub_eq_C_E_mul guiltySurjTower 1 hdeg_R1 hsub1
  have hconj0 : guiltySurjTower.conjVarPoly 0 1 R1 =
      Polynomial.X ^ 2 + Polynomial.C (2 * t * d0) * Polynomial.X +
        Polynomial.C (t ^ 2 * d0 ^ 2 - t ^ 3 - t ^ 2) := by
    have hlin : guiltySurjTower.conjVar 0 1 (2 * t * d0) = -(2 * t * d0) := by
      simp only [t, d0, map_mul, map_ofNat, guiltySurjTower.conjVar_X_t,
        guiltySurjTower.conjVar_X_delta_self, guiltySurjTower_e_zero, pow_one, rootOfUnity_two,
        map_neg, map_one]; ring
    have hconst : guiltySurjTower.conjVar 0 1 (t ^ 2 * d0 ^ 2 - t ^ 3 - t ^ 2) =
        t ^ 2 * d0 ^ 2 - t ^ 3 - t ^ 2 := by
      simp only [t, d0, map_sub, map_mul, map_pow, guiltySurjTower.conjVar_X_t,
        guiltySurjTower.conjVar_X_delta_self, guiltySurjTower_e_zero, pow_one, rootOfUnity_two,
        map_neg, map_one]; ring
    change guiltySurjTower.conjVarPoly 0 1
        (Polynomial.X ^ 2 - Polynomial.C (2 * t * d0) * Polynomial.X +
          Polynomial.C (t ^ 2 * d0 ^ 2 - t ^ 3 - t ^ 2)) = _
    rw [map_add, map_sub, map_pow, map_mul, guiltySurjTower.conjVarPoly_X,
      guiltySurjTower.conjVarPoly_C, guiltySurjTower.conjVarPoly_C, hlin, hconst, Polynomial.C_neg]
    ring
  set R0 : Polynomial (MvPolynomial (TowerVar 2) ℂ) :=
    Polynomial.X ^ 4 - Polynomial.C (2 * t ^ 2 + 4 * t ^ 3) * Polynomial.X ^ 2 +
      Polynomial.C (t ^ 4)
  have hdeg_R0 : ∀ r : ℕ, (R0.coeff r).degreeOf (.delta 0) < guiltySurjTower.e 0 := fun r ↦ by
    have hc2 : (-(2 * t ^ 2 + 4 * t ^ 3)).degreeOf (.delta 0 : TowerVar 2) = 0 := by
      rw [degreeOf_neg, show 2 * t ^ 2 + 4 * t ^ 3 =
        liftTPoly 2 (2 * Polynomial.X ^ 2 + 4 * Polynomial.X ^ 3) by simp [t, map_ofNat],
        degreeOf_delta_liftTPoly]
    have hc0 : (t ^ 4).degreeOf (.delta 0 : TowerVar 2) = 0 := by
      rw [show t ^ 4 = liftTPoly 2 (Polynomial.X ^ 4) by simp [t], degreeOf_delta_liftTPoly]
    have h0 : (R0.coeff r).degreeOf (.delta 0) = 0 := by
      simp only [R0, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
        Polynomial.coeff_C_mul, Polynomial.coeff_C]
      rcases r with _ | _ | _ | _ | _ | r
      · simpa using hc0
      · simp
      · simpa using hc2
      all_goals simp
    rw [h0, guiltySurjTower_e_zero]; norm_num
  set Q0 : Polynomial (MvPolynomial (TowerVar 2) ℂ) :=
    Polynomial.C (-2 * t ^ 2) * Polynomial.X ^ 2 +
      Polynomial.C (t ^ 4 * (d0 ^ 2 + t) - 2 * t ^ 2 * (t ^ 3 + t ^ 2))
  have hsub0 : guiltySurjTower.conjProdPoly 0 R1 - R0 =
      Polynomial.C (guiltySurjTower.E 0) * Q0 := by
    rw [conjProdPoly_of_e_eq_two guiltySurjTower 0 rfl, hconj0, guiltySurjTower.E_def,
      guiltySurjTower_e_zero, guiltySurjTower_g_zero]
    simp only [R1, R0, Q0, map_add, map_sub, map_mul, map_neg, map_pow, map_ofNat]; ring
  have hstage0 : guiltySurjTower.normRemPolyStage 0 (by norm_num) f2 = R0 := by
    rw [guiltySurjTower.normRemPolyStage_step (by norm_num : 0 < 2), hstage1]
    exact remStepPoly_eq_of_sub_eq_C_E_mul guiltySurjTower 0 hdeg_R0 hsub0
  rw [guiltySurjTower.normRemPoly_def, hstage0]
  simp [R0, t, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    map_ofNat]

/-- Example L610–614: the normalized remainder `R(t(Δ₀ - Δ₁))` over `Δ₀² = t`, `Δ₁² = t + 1`
equals `t⁴`. -/
theorem guiltySurj_normRem :
    guiltySurjTower.normRem (guiltySurjParam.p 0) = Polynomial.X ^ 4 := by
  set f : Polynomial (MvPolynomial (TowerVar 2) ℂ) :=
    Polynomial.X * Polynomial.C 1 - Polynomial.C (guiltySurjParam.p 0)
  have hc0 : (guiltySurjTower.normRemPoly f).coeff 0 = Polynomial.X ^ 4 := by
    rw [guiltySurj_G1_eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_C]
    simp
  have hf0 : f.coeff 0 = -guiltySurjParam.p 0 := by simp [f]
  rw [guiltySurjTower.coeff_normRemPoly_zero, hf0, guiltySurjTower.normRem_neg,
    guiltySurjTower_eProd] at hc0
  norm_num at hc0
  exact hc0

/-- Example L610: `t(Δ₀ - Δ₁)` is guilty over `Δ₀² = t`, `Δ₁² = t + 1` (`deg(R(p₀)) = 4 < 6`). -/
theorem guiltySurj_isGuilty :
    guiltySurjTower.IsGuilty (guiltySurjParam.p 0) := by
  have hX4_ne : (Polynomial.X ^ 4 : Polynomial ℂ) ≠ 0 := pow_ne_zero 4 Polynomial.X_ne_zero
  rw [guiltySurjTower.isGuilty_def, guiltySurj_normRem, guiltySurjTower.towerDeg_liftTPoly hX4_ne,
    Polynomial.natDegree_X_pow, guiltySurjTower_eProd, guiltySurj_towerDeg]
  norm_num

/-- Example L610: the image `X(P)` of `P(t, Δ₀, Δ₁) = (t(Δ₀ - Δ₁), t(Δ₀ - Δ₁))` over `Δ₀² = t`,
`Δ₁² = t + 1` is the diagonal `{x ∈ ℂ² | x₀ = x₁}`. -/
theorem guiltySurjParam_XP_eq :
    guiltySurjParam.XP = {x : Fin 2 → ℂ | x 0 = x 1} := by
  ext x
  rw [guiltySurjParam.XP_def]
  change (∃ t₀ δ, _) ↔ x 0 = x 1
  constructor
  · rintro ⟨t₀, δ, -, -, rfl⟩
    simp [guiltySurjParam.evalAt_def]
  · intro hx
    set a : ℂ := x 0
    set Q : Polynomial ℂ :=
      Polynomial.X ^ 4 - 2 * Polynomial.X ^ 2 - Polynomial.C (4 * a) * Polynomial.X + 1
    have hQ_deg : Q.natDegree = 4 := by dsimp only [Q]; compute_degree!
    have hQ_ne : Q ≠ 0 := fun h0 ↦ by
      rw [h0, Polynomial.natDegree_zero] at hQ_deg; norm_num at hQ_deg
    obtain ⟨u, hu_root⟩ := IsAlgClosed.exists_root Q
      (by rw [Polynomial.degree_eq_natDegree hQ_ne, hQ_deg]; norm_num)
    have hu_eq : u ^ 4 - 2 * u ^ 2 - 4 * a * u + 1 = 0 := by
      simpa [Q, Polynomial.IsRoot.def] using hu_root
    have hu_ne : u ≠ 0 := by rintro rfl; norm_num at hu_eq
    let δ0 : ℂ := (u ^ 2 - 1) / (2 * u)
    let δ1 : ℂ := -(u ^ 2 + 1) / (2 * u)
    let t₀ : ℂ := δ0 ^ 2
    have hval : t₀ * (δ0 - δ1) = a := by
      have h1 : t₀ * (δ0 - δ1) = (u ^ 2 - 1) ^ 2 / (4 * u) := by
        dsimp only [t₀, δ0, δ1]; field_simp [hu_ne]; ring
      rw [h1, div_eq_iff (mul_ne_zero (by norm_num) hu_ne)]
      linear_combination hu_eq
    refine ⟨t₀, ![δ0, δ1], fun i ↦ ?_, fun _ ↦ by simp, funext fun j ↦ ?_⟩
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · rw [guiltySurjTower.E_def, guiltySurjTower_e_zero, guiltySurjTower_g_zero]
        simp [t₀]
      · rw [guiltySurjTower.E_def, guiltySurjTower_e_one, guiltySurjTower_g_one]
        simp only [map_sub, map_add, map_pow, map_one, aeval_X, TowerVar.elim_t,
          TowerVar.elim_delta, Matrix.cons_val_one, Matrix.cons_val_zero]
        dsimp only [t₀, δ0, δ1]; field_simp [hu_ne]; ring
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · simp [guiltySurjParam.evalAt_def, hval, a]
      · rw [← hx]; simp [guiltySurjParam.evalAt_def, hval, a]

/-- Example L610: `guiltySurjParam` is surjective even though `p₀` is guilty. -/
theorem guiltySurjParam_isSurjective : guiltySurjParam.IsSurjective := by
  rw [guiltySurjParam.isSurjective_def, guiltySurjParam_XP_eq]
  have hzl : {x : Fin 2 → ℂ | x 0 = x 1} =
      MvPolynomial.zeroLocus ℂ
        (Ideal.span {(X (0 : Fin 2) - X (1 : Fin 2) : MvPolynomial (Fin 2) ℂ)}) := by
    ext x; simp [MvPolynomial.zeroLocus_span, sub_eq_zero]
  rw [hzl]
  exact MvPolynomial.isClosed_zeroLocus_relZariskiTopology _

/-! ### 4. Bernoulli lemniscate — degree condition fails yet surjective (L617–624) -/

/-- Trivial height-`0` radical tower for the rational Bernoulli lemniscate parametrization
(Example L617–624). -/
@[expose]
noncomputable def lemniscateTower : RadicalTower 0 :=
  RadicalTower.ofUnnested Fin.elim0 (fun i ↦ i.elim0) Fin.elim0 (fun i ↦ i.elim0)

theorem lemniscateTower_def :
    lemniscateTower =
      RadicalTower.ofUnnested Fin.elim0 (fun i ↦ i.elim0) Fin.elim0 (fun i ↦ i.elim0) := rfl

/-- Rational parametrization `((t + t³)/(1 + t⁴), (t - t³)/(1 + t⁴))` of the Bernoulli lemniscate
`(x² + y²)² = x² - y²` (Example L617–624). -/
@[expose]
noncomputable def lemniscateParam : RadicalParam lemniscateTower 2 :=
  RadicalParam.mk
    ![X (.t : TowerVar 0) + X (.t : TowerVar 0) ^ 3,
      X (.t : TowerVar 0) - X (.t : TowerVar 0) ^ 3]
    (fun _ ↦ 1 + X (.t : TowerVar 0) ^ 4)
    (fun _ h0 ↦ by simpa using congrArg (aeval (TowerVar.elim (0 : ℂ) Fin.elim0)) h0)

theorem lemniscateParam_def :
    lemniscateParam =
      RadicalParam.mk
        ![X (.t : TowerVar 0) + X (.t : TowerVar 0) ^ 3,
          X (.t : TowerVar 0) - X (.t : TowerVar 0) ^ 3]
        (fun _ ↦ 1 + X (.t : TowerVar 0) ^ 4)
        (fun _ h0 ↦ by simpa using congrArg (aeval (TowerVar.elim (0 : ℂ) Fin.elim0)) h0) := rfl

@[simp] theorem lemniscateParam_p_zero :
    lemniscateParam.p 0 = X (.t : TowerVar 0) + X (.t : TowerVar 0) ^ 3 := rfl
@[simp] theorem lemniscateParam_p_one :
    lemniscateParam.p 1 = X (.t : TowerVar 0) - X (.t : TowerVar 0) ^ 3 := rfl
@[simp] theorem lemniscateParam_q (j : Fin 2) :
    lemniscateParam.q j = 1 + X (.t : TowerVar 0) ^ 4 := rfl

/-- Example L622: the degree hypothesis `deg(qᵢ) < deg(pᵢ)` fails on every component of
`lemniscateParam` (`deg(pᵢ) = 3 ≤ 4 = deg(qᵢ)`). -/
theorem lemniscate_deg_le :
    ∀ i : Fin 2,
      lemniscateTower.towerDeg (lemniscateParam.p i) ≤
        lemniscateTower.towerDeg (lemniscateParam.q i) := fun i ↦ by
  have hdeg_lift {p : Polynomial ℂ} (hp : p ≠ 0) :
      lemniscateTower.towerDeg (liftTPoly 0 p) = p.natDegree :=
    lemniscateTower.towerDeg_liftTPoly hp
  have hq_ne : (1 + Polynomial.X ^ 4 : Polynomial ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0; norm_num at this
  rw [lemniscateParam_q, show (1 + X (.t : TowerVar 0) ^ 4 : MvPolynomial (TowerVar 0) ℂ) =
    liftTPoly 0 (1 + Polynomial.X ^ 4) by simp, hdeg_lift hq_ne,
    show (1 + Polynomial.X ^ 4 : Polynomial ℂ).natDegree = 4 by compute_degree!]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have hp0_ne : (Polynomial.X + Polynomial.X ^ 3 : Polynomial ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg (Polynomial.eval 1) h0; norm_num at this
    rw [lemniscateParam_p_zero, show (X (.t : TowerVar 0) + X (.t : TowerVar 0) ^ 3 :
      MvPolynomial (TowerVar 0) ℂ) = liftTPoly 0 (Polynomial.X + Polynomial.X ^ 3) by simp,
      hdeg_lift hp0_ne,
      show (Polynomial.X + Polynomial.X ^ 3 : Polynomial ℂ).natDegree = 3 by compute_degree!]
    norm_num
  · have hp1_ne : (Polynomial.X - Polynomial.X ^ 3 : Polynomial ℂ) ≠ 0 := fun h0 ↦ by
      have := congrArg (Polynomial.eval 2) h0; norm_num at this
    rw [lemniscateParam_p_one, show (X (.t : TowerVar 0) - X (.t : TowerVar 0) ^ 3 :
      MvPolynomial (TowerVar 0) ℂ) = liftTPoly 0 (Polynomial.X - Polynomial.X ^ 3) by simp,
      hdeg_lift hp1_ne,
      show (Polynomial.X - Polynomial.X ^ 3 : Polynomial ℂ).natDegree = 3 by compute_degree!]
    norm_num

/-- Example L618–621: the image `X(P)` of `lemniscateParam` is the entire complex Bernoulli
lemniscate `{x ∈ ℂ² | (x₀² + x₁²)² = x₀² - x₁²}`. -/
theorem lemniscateParam_XP_eq :
    lemniscateParam.XP =
      {x : Fin 2 → ℂ | (x 0 ^ 2 + x 1 ^ 2) ^ 2 = x 0 ^ 2 - x 1 ^ 2} := by
  ext x
  rw [lemniscateParam.XP_def]
  change (∃ t₀ δ, _) ↔ (x 0 ^ 2 + x 1 ^ 2) ^ 2 = x 0 ^ 2 - x 1 ^ 2
  constructor
  · rintro ⟨t₀, δ, -, hq, rfl⟩
    have hq0 : 1 + t₀ ^ 4 ≠ 0 := by simpa using hq 0
    simp only [lemniscateParam.evalAt_def, lemniscateParam_p_zero, lemniscateParam_p_one,
      lemniscateParam_q, map_add, map_sub, map_pow, map_one, aeval_X, TowerVar.elim_t]
    field_simp [hq0]; ring
  · intro hx
    set a : ℂ := x 0
    set b : ℂ := x 1
    set u : ℂ := a + b
    set v : ℂ := a - b
    have huv : (u ^ 2 + v ^ 2) ^ 2 = 4 * u * v := by
      dsimp only [u, v, a, b]; linear_combination 4 * hx
    by_cases hu : u = 0
    · have hv : v = 0 := eq_zero_of_pow_eq_zero (n := 4) (by rw [hu] at huv; linear_combination huv)
      have ha : a = 0 := by dsimp only [u, v] at hu hv; linear_combination (hu + hv) / 2
      have hb : b = 0 := by dsimp only [u, v] at hu hv; linear_combination (hu - hv) / 2
      refine ⟨0, Fin.elim0, fun i ↦ i.elim0, fun _ ↦ by simp, funext fun j ↦ ?_⟩
      obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · simp [lemniscateParam.evalAt_def, ha, a]
      · simp [lemniscateParam.evalAt_def, hb, b]
    · have hv : v ≠ 0 := fun hv0 ↦ hu <|
        eq_zero_of_pow_eq_zero (n := 4) (by rw [hv0] at huv; linear_combination huv)
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (v / u) (by norm_num : 0 < 2)
      have hsu : s ^ 2 * u = v := by rw [hs, div_mul_cancel₀ _ hu]
      have huv_sq_ne : (u ^ 2 + v ^ 2) ^ 2 ≠ 0 := by
        rw [huv]; exact mul_ne_zero (mul_ne_zero (by norm_num) hu) hv
      have huv_ne : u ^ 2 + v ^ 2 ≠ 0 := fun h0 ↦ huv_sq_ne (by rw [h0]; norm_num)
      have h1s4_mul : (1 + s ^ 4) * u ^ 2 = u ^ 2 + v ^ 2 := by
        calc (1 + s ^ 4) * u ^ 2 = u ^ 2 + (s ^ 2 * u) ^ 2 := by ring
          _ = u ^ 2 + v ^ 2 := by rw [hsu]
      have h1s4_ne : 1 + s ^ 4 ≠ 0 := fun h0 ↦ huv_ne (by rw [← h1s4_mul, h0, zero_mul])
      have hsq_u : (2 * s / (1 + s ^ 4)) ^ 2 = u ^ 2 := by
        rw [div_pow, div_eq_iff (pow_ne_zero 2 h1s4_ne)]
        apply mul_right_cancel₀ (pow_ne_zero 2 hu)
        calc (2 * s) ^ 2 * u ^ 2 = 4 * (s ^ 2 * u) * u := by ring
          _ = 4 * u * v := by rw [hsu]; ring
          _ = (u ^ 2 + v ^ 2) ^ 2 := huv.symm
          _ = ((1 + s ^ 4) * u ^ 2) ^ 2 := by rw [h1s4_mul]
          _ = u ^ 2 * (1 + s ^ 4) ^ 2 * u ^ 2 := by ring
      obtain ⟨t₀, ht2, ht4_ne, htu⟩ : ∃ t₀ : ℂ, t₀ ^ 2 = s ^ 2 ∧ 1 + t₀ ^ 4 ≠ 0 ∧
          2 * t₀ / (1 + t₀ ^ 4) = u := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_u with hpos | hneg
        · exact ⟨s, rfl, h1s4_ne, hpos⟩
        · have hpow4 : (-s) ^ 4 = s ^ 4 := by ring
          exact ⟨-s, by ring, by rwa [hpow4], by rw [hpow4]; linear_combination -hneg⟩
      have htv : 2 * t₀ ^ 3 / (1 + t₀ ^ 4) = v := by
        calc 2 * t₀ ^ 3 / (1 + t₀ ^ 4) = (2 * t₀ / (1 + t₀ ^ 4)) * t₀ ^ 2 := by ring
          _ = u * s ^ 2 := by rw [htu, ht2]
          _ = v := by rw [mul_comm, hsu]
      refine ⟨t₀, Fin.elim0, fun i ↦ i.elim0, fun _ ↦ by simpa using ht4_ne, funext fun j ↦ ?_⟩
      obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · rw [lemniscateParam.evalAt_def, lemniscateParam_p_zero, lemniscateParam_q]
        simp only [map_add, map_pow, map_one, aeval_X, TowerVar.elim_t]
        have hsum : (t₀ + t₀ ^ 3) / (1 + t₀ ^ 4) = (u + v) / 2 := by
          linear_combination (htu + htv) / 2
        rw [hsum]; dsimp only [u, v, a]; ring
      · rw [lemniscateParam.evalAt_def, lemniscateParam_p_one, lemniscateParam_q]
        simp only [map_add, map_sub, map_pow, map_one, aeval_X, TowerVar.elim_t]
        have hdiff : (t₀ - t₀ ^ 3) / (1 + t₀ ^ 4) = (u - v) / 2 := by
          linear_combination (htu - htv) / 2
        rw [hdiff]; dsimp only [u, v, b]; ring

/-- Example L622: `lemniscateParam` is surjective even though `deg(pᵢ) ≤ deg(qᵢ)` on every
component. -/
theorem lemniscateParam_isSurjective : lemniscateParam.IsSurjective := by
  rw [lemniscateParam.isSurjective_def, lemniscateParam_XP_eq]
  have hzl : {x : Fin 2 → ℂ | (x 0 ^ 2 + x 1 ^ 2) ^ 2 = x 0 ^ 2 - x 1 ^ 2} =
      MvPolynomial.zeroLocus ℂ
        (Ideal.span {((X (0 : Fin 2) ^ 2 + X (1 : Fin 2) ^ 2) ^ 2 -
          (X (0 : Fin 2) ^ 2 - X (1 : Fin 2) ^ 2) : MvPolynomial (Fin 2) ℂ)}) := by
    ext x; simp [MvPolynomial.zeroLocus_span, sub_eq_zero]
  rw [hzl]
  exact MvPolynomial.isClosed_zeroLocus_relZariskiTopology _

/-! ### 5. Indetermination hypothesis fails yet surjective (L626–628) -/

/-- Radical tower `E₀ = Δ₀² - t` of height `1` for Example L626–628. -/
@[expose]
noncomputable def poleCancelTower : RadicalTower 1 :=
  RadicalTower.ofUnnested (fun _ ↦ 2) (fun _ ↦ by norm_num)
    (fun _ ↦ Polynomial.X) (fun _ ↦ Polynomial.X_ne_zero)

theorem poleCancelTower_def :
    poleCancelTower =
      RadicalTower.ofUnnested (fun _ ↦ 2) (fun _ ↦ by norm_num)
        (fun _ ↦ Polynomial.X) (fun _ ↦ Polynomial.X_ne_zero) := rfl

@[simp] theorem poleCancelTower_e (i : Fin 1) : poleCancelTower.e i = 2 := rfl
@[simp] theorem poleCancelTower_g (i : Fin 1) :
    poleCancelTower.g i = X (.t : TowerVar 1) := by simp [poleCancelTower_def]

/-- Radical parametrization `(t(Δ₀ - 1)/(t - 1), (t² + 1)/(t - 1))` over `Δ₀² = t`
(Example L626–628). -/
@[expose]
noncomputable def poleCancelParam : RadicalParam poleCancelTower 2 :=
  RadicalParam.mk
    ![X (.t : TowerVar 1) * (X (.delta 0 : TowerVar 1) - 1),
      X (.t : TowerVar 1) ^ 2 + 1]
    (fun _ ↦ X (.t : TowerVar 1) - 1)
    (fun _ h0 ↦ by simpa using congrArg (aeval (TowerVar.elim (0 : ℂ) fun _ ↦ 0)) h0)

theorem poleCancelParam_def :
    poleCancelParam =
      RadicalParam.mk
        ![X (.t : TowerVar 1) * (X (.delta 0 : TowerVar 1) - 1),
          X (.t : TowerVar 1) ^ 2 + 1]
        (fun _ ↦ X (.t : TowerVar 1) - 1)
        (fun _ h0 ↦ by simpa using congrArg (aeval (TowerVar.elim (0 : ℂ) fun _ ↦ 0)) h0) := rfl

@[simp] theorem poleCancelParam_p_zero :
    poleCancelParam.p 0 = X (.t : TowerVar 1) * (X (.delta 0 : TowerVar 1) - 1) := rfl
@[simp] theorem poleCancelParam_p_one :
    poleCancelParam.p 1 = X (.t : TowerVar 1) ^ 2 + 1 := rfl
@[simp] theorem poleCancelParam_q (j : Fin 2) :
    poleCancelParam.q j = X (.t : TowerVar 1) - 1 := rfl

/-- Example L627: `(t, Δ₀) = (1, 1)` is a common zero of `I₀(P) = ⟨Δ₀² - t, t(Δ₀ - 1), t - 1⟩`,
so hypothesis (2) of Theorem `\label{th:main}` fails (`I₀(P) ≠ ⊤`). -/
theorem poleCancel_indetIdeal_ne_top : poleCancelParam.indetIdeal 0 ≠ ⊤ := by
  intro htop
  let v : TowerVar 1 → ℂ := TowerVar.elim 1 (fun _ ↦ 1)
  have hv : v ∈ MvPolynomial.zeroLocus ℂ (poleCancelParam.indetIdeal 0) := by
    rw [poleCancelParam.indetIdeal_eq_span_insert, MvPolynomial.zeroLocus_span]
    rintro f (rfl | rfl | ⟨k, rfl⟩)
    · simp [v]
    · simp [v]
    · have hk : k = 0 := Subsingleton.elim k 0
      subst hk; simp [poleCancelTower.E_def, v]
  have h1 : aeval v (1 : MvPolynomial (TowerVar 1) ℂ) = 0 :=
    (MvPolynomial.mem_zeroLocus_iff.mp hv) 1 (by rw [htop]; trivial)
  simp at h1

/-- Example L627: hypothesis (1) of Theorem `\label{th:main}` holds for component `1` of
`poleCancelParam` (`p₁ = t² + 1` is not guilty and `deg(t - 1) = 1 < 2 = deg(t² + 1)`). -/
theorem poleCancel_hyp1_holds :
    ¬ poleCancelTower.IsGuilty (poleCancelParam.p 1) ∧
      poleCancelTower.towerDeg (poleCancelParam.q 1) <
        poleCancelTower.towerDeg (poleCancelParam.p 1) := by
  have hp1_lift : poleCancelParam.p 1 = liftTPoly 1 (Polynomial.X ^ 2 + 1) := by simp
  have hq1_lift : poleCancelParam.q 1 = liftTPoly 1 (Polynomial.X - 1) := by simp
  have hp_ne : (Polynomial.X ^ 2 + 1 : Polynomial ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0; norm_num at this
  have hq_ne : (Polynomial.X - 1 : Polynomial ℂ) ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.eval 0) h0; norm_num at this
  refine ⟨by rw [hp1_lift]; exact poleCancelTower.not_isGuilty_liftTPoly _, ?_⟩
  rw [hp1_lift, hq1_lift, poleCancelTower.towerDeg_liftTPoly hp_ne,
    poleCancelTower.towerDeg_liftTPoly hq_ne,
    show (Polynomial.X ^ 2 + 1 : Polynomial ℂ).natDegree = 2 by compute_degree!,
    show (Polynomial.X - 1 : Polynomial ℂ).natDegree = 1 by compute_degree!]
  norm_num

private lemma aeval_E_and_pq_of_mem_AP {m n : ℕ} {T : RadicalTower m}
    (P : RadicalParam T n) {y : APVar m n → ℂ} (hy : y ∈ P.AP) :
    (∀ k : Fin m, aeval (fun v ↦ y (Sum.inl v)) (T.E k) = 0) ∧
    (∀ j : Fin n,
      aeval (fun v ↦ y (Sum.inl v)) (P.p j) -
        y (Sum.inr j) * aeval (fun v ↦ y (Sum.inl v)) (P.q j) = 0) := by
  refine ⟨fun k ↦ ?_, fun j ↦ ?_⟩
  · have hmem : rename Sum.inl (T.E k) ∈ MvPolynomial.vanishingIdeal ℂ P.AP := by
      rw [P.vanishingIdeal_AP_eq_comap, Ideal.mem_comap, rename_rename,
        MvPolynomial.mem_vanishingIdeal_iff]
      intro pt hpt; rw [aeval_rename]; exact ((P.mem_DP_iff pt).mp hpt).2.1 k
    have h0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hmem) y hy
    rwa [aeval_rename] at h0
  · have hmem : rename Sum.inl (P.p j) - X (Sum.inr j) * rename Sum.inl (P.q j) ∈
        MvPolynomial.vanishingIdeal ℂ P.AP := by
      rw [P.vanishingIdeal_AP_eq_comap, Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff]
      intro pt hpt
      rw [map_sub, map_mul, rename_X, rename_rename, rename_rename, map_sub, map_mul, aeval_X,
        aeval_rename, aeval_rename]
      exact ((P.mem_DP_iff pt).mp hpt).2.2 j
    have h0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hmem) y hy
    rwa [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename] at h0

/-- Example L627–628: `poleCancelParam` is surjective even though `I₀(P) ≠ ⊤`, because every point
of `\overline{X(P)}` lifts via component `1` to `(t₀, δ, x) ∈ AP` and `(t₀² + 1) - x₁(t₀ - 1) = 0`
rules out `t₀ = 1`. -/
theorem poleCancelParam_isSurjective : poleCancelParam.IsSurjective := by
  refine poleCancelParam.isSurjective_of_XPBar_subset fun x hx ↦ ?_
  obtain ⟨hng, hdeg⟩ := poleCancel_hyp1_holds
  set I : Ideal (MvPolynomial (Option (Fin 2)) ℂ) :=
    (MvPolynomial.vanishingIdeal ℂ poleCancelParam.AP).comap (rename (RadicalTower.apTXVar 1 2))
  have hxI : x ∈ MvPolynomial.zeroLocus ℂ (I.comap (rename Option.some)) := by
    rw [MvPolynomial.mem_zeroLocus_iff]
    intro f hf
    rw [Ideal.mem_comap, Ideal.mem_comap, rename_rename] at hf
    have hcomp : RadicalTower.apTXVar 1 2 ∘ Option.some = (Sum.inr : Fin 2 → APVar 1 2) := rfl
    rw [hcomp, poleCancelParam.vanishingIdeal_AP_eq_comap, Ideal.mem_comap, rename_rename] at hf
    rw [poleCancelParam.XPBar_eq_zeroLocus_vanishingIdeal, MvPolynomial.mem_zeroLocus_iff] at hx
    exact hx f hf
  set g : MvPolynomial (Option (Fin 2)) ℂ :=
    embedBivarPoly 2 1
      (poleCancelTower.normRemPoly
        (Polynomial.X * Polynomial.C (poleCancelParam.q 1) -
          Polynomial.C (poleCancelParam.p 1)))
  obtain ⟨c, hc, hlead_eq⟩ := poleCancelTower.leadingCoeff_normRemPoly_t_eq_C 2 1 hng hdeg
  obtain ⟨t₀, ht₀⟩ := exists_mem_zeroLocus_extension hxI
    (poleCancelParam.normRemPoly_mem_vanishingIdeal_AP 1)
    (by rw [hlead_eq, aeval_C]; exact hc)
  obtain ⟨δ, hAP⟩ := poleCancelParam.exists_lift_AP_of_mem_comap_t_x ht₀
  obtain ⟨hE, hpq⟩ := aeval_E_and_pq_of_mem_AP poleCancelParam hAP
  have ht1 : t₀ ≠ 1 := by rintro rfl; have h1 := hpq 1; simp at h1
  have hq : ∀ j : Fin 2, aeval (TowerVar.elim t₀ δ) (poleCancelParam.q j) ≠ 0 :=
    fun _ ↦ by simpa [sub_ne_zero] using ht1
  refine ⟨t₀, δ, hE, hq, funext fun j ↦ ?_⟩
  rw [poleCancelParam.evalAt_def, div_eq_iff (hq j)]
  exact sub_eq_zero.mp (hpq j)

/-! ### 6. Sharp missing-point bounds and properness (`\label{ex:cotas}`, L765–778) -/

section CotasExample

/-- Radical tower `E₀ = Δ₀^{d₁} - t(t - 1)^{d₁ - 1}`,
`E₁ = Δ₁^{d₂} - (2t - 1)(t - 1)^{d₂ - 1}` for Example `\label{ex:cotas}` (L765–767). -/
@[expose]
noncomputable def cotasTower (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) : RadicalTower 2 :=
  RadicalTower.ofUnnested ![d₁, d₂] (fun i ↦ by fin_cases i; exacts [hd₁, hd₂])
    ![Polynomial.X * (Polynomial.X - 1) ^ (d₁ - 1),
      (2 * Polynomial.X - 1) * (Polynomial.X - 1) ^ (d₂ - 1)]
    (fun i ↦ by
      fin_cases i <;> intro h0 <;> have h := congrArg (Polynomial.eval 2) h0 <;> norm_num at h)

theorem cotasTower_def (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    cotasTower d₁ d₂ hd₁ hd₂ =
      RadicalTower.ofUnnested ![d₁, d₂] (fun i ↦ by fin_cases i; exacts [hd₁, hd₂])
        ![Polynomial.X * (Polynomial.X - 1) ^ (d₁ - 1),
          (2 * Polynomial.X - 1) * (Polynomial.X - 1) ^ (d₂ - 1)]
        (fun i ↦ by
          fin_cases i <;> intro h0 <;>
            have h := congrArg (Polynomial.eval 2) h0 <;> norm_num at h) := rfl

@[simp] theorem cotasTower_e_zero (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (cotasTower d₁ d₂ hd₁ hd₂).e 0 = d₁ := rfl
@[simp] theorem cotasTower_e_one (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (cotasTower d₁ d₂ hd₁ hd₂).e 1 = d₂ := rfl

@[simp] theorem cotasTower_g_zero (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (cotasTower d₁ d₂ hd₁ hd₂).g 0 =
      X (.t : TowerVar 2) * (X (.t : TowerVar 2) - 1) ^ (d₁ - 1) := by
  simp [cotasTower_def]

@[simp] theorem cotasTower_g_one (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (cotasTower d₁ d₂ hd₁ hd₂).g 1 =
      (2 * X (.t : TowerVar 2) - 1) * (X (.t : TowerVar 2) - 1) ^ (d₂ - 1) := by
  simp [cotasTower_def, map_ofNat]

/-- Total tower index `eProd = d₁ * d₂` for `cotasTower d₁ d₂ hd₁ hd₂`. -/
@[simp]
theorem cotasTower_eProd (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (cotasTower d₁ d₂ hd₁ hd₂).eProd = d₁ * d₂ := by
  rw [(cotasTower d₁ d₂ hd₁ hd₂).eProd_def, Fin.prod_univ_two, cotasTower_e_zero, cotasTower_e_one]

/-- Radical parametrization `P(t, Δ₀, Δ₁) = (Δ₀/(t - 1), Δ₁/(t - 1))` over
`cotasTower d₁ d₂ hd₁ hd₂` (Example `\label{ex:cotas}`, L765–767). -/
@[expose]
noncomputable def cotasParam (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    RadicalParam (cotasTower d₁ d₂ hd₁ hd₂) 2 :=
  RadicalParam.mk ![X (.delta 0 : TowerVar 2), X (.delta 1 : TowerVar 2)]
    (fun _ ↦ X (.t : TowerVar 2) - 1)
    (fun _ h0 ↦ by simpa using congrArg (aeval (TowerVar.elim (0 : ℂ) fun _ ↦ 0)) h0)

theorem cotasParam_def (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    cotasParam d₁ d₂ hd₁ hd₂ =
      RadicalParam.mk ![X (.delta 0 : TowerVar 2), X (.delta 1 : TowerVar 2)]
        (fun _ ↦ X (.t : TowerVar 2) - 1)
        (fun _ h0 ↦ by simpa using congrArg (aeval (TowerVar.elim (0 : ℂ) fun _ ↦ 0)) h0) := rfl

@[simp] theorem cotasParam_p_zero (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (cotasParam d₁ d₂ hd₁ hd₂).p 0 = X (.delta 0 : TowerVar 2) := rfl
@[simp] theorem cotasParam_p_one (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (cotasParam d₁ d₂ hd₁ hd₂).p 1 = X (.delta 1 : TowerVar 2) := rfl
@[simp] theorem cotasParam_q (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (j : Fin 2) :
    (cotasParam d₁ d₂ hd₁ hd₂).q j = X (.t : TowerVar 2) - 1 := rfl

private lemma mul_pow_pred {d : ℕ} (hd : 0 < d) (z : ℂ) : z * z ^ (d - 1) = z ^ d := by
  conv_rhs => rw [← Nat.sub_add_cancel hd, pow_succ']

private lemma cotas_spec_relations {d₁ d₂ : ℕ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {t₀ : ℂ} {δ : Fin 2 → ℂ} {x : Fin 2 → ℂ}
    (hE0 : aeval (TowerVar.elim t₀ δ) ((cotasTower d₁ d₂ hd₁ hd₂).E 0) = 0)
    (hE1 : aeval (TowerVar.elim t₀ δ) ((cotasTower d₁ d₂ hd₁ hd₂).E 1) = 0)
    (ht : t₀ ≠ 1)
    (hx0 : δ 0 = x 0 * (t₀ - 1)) (hx1 : δ 1 = x 1 * (t₀ - 1)) :
    x 0 ^ d₁ * (t₀ - 1) = t₀ ∧ x 1 ^ d₂ * (t₀ - 1) = 2 * t₀ - 1 := by
  have ht_sub : t₀ - 1 ≠ 0 := sub_ne_zero.mpr ht
  have hr0 : δ 0 ^ d₁ = t₀ * (t₀ - 1) ^ (d₁ - 1) := by
    rw [(cotasTower d₁ d₂ hd₁ hd₂).E_def] at hE0; simpa [sub_eq_zero] using hE0
  have hr1 : δ 1 ^ d₂ = (2 * t₀ - 1) * (t₀ - 1) ^ (d₂ - 1) := by
    rw [(cotasTower d₁ d₂ hd₁ hd₂).E_def] at hE1; simpa [sub_eq_zero] using hE1
  refine ⟨mul_right_cancel₀ (pow_ne_zero (d₁ - 1) ht_sub) ?_,
    mul_right_cancel₀ (pow_ne_zero (d₂ - 1) ht_sub) ?_⟩
  · calc x 0 ^ d₁ * (t₀ - 1) * (t₀ - 1) ^ (d₁ - 1)
        = x 0 ^ d₁ * ((t₀ - 1) * (t₀ - 1) ^ (d₁ - 1)) := by ring
      _ = (x 0 * (t₀ - 1)) ^ d₁ := by rw [mul_pow_pred hd₁, mul_pow]
      _ = t₀ * (t₀ - 1) ^ (d₁ - 1) := by rw [← hx0, hr0]
  · calc x 1 ^ d₂ * (t₀ - 1) * (t₀ - 1) ^ (d₂ - 1)
        = x 1 ^ d₂ * ((t₀ - 1) * (t₀ - 1) ^ (d₂ - 1)) := by ring
      _ = (x 1 * (t₀ - 1)) ^ d₂ := by rw [mul_pow_pred hd₂, mul_pow]
      _ = (2 * t₀ - 1) * (t₀ - 1) ^ (d₂ - 1) := by rw [← hx1, hr1]

private lemma cotas_delta_eq_evalAt_mul (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {t₀ : ℂ} (δ : Fin 2 → ℂ) (ht : t₀ ≠ 1) (j : Fin 2) :
    δ j = (cotasParam d₁ d₂ hd₁ hd₂).evalAt t₀ δ j * (t₀ - 1) := by
  have ht_sub : t₀ - 1 ≠ 0 := sub_ne_zero.mpr ht
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · simp [(cotasParam d₁ d₂ hd₁ hd₂).evalAt_def, div_mul_cancel₀ _ ht_sub]
  · simp [(cotasParam d₁ d₂ hd₁ hd₂).evalAt_def, div_mul_cancel₀ _ ht_sub]

/-- **Example `\label{ex:cotas}` (`X(P)`)**: the image `X(P)` of `cotasParam d₁ d₂ hd₁ hd₂` is
`{x ∈ ℂ² | x₀^{d₁} - x₁^{d₂} + 1 = 0 ∧ x₀^{d₁} ≠ 1}` (L768–771). -/
theorem cotasParam_XP_eq (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (cotasParam d₁ d₂ hd₁ hd₂).XP =
      {x : Fin 2 → ℂ | x 0 ^ d₁ - x 1 ^ d₂ + 1 = 0 ∧ x 0 ^ d₁ ≠ 1} := by
  ext x
  rw [(cotasParam d₁ d₂ hd₁ hd₂).XP_def]
  change (∃ t₀ δ, _) ↔ x 0 ^ d₁ - x 1 ^ d₂ + 1 = 0 ∧ x 0 ^ d₁ ≠ 1
  constructor
  · rintro ⟨t₀, δ, hE, hq, rfl⟩
    have ht_sub : t₀ - 1 ≠ 0 := by simpa using hq 0
    have ht : t₀ ≠ 1 := sub_ne_zero.mp ht_sub
    obtain ⟨heq0, heq1⟩ := cotas_spec_relations hd₁ hd₂ (hE 0) (hE 1) ht
      (cotas_delta_eq_evalAt_mul d₁ d₂ hd₁ hd₂ δ ht 0)
      (cotas_delta_eq_evalAt_mul d₁ d₂ hd₁ hd₂ δ ht 1)
    refine ⟨mul_right_cancel₀ ht_sub ?_, fun h1 ↦ ?_⟩
    · set y := (cotasParam d₁ d₂ hd₁ hd₂).evalAt t₀ δ
      calc (y 0 ^ d₁ - y 1 ^ d₂ + 1) * (t₀ - 1)
          = y 0 ^ d₁ * (t₀ - 1) - y 1 ^ d₂ * (t₀ - 1) + (t₀ - 1) := by ring
        _ = t₀ - (2 * t₀ - 1) + (t₀ - 1) := by rw [heq0, heq1]
        _ = 0 * (t₀ - 1) := by ring
    · rw [h1, one_mul] at heq0; exact one_ne_zero (by linear_combination -heq0)
  · rintro ⟨hcurve, hx1⟩
    have hsub : x 0 ^ d₁ - 1 ≠ 0 := sub_ne_zero.mpr hx1
    let t₀ : ℂ := x 0 ^ d₁ / (x 0 ^ d₁ - 1)
    have ht_sub : t₀ - 1 = 1 / (x 0 ^ d₁ - 1) := by dsimp only [t₀]; field_simp [hsub]; ring
    have ht_ne : t₀ - 1 ≠ 0 := by rw [ht_sub]; exact div_ne_zero one_ne_zero hsub
    let δ : Fin 2 → ℂ := ![x 0 * (t₀ - 1), x 1 * (t₀ - 1)]
    have hx0_rel : x 0 ^ d₁ * (t₀ - 1) = t₀ := by rw [ht_sub, mul_one_div]
    have hx1_rel : x 1 ^ d₂ * (t₀ - 1) = 2 * t₀ - 1 := by
      have hx1_pow : x 1 ^ d₂ = x 0 ^ d₁ + 1 := by linear_combination -hcurve
      rw [hx1_pow, ht_sub]; dsimp only [t₀]; field_simp [hsub]; ring
    refine ⟨t₀, δ, fun i ↦ ?_, fun _ ↦ by simpa using ht_ne, funext fun j ↦ ?_⟩
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · rw [(cotasTower d₁ d₂ hd₁ hd₂).E_def, cotasTower_e_zero, cotasTower_g_zero]
        simp only [δ, map_sub, map_mul, map_pow, map_one, aeval_X, TowerVar.elim_delta,
          TowerVar.elim_t, Matrix.cons_val_zero, sub_eq_zero]
        rw [mul_pow, ← mul_pow_pred hd₁ (t₀ - 1), ← mul_assoc, hx0_rel]
      · rw [(cotasTower d₁ d₂ hd₁ hd₂).E_def, cotasTower_e_one, cotasTower_g_one]
        simp only [δ, map_sub, map_mul, map_pow, map_one, map_ofNat, aeval_X, TowerVar.elim_delta,
          TowerVar.elim_t, Matrix.cons_val_one, Matrix.cons_val_zero, sub_eq_zero]
        rw [mul_pow, ← mul_pow_pred hd₂ (t₀ - 1), ← mul_assoc, hx1_rel]
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · simp [(cotasParam d₁ d₂ hd₁ hd₂).evalAt_def, δ, mul_div_cancel_right₀ _ ht_ne]
      · simp [(cotasParam d₁ d₂ hd₁ hd₂).evalAt_def, δ, mul_div_cancel_right₀ _ ht_ne]

private lemma roots_pow_eq_finset {d : ℕ} (hd : 0 < d) {a α : ℂ} (ha : a ≠ 0) (hα : α ^ d = a) :
    {z : ℂ | z ^ d = a} = ↑(Finset.univ.image fun r : Fin d ↦ rootOfUnity d ^ r.1 * α) ∧
    Function.Injective (fun r : Fin d ↦ rootOfUnity d ^ r.1 * α) := by
  have hα0 : α ≠ 0 := fun h0 ↦ ha (by rw [← hα, h0, zero_pow hd.ne'])
  have hinj : Function.Injective (fun r : Fin d ↦ rootOfUnity d ^ r.1 * α) := by
    intro r₁ r₂ heq
    have hpow : rootOfUnity d ^ r₁.1 = rootOfUnity d ^ r₂.1 := mul_right_cancel₀ hα0 heq
    wlog hle : r₁.1 ≤ r₂.1 generalizing r₁ r₂
    · exact (this heq.symm hpow.symm (le_of_not_ge hle)).symm
    have hdiff : rootOfUnity d ^ (r₂.1 - r₁.1) = 1 :=
      mul_left_cancel₀ (pow_ne_zero _ (rootOfUnity_ne_zero d))
        (by rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hpow])
    have hzero : r₂.1 - r₁.1 = 0 :=
      Nat.eq_zero_of_dvd_of_lt ((rootOfUnity_pow_eq_one_iff hd _).mp hdiff) (by omega)
    exact Fin.ext (by omega)
  let S : Finset ℂ := Finset.univ.image fun r : Fin d ↦ rootOfUnity d ^ r.1 * α
  have hScard : S.card = d := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let P : Polynomial ℂ := Polynomial.X ^ d - Polynomial.C a
  have hP_ne : P ≠ 0 := (Polynomial.monic_X_pow_sub_C a hd.ne').ne_zero
  have hP_deg : P.natDegree = d := Polynomial.natDegree_X_pow_sub_C (n := d) (a := a)
  have hS_sub : S ⊆ P.roots.toFinset := fun z hz ↦ by
    obtain ⟨r, -, rfl⟩ := Finset.mem_image.mp hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
    rw [mul_pow, ← pow_mul, mul_comm r.1 d, pow_mul, rootOfUnity_pow_self hd.ne', one_pow,
      one_mul, hα, sub_self]
  have hS_eq : S = P.roots.toFinset := Finset.eq_of_subset_of_card_le hS_sub <| by
    calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' P
      _ = S.card := by rw [hP_deg, hScard]
  refine ⟨?_, hinj⟩
  ext z
  change z ^ d = a ↔ z ∈ S
  rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
  simp [P, sub_eq_zero]

private noncomputable def fin2ToPolyPoly :
    MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] Polynomial (Polynomial ℂ) :=
  AlgEquiv.ofAlgHom
    (aeval ![Polynomial.C Polynomial.X, Polynomial.X])
    (Polynomial.aevalTower (Polynomial.aeval (X (0 : Fin 2))) (X (1 : Fin 2)))
    (by
      apply Polynomial.algHom_ext'
      · apply Polynomial.algHom_ext; simp
      · simp)
    (by apply MvPolynomial.algHom_ext; intro j; fin_cases j <;> simp)

private lemma eval_fin2ToPolyPoly (f : MvPolynomial (Fin 2) ℂ) (a b : ℂ) :
    ((fin2ToPolyPoly f).map (Polynomial.evalRingHom a)).eval b = aeval ![a, b] f := by
  have hcomp :
      ((Polynomial.evalRingHom b).comp
          (Polynomial.mapRingHom (Polynomial.evalRingHom a))).comp fin2ToPolyPoly.toRingHom =
        (aeval (R := ℂ) (![a, b] : Fin 2 → ℂ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [fin2ToPolyPoly]
    · intro j; fin_cases j <;> simp [fin2ToPolyPoly]
  exact RingHom.congr_fun hcomp f

/-- **Example `\label{ex:cotas}` (`\overline{X(P)}`)**: the Zariski closure `\overline{X(P)}` of
`cotasParam d₁ d₂ hd₁ hd₂` is the affine curve `{x ∈ ℂ² | x₀^{d₁} - x₁^{d₂} + 1 = 0}` (L768). -/
theorem cotasParam_XPBar_eq (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (cotasParam d₁ d₂ hd₁ hd₂).XPBar =
      {x : Fin 2 → ℂ | x 0 ^ d₁ - x 1 ^ d₂ + 1 = 0} := by
  set C := {x : Fin 2 → ℂ | x 0 ^ d₁ - x 1 ^ d₂ + 1 = 0}
  have hC_zl : C = MvPolynomial.zeroLocus ℂ
      (Ideal.span {(X (0 : Fin 2) ^ d₁ - X (1 : Fin 2) ^ d₂ + 1 : MvPolynomial (Fin 2) ℂ)}) := by
    ext x; simp [C, MvPolynomial.zeroLocus_span]
  refine Set.Subset.antisymm ?_ ?_
  · rw [(cotasParam d₁ d₂ hd₁ hd₂).XPBar_def, hC_zl, MvPolynomial.zariskiClosure_le_zeroLocus_iff,
      ← hC_zl, cotasParam_XP_eq]
    exact fun _ hx ↦ hx.1
  · intro x hx
    rw [(cotasParam d₁ d₂ hd₁ hd₂).XPBar_def, MvPolynomial.mem_zariskiClosure_iff]
    intro f hf
    let F : Polynomial (Polynomial ℂ) := fin2ToPolyPoly f
    let M : Polynomial (Polynomial ℂ) := Polynomial.X ^ d₂ - Polynomial.C (Polynomial.X ^ d₁ + 1)
    have hM_mon : M.Monic := Polynomial.monic_X_pow_sub_C _ hd₂.ne'
    have hM_deg : M.degree = (d₂ : WithBot ℕ) := Polynomial.degree_X_pow_sub_C hd₂ _
    let R : Polynomial (Polynomial ℂ) := F %ₘ M
    have hdiv : R + M * (F /ₘ M) = F := Polynomial.modByMonic_add_div F M
    have hR_deg : R.degree < (d₂ : WithBot ℕ) :=
      (Polynomial.degree_modByMonic_lt F hM_mon).trans_eq hM_deg
    have hR_zero : R = 0 := by
      have hRa_zero : ∀ k : ℕ, R.map (Polynomial.evalRingHom (k + 2 : ℂ)) = 0 := fun k ↦ by
        set a : ℂ := (k + 2 : ℂ)
        have hnat_ge : 2 ≤ (k + 2) ^ d₁ :=
          (pow_one 2).symm.le.trans ((Nat.pow_le_pow_right (by norm_num) hd₁).trans
            (Nat.pow_le_pow_left (by omega) d₁))
        have ha_ne1 : a ^ d₁ ≠ 1 := fun h1 ↦ by
          have := Nat.cast_injective (R := ℂ)
            (by simpa [a] using h1 : (((k + 2 : ℕ) ^ d₁ : ℕ) : ℂ) = (1 : ℕ))
          omega
        have ha_add_ne0 : a ^ d₁ + 1 ≠ 0 := fun h0 ↦ by
          have := Nat.cast_injective (R := ℂ)
            (by simpa [a] using h0 : (((k + 2 : ℕ) ^ d₁ + 1 : ℕ) : ℂ) = (0 : ℕ))
          omega
        obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (a ^ d₁ + 1) hd₂
        obtain ⟨hS_eq, hinj⟩ := roots_pow_eq_finset hd₂ ha_add_ne0 hα
        set Ra := R.map (Polynomial.evalRingHom a)
        by_contra hRa_ne
        let S : Finset ℂ := Finset.univ.image fun r : Fin d₂ ↦ rootOfUnity d₂ ^ r.1 * α
        have hS_sub : S ⊆ Ra.roots.toFinset := fun b hb ↦ by
          have hb_pow : b ^ d₂ = a ^ d₁ + 1 := by
            have : b ∈ ({z : ℂ | z ^ d₂ = a ^ d₁ + 1} : Set ℂ) := by rw [hS_eq]; exact hb
            exact this
          have hab_XP : ![a, b] ∈ (cotasParam d₁ d₂ hd₁ hd₂).XP := by
            rw [cotasParam_XP_eq]; exact ⟨by simp [hb_pow], ha_ne1⟩
          have hF_ab : (F.map (Polynomial.evalRingHom a)).eval b = 0 := by
            rw [eval_fin2ToPolyPoly]; exact hf _ hab_XP
          have hM_ab : (M.map (Polynomial.evalRingHom a)).eval b = 0 := by simp [M, hb_pow]
          have hev := congrArg (fun P ↦ (P.map (Polynomial.evalRingHom a)).eval b) hdiv
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hRa_ne, Polynomial.IsRoot.def]
          simpa [Ra, Polynomial.map_add, Polynomial.map_mul, hM_ab, hF_ab] using hev
        have hScard : S.card = d₂ := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
        have hle_deg : d₂ ≤ Ra.natDegree :=
          hScard.symm.le.trans ((Finset.card_le_card hS_sub).trans
            ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' Ra)))
        have hlt_deg : (Ra.natDegree : WithBot ℕ) < (d₂ : WithBot ℕ) :=
          (Polynomial.degree_eq_natDegree hRa_ne).symm.trans_lt
            (Polynomial.degree_map_le.trans_lt hR_deg)
        exact (Nat.cast_lt.mp hlt_deg).not_ge hle_deg
      refine AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_)
      rw [Polynomial.coeff_zero]
      by_contra hcj_ne
      have hinf : (Set.range fun k : ℕ ↦ (k + 2 : ℂ)).Infinite :=
        Set.infinite_range_of_injective fun k₁ k₂ heq ↦ by
          have := Nat.cast_injective
            (by simpa using heq : ((k₁ + 2 : ℕ) : ℂ) = ((k₂ + 2 : ℕ) : ℂ))
          omega
      obtain ⟨w, ⟨k, rfl⟩, hw_nmem⟩ := hinf.exists_notMem_finset (R.coeff j).roots.toFinset
      apply hw_nmem
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hcj_ne, Polynomial.IsRoot.def]
      simpa using congrArg (fun P : Polynomial ℂ ↦ P.coeff j) (hRa_zero k)
    have hxy : ![x 0, x 1] = x := by funext j; fin_cases j <;> rfl
    rw [← hxy, ← eval_fin2ToPolyPoly]
    change (F.map (Polynomial.evalRingHom (x 0))).eval (x 1) = 0
    have hMx : (M.map (Polynomial.evalRingHom (x 0))).eval (x 1) = 0 := by
      have hx_eq : x 1 ^ d₂ = x 0 ^ d₁ + 1 := by
        change x 0 ^ d₁ - x 1 ^ d₂ + 1 = 0 at hx; linear_combination -hx
      simp [M, hx_eq]
    rw [← hdiv, hR_zero, zero_add, Polynomial.map_mul, Polynomial.eval_mul, hMx, zero_mul]

/-- **Example `\label{ex:cotas}` (missing points)**: the missing points of
`cotasParam d₁ d₂ hd₁ hd₂` are `{x ∈ ℂ² | x₀^{d₁} = 1 ∧ x₁^{d₂} = 2}` (L771). -/
theorem cotasParam_missingPoints_eq (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (cotasParam d₁ d₂ hd₁ hd₂).missingPoints =
      {x : Fin 2 → ℂ | x 0 ^ d₁ = 1 ∧ x 1 ^ d₂ = 2} := by
  ext x
  rw [(cotasParam d₁ d₂ hd₁ hd₂).missingPoints_def, cotasParam_XPBar_eq, cotasParam_XP_eq]
  change (x 0 ^ d₁ - x 1 ^ d₂ + 1 = 0 ∧ ¬ (x 0 ^ d₁ - x 1 ^ d₂ + 1 = 0 ∧ x 0 ^ d₁ ≠ 1)) ↔
    x 0 ^ d₁ = 1 ∧ x 1 ^ d₂ = 2
  simp only [not_and, Classical.not_not]
  exact ⟨fun ⟨hc, h1⟩ ↦ ⟨h1 hc, by linear_combination h1 hc - hc⟩,
    fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0 - h1, fun _ ↦ h0⟩⟩

/-- **Example `\label{ex:cotas}` (sharp missing-point count)**: `cotasParam d₁ d₂ hd₁ hd₂` has
exact missing-point cardinality `d₁ * d₂` (L771–772), establishing sharpness of the bounds in
Remarks `\label{rem:cota1}` and `\label{rem:cota1bis}`. -/
theorem cotasParam_ncard_missingPoints (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (cotasParam d₁ d₂ hd₁ hd₂).missingPoints.ncard = d₁ * d₂ := by
  classical
  obtain ⟨hS1_eq, hinj1⟩ := roots_pow_eq_finset hd₁ one_ne_zero (one_pow d₁)
  obtain ⟨α₂, hα₂⟩ := IsAlgClosed.exists_pow_nat_eq (2 : ℂ) hd₂
  obtain ⟨hS2_eq, hinj2⟩ := roots_pow_eq_finset hd₂ two_ne_zero hα₂
  let S₁ : Finset ℂ := Finset.univ.image fun r : Fin d₁ ↦ rootOfUnity d₁ ^ r.1 * 1
  let S₂ : Finset ℂ := Finset.univ.image fun r : Fin d₂ ↦ rootOfUnity d₂ ^ r.1 * α₂
  let box : Finset (Fin 2 → ℂ) := Fintype.piFinset ![S₁, S₂]
  have hmiss_eq : (cotasParam d₁ d₂ hd₁ hd₂).missingPoints = (box : Set (Fin 2 → ℂ)) := by
    rw [cotasParam_missingPoints_eq]
    ext x
    simp only [box, Finset.mem_coe, Fintype.mem_piFinset]
    change (x 0 ^ d₁ = 1 ∧ x 1 ^ d₂ = 2) ↔ ∀ i : Fin 2, x i ∈ (![S₁, S₂] : Fin 2 → Finset ℂ) i
    constructor
    · rintro ⟨hx0, hx1⟩ j
      obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
      · change x 0 ∈ (S₁ : Set ℂ); rw [← hS1_eq]; exact hx0
      · change x 1 ∈ (S₂ : Set ℂ); rw [← hS2_eq]; exact hx1
    · intro h
      exact ⟨by have h0 : x 0 ∈ (S₁ : Set ℂ) := h 0; rwa [← hS1_eq] at h0,
        by have h1 : x 1 ∈ (S₂ : Set ℂ) := h 1; rwa [← hS2_eq] at h1⟩
  have hb0 : (![S₁, S₂] : Fin 2 → Finset ℂ) 0 = S₁ := rfl
  have hb1 : (![S₁, S₂] : Fin 2 → Finset ℂ) 1 = S₂ := rfl
  rw [hmiss_eq, Set.ncard_coe_finset, Fintype.card_piFinset, Fin.prod_univ_two, hb0, hb1,
    Finset.card_image_of_injective _ hinj1, Finset.card_image_of_injective _ hinj2,
    Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]

/-- Explicit elimination polynomials `F₀(x, t) = (x^{d₁} - 1)t - x^{d₁} ∈ apXiTIdeal 0` and
`F₁(y, t) = (y^{d₂} - 2)t - y^{d₂} + 1 ∈ apXiTIdeal 1` from Example `\label{ex:cotas}`
(L769–770). -/
theorem cotasParam_F_mem_apXiTIdeal (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    Polynomial.C (Polynomial.X ^ d₁ - 1) * Polynomial.X - Polynomial.C (Polynomial.X ^ d₁) ∈
      (cotasParam d₁ d₂ hd₁ hd₂).apXiTIdeal 0 ∧
    Polynomial.C (Polynomial.X ^ d₂ - 2) * Polynomial.X - Polynomial.C (Polynomial.X ^ d₂ - 1) ∈
      (cotasParam d₁ d₂ hd₁ hd₂).apXiTIdeal 1 := by
  have hmem_of_dp (i : Fin 2) (F : Polynomial (Polynomial ℂ))
      (hdp : ∀ pt ∈ (cotasParam d₁ d₂ hd₁ hd₂).DP,
        (F.map (Polynomial.evalRingHom (pt (some (Sum.inr i))))).eval
          (pt (some (Sum.inl .t))) = 0) :
      F ∈ (cotasParam d₁ d₂ hd₁ hd₂).apXiTIdeal i := by
    rw [(cotasParam d₁ d₂ hd₁ hd₂).apXiTIdeal_def, Ideal.mem_comap,
      (cotasParam d₁ d₂ hd₁ hd₂).vanishingIdeal_AP_eq_comap, Ideal.mem_comap,
      MvPolynomial.mem_vanishingIdeal_iff]
    intro pt hpt
    rw [aeval_rename, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_apXiTEmbed]
    exact hdp pt hpt
  have hpt_rels : ∀ pt ∈ (cotasParam d₁ d₂ hd₁ hd₂).DP,
      pt (some (Sum.inr 0)) ^ d₁ * (pt (some (Sum.inl .t)) - 1) = pt (some (Sum.inl .t)) ∧
      pt (some (Sum.inr 1)) ^ d₂ * (pt (some (Sum.inl .t)) - 1) =
        2 * pt (some (Sum.inl .t)) - 1 := fun pt hpt ↦ by
    obtain ⟨hz, hE, hpq⟩ := ((cotasParam d₁ d₂ hd₁ hd₂).mem_DP_iff pt).mp hpt
    let t₀ := pt (some (Sum.inl .t))
    let δ : Fin 2 → ℂ := fun k ↦ pt (some (Sum.inl (.delta k)))
    let x : Fin 2 → ℂ := fun j ↦ pt (some (Sum.inr j))
    have hv : TowerVar.elim t₀ δ = fun v ↦ pt (some (Sum.inl v)) := by funext v; cases v <;> rfl
    have hlcm : aeval (TowerVar.elim t₀ δ) (cotasParam d₁ d₂ hd₁ hd₂).towerLcm ≠ 0 := fun h0 ↦ by
      rw [← hv, h0, mul_zero, zero_sub] at hz; exact one_ne_zero (neg_eq_zero.mp hz)
    have hq0 := ((cotasParam d₁ d₂ hd₁ hd₂).aeval_towerLcm_ne_zero_iff _).mp hlcm 0
    have ht : t₀ ≠ 1 := sub_ne_zero.mp (by simpa using hq0)
    have hx0 : δ 0 = x 0 * (t₀ - 1) := by
      have h0 := hpq 0; rw [← hv] at h0; simpa [sub_eq_zero] using h0
    have hx1 : δ 1 = x 1 * (t₀ - 1) := by
      have h1 := hpq 1; rw [← hv] at h1; simpa [sub_eq_zero] using h1
    exact cotas_spec_relations hd₁ hd₂ (by rw [hv]; exact hE 0) (by rw [hv]; exact hE 1) ht hx0 hx1
  refine ⟨hmem_of_dp 0 _ fun pt hpt ↦ ?_, hmem_of_dp 1 _ fun pt hpt ↦ ?_⟩
  · obtain ⟨hr0, -⟩ := hpt_rels pt hpt
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
    linear_combination hr0
  · obtain ⟨-, hr1⟩ := hpt_rels pt hpt
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_ofNat]
    linear_combination hr1

/-- **Example `\label{ex:cotas}` (`\pi(AP) = X(P)`, L773)**: because
`F₀(x₀, t) = (x₀^{d₁} - 1)t - x₀^{d₁} ∈ apXiTIdeal 0` evaluates to `-1 ≠ 0` at `t = 1`, no point
of `AP` has coordinate `t = 1`, so `projAP` equals `XP`. -/
theorem cotasParam_projAP_eq_XP (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (cotasParam d₁ d₂ hd₁ hd₂).projAP = (cotasParam d₁ d₂ hd₁ hd₂).XP := by
  refine Set.Subset.antisymm ?_ (cotasParam d₁ d₂ hd₁ hd₂).XP_subset_projAP
  rintro x ⟨y, hyAP, rfl⟩
  obtain ⟨hF0, -⟩ := cotasParam_F_mem_apXiTIdeal d₁ d₂ hd₁ hd₂
  rw [(cotasParam d₁ d₂ hd₁ hd₂).apXiTIdeal_def, Ideal.mem_comap] at hF0
  have hevF0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hF0) y hyAP
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_apXiTEmbed] at hevF0
  set t₀ : ℂ := y (Sum.inl .t)
  set δ : Fin 2 → ℂ := fun i ↦ y (Sum.inl (.delta i))
  have ht1 : t₀ ≠ 1 := fun ht ↦ by
    rw [ht] at hevF0
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one] at hevF0
    ring_nf at hevF0
    exact one_ne_zero (neg_eq_zero.mp hevF0)
  obtain ⟨hE_y, hpq_y⟩ := aeval_E_and_pq_of_mem_AP (cotasParam d₁ d₂ hd₁ hd₂) hyAP
  have hv : TowerVar.elim t₀ δ = fun v ↦ y (Sum.inl v) := by funext v; cases v <;> rfl
  have hq : ∀ j : Fin 2, aeval (TowerVar.elim t₀ δ) ((cotasParam d₁ d₂ hd₁ hd₂).q j) ≠ 0 :=
    fun _ ↦ by simpa [sub_ne_zero] using ht1
  refine ⟨t₀, δ, fun k ↦ by rw [hv]; exact hE_y k, hq, funext fun j ↦ ?_⟩
  rw [(cotasParam d₁ d₂ hd₁ hd₂).evalAt_def, div_eq_iff (hq j), hv]
  exact sub_eq_zero.mp (hpq_y j)

/-- **Remark `\label{rem:cota1bis}` sharpness**: for `cotasTower d₁ d₂ hd₁ hd₂`, the product
`∏ i, max(eᵢ, totalDegree gᵢ)` equals `d₁ * d₂`, matching `missingPoints.ncard`. -/
theorem cotasTower_prod_max_e_totalDegree (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) :
    (∏ i : Fin 2,
      max ((cotasTower d₁ d₂ hd₁ hd₂).e i) ((cotasTower d₁ d₂ hd₁ hd₂).g i).totalDegree) =
      d₁ * d₂ := by
  have htot_lift (p : Polynomial ℂ) : (liftTPoly 2 p).totalDegree ≤ p.natDegree := by
    rw [liftTPoly_def, Polynomial.aeval_eq_sum_range]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
    rw [Algebra.smul_def]
    change (C (p.coeff k) * X (.t : TowerVar 2) ^ k).totalDegree ≤ p.natDegree
    rw [C_mul_X_pow_eq_monomial]
    exact (totalDegree_monomial_le _ _).trans
      (by simpa [Finsupp.degree_single] using Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hdeg_X_sub_one : (Polynomial.X - 1 : Polynomial ℂ).natDegree = 1 := by compute_degree!
  have hg0_le : ((cotasTower d₁ d₂ hd₁ hd₂).g 0).totalDegree ≤ d₁ := by
    have hg0 : (cotasTower d₁ d₂ hd₁ hd₂).g 0 =
        liftTPoly 2 (Polynomial.X * (Polynomial.X - 1) ^ (d₁ - 1)) := rfl
    rw [hg0]
    refine (htot_lift _).trans (Polynomial.natDegree_mul_le.trans ?_)
    have hpow : ((Polynomial.X - 1 : Polynomial ℂ) ^ (d₁ - 1)).natDegree ≤ d₁ - 1 :=
      Polynomial.natDegree_pow_le.trans (by rw [hdeg_X_sub_one, mul_one])
    have hx : (Polynomial.X : Polynomial ℂ).natDegree = 1 := Polynomial.natDegree_X
    omega
  have hg1_le : ((cotasTower d₁ d₂ hd₁ hd₂).g 1).totalDegree ≤ d₂ := by
    have hg1 : (cotasTower d₁ d₂ hd₁ hd₂).g 1 =
        liftTPoly 2 ((2 * Polynomial.X - 1) * (Polynomial.X - 1) ^ (d₂ - 1)) := rfl
    rw [hg1]
    refine (htot_lift _).trans (Polynomial.natDegree_mul_le.trans ?_)
    have hlin : (2 * Polynomial.X - 1 : Polynomial ℂ).natDegree ≤ 1 := by compute_degree!
    have hpow : ((Polynomial.X - 1 : Polynomial ℂ) ^ (d₂ - 1)).natDegree ≤ d₂ - 1 :=
      Polynomial.natDegree_pow_le.trans (by rw [hdeg_X_sub_one, mul_one])
    omega
  rw [Fin.prod_univ_two, cotasTower_e_zero, cotasTower_e_one,
    max_eq_left hg0_le, max_eq_left hg1_le]

/-- **Remark L776–778 (properness / unique parameter recovery)**: if `(t₁, δ₁)` and `(t₂, δ₂)`
are valid specializations of `cotasTower d₁ d₂ hd₁ hd₂` (`t₁ ≠ 1`, `t₂ ≠ 1`) yielding the same
point on the curve (`evalAt t₁ δ₁ = evalAt t₂ δ₂`), then `t₁ = t₂` and `δ₁ = δ₂`. -/
theorem cotasParam_unique_t_of_evalAt (d₁ d₂ : ℕ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    {t₁ t₂ : ℂ} {δ₁ δ₂ : Fin 2 → ℂ}
    (hE₁ : ∀ i : Fin 2, aeval (TowerVar.elim t₁ δ₁) ((cotasTower d₁ d₂ hd₁ hd₂).E i) = 0)
    (hE₂ : ∀ i : Fin 2, aeval (TowerVar.elim t₂ δ₂) ((cotasTower d₁ d₂ hd₁ hd₂).E i) = 0)
    (ht₁ : t₁ ≠ 1) (ht₂ : t₂ ≠ 1)
    (heval : (cotasParam d₁ d₂ hd₁ hd₂).evalAt t₁ δ₁ =
      (cotasParam d₁ d₂ hd₁ hd₂).evalAt t₂ δ₂) :
    t₁ = t₂ ∧ δ₁ = δ₂ := by
  set x : Fin 2 → ℂ := (cotasParam d₁ d₂ hd₁ hd₂).evalAt t₁ δ₁
  have hδ₁ (j : Fin 2) : δ₁ j = x j * (t₁ - 1) :=
    cotas_delta_eq_evalAt_mul d₁ d₂ hd₁ hd₂ δ₁ ht₁ j
  have hδ₂ (j : Fin 2) : δ₂ j = x j * (t₂ - 1) := by
    rw [show x j = (cotasParam d₁ d₂ hd₁ hd₂).evalAt t₂ δ₂ j from congrFun heval j]
    exact cotas_delta_eq_evalAt_mul d₁ d₂ hd₁ hd₂ δ₂ ht₂ j
  obtain ⟨hr₁, -⟩ := cotas_spec_relations hd₁ hd₂ (hE₁ 0) (hE₁ 1) ht₁ (hδ₁ 0) (hδ₁ 1)
  obtain ⟨hr₂, -⟩ := cotas_spec_relations hd₁ hd₂ (hE₂ 0) (hE₂ 1) ht₂ (hδ₂ 0) (hδ₂ 1)
  have hx0_ne1 : x 0 ^ d₁ - 1 ≠ 0 := fun h0 ↦ by
    rw [sub_eq_zero.mp h0, one_mul] at hr₁
    exact one_ne_zero (by linear_combination -hr₁)
  have ht_eq : t₁ = t₂ := mul_left_cancel₀ hx0_ne1 (by linear_combination hr₁ - hr₂)
  exact ⟨ht_eq, funext fun j ↦ by rw [hδ₁ j, hδ₂ j, ht_eq]⟩

end CotasExample

end

end Papers.arxiv_2303_00368
