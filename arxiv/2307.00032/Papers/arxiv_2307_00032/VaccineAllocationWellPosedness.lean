module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samarth Gupta, Saurabh Amin, "Uncertainty
   Informed Optimal Resource Allocation with Gaussian Process based Bayesian Inference",
   arXiv:2307.00032 (v1), https://arxiv.org/abs/2307.00032. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00032.VaccineAllocationDefs

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Well-Posedness, Barrier Invariance, and Repaired Feasibility of Vaccine Allocation

Global well-posedness, simplex invariance, and repaired feasibility characterization for the
multi-population SEIRM and SEPIHRM vaccine allocation problems (`arXiv:2307.00032v1`).

## Main declarations

- `seirmSusceptibleBarrier`, `IsSEIRMSupplyAdequate`, `existsUnique_seirm_sol_on_Icc`, `seirmTraj`,
  `existsUnique_seirm_noVaccine_sol_on_Icc`
- `IsStochSEIRMFeasible`, `isStochSEIRMFeasible_iff_isBudgetFeasiblePolicy`,
  `IsNominalSEIRMFeasible`, `isNominalSEIRMFeasible_iff_isBudgetFeasiblePolicy`
- `sepihrmSusceptibleBarrier`, `IsSEPIHRMSupplyAdequate`, `existsUnique_sepihrm_sol_on_Icc`,
  `sepihrmTraj`, `existsUnique_sepihrm_noVaccine_sol_on_Icc`, `IsStochSEPIHRMFeasible`,
  `isStochSEPIHRMFeasible_iff_isBudgetFeasiblePolicy`, `sum_sepihrmPrinted_sol_eq_add`,
  `sum_sepihrmPrinted_sol_gt`, `sepihrmPrintedInit`, `sepihrmPrintedSol`,
  `sepihrmPrintedSol_hasDerivAt`, `sepihrmPrinted_mass_growth_witness`
- `benchmarkPop3`, `benchmarkPop3Init`, `benchmarkPop3Policy`, `benchmarkPop3_nonvacuity`

## Source correspondence

- `opt_vacc_alloc.tex`, Section 5 (`sec:vacc_allocation`): `eq:seirm`
  (`seirmSusceptibleBarrier`, `IsSEIRMSupplyAdequate`, `existsUnique_seirm_sol_on_Icc`,
  `seirmTraj`, `existsUnique_seirm_noVaccine_sol_on_Icc`); `eq:opt_prob_nom`,
  `eq:opt_prob_stoc`, and Theorem 5.2 (`th:feasibiltiy`: `IsStochSEIRMFeasible`,
  `isStochSEIRMFeasible_iff_isBudgetFeasiblePolicy`, `IsNominalSEIRMFeasible`,
  `isNominalSEIRMFeasible_iff_isBudgetFeasiblePolicy`).
- `supplement_icml.tex`, Section 8 (`si_sec:sepihr_modelling`):
  `sepihrmSusceptibleBarrier`, `IsSEPIHRMSupplyAdequate`, `existsUnique_sepihrm_sol_on_Icc`,
  `sepihrmTraj`, `IsStochSEPIHRMFeasible`, `isStochSEPIHRMFeasible_iff_isBudgetFeasiblePolicy`,
  `sum_sepihrmPrinted_sol_eq_add`, `sum_sepihrmPrinted_sol_gt`, `sepihrmPrintedSol_hasDerivAt`,
  `sepihrmPrinted_mass_growth_witness`.

## Formalization notes

- **Susceptible supply condition in Theorem 5.2 (`th:feasibiltiy`, `arXiv:2307.00032v1`,
  `opt_vacc_alloc.tex:125–142`)**: in `eq:seirm`, $\dot{S}_k(t)$ subtracts $-\eta V_k(t)$
  independently of $S_k(t)$, so simplex nonnegativity requires sufficient susceptible stock;
  `IsSEIRMSupplyAdequate` supplies the explicit exponential-linear lower barrier under which
  `isStochSEIRMFeasible_iff_isBudgetFeasiblePolicy` and
  `isNominalSEIRMFeasible_iff_isBudgetFeasiblePolicy` hold.
- **Printed SEPIHRM mass growth (`arXiv:2307.00032v1`, `supplement_icml.tex:281,309,348`)**:
  `sum_sepihrmPrinted_sol_eq_add` and `sum_sepihrmPrinted_sol_gt` prove linear mass drift
  $+\eta v t$ for `sepihrmFieldPrinted`, while `existsUnique_sepihrm_sol_on_Icc` proves simplex
  invariance for the mass-conserving `sepihrmField`.
-/

public section

open Function Metric Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2307_00032

section PrivateHelpers

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
private lemma fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> simp
private lemma fin7_cases (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by fin_cases i <;> simp

private lemma abs_coord_sub_le {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) (i : ι) :
    |x i - y i| ≤ ‖x - y‖ := by
  simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) i

private lemma lipschitzOnWith_of_coord_le {ι : Type*} [Fintype ι]
    {S : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {C : ℝ}
    (hC : 0 ≤ C) (hf : ∀ x ∈ S, ∀ y ∈ S, ∀ i : ι, |(f x - f y) i| ≤ C * ‖x - y‖) :
    LipschitzOnWith ⟨(Fintype.card ι : ℝ) * C, mul_nonneg (Nat.cast_nonneg _) hC⟩ f S := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  change ‖f x - f y‖ ≤ (Fintype.card ι : ℝ) * C * ‖x - y‖
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq]
  have hcard : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hp
    · simp [h0]
    · have : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.one_le_cast.mpr hp; nlinarith
  have hsum : ∑ i : ι, ((f x - f y) i) ^ 2 ≤ (Fintype.card ι : ℝ) * (C * ‖x - y‖) ^ 2 := by
    calc ∑ i : ι, ((f x - f y) i) ^ 2
      _ ≤ ∑ _i : ι, (C * ‖x - y‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs ((f x - f y) i)]
          exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hf x hx y hy i)
      _ = (Fintype.card ι : ℝ) * (C * ‖x - y‖) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact hsum.trans <| (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)).trans_eq (by ring)

private lemma abs_sub_add3 {a b c x₁ x₂ x₃ y₁ y₂ y₃ D : ℝ}
    (h₁ : |x₁ - y₁| ≤ D) (h₂ : |x₂ - y₂| ≤ D) (h₃ : |x₃ - y₃| ≤ D) :
    |(a * x₁ + b * x₂ + c * x₃) - (a * y₁ + b * y₂ + c * y₃)| ≤ (|a| + |b| + |c|) * D := by
  rw [show (a * x₁ + b * x₂ + c * x₃) - (a * y₁ + b * y₂ + c * y₃) =
    a * (x₁ - y₁) + b * (x₂ - y₂) + c * (x₃ - y₃) by ring]
  refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans ?_
  simp only [abs_mul]; linarith [mul_le_mul_of_nonneg_left h₁ (abs_nonneg a),
    mul_le_mul_of_nonneg_left h₂ (abs_nonneg b), mul_le_mul_of_nonneg_left h₃ (abs_nonneg c)]

private lemma abs_sub_mul2 {a b x₁ x₂ y₁ y₂ D : ℝ} (h₁ : |x₁ - y₁| ≤ D) (h₂ : |x₂ - y₂| ≤ D) :
    |(a * x₁ - b * x₂) - (a * y₁ - b * y₂)| ≤ (|a| + |b|) * D := by
  simpa only [neg_mul, zero_mul, add_zero, abs_neg, abs_zero, ← sub_eq_add_neg] using
    abs_sub_add3 (b := -b) (c := 0) (x₃ := 0) (y₃ := 0) h₁ h₂
      (by simpa [sub_self] using (abs_nonneg _).trans h₁)

private lemma abs_sub_inf_sub {f₁ f₂ b x y D C₁ C₂ C : ℝ} (hf : |f₁ - f₂| ≤ C₁ * D)
    (hx : |x - y| ≤ D) (hb : |b| ≤ C₂) (hC : C₁ + C₂ ≤ C) (hD : 0 ≤ D) :
    |(f₁ - b * x) - (f₂ - b * y)| ≤ C * D := by
  rw [show (f₁ - b * x) - (f₂ - b * y) = (f₁ - f₂) - b * (x - y) by ring]
  refine (abs_sub _ _).trans ?_; rw [abs_mul]
  linarith [mul_le_mul hb hx (abs_nonneg _) ((abs_nonneg b).trans hb),
    mul_le_mul_of_nonneg_right hC hD]

private lemma abs_sum_mul_le {K : ℕ} (lam v : Fin K → ℝ) {B : ℝ} (hv : ∀ r, |v r| ≤ B) :
    |∑ r : Fin K, lam r * v r| ≤ (∑ r : Fin K, |lam r|) * B :=
  (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun r _ ↦ by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv r) (abs_nonneg _)).trans
      (Finset.sum_mul _ _ _).symm.le

private noncomputable def barrierFn {K : ℕ} (Λ S₀ rate : Fin K → ℝ) (k : Fin K) (t : ℝ) : ℝ :=
  Real.exp (-Λ k * t) * S₀ k - rate k * t

private lemma barrierFn_antitone {K : ℕ} {Λ S₀ rate : Fin K → ℝ}
    (hΛ : ∀ k, 0 ≤ Λ k) (hS₀ : ∀ k, 0 ≤ S₀ k) (hrate : ∀ k, 0 ≤ rate k) (k : Fin K) :
    Antitone (barrierFn Λ S₀ rate k) := fun s t hst ↦ by
  have hm₁ : Real.exp (-Λ k * t) * S₀ k ≤ Real.exp (-Λ k * s) * S₀ k :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith [hΛ k])) (hS₀ k)
  have hm₂ := mul_le_mul_of_nonneg_left hst (hrate k); dsimp only [barrierFn]; linarith

private lemma rate_le_barrierFn_of_adequate {K : ℕ} {Λ S₀ rate : Fin K → ℝ} {T : ℝ}
    (hΛ : ∀ k, 0 ≤ Λ k) (hS₀ : ∀ k, 0 ≤ S₀ k) (hrate : ∀ k, 0 ≤ rate k)
    (hAd : ∀ k, (1 + T) * rate k ≤ Real.exp (-Λ k * T) * S₀ k)
    {k : Fin K} {t : ℝ} (ht : t ∈ Icc 0 T) : rate k ≤ barrierFn Λ S₀ rate k t :=
  (show rate k ≤ barrierFn Λ S₀ rate k T by dsimp only [barrierFn]; linarith [hAd k]).trans
    (barrierFn_antitone hΛ hS₀ hrate k ht.2)

private lemma eq_add_mul_of_hasDerivAt_const {f : ℝ → ℝ} {c T : ℝ}
    (hf_c : ContinuousOn f (Icc 0 T)) (hf_d : ∀ t ∈ Ioo 0 T, HasDerivAt f c t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : f t = f 0 + c * t := by
  let g : ℝ → ℝ := fun s ↦ f s - c * s
  have hg_d : ∀ s ∈ interior (Icc 0 T), HasDerivWithinAt g 0 (interior (Icc 0 T)) s := fun s hs ↦ by
    rw [interior_Icc] at hs
    have hd := (hf_d s hs).sub (by simpa only [mul_one] using (hasDerivAt_id' s).const_mul c)
    rw [sub_self] at hd; exact hd.hasDerivWithinAt
  have hg_c : ContinuousOn g (Icc 0 T) := hf_c.sub (continuousOn_const.mul continuousOn_id)
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  have hg := le_antisymm (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hg_c hg_d
    (fun _ _ ↦ le_rfl) h0 ht ht.1) (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
    hg_c hg_d (fun _ _ ↦ le_rfl) h0 ht ht.1)
  dsimp only [g] at hg; linarith

private noncomputable def infForceTerm {K C : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η α : ℝ) (V : VaccinePolicy K) (idxS idxI : Fin C)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin K × Fin C)) (k : Fin K) : ℝ :=
  (onsetSigmoid (c₁ k) (c₂ k) t * α / N k) *
    (x (k, idxS) - η * V k t) * (∑ r : Fin K, lam r k * x (r, idxI))

private lemma abs_infForceTerm_sub_le {K C : ℕ} {N : Fin K → ℝ} (hN : ∀ k, 0 < N k)
    (lam : Fin K → Fin K → ℝ) (c₁ c₂ : Fin K → ℝ) (η α : ℝ) (V : VaccinePolicy K)
    (idxS idxI : Fin C) {t R Mv : ℝ} (hR : 0 ≤ R) (hMv : 0 ≤ Mv)
    (hV : ∀ k, |V k t| ≤ Mv) {x y : EuclideanSpace ℝ (Fin K × Fin C)}
    (hx : ∀ p, |x p| ≤ R) (hy : ∀ p, |y p| ≤ R) (k : Fin K) :
    |infForceTerm N lam c₁ c₂ η α V idxS idxI t x k -
        infForceTerm N lam c₁ c₂ η α V idxS idxI t y k| ≤
      (∑ j : Fin K, (|α| / N j) * ∑ r : Fin K, |lam r j|) * (2 * R + |η| * Mv) * ‖x - y‖ := by
  let S_lam : Fin K → ℝ := fun j ↦ ∑ r : Fin K, |lam r j|
  have hS_nn : ∀ j, 0 ≤ S_lam j := fun j ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hrew : infForceTerm N lam c₁ c₂ η α V idxS idxI t x k -
      infForceTerm N lam c₁ c₂ η α V idxS idxI t y k = (onsetSigmoid (c₁ k) (c₂ k) t * α / N k) *
        ((x (k, idxS) - y (k, idxS)) * (∑ r : Fin K, lam r k * x (r, idxI)) +
          (y (k, idxS) - η * V k t) * (∑ r : Fin K, lam r k * (x (r, idxI) - y (r, idxI)))) := by
    dsimp only [infForceTerm]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
  have ha : |onsetSigmoid (c₁ k) (c₂ k) t * α / N k| ≤ |α| / N k := by
    rw [abs_div, abs_of_pos (hN k), abs_mul, abs_of_nonneg (onsetSigmoid_nonneg _ _ _)]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_left (abs_nonneg α) (onsetSigmoid_le_one _ _ _)) (hN k).le
  have hB1 := abs_sum_mul_le (fun r ↦ lam r k) (fun r ↦ x (r, idxI)) fun r ↦ hx (r, idxI)
  have hB2 := abs_sum_mul_le (fun r ↦ lam r k) (fun r ↦ x (r, idxI) - y (r, idxI))
    fun r ↦ abs_coord_sub_le x y (r, idxI)
  have hA2 : |y (k, idxS) - η * V k t| ≤ R + |η| * Mv := (abs_sub _ _).trans <| by
    rw [abs_mul]; exact add_le_add (hy (k, idxS)) (mul_le_mul_of_nonneg_left (hV k) (abs_nonneg η))
  have hinner : |(x (k, idxS) - y (k, idxS)) * (∑ r : Fin K, lam r k * x (r, idxI)) +
      (y (k, idxS) - η * V k t) * (∑ r : Fin K, lam r k * (x (r, idxI) - y (r, idxI)))| ≤
      S_lam k * (2 * R + |η| * Mv) * ‖x - y‖ := (abs_add_le _ _).trans <| by
    simp only [abs_mul]
    have := mul_le_mul (abs_coord_sub_le x y (k, idxS)) hB1 (abs_nonneg _) (norm_nonneg _)
    have := mul_le_mul hA2 hB2 (abs_nonneg _) (by positivity); linarith
  have hk_le : (|α| / N k) * S_lam k ≤ ∑ j : Fin K, (|α| / N j) * S_lam j :=
    Finset.single_le_sum (fun j _ ↦ mul_nonneg (div_nonneg (abs_nonneg α) (hN j).le) (hS_nn j))
      (Finset.mem_univ k)
  rw [hrew, abs_mul]
  exact (mul_le_mul ha hinner (abs_nonneg _) (div_nonneg (abs_nonneg α) (hN k).le)).trans <| by
    nlinarith [mul_nonneg (show 0 ≤ 2 * R + |η| * Mv by positivity) (norm_nonneg (x - y))]

private lemma infForceTerm_nonneg_of_barrier {K C : ℕ} [NeZero C] {N : Fin K → ℝ}
    {lam : Fin K → Fin K → ℝ} {c₁ c₂ : Fin K → ℝ} {η α : ℝ} {V : VaccinePolicy K}
    {Ubar Λ S₀ : Fin K → ℝ} {T t : ℝ} {idxI : Fin C} {y : EuclideanSpace ℝ (Fin K × Fin C)}
    (hN : ∀ k, 0 < N k) (hlam : ∀ r k, 0 ≤ lam r k) (hη : 0 ≤ η) (hα : 0 ≤ α)
    (hΛ : ∀ j, 0 ≤ Λ j) (hS₀ : ∀ j, 0 ≤ S₀ j) (hUbar : ∀ j, 0 ≤ Ubar j)
    (hV_le : ∀ j, ∀ s ∈ Icc 0 T, V j s ≤ Ubar j)
    (hAd : ∀ j, (1 + T) * η * Ubar j ≤ Real.exp (-Λ j * T) * S₀ j) (ht : t ∈ Icc 0 T)
    (hy_bar : ∀ j, barrierFn Λ S₀ (fun i ↦ η * Ubar i) j t ≤ y (j, 0))
    (hyI : ∀ r, 0 ≤ y (r, idxI)) (k : Fin K) : 0 ≤ infForceTerm N lam c₁ c₂ η α V 0 idxI t y k :=
  mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg (onsetSigmoid_nonneg _ _ _) hα) (hN k).le)
    (sub_nonneg.mpr <| (mul_le_mul_of_nonneg_left (hV_le k t ht) hη).trans
      ((rate_le_barrierFn_of_adequate hΛ hS₀ (fun j ↦ mul_nonneg hη (hUbar j))
        (fun j ↦ by simpa only [mul_assoc] using hAd j) ht).trans (hy_bar k))))
    (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hlam r k) (hyI r))

private lemma barrier_inward_zero {K C : ℕ} [NeZero C] {N : Fin K → ℝ} {lam : Fin K → Fin K → ℝ}
    {c₁ c₂ : Fin K → ℝ} {η α : ℝ} {V : VaccinePolicy K} {Ubar Λ S₀ : Fin K → ℝ} {T t : ℝ}
    {idxI : Fin C} {y : EuclideanSpace ℝ (Fin K × Fin C)} (hN : ∀ k, 0 < N k)
    (hlam : ∀ r k, 0 ≤ lam r k) (hη : 0 ≤ η) (hα : 0 ≤ α) (hS₀ : ∀ k, 0 ≤ S₀ k)
    (hUbar : ∀ k, 0 ≤ Ubar k) (hV_nn : ∀ k, ∀ s ∈ Icc 0 T, 0 ≤ V k s)
    (hV_le : ∀ k, ∀ s ∈ Icc 0 T, V k s ≤ Ubar k) (ht : t ∈ Ioo 0 T)
    (hy_nn : ∀ r, 0 ≤ y (r, idxI)) (hy_le : ∀ r, y (r, idxI) ≤ N r)
    (hΛ_eq : ∀ k, Λ k = (α / N k) * ∑ r : Fin K, lam r k * N r)
    (hAd : ∀ k, (1 + T) * η * Ubar k ≤ Real.exp (-Λ k * T) * S₀ k)
    (k : Fin K) (hy0 : y (k, 0) = barrierFn Λ S₀ (fun j ↦ η * Ubar j) k t) :
    0 ≤ (-η * V k t - infForceTerm N lam c₁ c₂ η α V 0 idxI t y k) -
      (-Λ k * Real.exp (-Λ k * t) * S₀ k - η * Ubar k) := by
  have htcc := Ioo_subset_Icc_self ht
  have hΛ : ∀ j, 0 ≤ Λ j := fun j ↦ (hΛ_eq j).symm ▸ mul_nonneg (div_nonneg hα (hN j).le)
    (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hlam r j) (hN r).le)
  have hV_sub : η * V k t ≤ y (k, 0) := (mul_le_mul_of_nonneg_left (hV_le k t htcc) hη).trans
    (hy0 ▸ rate_le_barrierFn_of_adequate hΛ hS₀ (fun j ↦ mul_nonneg hη (hUbar j))
      (fun j ↦ by simpa only [mul_assoc] using hAd j) htcc)
  have hrate_le : (onsetSigmoid (c₁ k) (c₂ k) t * α / N k) *
      (∑ r : Fin K, lam r k * y (r, idxI)) ≤ Λ k := by
    rw [hΛ_eq k]; exact mul_le_mul (div_le_div_of_nonneg_right
      (mul_le_of_le_one_left hα (onsetSigmoid_le_one _ _ _)) (hN k).le)
      (Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hy_le r) (hlam r k))
      (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hlam r k) (hy_nn r)) (div_nonneg hα (hN k).le)
  have hinf_le : infForceTerm N lam c₁ c₂ η α V 0 idxI t y k ≤ Λ k * y (k, 0) :=
    (show infForceTerm N lam c₁ c₂ η α V 0 idxI t y k = ((onsetSigmoid (c₁ k) (c₂ k) t * α / N k) *
        (∑ r : Fin K, lam r k * y (r, idxI))) * (y (k, 0) - η * V k t) by
      dsimp only [infForceTerm]; ring).symm ▸ mul_le_mul hrate_le
      (sub_le_self _ (mul_nonneg hη (hV_nn k t htcc))) (sub_nonneg.mpr hV_sub) (hΛ k)
  have hbar_le_exp : y (k, 0) ≤ Real.exp (-Λ k * t) * S₀ k := by
    rw [hy0]; dsimp only [barrierFn]; linarith [mul_nonneg (mul_nonneg hη (hUbar k)) ht.1.le]
  linarith [mul_le_mul_of_nonneg_left hbar_le_exp (hΛ k),
    mul_le_mul_of_nonneg_left (hV_le k t htcc) hη]

private theorem existsUnique_barrier_sol_on_Icc {K C : ℕ} [NeZero C] {T : ℝ} (hT : 0 ≤ T)
    {N : Fin K → ℝ} {lam : Fin K → Fin K → ℝ} {c₁ c₂ : Fin K → ℝ} {η α : ℝ}
    {V : VaccinePolicy K} {Ubar Λ : Fin K → ℝ} {x₀ : EuclideanSpace ℝ (Fin K × Fin C)}
    {idxI : Fin C} {f : ℝ → EuclideanSpace ℝ (Fin K × Fin C) → EuclideanSpace ℝ (Fin K × Fin C)}
    (hN : ∀ k, 0 < N k) (hlam : ∀ r k, 0 ≤ lam r k) (hη : 0 ≤ η) (hα : 0 ≤ α)
    (hΛ_eq : ∀ k, Λ k = (α / N k) * ∑ r : Fin K, lam r k * N r) (hx₀ : x₀ ∈ multiPopSimplex K C N)
    (hUbar_nn : ∀ k, 0 ≤ Ubar k) (hV_nn : ∀ k, ∀ t ∈ Icc 0 T, 0 ≤ V k t)
    (hV_le : ∀ k, ∀ t ∈ Icc 0 T, V k t ≤ Ubar k)
    (hAd : ∀ k, (1 + T) * η * Ubar k ≤ Real.exp (-Λ k * T) * x₀ (k, 0))
    (hf_cont : ∀ z : ℝ → EuclideanSpace ℝ (Fin K × Fin C),
      ContinuousOn z (Icc 0 T) → ContinuousOn (fun t ↦ f t (z t)) (Icc 0 T))
    (hf_lip : ∀ R Mv : ℝ, 0 ≤ R → 0 ≤ Mv → ∀ S : Set (EuclideanSpace ℝ (Fin K × Fin C)),
      (∀ x ∈ S, ∀ p, |x p| ≤ R) → ∃ L : ℝ≥0, ∀ s, (∀ k, |V k s| ≤ Mv) → LipschitzOnWith L (f s) S)
    (hf_cons : ∀ t ∈ Icc 0 T, ∀ y k, ∑ c : Fin C, f t y (k, c) = 0)
    (hf_S : ∀ t y k, f t y (k, 0) = -η * V k t - infForceTerm N lam c₁ c₂ η α V 0 idxI t y k)
    (hf_inward_pos : ∀ t ∈ Ioo 0 T, ∀ y ∈ multiPopBox K C (fun _ ↦ 0) (fun p ↦ N p.1),
      (∀ j, barrierFn Λ (fun i ↦ x₀ (i, 0)) (fun i ↦ η * Ubar i) j t ≤ y (j, 0)) →
      ∀ k (c : Fin C), c ≠ 0 → y (k, c) = 0 → 0 ≤ f t y (k, c)) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin K × Fin C), ContinuousOn x (Icc 0 T) ∧ x 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, HasDerivWithinAt x (f t (x t)) (Icc 0 T) t) ∧
      (∀ t ∈ Ioo 0 T, HasDerivAt x (f t (x t)) t) ∧ (∀ t ∈ Icc 0 T, x t ∈ multiPopSimplex K C N) ∧
      (∀ k, ∀ t ∈ Icc 0 T, barrierFn Λ (fun i ↦ x₀ (i, 0)) (fun i ↦ η * Ubar i) k t ≤ x t (k, 0)) ∧
      (∀ k, ∀ t ∈ Icc 0 T, η * V k t ≤ x t (k, 0)) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin K × Fin C), ContinuousOn y (Icc 0 T) → y 0 = x₀ →
        (∀ t ∈ Ioo 0 T, HasDerivAt y (f t (y t)) t) → EqOn y x (Icc 0 T) := by
  have hx₀_s := mem_multiPopSimplex_iff.mp hx₀; have hN_nn : ∀ k, 0 ≤ N k := fun k ↦ (hN k).le
  have hS₀ : ∀ k, 0 ≤ x₀ (k, 0) := fun k ↦ hx₀_s.1 k 0
  have hΛ : ∀ k, 0 ≤ Λ k := fun k ↦ (hΛ_eq k).symm ▸ mul_nonneg (div_nonneg hα (hN k).le)
    (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hlam r k) (hN r).le)
  have hrate : ∀ k, 0 ≤ η * Ubar k := fun k ↦ mul_nonneg hη (hUbar_nn k)
  have hAd' : ∀ k, (1 + T) * (η * Ubar k) ≤ Real.exp (-Λ k * T) * x₀ (k, 0) :=
    fun k ↦ by simpa only [mul_assoc] using hAd k
  let bar := barrierFn Λ (fun i ↦ x₀ (i, 0)) (fun i ↦ η * Ubar i)
  have hb_nn : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ bar k t := fun _ ht k ↦
    (hrate k).trans (rate_le_barrierFn_of_adequate hΛ hS₀ hrate hAd' ht)
  have hb_le : ∀ {t : ℝ}, 0 ≤ t → ∀ k, bar k t ≤ N k := fun {t} ht k ↦
    (barrierFn_antitone hΛ hS₀ hrate k ht).trans <| by
      simp only [barrierFn, mul_zero, Real.exp_zero, one_mul, sub_zero]
      exact coord_le_of_mem_multiPopSimplex hx₀ k 0
  let Mv : ℝ := ∑ k : Fin K, Ubar k; have hMv_nn : 0 ≤ Mv := Finset.sum_nonneg fun k _ ↦ hUbar_nn k
  have hMv : ∀ k, ∀ t ∈ Icc 0 T, |V k t| ≤ Mv := fun k t ht ↦
    (abs_of_nonneg (hV_nn k t ht)).trans_le
      ((hV_le k t ht).trans (Finset.single_le_sum (fun j _ ↦ hUbar_nn j) (Finset.mem_univ k)))
  let clamp : EuclideanSpace ℝ (Fin K × Fin C) → EuclideanSpace ℝ (Fin K × Fin C) := fun y ↦
    WithLp.toLp 2 fun p : Fin K × Fin C ↦ (Set.projIcc 0 (N p.1) (hN_nn p.1) (y p) : ℝ)
  have hCm : ∀ y, clamp y ∈ multiPopBox K C (fun _ ↦ 0) (fun p ↦ N p.1) :=
    fun y ↦ mem_multiPopBox_iff.mpr fun p ↦ (Set.projIcc 0 (N p.1) (hN_nn p.1) (y p)).2
  obtain ⟨Lbox, hLbox⟩ := hf_lip (∑ k : Fin K, N k) Mv (Finset.sum_nonneg fun k _ ↦ (hN k).le)
    hMv_nn (multiPopBox K C (fun _ ↦ 0) (fun p ↦ N p.1)) fun z hz p ↦
      (abs_of_nonneg ((mem_multiPopBox_iff.mp hz) p).1).symm ▸ ((mem_multiPopBox_iff.mp hz) p).2
        |>.trans (Finset.single_le_sum (fun j _ ↦ (hN j).le) (Finset.mem_univ p.1))
  let vClamp := fun t y ↦ f t (clamp y)
  have hv_lip : ∀ t ∈ Icc 0 T, LipschitzWith Lbox (vClamp t) := fun t ht ↦
    LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
      have h1 := (hLbox t (fun k ↦ hMv k t ht)).dist_le_mul _ (hCm y₁) _ (hCm y₂)
      have h2 : dist (clamp y₁) (clamp y₂) ≤ dist y₁ y₂ := by
        simp only [dist_eq_norm]
        rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hp := (LipschitzWith.projIcc (hN_nn p.1)).dist_le_mul (y₁ p) (y₂ p)
        simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] at hp
        simpa only [PiLp.sub_apply, clamp, sq_abs] using sq_le_sq.mpr hp
      exact h1.trans (mul_le_mul_of_nonneg_left h2 Lbox.2)
  obtain ⟨x, hx_cont, hx_0, hx_dIcc, hx_dIoo, -, -⟩ := ODE.existsUnique_sol_on_Icc_of_lipschitz hT
    (fun _ ↦ hf_cont _ continuousOn_const) hv_lip x₀
  let z : ℝ → EuclideanSpace ℝ (Fin K × Fin C) := fun t ↦
    WithLp.toLp 2 fun p ↦ if p.2 = 0 then x t p - bar p.1 t else x t p
  let unShift : ℝ → EuclideanSpace ℝ (Fin K × Fin C) → EuclideanSpace ℝ (Fin K × Fin C) :=
    fun t u ↦ WithLp.toLp 2 fun p ↦ if p.2 = 0 then u p + bar p.1 t else u p
  let w : ℝ → EuclideanSpace ℝ (Fin K × Fin C) → EuclideanSpace ℝ (Fin K × Fin C) :=
    fun t u ↦ WithLp.toLp 2 fun p ↦ if p.2 = 0 then vClamp t (unShift t u) p -
      (-Λ p.1 * Real.exp (-Λ p.1 * t) * x₀ (p.1, 0) - η * Ubar p.1) else vClamp t (unShift t u) p
  have hz_cont : ContinuousOn z (Icc 0 T) :=
    (EuclideanSpace.equiv (Fin K × Fin C) ℝ).symm.continuous.comp_continuousOn <|
      continuousOn_pi.mpr fun p ↦ by
        have hxp := (EuclideanSpace.proj (𝕜 := ℝ) p).continuous.comp_continuousOn hx_cont
        have hbp : ContinuousOn (bar p.1) (Icc 0 T) := by unfold bar barrierFn; fun_prop
        dsimp only [z]; split_ifs; exacts [hxp.sub hbp, hxp]
  have hz_0 : z 0 ∈ ODE.nonnegOrthant (Fin K × Fin C) :=
    ODE.mem_nonnegOrthant_iff.mpr fun ⟨k, c⟩ ↦ by
      dsimp only [z]; rw [hx_0]; split_ifs with hc
      · rw [hc]; simp [bar, barrierFn]
      · exact hx₀_s.1 k c
  have hz_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt z (w t (z t)) t := fun t ht ↦ by
    have hun : unShift t (z t) = x t := by ext p; simp only [unShift, z]; split_ifs <;> ring
    refine (PiLp.continuousLinearEquiv 2 ℝ
      (fun _ : Fin K × Fin C ↦ ℝ)).symm.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr fun p ↦ ?_)
    have hxp : HasDerivAt (fun s ↦ x s p) (vClamp t (x t) p) t :=
      (EuclideanSpace.proj (𝕜 := ℝ) p).hasFDerivAt.comp_hasDerivAt t (hx_dIoo t ht)
    dsimp only [z, w]; rw [hun]; split_ifs
    · have hexp : HasDerivAt (fun s ↦ Real.exp (-Λ p.1 * s)) (Real.exp (-Λ p.1 * t) * (-Λ p.1)) t :=
        (((hasDerivAt_id' t).const_mul (-Λ p.1)).congr_deriv (mul_one (-Λ p.1))).exp
      have hlin : HasDerivAt (fun s ↦ η * Ubar p.1 * s) (η * Ubar p.1) t :=
        ((hasDerivAt_id' t).const_mul (η * Ubar p.1)).congr_deriv (mul_one _)
      have hbar : HasDerivAt (bar p.1)
          (-Λ p.1 * Real.exp (-Λ p.1 * t) * x₀ (p.1, 0) - η * Ubar p.1) t :=
        ((hexp.mul_const (x₀ (p.1, 0))).sub hlin).congr_deriv (by ring)
      exact hxp.sub hbar
    · exact hxp
  have hw_lip : ∀ t ∈ Ioo 0 T, ∀ u₁ u₂, ‖w t u₁ - w t u₂‖ ≤ (Lbox : ℝ) * ‖u₁ - u₂‖ := by
    intro t ht u₁ u₂
    have hw_eq : w t u₁ - w t u₂ = vClamp t (unShift t u₁) - vClamp t (unShift t u₂) := by
      ext p; simp only [PiLp.sub_apply, w]; split_ifs <;> ring
    have hu_eq : unShift t u₁ - unShift t u₂ = u₁ - u₂ := by
      ext p; simp only [PiLp.sub_apply, unShift]; split_ifs <;> ring
    rw [hw_eq, ← dist_eq_norm,
      show ‖u₁ - u₂‖ = dist (unShift t u₁) (unShift t u₂) by rw [dist_eq_norm, hu_eq]]
    exact (hv_lip t (Ioo_subset_Icc_self ht)).dist_le_mul _ _
  have hw_inward : ∀ t ∈ Ioo 0 T, ∀ u ∈ ODE.nonnegOrthant (Fin K × Fin C),
      ∀ p, u p = 0 → 0 ≤ w t u p := fun t ht u hu ⟨k, c⟩ hup ↦ by
    have htcc := Ioo_subset_Icc_self ht; let yC := clamp (unShift t u)
    have hy_mem := hCm (unShift t u)
    by_cases hc : c = 0
    · subst hc
      have hy_val : yC (k, 0) = bar k t := by
        have h0 : unShift t u (k, 0) = bar k t := by simp only [unShift, ↓reduceIte, hup, zero_add]
        change (Set.projIcc 0 (N k) (hN_nn k) (unShift t u (k, 0)) : ℝ) = bar k t
        rw [h0]; exact congrArg Subtype.val
          (Set.projIcc_of_mem (hN_nn k) ⟨hb_nn t htcc k, hb_le ht.1.le k⟩)
      simp only [w, ↓reduceIte]; dsimp only [vClamp]; rw [hf_S]
      exact barrier_inward_zero hN hlam hη hα hS₀ hUbar_nn hV_nn hV_le ht
        (fun r ↦ ((mem_multiPopBox_iff.mp hy_mem) (r, idxI)).1)
        (fun r ↦ ((mem_multiPopBox_iff.mp hy_mem) (r, idxI)).2) hΛ_eq hAd k hy_val
    · have hy_val : yC (k, c) = 0 := by
        have h0 : unShift t u (k, c) = 0 := by simp only [unShift, hc, ↓reduceIte, hup]
        change (Set.projIcc 0 (N k) (hN_nn k) (unShift t u (k, c)) : ℝ) = 0
        rw [h0]; exact congrArg Subtype.val (Set.projIcc_of_le_left (hN_nn k) le_rfl)
      have hy_bar : ∀ j, bar j t ≤ yC (j, 0) := fun j ↦ by
        have hy0 : bar j t ≤ unShift t u (j, 0) := by
          simp only [unShift, ↓reduceIte]; linarith [(ODE.mem_nonnegOrthant_iff.mp hu) (j, 0)]
        change bar j t ≤ (Set.projIcc 0 (N j) (hN_nn j) (unShift t u (j, 0)) : ℝ)
        rcases le_total (unShift t u (j, 0)) (N j) with hle | hge
        · rw [congrArg Subtype.val (Set.projIcc_of_mem (hN_nn j)
            ⟨(hb_nn t htcc j).trans hy0, hle⟩)]; exact hy0
        · rw [congrArg Subtype.val (Set.projIcc_of_right_le (hN_nn j) hge)]; exact hb_le ht.1.le j
      simp only [w, hc, ↓reduceIte]; exact hf_inward_pos t ht yC hy_mem hy_bar k c hc hy_val
  have hz_nn := ODE.mem_nonnegOrthant_of_inward hz_cont hz_deriv hz_0 hw_lip hw_inward
  have hx_bar : ∀ k, ∀ t ∈ Icc 0 T, bar k t ≤ x t (k, 0) := fun k t ht ↦ by
    simpa only [z, ↓reduceIte, sub_nonneg] using (ODE.mem_nonnegOrthant_iff.mp (hz_nn t ht)) (k, 0)
  have hx_nn : ∀ t ∈ Icc 0 T, ∀ k c, 0 ≤ x t (k, c) := fun t ht k c ↦ by
    by_cases hc : c = 0
    · subst hc; exact (hb_nn t ht k).trans (hx_bar k t ht)
    · simpa only [z, hc, ↓reduceIte] using (ODE.mem_nonnegOrthant_iff.mp (hz_nn t ht)) (k, c)
  have hx_sum : ∀ t ∈ Icc 0 T, ∀ k, ∑ c : Fin C, x t (k, c) = N k := fun t ht k ↦ by
    let proj : EuclideanSpace ℝ (Fin K × Fin C) →L[ℝ] EuclideanSpace ℝ (Fin C) :=
      (EuclideanSpace.equiv (Fin C) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun c : Fin C ↦ EuclideanSpace.proj (k, c))
    have hp : ∀ (y : EuclideanSpace ℝ (Fin K × Fin C)) (c : Fin C), proj y c = y (k, c) :=
      fun _ _ ↦ rfl
    simpa only [Function.comp_apply, hp, hx_0, hx₀_s.2 k] using
      ODE.sum_eq_const_of_sum_deriv_eq_zero (proj.continuous.comp_continuousOn hx_cont)
        (fun s hs ↦ proj.hasFDerivAt.comp_hasDerivAt s (hx_dIoo s hs))
        (fun s hs ↦ hf_cons s (Ioo_subset_Icc_self hs) (clamp (x s)) k) t ht
  have hx_simp : ∀ t ∈ Icc 0 T, x t ∈ multiPopSimplex K C N :=
    fun t ht ↦ mem_multiPopSimplex_iff.mpr ⟨hx_nn t ht, hx_sum t ht⟩
  have hv_eq : ∀ t ∈ Icc 0 T, vClamp t (x t) = f t (x t) := fun t ht ↦ congrArg (f t) <| by
    ext p; exact congrArg Subtype.val (Set.projIcc_of_mem (hN_nn p.1)
      ((mem_multiPopBox_iff.mp (multiPopSimplex_subset_multiPopBox K C N (hx_simp t ht))) p))
  refine ⟨x, hx_cont, hx_0, fun t ht ↦ hv_eq t ht ▸ hx_dIcc t ht,
    fun t ht ↦ hv_eq t (Ioo_subset_Icc_self ht) ▸ hx_dIoo t ht, hx_simp, hx_bar,
    fun k t ht ↦ ((mul_le_mul_of_nonneg_left (hV_le k t ht) hη).trans
      (rate_le_barrierFn_of_adequate hΛ hS₀ hrate hAd' ht)).trans (hx_bar k t ht),
    fun y hy_c hy_0 hy_d t ht ↦ ?_⟩
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
  obtain ⟨Ry, hRy⟩ := isCompact_Icc.exists_bound_of_continuousOn hy_c
  obtain ⟨LR, hLR⟩ := hf_lip (max (max Rx Ry) 0) Mv (le_max_right _ _) hMv_nn
    (Metric.closedBall 0 (max (max Rx Ry) 0))
    (fun q hq p ↦ (PiLp.norm_apply_le q p).trans (mem_closedBall_zero_iff.mp hq))
  have hgr := ODE.norm_sol_sub_le_of_perturbed (v₁ := f) (v₂ := f)
    (s := fun _ ↦ Metric.closedBall 0 (max (max Rx Ry) 0)) (L := LR) (δ := 0) hy_c hy_d
    (fun s hs ↦ mem_closedBall_zero_iff.mpr
      ((hRy s (Ioo_subset_Icc_self hs)).trans ((le_max_right _ _).trans (le_max_left _ _))))
    hx_cont (fun s hs ↦ hv_eq s (Ioo_subset_Icc_self hs) ▸ hx_dIoo s hs)
    (fun s hs ↦ mem_closedBall_zero_iff.mpr
      ((hRx s (Ioo_subset_Icc_self hs)).trans ((le_max_left _ _).trans (le_max_left _ _))))
    (fun s hs _ hu _ hw ↦ (hLR s (fun k ↦ hMv k s (Ioo_subset_Icc_self hs))).norm_sub_le hu hw)
    (fun _ _ ↦ by simp) t ht
  rw [hy_0, hx_0, sub_self, norm_zero, gronwallBound_ε0_δ0] at hgr
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hgr)

end PrivateHelpers

/-! ## Multi-Population SEIRM Barrier Well-Posedness and Invariance -/

section SEIRMWellPosedness

section SEIRMCore
variable {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ) (θ : SEIRParam) (η : ℝ)
  (Ubar : Fin K → ℝ) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin K × Fin 5))
/-- Time-dependent lower barrier for `S_k(t)` in the multi-population SEIRM model. -/
noncomputable def seirmSusceptibleBarrier (k : Fin K) (t : ℝ) : ℝ :=
  Real.exp (-seirmMaxHazard N lam θ k * t) * x₀ (k, 0) - η * Ubar k * t
theorem seirmSusceptibleBarrier_def (k : Fin K) (t : ℝ) :
    seirmSusceptibleBarrier N lam θ η Ubar x₀ k t =
      Real.exp (-seirmMaxHazard N lam θ k * t) * x₀ (k, 0) - η * Ubar k * t := by rfl
@[simp, grind =] theorem seirmSusceptibleBarrier_zero (k : Fin K) :
    seirmSusceptibleBarrier N lam θ η Ubar x₀ k 0 = x₀ (k, 0) := by
  simp [seirmSusceptibleBarrier_def]
/-- `seirmSusceptibleBarrier` is continuous in time. -/
theorem continuous_seirmSusceptibleBarrier (k : Fin K) :
    Continuous (seirmSusceptibleBarrier N lam θ η Ubar x₀ k) := by
  unfold seirmSusceptibleBarrier; fun_prop
/-- Supply-adequacy condition keeping SEIRM susceptible compartments above `η * Ubar k`. -/
def IsSEIRMSupplyAdequate : Prop :=
  ∀ k : Fin K, (1 + T) * η * Ubar k ≤ Real.exp (-seirmMaxHazard N lam θ k * T) * x₀ (k, 0)
theorem isSEIRMSupplyAdequate_def : IsSEIRMSupplyAdequate N lam θ η Ubar T x₀ =
    (∀ k : Fin K, (1 + T) * η * Ubar k ≤ Real.exp (-seirmMaxHazard N lam θ k * T) * x₀ (k, 0)) :=
  by rfl
end SEIRMCore

section SEIRMCoreIff
variable {K : ℕ} {N : Fin K → ℝ} {lam : Fin K → Fin K → ℝ} {θ : SEIRParam} {η : ℝ}
  {Ubar : Fin K → ℝ} {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin K × Fin 5)}
@[simp, grind =] theorem isSEIRMSupplyAdequate_iff :
    IsSEIRMSupplyAdequate N lam θ η Ubar T x₀ ↔
      ∀ k : Fin K, (1 + T) * η * Ubar k ≤ Real.exp (-seirmMaxHazard N lam θ k * T) * x₀ (k, 0) :=
  by rfl
/-- Under `IsSEIRMSupplyAdequate`, `η * Ubar k ≤ seirmSusceptibleBarrier ... k t` on `[0, T]`. -/
theorem le_seirmSusceptibleBarrier_of_adequate (hN : ∀ k, 0 < N k) (hlam : ∀ r k, 0 ≤ lam r k)
    (hη : 0 ≤ η) (hα : 0 ≤ θ.α) (hx₀ : ∀ k, 0 ≤ x₀ (k, 0)) (hUbar : ∀ k, 0 ≤ Ubar k)
    (hSupp : IsSEIRMSupplyAdequate N lam θ η Ubar T x₀) {k : Fin K} {t : ℝ} (ht : t ∈ Icc 0 T) :
    η * Ubar k ≤ seirmSusceptibleBarrier N lam θ η Ubar x₀ k t :=
  rate_le_barrierFn_of_adequate (seirmMaxHazard_nonneg hN hlam hα) hx₀
    (fun j ↦ mul_nonneg hη (hUbar j))
    (fun j ↦ by simpa only [mul_assoc] using (isSEIRMSupplyAdequate_iff.mp hSupp) j) ht
end SEIRMCoreIff

/-- Zero supply cap `Ubar = 0` satisfies `IsSEIRMSupplyAdequate` for `x₀ ∈ multiPopSimplex`. -/
theorem isSEIRMSupplyAdequate_zero {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (θ : SEIRParam) (η T : ℝ) {x₀ : EuclideanSpace ℝ (Fin K × Fin 5)}
    (hx₀ : x₀ ∈ multiPopSimplex K 5 N) : IsSEIRMSupplyAdequate N lam θ η (fun _ ↦ 0) T x₀ := by
  rw [isSEIRMSupplyAdequate_iff]; intro k; simp only [mul_zero]
  exact mul_nonneg (Real.exp_pos _).le ((mem_multiPopSimplex_iff.mp hx₀).1 k 0)

private lemma lipschitzOnWith_seirmField {K : ℕ} {N : Fin K → ℝ} (hN : ∀ k, 0 < N k)
    (lam : Fin K → Fin K → ℝ) (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEIRParam) (V : VaccinePolicy K)
    {R Mv : ℝ} (hR : 0 ≤ R) (hMv : 0 ≤ Mv) (S : Set (EuclideanSpace ℝ (Fin K × Fin 5)))
    (hS : ∀ x ∈ S, ∀ p, |x p| ≤ R) :
    ∃ L : ℝ≥0, ∀ s, (∀ k, |V k s| ≤ Mv) → LipschitzOnWith L (seirmField N lam c₁ c₂ η θ V s) S := by
  let C_inf := (∑ j : Fin K, (|θ.α| / N j) * ∑ r : Fin K, |lam r j|) * (2 * R + |η| * Mv)
  have hC_inf : 0 ≤ C_inf := mul_nonneg (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (div_nonneg (abs_nonneg _) (hN j).le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    (by positivity)
  let C : ℝ := C_inf + |θ.β| + |θ.γ|; have hC : 0 ≤ C := by positivity
  refine ⟨⟨(Fintype.card (Fin K × Fin 5) : ℝ) * C, mul_nonneg (Nat.cast_nonneg _) hC⟩,
    fun s hVs ↦ lipschitzOnWith_of_coord_le hC fun x hx y hy ⟨k, c⟩ ↦ ?_⟩
  have hinf := abs_infForceTerm_sub_le hN lam c₁ c₂ η θ.α V (0 : Fin 5) 2 hR hMv hVs
    (hS x hx) (hS y hy) k
  have hd1 := abs_coord_sub_le x y (k, 1); have hd2 := abs_coord_sub_le x y (k, 2)
  have hm {A : ℝ} (hA : A ≤ C) : A * ‖x - y‖ ≤ C * ‖x - y‖ :=
    mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  rw [PiLp.sub_apply]; rcases fin5_cases c with rfl | rfl | rfl | rfl | rfl
  · simp only [seirmField_apply_S]
    change |(-η * V k s - infForceTerm N lam c₁ c₂ η θ.α V 0 2 s x k) -
      (-η * V k s - infForceTerm N lam c₁ c₂ η θ.α V 0 2 s y k)| ≤ C * ‖x - y‖
    rw [show (-η * V k s - infForceTerm N lam c₁ c₂ η θ.α V 0 2 s x k) -
      (-η * V k s - infForceTerm N lam c₁ c₂ η θ.α V 0 2 s y k) =
      -(infForceTerm N lam c₁ c₂ η θ.α V 0 2 s x k -
        infForceTerm N lam c₁ c₂ η θ.α V 0 2 s y k) by ring, abs_neg]
    exact hinf.trans (hm <| by dsimp only [C]; linarith [abs_nonneg θ.β, abs_nonneg θ.γ])
  · simp only [seirmField_apply_E]; exact abs_sub_inf_sub hinf hd1 le_rfl
      (by dsimp only [C]; linarith [abs_nonneg θ.γ]) (norm_nonneg _)
  · simp only [seirmField_apply_I]; exact (abs_sub_mul2 hd1 hd2).trans
      (hm <| by dsimp only [C]; linarith)
  · simp only [seirmField_apply_R]; rw [← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_left hd2 (abs_nonneg _)).trans
      (hm <| by dsimp only [C]; linarith [abs_nonneg θ.β])
  · simp only [seirmField_apply_M, sub_self, abs_zero]; exact mul_nonneg hC (norm_nonneg _)

/-- **Global well-posedness and barrier simplex invariance for the multi-population SEIRM ODE**. -/
theorem existsUnique_seirm_sol_on_Icc {K : ℕ} {N : Fin K → ℝ} {lam : Fin K → Fin K → ℝ}
    {c₁ c₂ : Fin K → ℝ} {η : ℝ} {θ : SEIRParam} {V : VaccinePolicy K} {Ubar : Fin K → ℝ}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin K × Fin 5)} (hT : 0 ≤ T) (hN : ∀ k, 0 < N k)
    (hlam : ∀ r k, 0 ≤ lam r k) (hη : 0 ≤ η) (hθ : IsNonnegSEIRParam θ)
    (hx₀ : x₀ ∈ multiPopSimplex K 5 N) (hUbar_nn : ∀ k, 0 ≤ Ubar k)
    (hV_cont : ∀ k, ContinuousOn (V k) (Icc 0 T)) (hV_nn : ∀ k, ∀ t ∈ Icc 0 T, 0 ≤ V k t)
    (hV_le : ∀ k, ∀ t ∈ Icc 0 T, V k t ≤ Ubar k)
    (hSupp : IsSEIRMSupplyAdequate N lam θ η Ubar T x₀) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin K × Fin 5),
      IsSEIRMSolOn N lam c₁ c₂ η θ V T x₀ x ∧ (∀ t ∈ Icc 0 T, x t ∈ multiPopSimplex K 5 N) ∧
      (∀ k, ∀ t ∈ Icc 0 T, seirmSusceptibleBarrier N lam θ η Ubar x₀ k t ≤ x t (k, 0)) ∧
      (∀ k, ∀ t ∈ Icc 0 T, η * V k t ≤ x t (k, 0)) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin K × Fin 5),
        IsSEIRMSolOn N lam c₁ c₂ η θ V T x₀ y → EqOn y x (Icc 0 T) := by
  obtain ⟨hα, hβ, hγ⟩ := isNonnegSEIRParam_iff.mp hθ; have hx₀_s := mem_multiPopSimplex_iff.mp hx₀
  have hcont : ∀ z : ℝ → EuclideanSpace ℝ (Fin K × Fin 5),
      ContinuousOn z (Icc 0 T) → ContinuousOn (fun t ↦ seirmField N lam c₁ c₂ η θ V t (z t))
        (Icc 0 T) := fun _ hz ↦
    (EuclideanSpace.equiv (Fin K × Fin 5) ℝ).symm.continuous.comp_continuousOn <|
      continuousOn_pi.mpr fun ⟨k, c⟩ ↦ by
        have hVk := hV_cont k
        have hu := (continuous_onsetSigmoid (c₁ k) (c₂ k)).continuousOn (s := Icc 0 T)
        have hc0 (j : Fin K) (d : Fin 5) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (j, d)).continuous.comp_continuousOn hz
        rcases fin5_cases c with rfl | rfl | rfl | rfl | rfl <;>
          simp only [seirmField_apply_S, seirmField_apply_E, seirmField_apply_I,
            seirmField_apply_R, seirmField_apply_M] <;> fun_prop
  obtain ⟨x, hx_cont, hx_0, hx_dIcc, hx_dIoo, hx_simp, hx_bar, hx_V, hx_uniq⟩ :=
    existsUnique_barrier_sol_on_Icc hT hN hlam hη hα (seirmMaxHazard_def N lam θ) hx₀ hUbar_nn
      hV_nn hV_le (isSEIRMSupplyAdequate_iff.mp hSupp) hcont
      (fun R Mv hR hMv S hS ↦ lipschitzOnWith_seirmField hN lam c₁ c₂ η θ V hR hMv S hS)
      (fun _ _ y k ↦ sum_seirmField_eq_zero N lam c₁ c₂ η θ V _ y k)
      (fun t y k ↦ seirmField_apply_S N lam c₁ c₂ η θ V t y k)
      fun t ht y hy hy_bar k c hc hyc ↦ by
        have htcc := Ioo_subset_Icc_self ht; have hy_b := mem_multiPopBox_iff.mp hy
        rcases fin5_cases c with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hc
        · rw [seirmField_apply_E, hyc, mul_zero, sub_zero]
          exact infForceTerm_nonneg_of_barrier hN hlam hη hα (seirmMaxHazard_nonneg hN hlam hα)
            (fun j ↦ hx₀_s.1 j 0) hUbar_nn hV_le (isSEIRMSupplyAdequate_iff.mp hSupp) htcc
            hy_bar (fun r ↦ (hy_b (r, 2)).1) k
        · rw [seirmField_apply_I, hyc, mul_zero, sub_zero]; exact mul_nonneg hβ (hy_b (k, 1)).1
        · rw [seirmField_apply_R]; exact mul_nonneg hγ (hy_b (k, 2)).1
        · rw [seirmField_apply_M]; exact mul_nonneg hη (hV_nn k t htcc)
  exact ⟨x, isSEIRMSolOn_iff.mpr ⟨hx_cont, hx_0, hx_dIcc, hx_dIoo⟩, hx_simp, hx_bar, hx_V,
    fun y hy ↦ by
      obtain ⟨hy_c, hy_0, -, hy_d⟩ := isSEIRMSolOn_iff.mp hy; exact hx_uniq y hy_c hy_0 hy_d⟩

section SEIRMTrajCore
variable {K : ℕ} {N : Fin K → ℝ} {lam : Fin K → Fin K → ℝ} (c₁ c₂ : Fin K → ℝ) {η : ℝ}
  {θ : SEIRParam} {V : VaccinePolicy K} {Ubar : Fin K → ℝ} {T : ℝ}
  {x₀ : EuclideanSpace ℝ (Fin K × Fin 5)} (hT : 0 ≤ T) (hN : ∀ k, 0 < N k)
  (hlam : ∀ r k, 0 ≤ lam r k) (hη : 0 ≤ η) (hθ : IsNonnegSEIRParam θ)
  (hx₀ : x₀ ∈ multiPopSimplex K 5 N) (hUbar_nn : ∀ k, 0 ≤ Ubar k)
  (hV_cont : ∀ k, ContinuousOn (V k) (Icc 0 T)) (hV_nn : ∀ k, ∀ t ∈ Icc 0 T, 0 ≤ V k t)
  (hV_le : ∀ k, ∀ t ∈ Icc 0 T, V k t ≤ Ubar k) (hSupp : IsSEIRMSupplyAdequate N lam θ η Ubar T x₀)
/-- Canonical SEIRM trajectory on `[0, T]` extracted from `existsUnique_seirm_sol_on_Icc`. -/
noncomputable def seirmTraj : ℝ → EuclideanSpace ℝ (Fin K × Fin 5) :=
  (existsUnique_seirm_sol_on_Icc (c₁ := c₁) (c₂ := c₂) hT hN hlam hη hθ hx₀ hUbar_nn hV_cont
    hV_nn hV_le hSupp).choose
theorem seirmTraj_def : seirmTraj c₁ c₂ hT hN hlam hη hθ hx₀ hUbar_nn hV_cont hV_nn hV_le hSupp =
    (existsUnique_seirm_sol_on_Icc (c₁ := c₁) (c₂ := c₂) hT hN hlam hη hθ hx₀ hUbar_nn hV_cont
      hV_nn hV_le hSupp).choose := by rfl
/-- Full existence, simplex invariance, barrier bound, and uniqueness spec for `seirmTraj`. -/
theorem seirmTraj_spec : IsSEIRMSolOn N lam c₁ c₂ η θ V T x₀
      (seirmTraj c₁ c₂ hT hN hlam hη hθ hx₀ hUbar_nn hV_cont hV_nn hV_le hSupp) ∧
    (∀ t ∈ Icc 0 T, seirmTraj c₁ c₂ hT hN hlam hη hθ hx₀ hUbar_nn hV_cont hV_nn hV_le hSupp t ∈
      multiPopSimplex K 5 N) ∧
    (∀ k, ∀ t ∈ Icc 0 T, seirmSusceptibleBarrier N lam θ η Ubar x₀ k t ≤
      seirmTraj c₁ c₂ hT hN hlam hη hθ hx₀ hUbar_nn hV_cont hV_nn hV_le hSupp t (k, 0)) ∧
    (∀ k, ∀ t ∈ Icc 0 T, η * V k t ≤
      seirmTraj c₁ c₂ hT hN hlam hη hθ hx₀ hUbar_nn hV_cont hV_nn hV_le hSupp t (k, 0)) ∧
    ∀ y : ℝ → EuclideanSpace ℝ (Fin K × Fin 5), IsSEIRMSolOn N lam c₁ c₂ η θ V T x₀ y →
      EqOn y (seirmTraj c₁ c₂ hT hN hlam hη hθ hx₀ hUbar_nn hV_cont hV_nn hV_le hSupp) (Icc 0 T) :=
  (existsUnique_seirm_sol_on_Icc (c₁ := c₁) (c₂ := c₂) hT hN hlam hη hθ hx₀ hUbar_nn hV_cont
    hV_nn hV_le hSupp).choose_spec
/-- `seirmTraj` is continuous on `[0, T]`. -/
theorem continuousOn_seirmTraj : ContinuousOn
    (seirmTraj c₁ c₂ hT hN hlam hη hθ hx₀ hUbar_nn hV_cont hV_nn hV_le hSupp) (Icc 0 T) :=
  (isSEIRMSolOn_iff.mp (seirmTraj_spec c₁ c₂ _ _ _ _ _ _ _ _ _ _ _).1).1
@[simp, grind =] theorem seirmTraj_zero :
    seirmTraj c₁ c₂ hT hN hlam hη hθ hx₀ hUbar_nn hV_cont hV_nn hV_le hSupp 0 = x₀ :=
  (isSEIRMSolOn_iff.mp (seirmTraj_spec c₁ c₂ _ _ _ _ _ _ _ _ _ _ _).1).2.1
/-- `seirmTraj` remains in `multiPopSimplex K 5 N` for all `t ∈ [0, T]`. -/
theorem seirmTraj_mem_multiPopSimplex {t : ℝ} (ht : t ∈ Icc 0 T) :
    seirmTraj c₁ c₂ hT hN hlam hη hθ hx₀ hUbar_nn hV_cont hV_nn hV_le hSupp t ∈
      multiPopSimplex K 5 N :=
  (seirmTraj_spec c₁ c₂ _ _ _ _ _ _ _ _ _ _ _).2.1 t ht
/-- Any continuous SEIRM solution on `[0, T]` starting at `x₀` agrees with `seirmTraj`. -/
theorem eqOn_seirmTraj_of_sol {y : ℝ → EuclideanSpace ℝ (Fin K × Fin 5)}
    (hy : IsSEIRMSolOn N lam c₁ c₂ η θ V T x₀ y) :
    EqOn y (seirmTraj c₁ c₂ hT hN hlam hη hθ hx₀ hUbar_nn hV_cont hV_nn hV_le hSupp) (Icc 0 T) :=
  (seirmTraj_spec c₁ c₂ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2 y hy
end SEIRMTrajCore

/-- **Unconditional global well-posedness for the no-vaccination SEIRM ODE**. -/
theorem existsUnique_seirm_noVaccine_sol_on_Icc {K : ℕ} {N : Fin K → ℝ} {lam : Fin K → Fin K → ℝ}
    {c₁ c₂ : Fin K → ℝ} {η : ℝ} {θ : SEIRParam} {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin K × Fin 5)}
    (hT : 0 ≤ T) (hN : ∀ k, 0 < N k) (hlam : ∀ r k, 0 ≤ lam r k) (hθ : IsNonnegSEIRParam θ)
    (hx₀ : x₀ ∈ multiPopSimplex K 5 N) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin K × Fin 5),
      IsSEIRMSolOn N lam c₁ c₂ η θ (noVaccinePolicy K) T x₀ x ∧
      (∀ t ∈ Icc 0 T, x t ∈ multiPopSimplex K 5 N) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin K × Fin 5),
        IsSEIRMSolOn N lam c₁ c₂ η θ (noVaccinePolicy K) T x₀ y → EqOn y x (Icc 0 T) := by
  have hf : seirmField N lam c₁ c₂ η θ (noVaccinePolicy K) =
      seirmField N lam c₁ c₂ 0 θ (noVaccinePolicy K) := by
    funext t z; ext ⟨k, c⟩; rcases fin5_cases c with rfl | rfl | rfl | rfl | rfl <;>
      simp only [seirmField_apply_S, seirmField_apply_E, seirmField_apply_I, seirmField_apply_R,
        seirmField_apply_M, noVaccinePolicy_apply, mul_zero]
  have hs z : IsSEIRMSolOn N lam c₁ c₂ η θ (noVaccinePolicy K) T x₀ z ↔
      IsSEIRMSolOn N lam c₁ c₂ 0 θ (noVaccinePolicy K) T x₀ z := by
    simp only [isSEIRMSolOn_iff, hf]
  obtain ⟨x, hx_s, hx_m, -, -, hx_u⟩ := existsUnique_seirm_sol_on_Icc (V := noVaccinePolicy K)
    (Ubar := fun _ ↦ 0) (c₁ := c₁) (c₂ := c₂) (η := 0) hT hN hlam le_rfl hθ hx₀ (fun _ ↦ le_rfl)
    (fun _ ↦ (continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ by rw [noVaccinePolicy_apply])
    (fun k t _ ↦ (noVaccinePolicy_apply K k t).symm.le)
    (fun k t _ ↦ (noVaccinePolicy_apply K k t).le) (isSEIRMSupplyAdequate_zero N lam θ 0 T hx₀)
  exact ⟨x, (hs x).mpr hx_s, hx_m, fun y hy ↦ hx_u y ((hs y).mp hy)⟩

end SEIRMWellPosedness

/-! ## Repaired Feasibility Theorem for $\mathcal{SF}$ and $\mathcal{NF}$ -/

section SEIRMFeasibility

section StochSEIRM
variable {K : ℕ} {Ω : Type*} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ) (c₁ : Fin K → ℝ)
  (c₂ : Ω → Fin K → ℝ) (η : ℝ) (θ : Ω → SEIRParam) (T tStart tEnd : ℝ) (B : ℝ → ℝ)
  (U : Fin K → ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin K × Fin 5)) (V : VaccinePolicy K)
/-- Feasibility of a vaccine policy `V` in the stochastic SEIRM problem $\mathcal{SF}$. -/
def IsStochSEIRMFeasible : Prop := IsBudgetFeasiblePolicy T tStart tEnd B U V ∧
  ∃ (x : Ω → ℝ → EuclideanSpace ℝ (Fin K × Fin 5)) (Ipeak : Ω → ℝ),
    (∀ ω, IsSEIRMSolOn N lam c₁ (c₂ ω) η (θ ω) V T x₀ (x ω)) ∧
    (∀ ω, ∀ t ∈ Icc 0 T, totalInfected (x ω) t ≤ Ipeak ω)
theorem isStochSEIRMFeasible_def : IsStochSEIRMFeasible N lam c₁ c₂ η θ T tStart tEnd B U x₀ V =
    (IsBudgetFeasiblePolicy T tStart tEnd B U V ∧
      ∃ (x : Ω → ℝ → EuclideanSpace ℝ (Fin K × Fin 5)) (Ipeak : Ω → ℝ),
        (∀ ω, IsSEIRMSolOn N lam c₁ (c₂ ω) η (θ ω) V T x₀ (x ω)) ∧
        (∀ ω, ∀ t ∈ Icc 0 T, totalInfected (x ω) t ≤ Ipeak ω)) := by rfl
end StochSEIRM

section StochSEIRMThms
variable {K : ℕ} {Ω : Type*} {N : Fin K → ℝ} {lam : Fin K → Fin K → ℝ} {c₁ : Fin K → ℝ}
  {c₂ : Ω → Fin K → ℝ} {η : ℝ} {θ : Ω → SEIRParam} {T tStart tEnd : ℝ} {B : ℝ → ℝ}
  {U : Fin K → ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin K × Fin 5)} {V : VaccinePolicy K}
@[simp, grind =] theorem isStochSEIRMFeasible_iff :
    IsStochSEIRMFeasible N lam c₁ c₂ η θ T tStart tEnd B U x₀ V ↔
      IsBudgetFeasiblePolicy T tStart tEnd B U V ∧
        ∃ (x : Ω → ℝ → EuclideanSpace ℝ (Fin K × Fin 5)) (Ipeak : Ω → ℝ),
          (∀ ω, IsSEIRMSolOn N lam c₁ (c₂ ω) η (θ ω) V T x₀ (x ω)) ∧
          (∀ ω, ∀ t ∈ Icc 0 T, totalInfected (x ω) t ≤ Ipeak ω) := by rfl
/-- **Repaired feasibility equivalence for $\mathcal{SF}$**. -/
theorem isStochSEIRMFeasible_iff_isBudgetFeasiblePolicy {Ubar : Fin K → ℝ}
    (hT : 0 ≤ T) (hN : ∀ k, 0 < N k) (hlam : ∀ r k, 0 ≤ lam r k) (hη : 0 ≤ η)
    (hθ : ∀ ω, IsNonnegSEIRParam (θ ω)) (hx₀ : x₀ ∈ multiPopSimplex K 5 N)
    (hUbar_nn : ∀ k, 0 ≤ Ubar k) (hUbar : ∀ k, ∀ t ∈ Icc tStart tEnd, U k t ≤ Ubar k)
    (hSupp : ∀ ω, IsSEIRMSupplyAdequate N lam (θ ω) η Ubar T x₀)
    (hV_cont : ∀ k, ContinuousOn (V k) (Icc 0 T)) :
    IsStochSEIRMFeasible N lam c₁ c₂ η θ T tStart tEnd B U x₀ V ↔
      IsBudgetFeasiblePolicy T tStart tEnd B U V :=
  ⟨fun h ↦ (isStochSEIRMFeasible_iff.mp h).1, fun hV ↦ isStochSEIRMFeasible_iff.mpr ⟨hV,
    fun ω ↦ seirmTraj c₁ (c₂ ω) hT hN hlam hη (hθ ω) hx₀ hUbar_nn hV_cont
      (fun k _ ht ↦ hV.nonneg_on_Icc k ht)
      (fun k _ ht ↦ hV.le_bound_on_Icc hUbar_nn hUbar k ht) (hSupp ω),
    fun _ ↦ peakInfected T _, fun ω ↦ (seirmTraj_spec c₁ (c₂ ω) _ _ _ _ _ _ _ _ _ _ _).1,
    fun ω _ ht ↦ totalInfected_le_peakInfected
      (continuousOn_seirmTraj c₁ (c₂ ω) _ _ _ _ _ _ _ _ _ _ _) ht⟩⟩
end StochSEIRMThms

section NominalSEIRM
variable {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ) (c₁ c₂ : Fin K → ℝ) (η : ℝ)
  (θ : SEIRParam) (T tStart tEnd : ℝ) (B : ℝ → ℝ) (U : Fin K → ℝ → ℝ)
  (x₀ : EuclideanSpace ℝ (Fin K × Fin 5)) (V : VaccinePolicy K)
/-- Feasibility of a vaccine policy `V` in the nominal SEIRM problem $\mathcal{NF}$. -/
def IsNominalSEIRMFeasible : Prop := IsBudgetFeasiblePolicy T tStart tEnd B U V ∧
  ∃ (x : ℝ → EuclideanSpace ℝ (Fin K × Fin 5)) (Ipeak : ℝ),
    IsSEIRMSolOn N lam c₁ c₂ η θ V T x₀ x ∧ ∀ t ∈ Icc 0 T, totalInfected x t ≤ Ipeak
theorem isNominalSEIRMFeasible_def : IsNominalSEIRMFeasible N lam c₁ c₂ η θ T tStart tEnd B U x₀ V =
    (IsBudgetFeasiblePolicy T tStart tEnd B U V ∧
      ∃ (x : ℝ → EuclideanSpace ℝ (Fin K × Fin 5)) (Ipeak : ℝ),
        IsSEIRMSolOn N lam c₁ c₂ η θ V T x₀ x ∧ ∀ t ∈ Icc 0 T, totalInfected x t ≤ Ipeak) := by rfl
end NominalSEIRM

section NominalSEIRMThms
variable {K : ℕ} {N : Fin K → ℝ} {lam : Fin K → Fin K → ℝ} {c₁ c₂ : Fin K → ℝ} {η : ℝ}
  {θ : SEIRParam} {T tStart tEnd : ℝ} {B : ℝ → ℝ} {U : Fin K → ℝ → ℝ}
  {x₀ : EuclideanSpace ℝ (Fin K × Fin 5)} {V : VaccinePolicy K}
@[simp, grind =] theorem isNominalSEIRMFeasible_iff :
    IsNominalSEIRMFeasible N lam c₁ c₂ η θ T tStart tEnd B U x₀ V ↔
      IsBudgetFeasiblePolicy T tStart tEnd B U V ∧
        ∃ (x : ℝ → EuclideanSpace ℝ (Fin K × Fin 5)) (Ipeak : ℝ),
          IsSEIRMSolOn N lam c₁ c₂ η θ V T x₀ x ∧ ∀ t ∈ Icc 0 T, totalInfected x t ≤ Ipeak :=
  by rfl
/-- `IsNominalSEIRMFeasible` coincides with the `Ω = Unit` specialization of
`IsStochSEIRMFeasible`. -/
theorem isNominalSEIRMFeasible_iff_stochUnit :
    IsNominalSEIRMFeasible N lam c₁ c₂ η θ T tStart tEnd B U x₀ V ↔
      IsStochSEIRMFeasible (Ω := Unit) N lam c₁ (fun _ ↦ c₂) η (fun _ ↦ θ)
        T tStart tEnd B U x₀ V := by
  simp only [isNominalSEIRMFeasible_iff, isStochSEIRMFeasible_iff]
  exact ⟨fun ⟨hV, x, Ipeak, hx, hp⟩ ↦ ⟨hV, fun _ ↦ x, fun _ ↦ Ipeak, fun _ ↦ hx, fun _ ↦ hp⟩,
    fun ⟨hV, x, Ipeak, hx, hp⟩ ↦ ⟨hV, x (), Ipeak (), hx (), hp ()⟩⟩
/-- **Repaired nominal feasibility equivalence for $\mathcal{NF}$**. -/
theorem isNominalSEIRMFeasible_iff_isBudgetFeasiblePolicy {Ubar : Fin K → ℝ}
    (hT : 0 ≤ T) (hN : ∀ k, 0 < N k) (hlam : ∀ r k, 0 ≤ lam r k) (hη : 0 ≤ η)
    (hθ : IsNonnegSEIRParam θ) (hx₀ : x₀ ∈ multiPopSimplex K 5 N) (hUbar_nn : ∀ k, 0 ≤ Ubar k)
    (hUbar : ∀ k, ∀ t ∈ Icc tStart tEnd, U k t ≤ Ubar k)
    (hSupp : IsSEIRMSupplyAdequate N lam θ η Ubar T x₀)
    (hV_cont : ∀ k, ContinuousOn (V k) (Icc 0 T)) :
    IsNominalSEIRMFeasible N lam c₁ c₂ η θ T tStart tEnd B U x₀ V ↔
      IsBudgetFeasiblePolicy T tStart tEnd B U V :=
  isNominalSEIRMFeasible_iff_stochUnit.trans <|
    isStochSEIRMFeasible_iff_isBudgetFeasiblePolicy hT hN hlam hη (fun _ ↦ hθ) hx₀
      hUbar_nn hUbar (fun _ ↦ hSupp) hV_cont
end NominalSEIRMThms

end SEIRMFeasibility

/-! ## Corrected SEPIHRM Well-Posedness, Feasibility, and Printed Mass Growth -/

section SEPIHRMWellPosedness

section SEPIHRMCore
variable {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ) (θ : SEPIHRParam) (η : ℝ)
  (Ubar : Fin K → ℝ) (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin K × Fin 7))
/-- Time-dependent lower barrier for `S_k(t)` in the corrected multi-population SEPIHRM model. -/
noncomputable def sepihrmSusceptibleBarrier (k : Fin K) (t : ℝ) : ℝ :=
  Real.exp (-sepihrmMaxHazard N lam θ k * t) * x₀ (k, 0) - η * Ubar k * t
theorem sepihrmSusceptibleBarrier_def (k : Fin K) (t : ℝ) :
    sepihrmSusceptibleBarrier N lam θ η Ubar x₀ k t =
      Real.exp (-sepihrmMaxHazard N lam θ k * t) * x₀ (k, 0) - η * Ubar k * t := by rfl
@[simp, grind =] theorem sepihrmSusceptibleBarrier_zero (k : Fin K) :
    sepihrmSusceptibleBarrier N lam θ η Ubar x₀ k 0 = x₀ (k, 0) := by
  simp [sepihrmSusceptibleBarrier_def]
/-- `sepihrmSusceptibleBarrier` is continuous in time. -/
theorem continuous_sepihrmSusceptibleBarrier (k : Fin K) :
    Continuous (sepihrmSusceptibleBarrier N lam θ η Ubar x₀ k) := by
  unfold sepihrmSusceptibleBarrier; fun_prop
/-- Supply-adequacy condition keeping SEPIHRM susceptible compartments above `η * Ubar k`. -/
def IsSEPIHRMSupplyAdequate : Prop :=
  ∀ k : Fin K, (1 + T) * η * Ubar k ≤ Real.exp (-sepihrmMaxHazard N lam θ k * T) * x₀ (k, 0)
theorem isSEPIHRMSupplyAdequate_def : IsSEPIHRMSupplyAdequate N lam θ η Ubar T x₀ =
    (∀ k : Fin K, (1 + T) * η * Ubar k ≤ Real.exp (-sepihrmMaxHazard N lam θ k * T) * x₀ (k, 0)) :=
  by rfl
end SEPIHRMCore

section SEPIHRMCoreIff
variable {K : ℕ} {N : Fin K → ℝ} {lam : Fin K → Fin K → ℝ} {θ : SEPIHRParam} {η : ℝ}
  {Ubar : Fin K → ℝ} {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin K × Fin 7)}
@[simp, grind =] theorem isSEPIHRMSupplyAdequate_iff :
    IsSEPIHRMSupplyAdequate N lam θ η Ubar T x₀ ↔
      ∀ k : Fin K, (1 + T) * η * Ubar k ≤ Real.exp (-sepihrmMaxHazard N lam θ k * T) * x₀ (k, 0) :=
  by rfl
/-- Under `IsSEPIHRMSupplyAdequate`, `η * Ubar k ≤ sepihrmSusceptibleBarrier` on `[0, T]`. -/
theorem le_sepihrmSusceptibleBarrier_of_adequate (hN : ∀ k, 0 < N k) (hlam : ∀ r k, 0 ≤ lam r k)
    (hη : 0 ≤ η) (hα : 0 ≤ θ.α) (hx₀ : ∀ k, 0 ≤ x₀ (k, 0)) (hUbar : ∀ k, 0 ≤ Ubar k)
    (hSupp : IsSEPIHRMSupplyAdequate N lam θ η Ubar T x₀) {k : Fin K} {t : ℝ} (ht : t ∈ Icc 0 T) :
    η * Ubar k ≤ sepihrmSusceptibleBarrier N lam θ η Ubar x₀ k t :=
  rate_le_barrierFn_of_adequate (sepihrmMaxHazard_nonneg hN hlam hα) hx₀
    (fun j ↦ mul_nonneg hη (hUbar j))
    (fun j ↦ by simpa only [mul_assoc] using (isSEPIHRMSupplyAdequate_iff.mp hSupp) j) ht
end SEPIHRMCoreIff

/-- Zero supply cap `Ubar = 0` satisfies `IsSEPIHRMSupplyAdequate` for `x₀ ∈ multiPopSimplex`. -/
theorem isSEPIHRMSupplyAdequate_zero {K : ℕ} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (θ : SEPIHRParam) (η T : ℝ) {x₀ : EuclideanSpace ℝ (Fin K × Fin 7)}
    (hx₀ : x₀ ∈ multiPopSimplex K 7 N) : IsSEPIHRMSupplyAdequate N lam θ η (fun _ ↦ 0) T x₀ := by
  rw [isSEPIHRMSupplyAdequate_iff]; intro k; simp only [mul_zero]
  exact mul_nonneg (Real.exp_pos _).le ((mem_multiPopSimplex_iff.mp hx₀).1 k 0)

private lemma lipschitzOnWith_sepihrmField {K : ℕ} {N : Fin K → ℝ} (hN : ∀ k, 0 < N k)
    (lam : Fin K → Fin K → ℝ) (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEPIHRParam) (V : VaccinePolicy K)
    {R Mv : ℝ} (hR : 0 ≤ R) (hMv : 0 ≤ Mv) (S : Set (EuclideanSpace ℝ (Fin K × Fin 7)))
    (hS : ∀ x ∈ S, ∀ p, |x p| ≤ R) :
    ∃ L : ℝ≥0, ∀ s, (∀ k, |V k s| ≤ Mv) →
      LipschitzOnWith L (sepihrmField N lam c₁ c₂ η θ V s) S := by
  let C_inf := (∑ j : Fin K, (|θ.α| / N j) * ∑ r : Fin K, |lam r j|) * (2 * R + |η| * Mv)
  have hC_inf : 0 ≤ C_inf := mul_nonneg (Finset.sum_nonneg fun j _ ↦
    mul_nonneg (div_nonneg (abs_nonneg _) (hN j).le) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    (by positivity)
  let C : ℝ := C_inf + |θ.β| + |θ.δ₁| + |θ.δ₂| + |θ.δ₃| + |θ.γ₁| + |θ.γ₂| + |θ.γ₃|
  have hC : 0 ≤ C := by positivity
  refine ⟨⟨(Fintype.card (Fin K × Fin 7) : ℝ) * C, mul_nonneg (Nat.cast_nonneg _) hC⟩,
    fun s hVs ↦ lipschitzOnWith_of_coord_le hC fun x hx y hy ⟨k, c⟩ ↦ ?_⟩
  have hinf := abs_infForceTerm_sub_le hN lam c₁ c₂ η θ.α V (0 : Fin 7) 3 hR hMv hVs
    (hS x hx) (hS y hy) k
  have hd1 := abs_coord_sub_le x y (k, 1); have hd2 := abs_coord_sub_le x y (k, 2)
  have hd3 := abs_coord_sub_le x y (k, 3); have hd4 := abs_coord_sub_le x y (k, 4)
  have ha (r : ℝ) : 0 ≤ |r| := abs_nonneg r
  have hm {A : ℝ} (hA : A ≤ C) : A * ‖x - y‖ ≤ C * ‖x - y‖ :=
    mul_le_mul_of_nonneg_right hA (norm_nonneg _)
  rw [PiLp.sub_apply]; rcases fin7_cases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [sepihrmField_apply_S]
    change |(-η * V k s - infForceTerm N lam c₁ c₂ η θ.α V 0 3 s x k) -
      (-η * V k s - infForceTerm N lam c₁ c₂ η θ.α V 0 3 s y k)| ≤ C * ‖x - y‖
    rw [show (-η * V k s - infForceTerm N lam c₁ c₂ η θ.α V 0 3 s x k) -
      (-η * V k s - infForceTerm N lam c₁ c₂ η θ.α V 0 3 s y k) =
      -(infForceTerm N lam c₁ c₂ η θ.α V 0 3 s x k -
        infForceTerm N lam c₁ c₂ η θ.α V 0 3 s y k) by ring, abs_neg]
    exact hinf.trans (hm <| by
      dsimp only [C]; linarith [ha θ.β, ha θ.δ₁, ha θ.δ₂, ha θ.δ₃, ha θ.γ₁, ha θ.γ₂, ha θ.γ₃])
  · simp only [sepihrmField_apply_E]; exact abs_sub_inf_sub hinf hd1 (abs_add_le θ.β θ.δ₁)
      (by dsimp only [C]; linarith [ha θ.δ₂, ha θ.δ₃, ha θ.γ₁, ha θ.γ₂, ha θ.γ₃]) (norm_nonneg _)
  · simp only [sepihrmField_apply_P]; exact (abs_sub_mul2 hd1 hd2).trans (hm <| by
      have := abs_add_le θ.δ₂ θ.γ₂; dsimp only [C]; linarith [ha θ.β, ha θ.δ₃, ha θ.γ₁, ha θ.γ₃])
  · simp only [sepihrmField_apply_I]; exact (abs_sub_mul2 hd1 hd3).trans (hm <| by
      have := abs_add_le θ.γ₁ θ.δ₃; dsimp only [C]; linarith [ha θ.δ₁, ha θ.δ₂, ha θ.γ₂, ha θ.γ₃])
  · simp only [sepihrmField_apply_H]
    have hH := abs_sub_add3 (a := θ.δ₂) (b := θ.δ₃) (c := -θ.γ₃) hd2 hd3 hd4
    simp only [neg_mul, ← sub_eq_add_neg, abs_neg] at hH
    exact hH.trans (hm <| by dsimp only [C]; linarith [ha θ.β, ha θ.δ₁, ha θ.γ₁, ha θ.γ₂])
  · simp only [sepihrmField_apply_R]; exact (abs_sub_add3 hd3 hd2 hd4).trans
      (hm <| by dsimp only [C]; linarith [ha θ.β, ha θ.δ₁, ha θ.δ₂, ha θ.δ₃])
  · simp only [sepihrmField_apply_M, sub_self, abs_zero]; exact mul_nonneg hC (norm_nonneg _)

/-- **Global well-posedness and barrier simplex invariance for the corrected multi-population
SEPIHRM ODE**. -/
theorem existsUnique_sepihrm_sol_on_Icc {K : ℕ} {N : Fin K → ℝ} {lam : Fin K → Fin K → ℝ}
    {c₁ c₂ : Fin K → ℝ} {η : ℝ} {θ : SEPIHRParam} {V : VaccinePolicy K} {Ubar : Fin K → ℝ}
    {T : ℝ} {x₀ : EuclideanSpace ℝ (Fin K × Fin 7)} (hT : 0 ≤ T) (hN : ∀ k, 0 < N k)
    (hlam : ∀ r k, 0 ≤ lam r k) (hη : 0 ≤ η) (hθ : IsNonnegSEPIHRParam θ)
    (hx₀ : x₀ ∈ multiPopSimplex K 7 N) (hUbar_nn : ∀ k, 0 ≤ Ubar k)
    (hV_cont : ∀ k, ContinuousOn (V k) (Icc 0 T)) (hV_nn : ∀ k, ∀ t ∈ Icc 0 T, 0 ≤ V k t)
    (hV_le : ∀ k, ∀ t ∈ Icc 0 T, V k t ≤ Ubar k)
    (hSupp : IsSEPIHRMSupplyAdequate N lam θ η Ubar T x₀) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin K × Fin 7),
      IsSEPIHRMSolOn N lam c₁ c₂ η θ V T x₀ x ∧ (∀ t ∈ Icc 0 T, x t ∈ multiPopSimplex K 7 N) ∧
      (∀ k, ∀ t ∈ Icc 0 T, sepihrmSusceptibleBarrier N lam θ η Ubar x₀ k t ≤ x t (k, 0)) ∧
      (∀ k, ∀ t ∈ Icc 0 T, η * V k t ≤ x t (k, 0)) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin K × Fin 7),
        IsSEPIHRMSolOn N lam c₁ c₂ η θ V T x₀ y → EqOn y x (Icc 0 T) := by
  obtain ⟨hα, hβ, hδ₁, hδ₂, hδ₃, hγ₁, hγ₂, hγ₃⟩ := isNonnegSEPIHRParam_iff.mp hθ
  have hx₀_s := mem_multiPopSimplex_iff.mp hx₀
  have hcont : ∀ z : ℝ → EuclideanSpace ℝ (Fin K × Fin 7),
      ContinuousOn z (Icc 0 T) → ContinuousOn (fun t ↦ sepihrmField N lam c₁ c₂ η θ V t (z t))
        (Icc 0 T) := fun _ hz ↦
    (EuclideanSpace.equiv (Fin K × Fin 7) ℝ).symm.continuous.comp_continuousOn <|
      continuousOn_pi.mpr fun ⟨k, c⟩ ↦ by
        have hVk := hV_cont k
        have hu := (continuous_onsetSigmoid (c₁ k) (c₂ k)).continuousOn (s := Icc 0 T)
        have hc0 (j : Fin K) (d : Fin 7) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (j, d)).continuous.comp_continuousOn hz
        rcases fin7_cases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [sepihrmField_apply_S, sepihrmField_apply_E, sepihrmField_apply_P,
            sepihrmField_apply_I, sepihrmField_apply_H, sepihrmField_apply_R,
            sepihrmField_apply_M] <;> fun_prop
  obtain ⟨x, hx_cont, hx_0, hx_dIcc, hx_dIoo, hx_simp, hx_bar, hx_V, hx_uniq⟩ :=
    existsUnique_barrier_sol_on_Icc hT hN hlam hη hα (sepihrmMaxHazard_def N lam θ) hx₀ hUbar_nn
      hV_nn hV_le (isSEPIHRMSupplyAdequate_iff.mp hSupp) hcont
      (fun R Mv hR hMv S hS ↦ lipschitzOnWith_sepihrmField hN lam c₁ c₂ η θ V hR hMv S hS)
      (fun _ _ y k ↦ sum_sepihrmField_eq_zero N lam c₁ c₂ η θ V _ y k)
      (fun t y k ↦ sepihrmField_apply_S N lam c₁ c₂ η θ V t y k)
      fun t ht y hy hy_bar k c hc hyc ↦ by
        have htcc := Ioo_subset_Icc_self ht; have hy_b := mem_multiPopBox_iff.mp hy
        rcases fin7_cases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hc
        · rw [sepihrmField_apply_E, hyc, mul_zero, sub_zero]
          exact infForceTerm_nonneg_of_barrier hN hlam hη hα (sepihrmMaxHazard_nonneg hN hlam hα)
            (fun j ↦ hx₀_s.1 j 0) hUbar_nn hV_le (isSEPIHRMSupplyAdequate_iff.mp hSupp) htcc
            hy_bar (fun r ↦ (hy_b (r, 3)).1) k
        · rw [sepihrmField_apply_P, hyc, mul_zero, sub_zero]; exact mul_nonneg hδ₁ (hy_b (k, 1)).1
        · rw [sepihrmField_apply_I, hyc, mul_zero, sub_zero]; exact mul_nonneg hβ (hy_b (k, 1)).1
        · rw [sepihrmField_apply_H, hyc, mul_zero, sub_zero]
          exact add_nonneg (mul_nonneg hδ₂ (hy_b (k, 2)).1) (mul_nonneg hδ₃ (hy_b (k, 3)).1)
        · rw [sepihrmField_apply_R]; exact add_nonneg
            (add_nonneg (mul_nonneg hγ₁ (hy_b (k, 3)).1) (mul_nonneg hγ₂ (hy_b (k, 2)).1))
            (mul_nonneg hγ₃ (hy_b (k, 4)).1)
        · rw [sepihrmField_apply_M]; exact mul_nonneg hη (hV_nn k t htcc)
  exact ⟨x, isSEPIHRMSolOn_iff.mpr ⟨hx_cont, hx_0, hx_dIcc, hx_dIoo⟩, hx_simp, hx_bar, hx_V,
    fun y hy ↦ by
      obtain ⟨hy_c, hy_0, -, hy_d⟩ := isSEPIHRMSolOn_iff.mp hy; exact hx_uniq y hy_c hy_0 hy_d⟩

section SEPIHRMTrajCore
variable {K : ℕ} {N : Fin K → ℝ} {lam : Fin K → Fin K → ℝ} (c₁ c₂ : Fin K → ℝ) {η : ℝ}
  {θ : SEPIHRParam} {V : VaccinePolicy K} {Ubar : Fin K → ℝ} {T : ℝ}
  {x₀ : EuclideanSpace ℝ (Fin K × Fin 7)} (hT : 0 ≤ T) (hN : ∀ k, 0 < N k)
  (hlam : ∀ r k, 0 ≤ lam r k) (hη : 0 ≤ η) (hθ : IsNonnegSEPIHRParam θ)
  (hx₀ : x₀ ∈ multiPopSimplex K 7 N) (hUbar_nn : ∀ k, 0 ≤ Ubar k)
  (hV_cont : ∀ k, ContinuousOn (V k) (Icc 0 T)) (hV_nn : ∀ k, ∀ t ∈ Icc 0 T, 0 ≤ V k t)
  (hV_le : ∀ k, ∀ t ∈ Icc 0 T, V k t ≤ Ubar k) (hSupp : IsSEPIHRMSupplyAdequate N lam θ η Ubar T x₀)
/-- Canonical SEPIHRM trajectory on `[0, T]` extracted from `existsUnique_sepihrm_sol_on_Icc`. -/
noncomputable def sepihrmTraj : ℝ → EuclideanSpace ℝ (Fin K × Fin 7) :=
  (existsUnique_sepihrm_sol_on_Icc (c₁ := c₁) (c₂ := c₂) hT hN hlam hη hθ hx₀ hUbar_nn hV_cont
    hV_nn hV_le hSupp).choose
theorem sepihrmTraj_def :
    sepihrmTraj c₁ c₂ hT hN hlam hη hθ hx₀ hUbar_nn hV_cont hV_nn hV_le hSupp =
      (existsUnique_sepihrm_sol_on_Icc (c₁ := c₁) (c₂ := c₂) hT hN hlam hη hθ hx₀ hUbar_nn
        hV_cont hV_nn hV_le hSupp).choose := by rfl
/-- Full existence, simplex invariance, barrier bound, and uniqueness spec for `sepihrmTraj`. -/
theorem sepihrmTraj_spec : IsSEPIHRMSolOn N lam c₁ c₂ η θ V T x₀
      (sepihrmTraj c₁ c₂ hT hN hlam hη hθ hx₀ hUbar_nn hV_cont hV_nn hV_le hSupp) ∧
    (∀ t ∈ Icc 0 T, sepihrmTraj c₁ c₂ hT hN hlam hη hθ hx₀ hUbar_nn hV_cont hV_nn hV_le hSupp t ∈
      multiPopSimplex K 7 N) ∧
    (∀ k, ∀ t ∈ Icc 0 T, sepihrmSusceptibleBarrier N lam θ η Ubar x₀ k t ≤
      sepihrmTraj c₁ c₂ hT hN hlam hη hθ hx₀ hUbar_nn hV_cont hV_nn hV_le hSupp t (k, 0)) ∧
    (∀ k, ∀ t ∈ Icc 0 T, η * V k t ≤
      sepihrmTraj c₁ c₂ hT hN hlam hη hθ hx₀ hUbar_nn hV_cont hV_nn hV_le hSupp t (k, 0)) ∧
    ∀ y : ℝ → EuclideanSpace ℝ (Fin K × Fin 7), IsSEPIHRMSolOn N lam c₁ c₂ η θ V T x₀ y →
      EqOn y (sepihrmTraj c₁ c₂ hT hN hlam hη hθ hx₀ hUbar_nn hV_cont hV_nn hV_le hSupp)
        (Icc 0 T) :=
  (existsUnique_sepihrm_sol_on_Icc (c₁ := c₁) (c₂ := c₂) hT hN hlam hη hθ hx₀ hUbar_nn hV_cont
    hV_nn hV_le hSupp).choose_spec
/-- `sepihrmTraj` is continuous on `[0, T]`. -/
theorem continuousOn_sepihrmTraj : ContinuousOn
    (sepihrmTraj c₁ c₂ hT hN hlam hη hθ hx₀ hUbar_nn hV_cont hV_nn hV_le hSupp) (Icc 0 T) :=
  (isSEPIHRMSolOn_iff.mp (sepihrmTraj_spec c₁ c₂ _ _ _ _ _ _ _ _ _ _ _).1).1
@[simp, grind =] theorem sepihrmTraj_zero :
    sepihrmTraj c₁ c₂ hT hN hlam hη hθ hx₀ hUbar_nn hV_cont hV_nn hV_le hSupp 0 = x₀ :=
  (isSEPIHRMSolOn_iff.mp (sepihrmTraj_spec c₁ c₂ _ _ _ _ _ _ _ _ _ _ _).1).2.1
/-- `sepihrmTraj` remains in `multiPopSimplex K 7 N` for all `t ∈ [0, T]`. -/
theorem sepihrmTraj_mem_multiPopSimplex {t : ℝ} (ht : t ∈ Icc 0 T) :
    sepihrmTraj c₁ c₂ hT hN hlam hη hθ hx₀ hUbar_nn hV_cont hV_nn hV_le hSupp t ∈
      multiPopSimplex K 7 N :=
  (sepihrmTraj_spec c₁ c₂ _ _ _ _ _ _ _ _ _ _ _).2.1 t ht
/-- Any continuous SEPIHRM solution on `[0, T]` starting at `x₀` agrees with `sepihrmTraj`. -/
theorem eqOn_sepihrmTraj_of_sol {y : ℝ → EuclideanSpace ℝ (Fin K × Fin 7)}
    (hy : IsSEPIHRMSolOn N lam c₁ c₂ η θ V T x₀ y) :
    EqOn y (sepihrmTraj c₁ c₂ hT hN hlam hη hθ hx₀ hUbar_nn hV_cont hV_nn hV_le hSupp) (Icc 0 T) :=
  (sepihrmTraj_spec c₁ c₂ _ _ _ _ _ _ _ _ _ _ _).2.2.2.2 y hy
end SEPIHRMTrajCore

/-- **Unconditional global well-posedness for the no-vaccination SEPIHRM ODE**. -/
theorem existsUnique_sepihrm_noVaccine_sol_on_Icc {K : ℕ} {N : Fin K → ℝ}
    {lam : Fin K → Fin K → ℝ} {c₁ c₂ : Fin K → ℝ} {η : ℝ} {θ : SEPIHRParam} {T : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin K × Fin 7)} (hT : 0 ≤ T) (hN : ∀ k, 0 < N k)
    (hlam : ∀ r k, 0 ≤ lam r k) (hθ : IsNonnegSEPIHRParam θ) (hx₀ : x₀ ∈ multiPopSimplex K 7 N) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin K × Fin 7),
      IsSEPIHRMSolOn N lam c₁ c₂ η θ (noVaccinePolicy K) T x₀ x ∧
      (∀ t ∈ Icc 0 T, x t ∈ multiPopSimplex K 7 N) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin K × Fin 7),
        IsSEPIHRMSolOn N lam c₁ c₂ η θ (noVaccinePolicy K) T x₀ y → EqOn y x (Icc 0 T) := by
  have hf : sepihrmField N lam c₁ c₂ η θ (noVaccinePolicy K) =
      sepihrmField N lam c₁ c₂ 0 θ (noVaccinePolicy K) := by
    funext t z; ext ⟨k, c⟩; rcases fin7_cases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [sepihrmField_apply_S, sepihrmField_apply_E, sepihrmField_apply_P,
        sepihrmField_apply_I, sepihrmField_apply_H, sepihrmField_apply_R, sepihrmField_apply_M,
        noVaccinePolicy_apply, mul_zero]
  have hs z : IsSEPIHRMSolOn N lam c₁ c₂ η θ (noVaccinePolicy K) T x₀ z ↔
      IsSEPIHRMSolOn N lam c₁ c₂ 0 θ (noVaccinePolicy K) T x₀ z := by
    simp only [isSEPIHRMSolOn_iff, hf]
  obtain ⟨x, hx_s, hx_m, -, -, hx_u⟩ := existsUnique_sepihrm_sol_on_Icc (V := noVaccinePolicy K)
    (Ubar := fun _ ↦ 0) (c₁ := c₁) (c₂ := c₂) (η := 0) hT hN hlam le_rfl hθ hx₀ (fun _ ↦ le_rfl)
    (fun _ ↦ (continuousOn_const (c := (0 : ℝ))).congr fun _ _ ↦ by rw [noVaccinePolicy_apply])
    (fun k t _ ↦ (noVaccinePolicy_apply K k t).symm.le)
    (fun k t _ ↦ (noVaccinePolicy_apply K k t).le) (isSEPIHRMSupplyAdequate_zero N lam θ 0 T hx₀)
  exact ⟨x, (hs x).mpr hx_s, hx_m, fun y hy ↦ hx_u y ((hs y).mp hy)⟩

section StochSEPIHRM
variable {K : ℕ} {Ω : Type*} (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ) (c₁ : Fin K → ℝ)
  (c₂ : Ω → Fin K → ℝ) (η : ℝ) (θ : Ω → SEPIHRParam) (T tStart tEnd : ℝ) (B : ℝ → ℝ)
  (U : Fin K → ℝ → ℝ) (x₀ : EuclideanSpace ℝ (Fin K × Fin 7)) (V : VaccinePolicy K)
/-- Feasibility of a vaccine policy `V` in the stochastic SEPIHRM peak-hospitalization problem. -/
def IsStochSEPIHRMFeasible : Prop := IsBudgetFeasiblePolicy T tStart tEnd B U V ∧
  ∃ (x : Ω → ℝ → EuclideanSpace ℝ (Fin K × Fin 7)) (Hpeak : Ω → ℝ),
    (∀ ω, IsSEPIHRMSolOn N lam c₁ (c₂ ω) η (θ ω) V T x₀ (x ω)) ∧
    (∀ ω, ∀ t ∈ Icc 0 T, totalHospitalized (x ω) t ≤ Hpeak ω)
theorem isStochSEPIHRMFeasible_def : IsStochSEPIHRMFeasible N lam c₁ c₂ η θ T tStart tEnd B U x₀ V =
    (IsBudgetFeasiblePolicy T tStart tEnd B U V ∧
      ∃ (x : Ω → ℝ → EuclideanSpace ℝ (Fin K × Fin 7)) (Hpeak : Ω → ℝ),
        (∀ ω, IsSEPIHRMSolOn N lam c₁ (c₂ ω) η (θ ω) V T x₀ (x ω)) ∧
        (∀ ω, ∀ t ∈ Icc 0 T, totalHospitalized (x ω) t ≤ Hpeak ω)) := by rfl
end StochSEPIHRM

section StochSEPIHRMThms
variable {K : ℕ} {Ω : Type*} {N : Fin K → ℝ} {lam : Fin K → Fin K → ℝ} {c₁ : Fin K → ℝ}
  {c₂ : Ω → Fin K → ℝ} {η : ℝ} {θ : Ω → SEPIHRParam} {T tStart tEnd : ℝ} {B : ℝ → ℝ}
  {U : Fin K → ℝ → ℝ} {x₀ : EuclideanSpace ℝ (Fin K × Fin 7)} {V : VaccinePolicy K}
@[simp, grind =] theorem isStochSEPIHRMFeasible_iff :
    IsStochSEPIHRMFeasible N lam c₁ c₂ η θ T tStart tEnd B U x₀ V ↔
      IsBudgetFeasiblePolicy T tStart tEnd B U V ∧
        ∃ (x : Ω → ℝ → EuclideanSpace ℝ (Fin K × Fin 7)) (Hpeak : Ω → ℝ),
          (∀ ω, IsSEPIHRMSolOn N lam c₁ (c₂ ω) η (θ ω) V T x₀ (x ω)) ∧
          (∀ ω, ∀ t ∈ Icc 0 T, totalHospitalized (x ω) t ≤ Hpeak ω) := by rfl
/-- **Repaired feasibility equivalence for stochastic SEPIHRM**. -/
theorem isStochSEPIHRMFeasible_iff_isBudgetFeasiblePolicy {Ubar : Fin K → ℝ}
    (hT : 0 ≤ T) (hN : ∀ k, 0 < N k) (hlam : ∀ r k, 0 ≤ lam r k) (hη : 0 ≤ η)
    (hθ : ∀ ω, IsNonnegSEPIHRParam (θ ω)) (hx₀ : x₀ ∈ multiPopSimplex K 7 N)
    (hUbar_nn : ∀ k, 0 ≤ Ubar k) (hUbar : ∀ k, ∀ t ∈ Icc tStart tEnd, U k t ≤ Ubar k)
    (hSupp : ∀ ω, IsSEPIHRMSupplyAdequate N lam (θ ω) η Ubar T x₀)
    (hV_cont : ∀ k, ContinuousOn (V k) (Icc 0 T)) :
    IsStochSEPIHRMFeasible N lam c₁ c₂ η θ T tStart tEnd B U x₀ V ↔
      IsBudgetFeasiblePolicy T tStart tEnd B U V :=
  ⟨fun h ↦ (isStochSEPIHRMFeasible_iff.mp h).1, fun hV ↦ isStochSEPIHRMFeasible_iff.mpr ⟨hV,
    fun ω ↦ sepihrmTraj c₁ (c₂ ω) hT hN hlam hη (hθ ω) hx₀ hUbar_nn hV_cont
      (fun k _ ht ↦ hV.nonneg_on_Icc k ht)
      (fun k _ ht ↦ hV.le_bound_on_Icc hUbar_nn hUbar k ht) (hSupp ω),
    fun _ ↦ peakHospitalized T _, fun ω ↦ (sepihrmTraj_spec c₁ (c₂ ω) _ _ _ _ _ _ _ _ _ _ _).1,
    fun ω _ ht ↦ totalHospitalized_le_peakHospitalized
      (continuousOn_sepihrmTraj c₁ (c₂ ω) _ _ _ _ _ _ _ _ _ _ _) ht⟩⟩
end StochSEPIHRMThms

section PrintedSEPIHRM
variable {K : ℕ} {N : Fin K → ℝ} {lam : Fin K → Fin K → ℝ} {c₁ c₂ : Fin K → ℝ} {η v T : ℝ}
  {θ : SEPIHRParam} {x₀ : EuclideanSpace ℝ (Fin K × Fin 7)}
  {x : ℝ → EuclideanSpace ℝ (Fin K × Fin 7)}
/-- **Printed-SEPIHRM mass-conservation violation**: under `sepihrmFieldPrinted` and constant
vaccination `v`, sub-population `k`'s mass grows linearly as `(∑ c, x₀ (k, c)) + η * v * t`. -/
theorem sum_sepihrmPrinted_sol_eq_add (hx_cont : ContinuousOn x (Icc 0 T)) (hx₀ : x 0 = x₀)
    (hx_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt x (sepihrmFieldPrinted N lam c₁ c₂ η θ (fun _ _ ↦ v) t (x t)) t)
    (k : Fin K) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ∑ c : Fin 7, x t (k, c) = (∑ c : Fin 7, x₀ (k, c)) + η * v * t := by
  have hcoord (c : Fin 7) : ContinuousOn (fun s ↦ x s (k, c)) (Icc 0 T) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (k, c)).continuous.comp_continuousOn hx_cont
  have hsum_deriv : ∀ s ∈ Ioo 0 T, HasDerivAt (fun r ↦ ∑ c : Fin 7, x r (k, c)) (η * v) s := by
    intro s hs
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun (c : Fin 7) _ ↦
      (EuclideanSpace.proj (𝕜 := ℝ) (k, c)).hasFDerivAt.comp_hasDerivAt s (hx_deriv s hs)
    change HasDerivAt (fun r ↦ ∑ c : Fin 7, x r (k, c))
      (∑ c : Fin 7, sepihrmFieldPrinted N lam c₁ c₂ η θ (fun _ _ ↦ v) s (x s) (k, c)) s at hd
    simpa only [sum_sepihrmFieldPrinted_eq] using hd
  simpa only [hx₀] using eq_add_mul_of_hasDerivAt_const (by fun_prop) hsum_deriv ht
/-- Whenever `0 < η`, `0 < v`, and `0 < t`, any printed-SEPIHRM solution starting in
`multiPopSimplex K 7 N` strictly exceeds `N k` and leaves `multiPopSimplex K 7 N`. -/
theorem sum_sepihrmPrinted_sol_gt (hx₀_simp : x₀ ∈ multiPopSimplex K 7 N)
    (hx_cont : ContinuousOn x (Icc 0 T)) (hx₀ : x 0 = x₀)
    (hx_deriv : ∀ t ∈ Ioo 0 T,
      HasDerivAt x (sepihrmFieldPrinted N lam c₁ c₂ η θ (fun _ _ ↦ v) t (x t)) t)
    (hη : 0 < η) (hv : 0 < v) (k : Fin K) {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    N k < ∑ c : Fin 7, x t (k, c) ∧ x t ∉ multiPopSimplex K 7 N := by
  have heq := sum_sepihrmPrinted_sol_eq_add hx_cont hx₀ hx_deriv k ⟨ht0.le, htT⟩
  rw [(mem_multiPopSimplex_iff.mp hx₀_simp).2 k] at heq
  have hgt : N k < ∑ c : Fin 7, x t (k, c) := by rw [heq]; linarith [mul_pos (mul_pos hη hv) ht0]
  exact ⟨hgt, fun hmem ↦ hgt.ne' ((mem_multiPopSimplex_iff.mp hmem).2 k)⟩

/-- Disease-free initial state `(S = N, E = P = I = H = R = M = 0)` on `Fin K × Fin 7`. -/
def sepihrmPrintedInit {K : ℕ} (N : Fin K → ℝ) : EuclideanSpace ℝ (Fin K × Fin 7) :=
  WithLp.toLp 2 fun p : Fin K × Fin 7 ↦ if p.2 = 0 then N p.1 else 0
theorem sepihrmPrintedInit_def {K : ℕ} (N : Fin K → ℝ) : sepihrmPrintedInit N =
    WithLp.toLp 2 fun p : Fin K × Fin 7 ↦ if p.2 = 0 then N p.1 else 0 := by rfl
@[simp, grind =] theorem sepihrmPrintedInit_apply {K : ℕ} (N : Fin K → ℝ) (p : Fin K × Fin 7) :
    sepihrmPrintedInit N p = if p.2 = 0 then N p.1 else 0 := by rfl

/-- Closed-form constant-vaccination solution `(S = N, E = P = I = H = R = 0, M = η * v * t)`
satisfying the printed SEPIHRM ODE `sepihrmFieldPrinted`. -/
noncomputable def sepihrmPrintedSol {K : ℕ} (N : Fin K → ℝ) (η v t : ℝ) :
    EuclideanSpace ℝ (Fin K × Fin 7) :=
  WithLp.toLp 2 fun p : Fin K × Fin 7 ↦
    if p.2 = 0 then N p.1 else if p.2 = 6 then η * v * t else 0
theorem sepihrmPrintedSol_def {K : ℕ} (N : Fin K → ℝ) (η v t : ℝ) :
    sepihrmPrintedSol N η v t = WithLp.toLp 2 fun p : Fin K × Fin 7 ↦
      if p.2 = 0 then N p.1 else if p.2 = 6 then η * v * t else 0 := by rfl
@[simp, grind =] theorem sepihrmPrintedSol_apply {K : ℕ} (N : Fin K → ℝ) (η v t : ℝ)
    (p : Fin K × Fin 7) : sepihrmPrintedSol N η v t p =
      if p.2 = 0 then N p.1 else if p.2 = 6 then η * v * t else 0 := by rfl

/-- `sepihrmPrintedInit N` lies in `multiPopSimplex K 7 N` whenever `0 ≤ N k` for all `k`. -/
theorem sepihrmPrintedInit_mem_multiPopSimplex {K : ℕ} {N : Fin K → ℝ} (hN : ∀ k, 0 ≤ N k) :
    sepihrmPrintedInit N ∈ multiPopSimplex K 7 N := by
  rw [mem_multiPopSimplex_iff]; refine ⟨fun k c ↦ ?_, fun k ↦ ?_⟩
  · rcases fin7_cases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hN k]
  · rw [Fin.sum_univ_seven]; simp

/-- `sepihrmPrintedSol N η v` is an exact global solution of `sepihrmFieldPrinted` under constant
vaccination `v`. -/
theorem sepihrmPrintedSol_hasDerivAt (K : ℕ) (N : Fin K → ℝ) (lam : Fin K → Fin K → ℝ)
    (c₁ c₂ : Fin K → ℝ) (η : ℝ) (θ : SEPIHRParam) (v t : ℝ) :
    HasDerivAt (sepihrmPrintedSol N η v)
      (sepihrmFieldPrinted N lam c₁ c₂ η θ (fun _ _ ↦ v) t (sepihrmPrintedSol N η v t)) t := by
  let xInit : EuclideanSpace ℝ (Fin K × Fin 7) := sepihrmPrintedInit N
  let e₆ : EuclideanSpace ℝ (Fin K × Fin 7) :=
    WithLp.toLp 2 fun p : Fin K × Fin 7 ↦ if p.2 = 6 then (1 : ℝ) else 0
  have hsol_eq : sepihrmPrintedSol N η v = fun s : ℝ ↦ xInit + (η * v * s) • e₆ := by
    ext s ⟨k, c⟩; rcases fin7_cases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [xInit, e₆]
  have hd := (hasDerivAt_const t xInit).fun_add
    ((((hasDerivAt_id' t).const_mul (η * v)).congr_deriv (mul_one _)).smul_const e₆)
  rw [← hsol_eq] at hd
  refine hd.congr_deriv ?_
  ext ⟨k, c⟩; rcases fin7_cases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sepihrmFieldPrinted_def, e₆]

/-- Non-vacuity witness for `sum_sepihrmPrinted_sol_gt`: starting from `sepihrmPrintedInit`,
`sepihrmPrintedSol` solves `sepihrmFieldPrinted` with constant vaccination `v = 1` and strictly
exceeds the total-population simplex at `t = 1`. -/
theorem sepihrmPrinted_mass_growth_witness :
    let N : Fin 1 → ℝ := fun _ ↦ 1
    let x₀ := sepihrmPrintedInit N
    let x := sepihrmPrintedSol N 1 1
    x₀ ∈ multiPopSimplex 1 7 N ∧ ContinuousOn x (Icc 0 1) ∧ x 0 = x₀ ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt x
        (sepihrmFieldPrinted N (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 1 trueSEPIHRParam
          (fun _ _ ↦ 1) t (x t)) t) ∧
      N 0 < ∑ c : Fin 7, x 1 (0, c) ∧ x 1 ∉ multiPopSimplex 1 7 N := by
  intro N x₀ x
  have hx₀ : x₀ ∈ multiPopSimplex 1 7 N :=
    sepihrmPrintedInit_mem_multiPopSimplex fun _ ↦ zero_le_one
  have hd : ∀ t : ℝ, HasDerivAt x
      (sepihrmFieldPrinted N (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 1 trueSEPIHRParam
        (fun _ _ ↦ 1) t (x t)) t :=
    fun t ↦ sepihrmPrintedSol_hasDerivAt 1 N (fun _ _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) 1
      trueSEPIHRParam 1 t
  have hcont : ContinuousOn x (Icc 0 1) :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hd t).continuousAt).continuousOn
  have h0 : x 0 = x₀ := by
    ext ⟨k, c⟩; rcases fin7_cases c with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [x, x₀]
  have hgt := sum_sepihrmPrinted_sol_gt hx₀ hcont h0 (fun t _ ↦ hd t)
    zero_lt_one zero_lt_one 0 zero_lt_one le_rfl
  exact ⟨hx₀, hcont, h0, fun t _ ↦ hd t, hgt.1, hgt.2⟩
end PrintedSEPIHRM

end SEPIHRMWellPosedness

/-! ## Intended-Domain Non-Vacuity Benchmark (`K = 3` Multi-Population SEIRM) -/

section NonVacuityBenchmark

/-- Uniform three-city sub-population sizes `N = (1000, 1000, 1000)`. -/
def benchmarkPop3 : Fin 3 → ℝ := fun _ ↦ 1000
theorem benchmarkPop3_def : benchmarkPop3 = fun _ : Fin 3 ↦ (1000 : ℝ) := by rfl
@[simp, grind =] theorem benchmarkPop3_apply (k : Fin 3) : benchmarkPop3 k = 1000 := by rfl

/-- Initial state for the `K = 3` multi-population SEIRM benchmark: `S_k = 990, I_k = 10`. -/
def benchmarkPop3Init : EuclideanSpace ℝ (Fin 3 × Fin 5) :=
  WithLp.toLp 2 fun p : Fin 3 × Fin 5 ↦ if p.2 = 0 then 990 else if p.2 = 2 then 10 else 0
theorem benchmarkPop3Init_def : benchmarkPop3Init = WithLp.toLp 2 fun p : Fin 3 × Fin 5 ↦
    if p.2 = 0 then 990 else if p.2 = 2 then 10 else 0 := by rfl
/-- `benchmarkPop3Init` lies in `multiPopSimplex 3 5 benchmarkPop3`. -/
theorem benchmarkPop3Init_mem_multiPopSimplex :
    benchmarkPop3Init ∈ multiPopSimplex 3 5 benchmarkPop3 := by
  rw [mem_multiPopSimplex_iff]; refine ⟨fun k c ↦ ?_, fun k ↦ ?_⟩
  · rcases fin5_cases c with rfl | rfl | rfl | rfl | rfl <;> simp [benchmarkPop3Init_def]
  · rw [Fin.sum_univ_five]; simp [benchmarkPop3Init_def, benchmarkPop3_apply]; norm_num

/-- Nonzero constant vaccine allocation policy `V_k(t) = 1` for the `K = 3` benchmark. -/
def benchmarkPop3Policy : VaccinePolicy 3 := fun _ _ ↦ 1
theorem benchmarkPop3Policy_def : benchmarkPop3Policy = fun (_ : Fin 3) (_ : ℝ) ↦ (1 : ℝ) := by rfl
@[simp, grind =] theorem benchmarkPop3Policy_apply (k : Fin 3) (t : ℝ) :
    benchmarkPop3Policy k t = 1 := by rfl

/-- Intended-domain non-vacuity witness for `isStochSEIRMFeasible_iff_isBudgetFeasiblePolicy` and
`existsUnique_seirm_sol_on_Icc` on `K = 3` populations (`baseMobilityMatrix 3`, `trueSEIRParam`). -/
theorem benchmarkPop3_nonvacuity :
    let c₂ : Fin 2 → Fin 3 → ℝ := fun ω ↦ if ω = 0 then ![0, 1 / 2, 1] else ![1 / 2, 1, 3 / 2]
    benchmarkPop3Init ∈ multiPopSimplex 3 5 benchmarkPop3 ∧
      trueSEIRParam ∈ seirSamplingBox ∧ IsNonnegSEIRParam trueSEIRParam ∧
      IsBudgetFeasiblePolicy 1 0 1 (fun _ ↦ 3) (fun _ _ ↦ 1) benchmarkPop3Policy ∧
      (Fin 2 → IsSEIRMSupplyAdequate benchmarkPop3 (baseMobilityMatrix 3)
        trueSEIRParam (99 / 100) (fun _ ↦ 1) 1 benchmarkPop3Init) ∧
      IsStochSEIRMFeasible benchmarkPop3 (baseMobilityMatrix 3) (fun _ ↦ 1) c₂ (99 / 100)
        (fun _ ↦ trueSEIRParam) 1 0 1 (fun _ ↦ 3) (fun _ _ ↦ 1)
        benchmarkPop3Init benchmarkPop3Policy ∧
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 3 × Fin 5),
        IsSEIRMSolOn benchmarkPop3 (baseMobilityMatrix 3) (fun _ ↦ 1) (c₂ 0) (99 / 100)
          trueSEIRParam benchmarkPop3Policy 1 benchmarkPop3Init x ∧
        (∀ t ∈ Icc 0 1, x t ∈ multiPopSimplex 3 5 benchmarkPop3) ∧
        0 < x 1 (0, 4) ∧ x 1 ≠ benchmarkPop3Init := by
  intro c₂
  have hN : ∀ k : Fin 3, 0 < benchmarkPop3 k := fun k ↦ by rw [benchmarkPop3_apply]; norm_num
  have hBud : IsBudgetFeasiblePolicy 1 0 1 (fun _ ↦ 3) (fun _ _ ↦ 1) benchmarkPop3Policy :=
    isBudgetFeasiblePolicy_iff.mpr ⟨fun _ _ ↦ by
      rw [Fin.sum_univ_three]; simp [benchmarkPop3Policy_apply]; norm_num,
      fun _ _ _ ↦ by simp [benchmarkPop3Policy_apply], fun _ _ h hn ↦ absurd h hn⟩
  have hSupp : Fin 2 → IsSEIRMSupplyAdequate benchmarkPop3 (baseMobilityMatrix 3)
      trueSEIRParam (99 / 100) (fun _ ↦ 1) 1 benchmarkPop3Init := fun _ ↦
    isSEIRMSupplyAdequate_iff.mpr fun k ↦ by
      have hhaz : seirmMaxHazard benchmarkPop3 (baseMobilityMatrix 3) trueSEIRParam k =
          45009 / 50000 := by
        rw [seirmMaxHazard_def, Fin.sum_univ_three]; rcases fin3_cases k with rfl | rfl | rfl <;>
          simp [benchmarkPop3_apply, trueSEIRParam_def, baseMobilityMatrix_def] <;> norm_num
      have hexp : (4991 : ℝ) / 50000 ≤ Real.exp (-seirmMaxHazard benchmarkPop3
          (baseMobilityMatrix 3) trueSEIRParam k * 1) := by
        rw [hhaz]; linarith [Real.add_one_le_exp (-(45009 / 50000 : ℝ) * 1)]
      have hinit : benchmarkPop3Init (k, 0) = 990 := by simp [benchmarkPop3Init_def]
      rw [hinit]; linarith
  have hFeas := (isStochSEIRMFeasible_iff_isBudgetFeasiblePolicy (c₁ := fun _ ↦ 1) (c₂ := c₂)
    (θ := fun _ ↦ trueSEIRParam) zero_le_one hN (baseMobilityMatrix_nonneg 3) (by norm_num)
    (fun _ ↦ isNonnegSEIRParam_trueSEIRParam) benchmarkPop3Init_mem_multiPopSimplex
    (fun _ ↦ zero_le_one) (fun _ _ _ ↦ le_rfl) hSupp (fun _ ↦ continuousOn_const)).mpr hBud
  obtain ⟨x, hx_sol, hx_simp, -, -, -⟩ := existsUnique_seirm_sol_on_Icc (V := benchmarkPop3Policy)
    (Ubar := fun _ ↦ 1) (c₁ := fun _ ↦ 1) (c₂ := c₂ 0) zero_le_one hN (baseMobilityMatrix_nonneg 3)
    (by norm_num) isNonnegSEIRParam_trueSEIRParam benchmarkPop3Init_mem_multiPopSimplex
    (fun _ ↦ zero_le_one) (fun _ ↦ continuousOn_const)
    (fun _ _ _ ↦ by simp [benchmarkPop3Policy_apply])
    (fun _ _ _ ↦ by simp [benchmarkPop3Policy_apply]) (hSupp 0)
  have hx_M : x 1 (0, 4) = 99 / 100 := by
    obtain ⟨hx_c, hx_0, -, hx_d⟩ := isSEIRMSolOn_iff.mp hx_sol
    have hM_c : ContinuousOn (fun t ↦ x t (0, 4)) (Icc 0 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) ((0 : Fin 3), (4 : Fin 5))).continuous.comp_continuousOn hx_c
    have hM_d : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ x s (0, 4)) (99 / 100 : ℝ) t := by
      intro t ht
      have hd := (EuclideanSpace.proj (𝕜 := ℝ)
        ((0 : Fin 3), (4 : Fin 5))).hasFDerivAt.comp_hasDerivAt t (hx_d t ht)
      change HasDerivAt (fun s ↦ x s (0, 4)) (seirmField benchmarkPop3 (baseMobilityMatrix 3)
        (fun _ ↦ 1) (c₂ 0) (99 / 100) trueSEIRParam benchmarkPop3Policy t (x t) (0, 4)) t at hd
      rw [seirmField_apply_M, benchmarkPop3Policy_apply, mul_one] at hd; exact hd
    have heq := eq_add_mul_of_hasDerivAt_const hM_c hM_d ⟨zero_le_one, le_rfl⟩
    have hinit4 : benchmarkPop3Init (0, 4) = 0 := by simp [benchmarkPop3Init_def]
    rw [hx_0, hinit4] at heq; linarith
  have hx_ne : x 1 ≠ benchmarkPop3Init := fun h ↦ by
    have h4 := congrArg (fun z : EuclideanSpace ℝ (Fin 3 × Fin 5) ↦ z (0, 4)) h
    have hinit4 : benchmarkPop3Init (0, 4) = 0 := by simp [benchmarkPop3Init_def]
    rw [hx_M, hinit4] at h4; norm_num at h4
  exact ⟨benchmarkPop3Init_mem_multiPopSimplex, trueSEIRParam_mem_seirSamplingBox,
    isNonnegSEIRParam_trueSEIRParam, hBud, hSupp, hFeas, x, hx_sol, hx_simp,
    by rw [hx_M]; norm_num, hx_ne⟩

end NonVacuityBenchmark

end Papers.arxiv_2307_00032
