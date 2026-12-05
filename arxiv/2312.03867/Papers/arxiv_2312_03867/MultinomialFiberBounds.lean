module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Monteiro Paes, Ananda Theertha
   Suresh, Alex Beutel, Flavio P. Calmon, Ahmad Beirami, "Multi-Group Fairness Evaluation via
   Conditional Value-at-Risk Testing", arXiv:2312.03867 (v2), https://arxiv.org/abs/2312.03867,
   DOI: https://doi.org/10.1109/JSAIT.2024.3397741. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03867.EstimatorMoments

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# I.I.D. CVaR Estimators, Multinomial Negative Association, and Group-Fiber Disintegration

Core i.i.d. empirical definitions and multinomial variance-bound machinery for Theorem 1
(`thm:weighted_upper_new`) of `arXiv:2312.03867v2`:

1. **I.I.D. CVaR test statistics**: `iidGroupCount`, `iidFirstOrderGroupEst`,
   `iidSecondOrderGroupEst`, `iidFirstOrderSumEst`, `iidSecondOrderSumEst`,
   `iidCVaRTestEstimator`, and `iidCVaRDecisionRule`.
2. **Multinomial negative association**: `multinomial_neg_assoc` for nondecreasing functions of
   two group indicator counts across `n` i.i.d. draws.
3. **Group-fiber disintegration & variance bound**: `sum_groupVec_binomial_marginal` and
   `iid_var_sum_le_of_fiber`.

## Source correspondence
* `main.tex`: `\label{def:estimator}`, `\label{thm:weighted_upper_new}`.
* `theoretical.tex`: `\label{sec:upper_bound_CVaR}`.
-/

public section

namespace Papers.arxiv_2312_03867

open scoped BigOperators ENNReal ProbabilityTheory
open MeasureTheory ProbabilityTheory Finset

section IIDEstimators

/-- Empirical count `M_g(ω) = #{i : Fin n | group (ω i) = g}` in `ω : Fin n → Z`. -/
noncomputable def iidGroupCount {Z G : Type*} (group : Z → G) (n : ℕ) (ω : Fin n → Z) (g : G) :
    ℕ := by classical exact (Finset.univ.filter fun i : Fin n ↦ group (ω i) = g).card

lemma iidGroupCount_eq {Z G : Type*} [DecidableEq G] (group : Z → G) (n : ℕ) (ω : Fin n → Z)
    (g : G) : iidGroupCount group n ω g =
      (Finset.univ.filter fun i : Fin n ↦ group (ω i) = g).card := by rw [iidGroupCount]; congr!

/-- First-order empirical group mean on `ω : Fin n → Z`, returning `0` when `M_g(ω) = 0`. -/
noncomputable def iidFirstOrderGroupEst {Z G : Type*} (group : Z → G) (L : Z → ℝ) (n : ℕ)
    (ω : Fin n → Z) (g : G) : ℝ := by
  classical
  exact if iidGroupCount group n ω g = 0 then 0
    else (∑ i : Fin n, if group (ω i) = g then L (ω i) else 0) / (iidGroupCount group n ω g : ℝ)

lemma iidFirstOrderGroupEst_eq {Z G : Type*} [DecidableEq G] (group : Z → G) (L : Z → ℝ) (n : ℕ)
    (ω : Fin n → Z) (g : G) : iidFirstOrderGroupEst group L n ω g =
      if iidGroupCount group n ω g = 0 then 0 else
        (∑ i : Fin n, if group (ω i) = g then L (ω i) else 0) /
          (iidGroupCount group n ω g : ℝ) := by rw [iidFirstOrderGroupEst]; congr!

/-- Second-order U-statistic on `ω : Fin n → Z`, returning `0` when `M_g(ω) ≤ 1`. -/
noncomputable def iidSecondOrderGroupEst {Z G : Type*} (group : Z → G) (L : Z → ℝ) (n : ℕ)
    (ω : Fin n → Z) (g : G) : ℝ := by
  classical
  exact if iidGroupCount group n ω g ≤ 1 then 0
    else ((∑ i : Fin n, if group (ω i) = g then L (ω i) else 0) *
        ((∑ i : Fin n, if group (ω i) = g then L (ω i) else 0) - 1)) /
      ((iidGroupCount group n ω g : ℝ) * ((iidGroupCount group n ω g : ℝ) - 1))

lemma iidSecondOrderGroupEst_eq {Z G : Type*} [DecidableEq G] (group : Z → G) (L : Z → ℝ) (n : ℕ)
    (ω : Fin n → Z) (g : G) : iidSecondOrderGroupEst group L n ω g =
      if iidGroupCount group n ω g ≤ 1 then 0 else
        ((∑ i : Fin n, if group (ω i) = g then L (ω i) else 0) *
            ((∑ i : Fin n, if group (ω i) = g then L (ω i) else 0) - 1)) /
          ((iidGroupCount group n ω g : ℝ) * ((iidGroupCount group n ω g : ℝ) - 1)) := by
  rw [iidSecondOrderGroupEst]; congr!

/-- First-order weighted sum estimator `\widehat{F}_2(w)` on `n` i.i.d. samples. -/
noncomputable def iidFirstOrderSumEst {Z G : Type*} [Fintype G] (group : Z → G) (w p₁ : G → ℝ)
    (L : Z → ℝ) (n : ℕ) (ω : Fin n → Z) : ℝ :=
  ∑ g : G, (w g / p₁ g) * iidFirstOrderGroupEst group L n ω g

lemma iidFirstOrderSumEst_def {Z G : Type*} [Fintype G] (group : Z → G) (w p₁ : G → ℝ)
    (L : Z → ℝ) (n : ℕ) (ω : Fin n → Z) : iidFirstOrderSumEst group w p₁ L n ω =
      ∑ g : G, (w g / p₁ g) * iidFirstOrderGroupEst group L n ω g := by rfl

/-- Second-order weighted sum estimator `\widehat{F}_1(w)` on `n` i.i.d. samples. -/
noncomputable def iidSecondOrderSumEst {Z G : Type*} [Fintype G] (group : Z → G) (w p₂ : G → ℝ)
    (L : Z → ℝ) (n : ℕ) (ω : Fin n → Z) : ℝ :=
  ∑ g : G, (w g / p₂ g) * iidSecondOrderGroupEst group L n ω g

lemma iidSecondOrderSumEst_def {Z G : Type*} [Fintype G] (group : Z → G) (w p₂ : G → ℝ)
    (L : Z → ℝ) (n : ℕ) (ω : Fin n → Z) : iidSecondOrderSumEst group w p₂ L n ω =
      ∑ g : G, (w g / p₂ g) * iidSecondOrderGroupEst group L n ω g := by rfl

/-- Combined CVaR test statistic `\widehat{F}(w)` on `n` i.i.d. samples. -/
noncomputable def iidCVaRTestEstimator {Z G : Type*} [Fintype G] (group : Z → G)
    (w p₁ p₂ : G → ℝ) (L : Z → ℝ) (n : ℕ) (ω : Fin n → Z) : ℝ :=
  iidSecondOrderSumEst group w p₂ L n ω - (iidFirstOrderSumEst group w p₁ L n ω) ^ 2

lemma iidCVaRTestEstimator_def {Z G : Type*} [Fintype G] (group : Z → G) (w p₁ p₂ : G → ℝ)
    (L : Z → ℝ) (n : ℕ) (ω : Fin n → Z) : iidCVaRTestEstimator group w p₁ p₂ L n ω =
      iidSecondOrderSumEst group w p₂ L n ω - (iidFirstOrderSumEst group w p₁ L n ω) ^ 2 := by rfl

/-- Algorithm 1 threshold decision rule `DecisionRule Z n` on `n` i.i.d. samples
(`alg:hypothesis_test`, `thm:weighted_upper_new`). -/
noncomputable def iidCVaRDecisionRule {Z G : Type*} [Fintype G] (group : Z → G) (α ε : ℝ)
    (w p₁ p₂ : G → ℝ) (L : Z → ℝ) (n : ℕ) : DecisionRule Z n :=
  fun ω ↦ decide ((1 - α) * ε ^ 2 / 2 ≤ iidCVaRTestEstimator group w p₁ p₂ L n ω)

lemma iidCVaRDecisionRule_apply {Z G : Type*} [Fintype G] (group : Z → G) (α ε : ℝ)
    (w p₁ p₂ : G → ℝ) (L : Z → ℝ) (n : ℕ) (ω : Fin n → Z) :
    iidCVaRDecisionRule group α ε w p₁ p₂ L n ω =
      decide ((1 - α) * ε ^ 2 / 2 ≤ iidCVaRTestEstimator group w p₁ p₂ L n ω) := by rfl

end IIDEstimators

section MultinomialAndFiberDisintegration

/-- **Multinomial negative association** for nondecreasing `f, h : ℕ → ℝ` of two group counts. -/
theorem multinomial_neg_assoc {G : Type*} [Fintype G] [DecidableEq G] {v : G → ℝ}
    (hv : IsProbDist v) {g₁ g₂ : G} (hne : g₁ ≠ g₂) {f h : ℕ → ℝ}
    (hf : Monotone f) (hh : Monotone h) :
    ∀ n : ℕ,
      ∑ γ : Fin n → G, (∏ i : Fin n, v (γ i)) *
          (f (Finset.univ.filter fun i : Fin n ↦ γ i = g₁).card *
            h (Finset.univ.filter fun i : Fin n ↦ γ i = g₂).card) ≤
        (∑ γ : Fin n → G, (∏ i : Fin n, v (γ i)) *
            f (Finset.univ.filter fun i : Fin n ↦ γ i = g₁).card) *
          (∑ γ : Fin n → G, (∏ i : Fin n, v (γ i)) *
            h (Finset.univ.filter fun i : Fin n ↦ γ i = g₂).card)
  | 0 => by simp [Finset.univ_unique]
  | n + 1 => by
    let cnt : ∀ {k : ℕ}, (Fin k → G) → G → ℕ :=
      fun γ g ↦ (Finset.univ.filter fun i ↦ γ i = g).card
    have hcnt (g₀ : G) (γ : Fin n → G) (g : G) :
        cnt (Fin.cons g₀ γ : Fin (n + 1) → G) g = cnt γ g + if g₀ = g then 1 else 0 := by
      simp only [cnt, Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [add_comm]
    have hsplit (φ : (Fin (n + 1) → G) → ℝ) :
        (∑ γ : Fin (n + 1) → G, (∏ i : Fin (n + 1), v (γ i)) * φ γ) = ∑ g₀ : G, v g₀ *
          ∑ γ : Fin n → G, (∏ i : Fin n, v (γ i)) * φ (Fin.cons g₀ γ : Fin (n + 1) → G) := by
      rw [← Equiv.sum_comp (Fin.consEquiv fun _ : Fin (n + 1) ↦ G), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g₀ _ ↦ by
        simp [Finset.mul_sum, Fin.prod_univ_succ, mul_assoc]
    let F : ℕ → ℝ := fun k ↦ ∑ γ : Fin n → G, (∏ i : Fin n, v (γ i)) * f (cnt γ g₁ + k)
    let H : ℕ → ℝ := fun k ↦ ∑ γ : Fin n → G, (∏ i : Fin n, v (γ i)) * h (cnt γ g₂ + k)
    have hFm : F 0 ≤ F 1 := Finset.sum_le_sum fun γ _ ↦ mul_le_mul_of_nonneg_left (hf (by omega))
      (Finset.prod_nonneg fun i _ ↦ hv.nonneg (γ i))
    have hHm : H 0 ≤ H 1 := Finset.sum_le_sum fun γ _ ↦ mul_le_mul_of_nonneg_left (hh (by omega))
      (Finset.prod_nonneg fun i _ ↦ hv.nonneg (γ i))
    have hLHS : ∑ γ : Fin (n + 1) → G, (∏ i, v (γ i)) * (f (cnt γ g₁) * h (cnt γ g₂)) ≤
        ∑ g₀ : G, v g₀ * (F (if g₀ = g₁ then 1 else 0) * H (if g₀ = g₂ then 1 else 0)) := by
      rw [hsplit]; refine Finset.sum_le_sum fun g₀ _ ↦ mul_le_mul_of_nonneg_left ?_ (hv.nonneg g₀)
      simp_rw [hcnt]
      exact multinomial_neg_assoc hv hne
        (f := fun k ↦ f (k + if g₀ = g₁ then 1 else 0))
        (h := fun k ↦ h (k + if g₀ = g₂ then 1 else 0))
        (fun _ _ h ↦ hf (by omega)) (fun _ _ h ↦ hh (by omega)) n
    have hlin (gs : G) (K : ℕ → ℝ) : (∑ g₀ : G, v g₀ * K (if g₀ = gs then 1 else 0)) =
        v gs * K 1 + (1 - v gs) * K 0 := by
      rw [Finset.sum_congr rfl fun g₀ _ ↦ show v g₀ * K (if g₀ = gs then 1 else 0) =
          v g₀ * K 0 + if g₀ = gs then v gs * (K 1 - K 0) else 0 by
          by_cases hg : g₀ = gs <;> [ (simp [hg]; ring); simp [hg] ],
        Finset.sum_add_distrib, ← Finset.sum_mul, hv.sum_eq_one, one_mul, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_univ gs)]; ring
    have hmid : (∑ g₀ : G, v g₀ * (F (if g₀ = g₁ then 1 else 0) * H (if g₀ = g₂ then 1 else 0))) =
        v g₁ * F 1 * H 0 + v g₂ * F 0 * H 1 + (1 - v g₁ - v g₂) * F 0 * H 0 := by
      rw [Finset.sum_congr rfl fun g₀ _ ↦ show
          v g₀ * (F (if g₀ = g₁ then 1 else 0) * H (if g₀ = g₂ then 1 else 0)) =
            v g₀ * (F 0 * H 0) + (if g₀ = g₁ then v g₁ * (F 1 - F 0) * H 0 else 0) +
              (if g₀ = g₂ then v g₂ * F 0 * (H 1 - H 0) else 0) by
          by_cases h1 : g₀ = g₁
          · simp [h1, hne]; ring
          · by_cases h2 : g₀ = g₂ <;> [ (simp [h2, hne.symm]; ring); simp [h1, h2] ],
        Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hv.sum_eq_one, one_mul,
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ g₁),
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ g₂)]; ring
    change (∑ γ : Fin (n + 1) → G, (∏ i, v (γ i)) * (f (cnt γ g₁) * h (cnt γ g₂))) ≤ _
    rw [show (∑ γ : Fin (n + 1) → G, (∏ i, v (γ i)) * f (cnt γ g₁)) =
        v g₁ * F 1 + (1 - v g₁) * F 0 by rw [hsplit]; simp_rw [hcnt]; exact hlin g₁ F,
      show (∑ γ : Fin (n + 1) → G, (∏ i, v (γ i)) * h (cnt γ g₂)) =
        v g₂ * H 1 + (1 - v g₂) * H 0 by rw [hsplit]; simp_rw [hcnt]; exact hlin g₂ H]
    refine hLHS.trans ?_; rw [hmid]
    nlinarith [mul_nonneg (mul_nonneg (hv.nonneg g₁) (hv.nonneg g₂))
      (mul_nonneg (sub_nonneg.mpr hFm) (sub_nonneg.mpr hHm))]

private lemma sum_groupVec_binomial_marginal {G : Type*} [Fintype G] [DecidableEq G] {v : G → ℝ}
    (hv : IsProbDist v) (n : ℕ) (g : G) (φ : ℕ → ℝ) :
    ∑ γ : Fin n → G, (∏ i : Fin n, v (γ i)) *
        φ (Finset.univ.filter fun i : Fin n ↦ γ i = g).card =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (v g) ^ k * (1 - v g) ^ (n - k) * φ k := by
  have hsum_er : ∑ g' ∈ (Finset.univ : Finset G).erase g, v g' = 1 - v g := by
    linarith [Finset.add_sum_erase Finset.univ v (Finset.mem_univ g), hv.sum_eq_one]
  have h1 (S : Finset (Fin n)) :
      (∑ γ ∈ Finset.univ.filter (fun γ : Fin n → G ↦ Finset.univ.filter (fun i ↦ γ i = g) = S),
        ∏ i : Fin n, v (γ i)) = (v g) ^ S.card * (1 - v g) ^ (n - S.card) := by
    let t : Fin n → Finset G := fun i ↦ if i ∈ S then {g} else Finset.univ.erase g
    have hfilt : (Finset.univ.filter fun γ : Fin n → G ↦
        Finset.univ.filter (fun i ↦ γ i = g) = S) = Fintype.piFinset t := by
      ext γ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset, t]
      refine ⟨fun h i ↦ ?_, fun h ↦ by ext i; have := h i; split_ifs at this <;> aesop⟩
      split_ifs with hi
      · rw [← h, Finset.mem_filter] at hi; simp [hi.2]
      · exact Finset.mem_erase.mpr ⟨fun hEq ↦ hi (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          hEq⟩), Finset.mem_univ _⟩
    rw [hfilt, ← Finset.prod_univ_sum, Finset.prod_congr rfl fun i _ ↦ show
        (∑ x ∈ t i, v x) = if i ∈ S then v g else 1 - v g by
        by_cases hi : i ∈ S <;> simp [t, hi, hsum_er], Finset.prod_ite, Finset.prod_const,
      Finset.prod_const, show (Finset.univ.filter fun i : Fin n ↦ i ∈ S).card = S.card by simp,
      show (Finset.univ.filter fun i : Fin n ↦ i ∉ S).card = n - S.card by
        rw [show (Finset.univ.filter fun i : Fin n ↦ i ∉ S) = Sᶜ by ext; simp,
          Finset.card_compl, Fintype.card_fin]]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := (Finset.univ : Finset (Fin n)).powerset)
      (g := fun γ : Fin n → G ↦ Finset.univ.filter fun i : Fin n ↦ γ i = g)
      (fun _ _ ↦ Finset.mem_powerset.mpr (Finset.subset_univ _)),
    Finset.sum_congr rfl fun S _ ↦ by
      rw [Finset.sum_congr rfl fun γ hγ ↦ by rw [(Finset.mem_filter.mp hγ).2],
        ← Finset.sum_mul, h1 S],
    ← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)).powerset)
      (t := Finset.range (n + 1)) (g := fun S : Finset (Fin n) ↦ S.card)
      (fun S _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Finset.card_le_univ S).trans_eq (Fintype.card_fin n))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_congr rfl fun S hS ↦ by rw [(Finset.mem_filter.mp hS).2], Finset.sum_const,
    nsmul_eq_mul, show ((Finset.univ : Finset (Fin n)).powerset.filter fun S ↦ S.card = k).card =
      n.choose k by rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]]; ring

private lemma iidProductPMF_disintegrate_group {Z G : Type*} [Fintype Z] [Fintype G]
    (P : PMF Z) (group : Z → G) (hg : ∀ g, 0 < groupMarginal P group g)
    (n : ℕ) (F : (Fin n → Z) → ℝ) :
    ∑ ω : Fin n → Z, (iidProductPMF P n ω).toReal * F ω =
      ∑ γ : Fin n → G, (∏ i : Fin n, groupMarginal P group (γ i)) * ∑ ω : Fin n → Z,
        (∏ i : Fin n, (condGroupPMF P group (γ i) (hg (γ i)) (ω i)).toReal) * F ω := by
  classical
  have hcoord (z : Z) : (∑ g : G, groupMarginal P group g *
      (condGroupPMF P group g (hg g) z).toReal) = (P z).toReal := by
    rw [Finset.sum_congr rfl fun g _ ↦ show groupMarginal P group g *
        (condGroupPMF P group g (hg g) z).toReal = if g = group z then (P z).toReal else 0 by
      rw [condGroupPMF_apply]; by_cases hgz : group z = g
      · rw [ite_eq_left hgz, ite_eq_left hgz.symm, mul_div_cancel₀ _ (hg g).ne']
      · rw [ite_eq_right hgz, ite_eq_right (Ne.symm hgz), mul_zero]]; simp
  simp_rw [iidProductPMF_toReal_apply, ← hcoord, Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun ω _ ↦ ?_
  simp_rw [Finset.prod_mul_distrib]; ring

private lemma cond_prod_marg {Z I : Type*} [Fintype Z] [Fintype I] [DecidableEq I]
    (P : I → PMF Z) (S : Finset I) (f : (S → Z) → ℝ) :
    ∑ ω : I → Z, (∏ i : I, (P i (ω i)).toReal) * f (fun i ↦ ω i.1) =
      ∑ u : S → Z, (∏ i : S, (P i.1 (u i)).toReal) * f u := by
  let e := Equiv.piEquivPiSubtypeProd (fun i : I ↦ i ∈ S) (fun _ ↦ Z)
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.sum_congr rfl fun v _ ↦ by
    have hfun : (fun i : S ↦ e.symm (u, v) i.1) = u := funext fun ⟨i, hi⟩ ↦ by simp [e, hi]
    have hprod : (∏ i : I, (P i (e.symm (u, v) i)).toReal) =
        (∏ i : S, (P i.1 (u i)).toReal) * ∏ j : {j : I // j ∉ S}, (P j.1 (v j)).toReal := by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : I ↦ i ∈ S)
        (fun i ↦ (P i (e.symm (u, v) i)).toReal)]
      congr 1
      · convert Fintype.prod_congr (fun i : S ↦ (P i.1 (e.symm (u, v) i.1)).toReal)
          (fun i : S ↦ (P i.1 (u i)).toReal) fun ⟨i, hi⟩ ↦ by simp [e, hi]
      · exact Fintype.prod_congr _ _ fun ⟨j, hj⟩ ↦ by simp [e, hj]
    rw [hfun, hprod, mul_right_comm], ← Finset.mul_sum,
    show (∑ v : {j : I // j ∉ S} → Z, ∏ j : {j : I // j ∉ S}, (P j.1 (v j)).toReal) = 1 from by
      rw [← Fintype.prod_sum fun (j : {j : I // j ∉ S}) (z : Z) ↦ (P j.1 z).toReal]
      exact Finset.prod_eq_one fun j _ ↦ (P j.1).sum_toReal_eq_one, mul_one]

private lemma condGroup_prod_sum_group_fiber {Z G : Type*} [Fintype Z] [DecidableEq G]
    (P_cond : G → PMF Z) (n : ℕ) (γ : Fin n → G) (g : G) (φ : ∀ m : ℕ, (Fin m → Z) → ℝ) :
    let S := Finset.univ.filter fun i : Fin n ↦ γ i = g
    let eS := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    (∑ u : S → Z, (∏ i : S, (P_cond (γ i) (u i)).toReal) * φ S.card (fun k ↦ u (eS k))) =
      ∑ z : Fin S.card → Z, (iidProductPMF (P_cond g) S.card z).toReal * φ S.card z := by
  intro S eS; let eArr : (S → Z) ≃ (Fin S.card → Z) := Equiv.arrowCongr eS.symm (Equiv.refl Z)
  rw [← Equiv.sum_comp eArr.symm]; refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [show (fun k ↦ eArr.symm z (eS k)) = z from funext fun k ↦ by simp [eArr],
    iidProductPMF_toReal_apply, ← Equiv.prod_comp eS]
  congr 1; exact Finset.prod_congr rfl fun k _ ↦ by simp [eArr, (Finset.mem_filter.mp (eS k).2).2]

/-- Group-fiber support and empirical sum equivalence for `iidGroupCount` under `condGroupPMF`. -/
lemma iid_fiber_helpers {Z G : Type*} [Fintype Z] [DecidableEq G]
    (P : PMF Z) (group : Z → G) (hg : ∀ g, 0 < groupMarginal P group g)
    (L : Z → ℝ) (n : ℕ) (γ : Fin n → G) :
    (∀ (ω : Fin n → Z), (∃ i, group (ω i) ≠ γ i) →
      (∏ i : Fin n, (condGroupPMF P group (γ i) (hg (γ i)) (ω i)).toReal) = 0) ∧
    (∀ (ω : Fin n → Z), (∀ i, group (ω i) = γ i) → ∀ g : G,
      let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ γ i = g
      let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      iidGroupCount group n ω g = S.card ∧
        (∑ i : Fin n, if group (ω i) = g then L (ω i) else 0) =
          ∑ k : Fin S.card, L (ω (eS k).1)) := by
  refine ⟨fun ω ⟨i₀, hi₀⟩ ↦ Finset.prod_eq_zero (Finset.mem_univ i₀)
      (by rw [condGroupPMF_apply (P := P), ite_eq_right hi₀]), fun ω hm g ↦ ?_⟩
  dsimp only; set S := Finset.univ.filter fun i : Fin n ↦ γ i = g
  set eS := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  have hS : (Finset.univ.filter fun i : Fin n ↦ group (ω i) = g) = S := by ext i; simp [S, hm i]
  exact ⟨by rw [iidGroupCount_eq, hS], by
    rw [← Finset.sum_filter, hS, ← Finset.sum_coe_sort S (fun i ↦ L (ω i)), ← Equiv.sum_comp eS]⟩

private lemma binomial_sum_eq_one {n : ℕ} (v : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k) = 1 := by
  rw [Finset.sum_congr rfl fun k _ ↦ show (n.choose k : ℝ) * v ^ k * (1 - v) ^ (n - k) =
      v ^ k * (1 - v) ^ (n - k) * (n.choose k : ℝ) by ring, ← add_pow]; simp

private lemma iid_fiber_two_prod {Z G : Type*} [Fintype Z] [DecidableEq G]
    (P_cond : G → PMF Z) (n : ℕ) (γ : Fin n → G) {g₁ g₂ : G} (hne : g₁ ≠ g₂)
    (φ : ∀ m : ℕ, (Fin m → Z) → ℝ) :
    let S₁ := Finset.univ.filter fun i : Fin n ↦ γ i = g₁
    let S₂ := Finset.univ.filter fun i : Fin n ↦ γ i = g₂
    let e₁ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₁)).symm
    let e₂ := (Fintype.equivFinOfCardEq (Fintype.card_coe S₂)).symm
    (∑ ω : Fin n → Z, (∏ i : Fin n, (P_cond (γ i) (ω i)).toReal) *
        (φ S₁.card (fun k ↦ ω (e₁ k).1) * φ S₂.card (fun k ↦ ω (e₂ k).1))) =
      (∑ z : Fin S₁.card → Z, (iidProductPMF (P_cond g₁) S₁.card z).toReal * φ S₁.card z) *
        (∑ z : Fin S₂.card → Z, (iidProductPMF (P_cond g₂) S₂.card z).toReal * φ S₂.card z) := by
  intro S₁ S₂ e₁ e₂
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun i h1 h2 ↦
    hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [cond_prod_marg (fun i ↦ P_cond (γ i)) (S₁ ∪ S₂) (fun u ↦
    φ S₁.card (fun k ↦ u ⟨(e₁ k).1, Finset.mem_union_left S₂ (e₁ k).2⟩) *
    φ S₂.card (fun k ↦ u ⟨(e₂ k).1, Finset.mem_union_right S₁ (e₂ k).2⟩))]
  let eSum : ↥S₁ ⊕ ↥S₂ ≃ ↥(S₁ ∪ S₂) :=
    ⟨Sum.elim (fun i ↦ ⟨i.1, Finset.mem_union_left S₂ i.2⟩)
        (fun j ↦ ⟨j.1, Finset.mem_union_right S₁ j.2⟩),
      fun i ↦ if hi : i.1 ∈ S₁ then Sum.inl ⟨i.1, hi⟩
        else Sum.inr ⟨i.1, (Finset.mem_union.mp i.2).resolve_left hi⟩,
      fun x ↦ by rcases x with ⟨i, hi⟩ | ⟨j, hj⟩ <;>
        [simp [hi]; simp [Finset.disjoint_right.mp hdisj hj]],
      fun ⟨i, _⟩ ↦ by by_cases h1 : i ∈ S₁ <;> simp [h1]⟩
  let eU : (↥(S₁ ∪ S₂) → Z) ≃ (↥S₁ → Z) × (↥S₂ → Z) :=
    (Equiv.arrowCongr eSum (Equiv.refl Z)).symm.trans (Equiv.sumArrowEquivProdArrow ↥S₁ ↥S₂ Z)
  rw [← Equiv.sum_comp eU.symm, Fintype.sum_prod_type, Finset.sum_congr rfl fun u₁ _ ↦
    Finset.sum_congr rfl fun u₂ _ ↦ by
      have hp : (∏ i : ↥(S₁ ∪ S₂), (P_cond (γ i.1) (eU.symm (u₁, u₂) i)).toReal) =
          (∏ i : S₁, (P_cond (γ i.1) (u₁ i)).toReal) *
          ∏ j : S₂, (P_cond (γ j.1) (u₂ j)).toReal := by
        rw [← Equiv.prod_comp eSum, Fintype.prod_sum_type]
        exact congrArg₂ (· * ·)
          (Finset.prod_congr rfl fun i _ ↦ by simp [eU, eSum, i.2])
          (Finset.prod_congr rfl fun j _ ↦ by simp [eU, eSum, Finset.disjoint_right.mp hdisj j.2])
      rw [hp, show (fun k ↦ eU.symm (u₁, u₂) ⟨(e₁ k).1, _⟩) = fun k ↦ u₁ (e₁ k) from
          funext fun k ↦ by simp [eU, eSum, (e₁ k).2],
        show (fun k ↦ eU.symm (u₁, u₂) ⟨(e₂ k).1, _⟩) = fun k ↦ u₂ (e₂ k) from
          funext fun k ↦ by simp [eU, eSum, Finset.disjoint_right.mp hdisj (e₂ k).2],
        mul_mul_mul_comm], ← Fintype.sum_mul_sum,
    condGroup_prod_sum_group_fiber P_cond n γ g₁ φ,
    condGroup_prod_sum_group_fiber P_cond n γ g₂ φ]

/-- General variance upper bound for group-additive i.i.d. statistics using group-fiber
disintegration and `multinomial_neg_assoc` for off-diagonal covariances. -/
lemma iid_var_sum_le_of_fiber {Z G : Type*} [Fintype Z] [Fintype G] [DecidableEq G]
    (P : PMF Z) (group : Z → G) (hg : ∀ g, 0 < groupMarginal P group g) (n : ℕ)
    (T : G → (Fin n → Z) → ℝ) (φ : ∀ m : ℕ, (Fin m → Z) → ℝ)
    (hmatch_eq : ∀ (γ : Fin n → G) (ω : Fin n → Z), (∀ i, group (ω i) = γ i) → ∀ g : G,
      let S := Finset.univ.filter fun i : Fin n ↦ γ i = g
      T g ω = φ S.card (fun k ↦ ω ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm k).1))
    (k₀ : ℕ) (c : G → ℝ) (hc_nn : ∀ g, 0 ≤ c g) (hφ0 : ∀ m < k₀, ∀ z, φ m z = 0)
    (hφc : ∀ g m, k₀ ≤ m →
      ∑ z : Fin m → Z, (iidProductPMF (condGroupPMF P group g (hg g)) m z).toReal * φ m z = c g)
    (B : ℕ → ℝ) (hφv : ∀ g m, k₀ ≤ m → ∑ z : Fin m → Z,
      (iidProductPMF (condGroupPMF P group g (hg g)) m z).toReal * (φ m z - c g) ^ 2 ≤ B m)
    (w pk : G → ℝ) (hw_nn : ∀ g, 0 ≤ w g) (hpk_pos : ∀ g, 0 < pk g)
    (hpk_eq : ∀ g : G, (∑ k ∈ Finset.range (n + 1), if k₀ ≤ k then
      (n.choose k : ℝ) * (groupMarginal P group g) ^ k *
        (1 - groupMarginal P group g) ^ (n - k) else 0) = pk g) :
    let v : G → ℝ := groupMarginal P group
    ∑ ω : Fin n → Z, (iidProductPMF P n ω).toReal *
        (∑ g : G, (w g / pk g) * T g ω - ∑ g : G, w g * c g) ^ 2 ≤
      ∑ g : G, (w g / pk g) ^ 2 * ((∑ k ∈ Finset.range (n + 1), if k₀ ≤ k then
          (n.choose k : ℝ) * (v g) ^ k * (1 - v g) ^ (n - k) * B k else 0) +
        c g ^ 2 * pk g * (1 - pk g)) := by
  intro v; let P_cond : G → PMF Z := fun g ↦ condGroupPMF P group g (hg g)
  have hv : IsProbDist v := isProbDist_groupMarginal P group
  have hfib (γ : Fin n → G) (g : G) (ψ : ∀ m : ℕ, (Fin m → Z) → ℝ) (f : (Fin n → Z) → ℝ)
      (hfeq : ∀ ω, (∀ i, group (ω i) = γ i) →
        let S := Finset.univ.filter fun i : Fin n ↦ γ i = g
        f ω = ψ S.card (fun k ↦ ω ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm k).1)) :
      (∑ ω : Fin n → Z, (∏ i : Fin n, (P_cond (γ i) (ω i)).toReal) * f ω) =
        let S := Finset.univ.filter fun i : Fin n ↦ γ i = g
        ∑ z : Fin S.card → Z, (iidProductPMF (P_cond g) S.card z).toReal * ψ S.card z := by
    set S := Finset.univ.filter fun i : Fin n ↦ γ i = g
    set eS := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    rw [Finset.sum_congr rfl fun ω _ ↦ by
        by_cases hm : ∀ i, group (ω i) = γ i; · rw [hfeq ω hm]
        · push Not at hm; rw [(iid_fiber_helpers P group hg (fun _ ↦ 0) n γ).1 ω hm, zero_mul,
            zero_mul],
      cond_prod_marg (fun i ↦ P_cond (γ i)) S (fun u ↦ ψ S.card (fun k ↦ u (eS k))),
      condGroup_prod_sum_group_fiber P_cond n γ g ψ]
  have hφ_exp (g : G) (m : ℕ) : ∑ z : Fin m → Z,
      (iidProductPMF (P_cond g) m z).toReal * φ m z = c g * if k₀ ≤ m then 1 else 0 := by
    by_cases hk : k₀ ≤ m
    · rw [ite_eq_left hk, mul_one, hφc g m hk]
    · rw [ite_eq_right hk, mul_zero]
      exact Finset.sum_eq_zero fun z _ ↦ by rw [hφ0 m (Nat.lt_of_not_ge hk) z, mul_zero]
  have hmean (g : G) : ∑ ω : Fin n → Z, (iidProductPMF P n ω).toReal * T g ω = c g * pk g := by
    rw [iidProductPMF_disintegrate_group P group hg n, Finset.sum_congr rfl fun γ _ ↦
      by rw [hfib γ g φ (T g) fun ω hm ↦ hmatch_eq γ ω hm g, hφ_exp g _],
      sum_groupVec_binomial_marginal hv n g (fun k ↦ c g * if k₀ ≤ k then 1 else 0),
      ← hpk_eq g, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  have hvar (g : G) : ∑ ω : Fin n → Z, (iidProductPMF P n ω).toReal * (T g ω - c g * pk g) ^ 2 ≤
      (∑ k ∈ Finset.range (n + 1), if k₀ ≤ k then
        (n.choose k : ℝ) * (v g) ^ k * (1 - v g) ^ (n - k) * B k else 0) +
        c g ^ 2 * pk g * (1 - pk g) := by
    let ψg : ℕ → ℝ := fun m ↦
      (if k₀ ≤ m then B m else 0) + (if k₀ ≤ m then (c g * (1 - pk g)) ^ 2 else (c g * pk g) ^ 2)
    have hγ (γ : Fin n → G) : ∑ ω : Fin n → Z, (∏ i : Fin n,
          (P_cond (γ i) (ω i)).toReal) * (T g ω - c g * pk g) ^ 2 ≤
        ψg (Finset.univ.filter fun i : Fin n ↦ γ i = g).card := by
      rw [hfib γ g (fun m z ↦ (φ m z - c g * pk g) ^ 2) (fun ω ↦ (T g ω - c g * pk g) ^ 2)
        (fun ω hm ↦ by dsimp only; rw [hmatch_eq γ ω hm g])]
      dsimp only [ψg]; set S := Finset.univ.filter fun i : Fin n ↦ γ i = g
      by_cases hk : k₀ ≤ S.card
      · have hdecomp : ∑ z : Fin S.card → Z,
            (iidProductPMF (P_cond g) S.card z).toReal * (φ S.card z - c g * pk g) ^ 2 =
            (∑ z : Fin S.card → Z, (iidProductPMF (P_cond g) S.card z).toReal *
              (φ S.card z - c g) ^ 2) + (c g * (1 - pk g)) ^ 2 := by
          have h1 : (∑ z : Fin S.card → Z, (iidProductPMF (P_cond g) S.card z).toReal) = 1 :=
            PMF.sum_toReal_eq_one (iidProductPMF (P_cond g) S.card)
          have h2 : ∑ z : Fin S.card → Z,
              (iidProductPMF (P_cond g) S.card z).toReal * φ S.card z = c g := hφc g S.card hk
          simp_rw [show ∀ z, (iidProductPMF (P_cond g) S.card z).toReal *
              (φ S.card z - c g * pk g) ^ 2 = (iidProductPMF (P_cond g) S.card z).toReal *
              (φ S.card z - c g) ^ 2 + (2 * (c g - c g * pk g)) *
              ((iidProductPMF (P_cond g) S.card z).toReal * φ S.card z) -
              (2 * (c g - c g * pk g) * c g - (c g - c g * pk g) ^ 2) *
              (iidProductPMF (P_cond g) S.card z).toReal from fun _ ↦ by ring,
            Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, h2, h1]; ring
        rw [ite_eq_left hk, ite_eq_left hk, hdecomp]; linarith [hφv g S.card hk]
      · rw [ite_eq_right hk, ite_eq_right hk, zero_add]
        simp_rw [hφ0 S.card (Nat.lt_of_not_ge hk), zero_sub, neg_sq, ← Finset.sum_mul,
          PMF.sum_toReal_eq_one (iidProductPMF (P_cond g) S.card), one_mul, le_rfl]
    rw [iidProductPMF_disintegrate_group P group hg n]
    refine (Finset.sum_le_sum fun γ _ ↦ mul_le_mul_of_nonneg_left (hγ γ)
      (Finset.prod_nonneg fun i _ ↦ hv.nonneg (γ i))).trans_eq ?_
    rw [sum_groupVec_binomial_marginal hv n g ψg]; simp_rw [ψg, mul_add, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
    · rw [Finset.sum_congr rfl fun k _ ↦ show (n.choose k : ℝ) * (v g) ^ k * (1 - v g) ^ (n - k) *
          (if k₀ ≤ k then (c g * (1 - pk g)) ^ 2 else (c g * pk g) ^ 2) =
            (c g * pk g) ^ 2 * ((n.choose k : ℝ) * (v g) ^ k * (1 - v g) ^ (n - k)) +
              ((c g * (1 - pk g)) ^ 2 - (c g * pk g) ^ 2) *
                (if k₀ ≤ k then (n.choose k : ℝ) * (v g) ^ k * (1 - v g) ^ (n - k) else 0) by
          split_ifs <;> ring,
        Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, binomial_sum_eq_one, hpk_eq g]
      ring
  have hcov {g₁ g₂ : G} (hne : g₁ ≠ g₂) : ∑ ω : Fin n → Z, (iidProductPMF P n ω).toReal *
      ((T g₁ ω - c g₁ * pk g₁) * (T g₂ ω - c g₂ * pk g₂)) ≤ 0 := by
    let ind : ℕ → ℝ := fun m ↦ if k₀ ≤ m then 1 else 0
    have hprod_le : ∑ ω : Fin n → Z, (iidProductPMF P n ω).toReal * (T g₁ ω * T g₂ ω) ≤
        (c g₁ * pk g₁) * (c g₂ * pk g₂) := by
      rw [iidProductPMF_disintegrate_group P group hg n, Finset.sum_congr rfl fun γ _ ↦ (by
        rw [Finset.sum_congr rfl fun ω _ ↦ by
            by_cases hm : ∀ i, group (ω i) = γ i
            · rw [hmatch_eq γ ω hm g₁, hmatch_eq γ ω hm g₂]
            · push Not at hm; rw [(iid_fiber_helpers P group hg (fun _ ↦ 0) n γ).1 ω hm,
                zero_mul, zero_mul],
          iid_fiber_two_prod P_cond n γ hne φ, hφ_exp g₁, hφ_exp g₂]; dsimp [ind]; ring :
          (∏ i, v (γ i)) * (∑ ω : Fin n → Z,
            (∏ i, (P_cond (γ i) (ω i)).toReal) * (T g₁ ω * T g₂ ω)) = (c g₁ * c g₂) *
            ((∏ i, v (γ i)) * (ind (Finset.univ.filter fun i : Fin n ↦ γ i = g₁).card *
              ind (Finset.univ.filter fun i : Fin n ↦ γ i = g₂).card))), ← Finset.mul_sum]
      have hna := multinomial_neg_assoc hv hne
        (fun a b hab ↦ show ind a ≤ ind b by dsimp [ind]; split_ifs <;> [rfl; omega; norm_num; rfl])
        (fun a b hab ↦ show ind a ≤ ind b by
          dsimp [ind]; split_ifs <;> [rfl; omega; norm_num; rfl]) n
      have hpk_g (g : G) : (∑ γ : Fin n → G, (∏ i, v (γ i)) *
          ind (Finset.univ.filter fun i : Fin n ↦ γ i = g).card) = pk g := by
        rw [sum_groupVec_binomial_marginal hv n g ind, ← hpk_eq g]
        exact Finset.sum_congr rfl fun k _ ↦ by dsimp [ind]; split_ifs <;> ring
      rw [hpk_g g₁, hpk_g g₂] at hna
      exact (mul_le_mul_of_nonneg_left hna (mul_nonneg (hc_nn g₁) (hc_nn g₂))).trans_eq (by ring)
    have hexp : ∑ ω : Fin n → Z, (iidProductPMF P n ω).toReal *
          ((T g₁ ω - c g₁ * pk g₁) * (T g₂ ω - c g₂ * pk g₂)) =
        (∑ ω : Fin n → Z, (iidProductPMF P n ω).toReal * (T g₁ ω * T g₂ ω)) -
          (c g₁ * pk g₁) * (c g₂ * pk g₂) := by
      simp_rw [show ∀ ω, (iidProductPMF P n ω).toReal *
          ((T g₁ ω - c g₁ * pk g₁) * (T g₂ ω - c g₂ * pk g₂)) =
          (iidProductPMF P n ω).toReal * (T g₁ ω * T g₂ ω) -
            (c g₂ * pk g₂) * ((iidProductPMF P n ω).toReal * T g₁ ω) -
            (c g₁ * pk g₁) * ((iidProductPMF P n ω).toReal * T g₂ ω) +
            ((c g₁ * pk g₁) * (c g₂ * pk g₂)) * (iidProductPMF P n ω).toReal from fun _ ↦ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hmean g₁, hmean g₂, PMF.sum_toReal_eq_one]; ring
    linarith
  simp_rw [show ∀ ω : Fin n → Z, (iidProductPMF P n ω).toReal *
      (∑ g : G, (w g / pk g) * T g ω - ∑ g : G, w g * c g) ^ 2 =
      ∑ g₁ : G, ∑ g₂ : G, ((w g₁ / pk g₁) * (w g₂ / pk g₂)) * ((iidProductPMF P n ω).toReal *
        ((T g₁ ω - c g₁ * pk g₁) * (T g₂ ω - c g₂ * pk g₂))) from fun ω ↦ by
    rw [Finset.sum_congr rfl fun g _ ↦ show w g * c g = (w g / pk g) * (c g * pk g) by
      field_simp [(hpk_pos g).ne'], ← Finset.sum_sub_distrib, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  rw [Finset.sum_comm]; refine Finset.sum_le_sum fun g₁ _ ↦ ?_
  rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ g₁)]
  have hdiag : ∑ ω : Fin n → Z, ((w g₁ / pk g₁) * (w g₁ / pk g₁)) *
      ((iidProductPMF P n ω).toReal * ((T g₁ ω - c g₁ * pk g₁) * (T g₁ ω - c g₁ * pk g₁))) ≤
      (w g₁ / pk g₁) ^ 2 * ((∑ k ∈ Finset.range (n + 1), if k₀ ≤ k then
          (n.choose k : ℝ) * (v g₁) ^ k * (1 - v g₁) ^ (n - k) * B k else 0) +
        c g₁ ^ 2 * pk g₁ * (1 - pk g₁)) := by
    rw [← Finset.mul_sum, ← sq]; simp_rw [← sq]; exact mul_le_mul_of_nonneg_left (hvar g₁)
      (sq_nonneg _)
  have hoff : ∑ g₂ ∈ (Finset.univ : Finset G).erase g₁, ∑ ω : Fin n → Z,
      ((w g₁ / pk g₁) * (w g₂ / pk g₂)) * ((iidProductPMF P n ω).toReal *
        ((T g₁ ω - c g₁ * pk g₁) * (T g₂ ω - c g₂ * pk g₂))) ≤ 0 :=
    Finset.sum_nonpos fun g₂ hg₂ ↦ by
      rw [← Finset.mul_sum]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (div_nonneg (hw_nn g₁) (hpk_pos g₁).le)
        (div_nonneg (hw_nn g₂) (hpk_pos g₂).le)) (hcov (Finset.ne_of_mem_erase hg₂).symm)
  linarith

end MultinomialAndFiberDisintegration

end Papers.arxiv_2312_03867
