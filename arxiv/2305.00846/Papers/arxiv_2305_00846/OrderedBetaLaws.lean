module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayad Al-Saidi, Alexey Kuznetsov, Mikhail
   Nediak, "On ordered beta distribution and the generalized incomplete beta function",
   arXiv:2305.00846 (v1), https://arxiv.org/abs/2305.00846. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00846.Properties

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Probabilistic Laws, Marginals, and Moments of the Ordered Beta Distribution

This module formalizes Theorem 1 and Proposition 1 item (v) of Al-Saidi, Kuznetsov, and Nediak
(`arXiv:2305.00846v1`):

* Reflection law of $\hat{\mathbf{X}} = (1 - X_n, \dots, 1 - X_1)$
  (`orderedBetaMeasure_map_reflect`, Theorem 1(i)).
* Gap probabilities $\mathbb{P}(X_k \le z < X_{k+1})$ (`orderedBetaMeasure_gap_prob`,
  Theorem 1(ii), Equation `Thm1_eqn1`).
* Coordinate marginal densities (`orderedBetaMeasure_marginal_eq`, Theorem 1(iii), Equation
  `Thm1_eqn2`) and the coordinate-splitting integral identity for $B(a; b)$
  (`genBeta_eq_integral_split`, Proposition 1(v), Equation `B_integral_identity2`).
* Coordinate cumulative and survival probabilities (`orderedBetaMeasure_coord_le_prob`,
  `orderedBetaMeasure_coord_gt_prob`, Theorem 1(iv), Equations `Thm1_eqn3` and `Thm1_eqn4`).
* Joint and marginal Beta moments (`orderedBetaMeasure_expectation_prod_rpow`,
  `orderedBetaMeasure_expectation_coord_rpow`, Theorem 1(v), Equations `Thm1_eqn5` and
  `Thm1_eqn6`), plus a concrete counterexample (`thm1_eqn6_printed_counterexample`) documenting
  the index typo $(1 - X_k)^{\beta_i}$ in printed Equation `Thm1_eqn6`.
-/

public section

namespace Papers.arxiv_2305_00846

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

/-! ### Reflection Law and Gap Probabilities (Theorem 1(i)–(ii)) -/

/-- Reflection law for the ordered beta distribution (Theorem `Thm1`(i)): if
$\mathbf{X} \sim \mathrm{OrderedBeta}(a, b)$, then $(1 - X_n, \dots, 1 - X_1) \sim
\mathrm{OrderedBeta}((b_n, \dots, b_1), (a_n, \dots, a_1))$. -/
theorem orderedBetaMeasure_map_reflect {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    (orderedBetaMeasure a b).map (fun x i ↦ 1 - x (Fin.rev i)) =
      orderedBetaMeasure (fun i ↦ b (Fin.rev i)) (fun i ↦ a (Fin.rev i)) := by
  have := isProbabilityMeasure_orderedBetaMeasure ha hb
  have := isProbabilityMeasure_orderedBetaMeasure
    (fun i ↦ hb (Fin.rev i)) (fun i ↦ ha (Fin.rev i))
  ext s hs
  have hreal : ((orderedBetaMeasure a b).map (reflectSimplexEquiv n)).real s =
      (orderedBetaMeasure (fun i ↦ b (Fin.rev i)) (fun i ↦ a (Fin.rev i))).real s := by
    rw [map_measureReal_apply (reflectSimplexEquiv n).measurable hs,
      orderedBetaMeasure_real_apply ha hb ((reflectSimplexEquiv n).measurable hs),
      orderedBetaMeasure_real_apply (fun i ↦ hb (Fin.rev i)) (fun i ↦ ha (Fin.rev i)) hs,
      genBeta_symm a b]
    congr 1
    have hpre : (reflectSimplexEquiv n) ⁻¹' (s ∩ orderedSimplex n) =
        (reflectSimplexEquiv n ⁻¹' s) ∩ orderedSimplex n := by
      have hsimp : (reflectSimplexEquiv n) ⁻¹' orderedSimplex n = orderedSimplex n := by
        have h0 := reflectSimplexEquiv_preimage_orderedSimplexUpTo n 0
        rw [sub_zero, ← orderedSimplex_eq_orderedSimplexUpTo] at h0
        exact h0
      rw [Set.preimage_inter, hsimp]
    rw [← (volume_preserving_reflectSimplexEquiv n).setIntegral_preimage_emb
      (reflectSimplexEquiv n).measurableEmbedding _ (s ∩ orderedSimplex n), hpre]
    exact setIntegral_congr_fun
      (((reflectSimplexEquiv n).measurable hs).inter (measurableSet_orderedSimplex n))
      fun x _ ↦ (genBetaIntegrand_reflectSimplexEquiv a b x).symm
  rw [measureReal_def, measureReal_def,
    ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at hreal
  exact hreal

/-- Gap probability $\mathbb{P}(X_k \le z < X_{k+1})$ (Theorem `Thm1`(ii), Equation
`Thm1_eqn1`). -/
theorem orderedBetaMeasure_gap_prob {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (k : Fin n) (hk : k.1 + 1 < n)
    {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    (orderedBetaMeasure a b).real {x | x k ≤ z ∧ z < x ⟨k.1 + 1, hk⟩} =
      (genBeta a b)⁻¹ *
        genIncompleteBeta (prefixParams a (k.1 + 1)) (prefixParams b (k.1 + 1)) z *
        genIncompleteBeta (revSuffixParams b (k.1 + 1)) (revSuffixParams a (k.1 + 1)) (1 - z) := by
  have hmeas : MeasurableSet {x : Fin n → ℝ | x k ≤ z ∧ z < x ⟨k.1 + 1, hk⟩} :=
    (measurableSet_le (measurable_pi_apply k) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_pi_apply ⟨k.1 + 1, hk⟩))
  have hinter : {x : Fin n → ℝ | x k ≤ z ∧ z < x ⟨k.1 + 1, hk⟩} ∩ orderedSimplex n =
      simplexSplitSet n (k.1 + 1) (Nat.le_of_lt hk) z ∩ orderedSimplex n := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_simplexSplitSet_iff, mem_orderedSimplex_iff]
    refine ⟨fun ⟨⟨hk1, hk2⟩, hsimp⟩ ↦ ⟨⟨fun i ↦ ?_, fun j ↦ ?_⟩, hsimp⟩,
      fun ⟨⟨hpre, hsuf⟩, hsimp⟩ ↦ ⟨⟨?_, ?_⟩, hsimp⟩⟩
    · exact (hsimp.2.1 (Fin.mk_le_mk.mpr (Nat.le_of_lt_succ i.2))).trans hk1
    · exact hk2.trans_le (hsimp.2.1 (Fin.mk_le_mk.mpr (by omega)))
    · simpa using hpre ⟨k.1, Nat.lt_succ_self k.1⟩
    · simpa using hsuf ⟨0, by omega⟩
  rw [orderedBetaMeasure_real_apply ha hb hmeas, hinter,
    setIntegral_simplexSplitSet (Nat.le_of_lt hk) a b hz, mul_assoc]

/-! ### Coordinate Marginals and Splitting Integral (Theorem 1(iii) & Proposition 1(v)) -/

private lemma insertNth_fiber_integral {m : ℕ} (a b : Fin (m + 1) → ℝ) (k : Fin (m + 1))
    {t : ℝ} :
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
    ∫ u in {u : Fin m → ℝ |
        (fun i : Fin k.1 ↦ u ⟨i.1, by omega⟩) ∈ orderedSimplexUpTo k.1 t ∧
        (∀ j : Fin (m - k.1), t ≤ u ⟨k.1 + j.1, by omega⟩) ∧
        Monotone (fun j : Fin (m - k.1) ↦ u ⟨k.1 + j.1, by omega⟩) ∧
        (∀ j : Fin (m - k.1), u ⟨k.1 + j.1, by omega⟩ ≤ 1)},
      genBetaIntegrand a b (e.symm (t, u)) =
      t ^ (a k - 1) * (1 - t) ^ (b k - 1) *
        genIncompleteBeta (prefixParams a k.1) (prefixParams b k.1) t *
        genIncompleteBeta (revSuffixParams b (k.1 + 1))
          (revSuffixParams a (k.1 + 1)) (1 - t) := by
  intro e
  have hk_le : k.1 ≤ m := Nat.le_of_lt_succ k.isLt
  let S₁ := orderedSimplexUpTo k.1 t
  let S₂ := {w : Fin (m - k.1) → ℝ | (∀ j, t ≤ w j) ∧ Monotone w ∧ (∀ j, w j ≤ 1)}
  let F := {u : Fin m → ℝ |
    (fun i : Fin k.1 ↦ u ⟨i.1, by omega⟩) ∈ S₁ ∧
    (∀ j : Fin (m - k.1), t ≤ u ⟨k.1 + j.1, by omega⟩) ∧
    Monotone (fun j : Fin (m - k.1) ↦ u ⟨k.1 + j.1, by omega⟩) ∧
    (∀ j : Fin (m - k.1), u ⟨k.1 + j.1, by omega⟩ ≤ 1)}
  have hS₂_meas : MeasurableSet S₂ := by
    have heq : S₂ =
        (⋂ j : Fin (m - k.1), {w : Fin (m - k.1) → ℝ | t ≤ w j}) ∩
        ((⋂ i : Fin (m - k.1), ⋂ j : Fin (m - k.1),
          {w : Fin (m - k.1) → ℝ | i ≤ j → w i ≤ w j}) ∩
         (⋂ j : Fin (m - k.1), {w : Fin (m - k.1) → ℝ | w j ≤ 1})) := by
      ext w; simp only [S₂, mem_ofPred_eq, mem_inter_iff, mem_iInter]; tauto
    rw [heq]
    refine (MeasurableSet.iInter fun j ↦
        measurableSet_le measurable_const (measurable_pi_apply j)).inter
      ((MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_).inter
      (MeasurableSet.iInter fun j ↦ measurableSet_le (measurable_pi_apply j) measurable_const))
    by_cases hij : i ≤ j
    · simpa [hij] using measurableSet_le (measurable_pi_apply i) (measurable_pi_apply j)
    · simp [hij]
  have hpre : (splitCoordEquiv m k.1 hk_le) ⁻¹' (S₁ ×ˢ S₂) = F := by
    ext u
    have h1 : (splitCoordEquiv m k.1 hk_le u).1 = fun i : Fin k.1 ↦ u ⟨i.1, by omega⟩ :=
      funext fun i ↦ splitCoordEquiv_apply_fst hk_le u i
    have h2 : (splitCoordEquiv m k.1 hk_le u).2 =
        fun j : Fin (m - k.1) ↦ u ⟨k.1 + j.1, by omega⟩ :=
      funext fun j ↦ splitCoordEquiv_apply_snd hk_le u j
    simp only [mem_preimage, mem_prod, S₁, S₂, F, mem_ofPred_eq, h1, h2]
  have hprod_eq : ∀ p : (Fin k.1 → ℝ) × (Fin (m - k.1) → ℝ),
      genBetaIntegrand a b (e.symm (t, (splitCoordEquiv m k.1 hk_le).symm p)) =
        (t ^ (a k - 1) * (1 - t) ^ (b k - 1)) *
          (genBetaIntegrand (prefixParams a k.1) (prefixParams b k.1) p.1 *
            genBetaIntegrand (fun j : Fin (m - k.1) ↦ a ⟨k.1 + 1 + j.1, by omega⟩)
              (fun j : Fin (m - k.1) ↦ b ⟨k.1 + 1 + j.1, by omega⟩) p.2) := by
    rintro ⟨y, w⟩
    simp only [genBetaIntegrand_def, e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    rw [Fin.prod_univ_succAbove _ k]
    simp only [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
    have hrest :
        (∏ j : Fin m,
          (Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) k t
            ((splitCoordEquiv m k.1 hk_le).symm (y, w)) (k.succAbove j)) ^
              (a (k.succAbove j) - 1) *
            (1 - Fin.insertNth (α := fun _ : Fin (m + 1) ↦ ℝ) k t
              ((splitCoordEquiv m k.1 hk_le).symm (y, w)) (k.succAbove j)) ^
              (b (k.succAbove j) - 1)) =
        genBetaIntegrand (fun j : Fin m ↦ a (k.succAbove j))
          (fun j : Fin m ↦ b (k.succAbove j)) ((splitCoordEquiv m k.1 hk_le).symm (y, w)) := by
      simp [genBetaIntegrand_def]
    rw [hrest, genBetaIntegrand_splitCoordEquiv_symm hk_le]
    congr 1; congr 1
    · congr 1
      · ext i
        simp only [prefixParams_apply]
        congr 1
        apply Fin.ext
        rw [Fin.succAbove_of_castSucc_lt _ _
          (show Fin.castSucc ⟨i.1, by omega⟩ < k from Fin.mk_lt_mk.mpr i.2)]
        rfl
      · ext i
        simp only [prefixParams_apply]
        congr 1
        apply Fin.ext
        rw [Fin.succAbove_of_castSucc_lt _ _
          (show Fin.castSucc ⟨i.1, by omega⟩ < k from Fin.mk_lt_mk.mpr i.2)]
        rfl
    · congr 1
      · ext j
        congr 1
        apply Fin.ext
        have hj := j.isLt
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr (by dsimp; omega))]
        dsimp
        omega
      · ext j
        congr 1
        apply Fin.ext
        have hj := j.isLt
        rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr (by dsimp; omega))]
        dsimp
        omega
  have hF_eq : {u : Fin m → ℝ |
      (fun i : Fin k.1 ↦ u ⟨i.1, by omega⟩) ∈ orderedSimplexUpTo k.1 t ∧
      (∀ j : Fin (m - k.1), t ≤ u ⟨k.1 + j.1, by omega⟩) ∧
      Monotone (fun j : Fin (m - k.1) ↦ u ⟨k.1 + j.1, by omega⟩) ∧
      (∀ j : Fin (m - k.1), u ⟨k.1 + j.1, by omega⟩ ≤ 1)} = F := rfl
  have hrew : ∫ u in (splitCoordEquiv m k.1 hk_le) ⁻¹' (S₁ ×ˢ S₂),
      genBetaIntegrand a b (e.symm (t, u)) =
      ∫ u in (splitCoordEquiv m k.1 hk_le) ⁻¹' (S₁ ×ˢ S₂),
        genBetaIntegrand a b (e.symm (t, (splitCoordEquiv m k.1 hk_le).symm
          (splitCoordEquiv m k.1 hk_le u))) :=
    setIntegral_congr_fun ((splitCoordEquiv m k.1 hk_le).measurable
      ((measurableSet_orderedSimplexUpTo k.1 t).prod hS₂_meas)) (fun u _ ↦ by simp)
  rw [hF_eq, ← hpre, hrew,
    (volume_preserving_splitCoordEquiv m k.1 hk_le).setIntegral_preimage_emb
      (splitCoordEquiv m k.1 hk_le).measurableEmbedding
      (fun p ↦ genBetaIntegrand a b (e.symm (t, (splitCoordEquiv m k.1 hk_le).symm p)))
      (S₁ ×ˢ S₂),
    Measure.volume_eq_prod,
    setIntegral_congr_fun ((measurableSet_orderedSimplexUpTo k.1 t).prod hS₂_meas)
      (fun p _ ↦ hprod_eq p),
    integral_const_mul, setIntegral_prod_mul, ← genIncompleteBeta_def,
    integral_reflect_orderedSimplex]
  have hgb_dim : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (u₁ v₁ : Fin d₁ → ℝ) (u₂ v₂ : Fin d₂ → ℝ),
      (∀ (i : Fin d₁) (hi : i.1 < d₂), u₁ i = u₂ ⟨i.1, hi⟩) →
      (∀ (i : Fin d₁) (hi : i.1 < d₂), v₁ i = v₂ ⟨i.1, hi⟩) →
      genIncompleteBeta u₁ v₁ (1 - t) = genIncompleteBeta u₂ v₂ (1 - t) := by
    rintro d₁ _ rfl u₁ v₁ u₂ v₂ hu hv
    congr 1
    · ext i; exact hu i i.2
    · ext i; exact hv i i.2
  have hrev_beta :
      genIncompleteBeta (fun i : Fin (m - k.1) ↦ b ⟨k.1 + 1 + (Fin.rev i).1, by omega⟩)
        (fun i : Fin (m - k.1) ↦ a ⟨k.1 + 1 + (Fin.rev i).1, by omega⟩) (1 - t) =
      genIncompleteBeta (revSuffixParams b (k.1 + 1))
        (revSuffixParams a (k.1 + 1)) (1 - t) := by
    refine hgb_dim _ _ (by omega) _ _ _ _ ?_ ?_
    · intro i hi
      simp only [revSuffixParams_apply]
      congr 1; apply Fin.ext
      have := i.isLt; dsimp only; rw [Fin.val_rev]; omega
    · intro i hi
      simp only [revSuffixParams_apply]
      congr 1; apply Fin.ext
      have := i.isLt; dsimp only; rw [Fin.val_rev]; omega
  rw [hrev_beta]
  ring

private noncomputable def coordMarginalDensity {n : ℕ} (a b : Fin n → ℝ) (k : Fin n) : ℝ → ℝ :=
  (Set.Ioo (0 : ℝ) 1).indicator fun t ↦
    (genBeta a b)⁻¹ * t ^ (a k - 1) * (1 - t) ^ (b k - 1) *
      genIncompleteBeta (prefixParams a k.1) (prefixParams b k.1) t *
      genIncompleteBeta (revSuffixParams b (k.1 + 1))
        (revSuffixParams a (k.1 + 1)) (1 - t)

private lemma coordMarginalDensity_nonneg {n : ℕ} (a b : Fin n → ℝ) (k : Fin n) (t : ℝ) :
    0 ≤ coordMarginalDensity a b k t := by
  dsimp only [coordMarginalDensity]
  by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1
  · rw [Set.indicator_of_mem ht]
    refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (inv_nonneg.mpr (genBeta_nonneg a b))
      (Real.rpow_nonneg ht.1.le _))
      (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _))
      (genIncompleteBeta_nonneg _ _ ⟨ht.1.le, ht.2.le⟩))
      (genIncompleteBeta_nonneg _ _ ⟨sub_nonneg.mpr ht.2.le, by linarith [ht.1]⟩)
  · rw [Set.indicator_of_notMem ht]

private lemma measurableSet_imp_le {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (p : Prop) :
    MeasurableSet {x : α | p → f x ≤ g x} := by
  by_cases hp : p <;> simp [hp, measurableSet_le hf hg]

private lemma orderedBetaMeasure_map_coord_real_eval {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (k : Fin n) {s : Set ℝ} (hs : MeasurableSet s) :
    ((orderedBetaMeasure a b).map (fun x ↦ x k)).real s =
      ∫ t in s, coordMarginalDensity a b k t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos k).ne'
  have := isProbabilityMeasure_orderedBetaMeasure ha hb
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) k
  rw [map_measureReal_apply (measurable_pi_apply k) hs,
    orderedBetaMeasure_real_apply ha hb ((measurable_pi_apply k) hs)]
  let R : Set (ℝ × (Fin m → ℝ)) :=
    {p | p.1 ∈ s ∩ Set.Ioo 0 1 ∧
      (fun i : Fin k.1 ↦ p.2 ⟨i.1, by omega⟩) ∈ orderedSimplexUpTo k.1 p.1 ∧
      (∀ j : Fin (m - k.1), p.1 ≤ p.2 ⟨k.1 + j.1, by omega⟩) ∧
      Monotone (fun j : Fin (m - k.1) ↦ p.2 ⟨k.1 + j.1, by omega⟩) ∧
      (∀ j : Fin (m - k.1), p.2 ⟨k.1 + j.1, by omega⟩ ≤ 1)}
  have hR_meas : MeasurableSet R := by
    have heq : R = (Prod.fst ⁻¹' (s ∩ Set.Ioo 0 1)) ∩
        ((⋂ i : Fin k.1, {p : ℝ × (Fin m → ℝ) | 0 ≤ p.2 ⟨i.1, by omega⟩}) ∩
         (⋂ i : Fin k.1, ⋂ j : Fin k.1,
           {p : ℝ × (Fin m → ℝ) | i ≤ j → p.2 ⟨i.1, by omega⟩ ≤ p.2 ⟨j.1, by omega⟩}) ∩
         (⋂ i : Fin k.1, {p : ℝ × (Fin m → ℝ) | p.2 ⟨i.1, by omega⟩ ≤ p.1}) ∩
         (⋂ j : Fin (m - k.1), {p : ℝ × (Fin m → ℝ) | p.1 ≤ p.2 ⟨k.1 + j.1, by omega⟩}) ∩
         (⋂ i : Fin (m - k.1), ⋂ j : Fin (m - k.1),
           {p : ℝ × (Fin m → ℝ) |
             i ≤ j → p.2 ⟨k.1 + i.1, by omega⟩ ≤ p.2 ⟨k.1 + j.1, by omega⟩}) ∩
         (⋂ j : Fin (m - k.1), {p : ℝ × (Fin m → ℝ) | p.2 ⟨k.1 + j.1, by omega⟩ ≤ 1})) := by
      ext p
      simp only [R, mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_orderedSimplexUpTo_iff,
        mem_iInter]
      tauto
    rw [heq]
    refine ((hs.inter measurableSet_Ioo).preimage measurable_fst).inter
      ((((((MeasurableSet.iInter fun i ↦
        measurableSet_le measurable_const
          ((measurable_pi_apply (⟨i.1, by omega⟩ : Fin m)).comp measurable_snd)).inter
        (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
          measurableSet_imp_le
            ((measurable_pi_apply (⟨i.1, by omega⟩ : Fin m)).comp measurable_snd)
            ((measurable_pi_apply (⟨j.1, by omega⟩ : Fin m)).comp measurable_snd)
            (i ≤ j))).inter
        (MeasurableSet.iInter fun i ↦
          measurableSet_le
            ((measurable_pi_apply (⟨i.1, by omega⟩ : Fin m)).comp measurable_snd)
            measurable_fst)).inter
        (MeasurableSet.iInter fun j ↦
          measurableSet_le measurable_fst
            ((measurable_pi_apply (⟨k.1 + j.1, by omega⟩ : Fin m)).comp measurable_snd))).inter
        (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
          measurableSet_imp_le
            ((measurable_pi_apply (⟨k.1 + i.1, by omega⟩ : Fin m)).comp measurable_snd)
            ((measurable_pi_apply (⟨k.1 + j.1, by omega⟩ : Fin m)).comp measurable_snd)
            (i ≤ j))).inter
        (MeasurableSet.iInter fun j ↦
          measurableSet_le
            ((measurable_pi_apply (⟨k.1 + j.1, by omega⟩ : Fin m)).comp measurable_snd)
            measurable_const))
  have hsucc_lt : ∀ (idx : Fin (m + 1)) (h : idx < k),
      k.succAbove ⟨idx.1, by omega⟩ = idx := by
    intro idx h
    rw [Fin.succAbove_of_castSucc_lt _ _ (show Fin.castSucc ⟨idx.1, by omega⟩ < k from h)]
    rfl
  have hsucc_gt : ∀ (idx : Fin (m + 1)) (h : k < idx),
      k.succAbove ⟨k.1 + (idx.1 - k.1 - 1), by omega⟩ = idx := by
    intro idx h
    have hidx := idx.isLt
    rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr (by simp))]
    ext; simp; omega
  have hae : e ⁻¹' R =ᵐ[volume] ((fun x ↦ x k) ⁻¹' s) ∩ orderedSimplex (m + 1) := by
    have hsub : e ⁻¹' R ⊆ ((fun x ↦ x k) ⁻¹' s) ∩ orderedSimplex (m + 1) := by
      intro x hx
      simp only [mem_preimage, R, mem_ofPred_eq, mem_inter_iff, mem_Ioo,
        mem_orderedSimplexUpTo_iff, e, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply] at hx
      rcases hx with ⟨⟨hxs, h0, h1⟩, ⟨hy0, hymono, hyk⟩, hkw, hwmono, hw1⟩
      refine ⟨hxs, fun idx ↦ ?_, fun i j hij ↦ ?_, fun idx ↦ ?_⟩
      · by_cases hlt : idx < k
        · simpa [hsucc_lt idx hlt] using hy0 ⟨idx.1, hlt⟩
        · by_cases heq : idx = k
          · subst heq; exact h0.le
          · have hgt : k < idx := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
            have hle := hkw ⟨idx.1 - k.1 - 1, by omega⟩
            dsimp only at hle
            rw [hsucc_gt idx hgt] at hle
            exact h0.le.trans hle
      · by_cases hi : i < k
        · by_cases hj : j < k
          · have hle := hymono (show (⟨i.1, hi⟩ : Fin k.1) ≤ ⟨j.1, hj⟩ from hij)
            dsimp only at hle
            rwa [hsucc_lt i hi, hsucc_lt j hj] at hle
          · by_cases hjk : j = k
            · subst hjk
              have hle := hyk ⟨i.1, hi⟩
              dsimp only at hle
              rwa [hsucc_lt i hi] at hle
            · have hjgt : k < j := lt_of_le_of_ne (not_lt.mp hj) (Ne.symm hjk)
              have hle1 := hyk ⟨i.1, hi⟩
              have hle2 := hkw ⟨j.1 - k.1 - 1, by omega⟩
              dsimp only at hle1 hle2
              rw [hsucc_lt i hi] at hle1
              rw [hsucc_gt j hjgt] at hle2
              exact hle1.trans hle2
        · by_cases hik : i = k
          · subst i
            by_cases hjk : j = k
            · subst j; exact le_rfl
            · have hjgt : k < j := lt_of_le_of_ne hij (Ne.symm hjk)
              have hle := hkw ⟨j.1 - k.1 - 1, by omega⟩
              dsimp only at hle
              rwa [hsucc_gt j hjgt] at hle
          · have higt : k < i := lt_of_le_of_ne (not_lt.mp hi) (Ne.symm hik)
            have hjgt : k < j := lt_of_lt_of_le higt hij
            have hle := hwmono (show (⟨i.1 - k.1 - 1, by omega⟩ : Fin (m - k.1)) ≤
              ⟨j.1 - k.1 - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
            dsimp only at hle
            rwa [hsucc_gt i higt, hsucc_gt j hjgt] at hle
      · by_cases hlt : idx < k
        · have hle := hyk ⟨idx.1, hlt⟩
          dsimp only at hle
          rw [hsucc_lt idx hlt] at hle
          exact hle.trans h1.le
        · by_cases heq : idx = k
          · subst idx; exact h1.le
          · have hgt : k < idx := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
            have hle := hw1 ⟨idx.1 - k.1 - 1, by omega⟩
            dsimp only at hle
            rwa [hsucc_gt idx hgt] at hle
    have hdiff : (((fun x ↦ x k) ⁻¹' s) ∩ orderedSimplex (m + 1)) \ (e ⁻¹' R) ⊆
        {x : Fin (m + 1) → ℝ | x k = 0} ∪ {x : Fin (m + 1) → ℝ | x k = 1} := by
      intro x ⟨⟨hxs, hx0, hxmono, hx1⟩, hnot⟩
      by_cases hk0 : x k = 0
      · exact Or.inl hk0
      · by_cases hk1 : x k = 1
        · exact Or.inr hk1
        · exfalso; apply hnot
          simp only [mem_preimage, R, mem_ofPred_eq, mem_inter_iff, mem_Ioo,
            mem_orderedSimplexUpTo_iff, e, MeasurableEquiv.piFinSuccAbove_apply,
            Fin.insertNthEquiv_symm_apply, Fin.removeNth_apply]
          refine ⟨⟨hxs, lt_of_le_of_ne (hx0 k) (Ne.symm hk0), lt_of_le_of_ne (hx1 k) hk1⟩,
            ⟨fun i ↦ hx0 _, fun i j hij ↦ hxmono (Fin.succAbove_le_succAbove_iff.mpr
              (Fin.mk_le_mk.mpr hij)), fun i ↦ ?_⟩,
            fun j ↦ ?_, fun i j hij ↦ hxmono (Fin.succAbove_le_succAbove_iff.mpr
              (Fin.mk_le_mk.mpr (by omega))), fun j ↦ hx1 _⟩
          · exact hxmono (by
              rw [Fin.succAbove_of_castSucc_lt _ _
                (show Fin.castSucc ⟨i.1, by omega⟩ < k from Fin.mk_lt_mk.mpr i.2)]
              exact Fin.le_iff_val_le_val.mpr i.2.le)
          · exact hxmono (by
              rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_iff_val_le_val.mpr (by simp))]
              exact Fin.le_iff_val_le_val.mpr (by dsimp; omega))
    have hcoord_null : ∀ c : ℝ, volume {x : Fin (m + 1) → ℝ | x k = c} = 0 := by
      intro c
      have hm : MeasurableSet ({c} ×ˢ (Set.univ : Set (Fin m → ℝ))) :=
        (measurableSet_singleton c).prod MeasurableSet.univ
      have hpre : e ⁻¹' ({c} ×ˢ (Set.univ : Set (Fin m → ℝ))) =
          {x : Fin (m + 1) → ℝ | x k = c} := by
        ext x; simp [e, MeasurableEquiv.piFinSuccAbove_apply]
      rw [← hpre, he.measure_preimage hm.nullMeasurableSet, Measure.volume_eq_prod,
        Measure.prod_prod]
      simp
    have hnull : volume ({x : Fin (m + 1) → ℝ | x k = 0} ∪
        {x : Fin (m + 1) → ℝ | x k = 1}) = 0 :=
      measure_union_null (hcoord_null 0) (hcoord_null 1)
    rw [Filter.eventuallyEqSet_iff]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
    exact ⟨fun h ↦ hsub h, fun h ↦ by by_contra hnot; exact hx (hdiff ⟨h, hnot⟩)⟩
  have hae_succ : e ⁻¹' R =ᵐ[volume] ((fun x ↦ x k) ⁻¹' s) ∩ orderedSimplex m.succ := hae
  have hint_orig : IntegrableOn (genBetaIntegrand a b)
      (((fun x ↦ x k) ⁻¹' s) ∩ orderedSimplex m.succ) :=
    (integrableOn_genBetaIntegrand_orderedSimplex ha hb).mono_set inter_subset_right
  have hint_pre : IntegrableOn (genBetaIntegrand a b) (e ⁻¹' R) :=
    hint_orig.congr_set_ae hae_succ
  have hint_pre' : IntegrableOn ((fun p : ℝ × (Fin m → ℝ) ↦ genBetaIntegrand a b (e.symm p)) ∘ e)
      (e ⁻¹' R) :=
    hint_pre.congr_fun (fun x _ ↦ by simp) (e.measurable hR_meas)
  have hint_R : IntegrableOn (fun p : ℝ × (Fin m → ℝ) ↦ genBetaIntegrand a b (e.symm p)) R :=
    (he.integrableOn_comp_preimage e.measurableEmbedding).mp hint_pre'
  have hrew_R : ∫ x in e ⁻¹' R, genBetaIntegrand a b x =
      ∫ x in e ⁻¹' R, genBetaIntegrand a b (e.symm (e x)) :=
    setIntegral_congr_fun (e.measurable hR_meas) (fun x _ ↦ by simp)
  rw [← setIntegral_congr_set hae_succ, hrew_R,
    he.setIntegral_preimage_emb e.measurableEmbedding
      (fun p : ℝ × (Fin m → ℝ) ↦ genBetaIntegrand a b (e.symm p)) R,
    Measure.volume_eq_prod]
  have hR_prod : R = ((s ∩ Set.Ioo 0 1) ×ˢ Set.univ) ∩ R := by ext p; simp [R]
  have hint_ind : IntegrableOn
      (R.indicator fun p : ℝ × (Fin m → ℝ) ↦ genBetaIntegrand a b (e.symm p))
      ((s ∩ Set.Ioo 0 1) ×ˢ Set.univ) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (hint_R.integrable_indicator hR_meas).integrableOn
  have hrhs : ∫ t in s, coordMarginalDensity a b k t =
      (genBeta a b)⁻¹ * ∫ t in s ∩ Set.Ioo 0 1,
        t ^ (a k - 1) * (1 - t) ^ (b k - 1) *
          genIncompleteBeta (prefixParams a k.1) (prefixParams b k.1) t *
          genIncompleteBeta (revSuffixParams b (k.1 + 1))
            (revSuffixParams a (k.1 + 1)) (1 - t) := by
    rw [coordMarginalDensity, ← setIntegral_indicator measurableSet_Ioo]
    conv_rhs => rw [← smul_eq_mul, ← integral_smul]
    refine setIntegral_congr_fun hs fun t _ ↦ ?_
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) 1 <;> simp [ht, mul_assoc]
  rw [hR_prod, ← setIntegral_indicator hR_meas, setIntegral_prod _ hint_ind, hrhs]
  congr 1
  refine setIntegral_congr_fun (hs.inter measurableSet_Ioo) fun t ht ↦ ?_
  let F_t : Set (Fin m → ℝ) := {u : Fin m → ℝ |
    (fun i : Fin k.1 ↦ u ⟨i.1, by omega⟩) ∈ orderedSimplexUpTo k.1 t ∧
    (∀ j : Fin (m - k.1), t ≤ u ⟨k.1 + j.1, by omega⟩) ∧
    Monotone (fun j : Fin (m - k.1) ↦ u ⟨k.1 + j.1, by omega⟩) ∧
    (∀ j : Fin (m - k.1), u ⟨k.1 + j.1, by omega⟩ ≤ 1)}
  have hF_meas : MeasurableSet F_t := by
    have heq : F_t =
        (⋂ i : Fin k.1, {u : Fin m → ℝ | 0 ≤ u ⟨i.1, by omega⟩}) ∩
        (⋂ i : Fin k.1, ⋂ j : Fin k.1,
          {u : Fin m → ℝ | i ≤ j → u ⟨i.1, by omega⟩ ≤ u ⟨j.1, by omega⟩}) ∩
        (⋂ i : Fin k.1, {u : Fin m → ℝ | u ⟨i.1, by omega⟩ ≤ t}) ∩
        (⋂ j : Fin (m - k.1), {u : Fin m → ℝ | t ≤ u ⟨k.1 + j.1, by omega⟩}) ∩
        (⋂ i : Fin (m - k.1), ⋂ j : Fin (m - k.1),
          {u : Fin m → ℝ | i ≤ j → u ⟨k.1 + i.1, by omega⟩ ≤ u ⟨k.1 + j.1, by omega⟩}) ∩
        (⋂ j : Fin (m - k.1), {u : Fin m → ℝ | u ⟨k.1 + j.1, by omega⟩ ≤ 1}) := by
      ext u; simp only [F_t, mem_ofPred_eq, mem_inter_iff, mem_orderedSimplexUpTo_iff,
        mem_iInter]; tauto
    rw [heq]
    refine (((((MeasurableSet.iInter fun i ↦
      measurableSet_le measurable_const (measurable_pi_apply _)).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        measurableSet_imp_le (measurable_pi_apply _) (measurable_pi_apply _) (i ≤ j))).inter
      (MeasurableSet.iInter fun i ↦
        measurableSet_le (measurable_pi_apply _) measurable_const)).inter
      (MeasurableSet.iInter fun j ↦
        measurableSet_le measurable_const (measurable_pi_apply _))).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦
        measurableSet_imp_le (measurable_pi_apply _) (measurable_pi_apply _) (i ≤ j))).inter
      (MeasurableSet.iInter fun j ↦
        measurableSet_le (measurable_pi_apply _) measurable_const)
  have hsec : ∀ u : Fin m → ℝ,
      R.indicator (fun p : ℝ × (Fin m → ℝ) ↦ genBetaIntegrand a b (e.symm p)) (t, u) =
        F_t.indicator (fun u ↦ genBetaIntegrand a b (e.symm (t, u))) u := by
    intro u
    by_cases hu : u ∈ F_t
    · have hp : (t, u) ∈ R := ⟨ht, hu.1, hu.2.1, hu.2.2.1, hu.2.2.2⟩
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hu]
    · have hp : (t, u) ∉ R := fun h ↦ hu ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hu]
  rw [integral_congr_ae (Filter.Eventually.of_forall hsec),
    integral_indicator hF_meas, Measure.restrict_univ, insertNth_fiber_integral a b k]

private lemma integrable_coordMarginalDensity {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (k : Fin n) :
    Integrable (coordMarginalDensity a b k) := by
  have := isProbabilityMeasure_orderedBetaMeasure ha hb
  by_contra hnot
  have h0 : ∫ t, coordMarginalDensity a b k t = 0 := integral_undef hnot
  have h1 := orderedBetaMeasure_map_coord_real_eval ha hb k MeasurableSet.univ
  rw [setIntegral_univ, h0, map_measureReal_apply (measurable_pi_apply k) MeasurableSet.univ,
    preimage_univ, measureReal_def, measure_univ, ENNReal.toReal_one] at h1
  norm_num at h1

/-- Coordinate marginal law of $X_k$ under `orderedBetaMeasure a b` (Theorem `Thm1`(iii), Equation
`Thm1_eqn2`). -/
theorem orderedBetaMeasure_marginal_eq {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (k : Fin n) :
    (orderedBetaMeasure a b).map (fun x ↦ x k) =
      volume.withDensity (fun x ↦ ENNReal.ofReal ((Set.Ioo (0 : ℝ) 1).indicator (fun t ↦
        (genBeta a b)⁻¹ * t ^ (a k - 1) * (1 - t) ^ (b k - 1) *
          genIncompleteBeta (prefixParams a k.1) (prefixParams b k.1) t *
          genIncompleteBeta (revSuffixParams b (k.1 + 1))
            (revSuffixParams a (k.1 + 1)) (1 - t)) x)) := by
  have := isProbabilityMeasure_orderedBetaMeasure ha hb
  have hg_int := integrable_coordMarginalDensity ha hb k
  ext s hs
  rw [withDensity_apply _ hs]
  change (Measure.map (fun x ↦ x k) (orderedBetaMeasure a b)) s =
    ∫⁻ x in s, ENNReal.ofReal (coordMarginalDensity a b k x)
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn
    (Filter.Eventually.of_forall (coordMarginalDensity_nonneg a b k)),
    ← orderedBetaMeasure_map_coord_real_eval ha hb k hs, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Integral representation of $B(a; b)$ splitting at coordinate $k$ (Proposition `Proposition1`(v),
Equation `B_integral_identity2`). -/
theorem genBeta_eq_integral_split {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (k : Fin n) :
    genBeta a b =
      ∫ x in (0 : ℝ)..1,
        x ^ (a k - 1) * (1 - x) ^ (b k - 1) *
          genIncompleteBeta (prefixParams a k.1) (prefixParams b k.1) x *
          genIncompleteBeta (revSuffixParams b (k.1 + 1))
            (revSuffixParams a (k.1 + 1)) (1 - x) := by
  have := isProbabilityMeasure_orderedBetaMeasure ha hb
  have h1 := orderedBetaMeasure_map_coord_real_eval ha hb k MeasurableSet.univ
  rw [map_measureReal_apply (measurable_pi_apply k) MeasurableSet.univ, preimage_univ,
    measureReal_def, measure_univ, ENNReal.toReal_one, setIntegral_univ] at h1
  have hIOO : ∫ t, coordMarginalDensity a b k t =
      (genBeta a b)⁻¹ * ∫ x in (0 : ℝ)..1,
        x ^ (a k - 1) * (1 - x) ^ (b k - 1) *
          genIncompleteBeta (prefixParams a k.1) (prefixParams b k.1) x *
          genIncompleteBeta (revSuffixParams b (k.1 + 1))
            (revSuffixParams a (k.1 + 1)) (1 - x) := by
    rw [coordMarginalDensity, integral_indicator measurableSet_Ioo,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    ring
  rw [hIOO] at h1
  have hgb : genBeta a b ≠ 0 := (genBeta_pos ha hb).ne'
  calc
    genBeta a b = genBeta a b * 1 := (mul_one _).symm
    _ = genBeta a b * ((genBeta a b)⁻¹ * ∫ x in (0 : ℝ)..1,
          x ^ (a k - 1) * (1 - x) ^ (b k - 1) *
            genIncompleteBeta (prefixParams a k.1) (prefixParams b k.1) x *
            genIncompleteBeta (revSuffixParams b (k.1 + 1))
              (revSuffixParams a (k.1 + 1)) (1 - x)) := by
          conv_lhs => rhs; rw [h1]
    _ = ∫ x in (0 : ℝ)..1,
          x ^ (a k - 1) * (1 - x) ^ (b k - 1) *
            genIncompleteBeta (prefixParams a k.1) (prefixParams b k.1) x *
            genIncompleteBeta (revSuffixParams b (k.1 + 1))
              (revSuffixParams a (k.1 + 1)) (1 - x) := by
          rw [← mul_assoc, mul_inv_cancel₀ hgb, one_mul]

/-! ### Cumulative / Survival Laws and Beta Moments (Theorem 1(iv)–(v)) -/

/-- Cumulative distribution function $\mathbb{P}(X_k \le z)$ (Theorem `Thm1`(iv), Equation
`Thm1_eqn3`). -/
theorem orderedBetaMeasure_coord_le_prob {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (k : Fin n) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    (orderedBetaMeasure a b).real {x | x k ≤ z} =
      ∑ j : Fin (n + 1) with k.1 + 1 ≤ j.1,
        (genBeta a b)⁻¹ *
          genIncompleteBeta (prefixParams a j.1 (Nat.le_of_lt_succ j.isLt))
            (prefixParams b j.1 (Nat.le_of_lt_succ j.isLt)) z *
          genIncompleteBeta (revSuffixParams b j.1 (Nat.le_of_lt_succ j.isLt))
            (revSuffixParams a j.1 (Nat.le_of_lt_succ j.isLt)) (1 - z) := by
  have hint := integrableOn_genBetaIntegrand_orderedSimplex ha hb
  have hinter : {x : Fin n → ℝ | x k ≤ z} ∩ orderedSimplex n =
      ⋃ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ k.1 + 1 ≤ j.1),
        (simplexSplitSet n j.1 (Nat.le_of_lt_succ j.isLt) z ∩ orderedSimplex n) := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun ⟨hxk, hsimp⟩ ↦ ?_, fun ⟨j, hj, hsplit, hsimp⟩ ↦ ⟨?_, hsimp⟩⟩
    · have huniv : x ∈ orderedSimplex n := hsimp
      rw [orderedSimplex_eq_biUnion_simplexSplitSet n z] at huniv
      simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_inter_iff] at huniv
      obtain ⟨j, hsplit, _⟩ := huniv
      refine ⟨j, ?_, hsplit, hsimp⟩
      by_contra hnot
      push Not at hnot
      have hklt := k.isLt
      have hgt : z < x k := by
        have h1 := hsplit.2 ⟨k.1 - j.1, by omega⟩
        have hidx : (⟨j.1 + (k.1 - j.1), by omega⟩ : Fin n) = k := by ext; simp; omega
        rwa [hidx] at h1
      linarith
    · exact hsplit.1 ⟨k.1, hj⟩
  have hdisj : (↑(Finset.univ.filter (fun j : Fin (n + 1) ↦ k.1 + 1 ≤ j.1)) :
      Set (Fin (n + 1))).PairwiseDisjoint
      (fun j : Fin (n + 1) ↦
        simplexSplitSet n j.1 (Nat.le_of_lt_succ j.isLt) z ∩ orderedSimplex n) := by
    intro j₁ _ j₂ _ hne
    exact (pairwiseDisjoint_simplexSplitSet n z trivial trivial hne).mono
      inter_subset_left inter_subset_left
  have hm_le : MeasurableSet {x : Fin n → ℝ | x k ≤ z} :=
    measurableSet_le (measurable_pi_apply k) measurable_const
  rw [orderedBetaMeasure_real_apply ha hb hm_le, hinter,
    integral_biUnion_finset _
      (fun j _ ↦ (measurableSet_simplexSplitSet n j.1 _ z).inter (measurableSet_orderedSimplex n))
      hdisj (fun j _ ↦ hint.mono_set inter_subset_right), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [setIntegral_simplexSplitSet (Nat.le_of_lt_succ j.isLt) a b hz, mul_assoc]

/-- Survival probability $\mathbb{P}(z < X_k)$ (Theorem `Thm1`(iv), Equation `Thm1_eqn4`). -/
theorem orderedBetaMeasure_coord_gt_prob {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (k : Fin n) {z : ℝ} (hz : z ∈ Set.Icc 0 1) :
    (orderedBetaMeasure a b).real {x | z < x k} =
      ∑ j : Fin (n + 1) with j.1 ≤ k.1,
        (genBeta a b)⁻¹ *
          genIncompleteBeta (prefixParams a j.1 (Nat.le_of_lt_succ j.isLt))
            (prefixParams b j.1 (Nat.le_of_lt_succ j.isLt)) z *
          genIncompleteBeta (revSuffixParams b j.1 (Nat.le_of_lt_succ j.isLt))
            (revSuffixParams a j.1 (Nat.le_of_lt_succ j.isLt)) (1 - z) := by
  have hint := integrableOn_genBetaIntegrand_orderedSimplex ha hb
  have hinter : {x : Fin n → ℝ | z < x k} ∩ orderedSimplex n =
      ⋃ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 ≤ k.1),
        (simplexSplitSet n j.1 (Nat.le_of_lt_succ j.isLt) z ∩ orderedSimplex n) := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and]
    refine ⟨fun ⟨hxk, hsimp⟩ ↦ ?_, fun ⟨j, hj, hsplit, hsimp⟩ ↦ ⟨?_, hsimp⟩⟩
    · have huniv : x ∈ orderedSimplex n := hsimp
      rw [orderedSimplex_eq_biUnion_simplexSplitSet n z] at huniv
      simp only [Finset.mem_univ, iUnion_true, mem_iUnion, mem_inter_iff] at huniv
      obtain ⟨j, hsplit, _⟩ := huniv
      refine ⟨j, ?_, hsplit, hsimp⟩
      by_contra hnot
      push Not at hnot
      have hle : x k ≤ z := hsplit.1 ⟨k.1, by omega⟩
      linarith
    · have hklt := k.isLt
      have h1 := hsplit.2 ⟨k.1 - j.1, by omega⟩
      have hidx : (⟨j.1 + (k.1 - j.1), by omega⟩ : Fin n) = k := by ext; simp; omega
      rwa [hidx] at h1
  have hdisj : (↑(Finset.univ.filter (fun j : Fin (n + 1) ↦ j.1 ≤ k.1)) :
      Set (Fin (n + 1))).PairwiseDisjoint
      (fun j : Fin (n + 1) ↦
        simplexSplitSet n j.1 (Nat.le_of_lt_succ j.isLt) z ∩ orderedSimplex n) := by
    intro j₁ _ j₂ _ hne
    exact (pairwiseDisjoint_simplexSplitSet n z trivial trivial hne).mono
      inter_subset_left inter_subset_left
  have hm_lt : MeasurableSet {x : Fin n → ℝ | z < x k} :=
    measurableSet_lt measurable_const (measurable_pi_apply k)
  rw [orderedBetaMeasure_real_apply ha hb hm_lt, hinter,
    integral_biUnion_finset _
      (fun j _ ↦ (measurableSet_simplexSplitSet n j.1 _ z).inter (measurableSet_orderedSimplex n))
      hdisj (fun j _ ↦ hint.mono_set inter_subset_right), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [setIntegral_simplexSplitSet (Nat.le_of_lt_succ j.isLt) a b hz, mul_assoc]

/-- Joint product moment $\mathbb{E}\!\left[\prod_{i=1}^n X_i^{\alpha_i}(1 - X_i)^{\beta_i}
\right]$ (corrected Theorem `Thm1`(v), Equation `Thm1_eqn6`). -/
theorem orderedBetaMeasure_expectation_prod_rpow {n : ℕ} {a b α β : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hα : ∀ i, -a i < α i) (hβ : ∀ i, -b i < β i) :
    Integrable (fun x ↦ ∏ i, x i ^ α i * (1 - x i) ^ β i) (orderedBetaMeasure a b) ∧
      ∫ x, (∏ i, x i ^ α i * (1 - x i) ^ β i) ∂orderedBetaMeasure a b =
        (genBeta a b)⁻¹ * genBeta (fun i ↦ a i + α i) (fun i ↦ b i + β i) := by
  have hae : orderedSimplex n ∩ Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1) =ᵐ[volume]
      orderedSimplex n := by
    filter_upwards [pi_Ioo_ae_eq_pi_Icc n] with x hx
    simp only [mem_inter_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hx.mpr (orderedSimplex_subset_pi_Icc h)⟩⟩
  have hm : MeasurableSet
      (orderedSimplex n ∩ Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1)) :=
    (measurableSet_orderedSimplex n).inter (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo)
  have hpt : ∀ x ∈ orderedSimplex n ∩ Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioo (0 : ℝ) 1),
      genBetaIntegrand a b x • (∏ i, x i ^ α i * (1 - x i) ^ β i) =
        genBetaIntegrand (fun i ↦ a i + α i) (fun i ↦ b i + β i) x := by
    intro x hx
    simp only [smul_eq_mul, genBetaIntegrand_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hxi := hx.2 i (mem_univ i)
    have hx0 : 0 < x i := hxi.1
    have hx1 : 0 < 1 - x i := sub_pos.mpr hxi.2
    have hxa : x i ^ (a i - 1) * x i ^ α i = x i ^ (a i + α i - 1) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have hxb : (1 - x i) ^ (b i - 1) * (1 - x i) ^ β i = (1 - x i) ^ (b i + β i - 1) := by
      rw [← Real.rpow_add hx1]; congr 1; ring
    calc
      x i ^ (a i - 1) * (1 - x i) ^ (b i - 1) * (x i ^ α i * (1 - x i) ^ β i)
        = (x i ^ (a i - 1) * x i ^ α i) * ((1 - x i) ^ (b i - 1) * (1 - x i) ^ β i) := by ring
      _ = x i ^ (a i + α i - 1) * (1 - x i) ^ (b i + β i - 1) := by rw [hxa, hxb]
  refine ⟨?_, ?_⟩
  · rw [integrable_orderedBetaMeasure_iff ha hb]
    have ha' : ∀ i, 0 < a i + α i := fun i ↦ by linarith [hα i]
    have hb' : ∀ i, 0 < b i + β i := fun i ↦ by linarith [hβ i]
    exact (((integrableOn_genBetaIntegrand_orderedSimplex ha' hb').congr_set_ae hae).congr_fun
      (fun x hx ↦ (hpt x hx).symm) hm).congr_set_ae hae.symm
  · rw [integral_orderedBetaMeasure a b, smul_eq_mul]
    congr 1
    rw [← setIntegral_congr_set hae, genBeta_def, genIncompleteBeta_def,
      ← orderedSimplex_eq_orderedSimplexUpTo n, ← setIntegral_congr_set hae]
    exact setIntegral_congr_fun hm hpt

/-- Marginal coordinate moment $\mathbb{E}[X_k^{\alpha}(1 - X_k)^{\beta}]$ (Theorem `Thm1`(v),
Equation `Thm1_eqn5`). -/
theorem orderedBetaMeasure_expectation_coord_rpow {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (k : Fin n) {α β : ℝ}
    (hα : -a k < α) (hβ : -b k < β) :
    Integrable (fun x ↦ x k ^ α * (1 - x k) ^ β) (orderedBetaMeasure a b) ∧
      ∫ x, x k ^ α * (1 - x k) ^ β ∂orderedBetaMeasure a b =
        (genBeta a b)⁻¹ *
          genBeta (Function.update a k (a k + α)) (Function.update b k (b k + β)) := by
  let α' : Fin n → ℝ := Function.update 0 k α
  let β' : Fin n → ℝ := Function.update 0 k β
  have hα' : ∀ i, -a i < α' i := by
    intro i; by_cases hik : i = k
    · subst hik; simp [α', hα]
    · simp [α', hik, ha i]
  have hβ' : ∀ i, -b i < β' i := by
    intro i; by_cases hik : i = k
    · subst hik; simp [β', hβ]
    · simp [β', hik, hb i]
  have hprod_eq : ∀ x : Fin n → ℝ,
      x k ^ α * (1 - x k) ^ β = ∏ i : Fin n, x i ^ α' i * (1 - x i) ^ β' i := by
    intro x
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hk_term : x k ^ α' k * (1 - x k) ^ β' k = x k ^ α * (1 - x k) ^ β := by
      simp [α', β']
    have hother : ∏ i ∈ Finset.univ.erase k, x i ^ α' i * (1 - x i) ^ β' i = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hik := (Finset.mem_erase.mp hi).1
      simp [α', β', hik]
    rw [hk_term, hother, mul_one]
  obtain ⟨hint, heq⟩ := orderedBetaMeasure_expectation_prod_rpow ha hb hα' hβ'
  have ha_eq : (fun i ↦ a i + α' i) = Function.update a k (a k + α) := by
    ext i; by_cases hik : i = k <;> simp [α', hik]
  have hb_eq : (fun i ↦ b i + β' i) = Function.update b k (b k + β) := by
    ext i; by_cases hik : i = k <;> simp [β', hik]
  simp_rw [hprod_eq]
  exact ⟨hint, by rw [heq, ha_eq, hb_eq]⟩

/-- Counterexample showing that printed Equation `Thm1_eqn6` (with $(1 - X_k)^{\beta_i}$ instead of
$(1 - X_i)^{\beta_i}$) does not hold: for $n = 2$, $a = (1, 1)$, $b = (1, 1)$, $\alpha = (0, 0)$,
$\beta = (1, 0)$, and $k = 1$, the left-hand side is $1/3$ whereas the right-hand side is $2/3$. -/
theorem thm1_eqn6_printed_counterexample :
    let a : Fin 2 → ℝ := fun _ ↦ 1
    let b : Fin 2 → ℝ := fun _ ↦ 1
    let α : Fin 2 → ℝ := fun _ ↦ 0
    let β : Fin 2 → ℝ := ![1, 0]
    let k : Fin 2 := 1
    Integrable (fun x ↦ ∏ i, x i ^ α i * (1 - x k) ^ β i) (orderedBetaMeasure a b) ∧
      ∫ x, (∏ i, x i ^ α i * (1 - x k) ^ β i) ∂orderedBetaMeasure a b ≠
        (genBeta a b)⁻¹ * genBeta (fun i ↦ a i + α i) (fun i ↦ b i + β i) := by
  intro a b α β k
  have ha : ∀ i, 0 < a i := fun _ ↦ zero_lt_one
  have hb : ∀ i, 0 < b i := fun _ ↦ zero_lt_one
  have hprod : ∀ x : Fin 2 → ℝ,
      (∏ i : Fin 2, x i ^ α i * (1 - x k) ^ β i) = 1 - x k := by
    intro x
    rw [Fin.prod_univ_two]
    simp [α, β, k]
  refine ⟨?_, ?_⟩
  · have hint_coord :
        Integrable (fun x ↦ x k ^ (0 : ℝ) * (1 - x k) ^ (1 : ℝ)) (orderedBetaMeasure a b) :=
      (orderedBetaMeasure_expectation_coord_rpow ha hb k (by simp [a]) (by simp [b])).1
    exact hint_coord.congr (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hprod]; simp)
  have ha' : ∀ i : Fin 2, 0 < a i + α i := fun i ↦ by fin_cases i <;> simp [a, α]
  have hb' : ∀ i : Fin 2, 0 < b i + β i := fun i ↦ by fin_cases i <;> simp [b, β]
  have h1_11 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      genIncompleteBeta (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 1) t = t := by
    intro t ht
    rw [genIncompleteBeta_one _ _ ht]
    simp
  have hgen_ab : genBeta a b = 1 / 2 := by
    rw [genBeta_def, genIncompleteBeta_succ_eq_integral ha hb ⟨zero_le_one, le_rfl⟩]
    have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        t ^ (a (Fin.last 1) - 1) * (1 - t) ^ (b (Fin.last 1) - 1) *
          genIncompleteBeta (fun i : Fin 1 ↦ a i.castSucc)
            (fun i : Fin 1 ↦ b i.castSucc) t = t := by
      intro t ht
      have h1 := h1_11 t ⟨ht.1.le, ht.2⟩
      simp [a, b, h1]
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le zero_le_one]
    simp
  have h1_12 : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      genIncompleteBeta (fun _ : Fin 1 ↦ 1) (fun _ : Fin 1 ↦ 2) t = t - t ^ 2 / 2 := by
    intro t ht
    rw [genIncompleteBeta_one _ _ ht]
    have hcongr : ∀ s : ℝ, s ^ ((1 : ℝ) - 1) * (1 - s) ^ ((2 : ℝ) - 1) = 1 - s := by
      intro s; norm_num
    simp_rw [hcongr]
    have hint_id : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 t :=
      Continuous.intervalIntegrable (by fun_prop) 0 t
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_id]
    simp
  have hgen_rhs : genBeta (fun i ↦ a i + α i) (fun i ↦ b i + β i) = 1 / 3 := by
    rw [genBeta_def, genIncompleteBeta_succ_eq_integral ha' hb' ⟨zero_le_one, le_rfl⟩]
    have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        t ^ ((a (Fin.last 1) + α (Fin.last 1)) - 1) *
          (1 - t) ^ ((b (Fin.last 1) + β (Fin.last 1)) - 1) *
          genIncompleteBeta (fun i : Fin 1 ↦ a i.castSucc + α i.castSucc)
            (fun i : Fin 1 ↦ b i.castSucc + β i.castSucc) t = t - t ^ 2 / 2 := by
      intro t ht
      have h1 := h1_12 t ⟨ht.1.le, ht.2⟩
      have heq_a : (fun i : Fin 1 ↦ a i.castSucc + α i.castSucc) = fun _ ↦ 1 := by
        ext i; fin_cases i; simp [a, α]
      have heq_b : (fun i : Fin 1 ↦ b i.castSucc + β i.castSucc) = fun _ ↦ 2 := by
        ext i; fin_cases i; simp [b, β]; norm_num
      rw [heq_a, heq_b, h1]
      simp [a, b, α, β]
    have hint_id1 : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hint_sq : IntervalIntegrable (fun x : ℝ ↦ x ^ 2 / 2) volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    rw [intervalIntegral.integral_of_le zero_le_one,
      setIntegral_congr_fun measurableSet_Ioc hcongr, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_sub hint_id1 hint_sq, intervalIntegral.integral_div]
    simp only [integral_id, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, integral_pow,
      Nat.reduceAdd, zero_pow, sub_zero, one_pow]
    norm_num
  have hlhs : ∫ x, (∏ i, x i ^ α i * (1 - x k) ^ β i) ∂orderedBetaMeasure a b = 1 / 3 := by
    simp_rw [hprod]
    have hint_eq : (∫ x, (1 - x k) ∂orderedBetaMeasure a b) =
        ∫ x, x k ^ (0 : ℝ) * (1 - x k) ^ (1 : ℝ) ∂orderedBetaMeasure a b :=
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by simp)
    rw [hint_eq,
      (orderedBetaMeasure_expectation_coord_rpow ha hb k (by simp [a]) (by simp [b])).2]
    have ha_upd : ∀ i : Fin 2, 0 < Function.update a k (a k + 0) i := by
      intro i; fin_cases i <;> simp [a, k]
    have hb_upd : ∀ i : Fin 2, 0 < Function.update b k (b k + 1) i := by
      intro i; fin_cases i <;> simp [b, k]
    have hgen_lhs :
        genBeta (Function.update a k (a k + 0)) (Function.update b k (b k + 1)) = 1 / 6 := by
      rw [genBeta_def, genIncompleteBeta_succ_eq_integral ha_upd hb_upd ⟨zero_le_one, le_rfl⟩]
      have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          t ^ (Function.update a k (a k + 0) (Fin.last 1) - 1) *
            (1 - t) ^ (Function.update b k (b k + 1) (Fin.last 1) - 1) *
            genIncompleteBeta (fun i : Fin 1 ↦ Function.update a k (a k + 0) i.castSucc)
              (fun i : Fin 1 ↦ Function.update b k (b k + 1) i.castSucc) t = t - t ^ 2 := by
        intro t ht
        have h1 := h1_11 t ⟨ht.1.le, ht.2⟩
        have heq_a : (fun i : Fin 1 ↦ Function.update a k (a k + 0) i.castSucc) = fun _ ↦ 1 := by
          ext i; fin_cases i; simp [a, k]
        have heq_b : (fun i : Fin 1 ↦ Function.update b k (b k + 1) i.castSucc) = fun _ ↦ 1 := by
          ext i; fin_cases i; simp [b, k]
        rw [heq_a, heq_b, h1]
        simp [a, b, k]
        ring
      have hint_id1 : IntervalIntegrable (fun x : ℝ ↦ x) volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 1
      have hint_p2 : IntervalIntegrable (fun x : ℝ ↦ x ^ 2) volume 0 1 :=
        Continuous.intervalIntegrable (by fun_prop) 0 1
      rw [intervalIntegral.integral_of_le zero_le_one,
        setIntegral_congr_fun measurableSet_Ioc hcongr,
        ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_sub hint_id1 hint_p2]
      simp only [integral_id, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, integral_pow,
        Nat.reduceAdd, zero_pow, sub_zero, one_pow]
      norm_num
    rw [hgen_lhs, hgen_ab]
    norm_num
  rw [hlhs, hgen_ab, hgen_rhs]
  norm_num

end Papers.arxiv_2305_00846
