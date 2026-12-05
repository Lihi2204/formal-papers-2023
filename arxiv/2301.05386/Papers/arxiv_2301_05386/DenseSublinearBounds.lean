module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "Robust Domination in
   Random Graphs", arXiv:2301.05386, https://arxiv.org/abs/2301.05386. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05386.DenseSampling

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Sublinear-Density Upper Deviation Bound for Robust Domination

This module formalizes Lemma 2(a) (, Eq. `(2.9)` / ) of
Ghurumuruhan Ganesan, *Robust Domination in Random Graphs* (`arXiv:2301.05386`), establishing the
upper deviation bound for the robust domination number `γ(G \ H)` under `G(Fin n, p)` when `H` has
maximum degree `Δ ≤ r₀ * n - 1` and the edge probability satisfies
`lam₁ / n ≤ p ≤ min (1 / 2) (1 - exp (-ε ^ 2 * (1 - r₀) / 16))`:

`P(γ(G \ H) ≤ (1 + 6 * ε) * uFun n p p / (1 - r₀)) ≥`
`  1 - min (exp (-lam₂ * n / (4 * (n * p) ^ ((1 + 4 * ε) / (1 - r₀))))) (1 / (n * p) ^ (ε / 2))`.

## Main declarations

- `Papers.arxiv_2301_05386.lemma2a_upper_deviation`: Lemma 2(a), upper deviation bound for
  `lam₁ / n ≤ p ≤ min (1 / 2) (1 - exp (-ε ^ 2 * (1 - r₀) / 16))`.

## Source correspondence

- `rob_dom_rev2.tex`:
  - Section 2, Lemma 2, Part (a), Eq.:
    `lemma2a_upper_deviation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2301_05386

open Filter MeasureTheory Measure ProbabilityTheory Real Set SimpleGraph unitInterval
open scoped ENNReal Finset ProbabilityTheory

/-! ### 1. Regime 1 (`p ≤ 1 - exp (-min(ε, 1/8)² (1 - r₀) / 16)`): tuple sampling & moments -/

private noncomputable def uniformFinMeasure (n : ℕ) : Measure (Fin n) :=
  ProbabilityTheory.uniformOn Set.univ

private lemma isProbabilityMeasure_uniformFinMeasure {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (uniformFinMeasure n) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ ⟨⟨0, hn⟩, Set.mem_univ _⟩

private lemma uniformFinMeasure_real_setOf {n : ℕ} (hn : 1 ≤ n) (P : Fin n → Prop)
    [DecidablePred P] :
    (uniformFinMeasure n).real {u : Fin n | P u} =
      ((Finset.univ.filter P).card : ℝ) / (n : ℝ) := by
  have : IsProbabilityMeasure (uniformFinMeasure n) := isProbabilityMeasure_uniformFinMeasure hn
  have hfinU : (Set.univ : Set (Fin n)).Finite := Set.finite_univ
  have hfinP : {u : Fin n | P u}.Finite := Set.toFinite _
  have hinter : #(hfinU.toFinset ∩ hfinP.toFinset) = (Finset.univ.filter P).card := by
    congr 1; ext u; simp
  have hcardU : #hfinU.toFinset = n := by
    rw [← Set.ncard_eq_toFinset_card Set.univ hfinU, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rw [measureReal_def, uniformFinMeasure]
  conv_lhs => rw [← Set.Finite.coe_toFinset hfinU, ← Set.Finite.coe_toFinset hfinP]
  rw [ProbabilityTheory.uniformOn_apply_finset, hinter, hcardU, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

private lemma integral_uniformFinMeasure {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∫ u, f u ∂(uniformFinMeasure n) = (∑ u : Fin n, f u) / (n : ℝ) := by
  have : IsProbabilityMeasure (uniformFinMeasure n) := isProbabilityMeasure_uniformFinMeasure hn
  rw [integral_fintype (f := f) Integrable.of_finite]
  have hsing : ∀ u : Fin n, (uniformFinMeasure n).real {u} = 1 / (n : ℝ) := fun u ↦ by
    have heq : ({u} : Set (Fin n)) = {w : Fin n | w = u} := by ext; simp
    rw [heq, uniformFinMeasure_real_setOf hn]; simp [Finset.filter_eq']
  simp_rw [smul_eq_mul, hsing, one_div, inv_mul_eq_div, ← Finset.sum_div]

private lemma integral_collisionCount_pi_uniformFinMeasure {t n : ℕ} (hn : 1 ≤ n) :
    ∫ x : Fin t → Fin n, (collisionCount x : ℝ)
        ∂(Measure.pi fun _ : Fin t ↦ uniformFinMeasure n) ≤
      (t : ℝ) ^ 2 / (2 * (n : ℝ)) := by
  have : IsProbabilityMeasure (uniformFinMeasure n) := isProbabilityMeasure_uniformFinMeasure hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  set μX := Measure.pi fun _ : Fin t ↦ uniformFinMeasure n
  let Q : Finset (Fin t × Fin t) := Finset.univ.filter fun q : Fin t × Fin t ↦ q.1 < q.2
  have hcast : ∀ x : Fin t → Fin n, (collisionCount x : ℝ) =
      ∑ q ∈ Q, ({y : Fin t → Fin n | y q.1 = y q.2}).indicator (1 : (Fin t → Fin n) → ℝ) x := by
    intro x
    simp only [collisionCount_def, Q, Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hlt : q.1 < q.2 <;> by_cases heq : x q.1 = x q.2 <;> simp [hlt, heq]
  simp_rw [hcast]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  have hterm : ∀ q ∈ Q,
      (∫ x : Fin t → Fin n,
          ({y : Fin t → Fin n | y q.1 = y q.2}).indicator (1 : (Fin t → Fin n) → ℝ) x ∂μX) =
        1 / (n : ℝ) := by
    intro q hq
    have hne : q.1 ≠ q.2 := (Finset.mem_filter.mp hq).2.ne
    rw [integral_indicator_one (Set.toFinite _).measurableSet]
    have hpart : {y : Fin t → Fin n | y q.1 = y q.2} = ⋃ u ∈ (Finset.univ : Finset (Fin n)),
        Set.univ.pi (fun i : Fin t ↦ if i = q.1 ∨ i = q.2 then {u} else Set.univ) := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_true_left,
        Set.mem_univ_pi]
      refine ⟨fun h ↦ ⟨y q.1, fun i ↦ ?_⟩, fun ⟨u, hu⟩ ↦ ?_⟩
      · split_ifs with hi
        · rcases hi with rfl | rfl
          · exact Set.mem_singleton _
          · exact Set.mem_singleton_iff.mpr h.symm
        · exact Set.mem_univ _
      · have h1 := hu q.1; have h2 := hu q.2
        simp only [true_or, or_true, ↓reduceIte, Set.mem_singleton_iff] at h1 h2
        exact h1.trans h2.symm
    have hdisj : (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (fun u ↦ Set.univ.pi (fun i : Fin t ↦ if i = q.1 ∨ i = q.2 then {u} else Set.univ)) :=
      fun u₁ _ u₂ _ hu ↦ Set.disjoint_left.mpr fun y hy₁ hy₂ ↦ by
        have h1 := Set.mem_univ_pi.mp hy₁ q.1; have h2 := Set.mem_univ_pi.mp hy₂ q.1
        simp only [true_or, ↓reduceIte, Set.mem_singleton_iff] at h1 h2
        exact hu (h1.symm.trans h2)
    rw [hpart, measureReal_biUnion_finset hdisj (fun _ _ ↦ (Set.toFinite _).measurableSet)]
    have hfiber : ∀ u : Fin n,
        μX.real (Set.univ.pi (fun i : Fin t ↦ if i = q.1 ∨ i = q.2 then {u} else Set.univ)) =
          (1 / (n : ℝ)) ^ 2 := fun u ↦ by
      dsimp only [μX]; rw [measureReal_def, Measure.pi_pi]
      have hsing : (uniformFinMeasure n) {u} = ENNReal.ofReal (1 / (n : ℝ)) := by
        have h1 : ((uniformFinMeasure n) {u}).toReal = 1 / (n : ℝ) := by
          rw [← measureReal_def]
          have heq : ({u} : Set (Fin n)) = {w : Fin n | w = u} := by ext; simp
          rw [heq, uniformFinMeasure_real_setOf hn]; simp [Finset.filter_eq']
        rw [← h1, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      have hprod_eq : (∏ i : Fin t,
          (uniformFinMeasure n) (if i = q.1 ∨ i = q.2 then {u} else Set.univ)) =
          (uniformFinMeasure n) {u} * (uniformFinMeasure n) {u} := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun i : Fin t ↦ i = q.1 ∨ i = q.2)]
        have h1 : (Finset.univ.filter fun i : Fin t ↦ i = q.1 ∨ i = q.2) = {q.1, q.2} := by
          ext i; simp
        have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin t ↦ ¬ (i = q.1 ∨ i = q.2)),
            (uniformFinMeasure n) (if i = q.1 ∨ i = q.2 then {u} else Set.univ) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by
            rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp (Finset.mem_filter.mp hi).2), measure_univ]
        rw [h1, Finset.prod_pair hne, ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h), h2, mul_one]
      rw [hprod_eq, hsing, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), sq]
    rw [Finset.sum_congr rfl fun u _ ↦ hfiber u, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hQ_card : (Q.card : ℝ) ≤ (t : ℝ) ^ 2 / 2 := by
    have hdisj : Disjoint Q (Q.image fun q ↦ (q.2, q.1)) :=
      Finset.disjoint_left.mpr fun q h1 h2 ↦ by
        obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp h2
        exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp hq').2
    have hc := Finset.card_le_card (Finset.subset_univ (Q ∪ Q.image fun q ↦ (q.2, q.1)))
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _
        (fun _ _ h ↦ by injection h with h1 h2; exact Prod.ext h2 h1),
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hc
    have hcast : 2 * (Q.card : ℝ) ≤ (t : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast (by omega : 2 * Q.card ≤ t * t)
    linarith
  calc (Q.card : ℝ) * (1 / (n : ℝ)) ≤ ((t : ℝ) ^ 2 / 2) * (1 / (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hQ_card (by positivity)
    _ = (t : ℝ) ^ 2 / (2 * (n : ℝ)) := by ring

private lemma exists_good_tuple_regime1 {n t : ℕ} (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] {r₀ ε' : ℝ}
    (hn4 : 4 ≤ n) (h1r₀ : 0 < 1 - r₀) (hε'_pos : 0 < ε') (hε'_le : ε' ≤ 1 / 8)
    (hΔ : (H.maxDegree : ℝ) ≤ r₀ * (n : ℝ) - 1)
    (ht_ge_log : 8 / (ε' ^ 2 * (1 - r₀)) * Real.log (n : ℝ) ≤ (t : ℝ))
    (ht_le_small : (t : ℝ) ≤ (ε' / 4) * (n : ℝ) * (1 - r₀)) :
    ∃ x : Fin t → Fin n,
      (∀ v : Fin n,
        (t : ℝ) * (1 - r₀) * (1 - ε') ≤
          ((Finset.univ.filter fun i : Fin t ↦ x i ∉ H.closedNeighborFinset v).card : ℝ)) ∧
      (collisionCount x : ℝ) ≤ ε' * (t : ℝ) * (1 - r₀) := by
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have ht_pos_r : (0 : ℝ) < (t : ℝ) := by
    have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    linarith [show 0 < 8 / (ε' ^ 2 * (1 - r₀)) * Real.log (n : ℝ) by positivity]
  set μX := Measure.pi fun _ : Fin t ↦ uniformFinMeasure n
  have : IsProbabilityMeasure (uniformFinMeasure n) := isProbabilityMeasure_uniformFinMeasure hn1
  let Q (v : Fin n) (x : Fin t → Fin n) : ℕ :=
    (Finset.univ.filter fun i : Fin t ↦ x i ∉ H.closedNeighborFinset v).card
  have hQ_bad : ∀ v : Fin n,
      μX.real {x : Fin t → Fin n | (Q v x : ℝ) < (t : ℝ) * (1 - r₀) * (1 - ε')} ≤
        1 / (2 * (n : ℝ)) := by
    intro v
    let Xv : Fin t → (Fin t → Fin n) → ℝ := fun i x ↦
      if x i ∉ H.closedNeighborFinset v then 1 else 0
    have hindep : iIndepFun Xv μX :=
      ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin t ↦ uniformFinMeasure n)
        (X := fun _ (u : Fin n) ↦ if u ∉ H.closedNeighborFinset v then (1 : ℝ) else 0)
        (fun _ ↦ Measurable.of_discrete.aemeasurable)
    have hmeas : ∀ i ∈ (Finset.univ : Finset (Fin t)), AEMeasurable (Xv i) μX :=
      fun _ _ ↦ Measurable.of_discrete.aemeasurable
    have h01 : ∀ i ∈ (Finset.univ : Finset (Fin t)), ∀ᵐ x ∂μX, Xv i x ∈ Set.Icc (0 : ℝ) 1 :=
      fun _ _ ↦ Filter.Eventually.of_forall fun x ↦ by dsimp only [Xv]; split_ifs <;> norm_num
    have hmean_i : ∀ i : Fin t,
        μX[Xv i] = ((Finset.univ \ H.closedNeighborFinset v).card : ℝ) / (n : ℝ) := fun i ↦ by
      have hmp := measurePreserving_eval (fun _ : Fin t ↦ uniformFinMeasure n) i
      have h1 : ∫ u, (if u ∉ H.closedNeighborFinset v then (1 : ℝ) else 0)
            ∂((Measure.pi fun _ : Fin t ↦ uniformFinMeasure n).map (Function.eval i)) =
          ∫ x, Xv i x ∂μX :=
        integral_map (measurable_pi_apply i).aemeasurable
          Measurable.of_discrete.aestronglyMeasurable
      rw [hmp.map_eq] at h1; rw [← h1, integral_uniformFinMeasure hn1]
      congr 1
      have hsum : (∑ u : Fin n, if u ∉ H.closedNeighborFinset v then (1 : ℝ) else 0) +
          ((H.closedNeighborFinset v).card : ℝ) = (n : ℝ) := by
        simp only [Finset.sum_boole]
        have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun u : Fin n ↦ u ∉ H.closedNeighborFinset v)
        simp only [not_not, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ,
          Fintype.card_fin] at htot
        exact_mod_cast htot
      have hsub :=
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (H.closedNeighborFinset v))
      rw [Finset.card_univ, Fintype.card_fin] at hsub
      have hcast : ((Finset.univ \ H.closedNeighborFinset v).card : ℝ) +
          ((H.closedNeighborFinset v).card : ℝ) = (n : ℝ) := by exact_mod_cast hsub
      linarith
    let m : ℝ := ∑ i ∈ (Finset.univ : Finset (Fin t)), μX[Xv i]
    have hm_ge : (t : ℝ) * (1 - r₀) ≤ m := by
      dsimp only [m]
      simp_rw [hmean_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hcard := card_sdiff_closedNeighborFinset_ge H hΔ v
      have hdiv : 1 - r₀ ≤ ((Finset.univ \ H.closedNeighborFinset v).card : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_pos]; linarith
      exact mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg t)
    have hsum_eq :
        ∀ x : Fin t → Fin n, (∑ i ∈ (Finset.univ : Finset (Fin t)), Xv i x) = (Q v x : ℝ) := by
      intro x; simp only [Q, Xv, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : x i ∈ H.closedNeighborFinset v <;> simp [hi]
    have hsub : {x : Fin t → Fin n | (Q v x : ℝ) < (t : ℝ) * (1 - r₀) * (1 - ε')} ⊆
        {x : Fin t → Fin n | ε' * m ≤ |(∑ i ∈ (Finset.univ : Finset (Fin t)), Xv i x) - m|} := by
      intro x hx; simp only [Set.mem_ofPred_eq] at hx ⊢; rw [hsum_eq]
      have h0 : (t : ℝ) * (1 - r₀) * (1 - ε') = (1 - ε') * ((t : ℝ) * (1 - r₀)) := by ring
      have h1 : (1 - ε') * ((t : ℝ) * (1 - r₀)) ≤ (1 - ε') * m :=
        mul_le_mul_of_nonneg_left hm_ge (by linarith)
      have h2 : (Q v x : ℝ) ≤ (1 - ε') * m := by linarith
      have hm_nn : 0 ≤ m := (mul_nonneg (Nat.cast_nonneg t) h1r₀.le).trans hm_ge
      have hem_nn : 0 ≤ ε' * m := mul_nonneg hε'_pos.le hm_nn
      rw [abs_of_nonpos (by linarith)]; linarith
    have hch := measureReal_abs_sum_sub_ge_le hindep hmeas h01 hε'_pos.le (by linarith)
    have hexp_le : 2 * Real.exp (-ε' ^ 2 / 4 * m) ≤ 1 / (2 * (n : ℝ)) := by
      have hexp1 : -ε' ^ 2 / 4 * m ≤ -2 * Real.log (n : ℝ) := by
        have h1 : ε' ^ 2 / 4 * ((t : ℝ) * (1 - r₀)) ≤ ε' ^ 2 / 4 * m :=
          mul_le_mul_of_nonneg_left hm_ge (by positivity)
        have h2 : 2 * Real.log (n : ℝ) ≤ ε' ^ 2 / 4 * ((t : ℝ) * (1 - r₀)) := by
          have h3 := mul_le_mul_of_nonneg_left ht_ge_log
            (show 0 ≤ ε' ^ 2 / 4 * (1 - r₀) by positivity)
          have halg : ε' ^ 2 / 4 * (1 - r₀) * (8 / (ε' ^ 2 * (1 - r₀)) * Real.log (n : ℝ)) =
              2 * Real.log (n : ℝ) := by field_simp [hε'_pos.ne', h1r₀.ne']; ring
          linarith
        linarith
      have hexp2 : Real.exp (-2 * Real.log (n : ℝ)) = 1 / (n : ℝ) ^ 2 := by
        rw [show -2 * Real.log (n : ℝ) = Real.log ((n : ℝ) ^ (-2 : ℝ)) by rw [Real.log_rpow hn_pos],
          Real.exp_log (Real.rpow_pos_of_pos hn_pos _), Real.rpow_neg hn_pos.le]
        norm_cast; rw [one_div]
      calc 2 * Real.exp (-ε' ^ 2 / 4 * m)
          ≤ 2 * Real.exp (-2 * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp1) (by norm_num)
        _ = 2 / (n : ℝ) ^ 2 := by rw [hexp2]; ring
        _ ≤ 1 / (2 * (n : ℝ)) := by
            rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) (by positivity)]
            have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
            nlinarith
    exact ((measureReal_mono hsub (measure_ne_top _ _)).trans hch).trans hexp_le
  have hR_bad :
      μX.real {x : Fin t → Fin n | ε' * (t : ℝ) * (1 - r₀) < (collisionCount x : ℝ)} ≤ 1 / 4 := by
    have hthr_pos : 0 < ε' * (t : ℝ) * (1 - r₀) := by positivity
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μX)
      (Filter.Eventually.of_forall fun x : Fin t → Fin n ↦ Nat.cast_nonneg (collisionCount x))
      Integrable.of_finite (ε := ε' * (t : ℝ) * (1 - r₀))
    have hint_le : ∫ x : Fin t → Fin n, (collisionCount x : ℝ) ∂μX ≤
        (1 / 4) * (ε' * (t : ℝ) * (1 - r₀)) := by
      refine (integral_collisionCount_pi_uniformFinMeasure (t := t) hn1).trans ?_
      rw [div_le_iff₀ (by positivity)]; nlinarith [ht_le_small]
    have hsub : {x : Fin t → Fin n | ε' * (t : ℝ) * (1 - r₀) < (collisionCount x : ℝ)} ⊆
        {x : Fin t → Fin n | ε' * (t : ℝ) * (1 - r₀) ≤ (collisionCount x : ℝ)} :=
      fun _ hx ↦ le_of_lt (Set.mem_ofPred_eq.mp hx)
    have h1 : (ε' * (t : ℝ) * (1 - r₀)) *
        μX.real {x : Fin t → Fin n | ε' * (t : ℝ) * (1 - r₀) < (collisionCount x : ℝ)} ≤
        (1 / 4) * (ε' * (t : ℝ) * (1 - r₀)) :=
      ((mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top _ _)) hthr_pos.le).trans
        hmarkov).trans hint_le
    nlinarith
  let E_Q : Set (Fin t → Fin n) := ⋃ v ∈ (Finset.univ : Finset (Fin n)),
    {x : Fin t → Fin n | (Q v x : ℝ) < (t : ℝ) * (1 - r₀) * (1 - ε')}
  let E_R : Set (Fin t → Fin n) :=
    {x : Fin t → Fin n | ε' * (t : ℝ) * (1 - r₀) < (collisionCount x : ℝ)}
  have hEQ_le : μX.real E_Q ≤ 1 / 2 := by
    calc μX.real E_Q ≤ ∑ v : Fin n,
          μX.real {x : Fin t → Fin n | (Q v x : ℝ) < (t : ℝ) * (1 - r₀) * (1 - ε')} :=
        measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _v : Fin n, (1 / (2 * (n : ℝ))) := Finset.sum_le_sum fun v _ ↦ hQ_bad v
      _ = (n : ℝ) * (1 / (2 * (n : ℝ))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = 1 / 2 := by field_simp [hn_pos.ne']
  have hunion_lt : μX.real (E_Q ∪ E_R) < 1 :=
    (measureReal_union_le _ _).trans_lt (by linarith)
  have hne : (E_Q ∪ E_R)ᶜ.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hempty
    rw [hempty, probReal_univ] at hunion_lt; linarith
  obtain ⟨x, hx⟩ := hne
  rw [Set.mem_compl_iff, Set.mem_union, not_or] at hx
  refine ⟨x, fun v ↦ ?_, ?_⟩
  · by_contra hlt; push Not at hlt; exact hx.1 (Set.mem_biUnion (Finset.mem_univ v) hlt)
  · by_contra hgt; push Not at hgt; exact hx.2 hgt

private lemma lemma2a_regime1_cζ_props {r₀ ε : ℝ} (hr₀0 : 0 < r₀) (h1r₀ : 0 < 1 - r₀) (hε : 0 < ε) :
    let ε' : ℝ := min ε (1 / 8)
    let cζ : ℝ :=
      if ε ≤ 1 / 8 then (1 - 2 * ε) * (1 - r₀) / (1 + ε) else (1 - r₀) / (1 + 4 * ε)
    0 < cζ ∧ cζ ≤ 1 ∧ cζ⁻¹ ≤ (1 + 4 * ε) / (1 - r₀) ∧
      1 + ε ≤ (1 - 2 * ε') * (1 - r₀) / cζ := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · split_ifs with hle
    · have : 0 < 1 - 2 * ε := by linarith
      positivity
    · positivity
  · split_ifs with hle
    · rw [div_le_one (by linarith)]
      have h1 : (1 - 2 * ε) * (1 - r₀) ≤ 1 * 1 :=
        mul_le_mul (by linarith) (by linarith) h1r₀.le zero_le_one
      linarith
    · rw [div_le_one (by linarith)]; linarith
  · split_ifs with hle
    · have h12 : 0 < 1 - 2 * ε := by linarith
      rw [inv_div, div_le_div_iff₀ (mul_pos h12 h1r₀) h1r₀]
      have hquad : 1 + ε ≤ (1 + 4 * ε) * (1 - 2 * ε) := by nlinarith
      nlinarith
    · rw [inv_div]
  · split_ifs with hle
    · rw [min_eq_left hle]
      have h12 : 0 < 1 - 2 * ε := by linarith
      have h1e : 0 < 1 + ε := by linarith
      field_simp [h12.ne', h1r₀.ne', h1e.ne']; rw [div_self (by linarith)]
    · have hgt : 1 / 8 < ε := lt_of_not_ge hle
      rw [min_eq_right hgt.le, div_div_eq_mul_div, le_div_iff₀ h1r₀]; nlinarith

private lemma lemma2a_regime1_params {r₀ ε : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) (hε : 0 < ε) :
    let ε' : ℝ := min ε (1 / 8)
    let cζ : ℝ :=
      if ε ≤ 1 / 8 then (1 - 2 * ε) * (1 - r₀) / (1 + ε) else (1 - r₀) / (1 + 4 * ε)
    ∃ lam₁ : ℝ, 0 < lam₁ ∧
      ∀ (n : ℕ) (p : unitInterval),
        1 ≤ n → lam₁ / (n : ℝ) ≤ (p : ℝ) →
        (p : ℝ) ≤ 1 - Real.exp (-ε' ^ 2 * (1 - r₀) / 16) →
        let t : ℕ := ⌈uFun n p p / cζ⌉₊
        4 ≤ n ∧ 0 < uFun n p p ∧ 2 ≤ ((n : ℝ) * (p : ℝ)) ^ (ε / 2) ∧
        0 < cζ ∧ cζ⁻¹ ≤ (1 + 4 * ε) / (1 - r₀) ∧
        1 + ε ≤ (1 - 2 * ε') * (1 - r₀) / cζ ∧
        1 ≤ (n : ℝ) * (p : ℝ) ∧ (p : ℝ) ≤ 1 / 2 ∧
        8 / (ε' ^ 2 * (1 - r₀)) * Real.log (n : ℝ) ≤ (t : ℝ) ∧
        (t : ℝ) ≤ (ε' / 4) * (n : ℝ) * (1 - r₀) ∧
        (t : ℝ) + (n : ℝ) / ((n : ℝ) * (p : ℝ)) ^ (1 + ε / 2) ≤
          (1 + 6 * ε) * uFun n p p / (1 - r₀) := by
  dsimp only
  let ε' : ℝ := min ε (1 / 8)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ 1 / 8 := min_le_right _ _
  have h1r₀ : 0 < 1 - r₀ := sub_pos.mpr hr₀1
  let cζ : ℝ :=
    if ε ≤ 1 / 8 then (1 - 2 * ε) * (1 - r₀) / (1 + ε) else (1 - r₀) / (1 + 4 * ε)
  obtain ⟨hcζ_pos, hcζ_le1, hcζ_inv_le, hcζ_factor⟩ := lemma2a_regime1_cζ_props hr₀0 h1r₀ hε
  obtain ⟨N_u, hN_u⟩ := uFun_ge_of_le_one_sub_exp hε'_pos hr₀1
  obtain ⟨N_log, hN_log⟩ := exists_nat_log_le_mul (c := ε' * cζ * (1 - r₀) / 16) (by positivity)
  obtain ⟨N_rpow1, hN_rpow1⟩ := exists_nat_const_le_rpow (a := 2 / ε) (c := ε / 2)
    (by positivity) (by positivity)
  let N_all : ℕ := max 8 (max N_u (max N_log N_rpow1))
  let B_lam : ℝ := max (N_all : ℝ) (16 / (ε' * cζ * (1 - r₀)))
  let lam₁ : ℝ := max B_lam (Real.exp (2 / ε + 1))
  refine ⟨lam₁, lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _), fun n p hn1 hlp hpu ↦ ?_⟩
  have hp_up_lt_half : 1 - Real.exp (-ε' ^ 2 * (1 - r₀) / 16) ≤ 1 / 2 := by
    have hsm : ε' ^ 2 * (1 - r₀) / 16 ≤ 1 / 2 := by nlinarith
    linarith [Real.add_one_le_exp (-ε' ^ 2 * (1 - r₀) / 16)]
  have hp_le_half : (p : ℝ) ≤ 1 / 2 := hpu.trans hp_up_lt_half
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnp_ge_lam₁ : lam₁ ≤ (n : ℝ) * (p : ℝ) := by
    have h1 := (div_le_iff₀ hn_pos).mp hlp; linarith
  have hnp_pos : 0 < (n : ℝ) * (p : ℝ) :=
    lt_of_lt_of_le (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)) hnp_ge_lam₁
  have hp_pos : 0 < (p : ℝ) := pos_of_mul_pos_right hnp_pos hn_pos.le
  have hNall_le_lam₁ : (N_all : ℝ) ≤ lam₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hNall_le_n : N_all ≤ n := by
    have hlp' : lam₁ ≤ (p : ℝ) * (n : ℝ) := (div_le_iff₀ hn_pos).mp hlp
    have h2 : lam₁ ≤ (n : ℝ) := hlp'.trans (mul_le_of_le_one_left hn_pos.le (unitInterval.le_one p))
    exact_mod_cast hNall_le_lam₁.trans h2
  have h8_le_Nall : 8 ≤ N_all := le_max_left _ _
  have hn4 : 4 ≤ n := by omega
  have h6_le_p : 6 / (n : ℝ) ≤ (p : ℝ) := by
    have h6 : (6 : ℝ) ≤ (N_all : ℝ) := by exact_mod_cast (by omega : 6 ≤ N_all)
    exact (div_le_div_of_nonneg_right (h6.trans hNall_le_lam₁) hn_pos.le).trans hlp
  have hlog_np_ge : 2 / ε + 1 ≤ Real.log ((n : ℝ) * (p : ℝ)) := by
    rw [← Real.log_exp (2 / ε + 1)]
    exact Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hnp_ge_lam₁)
  have hnp_ge_1 : 1 ≤ (n : ℝ) * (p : ℝ) :=
    (Real.one_le_exp (by positivity : 0 ≤ 2 / ε + 1)).trans ((le_max_right _ _).trans hnp_ge_lam₁)
  have h1p_pos : 0 < 1 - (p : ℝ) := by linarith
  have habs_log1p : |Real.log (1 - (p : ℝ))| = -Real.log (1 - (p : ℝ)) :=
    abs_of_neg (Real.log_neg h1p_pos (by linarith))
  have hlog1p_le : |Real.log (1 - (p : ℝ))| ≤ 2 * (p : ℝ) := by
    rw [habs_log1p]; exact neg_log_one_sub_le_two_mul hp_pos.le hp_le_half
  have hlog1p_ge : (p : ℝ) ≤ |Real.log (1 - (p : ℝ))| := by
    rw [habs_log1p]; exact le_neg_log_one_sub (by linarith)
  have hu_ge_log : 2 / ε + 1 ≤ uFun n p p := by
    rw [uFun_def]
    exact (by rw [div_one]; exact hlog_np_ge : 2 / ε + 1 ≤ Real.log ((n : ℝ) * (p : ℝ)) / 1).trans
      (div_le_div_of_nonneg_left (Real.log_nonneg hnp_ge_1)
        (lt_of_lt_of_le hp_pos hlog1p_ge) (by linarith))
  have hu_pos : 0 < uFun n p p := by linarith [show (0 : ℝ) < 2 / ε + 1 by positivity]
  let t : ℕ := ⌈uFun n p p / cζ⌉₊
  have ht_ge_u : uFun n p p / cζ ≤ (t : ℝ) := Nat.le_ceil _
  have ht_lt_u : (t : ℝ) < uFun n p p / cζ + 1 := Nat.ceil_lt_add_one (by positivity)
  have ht_ge_log : 8 / (ε' ^ 2 * (1 - r₀)) * Real.log (n : ℝ) ≤ (t : ℝ) := by
    have h1 := hN_u n p ((le_max_left _ _).trans ((le_max_right _ _).trans hNall_le_n)) h6_le_p hpu
    have h2 : uFun n p p ≤ uFun n p p / cζ :=
      (by rw [div_one] : uFun n p p ≤ uFun n p p / 1).trans
        (div_le_div_of_nonneg_left hu_pos.le hcζ_pos hcζ_le1)
    linarith
  let m_np : ℕ := ⌊(n : ℝ) * (p : ℝ)⌋₊
  have hm_ge1 : 1 ≤ m_np := Nat.le_floor (by exact_mod_cast hnp_ge_1)
  have hm_pos : (0 : ℝ) < (m_np : ℝ) := by exact_mod_cast (by omega : 1 ≤ m_np)
  have hm_le_np : (m_np : ℝ) ≤ (n : ℝ) * (p : ℝ) := Nat.floor_le hnp_pos.le
  have ht_le_small : (t : ℝ) ≤ (ε' / 4) * (n : ℝ) * (1 - r₀) := by
    have hm_ge_Nlog : N_log ≤ m_np := Nat.le_floor
      ((Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))).trans (hNall_le_lam₁.trans hnp_ge_lam₁))
    have hnp_le_2m : (n : ℝ) * (p : ℝ) ≤ 2 * (m_np : ℝ) := by
      have hlt : (n : ℝ) * (p : ℝ) < (m_np : ℝ) + 1 := Nat.lt_floor_add_one _
      have h1m : (1 : ℝ) ≤ (m_np : ℝ) := by exact_mod_cast hm_ge1
      linarith
    have h16 : 1 ≤ (ε' * cζ * (1 - r₀) / 16) * ((n : ℝ) * (p : ℝ)) := by
      have hdiv := (div_le_iff₀ (show 0 < ε' * cζ * (1 - r₀) by positivity)).mp
        (((le_max_right _ _).trans (le_max_left _ _)).trans hnp_ge_lam₁)
      linarith
    have hlog_np_bound : Real.log ((n : ℝ) * (p : ℝ)) ≤
        (ε' * cζ * (1 - r₀) / 8) * ((n : ℝ) * (p : ℝ)) := by
      calc Real.log ((n : ℝ) * (p : ℝ))
          ≤ Real.log (2 * (m_np : ℝ)) := Real.log_le_log hnp_pos hnp_le_2m
        _ = Real.log 2 + Real.log (m_np : ℝ) := Real.log_mul (by norm_num) hm_pos.ne'
        _ ≤ 1 + (ε' * cζ * (1 - r₀) / 16) * (m_np : ℝ) := by
              linarith [log_two_lt_three_fourths, hN_log m_np hm_ge_Nlog]
        _ ≤ (ε' * cζ * (1 - r₀) / 16) * ((n : ℝ) * (p : ℝ)) +
              (ε' * cζ * (1 - r₀) / 16) * ((n : ℝ) * (p : ℝ)) :=
              add_le_add h16 (mul_le_mul_of_nonneg_left hm_le_np (by positivity))
        _ = (ε' * cζ * (1 - r₀) / 8) * ((n : ℝ) * (p : ℝ)) := by ring
    have h1 : uFun n p p / cζ ≤ (ε' / 8) * (n : ℝ) * (1 - r₀) := by
      rw [uFun_def, div_div, div_le_iff₀ (mul_pos (lt_of_lt_of_le hp_pos hlog1p_ge) hcζ_pos)]
      calc Real.log ((n : ℝ) * (p : ℝ))
          ≤ (ε' * cζ * (1 - r₀) / 8) * ((n : ℝ) * (p : ℝ)) := hlog_np_bound
        _ ≤ (ε' * cζ * (1 - r₀) / 8) * ((n : ℝ) * |Real.log (1 - (p : ℝ))|) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hlog1p_ge hn_pos.le) (by positivity)
        _ = (ε' / 8) * (n : ℝ) * (1 - r₀) * (|Real.log (1 - (p : ℝ))| * cζ) := by ring
    have h1_small : (1 : ℝ) ≤ (ε' / 8) * (n : ℝ) * (1 - r₀) := by
      have hcp : cζ * (p : ℝ) ≤ 1 := by
        calc cζ * (p : ℝ) ≤ 1 * (1 / 2) := mul_le_mul hcζ_le1 hp_le_half hp_pos.le zero_le_one
          _ ≤ 1 := by norm_num
      have h16_eq : (ε' * cζ * (1 - r₀) / 16) * ((n : ℝ) * (p : ℝ)) =
          ((ε' / 8) * (n : ℝ) * (1 - r₀)) * (cζ * (p : ℝ)) * (1 / 2) := by ring
      have hle := mul_le_mul_of_nonneg_left hcp
        (show 0 ≤ (ε' / 8) * (n : ℝ) * (1 - r₀) by positivity)
      linarith
    linarith
  have hnp_eps1 : 2 / ε ≤ ((n : ℝ) * (p : ℝ)) ^ (ε / 2) := by
    have hm_ge_Nrpow : N_rpow1 ≤ m_np := Nat.le_floor
      ((Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans
        (le_max_right _ _)))).trans (hNall_le_lam₁.trans hnp_ge_lam₁))
    exact (hN_rpow1 m_np hm_ge_Nrpow).trans
      (Real.rpow_le_rpow hm_pos.le hm_le_np (by positivity))
  have hnp_eps_two : 2 ≤ ((n : ℝ) * (p : ℝ)) ^ (ε / 2) := by
    have h1 : (Real.exp (2 / ε + 1)) ^ (ε / 2) ≤ ((n : ℝ) * (p : ℝ)) ^ (ε / 2) :=
      Real.rpow_le_rpow (Real.exp_pos _).le ((le_max_right _ _).trans hnp_ge_lam₁) (by positivity)
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp] at h1
    have h2 : (1 : ℝ) ≤ (2 / ε + 1) * (ε / 2) := by
      have halg : (2 / ε + 1) * (ε / 2) = 1 + ε / 2 := by field_simp [hε.ne']
      linarith
    linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_le_exp.mpr h2]
  have hthresh_le : (n : ℝ) / ((n : ℝ) * (p : ℝ)) ^ (1 + ε / 2) ≤ ε * uFun n p p := by
    have hsplit : ((n : ℝ) * (p : ℝ)) ^ (1 + ε / 2) =
        ((n : ℝ) * (p : ℝ)) * ((n : ℝ) * (p : ℝ)) ^ (ε / 2) := by
      rw [Real.rpow_add hnp_pos, Real.rpow_one]
    have h1 : (n : ℝ) / ((n : ℝ) * (p : ℝ)) ^ (1 + ε / 2) ≤
        Real.log ((n : ℝ) * (p : ℝ)) / ((p : ℝ) * ((n : ℝ) * (p : ℝ)) ^ (ε / 2)) := by
      rw [hsplit]
      have halg : (n : ℝ) / (((n : ℝ) * (p : ℝ)) * ((n : ℝ) * (p : ℝ)) ^ (ε / 2)) =
          1 / ((p : ℝ) * ((n : ℝ) * (p : ℝ)) ^ (ε / 2)) := by field_simp [hn_pos.ne', hp_pos.ne']
      rw [halg]
      exact div_le_div_of_nonneg_right
        (by linarith [hlog_np_ge, show (0 : ℝ) < 2 / ε by positivity]) (by positivity)
    have h3 : 2 * (p : ℝ) ≤ ε * ((p : ℝ) * ((n : ℝ) * (p : ℝ)) ^ (ε / 2)) := by
      have hmul : 2 ≤ ε * ((n : ℝ) * (p : ℝ)) ^ (ε / 2) := by
        have := (div_le_iff₀ hε).mp hnp_eps1; rwa [mul_comm] at this
      calc 2 * (p : ℝ) = (p : ℝ) * 2 := by ring
        _ ≤ (p : ℝ) * (ε * ((n : ℝ) * (p : ℝ)) ^ (ε / 2)) :=
            mul_le_mul_of_nonneg_left hmul hp_pos.le
        _ = ε * ((p : ℝ) * ((n : ℝ) * (p : ℝ)) ^ (ε / 2)) := by ring
    calc (n : ℝ) / ((n : ℝ) * (p : ℝ)) ^ (1 + ε / 2)
        ≤ Real.log ((n : ℝ) * (p : ℝ)) / ((p : ℝ) * ((n : ℝ) * (p : ℝ)) ^ (ε / 2)) := h1
      _ = ε * Real.log ((n : ℝ) * (p : ℝ)) /
            (ε * ((p : ℝ) * ((n : ℝ) * (p : ℝ)) ^ (ε / 2))) := by field_simp [hε.ne']
      _ ≤ ε * Real.log ((n : ℝ) * (p : ℝ)) / (2 * (p : ℝ)) :=
            div_le_div_of_nonneg_left (mul_nonneg hε.le (Real.log_nonneg hnp_ge_1))
              (by positivity) h3
      _ ≤ ε * Real.log ((n : ℝ) * (p : ℝ)) / |Real.log (1 - (p : ℝ))| :=
            div_le_div_of_nonneg_left (mul_nonneg hε.le (Real.log_nonneg hnp_ge_1))
              (lt_of_lt_of_le hp_pos hlog1p_ge) hlog1p_le
      _ = ε * uFun n p p := by rw [uFun_def]; ring
  have h1_le_eps : (1 : ℝ) ≤ ε * uFun n p p / (1 - r₀) := by
    have h1 : 1 ≤ ε * uFun n p p := by
      have := mul_le_mul_of_nonneg_left hu_ge_log hε.le
      have halg : ε * (2 / ε + 1) = 2 + ε := by field_simp [hε.ne']
      linarith
    exact (by rw [div_one]; exact h1 : (1 : ℝ) ≤ (ε * uFun n p p) / 1).trans
      (div_le_div_of_nonneg_left (by positivity) h1r₀ (by linarith))
  have hε_le_div : ε * uFun n p p ≤ ε * uFun n p p / (1 - r₀) :=
    (by rw [div_one] : ε * uFun n p p ≤ (ε * uFun n p p) / 1).trans
      (div_le_div_of_nonneg_left (by positivity) h1r₀ (by linarith))
  have hbudget : (t : ℝ) + (n : ℝ) / ((n : ℝ) * (p : ℝ)) ^ (1 + ε / 2) ≤
      (1 + 6 * ε) * uFun n p p / (1 - r₀) := by
    calc (t : ℝ) + (n : ℝ) / ((n : ℝ) * (p : ℝ)) ^ (1 + ε / 2)
        ≤ (uFun n p p / cζ + 1) + ε * uFun n p p := add_le_add ht_lt_u.le hthresh_le
      _ = cζ⁻¹ * uFun n p p + 1 + ε * uFun n p p := by ring
      _ ≤ ((1 + 4 * ε) / (1 - r₀)) * uFun n p p + ε * uFun n p p / (1 - r₀) +
            ε * uFun n p p / (1 - r₀) := by gcongr
      _ = (1 + 6 * ε) * uFun n p p / (1 - r₀) := by ring
  exact ⟨hn4, hu_pos, hnp_eps_two, hcζ_pos, hcζ_inv_le, hcζ_factor, hnp_ge_1, hp_le_half,
    ht_ge_log, ht_le_small, hbudget⟩

private lemma lemma2a_regime1_moment_bounds {n t : ℕ} (p : unitInterval)
    (H : SimpleGraph (Fin n)) {r₀ ε ε' cζ : ℝ}
    (hn1 : 1 ≤ n) (hr₀0 : 0 < r₀)
    (hε : 0 < ε) (hε'_pos : 0 < ε') (hε'_le : ε' ≤ 1 / 8)
    (hu_pos : 0 < uFun n p p) (hnp_eps_two : 2 ≤ ((n : ℝ) * (p : ℝ)) ^ (ε / 2))
    (hcζ_pos : 0 < cζ) (hcζ_inv_le : cζ⁻¹ ≤ (1 + 4 * ε) / (1 - r₀))
    (hcζ_factor : 1 + ε ≤ (1 - 2 * ε') * (1 - r₀) / cζ)
    (hnp_ge_1 : 1 ≤ (n : ℝ) * (p : ℝ)) (hp_le_half : (p : ℝ) ≤ 1 / 2)
    (ht_ge_u : uFun n p p / cζ ≤ (t : ℝ)) (ht_lt_u : (t : ℝ) < uFun n p p / cζ + 1)
    (ht_le_small : (t : ℝ) ≤ (ε' / 4) * (n : ℝ) * (1 - r₀))
    (D : Finset (Fin n)) (hD_card_le : (D.card : ℝ) ≤ (t : ℝ))
    (hD_nb_raw : ∀ v : Fin n,
      (t : ℝ) * (1 - 2 * ε') * (1 - r₀) ≤ ((D \ H.closedNeighborFinset v).card : ℝ)) :
    let U_rem := Finset.univ \ D
    let M_L := ∑ v ∈ U_rem, (edgeProdMeasure n p)[notDomInd H D v]
    let thresh := (n : ℝ) / ((n : ℝ) * (p : ℝ)) ^ (1 + ε / 2)
    (1 / 4) * (n : ℝ) / ((n : ℝ) * (p : ℝ)) ^ ((1 + 4 * ε) / (1 - r₀)) ≤ M_L ∧
    M_L ≤ thresh * (1 / ((n : ℝ) * (p : ℝ)) ^ (ε / 2)) ∧
    (4 / 3) * M_L ≤ thresh := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnp_pos : 0 < (n : ℝ) * (p : ℝ) := lt_of_lt_of_le zero_lt_one hnp_ge_1
  have hp_pos : 0 < (p : ℝ) := pos_of_mul_pos_right hnp_pos hn_pos.le
  have h1p_pos : 0 < 1 - (p : ℝ) := by linarith
  have ht_pos_r : 0 < (t : ℝ) := lt_of_lt_of_le (div_pos hu_pos hcζ_pos) ht_ge_u
  have hD_nb : ∀ v : Fin n, (1 + ε) * uFun n p p ≤ ((D \ H.closedNeighborFinset v).card : ℝ) := by
    intro v
    have h1 : (1 + ε) * cζ ≤ (1 - 2 * ε') * (1 - r₀) := (le_div_iff₀ hcζ_pos).mp hcζ_factor
    calc (1 + ε) * uFun n p p ≤ (1 + ε) * ((t : ℝ) * cζ) :=
          mul_le_mul_of_nonneg_left ((div_le_iff₀ hcζ_pos).mp ht_ge_u) (by positivity)
      _ = ((1 + ε) * cζ) * (t : ℝ) := by ring
      _ ≤ ((1 - 2 * ε') * (1 - r₀)) * (t : ℝ) := mul_le_mul_of_nonneg_right h1 ht_pos_r.le
      _ = (t : ℝ) * (1 - 2 * ε') * (1 - r₀) := by ring
      _ ≤ ((D \ H.closedNeighborFinset v).card : ℝ) := hD_nb_raw v
  have hU_card : (n : ℝ) / 2 ≤ ((Finset.univ \ D).card : ℝ) := by
    have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ D)
    rw [Finset.card_univ, Fintype.card_fin] at hsub
    have hcast : ((Finset.univ \ D).card : ℝ) + (D.card : ℝ) = (n : ℝ) := by exact_mod_cast hsub
    have ht_half : (t : ℝ) ≤ (n : ℝ) / 2 := by
      have hcoef : (ε' / 4) * (1 - r₀) ≤ 1 / 2 := by nlinarith
      calc (t : ℝ) ≤ ((ε' / 4) * (1 - r₀)) * (n : ℝ) := by linarith
        _ ≤ (1 / 2) * (n : ℝ) := mul_le_mul_of_nonneg_right hcoef hn_pos.le
        _ = (n : ℝ) / 2 := by ring
    linarith
  have hmean_v : ∀ v ∈ Finset.univ \ D,
      (1 / 2) * ((n : ℝ) * (p : ℝ)) ^ (-((1 + 4 * ε) / (1 - r₀))) ≤
        (edgeProdMeasure n p)[notDomInd H D v] ∧
        (edgeProdMeasure n p)[notDomInd H D v] ≤ ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε)) := by
    intro v hv
    rw [integral_notDomInd p H D hv]
    have hcard_hi : ((D \ H.closedNeighborFinset v).card : ℝ) ≤ (t : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset)).trans hD_card_le
    refine ⟨?_, ?_⟩
    · have ht_le_exp : (t : ℝ) ≤ 1 + cζ⁻¹ * uFun n p p := by
        have h1 : cζ⁻¹ * uFun n p p = uFun n p p / cζ := by rw [div_eq_mul_inv, mul_comm]
        linarith
      calc (1 / 2) * ((n : ℝ) * (p : ℝ)) ^ (-((1 + 4 * ε) / (1 - r₀)))
          ≤ (1 - (p : ℝ)) * ((n : ℝ) * (p : ℝ)) ^ (-cζ⁻¹) := mul_le_mul (by linarith)
              (Real.rpow_le_rpow_of_exponent_le hnp_ge_1 (neg_le_neg hcζ_inv_le))
              (by positivity) (by linarith)
        _ = (1 - (p : ℝ)) ^ (1 : ℝ) * (1 - (p : ℝ)) ^ (cζ⁻¹ * uFun n p p) := by
              rw [Real.rpow_one,
                one_sub_rpow_mul_uFun (inv_pos.mpr hcζ_pos) hnp_ge_1 hp_pos (by linarith)]
        _ = (1 - (p : ℝ)) ^ (1 + cζ⁻¹ * uFun n p p) := by rw [← Real.rpow_add h1p_pos]
        _ ≤ (1 - (p : ℝ)) ^ (t : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge h1p_pos (by linarith) ht_le_exp
        _ ≤ (1 - (p : ℝ)) ^ ((D \ H.closedNeighborFinset v).card : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge h1p_pos (by linarith) hcard_hi
        _ = (1 - (p : ℝ)) ^ (D \ H.closedNeighborFinset v).card := Real.rpow_natCast _ _
    · calc (1 - (p : ℝ)) ^ (D \ H.closedNeighborFinset v).card
          = (1 - (p : ℝ)) ^ ((D \ H.closedNeighborFinset v).card : ℝ) :=
              (Real.rpow_natCast _ _).symm
        _ ≤ (1 - (p : ℝ)) ^ ((1 + ε) * uFun n p p) :=
              Real.rpow_le_rpow_of_exponent_ge h1p_pos (by linarith) (hD_nb v)
        _ = ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε)) :=
              one_sub_rpow_mul_uFun (by positivity) hnp_ge_1 hp_pos (by linarith)
  have hML_lo : (1 / 4) * (n : ℝ) / ((n : ℝ) * (p : ℝ)) ^ ((1 + 4 * ε) / (1 - r₀)) ≤
      ∑ v ∈ Finset.univ \ D, (edgeProdMeasure n p)[notDomInd H D v] := by
    calc (1 / 4) * (n : ℝ) / ((n : ℝ) * (p : ℝ)) ^ ((1 + 4 * ε) / (1 - r₀))
        = ((n : ℝ) / 2) * ((1 / 2) * ((n : ℝ) * (p : ℝ)) ^ (-((1 + 4 * ε) / (1 - r₀)))) := by
            rw [Real.rpow_neg hnp_pos.le]; ring
      _ ≤ ((Finset.univ \ D).card : ℝ) *
            ((1 / 2) * ((n : ℝ) * (p : ℝ)) ^ (-((1 + 4 * ε) / (1 - r₀)))) :=
            mul_le_mul_of_nonneg_right hU_card (by positivity)
      _ = ∑ _v ∈ Finset.univ \ D,
            ((1 / 2) * ((n : ℝ) * (p : ℝ)) ^ (-((1 + 4 * ε) / (1 - r₀)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Finset.univ \ D, (edgeProdMeasure n p)[notDomInd H D v] :=
            Finset.sum_le_sum fun v hv ↦ (hmean_v v hv).1
  have hML_hi : ∑ v ∈ Finset.univ \ D, (edgeProdMeasure n p)[notDomInd H D v] ≤
      (n : ℝ) * ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε)) := by
    calc ∑ v ∈ Finset.univ \ D, (edgeProdMeasure n p)[notDomInd H D v]
        ≤ ∑ _v ∈ Finset.univ \ D, ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε)) :=
          Finset.sum_le_sum fun v hv ↦ (hmean_v v hv).2
      _ = ((Finset.univ \ D).card : ℝ) * ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε)) := mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans_eq (by simp))
          (by positivity)
  have h2_rpow : ((n : ℝ) * (p : ℝ)) ^ (ε / 2) * ((n : ℝ) * (p : ℝ)) ^ (ε / 2) =
      ((n : ℝ) * (p : ℝ)) ^ ε := by rw [← Real.rpow_add hnp_pos]; congr 1; ring
  have hML_prod : ∑ v ∈ Finset.univ \ D, (edgeProdMeasure n p)[notDomInd H D v] ≤
      ((n : ℝ) / ((n : ℝ) * (p : ℝ)) ^ (1 + ε / 2)) * (1 / ((n : ℝ) * (p : ℝ)) ^ (ε / 2)) := by
    refine hML_hi.trans ?_
    rw [Real.rpow_neg hnp_pos.le, Real.rpow_add hnp_pos, Real.rpow_add hnp_pos, Real.rpow_one,
      ← h2_rpow]
    field_simp [hnp_pos.ne']; exact le_rfl
  have hML_four_thirds : (4 / 3) * ∑ v ∈ Finset.univ \ D, (edgeProdMeasure n p)[notDomInd H D v] ≤
      (n : ℝ) / ((n : ℝ) * (p : ℝ)) ^ (1 + ε / 2) := by
    refine (mul_le_mul_of_nonneg_left hML_hi (by norm_num)).trans ?_
    rw [Real.rpow_neg hnp_pos.le, Real.rpow_add hnp_pos, Real.rpow_add hnp_pos, Real.rpow_one,
      ← h2_rpow, ← div_eq_mul_inv, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hbase_nn : 0 ≤ (n : ℝ) * ((n : ℝ) * (p : ℝ)) * ((n : ℝ) * (p : ℝ)) ^ (ε / 2) := by
      positivity
    nlinarith [hnp_eps_two]
  exact ⟨hML_lo, hML_prod, hML_four_thirds⟩

private lemma lemma2a_regime1_tuple_data {r₀ ε : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) (hε : 0 < ε) :
    ∃ lam₁ : ℝ, 0 < lam₁ ∧
      ∀ (n : ℕ) (p : unitInterval) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        1 ≤ n → (H.maxDegree : ℝ) ≤ r₀ * (n : ℝ) - 1 →
        lam₁ / (n : ℝ) ≤ (p : ℝ) →
        (p : ℝ) ≤ 1 - Real.exp (-(min ε (1 / 8)) ^ 2 * (1 - r₀) / 16) →
        2 ≤ ((n : ℝ) * (p : ℝ)) ^ (ε / 2) ∧
        ∃ D : Finset (Fin n),
          let U_rem := Finset.univ \ D
          let M_L := ∑ v ∈ U_rem, (edgeProdMeasure n p)[notDomInd H D v]
          let thresh := (n : ℝ) / ((n : ℝ) * (p : ℝ)) ^ (1 + ε / 2)
          (D.card : ℝ) + thresh ≤ (1 + 6 * ε) * uFun n p p / (1 - r₀) ∧
          (1 / 4) * (n : ℝ) / ((n : ℝ) * (p : ℝ)) ^ ((1 + 4 * ε) / (1 - r₀)) ≤ M_L ∧
          M_L ≤ thresh * (1 / ((n : ℝ) * (p : ℝ)) ^ (ε / 2)) ∧
          (4 / 3) * M_L ≤ thresh := by
  let ε' : ℝ := min ε (1 / 8)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ 1 / 8 := min_le_right _ _
  have h1r₀ : 0 < 1 - r₀ := sub_pos.mpr hr₀1
  let cζ : ℝ :=
    if ε ≤ 1 / 8 then (1 - 2 * ε) * (1 - r₀) / (1 + ε) else (1 - r₀) / (1 + 4 * ε)
  obtain ⟨lam₁, hlam₁, hparams⟩ := lemma2a_regime1_params hr₀0 hr₀1 hε
  refine ⟨lam₁, hlam₁, fun n p H _ hn1 hΔ hlp hpu ↦ ?_⟩
  obtain ⟨hn4, hu_pos, hnp_eps_two, hcζ_pos, hcζ_inv_le, hcζ_factor, hnp_ge_1, hp_le_half,
    ht_ge_log, ht_le_small, hbudget_t⟩ := hparams n p hn1 hlp hpu
  change 0 < cζ at hcζ_pos
  change cζ⁻¹ ≤ (1 + 4 * ε) / (1 - r₀) at hcζ_inv_le
  change 1 + ε ≤ (1 - 2 * ε') * (1 - r₀) / cζ at hcζ_factor
  let t : ℕ := ⌈uFun n p p / cζ⌉₊
  change 8 / (ε' ^ 2 * (1 - r₀)) * Real.log (n : ℝ) ≤ (t : ℝ) at ht_ge_log
  change (t : ℝ) ≤ (ε' / 4) * (n : ℝ) * (1 - r₀) at ht_le_small
  change (t : ℝ) + (n : ℝ) / ((n : ℝ) * (p : ℝ)) ^ (1 + ε / 2) ≤
    (1 + 6 * ε) * uFun n p p / (1 - r₀) at hbudget_t
  have ht_ge_u : uFun n p p / cζ ≤ (t : ℝ) := Nat.le_ceil _
  have ht_lt_u : (t : ℝ) < uFun n p p / cζ + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hu_pos.le hcζ_pos.le)
  obtain ⟨x, hxQ, hxR⟩ :=
    exists_good_tuple_regime1 H hn4 h1r₀ hε'_pos hε'_le hΔ ht_ge_log ht_le_small
  let D : Finset (Fin n) := Finset.univ.image x
  have hD_card_le : (D.card : ℝ) ≤ (t : ℝ) := by
    exact_mod_cast (Finset.card_image_le (f := x) (s := Finset.univ)).trans_eq (by simp)
  have hD_nb_raw : ∀ v : Fin n,
      (t : ℝ) * (1 - 2 * ε') * (1 - r₀) ≤ ((D \ H.closedNeighborFinset v).card : ℝ) := by
    intro v
    have hfilt := card_filter_le_card_image_add_collisionCount x
      (Finset.univ \ H.closedNeighborFinset v)
    have hinter_eq : Finset.univ.image x ∩ (Finset.univ \ H.closedNeighborFinset v) =
        D \ H.closedNeighborFinset v := by ext u; simp [D]
    have hQ_eq :
        (Finset.univ.filter fun i : Fin t ↦ x i ∈ Finset.univ \ H.closedNeighborFinset v).card =
          (Finset.univ.filter fun i : Fin t ↦ x i ∉ H.closedNeighborFinset v).card := by
      congr 1; ext i; simp
    rw [hinter_eq, hQ_eq] at hfilt
    have hcast :
        ((Finset.univ.filter fun i : Fin t ↦ x i ∉ H.closedNeighborFinset v).card : ℝ) ≤
          ((D \ H.closedNeighborFinset v).card : ℝ) + (collisionCount x : ℝ) := by
      exact_mod_cast hfilt
    have hQv := hxQ v; linarith
  obtain ⟨hML_lo, hML_prod, hML_43⟩ := lemma2a_regime1_moment_bounds p H hn1 hr₀0 hε hε'_pos
    hε'_le hu_pos hnp_eps_two hcζ_pos hcζ_inv_le hcζ_factor hnp_ge_1 hp_le_half ht_ge_u ht_lt_u
    ht_le_small D hD_card_le hD_nb_raw
  exact ⟨hnp_eps_two, D, by linarith, hML_lo, hML_prod, hML_43⟩

private lemma lemma2a_regime1_bound {r₀ ε : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) (hε : 0 < ε) :
    ∃ lam₁ lam₂ : ℝ, 0 < lam₁ ∧ 0 < lam₂ ∧
      ∀ (n : ℕ) (p : unitInterval) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        1 ≤ n → (H.maxDegree : ℝ) ≤ r₀ * (n : ℝ) - 1 →
        lam₁ / (n : ℝ) ≤ (p : ℝ) →
        (p : ℝ) ≤ 1 - Real.exp (-(min ε (1 / 8)) ^ 2 * (1 - r₀) / 16) →
        1 - min
            (Real.exp (-lam₂ * (n : ℝ) /
              (4 * ((n : ℝ) * (p : ℝ)) ^ ((1 + 4 * ε) / (1 - r₀)))))
            (1 / ((n : ℝ) * (p : ℝ)) ^ (ε / 2)) ≤
          (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
            ((G \ H).dominationNumber : ℝ) ≤ (1 + 6 * ε) * uFun n p p / (1 - r₀)} := by
  obtain ⟨lam₁, hlam₁, hsetup⟩ := lemma2a_regime1_tuple_data hr₀0 hr₀1 hε
  refine ⟨lam₁, 1 / 2000, hlam₁, by norm_num, fun n p H _ hn1 hΔ hlp hpu ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hnp_pos : 0 < (n : ℝ) * (p : ℝ) :=
    lt_of_lt_of_le hlam₁ (by have := (div_le_iff₀ hn_pos).mp hlp; linarith)
  obtain ⟨hnp_eps_two, D, hbudget, hML_lo, hML_prod, hML_43⟩ := hsetup n p H hn1 hΔ hlp hpu
  set μE := edgeProdMeasure n p
  let U_rem := Finset.univ \ D
  let M_L := ∑ v ∈ U_rem, μE[notDomInd H D v]
  let L_tot : ({e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool) → ℝ :=
    fun ω ↦ ∑ v ∈ U_rem, notDomInd H D v ω
  let thresh := (n : ℝ) / ((n : ℝ) * (p : ℝ)) ^ (1 + ε / 2)
  have hbad_sub : {ω | thresh ≤ L_tot ω}ᶜ ⊆
      {ω | (D.card : ℝ) + ∑ v ∈ U_rem, notDomInd H D v ω ≤
        (1 + 6 * ε) * uFun n p p / (1 - r₀)} := by
    intro ω hω; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    change (D.card : ℝ) + L_tot ω ≤ _; linarith
  have hmarkov_bound : μE.real {ω | thresh ≤ L_tot ω} ≤ 1 / ((n : ℝ) * (p : ℝ)) ^ (ε / 2) := by
    have hmk := mul_meas_ge_le_integral_of_nonneg (μ := μE) (f := L_tot)
      (Filter.Eventually.of_forall fun ω ↦ Finset.sum_nonneg fun v _ ↦
        (notDomInd_mem_Icc H D v ω).1)
      Integrable.of_finite (ε := thresh)
    rw [integral_finsetSum U_rem fun _ _ ↦ Integrable.of_finite] at hmk
    exact le_of_mul_le_mul_left (hmk.trans hML_prod) (by positivity)
  let X : ℝ := (n : ℝ) / (4 * ((n : ℝ) * (p : ℝ)) ^ ((1 + 4 * ε) / (1 - r₀)))
  have hchernoff_bound : μE.real {ω | thresh ≤ L_tot ω} ≤ Real.exp (-(1 / 2000 : ℝ) * X) := by
    by_cases hX1000 : 1000 ≤ X
    · have hsub_ch : {ω | thresh ≤ L_tot ω} ⊆ {ω | (1 / 3) * M_L ≤ |L_tot ω - M_L|} := by
        intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
        have hML_nn : 0 ≤ M_L :=
          Finset.sum_nonneg fun v _ ↦ integral_nonneg fun ω' ↦ (notDomInd_mem_Icc H D v ω').1
        rw [abs_of_nonneg (by linarith)]; linarith
      have hch := measureReal_abs_sum_sub_ge_le (s := U_rem) (iIndepFun_notDomInd p H D)
        (fun _ _ ↦ Measurable.of_discrete.aemeasurable)
        (fun v _ ↦ Filter.Eventually.of_forall fun ω ↦ notDomInd_mem_Icc H D v ω)
        (η := 1 / 3) (by norm_num) (by norm_num)
      have hexp_le : 2 * Real.exp (-(1 / 3 : ℝ) ^ 2 / 4 * M_L) ≤
          Real.exp (-(1 / 2000 : ℝ) * X) := by
        have hlog2 : Real.log 2 ≤ 1 := by linarith [log_two_lt_three_fourths]
        have h1 : X ≤ M_L := by convert hML_lo using 1; dsimp only [X]; ring
        calc 2 * Real.exp (-(1 / 3 : ℝ) ^ 2 / 4 * M_L)
            = Real.exp (-(1 / 3 : ℝ) ^ 2 / 4 * M_L + Real.log 2) := by
                rw [Real.exp_add, Real.exp_log (by norm_num), mul_comm]
          _ ≤ Real.exp (-(1 / 2000 : ℝ) * X) := Real.exp_le_exp.mpr (by linarith)
      exact ((measureReal_mono hsub_ch (measure_ne_top _ _)).trans hch).trans hexp_le
    · push Not at hX1000
      have hhalf1 : μE.real {ω | thresh ≤ L_tot ω} ≤ 1 / 2 :=
        hmarkov_bound.trans (one_div_le_one_div_of_le (by norm_num) hnp_eps_two)
      have hhalf2 : 1 / 2 ≤ Real.exp (-(1 / 2000 : ℝ) * X) :=
        (by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)] : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2)).trans
          (Real.exp_le_exp.mpr (by linarith))
      linarith
  have hbad_le_min : μE.real {ω | thresh ≤ L_tot ω} ≤
      min (Real.exp (-(1 / 2000 : ℝ) * (n : ℝ) /
        (4 * ((n : ℝ) * (p : ℝ)) ^ ((1 + 4 * ε) / (1 - r₀)))))
        (1 / ((n : ℝ) * (p : ℝ)) ^ (ε / 2)) := by
    refine le_min ?_ hmarkov_bound
    convert hchernoff_bound using 2; dsimp only [X]; ring
  have hgood_ge :
      1 - min (Real.exp (-(1 / 2000 : ℝ) * (n : ℝ) /
          (4 * ((n : ℝ) * (p : ℝ)) ^ ((1 + 4 * ε) / (1 - r₀)))))
          (1 / ((n : ℝ) * (p : ℝ)) ^ (ε / 2)) ≤
        μE.real {ω | thresh ≤ L_tot ω}ᶜ := by
    rw [measureReal_compl (Set.toFinite _).measurableSet, probReal_univ]; linarith
  exact hgood_ge.trans ((measureReal_mono hbad_sub (measure_ne_top _ _)).trans
    (binomialRandom_real_dominationNumber_ge_of_notDomInd p H D _))

/-! ### 2. Regime 2 (`1 - exp (-(1/8)² (1 - r₀) / 16) < p ≤ 1 / 2` and `1 / 8 < ε`) -/

private lemma lemma2a_regime2_bound {r₀ ε lam₂ : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1)
    (hε : 1 / 8 < ε) (hlam₂ : 0 < lam₂) :
    ∃ N₀ : ℕ, ∀ (n : ℕ) (p : unitInterval) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
      N₀ ≤ n → (H.maxDegree : ℝ) ≤ r₀ * (n : ℝ) - 1 →
      1 - Real.exp (-(1 / 8 : ℝ) ^ 2 * (1 - r₀) / 16) < (p : ℝ) →
      (p : ℝ) ≤ 1 / 2 →
      1 - min
          (Real.exp (-lam₂ * (n : ℝ) /
            (4 * ((n : ℝ) * (p : ℝ)) ^ ((1 + 4 * ε) / (1 - r₀)))))
          (1 / ((n : ℝ) * (p : ℝ)) ^ (ε / 2)) ≤
        (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
          ((G \ H).dominationNumber : ℝ) ≤ (1 + 6 * ε) * uFun n p p / (1 - r₀)} := by
  have hε_pos : 0 < ε := by linarith
  have h1r₀ : 0 < 1 - r₀ := sub_pos.mpr hr₀1
  let p_lo : ℝ := 1 - Real.exp (-(1 / 8 : ℝ) ^ 2 * (1 - r₀) / 16)
  have hp_lo_pos : 0 < p_lo := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  obtain ⟨N_logsq, hN_logsq⟩ := exists_nat_log_sq_le_mul
    (c := (((1 - r₀) * p_lo) / (4 * (1 + 5 * ε))) ^ 2) (by positivity)
  obtain ⟨N_rpow, hN_rpow⟩ := exists_nat_const_le_rpow
    (a := (16 / p_lo) ^ (48 : ℝ) / p_lo) (c := 1) (by positivity) (by norm_num)
  obtain ⟨N_exp, hN_exp⟩ := exists_nat_const_le_rpow
    (a := Real.exp (lam₂ / (4 * p_lo)) / p_lo ^ (ε / 2)) (c := ε / 2)
    (by positivity) (by positivity)
  let B_init : ℝ := (1 / p_lo) * Real.exp (24 * (1 - r₀) / ε)
  let N_all : ℕ := max 8 (max N_logsq (max N_rpow (max N_exp (⌈B_init⌉₊ + 1))))
  refine ⟨N_all, fun n p H _ hn hΔ hp_gt hp_half ↦ ?_⟩
  have hp_gt' : p_lo < (p : ℝ) := hp_gt
  have hn1 : 1 ≤ n := le_trans (by omega : 1 ≤ N_all) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hp_pos : 0 < (p : ℝ) := hp_lo_pos.trans hp_gt'
  have hnp_pos : 0 < (n : ℝ) * (p : ℝ) := mul_pos hn_pos hp_pos
  have hn_B : B_init ≤ (n : ℝ) :=
    (Nat.le_ceil B_init).trans (by exact_mod_cast (show ⌈B_init⌉₊ ≤ n by omega))
  have hnp_ge_exp24 : Real.exp (24 * (1 - r₀) / ε) ≤ (n : ℝ) * (p : ℝ) := by
    have h1 : Real.exp (24 * (1 - r₀) / ε) ≤ (n : ℝ) * p_lo := by
      dsimp only [B_init] at hn_B; rwa [one_div, inv_mul_eq_div, div_le_iff₀ hp_lo_pos] at hn_B
    exact h1.trans (mul_le_mul_of_nonneg_left hp_gt'.le hn_pos.le)
  have hnp_ge_1 : 1 ≤ (n : ℝ) * (p : ℝ) := (Real.one_le_exp (by positivity)).trans hnp_ge_exp24
  have h1p_pos : 0 < 1 - (p : ℝ) := by linarith
  have habs_log1p : |Real.log (1 - (p : ℝ))| = -Real.log (1 - (p : ℝ)) :=
    abs_of_neg (Real.log_neg h1p_pos (by linarith))
  have hlog1p_le : |Real.log (1 - (p : ℝ))| ≤ (3 / 2) * (p : ℝ) := by
    rw [habs_log1p]; exact neg_log_one_sub_le_three_halves_mul hp_pos.le hp_half
  have hlog1p_ge : (p : ℝ) ≤ |Real.log (1 - (p : ℝ))| := by
    rw [habs_log1p]; exact le_neg_log_one_sub (by linarith)
  have hu_ge_24 : 24 * (1 - r₀) / ε ≤ uFun n p p := by
    have hlog : 24 * (1 - r₀) / ε ≤ Real.log ((n : ℝ) * (p : ℝ)) := by
      rw [← Real.log_exp (24 * (1 - r₀) / ε)]; exact Real.log_le_log (Real.exp_pos _) hnp_ge_exp24
    rw [uFun_def]
    exact (by rw [div_one]; exact hlog : 24 * (1 - r₀) / ε ≤ Real.log ((n : ℝ) * (p : ℝ)) / 1).trans
      (div_le_div_of_nonneg_left (Real.log_nonneg hnp_ge_1)
        (lt_of_lt_of_le hp_pos hlog1p_ge) (by linarith))
  have hu_pos : 0 < uFun n p p := lt_of_lt_of_le (by positivity) hu_ge_24
  let t : ℕ := ⌈(1 + 5 * ε) * uFun n p p / (1 - r₀)⌉₊
  have ht_ge : (1 + 5 * ε) * uFun n p p / (1 - r₀) ≤ (t : ℝ) := Nat.le_ceil _
  have ht_lt : (t : ℝ) < (1 + 5 * ε) * uFun n p p / (1 - r₀) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have h1_le_eps : (1 : ℝ) ≤ ε * uFun n p p / (1 - r₀) := by
    have hmul := mul_le_mul_of_nonneg_left hu_ge_24 (div_nonneg hε_pos.le h1r₀.le)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div] at hmul
    have halg : ε * (24 * (1 - r₀) / ε) / (1 - r₀) = 24 := by field_simp [hε_pos.ne', h1r₀.ne']
    linarith
  have ht_le_budget : (t : ℝ) ≤ (1 + 6 * ε) * uFun n p p / (1 - r₀) := by
    have halg : (1 + 5 * ε) * uFun n p p / (1 - r₀) + ε * uFun n p p / (1 - r₀) =
        (1 + 6 * ε) * uFun n p p / (1 - r₀) := by ring
    linarith
  have ht_sq_le : (t : ℝ) ^ 2 ≤ (1 / 2) * (n : ℝ) := by
    have hu_le : uFun n p p ≤ Real.log (n : ℝ) / p_lo := by
      rw [uFun_def]
      exact (div_le_div_of_nonneg_right (Real.log_le_log hnp_pos (by nlinarith))
        (abs_nonneg _)).trans (div_le_div_of_nonneg_left
          (Real.log_nonneg (by exact_mod_cast hn1)) hp_lo_pos (hp_gt'.le.trans hlog1p_ge))
    have ht_le_2u : (t : ℝ) ≤ (2 * (1 + 5 * ε) / ((1 - r₀) * p_lo)) * Real.log (n : ℝ) := by
      have h1_le : (1 : ℝ) ≤ (1 + 5 * ε) * uFun n p p / (1 - r₀) :=
        h1_le_eps.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) hu_pos.le) h1r₀.le)
      calc (t : ℝ) ≤ 2 * ((1 + 5 * ε) * uFun n p p / (1 - r₀)) := by linarith
        _ ≤ 2 * ((1 + 5 * ε) * (Real.log (n : ℝ) / p_lo) / (1 - r₀)) := by gcongr
        _ = (2 * (1 + 5 * ε) / ((1 - r₀) * p_lo)) * Real.log (n : ℝ) := by
              field_simp [h1r₀.ne', hp_lo_pos.ne']
    have hlogsq := hN_logsq n (le_trans (by omega : N_logsq ≤ N_all) hn)
    have h1 : 4 * (1 + 5 * ε) ≠ 0 := by positivity
    have h2 : (1 - r₀) * p_lo ≠ 0 := by positivity
    calc (t : ℝ) ^ 2
        ≤ ((2 * (1 + 5 * ε) / ((1 - r₀) * p_lo)) * Real.log (n : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le_2u 2
      _ = (1 / 4) * ((4 * (1 + 5 * ε) / ((1 - r₀) * p_lo)) ^ 2 * (Real.log (n : ℝ)) ^ 2) := by ring
      _ ≤ (1 / 4) * ((4 * (1 + 5 * ε) / ((1 - r₀) * p_lo)) ^ 2 *
            ((((1 - r₀) * p_lo) / (4 * (1 + 5 * ε))) ^ 2 * (n : ℝ))) := by gcongr
      _ = (1 / 4) * (n : ℝ) := by field_simp [h1, h2]
      _ ≤ (1 / 2) * (n : ℝ) := by linarith
  let f (v : Fin n) (u : Fin n) : ℝ := if u ∉ H.closedNeighborFinset v then 1 - (p : ℝ) else 1
  let B : ℝ := ((n : ℝ) * (p : ℝ)) ^ (-(1 + ε / 2 + 1 / 48))
  have hf_avg : ∀ v : Fin n, ((∑ u : Fin n, f v u) / (n : ℝ)) ^ t ≤ B := by
    intro v
    have hpart : ∑ u : Fin n, f v u =
        ((Finset.univ \ H.closedNeighborFinset v).card : ℝ) * (1 - (p : ℝ)) +
          ((H.closedNeighborFinset v).card : ℝ) := by
      rw [← Finset.sum_sdiff (Finset.subset_univ (H.closedNeighborFinset v))]
      have h1 : ∑ u ∈ Finset.univ \ H.closedNeighborFinset v, f v u =
          ((Finset.univ \ H.closedNeighborFinset v).card : ℝ) * (1 - (p : ℝ)) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun u hu ↦ by
          dsimp only [f]
          exact ite_eq_left_iff.mpr fun hmem ↦ absurd (Finset.mem_sdiff.mp hu).2 hmem
      have h2 : ∑ u ∈ H.closedNeighborFinset v, f v u = ((H.closedNeighborFinset v).card : ℝ) := by
        rw [← mul_one ((H.closedNeighborFinset v).card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun u hu ↦ by
          dsimp only [f]; exact ite_eq_right_iff.mpr fun hnot ↦ absurd hu hnot
      rw [h1, h2]
    have hsub := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (H.closedNeighborFinset v))
    rw [Finset.card_univ, Fintype.card_fin] at hsub
    have hcard_tot : ((Finset.univ \ H.closedNeighborFinset v).card : ℝ) +
        ((H.closedNeighborFinset v).card : ℝ) = (n : ℝ) := by exact_mod_cast hsub
    have hcard_ge := card_sdiff_closedNeighborFinset_ge H hΔ v
    have hsum_le : ∑ u : Fin n, f v u ≤ (n : ℝ) * (1 - (p : ℝ) * (1 - r₀)) := by
      rw [hpart]
      calc ((Finset.univ \ H.closedNeighborFinset v).card : ℝ) * (1 - (p : ℝ)) +
            ((H.closedNeighborFinset v).card : ℝ)
          = (n : ℝ) - (p : ℝ) * ((Finset.univ \ H.closedNeighborFinset v).card : ℝ) := by linarith
        _ ≤ (n : ℝ) - (p : ℝ) * ((1 - r₀) * (n : ℝ)) := by gcongr
        _ = (n : ℝ) * (1 - (p : ℝ) * (1 - r₀)) := by ring
    have hbase_le : (∑ u : Fin n, f v u) / (n : ℝ) ≤ Real.exp (-(p : ℝ) * (1 - r₀)) := by
      rw [div_le_iff₀ hn_pos]
      have hexp := Real.add_one_le_exp (-(p : ℝ) * (1 - r₀))
      calc ∑ u : Fin n, f v u ≤ (n : ℝ) * (1 - (p : ℝ) * (1 - r₀)) := hsum_le
        _ ≤ (n : ℝ) * Real.exp (-(p : ℝ) * (1 - r₀)) := by nlinarith
        _ = Real.exp (-(p : ℝ) * (1 - r₀)) * (n : ℝ) := by ring
    have hbase_nn : 0 ≤ (∑ u : Fin n, f v u) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun u _ ↦ by dsimp only [f]; split_ifs <;> linarith) hn_pos.le
    have hexp_t : (Real.exp (-(p : ℝ) * (1 - r₀))) ^ t ≤ B := by
      dsimp only [B]; rw [← Real.exp_nat_mul, Real.rpow_def_of_pos hnp_pos]
      refine Real.exp_le_exp.mpr ?_
      have hp_div : (2 / 3) * |Real.log (1 - (p : ℝ))| ≤ (p : ℝ) := by linarith
      have hden_pos : 0 < |Real.log (1 - (p : ℝ))| := lt_of_lt_of_le hp_pos hlog1p_ge
      have hlog_np_nn : 0 ≤ Real.log ((n : ℝ) * (p : ℝ)) := Real.log_nonneg hnp_ge_1
      have hu_mul : (1 + 5 * ε) * ((2 / 3) * Real.log ((n : ℝ) * (p : ℝ))) ≤
          (1 + 5 * ε) * uFun n p p * (p : ℝ) := by
        rw [uFun_def]
        calc (1 + 5 * ε) * ((2 / 3) * Real.log ((n : ℝ) * (p : ℝ)))
            = (1 + 5 * ε) * Real.log ((n : ℝ) * (p : ℝ)) * ((2 / 3) * |Real.log (1 - (p : ℝ))|) /
                |Real.log (1 - (p : ℝ))| := by field_simp [hden_pos.ne']
          _ ≤ (1 + 5 * ε) * Real.log ((n : ℝ) * (p : ℝ)) * (p : ℝ) /
                |Real.log (1 - (p : ℝ))| :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hp_div (mul_nonneg (by positivity) hlog_np_nn))
                hden_pos.le
          _ = (1 + 5 * ε) * (Real.log ((n : ℝ) * (p : ℝ)) /
                |Real.log (1 - (p : ℝ))|) * (p : ℝ) := by ring
      have ht_mul : (1 + 5 * ε) * uFun n p p ≤ (t : ℝ) * (1 - r₀) := (div_le_iff₀ h1r₀).mp ht_ge
      have h1 : (1 + 5 * ε) * (2 / 3) * Real.log ((n : ℝ) * (p : ℝ)) ≤
          (t : ℝ) * ((p : ℝ) * (1 - r₀)) := by
        calc (1 + 5 * ε) * (2 / 3) * Real.log ((n : ℝ) * (p : ℝ))
            = (1 + 5 * ε) * ((2 / 3) * Real.log ((n : ℝ) * (p : ℝ))) := by ring
          _ ≤ (1 + 5 * ε) * uFun n p p * (p : ℝ) := hu_mul
          _ ≤ ((t : ℝ) * (1 - r₀)) * (p : ℝ) := by gcongr
          _ = (t : ℝ) * ((p : ℝ) * (1 - r₀)) := by ring
      have h2 : (1 + ε / 2 + 1 / 48) * Real.log ((n : ℝ) * (p : ℝ)) ≤
          (1 + 5 * ε) * (2 / 3) * Real.log ((n : ℝ) * (p : ℝ)) :=
        mul_le_mul_of_nonneg_right (by linarith [hε]) hlog_np_nn
      have h3 : ((t : ℕ) : ℝ) * (-(p : ℝ) * (1 - r₀)) = -((t : ℝ) * ((p : ℝ) * (1 - r₀))) := by
        ring
      linarith
    exact (pow_le_pow_left₀ hbase_nn hbase_le t).trans hexp_t
  obtain ⟨x, hx_inj0, hxZ⟩ := exists_injective_tuple_prod_le hn1 ht_sq_le f
    (fun _ _ ↦ by dsimp only [f]; split_ifs <;> linarith) (by positivity) hf_avg
  have hBZ_le_err : 4 * (n : ℝ) * B ≤ 1 / ((n : ℝ) * (p : ℝ)) ^ (ε / 2) := by
    have h48_ge : 16 / p_lo ≤ ((n : ℝ) * (p : ℝ)) ^ (1 / 48 : ℝ) := by
      have h1 := hN_rpow n (le_trans (by omega : N_rpow ≤ N_all) hn)
      rw [Real.rpow_one] at h1
      have h2 : ((16 / p_lo) ^ (48 : ℝ)) ^ (1 / 48 : ℝ) ≤ ((n : ℝ) * (p : ℝ)) ^ (1 / 48 : ℝ) :=
        Real.rpow_le_rpow (by positivity)
          (((div_le_iff₀ hp_lo_pos).mp h1).trans (mul_le_mul_of_nonneg_left hp_gt'.le hn_pos.le))
          (by positivity)
      rw [← Real.rpow_mul (by positivity)] at h2; norm_num at h2; exact h2
    have hsplit : B = (((n : ℝ) * (p : ℝ)) * ((n : ℝ) * (p : ℝ)) ^ (ε / 2) *
        ((n : ℝ) * (p : ℝ)) ^ (1 / 48 : ℝ))⁻¹ := by
      dsimp only [B]
      rw [Real.rpow_neg hnp_pos.le, Real.rpow_add hnp_pos, Real.rpow_add hnp_pos, Real.rpow_one]
    rw [hsplit, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 4 * (n : ℝ) ≤ ((n : ℝ) * (p : ℝ)) * ((n : ℝ) * (p : ℝ)) ^ (1 / 48 : ℝ) := by
      have h2 : 16 ≤ ((n : ℝ) * (p : ℝ)) ^ (1 / 48 : ℝ) * p_lo := (div_le_iff₀ hp_lo_pos).mp h48_ge
      have h3 : 16 ≤ (p : ℝ) * ((n : ℝ) * (p : ℝ)) ^ (1 / 48 : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left hp_gt'.le
          (show 0 ≤ ((n : ℝ) * (p : ℝ)) ^ (1 / 48 : ℝ) by positivity)
        rw [mul_comm] at hmul; linarith
      calc 4 * (n : ℝ) ≤ 16 * (n : ℝ) := by linarith
        _ ≤ ((p : ℝ) * ((n : ℝ) * (p : ℝ)) ^ (1 / 48 : ℝ)) * (n : ℝ) :=
            mul_le_mul_of_nonneg_right h3 hn_pos.le
        _ = ((n : ℝ) * (p : ℝ)) * ((n : ℝ) * (p : ℝ)) ^ (1 / 48 : ℝ) := by ring
    calc 4 * (n : ℝ) * ((n : ℝ) * (p : ℝ)) ^ (ε / 2)
        ≤ (((n : ℝ) * (p : ℝ)) * ((n : ℝ) * (p : ℝ)) ^ (1 / 48 : ℝ)) *
            ((n : ℝ) * (p : ℝ)) ^ (ε / 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 1 * (((n : ℝ) * (p : ℝ)) * ((n : ℝ) * (p : ℝ)) ^ (ε / 2) *
            ((n : ℝ) * (p : ℝ)) ^ (1 / 48 : ℝ)) := by ring
  have hmain := binomialRandom_real_dominationNumber_le_of_tuple_sum p H hx_inj0
    (fun _ _ ↦ by dsimp only [f]; split_ifs <;> linarith)
    (fun _ _ _ ↦ le_rfl) hxZ ht_le_budget
  have herr_le_exp : 1 / ((n : ℝ) * (p : ℝ)) ^ (ε / 2) ≤
      Real.exp (-lam₂ * (n : ℝ) /
        (4 * ((n : ℝ) * (p : ℝ)) ^ ((1 + 4 * ε) / (1 - r₀)))) := by
    have hexp_ge1 : 1 ≤ (1 + 4 * ε) / (1 - r₀) := (one_le_div h1r₀).mpr (by linarith)
    have hnp_rpow : (n : ℝ) * (p : ℝ) ≤ ((n : ℝ) * (p : ℝ)) ^ ((1 + 4 * ε) / (1 - r₀)) :=
      (Real.rpow_one _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hnp_ge_1 hexp_ge1)
    have harg1 : lam₂ * (n : ℝ) / (4 * ((n : ℝ) * (p : ℝ)) ^ ((1 + 4 * ε) / (1 - r₀))) ≤
        lam₂ / (4 * p_lo) := by
      calc lam₂ * (n : ℝ) / (4 * ((n : ℝ) * (p : ℝ)) ^ ((1 + 4 * ε) / (1 - r₀)))
          ≤ lam₂ * (n : ℝ) / (4 * ((n : ℝ) * (p : ℝ))) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
        _ = lam₂ / (4 * (p : ℝ)) := by field_simp [hn_pos.ne', hp_pos.ne']
        _ ≤ lam₂ / (4 * p_lo) := div_le_div_of_nonneg_left hlam₂.le (by positivity) (by linarith)
    have h1 := hN_exp n (le_trans (by omega : N_exp ≤ N_all) hn)
    have h2 : Real.exp (lam₂ / (4 * p_lo)) ≤ ((n : ℝ) * (p : ℝ)) ^ (ε / 2) := by
      have hdiv := (div_le_iff₀ (by positivity : 0 < p_lo ^ (ε / 2))).mp h1
      rw [← Real.mul_rpow hn_pos.le hp_lo_pos.le] at hdiv
      exact hdiv.trans (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left hp_gt'.le hn_pos.le) (by positivity))
    have hneg_eq : -lam₂ * (n : ℝ) /
        (4 * ((n : ℝ) * (p : ℝ)) ^ ((1 + 4 * ε) / (1 - r₀))) =
      -(lam₂ * (n : ℝ) /
        (4 * ((n : ℝ) * (p : ℝ)) ^ ((1 + 4 * ε) / (1 - r₀)))) := by ring
    calc 1 / ((n : ℝ) * (p : ℝ)) ^ (ε / 2)
        ≤ 1 / Real.exp (lam₂ / (4 * p_lo)) := one_div_le_one_div_of_le (Real.exp_pos _) h2
      _ = Real.exp (-(lam₂ / (4 * p_lo))) := by rw [one_div, ← Real.exp_neg]
      _ ≤ Real.exp (-lam₂ * (n : ℝ) /
            (4 * ((n : ℝ) * (p : ℝ)) ^ ((1 + 4 * ε) / (1 - r₀)))) := by
          rw [hneg_eq]; exact Real.exp_le_exp.mpr (neg_le_neg harg1)
  have hmin_ge : 1 / ((n : ℝ) * (p : ℝ)) ^ (ε / 2) ≤
      min (Real.exp (-lam₂ * (n : ℝ) /
        (4 * ((n : ℝ) * (p : ℝ)) ^ ((1 + 4 * ε) / (1 - r₀)))))
        (1 / ((n : ℝ) * (p : ℝ)) ^ (ε / 2)) := le_min herr_le_exp le_rfl
  linarith

/-! ### 3. Main theorem: Lemma 2(a) -/

/-- **Lemma 2(a) of Ganesan (`arXiv:2301.05386`, Eq. `dom_bound_up2`)**: upper deviation bound for
`γ(G \ H)` in the sublinear / vanishing edge-probability regime
`lam₁ / n ≤ p ≤ min (1 / 2) (1 - exp (-ε ^ 2 * (1 - r₀) / 16))`. -/
theorem lemma2a_upper_deviation {r₀ ε : ℝ} (hr₀0 : 0 < r₀) (hr₀1 : r₀ < 1) (hε : 0 < ε) :
    ∃ lam₁ lam₂ : ℝ, 0 < lam₁ ∧ 0 < lam₂ ∧
      ∀ (n : ℕ) (p : unitInterval) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj],
        1 ≤ n → (H.maxDegree : ℝ) ≤ r₀ * (n : ℝ) - 1 →
        lam₁ / (n : ℝ) ≤ (p : ℝ) →
        (p : ℝ) ≤ min (1 / 2) (1 - Real.exp (-ε ^ 2 * (1 - r₀) / 16)) →
        1 - min
            (Real.exp (-lam₂ * (n : ℝ) /
              (4 * ((n : ℝ) * (p : ℝ)) ^ ((1 + 4 * ε) / (1 - r₀)))))
            (1 / ((n : ℝ) * (p : ℝ)) ^ (ε / 2)) ≤
          (G(Fin n, p)).real {G : SimpleGraph (Fin n) |
            ((G \ H).dominationNumber : ℝ) ≤ (1 + 6 * ε) * uFun n p p / (1 - r₀)} := by
  obtain ⟨lam₁_a, lam₂, hlam₁_a, hlam₂, hreg1⟩ := lemma2a_regime1_bound hr₀0 hr₀1 hε
  by_cases hε_le : ε ≤ 1 / 8
  · refine ⟨lam₁_a, lam₂, hlam₁_a, hlam₂, fun n p H _ hn1 hΔ hlp hpu ↦ ?_⟩
    refine hreg1 n p H hn1 hΔ hlp ?_
    rw [min_eq_left hε_le]; exact hpu.trans (min_le_right _ _)
  · push Not at hε_le
    obtain ⟨N₀, hreg2⟩ := lemma2a_regime2_bound hr₀0 hr₀1 hε_le hlam₂
    refine ⟨max lam₁_a (N₀ : ℝ), lam₂, lt_of_lt_of_le hlam₁_a (le_max_left _ _), hlam₂,
      fun n p H _ hn1 hΔ hlp hpu ↦ ?_⟩
    by_cases hp_split : (p : ℝ) ≤ 1 - Real.exp (-(min ε (1 / 8)) ^ 2 * (1 - r₀) / 16)
    · exact hreg1 n p H hn1 hΔ
        ((div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg n)).trans hlp) hp_split
    · push Not at hp_split
      rw [min_eq_right hε_le.le] at hp_split
      have hn_N₀ : N₀ ≤ n := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have h1 : (N₀ : ℝ) ≤ (p : ℝ) * (n : ℝ) :=
          (le_max_right _ _).trans ((div_le_iff₀ hn_pos).mp hlp)
        have h2 : (p : ℝ) * (n : ℝ) ≤ (n : ℝ) := by nlinarith [unitInterval.le_one p]
        exact_mod_cast (h1.trans h2)
      exact hreg2 n p H hn_N₀ hΔ hp_split (hpu.trans (min_le_left _ _))

end Papers.arxiv_2301_05386
