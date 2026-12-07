module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collin Drent, Melvin Drent, Geert-Jan van
   Houtum, "Optimal data pooling for shared learning in maintenance operations",
   arXiv:2308.12670 (v2), https://arxiv.org/abs/2308.12670v2. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2308_12670.SparePartsMDP

/-!
# Order-Up-To Policy Optimality and Monotone Comparative Statics (`arXiv:2308.12670v2`)

Formalizes Proposition 5, Proposition 6, and Appendix A.6, together with joint multi-warehouse
order-up-to optimality and
coordinatewise convexity, for the Bayesian spare parts inventory MDP of Section 6 of Collin
Drent, Melvin Drent, and Geert-Jan van Houtum, *Optimal data
pooling for shared learning in maintenance operations* (`arXiv:2308.12670v2`,
`paper.tex`) under standard Lean axioms.

## Main declarations

* `spareOrderUpToAction`, `spareOrderUpToAction_eq_max`, `le_spareOrderUpToAction`:
  single-warehouse order-up-to decision rule `a = if x < δ then δ else x`.
* `spareAltValue_eq_of_spareOrderUpToAction`, `spareOrderUpToAction_is_optimal`,
  `exists_spareOrderUpToPolicy`: Proposition 5 order-up-to policy optimality
  for the decomposed spare parts MDP.
* `spareJointOrderUpToAction`, `spareValue_eq_of_spareJointOrderUpToAction`,
  `spareValue_discreteConvex`: joint multi-warehouse order-up-to policy optimality and
  coordinatewise discrete convexity.
* `discreteDiff_spareCostToGo_anti_k`, `discreteDiff_spareAltValue_anti_k`: Proposition 6
  antitonicity of the discrete differences `Δ G^{N,i}_t(a, k)` and
  `Δ \tilde{V}^{N,i}_t(x, k)` in the pooled demand count `k`.
* `spareOrderUpToLevel_mono_k`, `exists_spareOrderUpToPolicy_mono_k`: Proposition 5 monotonicity
  of the optimal order-up-to target level `\delta_i^{(k,t)}` in
  `k`.
* `exists_strict_increase_spareOrderUpToLevel`: concrete non-vacuity witness showing that
  `\delta_i^{(k,t)}` strictly increases in `k`.

## Source correspondence

`paper.tex` (`arXiv:2308.12670v2`):
* Section 6, Proposition 5:
  `spareOrderUpToAction`, `spareAltValue_eq_of_spareOrderUpToAction`,
  `spareOrderUpToAction_is_optimal`, `exists_spareOrderUpToPolicy`, `spareOrderUpToLevel_mono_k`,
  `exists_spareOrderUpToPolicy_mono_k`, `spareJointOrderUpToAction`,
  `spareValue_eq_of_spareJointOrderUpToAction`, `spareValue_discreteConvex`.
* Appendix A.6, Proposition 6:
  `discreteDiff_spareCostToGo_anti_k`, `discreteDiff_spareAltValue_anti_k`.

## Formalization Notes

In `paper.tex`:
1. Line 691 writes `G^{N,i}_{t+1}(\delta_i^{(k,t)}, k)` instead of `G^{N,i}_t(\delta_i^{(k,t)}, k)`
   in the piecewise formula for `\tilde{V}^{N,i}_t(x, k)`.
2. Line 719 states the induction hypothesis at `t + 1` with `\delta_i^{(k^+, t)} \ge
   \delta_i^{(k^-, t)}` instead of `\delta_i^{(k^+, t+1)} \ge \delta_i^{(k^-, t+1)}`.
3. Lines 721–723 write `\mathbb{E}_{(Z(k^-), Z(k^-))}` and `\mathbb{E}_{(Z(K^+), Z(k^+))}` for
   `\mathbb{E}_{(Z(k^-), K(k^-))}` and `\mathbb{E}_{(Z(k^+), K(k^+))}`.
4. Standard inventory cost inequalities `c_v^i \ge 0`, `c_h^i > 0`, and `c_v^i < c_b^i` are left
   tacit in Section 6 (`paper.tex:511-552`) and made explicit in the hypotheses below.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology

namespace Papers.arxiv_2308_12670

/-! ### Single-Warehouse and Joint Order-Up-To Policy Optimality (Proposition 5, Part 1) -/

/-- Order-up-to decision rule: order up to `δ` when `x < δ`, and do not
order (`a = x`) otherwise. -/
def spareOrderUpToAction (δ x : ℤ) : ℤ :=
  if x < δ then δ else x

/-- Definitional equation for `spareOrderUpToAction`. -/
theorem spareOrderUpToAction_def (δ x : ℤ) :
    spareOrderUpToAction δ x = if x < δ then δ else x := rfl

/-- When `x < δ`, `spareOrderUpToAction δ x` equals `δ`. -/
@[simp] theorem spareOrderUpToAction_of_lt {δ x : ℤ} (hx : x < δ) :
    spareOrderUpToAction δ x = δ := by
  simp [spareOrderUpToAction_def, hx]

/-- When `δ ≤ x`, `spareOrderUpToAction δ x` equals `x`. -/
@[simp] theorem spareOrderUpToAction_of_le {δ x : ℤ} (hx : δ ≤ x) :
    spareOrderUpToAction δ x = x := by
  simp [spareOrderUpToAction_def, hx]

/-- Equivalence of `spareOrderUpToAction δ x` with `max δ x`. -/
theorem spareOrderUpToAction_eq_max (δ x : ℤ) :
    spareOrderUpToAction δ x = max δ x := by
  rw [spareOrderUpToAction_def]; split_ifs <;> omega

/-- Admissibility of `spareOrderUpToAction δ x`: the post-order inventory is always `≥ x`. -/
theorem le_spareOrderUpToAction (δ x : ℤ) :
    x ≤ spareOrderUpToAction δ x := by
  rw [spareOrderUpToAction_def]; split_ifs <;> omega

/-- At any epoch `t < T`, the order-up-to action `a* = spareOrderUpToAction δ x` with
`δ = spareOrderUpToLevel c_v c_h c_b prior N T t k` attains the Bellman value
`\tilde{V}^{N,i}_t(x, k)`. -/
theorem spareAltValue_eq_of_spareOrderUpToAction {c_v c_h c_b : ℝ}
    (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h) (hc_vb : c_v < c_b)
    (prior : GammaPrior) (N T t : ℕ) (ht : t < T) (x : ℤ) (k : ℕ) :
    let a := spareOrderUpToAction (spareOrderUpToLevel c_v c_h c_b prior N T t k) x
    spareAltValue c_v c_h c_b prior N T t x k =
      spareUnitDirectCost c_v c_h c_b prior N t a x k + ∫ zk : ℕ × ℕ,
        spareAltValue c_v c_h c_b prior N T (t + 1) (a - zk.1) (k + zk.1 + zk.2)
        ∂((posteriorPredictiveMeasure prior N t k).prod
          (complementPosteriorPredictiveMeasure prior N t k)) := by
  intro a
  rw [spareAltValue_eq_piecewise hc_v hc_h hc_vb prior N T t ht x k, spareCostToGo_def,
    spareUnitDirectCost_eq_sub c_v c_h c_b prior N t a x k]
  dsimp only [a, spareOrderUpToAction_def]
  split_ifs with hle hlt hlt
  · ring
  · have heq : spareOrderUpToLevel c_v c_h c_b prior N T t k = x := by omega
    rw [heq]; ring
  · omega
  · rw [spareCostToGo_def]; ring

/-- Optimality of `a* = spareOrderUpToAction δ x` over all admissible post-order inventory levels
`a' ≥ x` at any decision epoch `t < T`. -/
theorem spareOrderUpToAction_is_optimal {c_v c_h c_b : ℝ}
    (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h) (hc_vb : c_v < c_b)
    (prior : GammaPrior) (N T t : ℕ) (ht : t < T) {x a' : ℤ} (hxa' : x ≤ a') (k : ℕ) :
    let a := spareOrderUpToAction (spareOrderUpToLevel c_v c_h c_b prior N T t k) x
    spareUnitDirectCost c_v c_h c_b prior N t a x k + ∫ zk : ℕ × ℕ,
        spareAltValue c_v c_h c_b prior N T (t + 1) (a - zk.1) (k + zk.1 + zk.2)
        ∂((posteriorPredictiveMeasure prior N t k).prod
          (complementPosteriorPredictiveMeasure prior N t k)) ≤
      spareUnitDirectCost c_v c_h c_b prior N t a' x k + ∫ zk : ℕ × ℕ,
        spareAltValue c_v c_h c_b prior N T (t + 1) (a' - zk.1) (k + zk.1 + zk.2)
        ∂((posteriorPredictiveMeasure prior N t k).prod
          (complementPosteriorPredictiveMeasure prior N t k)) := by
  intro a
  rw [← spareAltValue_eq_of_spareOrderUpToAction hc_v hc_h hc_vb prior N T t ht x k,
    spareAltValue_eq_rec c_v c_h c_b prior N T t ht x k]
  have hc_b : 0 ≤ c_b := by linarith
  exact csInf_le ⟨0, fun _ ⟨b, hxb, hv⟩ ↦ hv ▸ add_nonneg
    (spareUnitDirectCost_nonneg hc_v hc_h.le hc_b prior N t hxb k)
    (integral_nonneg fun zk ↦
      spareAltValue_nonneg hc_v hc_h hc_vb prior N T (t + 1) (b - zk.1) (k + zk.1 + zk.2))⟩
    ⟨a', hxa', rfl⟩

/-- **Proposition 5, part 1**: For each `t ∈ {0, ..., T - 1}`, `k ∈ ℕ`, and
warehouse cost parameters `c_v ≥ 0`, `c_h > 0`, `c_v < c_b`, there exists a single target level
`δ ∈ ℤ` such that the optimal action at `(x, k)` is `a = δ` if `x < δ` and `a = x` otherwise. -/
theorem exists_spareOrderUpToPolicy {c_v c_h c_b : ℝ}
    (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h) (hc_vb : c_v < c_b)
    (prior : GammaPrior) (N T t : ℕ) (ht : t < T) (k : ℕ) :
    ∃ δ : ℤ, ∀ x : ℤ,
      let a := if x < δ then δ else x
      x ≤ a ∧
      spareAltValue c_v c_h c_b prior N T t x k =
        spareUnitDirectCost c_v c_h c_b prior N t a x k + ∫ zk : ℕ × ℕ,
          spareAltValue c_v c_h c_b prior N T (t + 1) (a - zk.1) (k + zk.1 + zk.2)
          ∂((posteriorPredictiveMeasure prior N t k).prod
            (complementPosteriorPredictiveMeasure prior N t k)) :=
  ⟨spareOrderUpToLevel c_v c_h c_b prior N T t k, fun x ↦
    ⟨le_spareOrderUpToAction _ x,
      spareAltValue_eq_of_spareOrderUpToAction hc_v hc_h hc_vb prior N T t ht x k⟩⟩

/-- Componentwise order-up-to policy across all `N` local warehouses at epoch `t`. -/
def spareJointOrderUpToAction {N : ℕ} (c_v c_h c_b : Fin N → ℝ)
    (prior : GammaPrior) (T t : ℕ) (x : Fin N → ℤ) (k : ℕ) : Fin N → ℤ :=
  fun i ↦ spareOrderUpToAction (spareOrderUpToLevel (c_v i) (c_h i) (c_b i) prior N T t k) (x i)

/-- Definitional equation for `spareJointOrderUpToAction`. -/
theorem spareJointOrderUpToAction_def {N : ℕ} (c_v c_h c_b : Fin N → ℝ)
    (prior : GammaPrior) (T t : ℕ) (x : Fin N → ℤ) (k : ℕ) :
    spareJointOrderUpToAction c_v c_h c_b prior T t x k = fun i ↦
      spareOrderUpToAction (spareOrderUpToLevel (c_v i) (c_h i) (c_b i) prior N T t k) (x i) := rfl

/-- Admissibility of `spareJointOrderUpToAction`: `x i ≤ a* i` for every warehouse `i`. -/
theorem le_spareJointOrderUpToAction {N : ℕ} (c_v c_h c_b : Fin N → ℝ)
    (prior : GammaPrior) (T t : ℕ) (x : Fin N → ℤ) (k : ℕ) (i : Fin N) :
    x i ≤ spareJointOrderUpToAction c_v c_h c_b prior T t x k i :=
  le_spareOrderUpToAction _ (x i)

/-- Joint optimality of `spareJointOrderUpToAction` in the `N`-warehouse Bayesian spare parts
MDP. -/
theorem spareValue_eq_of_spareJointOrderUpToAction {N : ℕ} (c_v c_h c_b : Fin N → ℝ)
    (hc_v : ∀ i, 0 ≤ c_v i) (hc_h : ∀ i, 0 < c_h i) (hc_vb : ∀ i, c_v i < c_b i)
    (prior : GammaPrior) (T t : ℕ) (ht : t < T) (x : Fin N → ℤ) (k : ℕ) :
    let a := spareJointOrderUpToAction c_v c_h c_b prior T t x k
    spareValue c_v c_h c_b prior T t x k =
      spareDirectCost c_v c_h c_b prior t a x k + ∫ z : Fin N → ℕ,
        spareValue c_v c_h c_b prior T (t + 1) (fun i ↦ a i - z i) (k + ∑ i : Fin N, z i)
        ∂(Measure.pi fun _ : Fin N ↦ posteriorPredictiveMeasure prior N t k) := by
  intro a
  let P := Measure.pi fun _ : Fin N ↦ posteriorPredictiveMeasure prior N t k
  rw [spareValue_eq_sum_spareAltValue c_v c_h c_b hc_v hc_h hc_vb prior T t ht.le x k,
    spareDirectCost_def]
  have hval : ∫ z : Fin N → ℕ, spareValue c_v c_h c_b prior T (t + 1)
        (fun i ↦ a i - z i) (k + ∑ i : Fin N, z i) ∂P =
      ∑ i : Fin N, ∫ z : Fin N → ℕ, spareAltValue (c_v i) (c_h i) (c_b i) prior N T (t + 1)
        (a i - z i) (k + ∑ j : Fin N, z j) ∂P := by
    have hcongr : ∫ z : Fin N → ℕ, spareValue c_v c_h c_b prior T (t + 1)
          (fun i ↦ a i - z i) (k + ∑ i : Fin N, z i) ∂P =
        ∫ z : Fin N → ℕ, ∑ i : Fin N, spareAltValue (c_v i) (c_h i) (c_b i) prior N T (t + 1)
          (a i - z i) (k + ∑ j : Fin N, z j) ∂P :=
      integral_congr_ae (Filter.Eventually.of_forall fun z ↦
        spareValue_eq_sum_spareAltValue c_v c_h c_b hc_v hc_h hc_vb prior T (t + 1)
          (Nat.succ_le_of_lt ht) _ _)
    rw [hcongr]
    refine MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ ?_
    obtain ⟨A, B, C, hABC⟩ :=
      spareAltValue_linear_growth (hc_v i) (hc_h i) (hc_vb i) prior N T (t + 1)
    let B' := max B 0
    let C' := max C 0
    have hcoord : ∀ j : Fin N, Integrable (fun z : Fin N → ℕ ↦ (z j : ℝ)) P := fun j ↦
      MeasureTheory.MeasurePreserving.integrable_comp_of_integrable
        (MeasureTheory.measurePreserving_eval
          (fun _ : Fin N ↦ posteriorPredictiveMeasure prior N t k) j)
        (integrable_of_abs_le_linear_posteriorPredictiveMeasure prior N t k ⟨0, 1, fun _ ↦ by simp⟩)
    have hsum_int : Integrable (fun z : Fin N → ℕ ↦ ∑ j : Fin N, C' * (z j : ℝ)) P :=
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ (hcoord j).const_mul C'
    refine (((integrable_const (μ := P) (A + B' * |(a i : ℝ)| + C' * (k : ℝ))).add
      ((hcoord i).const_mul B')).add hsum_int).mono'
      (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := hABC (a i - z i) (k + ∑ j : Fin N, z j)
    have hB := (mul_le_mul_of_nonneg_right (le_max_left B 0)
      (abs_nonneg ((a i - z i : ℤ) : ℝ))).trans (mul_le_mul_of_nonneg_left
        (by push_cast; simpa using abs_sub (a i : ℝ) (z i)) (le_max_right B 0))
    have hC : C * ((k + ∑ j : Fin N, z j : ℕ) : ℝ) ≤
        C' * (k : ℝ) + ∑ j : Fin N, C' * (z j : ℝ) := by
      rw [show ((k + ∑ j : Fin N, z j : ℕ) : ℝ) = (k : ℝ) + ∑ j : Fin N, (z j : ℝ) by
        push_cast; rfl, ← Finset.mul_sum, ← mul_add]
      exact mul_le_mul_of_nonneg_right (le_max_left C 0)
        (by positivity : (0 : ℝ) ≤ (k : ℝ) + ∑ j : Fin N, (z j : ℝ))
    dsimp only [Pi.add_apply]; linarith
  rw [hval, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod : ∫ z : Fin N → ℕ, spareAltValue (c_v i) (c_h i) (c_b i) prior N T (t + 1)
        (a i - z i) (k + ∑ j : Fin N, z j) ∂P =
      ∫ zk : ℕ × ℕ, spareAltValue (c_v i) (c_h i) (c_b i) prior N T (t + 1)
        (a i - zk.1) (k + zk.1 + zk.2)
        ∂((posteriorPredictiveMeasure prior N t k).prod
          (complementPosteriorPredictiveMeasure prior N t k)) := by
    simp_rw [fun z : Fin N → ℕ ↦ show k + ∑ j : Fin N, z j =
      k + z i + ∑ j ∈ Finset.univ.erase i, z j by
      rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ i), add_assoc]]
    exact integral_pi_posteriorPredictiveMeasure_eq_prod prior N t k
      (fun zi zrest ↦ spareAltValue (c_v i) (c_h i) (c_b i) prior N T (t + 1)
        (a i - zi) (k + zi + zrest)) i
  rw [hprod]
  exact spareAltValue_eq_of_spareOrderUpToAction
    (hc_v i) (hc_h i) (hc_vb i) prior N T t ht (x i) k

/-- Coordinatewise discrete convexity of the joint `N`-warehouse value function
`V^N_t(x, k)` in each warehouse's inventory level `x i`. -/
theorem spareValue_discreteConvex {N : ℕ} (c_v c_h c_b : Fin N → ℝ)
    (hc_v : ∀ i, 0 ≤ c_v i) (hc_h : ∀ i, 0 < c_h i) (hc_vb : ∀ i, c_v i < c_b i)
    (prior : GammaPrior) (T t : ℕ) (ht : t ≤ T) (x : Fin N → ℤ) (k : ℕ) (i : Fin N) :
    DiscreteConvex (fun y : ℤ ↦ spareValue c_v c_h c_b prior T t (Function.update x i y) k) := by
  intro y
  simp only [discreteSecondDiff_apply, discreteDiff_apply,
    spareValue_eq_sum_spareAltValue c_v c_h c_b hc_v hc_h hc_vb prior T t ht _ k]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  by_cases hji : j = i
  · subst hji
    simp only [Function.update_self]
    exact spareAltValue_discreteConvex (hc_v j) (hc_h j) (hc_vb j) prior N T t k y
  · simp [Function.update_of_ne hji]

/-! ### Auxiliary Monotone Comparative Statics and Order-Up-To Monotonicity (Propositions 5–6) -/

private lemma integrable_discreteDiff_shift_prod {c_v c_h c_b : ℝ}
    (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h) (hc_vb : c_v < c_b)
    (prior : GammaPrior) (N T t s : ℕ) (a : ℤ) (k₀ k : ℕ) :
    Integrable
      (fun zk : ℕ × ℕ ↦ discreteDiff (fun y ↦
        spareAltValue c_v c_h c_b prior N T s y (k₀ + zk.1 + zk.2)) (a - zk.1))
      ((posteriorPredictiveMeasure prior N t k).prod
        (complementPosteriorPredictiveMeasure prior N t k)) := by
  obtain ⟨A, B, C, hABC⟩ := spareAltValue_linear_growth hc_v hc_h hc_vb prior N T s
  let B' := max B 0
  let C' := max C 0
  refine integrable_prod_of_abs_le_linear_posteriorPredictiveMeasure prior N t k
    ⟨2 * max A 0 + B' * (|((a + 1 : ℤ) : ℝ)| + |(a : ℝ)|) + 2 * C' * (k₀ : ℝ),
      2 * B' + 2 * C', 2 * C', fun z w ↦ ?_⟩
  rw [discreteDiff_apply]
  have h1 := hABC ((a - (z : ℤ)) + 1) (k₀ + z + w)
  have h2 := hABC (a - (z : ℤ)) (k₀ + z + w)
  have hB1 : B * |(((a - (z : ℤ)) + 1 : ℤ) : ℝ)| ≤ B' * (|((a + 1 : ℤ) : ℝ)| + (z : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right (le_max_left B 0) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ?_ (le_max_right B 0))
    have : (((a - (z : ℤ)) + 1 : ℤ) : ℝ) = ((a + 1 : ℤ) : ℝ) - (z : ℝ) := by push_cast; ring
    rw [this]; simpa using abs_sub ((a + 1 : ℤ) : ℝ) (z : ℝ)
  have hB2 : B * |((a - (z : ℤ) : ℤ) : ℝ)| ≤ B' * (|(a : ℝ)| + (z : ℝ)) := by
    refine (mul_le_mul_of_nonneg_right (le_max_left B 0) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left ?_ (le_max_right B 0))
    push_cast; simpa using abs_sub (a : ℝ) (z : ℝ)
  have hC : C * ((k₀ + z + w : ℕ) : ℝ) ≤ C' * ((k₀ : ℝ) + (z : ℝ) + (w : ℝ)) := by
    rw [show ((k₀ + z + w : ℕ) : ℝ) = (k₀ : ℝ) + (z : ℝ) + (w : ℝ) by push_cast; ring]
    exact mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
  have hA := le_max_left A 0
  exact (abs_sub _ _).trans (by linarith)

private def SpareMonotoneInv (c_v c_h c_b : ℝ) (prior : GammaPrior) (N T t : ℕ) : Prop :=
  (∀ a : ℤ, Antitone
    (fun k : ℕ ↦ discreteDiff (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k) a)) ∧
  Monotone (fun k : ℕ ↦ spareOrderUpToLevel c_v c_h c_b prior N T t k) ∧
  (∀ x : ℤ, Antitone
    (fun k : ℕ ↦ discreteDiff (fun x' ↦ spareAltValue c_v c_h c_b prior N T t x' k) x))

private lemma spareMonotoneInv_of_lt {c_v c_h c_b : ℝ}
    (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h) (hc_vb : c_v < c_b)
    (prior : GammaPrior) (N T : ℕ) :
    ∀ rem t : ℕ, t < T → T - (t + 1) = rem → SpareMonotoneInv c_v c_h c_b prior N T t
  | rem, t, ht, hrem => by
      have hG : ∀ a : ℤ, Antitone
          (fun k : ℕ ↦ discreteDiff (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k) a) := by
        intro a k₁ k₂ hk
        dsimp only
        rw [discreteDiff_spareCostToGo hc_v hc_h hc_vb prior N T t ht a k₂,
          discreteDiff_spareCostToGo hc_v hc_h hc_vb prior N T t ht a k₁]
        have htail_le :
            (posteriorPredictiveMeasure prior N t k₁).real {z : ℕ | a < z} ≤
              (posteriorPredictiveMeasure prior N t k₂).real {z : ℕ | a < z} := by
          have hupper : IsUpperSet {z : ℕ | a < (z : ℤ)} := fun _ _ hxy hx ↦
            lt_of_lt_of_le hx (Int.ofNat_le.mpr hxy)
          have hdom := ProbabilityTheory.IsStochasticallyDominated.measure_upperSet_le
            (posteriorPredictiveMeasure_stochastically_increasing prior N t hk)
            MeasurableSet.of_discrete hupper
          rw [measureReal_def, measureReal_def]
          exact ENNReal.toReal_mono (measure_ne_top _ _) hdom
        have hprob_term :
            -(c_h + c_b) * (posteriorPredictiveMeasure prior N t k₂).real {z : ℕ | a < z} ≤
              -(c_h + c_b) * (posteriorPredictiveMeasure prior N t k₁).real {z : ℕ | a < z} := by
          have hcb : 0 ≤ c_h + c_b := by linarith
          nlinarith
        rcases rem with _ | rem'
        · have ht1 : t + 1 = T := by omega
          simp only [ht1, spareAltValue_self, discreteDiff_apply, sub_self, integral_zero,
            add_zero]
          linarith
        · have ht1 : t + 1 < T := by omega
          have ih := spareMonotoneInv_of_lt hc_v hc_h hc_vb prior N T rem' (t + 1) ht1 (by omega)
          let P₁ := (posteriorPredictiveMeasure prior N t k₁).prod
            (complementPosteriorPredictiveMeasure prior N t k₁)
          let P₂ := (posteriorPredictiveMeasure prior N t k₂).prod
            (complementPosteriorPredictiveMeasure prior N t k₂)
          have hstep1 :
              (∫ zk : ℕ × ℕ, discreteDiff (fun y ↦ spareAltValue c_v c_h c_b prior N T (t + 1) y
                (k₂ + zk.1 + zk.2)) (a - zk.1) ∂P₁) ≤
              ∫ zk : ℕ × ℕ, discreteDiff (fun y ↦ spareAltValue c_v c_h c_b prior N T (t + 1) y
                (k₁ + zk.1 + zk.2)) (a - zk.1) ∂P₁ := by
            refine integral_mono
              (integrable_discreteDiff_shift_prod hc_v hc_h hc_vb prior N T t (t + 1) a k₂ k₁)
              (integrable_discreteDiff_shift_prod hc_v hc_h hc_vb prior N T t (t + 1) a k₁ k₁)
              fun zk ↦ ih.2.2 (a - zk.1) (by omega)
          have hanti : Antitone fun zk : ℕ × ℕ ↦
              discreteDiff (fun y ↦ spareAltValue c_v c_h c_b prior N T (t + 1) y
                (k₂ + zk.1 + zk.2)) (a - zk.1) := by
            intro z₁ z₂ hz
            rcases hz with ⟨hz1, hz2⟩
            have hconv : Monotone (discreteDiff
                (fun y ↦ spareAltValue c_v c_h c_b prior N T (t + 1) y (k₂ + z₂.1 + z₂.2))) :=
              (discreteConvex_iff_monotone_discreteDiff _).mp
                (spareAltValue_discreteConvex hc_v hc_h hc_vb prior N T (t + 1) (k₂ + z₂.1 + z₂.2))
            exact (hconv (by omega)).trans (ih.2.2 (a - z₁.1) (by omega))
          have hstep2 :
              (∫ zk : ℕ × ℕ, discreteDiff (fun y ↦ spareAltValue c_v c_h c_b prior N T (t + 1) y
                (k₂ + zk.1 + zk.2)) (a - zk.1) ∂P₂) ≤
              ∫ zk : ℕ × ℕ, discreteDiff (fun y ↦ spareAltValue c_v c_h c_b prior N T (t + 1) y
                (k₂ + zk.1 + zk.2)) (a - zk.1) ∂P₁ :=
            integral_prod_posteriorPredictiveMeasure_anti prior N t hk hanti
              (integrable_discreteDiff_shift_prod hc_v hc_h hc_vb prior N T t (t + 1) a k₂ k₁)
              (integrable_discreteDiff_shift_prod hc_v hc_h hc_vb prior N T t (t + 1) a k₂ k₂)
          linarith
      have hδ : Monotone (fun k : ℕ ↦ spareOrderUpToLevel c_v c_h c_b prior N T t k) := by
        intro k₁ k₂ hk
        dsimp only
        have h2 : 0 ≤ discreteDiff (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k₂)
            (spareOrderUpToLevel c_v c_h c_b prior N T t k₂) :=
          (nonneg_discreteDiff_spareCostToGo_iff hc_v hc_h hc_vb prior N T t ht
            (spareOrderUpToLevel c_v c_h c_b prior N T t k₂) k₂).mpr le_rfl
        have h1 : 0 ≤ discreteDiff (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k₁)
            (spareOrderUpToLevel c_v c_h c_b prior N T t k₂) :=
          h2.trans (hG (spareOrderUpToLevel c_v c_h c_b prior N T t k₂) hk)
        exact (nonneg_discreteDiff_spareCostToGo_iff hc_v hc_h hc_vb prior N T t ht
          (spareOrderUpToLevel c_v c_h c_b prior N T t k₂) k₁).mp h1
      have hV : ∀ x : ℤ, Antitone
          (fun k : ℕ ↦ discreteDiff (fun x' ↦ spareAltValue c_v c_h c_b prior N T t x' k) x) := by
        intro x k₁ k₂ hk
        dsimp only
        rw [discreteDiff_spareAltValue_eq_piecewise hc_v hc_h hc_vb prior N T t ht x k₂,
          discreteDiff_spareAltValue_eq_piecewise hc_v hc_h hc_vb prior N T t ht x k₁]
        have hδle := hδ hk
        split_ifs with hx₂ hx₁ hx₁
        · exact le_rfl
        · have hge : 0 ≤ discreteDiff (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k₁) x :=
            (nonneg_discreteDiff_spareCostToGo_iff hc_v hc_h hc_vb prior N T t ht x k₁).mpr
              (not_lt.mp hx₁)
          linarith
        · exact absurd (lt_of_lt_of_le hx₁ hδle) hx₂
        · exact sub_le_sub_right (hG x hk) c_v
      exact ⟨hG, hδ, hV⟩

/-- **Proposition 6(i)**: For each `t ∈ {0, ..., T - 1}` and `a ∈ ℤ`, the discrete
first difference `Δ G^{N,i}_t(a, k)` is non-increasing (antitone) in the pooled demand count `k`. -/
theorem discreteDiff_spareCostToGo_anti_k {c_v c_h c_b : ℝ}
    (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h) (hc_vb : c_v < c_b)
    (prior : GammaPrior) (N T t : ℕ) (ht : t < T) (a : ℤ) :
    Antitone
      (fun k : ℕ ↦ discreteDiff (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k) a) :=
  (spareMonotoneInv_of_lt hc_v hc_h hc_vb prior N T (T - (t + 1)) t ht rfl).1 a

/-- **Proposition 6(ii)**: For each `t ∈ {0, ..., T - 1}` and `x ∈ ℤ`, the discrete
first difference `Δ \tilde{V}^{N,i}_t(x, k)` is non-increasing (antitone) in the pooled demand
count `k`. -/
theorem discreteDiff_spareAltValue_anti_k {c_v c_h c_b : ℝ}
    (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h) (hc_vb : c_v < c_b)
    (prior : GammaPrior) (N T t : ℕ) (ht : t < T) (x : ℤ) :
    Antitone
      (fun k : ℕ ↦ discreteDiff (fun x' ↦ spareAltValue c_v c_h c_b prior N T t x' k) x) :=
  (spareMonotoneInv_of_lt hc_v hc_h hc_vb prior N T (T - (t + 1)) t ht rfl).2.2 x

/-- **Proposition 5, part 2**: For each `t ∈ {0, ..., T - 1}` and warehouse
cost parameters `c_v ≥ 0`, `c_h > 0`, `c_v < c_b`, the optimal order-up-to target level
`\delta_i^{(k,t)} = spareOrderUpToLevel c_v c_h c_b prior N T t k` is non-decreasing (monotone) in
the pooled demand count `k`. -/
theorem spareOrderUpToLevel_mono_k {c_v c_h c_b : ℝ}
    (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h) (hc_vb : c_v < c_b)
    (prior : GammaPrior) (N T t : ℕ) (ht : t < T) :
    Monotone (fun k : ℕ ↦ spareOrderUpToLevel c_v c_h c_b prior N T t k) :=
  (spareMonotoneInv_of_lt hc_v hc_h hc_vb prior N T (T - (t + 1)) t ht rfl).2.1

/-- **Proposition 5**: Combined statement establishing that for each
`t ∈ {0, ..., T - 1}`, there exists a family `δ : ℕ → ℤ` of order-up-to target levels that is
monotone in `k` and achieves the Bellman minimum for every inventory level `x ∈ ℤ` via
`a = if x < δ k then δ k else x`. -/
theorem exists_spareOrderUpToPolicy_mono_k {c_v c_h c_b : ℝ}
    (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h) (hc_vb : c_v < c_b)
    (prior : GammaPrior) (N T t : ℕ) (ht : t < T) :
    ∃ δ : ℕ → ℤ, Monotone δ ∧ ∀ (k : ℕ) (x : ℤ),
      let a := if x < δ k then δ k else x
      x ≤ a ∧
      spareAltValue c_v c_h c_b prior N T t x k =
        spareUnitDirectCost c_v c_h c_b prior N t a x k + ∫ zk : ℕ × ℕ,
          spareAltValue c_v c_h c_b prior N T (t + 1) (a - zk.1) (k + zk.1 + zk.2)
          ∂((posteriorPredictiveMeasure prior N t k).prod
            (complementPosteriorPredictiveMeasure prior N t k)) :=
  ⟨fun k ↦ spareOrderUpToLevel c_v c_h c_b prior N T t k,
    spareOrderUpToLevel_mono_k hc_v hc_h hc_vb prior N T t ht,
    fun k x ↦ ⟨le_spareOrderUpToAction _ x,
      spareAltValue_eq_of_spareOrderUpToAction hc_v hc_h hc_vb prior N T t ht x k⟩⟩

/-! ### Non-Vacuity Witness for Strict Order-Up-To Monotonicity -/

/-- Non-vacuity witness for Proposition 5: at `(α₀, β₀) = (1, 1)`, `N = 1`,
`T = 1`, `t = 0`, and `(c_v, c_h, c_b) = (0, 1, 3)`, the optimal order-up-to target level strictly
increases from `δ^{(0, 0)} = 1` at `k = 0` to `δ^{(2, 0)} ≥ 2` at `k = 2`. -/
theorem exists_strict_increase_spareOrderUpToLevel :
    ∃ (prior : GammaPrior) (N T t k₁ k₂ : ℕ) (c_v c_h c_b : ℝ),
      0 ≤ c_v ∧ 0 < c_h ∧ c_v < c_b ∧ t < T ∧ k₁ < k₂ ∧
        spareOrderUpToLevel c_v c_h c_b prior N T t k₁ <
          spareOrderUpToLevel c_v c_h c_b prior N T t k₂ := by
  let prior : GammaPrior := ⟨1, 1, one_pos, one_pos⟩
  let μ₀ := posteriorPredictiveMeasure prior 1 0 0
  let μ₂ := posteriorPredictiveMeasure prior 1 0 2
  have hp0 : posteriorSuccessProb prior 1 0 = 1 / 2 := by
    rw [posteriorSuccessProb_def, posteriorBeta_zero]; norm_num [prior]
  have hsing0 : ∀ m : ℕ, μ₀.real {m} = (1 / 2 : ℝ) ^ (m + 1) := fun m ↦ by
    change (posteriorPredictiveMeasure prior 1 0 0).real {m} = _
    rw [posteriorPredictiveMeasure_def, posteriorAlpha_zero, hp0,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton
        zero_le_one (by norm_num) (by norm_num) m,
      TauCeti.Probability.negativeBinomialWeightReal_eq_coeff zero_le_one m]
    simp only [Ring.multichoose_one]; norm_num [pow_succ]; ring
  have hsing2_0 : μ₂.real {0} = 1 / 8 := by
    change (posteriorPredictiveMeasure prior 1 0 2).real {0} = _
    rw [posteriorPredictiveMeasure_def, posteriorAlpha_def, hp0,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton
        (by norm_num [prior]) (by norm_num) (by norm_num) 0,
      TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (by norm_num [prior]) 0]
    simp only [prior, Ring.multichoose_zero_right]; norm_num
  have hsing2_1 : μ₂.real {1} = 3 / 16 := by
    change (posteriorPredictiveMeasure prior 1 0 2).real {1} = _
    rw [posteriorPredictiveMeasure_def, posteriorAlpha_def, hp0,
      TauCeti.Probability.negativeBinomialMeasure_real_singleton
        (by norm_num [prior]) (by norm_num) (by norm_num) 1,
      TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (by norm_num [prior]) 1]
    simp only [prior, Ring.multichoose_one_right]; norm_num
  have hgt1_0 : μ₀.real {z : ℕ | (1 : ℤ) < z} = 1 / 4 := by
    have hcompl : {z : ℕ | (1 : ℤ) < z} = ({0, 1} : Set ℕ)ᶜ := by
      ext z; simp; omega
    have hunion : ({0, 1} : Set ℕ) = {0} ∪ {1} := by ext z; simp [or_comm]
    rw [hcompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ, hunion,
      measureReal_union (Set.disjoint_singleton_left.mpr (by simp)) MeasurableSet.of_discrete,
      hsing0 0, hsing0 1]
    norm_num
  have hgt1_2 : μ₂.real {z : ℕ | (1 : ℤ) < z} = 11 / 16 := by
    have hcompl : {z : ℕ | (1 : ℤ) < z} = ({0, 1} : Set ℕ)ᶜ := by
      ext z; simp; omega
    have hunion : ({0, 1} : Set ℕ) = {0} ∪ {1} := by ext z; simp [or_comm]
    rw [hcompl, measureReal_compl MeasurableSet.of_discrete, probReal_univ, hunion,
      measureReal_union (Set.disjoint_singleton_left.mpr (by simp)) MeasurableSet.of_discrete,
      hsing2_0, hsing2_1]
    norm_num
  have hd0 : 0 ≤ discreteDiff (fun a' ↦ spareCostToGo 0 1 3 prior 1 1 0 a' 0) 1 := by
    rw [discreteDiff_spareCostToGo le_rfl one_pos (by norm_num) prior 1 1 0 Nat.zero_lt_one 1 0]
    have hT : (∫ zk : ℕ × ℕ, discreteDiff (fun y ↦ spareAltValue 0 1 3 prior 1 1 1 y
        (0 + zk.1 + zk.2)) (1 - zk.1)
        ∂((posteriorPredictiveMeasure prior 1 0 0).prod
          (complementPosteriorPredictiveMeasure prior 1 0 0))) = 0 := by simp
    rw [hT]; change 0 + 1 - (1 + 3) * μ₀.real {z : ℕ | (1 : ℤ) < z} + 0 ≥ 0
    rw [hgt1_0]; norm_num
  have hd2 : discreteDiff (fun a' ↦ spareCostToGo 0 1 3 prior 1 1 0 a' 2) 1 < 0 := by
    rw [discreteDiff_spareCostToGo le_rfl one_pos (by norm_num) prior 1 1 0 Nat.zero_lt_one 1 2]
    have hT : (∫ zk : ℕ × ℕ, discreteDiff (fun y ↦ spareAltValue 0 1 3 prior 1 1 1 y
        (2 + zk.1 + zk.2)) (1 - zk.1)
        ∂((posteriorPredictiveMeasure prior 1 0 2).prod
          (complementPosteriorPredictiveMeasure prior 1 0 2))) = 0 := by simp
    rw [hT]; change 0 + 1 - (1 + 3) * μ₂.real {z : ℕ | (1 : ℤ) < z} + 0 < 0
    rw [hgt1_2]; norm_num
  have hle1 : spareOrderUpToLevel 0 1 3 prior 1 1 0 0 ≤ 1 :=
    (nonneg_discreteDiff_spareCostToGo_iff le_rfl one_pos (by norm_num) prior 1 1 0
      Nat.zero_lt_one 1 0).mp hd0
  have hnotle1 : ¬ spareOrderUpToLevel 0 1 3 prior 1 1 0 2 ≤ 1 := fun hle ↦
    hd2.not_ge ((nonneg_discreteDiff_spareCostToGo_iff le_rfl one_pos (by norm_num) prior 1 1 0
      Nat.zero_lt_one 1 2).mpr hle)
  exact ⟨prior, 1, 1, 0, 0, 2, 0, 1, 3, le_rfl, one_pos, by norm_num, Nat.zero_lt_one,
    by norm_num, by omega⟩

end Papers.arxiv_2308_12670

end
