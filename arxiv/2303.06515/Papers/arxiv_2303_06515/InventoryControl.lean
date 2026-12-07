module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Kimberly Villalobos
   Carballo, "Multistage Stochastic Optimization via Kernels", arXiv:2303.06515,
   https://arxiv.org/abs/2303.06515. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Positivity

/-!
# Multistage Inventory Control and Dimensional Invariance

Formalizes the stochastic inventory control problem and its data- and control-dimension scaling
invariance properties from Section 7.1 of Dimitris Bertsimas and Kimberly Villalobos Carballo,
*"Multistage Stochastic Optimization via Kernels"* (`arXiv:2303.06515v1`).

## Main declarations

* `Papers.arxiv_2303_06515.posPart`, `Papers.arxiv_2303_06515.totalDemand`,
  `Papers.arxiv_2303_06515.inventoryState`, `Papers.arxiv_2303_06515.inventoryStageCost`,
  `Papers.arxiv_2303_06515.inventoryTotalCost`, `Papers.arxiv_2303_06515.IsInventoryFeasible`.
* `Papers.arxiv_2303_06515.inventoryState_zero`,
  `Papers.arxiv_2303_06515.inventoryState_castSucc_succ`,
  `Papers.arxiv_2303_06515.convexOn_inventoryStageCost`,
  `Papers.arxiv_2303_06515.lipschitzWith_inventoryStageCost`,
  `Papers.arxiv_2303_06515.convexOn_inventoryTotalCost`,
  `Papers.arxiv_2303_06515.lipschitzWith_inventoryTotalCost`.
* `Papers.arxiv_2303_06515.inventoryTotalCost_eq_of_totalDemand_eq`,
  `Papers.arxiv_2303_06515.aggregateOrder`, `Papers.arxiv_2303_06515.splitOrder`,
  `Papers.arxiv_2303_06515.evalInventoryPolicy`, `Papers.arxiv_2303_06515.inventoryOptVal`,
  `Papers.arxiv_2303_06515.inventoryOptVal_scaled_eq_oneDim`.

## Source correspondence

* Section 7.1 (lines 469–628): `inventoryState`, `inventoryStageCost`, `inventoryTotalCost`,
  `IsInventoryFeasible`, `inventoryTotalCost_eq_of_totalDemand_eq`,
  `inventoryOptVal_scaled_eq_oneDim`.

## Formalization Notes

None in Section 7.1.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real
open scoped BigOperators Topology NNReal

namespace Papers.arxiv_2303_06515

/-- Positive part $[s]^+ = \max(s, 0)$ of a real number. -/
def posPart (s : ℝ) : ℝ := max s 0

theorem posPart_def (s : ℝ) : posPart s = max s 0 := by rw [posPart]

@[simp, grind =]
theorem posPart_zero : posPart 0 = 0 := by simp [posPart_def]

theorem posPart_nonneg (s : ℝ) : 0 ≤ posPart s := by rw [posPart_def]; exact le_max_right s 0

/-- Aggregate demand $\mathbf{1}^\top \mathbf{w}_t = \sum_{k=1}^q w_{t,k}$ at period $t$. -/
def totalDemand {T q : ℕ} (w : Fin T → Fin q → ℝ) (t : Fin T) : ℝ := ∑ k : Fin q, w t k

theorem totalDemand_def {T q : ℕ} (w : Fin T → Fin q → ℝ) (t : Fin T) :
    totalDemand w t = ∑ k : Fin q, w t k := by rw [totalDemand]

/-- Cumulative net inventory at the end of period $t \in \mathrm{Fin}\;T$ from zero initial stock:
$s_t = \sum_{i \le t} \left(\sum_{j=1}^r u_{i,j} - \sum_{k=1}^q w_{i,k}\right)$. -/
def inventoryState {T r q : ℕ} (u : Fin T → Fin r → ℝ) (w : Fin T → Fin q → ℝ) (t : Fin T) :
    ℝ :=
  ∑ i ∈ Finset.univ.filter (· ≤ t), ((∑ j : Fin r, u i j) - (∑ k : Fin q, w i k))

theorem inventoryState_def {T r q : ℕ} (u : Fin T → Fin r → ℝ) (w : Fin T → Fin q → ℝ)
    (t : Fin T) :
    inventoryState u w t =
      ∑ i ∈ Finset.univ.filter (· ≤ t), ((∑ j : Fin r, u i j) - (∑ k : Fin q, w i k)) := by
  rw [inventoryState]

/-- First-period inventory equation
$s_0 = \mathbf{1}^\top \mathbf{u}_0 - \mathbf{1}^\top \mathbf{w}_0$ from zero initial stock. -/
@[simp, grind =]
theorem inventoryState_zero {T r q : ℕ} (u : Fin (T + 1) → Fin r → ℝ)
    (w : Fin (T + 1) → Fin q → ℝ) :
    inventoryState u w 0 = (∑ j : Fin r, u 0 j) - (∑ k : Fin q, w 0 k) := by
  have hfilter : (Finset.univ.filter (· ≤ (0 : Fin (T + 1)))) = {0} := by ext i; simp
  rw [inventoryState_def, hfilter, Finset.sum_singleton]

/-- Period-to-period linear inventory recursion
$s_{t+1} = s_t + \mathbf{1}^\top \mathbf{u}_{t+1} - \mathbf{1}^\top \mathbf{w}_{t+1}$. -/
theorem inventoryState_castSucc_succ {T r q : ℕ} (u : Fin (T + 1) → Fin r → ℝ)
    (w : Fin (T + 1) → Fin q → ℝ) (t : Fin T) :
    inventoryState u w t.succ =
      inventoryState u w t.castSucc + (∑ j : Fin r, u t.succ j) - (∑ k : Fin q, w t.succ k) := by
  have hfilter : (Finset.univ.filter (· ≤ t.succ)) =
      insert t.succ (Finset.univ.filter (· ≤ t.castSucc)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun hi ↦ (lt_or_eq_of_le hi).elim (Or.inr ∘ Fin.le_castSucc_iff.mpr) Or.inl,
      fun h ↦ h.elim (fun h' ↦ h'.le) fun hi ↦ (Fin.le_castSucc_iff.mp hi).le⟩
  have hnotmem : t.succ ∉ Finset.univ.filter (· ≤ t.castSucc) := by simp [Fin.le_castSucc_iff]
  rw [inventoryState_def, inventoryState_def, hfilter, Finset.sum_insert hnotmem]
  ring

/-- Single-period holding and backorder cost $h [s]^+ + b [-s]^+$. -/
def inventoryStageCost (h b s : ℝ) : ℝ := h * max s 0 + b * max (-s) 0

theorem inventoryStageCost_def (h b s : ℝ) :
    inventoryStageCost h b s = h * max s 0 + b * max (-s) 0 := by rw [inventoryStageCost]

@[simp, grind =]
theorem inventoryStageCost_zero (h b : ℝ) : inventoryStageCost h b 0 = 0 := by
  simp [inventoryStageCost_def]

/-- Nonnegativity of the single-period inventory cost when $0 \le h$ and $0 \le b$. -/
theorem inventoryStageCost_nonneg {h b : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (s : ℝ) :
    0 ≤ inventoryStageCost h b s := by
  rw [inventoryStageCost_def]; positivity

/-- When $h + b \ge 0$, the piecewise-linear stage cost $h [s]^+ + b [-s]^+$ equals
$\max(h s, -b s)$. -/
theorem inventoryStageCost_eq_max {h b : ℝ} (hhb : 0 ≤ h + b) (s : ℝ) :
    inventoryStageCost h b s = max (h * s) (-b * s) := by
  rw [inventoryStageCost_def]
  rcases le_total 0 s with hs | hs
  · rw [max_eq_left hs, max_eq_right (neg_nonpos.mpr hs), max_eq_left (by nlinarith)]; ring
  · rw [max_eq_right hs, max_eq_left (neg_nonneg.mpr hs), max_eq_right (by nlinarith)]; ring

/-- Convexity of the single-period inventory cost $s \mapsto h [s]^+ + b [-s]^+$ whenever
$h + b \ge 0$. -/
theorem convexOn_inventoryStageCost {h b : ℝ} (hhb : 0 ≤ h + b) :
    ConvexOn ℝ Set.univ (inventoryStageCost h b) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc _ ↦ ?_⟩
  simp only [smul_eq_mul, inventoryStageCost_eq_max hhb]
  refine max_le ?_ ?_
  · calc h * (a * x + c * y) = a * (h * x) + c * (h * y) := by ring
      _ ≤ a * max (h * x) (-b * x) + c * max (h * y) (-b * y) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_left _ _) hc)
  · calc -b * (a * x + c * y) = a * (-b * x) + c * (-b * y) := by ring
      _ ≤ a * max (h * x) (-b * x) + c * max (h * y) (-b * y) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hc)

/-- Sharp global Lipschitz bound $|c(s_1) - c(s_2)| \le \max(h, b) |s_1 - s_2|$ for
$0 \le h, b$. -/
theorem abs_inventoryStageCost_sub_le {h b : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) (s₁ s₂ : ℝ) :
    |inventoryStageCost h b s₁ - inventoryStageCost h b s₂| ≤ max h b * |s₁ - s₂| := by
  have hhb : 0 ≤ h + b := add_nonneg hh hb
  rw [inventoryStageCost_eq_max hhb, inventoryStageCost_eq_max hhb]
  calc |max (h * s₁) (-b * s₁) - max (h * s₂) (-b * s₂)|
      ≤ max |h * s₁ - h * s₂| |(-b * s₁) - (-b * s₂)| := abs_max_sub_max_le_max _ _ _ _
    _ = max (h * |s₁ - s₂|) (b * |s₁ - s₂|) := by
        rw [show h * s₁ - h * s₂ = h * (s₁ - s₂) by ring, abs_mul, abs_of_nonneg hh,
          show (-b * s₁) - (-b * s₂) = -(b * (s₁ - s₂)) by ring, abs_neg, abs_mul,
          abs_of_nonneg hb]
    _ = max h b * |s₁ - s₂| := (max_mul_of_nonneg h b (abs_nonneg _)).symm

/-- Global $\max(h, b)$-Lipschitz continuity of `inventoryStageCost h b` for $0 \le h, b$. -/
theorem lipschitzWith_inventoryStageCost {h b : ℝ} (hh : 0 ≤ h) (hb : 0 ≤ b) :
    LipschitzWith (Real.toNNReal (max h b)) (inventoryStageCost h b) := by
  refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (le_max_of_le_left hh)]
  exact abs_inventoryStageCost_sub_le hh hb s₁ s₂

/-- Total $T$-period holding and backorder cost
$\sum_{t=1}^T \left(h_t [s_t]^+ + b_t [-s_t]^+\right)$. -/
def inventoryTotalCost {T r q : ℕ} (h b : Fin T → ℝ) (u : Fin T → Fin r → ℝ)
    (w : Fin T → Fin q → ℝ) : ℝ :=
  ∑ t : Fin T, inventoryStageCost (h t) (b t) (inventoryState u w t)

theorem inventoryTotalCost_def {T r q : ℕ} (h b : Fin T → ℝ) (u : Fin T → Fin r → ℝ)
    (w : Fin T → Fin q → ℝ) :
    inventoryTotalCost h b u w =
      ∑ t : Fin T, inventoryStageCost (h t) (b t) (inventoryState u w t) := by
  rw [inventoryTotalCost]

/-- Nonnegativity of `inventoryTotalCost` for nonnegative stage cost rates. -/
theorem inventoryTotalCost_nonneg {T r q : ℕ} {h b : Fin T → ℝ}
    (hh : ∀ t, 0 ≤ h t) (hb : ∀ t, 0 ≤ b t)
    (u : Fin T → Fin r → ℝ) (w : Fin T → Fin q → ℝ) :
    0 ≤ inventoryTotalCost h b u w := by
  rw [inventoryTotalCost_def]
  exact Finset.sum_nonneg fun t _ ↦ inventoryStageCost_nonneg (hh t) (hb t) _

private lemma inventoryState_affine {T r q : ℕ} (u₁ u₂ : Fin T → Fin r → ℝ)
    (w : Fin T → Fin q → ℝ) {a c : ℝ} (hac : a + c = 1) (t : Fin T) :
    inventoryState (a • u₁ + c • u₂) w t =
      a * inventoryState u₁ w t + c * inventoryState u₂ w t := by
  rw [inventoryState_def, inventoryState_def, inventoryState_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  linear_combination (∑ k : Fin q, w i k) * hac

/-- Joint convexity of `u ↦ inventoryTotalCost h b u w` when `0 ≤ h t + b t` for all `t`. -/
theorem convexOn_inventoryTotalCost {T r q : ℕ} {h b : Fin T → ℝ}
    (hhb : ∀ t, 0 ≤ h t + b t) (w : Fin T → Fin q → ℝ) :
    ConvexOn ℝ Set.univ (fun u : Fin T → Fin r → ℝ ↦ inventoryTotalCost h b u w) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a c ha hc hac ↦ ?_⟩
  simp only [inventoryTotalCost_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ ↦ by
    rw [inventoryState_affine u₁ u₂ w hac t]
    exact (convexOn_inventoryStageCost (hhb t)).2 trivial trivial ha hc hac

/-- Explicit $\ell^1$ Lipschitz bound on `inventoryTotalCost` with respect to $\mathbf{u}$. -/
theorem abs_inventoryTotalCost_sub_le {T r q : ℕ} {h b : Fin T → ℝ}
    (hh : ∀ t, 0 ≤ h t) (hb : ∀ t, 0 ≤ b t)
    (u₁ u₂ : Fin T → Fin r → ℝ) (w : Fin T → Fin q → ℝ) :
    |inventoryTotalCost h b u₁ w - inventoryTotalCost h b u₂ w| ≤
      (∑ t : Fin T, max (h t) (b t)) * ∑ i : Fin T, ∑ j : Fin r, |u₁ i j - u₂ i j| := by
  rw [inventoryTotalCost_def, inventoryTotalCost_def, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  refine (abs_inventoryStageCost_sub_le (hh t) (hb t) _ _).trans
    (mul_le_mul_of_nonneg_left ?_ (le_max_of_le_left (hh t)))
  rw [inventoryState_def, inventoryState_def, ← Finset.sum_sub_distrib]
  have hsub (i : Fin T) : ((∑ j : Fin r, u₁ i j) - ∑ k : Fin q, w i k) -
      ((∑ j : Fin r, u₂ i j) - ∑ k : Fin q, w i k) = ∑ j : Fin r, (u₁ i j - u₂ i j) := by
    rw [Finset.sum_sub_distrib]; ring
  simp_rw [hsub]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
    Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_univ_sum_of_nonneg fun i ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _))

/-- Global Lipschitz continuity of `u ↦ inventoryTotalCost h b u w` in the supremum metric. -/
theorem lipschitzWith_inventoryTotalCost {T r q : ℕ} {h b : Fin T → ℝ}
    (hh : ∀ t, 0 ≤ h t) (hb : ∀ t, 0 ≤ b t) (w : Fin T → Fin q → ℝ) :
    LipschitzWith (Real.toNNReal ((∑ t : Fin T, max (h t) (b t)) * (T * r)))
      (fun u : Fin T → Fin r → ℝ ↦ inventoryTotalCost h b u w) := by
  have hsum_nn : 0 ≤ ∑ t : Fin T, max (h t) (b t) :=
    Finset.sum_nonneg fun t _ ↦ le_max_of_le_left (hh t)
  refine LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity), mul_assoc]
  refine (abs_inventoryTotalCost_sub_le hh hb u₁ u₂ w).trans
    (mul_le_mul_of_nonneg_left ?_ hsum_nn)
  calc ∑ i : Fin T, ∑ j : Fin r, |u₁ i j - u₂ i j|
      ≤ ∑ _i : Fin T, ∑ _j : Fin r, dist u₁ u₂ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [← Real.dist_eq]
          exact (dist_le_pi_dist (u₁ i) (u₂ i) j).trans (dist_le_pi_dist u₁ u₂ i)
    _ = (T * r : ℝ) * dist u₁ u₂ := by simp [mul_assoc]

/-- Feasibility of a procurement schedule $\mathbf{u}$ under nonnegativity $\mathbf{u}_t \ge 0$,
upper bound $\mathbf{u}_t \le L\mathbf{1}$, and consecutive-stage bound
$\mathbf{u}_t + \mathbf{u}_{t+1} \le \ell\mathbf{1}$. -/
def IsInventoryFeasible {T r : ℕ} (L ell : ℝ) (u : Fin T → Fin r → ℝ) : Prop :=
  (∀ t j, 0 ≤ u t j) ∧ (∀ t j, u t j ≤ L) ∧
    ∀ (t : Fin T) (ht : t.1 + 1 < T) (j : Fin r), u t j + u ⟨t.1 + 1, ht⟩ j ≤ ell

theorem isInventoryFeasible_def {T r : ℕ} (L ell : ℝ) (u : Fin T → Fin r → ℝ) :
    IsInventoryFeasible L ell u ↔
      (∀ t j, 0 ≤ u t j) ∧ (∀ t j, u t j ≤ L) ∧
        ∀ (t : Fin T) (ht : t.1 + 1 < T) (j : Fin r), u t j + u ⟨t.1 + 1, ht⟩ j ≤ ell := Iff.rfl

/-- For nonnegative bounds $L, \ell \ge 0$, the zero procurement schedule is feasible. -/
theorem isInventoryFeasible_zero {T r : ℕ} {L ell : ℝ} (hL : 0 ≤ L) (hell : 0 ≤ ell) :
    IsInventoryFeasible (T := T) (r := r) L ell 0 := by
  rw [isInventoryFeasible_def]
  exact ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ hL, fun _ _ _ ↦ by simpa using hell⟩

/-- Convexity of the set of feasible procurement schedules. -/
theorem convex_setOf_isInventoryFeasible {T r : ℕ} (L ell : ℝ) :
    Convex ℝ {u : Fin T → Fin r → ℝ | IsInventoryFeasible L ell u} := by
  rintro u₁ hu₁ u₂ hu₂ a c ha hc hac
  rw [Set.mem_ofPred_eq, isInventoryFeasible_def] at hu₁ hu₂ ⊢
  rcases hu₁ with ⟨hu₁_nn, hu₁_ub, hu₁_cap⟩
  rcases hu₂ with ⟨hu₂_nn, hu₂_ub, hu₂_cap⟩
  refine ⟨fun t j ↦ add_nonneg (mul_nonneg ha (hu₁_nn t j)) (mul_nonneg hc (hu₂_nn t j)),
    fun t j ↦ ?_, fun t ht j ↦ ?_⟩
  · calc a * u₁ t j + c * u₂ t j ≤ a * L + c * L :=
          add_le_add (mul_le_mul_of_nonneg_left (hu₁_ub t j) ha)
            (mul_le_mul_of_nonneg_left (hu₂_ub t j) hc)
      _ = L := by linear_combination L * hac
  · calc (a * u₁ t j + c * u₂ t j) + (a * u₁ ⟨t.1 + 1, ht⟩ j + c * u₂ ⟨t.1 + 1, ht⟩ j)
        = a * (u₁ t j + u₁ ⟨t.1 + 1, ht⟩ j) + c * (u₂ t j + u₂ ⟨t.1 + 1, ht⟩ j) := by ring
      _ ≤ a * ell + c * ell :=
          add_le_add (mul_le_mul_of_nonneg_left (hu₁_cap t ht j) ha)
            (mul_le_mul_of_nonneg_left (hu₂_cap t ht j) hc)
      _ = ell := by linear_combination ell * hac

/-- **Data-dimension invariance of inventory states**: two demand trajectories $\mathbf{w}_1$ and
$\mathbf{w}_2$ with identical aggregate period demands $\sum_k w_{1,t,k} = \sum_k w_{2,t,k}$
induce identical inventory states at every period. -/
theorem inventoryState_eq_of_totalDemand_eq {T r q₁ q₂ : ℕ}
    (u : Fin T → Fin r → ℝ) {w₁ : Fin T → Fin q₁ → ℝ} {w₂ : Fin T → Fin q₂ → ℝ}
    (hw : ∀ t, totalDemand w₁ t = totalDemand w₂ t) (t : Fin T) :
    inventoryState u w₁ t = inventoryState u w₂ t := by
  simp only [inventoryState_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa only [totalDemand_def] using congrArg ((∑ j : Fin r, u i j) - ·) (hw i)

/-- **Data-dimension invariance of total inventory cost**: `inventoryTotalCost` depends on the
demand trajectory solely through `totalDemand w t` in each period. -/
theorem inventoryTotalCost_eq_of_totalDemand_eq {T r q₁ q₂ : ℕ}
    (h b : Fin T → ℝ) (u : Fin T → Fin r → ℝ)
    {w₁ : Fin T → Fin q₁ → ℝ} {w₂ : Fin T → Fin q₂ → ℝ}
    (hw : ∀ t, totalDemand w₁ t = totalDemand w₂ t) :
    inventoryTotalCost h b u w₁ = inventoryTotalCost h b u w₂ := by
  simp only [inventoryTotalCost_def]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [inventoryState_eq_of_totalDemand_eq u hw t]

/-- Aggregate an $r$-supplier procurement schedule into a $1$-supplier schedule:
$U_t = \sum_{j=1}^r u_{t,j}$. -/
def aggregateOrder {T r : ℕ} (u : Fin T → Fin r → ℝ) : Fin T → Fin 1 → ℝ :=
  fun t _ ↦ ∑ j : Fin r, u t j

theorem aggregateOrder_def {T r : ℕ} (u : Fin T → Fin r → ℝ) :
    aggregateOrder u = fun t _ ↦ ∑ j : Fin r, u t j := by
  ext t j; rw [aggregateOrder]

@[simp, grind =]
theorem aggregateOrder_apply {T r : ℕ} (u : Fin T → Fin r → ℝ) (t : Fin T) (j : Fin 1) :
    aggregateOrder u t j = ∑ i : Fin r, u t i := by rw [aggregateOrder]

/-- Split a $1$-supplier procurement schedule equally across $r$ suppliers: $u_{t,j} = U_t / r$. -/
def splitOrder (r : ℕ) {T : ℕ} (U : Fin T → Fin 1 → ℝ) : Fin T → Fin r → ℝ :=
  fun t _ ↦ U t 0 / r

theorem splitOrder_def (r : ℕ) {T : ℕ} (U : Fin T → Fin 1 → ℝ) :
    splitOrder r U = fun t _ ↦ U t 0 / r := by
  ext t j; rw [splitOrder]

@[simp, grind =]
theorem splitOrder_apply (r : ℕ) {T : ℕ} (U : Fin T → Fin 1 → ℝ) (t : Fin T) (j : Fin r) :
    splitOrder r U t j = U t 0 / r := by rw [splitOrder]

/-- Aggregating an $r$-supplier schedule preserves inventory states identically. -/
@[simp, grind =]
theorem inventoryState_aggregateOrder {T r q : ℕ} (u : Fin T → Fin r → ℝ)
    (w : Fin T → Fin q → ℝ) (t : Fin T) :
    inventoryState (aggregateOrder u) w t = inventoryState u w t := by
  simp [inventoryState_def]

/-- Aggregating an $r$-supplier schedule preserves total inventory cost identically. -/
@[simp, grind =]
theorem inventoryTotalCost_aggregateOrder {T r q : ℕ} (h b : Fin T → ℝ)
    (u : Fin T → Fin r → ℝ) (w : Fin T → Fin q → ℝ) :
    inventoryTotalCost h b (aggregateOrder u) w = inventoryTotalCost h b u w := by
  simp [inventoryTotalCost_def]

/-- Equally splitting a $1$-supplier schedule across $r \ge 1$ suppliers preserves inventory
states identically. -/
theorem inventoryState_splitOrder {T r q : ℕ} (hr : 0 < r) (U : Fin T → Fin 1 → ℝ)
    (w : Fin T → Fin q → ℝ) (t : Fin T) :
    inventoryState (splitOrder r U) w t = inventoryState U w t := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  simp [inventoryState_def, mul_div_cancel₀ _ hr']

/-- Equally splitting a $1$-supplier schedule across $r \ge 1$ suppliers preserves total inventory
cost identically. -/
theorem inventoryTotalCost_splitOrder {T r q : ℕ} (hr : 0 < r) (h b : Fin T → ℝ)
    (U : Fin T → Fin 1 → ℝ) (w : Fin T → Fin q → ℝ) :
    inventoryTotalCost h b (splitOrder r U) w = inventoryTotalCost h b U w := by
  simp only [inventoryTotalCost_def, inventoryState_splitOrder hr]

/-- Any $r$-supplier schedule feasible for scaled bounds $(L / r, \ell / r)$ aggregates to a
$1$-supplier schedule feasible for $(L, \ell)$ when $r \ge 1$. -/
theorem aggregateOrder_feasible {T r : ℕ} (hr : 0 < r) {L ell : ℝ} {u : Fin T → Fin r → ℝ}
    (hu : IsInventoryFeasible (L / r) (ell / r) u) :
    IsInventoryFeasible L ell (aggregateOrder u) := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.ne'
  rw [isInventoryFeasible_def] at hu ⊢
  rcases hu with ⟨hnn, hub, hcap⟩
  refine ⟨fun t _ ↦ Finset.sum_nonneg fun j _ ↦ hnn t j, fun t _ ↦ ?_, fun t ht _ ↦ ?_⟩
  · calc ∑ j : Fin r, u t j ≤ ∑ _j : Fin r, (L / r) := Finset.sum_le_sum fun j _ ↦ hub t j
      _ = L := by simp [mul_div_cancel₀ L hr']
  · calc (∑ j : Fin r, u t j) + ∑ j : Fin r, u ⟨t.1 + 1, ht⟩ j
        = ∑ j : Fin r, (u t j + u ⟨t.1 + 1, ht⟩ j) := Finset.sum_add_distrib.symm
      _ ≤ ∑ _j : Fin r, (ell / r) := Finset.sum_le_sum fun j _ ↦ hcap t ht j
      _ = ell := by simp [mul_div_cancel₀ ell hr']

/-- Any $1$-supplier schedule feasible for $(L, \ell)$ splits equally into an $r$-supplier schedule
feasible for $(L / r, \ell / r)$. -/
theorem splitOrder_feasible (r : ℕ) {T : ℕ} {L ell : ℝ} {U : Fin T → Fin 1 → ℝ}
    (hU : IsInventoryFeasible L ell U) :
    IsInventoryFeasible (L / r) (ell / r) (splitOrder r U) := by
  rw [isInventoryFeasible_def] at hU ⊢
  rcases hU with ⟨hnn, hub, hcap⟩
  refine ⟨fun t _ ↦ div_nonneg (hnn t 0) (Nat.cast_nonneg r),
    fun t _ ↦ div_le_div_of_nonneg_right (hub t 0) (Nat.cast_nonneg r),
    fun t ht _ ↦ ?_⟩
  simpa only [splitOrder_apply, ← add_div] using
    div_le_div_of_nonneg_right (hcap t ht 0) (Nat.cast_nonneg r)

/-- Evaluate a causal (non-anticipative) $T$-stage procurement policy along covariate $x$ and
demand path $w$. -/
def evalInventoryPolicy {X : Type*} {T r q : ℕ}
    (pol : (t : Fin T) → X → (Fin t.1 → Fin q → ℝ) → Fin r → ℝ)
    (x : X) (w : Fin T → Fin q → ℝ) : Fin T → Fin r → ℝ :=
  fun t ↦ pol t x (fun i : Fin t.1 ↦ w ⟨i.1, i.2.trans t.2⟩)

theorem evalInventoryPolicy_def {X : Type*} {T r q : ℕ}
    (pol : (t : Fin T) → X → (Fin t.1 → Fin q → ℝ) → Fin r → ℝ)
    (x : X) (w : Fin T → Fin q → ℝ) :
    evalInventoryPolicy pol x w =
      fun t ↦ pol t x (fun i : Fin t.1 ↦ w ⟨i.1, i.2.trans t.2⟩) := by
  ext t j; rw [evalInventoryPolicy]

@[simp, grind =]
theorem evalInventoryPolicy_apply {X : Type*} {T r q : ℕ}
    (pol : (t : Fin T) → X → (Fin t.1 → Fin q → ℝ) → Fin r → ℝ)
    (x : X) (w : Fin T → Fin q → ℝ) (t : Fin T) :
    evalInventoryPolicy pol x w t = pol t x (fun i : Fin t.1 ↦ w ⟨i.1, i.2.trans t.2⟩) := by
  rw [evalInventoryPolicy]

private def aggregatePolicy {X : Type*} {T r q : ℕ}
    (pol : (t : Fin T) → X → (Fin t.1 → Fin q → ℝ) → Fin r → ℝ) :
    (t : Fin T) → X → (Fin t.1 → Fin q → ℝ) → Fin 1 → ℝ :=
  fun t x hist _ ↦ ∑ j : Fin r, pol t x hist j

private def splitPolicy (r : ℕ) {X : Type*} {T q : ℕ}
    (pol₁ : (t : Fin T) → X → (Fin t.1 → Fin q → ℝ) → Fin 1 → ℝ) :
    (t : Fin T) → X → (Fin t.1 → Fin q → ℝ) → Fin r → ℝ :=
  fun t x hist _ ↦ pol₁ t x hist 0 / r

private lemma evalInventoryPolicy_aggregatePolicy {X : Type*} {T r q : ℕ}
    (pol : (t : Fin T) → X → (Fin t.1 → Fin q → ℝ) → Fin r → ℝ) (x : X) (w : Fin T → Fin q → ℝ) :
    evalInventoryPolicy (aggregatePolicy pol) x w = aggregateOrder (evalInventoryPolicy pol x w) :=
  rfl

private lemma evalInventoryPolicy_splitPolicy (r : ℕ) {X : Type*} {T q : ℕ}
    (pol₁ : (t : Fin T) → X → (Fin t.1 → Fin q → ℝ) → Fin 1 → ℝ) (x : X) (w : Fin T → Fin q → ℝ) :
    evalInventoryPolicy (splitPolicy r pol₁) x w = splitOrder r (evalInventoryPolicy pol₁ x w) :=
  rfl

/-- Optimal expected $T$-stage inventory cost at covariate $x_0$ under conditional demand law $\mu$
over all causal measurable policies satisfying `IsInventoryFeasible L ell`. -/
def inventoryOptVal {X : Type*} [MeasurableSpace X] {T r q : ℕ}
    (h b : Fin T → ℝ) (L ell : ℝ) (x₀ : X)
    (μ : Measure (Fin T → Fin q → ℝ)) : ℝ :=
  sInf ((fun pol : (t : Fin T) → X → (Fin t.1 → Fin q → ℝ) → Fin r → ℝ ↦
      ∫ w, inventoryTotalCost h b (evalInventoryPolicy pol x₀ w) w ∂μ) ''
    {pol | (∀ t, Measurable (Function.uncurry (pol t))) ∧
      ∀ x w, IsInventoryFeasible L ell (evalInventoryPolicy pol x w)})

theorem inventoryOptVal_def {X : Type*} [MeasurableSpace X] {T r q : ℕ}
    (h b : Fin T → ℝ) (L ell : ℝ) (x₀ : X) (μ : Measure (Fin T → Fin q → ℝ)) :
    inventoryOptVal (r := r) h b L ell x₀ μ =
      sInf ((fun pol : (t : Fin T) → X → (Fin t.1 → Fin q → ℝ) → Fin r → ℝ ↦
          ∫ w, inventoryTotalCost h b (evalInventoryPolicy pol x₀ w) w ∂μ) ''
        {pol | (∀ t, Measurable (Function.uncurry (pol t))) ∧
          ∀ x w, IsInventoryFeasible L ell (evalInventoryPolicy pol x w)}) := by
  rw [inventoryOptVal]

/-- Integrability of the total inventory cost along any causal measurable feasible policy under any
finite conditional demand measure with integrable aggregate demands. -/
theorem integrable_inventoryTotalCost_of_feasible {X : Type*} [MeasurableSpace X] {T r q : ℕ}
    (h b : Fin T → ℝ) {L ell : ℝ} (x₀ : X)
    {μ : Measure (Fin T → Fin q → ℝ)} [IsFiniteMeasure μ]
    (hw_int : ∀ t, Integrable (fun w : Fin T → Fin q → ℝ ↦ totalDemand w t) μ)
    {pol : (t : Fin T) → X → (Fin t.1 → Fin q → ℝ) → Fin r → ℝ}
    (hpol_meas : ∀ t, Measurable (Function.uncurry (pol t)))
    (hpol_feas : ∀ w, IsInventoryFeasible L ell (evalInventoryPolicy pol x₀ w)) :
    Integrable (fun w ↦ inventoryTotalCost h b (evalInventoryPolicy pol x₀ w) w) μ := by
  have heval_meas (t : Fin T) : Measurable (fun w : Fin T → Fin q → ℝ ↦
      evalInventoryPolicy pol x₀ w t) :=
    (hpol_meas t).comp (measurable_const.prodMk
      (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _))
  have hstate_meas (t : Fin T) : Measurable (fun w ↦
      inventoryState (evalInventoryPolicy pol x₀ w) w t) :=
    Finset.measurable_sum _ fun i _ ↦
      (Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).comp (heval_meas i)).sub
        (Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).comp (measurable_pi_apply i))
  have hcost_meas : Measurable (fun w ↦
      inventoryTotalCost h b (evalInventoryPolicy pol x₀ w) w) :=
    Finset.measurable_sum _ fun t _ ↦
      (((hstate_meas t).max measurable_const).const_mul (h t)).add
        (((hstate_meas t).neg.max measurable_const).const_mul (b t))
  have hdom : Integrable (fun w : Fin T → Fin q → ℝ ↦
      (∑ t : Fin T, (|h t| + |b t|)) *
        ((T : ℝ) * ((r : ℝ) * L) + ∑ i : Fin T, |totalDemand w i|)) μ :=
    ((integrable_const _).add
      (integrable_finsetSum Finset.univ fun i _ ↦ (hw_int i).abs)).const_mul _
  refine hdom.mono' hcost_meas.aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  rw [Real.norm_eq_abs, Finset.sum_mul, inventoryTotalCost_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  have hs_bound : |inventoryState (evalInventoryPolicy pol x₀ w) w t| ≤
      (T : ℝ) * ((r : ℝ) * L) + ∑ i : Fin T, |totalDemand w i| := by
    rw [inventoryState_def]
    calc |∑ i ∈ Finset.univ.filter (· ≤ t),
            ((∑ j : Fin r, evalInventoryPolicy pol x₀ w i j) - ∑ k : Fin q, w i k)|
        ≤ ∑ i : Fin T, |(∑ j : Fin r, evalInventoryPolicy pol x₀ w i j) - totalDemand w i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _)
      _ ≤ ∑ i : Fin T, ((r : ℝ) * L + |totalDemand w i|) := by
          refine Finset.sum_le_sum fun i _ ↦ (abs_sub _ _).trans ?_
          have hfeas := (isInventoryFeasible_def L ell _).mp (hpol_feas w)
          rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hfeas.1 i j)]
          exact add_le_add_left
            (by simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hfeas.2.1 i j) _
      _ = (T : ℝ) * ((r : ℝ) * L) + ∑ i : Fin T, |totalDemand w i| := by
          rw [Finset.sum_add_distrib]; simp
  set s := inventoryState (evalInventoryPolicy pol x₀ w) w t
  have hstage : |inventoryStageCost (h t) (b t) s| ≤ (|h t| + |b t|) * |s| := by
    have hm1 : |max s 0| ≤ |s| := by
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (le_abs_self s) (abs_nonneg s)
    have hm2 : |max (-s) 0| ≤ |s| := by
      rw [abs_of_nonneg (le_max_right _ _)]; exact max_le (neg_le_abs s) (abs_nonneg s)
    rw [inventoryStageCost_def]
    calc |h t * max s 0 + b t * max (-s) 0|
        ≤ |h t| * |max s 0| + |b t| * |max (-s) 0| := by
          simpa only [abs_mul] using abs_add_le (h t * max s 0) (b t * max (-s) 0)
      _ ≤ |h t| * |s| + |b t| * |s| :=
          add_le_add (mul_le_mul_of_nonneg_left hm1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hm2 (abs_nonneg _))
      _ = (|h t| + |b t|) * |s| := (add_mul _ _ _).symm
  exact hstage.trans (mul_le_mul_of_nonneg_left hs_bound (by positivity))

/-- **Control-dimension scaling invariance**: for $r \ge 1$ suppliers, scaling the per-supplier
order bounds to $(L / r, \ell / r)$ yields the exact same optimal expected loss over causal
measurable policies as the $1$-supplier problem with bounds $(L, \ell)$. -/
theorem inventoryOptVal_scaled_eq_oneDim {X : Type*} [MeasurableSpace X] {T r q : ℕ}
    (hr : 0 < r) (h b : Fin T → ℝ) (L ell : ℝ) (x₀ : X) (μ : Measure (Fin T → Fin q → ℝ)) :
    inventoryOptVal (r := r) h b (L / r) (ell / r) x₀ μ =
      inventoryOptVal (r := 1) h b L ell x₀ μ := by
  unfold inventoryOptVal
  congr 1; ext v; simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨pol, ⟨hmeas, hfeas⟩, rfl⟩
    refine ⟨aggregatePolicy pol, ⟨fun t ↦ measurable_pi_iff.mpr fun _ ↦
      Finset.measurable_sum Finset.univ fun j _ ↦
        (measurable_pi_apply j).comp (hmeas t), fun x w ↦ ?_⟩, ?_⟩
    · rw [evalInventoryPolicy_aggregatePolicy]; exact aggregateOrder_feasible hr (hfeas x w)
    · simp only [evalInventoryPolicy_aggregatePolicy, inventoryTotalCost_aggregateOrder]
  · rintro ⟨pol₁, ⟨hmeas, hfeas⟩, rfl⟩
    refine ⟨splitPolicy r pol₁, ⟨fun t ↦ measurable_pi_iff.mpr fun _ ↦
      ((measurable_pi_apply 0).comp (hmeas t)).div_const (r : ℝ), fun x w ↦ ?_⟩, ?_⟩
    · rw [evalInventoryPolicy_splitPolicy]; exact splitOrder_feasible r (hfeas x w)
    · simp only [evalInventoryPolicy_splitPolicy, inventoryTotalCost_splitOrder hr]

end Papers.arxiv_2303_06515
