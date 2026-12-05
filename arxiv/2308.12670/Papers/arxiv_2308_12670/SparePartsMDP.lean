module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collin Drent, Melvin Drent, Geert-Jan van
   Houtum, "Optimal data pooling for shared learning in maintenance operations",
   arXiv:2308.12670 (v1), https://arxiv.org/abs/2308.12670v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2308_12670.BayesianModel
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Bayesian Spare Parts Inventory MDP, Value Convexity, and Decomposition (`arXiv:2308.12670v1`)

Formalization of the multi-warehouse Bayesian spare parts inventory MDP of Section 6, Theorem 2,
and Proposition 4
(`\label{valueConvex}`, Appendix A.5 `\label{proofConvex}` and A.6 `\label{optPolicyProof}`) of
Collin Drent, Melvin Drent, and Geert-Jan van Houtum, *Optimal data pooling for shared learning in
maintenance operations* (`arXiv:2308.12670v1`, `paper.tex`) under
standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators Topology
namespace Papers.arxiv_2308_12670

/-! ### Discrete Difference Operators and Discrete Convexity on `ℤ → ℝ` -/

/-- Forward discrete first difference $\Delta f(x) = f(x + 1) - f(x)$ on `ℤ → ℝ`. -/
def discreteDiff (f : ℤ → ℝ) (x : ℤ) : ℝ := f (x + 1) - f x
/-- Definitional equation for `discreteDiff`. -/
theorem discreteDiff_def (f : ℤ → ℝ) : discreteDiff f = fun x ↦ f (x + 1) - f x := rfl
/-- Pointwise evaluation of `discreteDiff`. -/
@[simp] theorem discreteDiff_apply (f : ℤ → ℝ) (x : ℤ) : discreteDiff f x = f (x + 1) - f x := rfl
/-- Forward discrete second difference $\Delta^2 f(x) = \Delta f(x + 1) - \Delta f(x)$. -/
def discreteSecondDiff (f : ℤ → ℝ) (x : ℤ) : ℝ := discreteDiff f (x + 1) - discreteDiff f x
/-- Definitional equation for `discreteSecondDiff`. -/
theorem discreteSecondDiff_def (f : ℤ → ℝ) :
    discreteSecondDiff f = fun x ↦ discreteDiff f (x + 1) - discreteDiff f x := rfl
/-- Pointwise evaluation of `discreteSecondDiff`. -/
@[simp] theorem discreteSecondDiff_apply (f : ℤ → ℝ) (x : ℤ) :
    discreteSecondDiff f x = discreteDiff f (x + 1) - discreteDiff f x := rfl
/-- Discrete convexity on `ℤ`: $\Delta^2 f(x) \ge 0$ for all $x \in \mathbb{Z}$. -/
def DiscreteConvex (f : ℤ → ℝ) : Prop := ∀ x : ℤ, 0 ≤ discreteSecondDiff f x
/-- Definitional characterization of `DiscreteConvex`. -/
theorem discreteConvex_def (f : ℤ → ℝ) :
    DiscreteConvex f ↔ ∀ x : ℤ, 0 ≤ discreteSecondDiff f x := Iff.rfl

private lemma step_le {g : ℤ → ℝ} {a : ℤ} {c : ℝ} (hg : ∀ y, a ≤ y → c ≤ g (y + 1) - g y)
    (x : ℤ) (hax : a ≤ x) : ∀ n : ℕ, g x + c * n ≤ g (x + n)
  | 0 => by simp
  | n + 1 => by
      have ih := step_le hg x hax n; have h1 := hg (x + n) (by omega)
      rw [show x + ((n + 1 : ℕ) : ℤ) = x + n + 1 by omega]; push_cast; linarith

/-- A function `f : ℤ → ℝ` is discretely convex iff `discreteDiff f` is monotone. -/
theorem discreteConvex_iff_monotone_discreteDiff (f : ℤ → ℝ) :
    DiscreteConvex f ↔ Monotone (discreteDiff f) := by
  refine ⟨fun hf x y hxy ↦ ?_, fun h x ↦ sub_nonneg.mpr (h (Int.le_add_one le_rfl))⟩
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hxy)
  rw [show y = x + n by omega]; simpa using step_le (fun z _ ↦ hf z) x le_rfl n

private lemma mono_Ici {f : ℤ → ℝ} {a : ℤ} (hf : ∀ y, a ≤ y → 0 ≤ discreteDiff f y)
    {x y : ℤ} (hax : a ≤ x) (hxy : x ≤ y) : f x ≤ f y := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hxy)
  rw [show y = x + n by omega]; simpa using step_le hf x hax n

private lemma anti_Iic {f : ℤ → ℝ} {b : ℤ} (hf : ∀ y, y < b → discreteDiff f y ≤ 0)
    {x y : ℤ} (hxy : x ≤ y) (hyb : y ≤ b) : f y ≤ f x := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hxy)
  have h1 := step_le (g := fun z ↦ f (-z)) (a := -b) (c := 0) (fun z hz ↦ by
    have h' := hf (-z - 1) (by omega); rw [discreteDiff_apply, show -z - 1 + 1 = -z by omega] at h'
    change 0 ≤ f (-(z + 1)) - f (-z); rw [neg_add, ← sub_eq_add_neg]; linarith) (-y) (by omega) n
  rw [show -y + n = -x by omega, neg_neg, neg_neg, zero_mul, add_zero] at h1; exact h1

private lemma abs_sub_zero_le {f : ℤ → ℝ} {B : ℝ} (hf : ∀ y, |discreteDiff f y| ≤ B) (x : ℤ) :
    |f x - f 0| ≤ B * |(x : ℝ)| := by
  have hbd (g : ℤ → ℝ) (hg : ∀ y, |discreteDiff g y| ≤ B) (n : ℕ) : |g n - g 0| ≤ B * n := by
    have h1 := step_le (g := g) (a := 0) (c := -B) (fun y _ ↦ (abs_le.mp (hg y)).1) 0 le_rfl n
    have h2 := step_le (g := fun z ↦ -g z) (a := 0) (c := -B) (fun y _ ↦ by
      have hy := (abs_le.mp (hg y)).2; rw [discreteDiff_apply] at hy
      change -B ≤ -g (y + 1) - -g y; linarith) 0 le_rfl n
    simp only [zero_add] at h1 h2; exact abs_le.mpr ⟨by linarith, by linarith⟩
  rcases Int.eq_nat_or_neg x with ⟨n, rfl | rfl⟩
  · simpa using hbd f hf n
  · simpa using hbd (fun z ↦ f (-z)) (fun y ↦ by
      rw [discreteDiff_apply, neg_add, ← sub_eq_add_neg, abs_sub_comm]
      simpa [discreteDiff_apply] using hf (-y - 1)) n

/-! ### Spare Parts Costs, Value Functions, and Order-Up-To Levels -/

/-- Single-warehouse expected direct cost
$C_i(a, x, k) = c_v (a - x) + c_h \mathbb{E}[(a - Z)^+] + c_b \mathbb{E}[(Z - a)^+]$. -/
def spareUnitDirectCost (c_v c_h c_b : ℝ) (prior : GammaPrior) (N t : ℕ) (a x : ℤ) (k : ℕ) : ℝ :=
  c_v * ((a : ℝ) - x) +
    c_h * (∫ z : ℕ, max ((a : ℝ) - z) 0 ∂posteriorPredictiveMeasure prior N t k) +
    c_b * (∫ z : ℕ, max ((z : ℝ) - a) 0 ∂posteriorPredictiveMeasure prior N t k)
/-- Definitional equation for `spareUnitDirectCost`. -/
theorem spareUnitDirectCost_def (c_v c_h c_b : ℝ) (prior : GammaPrior) (N t : ℕ) (a x : ℤ)
    (k : ℕ) : spareUnitDirectCost c_v c_h c_b prior N t a x k = c_v * ((a : ℝ) - x) +
      c_h * (∫ z : ℕ, max ((a : ℝ) - z) 0 ∂posteriorPredictiveMeasure prior N t k) +
      c_b * (∫ z : ℕ, max ((z : ℝ) - a) 0 ∂posteriorPredictiveMeasure prior N t k) := rfl
/-- Decomposition of `spareUnitDirectCost` into action-dependent cost at $x = 0$ minus $c_v x$. -/
theorem spareUnitDirectCost_eq_sub (c_v c_h c_b : ℝ) (prior : GammaPrior) (N t : ℕ) (a x : ℤ)
    (k : ℕ) : spareUnitDirectCost c_v c_h c_b prior N t a x k =
      spareUnitDirectCost c_v c_h c_b prior N t a 0 k - c_v * x := by
  rw [spareUnitDirectCost_def, spareUnitDirectCost_def]; simp only [Int.cast_zero, sub_zero]; ring
/-- Non-negativity of `spareUnitDirectCost` when $x \le a$ and cost parameters are non-negative. -/
theorem spareUnitDirectCost_nonneg {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v) (hc_h : 0 ≤ c_h)
    (hc_b : 0 ≤ c_b) (prior : GammaPrior) (N t : ℕ) {a x : ℤ} (hxa : x ≤ a) (k : ℕ) :
    0 ≤ spareUnitDirectCost c_v c_h c_b prior N t a x k := by
  rw [spareUnitDirectCost_def]
  exact add_nonneg (add_nonneg (mul_nonneg hc_v (sub_nonneg.mpr (Int.cast_le.mpr hxa)))
    (mul_nonneg hc_h (integral_nonneg fun _ ↦ le_max_right _ _)))
    (mul_nonneg hc_b (integral_nonneg fun _ ↦ le_max_right _ _))

/-- Total expected direct cost $C(\mathbf{a}, \mathbf{x}, k) = \sum_{i=1}^N C_i(a_i, x_i, k)$. -/
def spareDirectCost {N : ℕ} (c_v c_h c_b : Fin N → ℝ) (prior : GammaPrior) (t : ℕ)
    (a x : Fin N → ℤ) (k : ℕ) : ℝ :=
  ∑ i : Fin N, spareUnitDirectCost (c_v i) (c_h i) (c_b i) prior N t (a i) (x i) k
/-- Definitional equation for `spareDirectCost`. -/
theorem spareDirectCost_def {N : ℕ} (c_v c_h c_b : Fin N → ℝ) (prior : GammaPrior) (t : ℕ)
    (a x : Fin N → ℤ) (k : ℕ) : spareDirectCost c_v c_h c_b prior t a x k =
      ∑ i : Fin N, spareUnitDirectCost (c_v i) (c_h i) (c_b i) prior N t (a i) (x i) k := rfl

private abbrev sparePred (prior : GammaPrior) (N t k : ℕ) : Measure ℕ :=
  posteriorPredictiveMeasure prior N t k
private abbrev spareProd (prior : GammaPrior) (N t k : ℕ) : Measure (ℕ × ℕ) :=
  (sparePred prior N t k).prod (complementPosteriorPredictiveMeasure prior N t k)

/-- Alternative 2D MDP value function $\tilde{V}^{N,i}_t(x, k)$. -/
def spareAltValue (c_v c_h c_b : ℝ) (prior : GammaPrior) (N T t : ℕ) (x : ℤ) (k : ℕ) : ℝ :=
  if _ht : t < T then sInf {v : ℝ | ∃ a : ℤ, x ≤ a ∧
    v = spareUnitDirectCost c_v c_h c_b prior N t a x k + ∫ zk : ℕ × ℕ,
      spareAltValue c_v c_h c_b prior N T (t + 1) (a - zk.1) (k + zk.1 + zk.2)
      ∂((posteriorPredictiveMeasure prior N t k).prod
        (complementPosteriorPredictiveMeasure prior N t k))} else 0
termination_by T - t
decreasing_by omega
/-- Vanishing of `spareAltValue` at or beyond the horizon $T \le t$. -/
theorem spareAltValue_of_le (c_v c_h c_b : ℝ) (prior : GammaPrior) (N T t : ℕ) (ht : T ≤ t)
    (x : ℤ) (k : ℕ) : spareAltValue c_v c_h c_b prior N T t x k = 0 := by
  rw [spareAltValue, dite_eq_right_of_eq_false (eq_false (not_lt.mpr ht))]
/-- Terminal value $\tilde{V}^{N,i}_T(x, k) = 0$ at $t = T$. -/
@[simp] theorem spareAltValue_self (c_v c_h c_b : ℝ) (prior : GammaPrior) (N T : ℕ) (x : ℤ)
    (k : ℕ) : spareAltValue c_v c_h c_b prior N T T x k = 0 :=
  spareAltValue_of_le c_v c_h c_b prior N T T le_rfl x k
/-- Bellman optimality recursion for `spareAltValue` when $t < T$. -/
theorem spareAltValue_eq_rec (c_v c_h c_b : ℝ) (prior : GammaPrior) (N T t : ℕ) (ht : t < T)
    (x : ℤ) (k : ℕ) : spareAltValue c_v c_h c_b prior N T t x k = sInf {v : ℝ | ∃ a : ℤ, x ≤ a ∧
      v = spareUnitDirectCost c_v c_h c_b prior N t a x k + ∫ zk : ℕ × ℕ,
        spareAltValue c_v c_h c_b prior N T (t + 1) (a - zk.1) (k + zk.1 + zk.2)
        ∂((posteriorPredictiveMeasure prior N t k).prod
          (complementPosteriorPredictiveMeasure prior N t k))} := by
  rw [spareAltValue, dite_eq_left_of_eq_true (eq_true ht)]

/-- Expected cost-to-go function $G^{N,i}_t(a, k)$. -/
def spareCostToGo (c_v c_h c_b : ℝ) (prior : GammaPrior) (N T t : ℕ) (a : ℤ) (k : ℕ) : ℝ :=
  spareUnitDirectCost c_v c_h c_b prior N t a 0 k + ∫ zk : ℕ × ℕ,
    spareAltValue c_v c_h c_b prior N T (t + 1) (a - zk.1) (k + zk.1 + zk.2)
    ∂((posteriorPredictiveMeasure prior N t k).prod
      (complementPosteriorPredictiveMeasure prior N t k))
/-- Definitional equation for `spareCostToGo`. -/
theorem spareCostToGo_def (c_v c_h c_b : ℝ) (prior : GammaPrior) (N T t : ℕ) (a : ℤ) (k : ℕ) :
    spareCostToGo c_v c_h c_b prior N T t a k = spareUnitDirectCost c_v c_h c_b prior N t a 0 k +
      ∫ zk : ℕ × ℕ, spareAltValue c_v c_h c_b prior N T (t + 1) (a - zk.1) (k + zk.1 + zk.2)
      ∂((posteriorPredictiveMeasure prior N t k).prod
        (complementPosteriorPredictiveMeasure prior N t k)) := rfl
/-- At $t + 1 = T$, `spareCostToGo` reduces to `spareUnitDirectCost c_v c_h c_b prior N t a 0 k`. -/
theorem spareCostToGo_eq_of_succ_eq (c_v c_h c_b : ℝ) (prior : GammaPrior) (N T t : ℕ)
    (ht : t + 1 = T) (a : ℤ) (k : ℕ) : spareCostToGo c_v c_h c_b prior N T t a k =
      spareUnitDirectCost c_v c_h c_b prior N t a 0 k := by rw [spareCostToGo_def, ht]; simp
/-- Rewritten Bellman recursion `\label{decomposedMDP_appendix}` in terms of `spareCostToGo`. -/
theorem spareAltValue_eq_sInf_spareCostToGo (c_v c_h c_b : ℝ) (prior : GammaPrior) (N T t : ℕ)
    (ht : t < T) (x : ℤ) (k : ℕ) : spareAltValue c_v c_h c_b prior N T t x k = sInf {v : ℝ |
      ∃ a : ℤ, x ≤ a ∧ v = spareCostToGo c_v c_h c_b prior N T t a k - c_v * x} := by
  rw [spareAltValue_eq_rec c_v c_h c_b prior N T t ht x k]; congr 1; ext v
  simp only [mem_ofPred_eq]; constructor <;> rintro ⟨a, hxa, rfl⟩ <;> exact ⟨a, hxa, by
    rw [spareCostToGo_def, spareUnitDirectCost_eq_sub c_v c_h c_b prior N t a x k]; ring⟩

/-- Multi-warehouse value function $V^N_t(\mathbf{x}, k)$ (Section 6) of the spare parts MDP. -/
def spareValue {N : ℕ} (c_v c_h c_b : Fin N → ℝ) (prior : GammaPrior) (T t : ℕ)
    (x : Fin N → ℤ) (k : ℕ) : ℝ :=
  if _ht : t < T then sInf {v : ℝ | ∃ a : Fin N → ℤ, (∀ i, x i ≤ a i) ∧
    v = spareDirectCost c_v c_h c_b prior t a x k + ∫ z : Fin N → ℕ,
      spareValue c_v c_h c_b prior T (t + 1) (fun i ↦ a i - z i) (k + ∑ i : Fin N, z i)
      ∂(Measure.pi fun _ : Fin N ↦ posteriorPredictiveMeasure prior N t k)} else 0
termination_by T - t
decreasing_by omega
/-- Vanishing of `spareValue` at or beyond the horizon $T \le t$. -/
theorem spareValue_of_le {N : ℕ} (c_v c_h c_b : Fin N → ℝ) (prior : GammaPrior) (T t : ℕ)
    (ht : T ≤ t) (x : Fin N → ℤ) (k : ℕ) : spareValue c_v c_h c_b prior T t x k = 0 := by
  rw [spareValue, dite_eq_right_of_eq_false (eq_false (not_lt.mpr ht))]
/-- Terminal value $V^N_T(\mathbf{x}, k) = 0$ at $t = T$. -/
@[simp] theorem spareValue_self {N : ℕ} (c_v c_h c_b : Fin N → ℝ) (prior : GammaPrior) (T : ℕ)
    (x : Fin N → ℤ) (k : ℕ) : spareValue c_v c_h c_b prior T T x k = 0 :=
  spareValue_of_le c_v c_h c_b prior T T le_rfl x k
/-- Bellman optimality recursion for `spareValue` when $t < T$. -/
theorem spareValue_eq_rec {N : ℕ} (c_v c_h c_b : Fin N → ℝ) (prior : GammaPrior) (T t : ℕ)
    (ht : t < T) (x : Fin N → ℤ) (k : ℕ) : spareValue c_v c_h c_b prior T t x k =
      sInf {v : ℝ | ∃ a : Fin N → ℤ, (∀ i, x i ≤ a i) ∧
        v = spareDirectCost c_v c_h c_b prior t a x k + ∫ z : Fin N → ℕ,
          spareValue c_v c_h c_b prior T (t + 1) (fun i ↦ a i - z i) (k + ∑ i : Fin N, z i)
          ∂(Measure.pi fun _ : Fin N ↦ posteriorPredictiveMeasure prior N t k)} := by
  rw [spareValue, dite_eq_left_of_eq_true (eq_true ht)]

/-- Order-up-to target level $\delta_i^{(k, t)} \in \mathbb{Z}$. -/
def spareOrderUpToLevel (c_v c_h c_b : ℝ) (prior : GammaPrior) (N T t : ℕ) (k : ℕ) : ℤ :=
  @dite ℤ (∃ n : ℕ, 0 ≤ discreteDiff (fun a ↦ spareCostToGo c_v c_h c_b prior N T t a k) n)
    (Classical.propDecidable _) (fun h ↦ (Nat.find h : ℤ)) (fun _ ↦ 0)
/-- Definitional equation for `spareOrderUpToLevel`. -/
theorem spareOrderUpToLevel_def (c_v c_h c_b : ℝ) (prior : GammaPrior) (N T t : ℕ) (k : ℕ) :
    spareOrderUpToLevel c_v c_h c_b prior N T t k = @dite ℤ
      (∃ n : ℕ, 0 ≤ discreteDiff (fun a ↦ spareCostToGo c_v c_h c_b prior N T t a k) n)
      (Classical.propDecidable _) (fun h ↦ (Nat.find h : ℤ)) (fun _ ↦ 0) := rfl
/-- Non-negativity of the order-up-to target level $\delta_i^{(k, t)} \ge 0$. -/
theorem spareOrderUpToLevel_nonneg (c_v c_h c_b : ℝ) (prior : GammaPrior) (N T t : ℕ) (k : ℕ) :
    0 ≤ spareOrderUpToLevel c_v c_h c_b prior N T t k := by
  rw [spareOrderUpToLevel_def]; split_ifs
  exacts [Int.natCast_nonneg _, le_rfl]

/-! ### Difference Formulas, Order-Up-To Optimality, and Value Convexity (Proposition 4) -/

private lemma discreteDiff_posPart_integrals (prior : GammaPrior) (N t k : ℕ) (a : ℤ) :
    ((∫ z : ℕ, max (((a + 1 : ℤ) : ℝ) - z) 0 ∂sparePred prior N t k) -
      ∫ z : ℕ, max ((a : ℝ) - z) 0 ∂sparePred prior N t k =
        1 - (sparePred prior N t k).real {z : ℕ | a < z}) ∧
    ((∫ z : ℕ, max ((z : ℝ) - ((a + 1 : ℤ) : ℝ)) 0 ∂sparePred prior N t k) -
      ∫ z : ℕ, max ((z : ℝ) - a) 0 ∂sparePred prior N t k =
        -(sparePred prior N t k).real {z : ℕ | a < z}) := by
  have hint (b : ℤ) (s : ℝ) :
      Integrable (fun z : ℕ ↦ max (s * ((b : ℝ) - z)) 0) (sparePred prior N t k) :=
    integrable_of_abs_le_linear_posteriorPredictiveMeasure prior N t k ⟨|s| * |(b : ℝ)|, |s|,
      fun z ↦ by
        rw [abs_of_nonneg (le_max_right _ _), max_le_iff]; refine ⟨(le_abs_self _).trans ?_,
          by positivity⟩; rw [abs_mul]; exact (mul_le_mul_of_nonneg_left
            (by simpa using abs_sub (b : ℝ) z) (abs_nonneg _)).trans_eq (by ring)⟩
  have hi (b : ℤ) := hint b 1; have bi (b : ℤ) := hint b (-1)
  simp only [one_mul, neg_one_mul, neg_sub] at hi bi; refine ⟨?_, ?_⟩
  · rw [← integral_sub (hi (a + 1)) (hi a), show (fun z : ℕ ↦ max (((a + 1 : ℤ) : ℝ) - z) 0 -
        max ((a : ℝ) - z) 0) = ({z : ℕ | (z : ℤ) ≤ a}).indicator 1 from funext fun z ↦ by
        rw [Set.indicator_apply]; split_ifs with hz <;> rw [mem_ofPred_eq] at hz
        · have : (z : ℝ) ≤ a := by exact_mod_cast hz
          rw [Pi.one_apply, max_eq_left (by push_cast; linarith), max_eq_left (by linarith)]
          push_cast; ring
        · have : (a : ℝ) + 1 ≤ z := by exact_mod_cast Int.add_one_le_of_lt (not_le.mp hz)
          rw [max_eq_right (by push_cast; linarith), max_eq_right (by linarith), sub_zero],
      integral_indicator_one MeasurableSet.of_discrete, show {z : ℕ | (z : ℤ) ≤ a} =
        ({z : ℕ | a < z})ᶜ from Set.ext fun _ ↦ by simp [not_lt],
      measureReal_compl MeasurableSet.of_discrete, probReal_univ]
  · rw [← integral_sub (bi (a + 1)) (bi a), show (fun z : ℕ ↦ max ((z : ℝ) - ((a + 1 : ℤ) : ℝ)) 0
        - max ((z : ℝ) - a) 0) = fun z ↦ -({z' : ℕ | a < z'}).indicator 1 z from funext fun z ↦ by
        rw [Set.indicator_apply]; split_ifs with hz <;> rw [mem_ofPred_eq] at hz
        · have : (a : ℝ) + 1 ≤ z := by exact_mod_cast Int.add_one_le_of_lt hz
          rw [Pi.one_apply, max_eq_left (by push_cast; linarith), max_eq_left (by linarith)]
          push_cast; ring
        · have : (z : ℝ) ≤ a := by exact_mod_cast not_lt.mp hz
          rw [max_eq_right (by push_cast; linarith), max_eq_right (by linarith),
            sub_zero, neg_zero],
      integral_neg, integral_indicator_one MeasurableSet.of_discrete]

private lemma tendsto_tail (prior : GammaPrior) (N t k : ℕ) : Filter.Tendsto
    (fun n : ℕ ↦ (sparePred prior N t k).real {z : ℕ | (n : ℤ) < z}) Filter.atTop (nhds 0) := by
  have htend := tendsto_measure_iInter_atTop (μ := sparePred prior N t k)
    (s := fun n : ℕ ↦ {z : ℕ | (n : ℤ) < z}) (fun _ ↦ MeasurableSet.of_discrete.nullMeasurableSet)
    (fun _ _ hn _ hz ↦ by simp only [mem_ofPred_eq] at hz ⊢; omega)
    ⟨0, measure_ne_top (sparePred prior N t k) _⟩
  rw [show (⋂ n : ℕ, {z : ℕ | (n : ℤ) < z}) = ∅ from Set.ext fun z ↦ by
    simpa [mem_iInter, mem_empty_iff_false, iff_false, not_forall, mem_ofPred_eq, not_lt] using
      ⟨z, le_rfl⟩, measure_empty] at htend
  simpa only [measureReal_def, Function.comp_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp htend

private lemma integrable_spareAltValue_prod_of_growth (c_v c_h c_b : ℝ) (prior : GammaPrior)
    (N T t s : ℕ) (a : ℤ) (k : ℕ) (hgrowth : ∃ A B C : ℝ, ∀ (y : ℤ) (m : ℕ),
      |spareAltValue c_v c_h c_b prior N T s y m| ≤ A + B * |(y : ℝ)| + C * m) :
    Integrable (fun zk : ℕ × ℕ ↦ spareAltValue c_v c_h c_b prior N T s (a - zk.1) (k + zk.1 + zk.2))
      (spareProd prior N t k) := by
  obtain ⟨A, B, C, hABC⟩ := hgrowth
  refine integrable_prod_of_abs_le_linear_posteriorPredictiveMeasure prior N t k
    ⟨A + max B 0 * |(a : ℝ)| + max C 0 * k, max B 0 + max C 0, max C 0, fun z m ↦ ?_⟩
  have h1 := hABC (a - z) (k + z + m)
  have hB := (mul_le_mul_of_nonneg_right (le_max_left B 0) (abs_nonneg ((a - z : ℤ) : ℝ))).trans
    (mul_le_mul_of_nonneg_left (by push_cast; simpa using abs_sub (a : ℝ) z) (le_max_right B 0))
  have hC : C * ((k + z + m : ℕ) : ℝ) ≤ max C 0 * ((k : ℝ) + z + m) :=
    (show ((k + z + m : ℕ) : ℝ) = k + z + m by push_cast; ring) ▸
      mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)
  linarith

private lemma discreteDiff_spareCostToGo_of_growth (c_v c_h c_b : ℝ) (prior : GammaPrior)
    (N T t : ℕ) (a : ℤ) (k : ℕ) (hgrowth : ∃ A B C : ℝ, ∀ (y : ℤ) (m : ℕ),
      |spareAltValue c_v c_h c_b prior N T (t + 1) y m| ≤ A + B * |(y : ℝ)| + C * m) :
    discreteDiff (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k) a = c_v + c_h -
      (c_h + c_b) * (sparePred prior N t k).real {z : ℕ | a < z} +
      ∫ zk : ℕ × ℕ, discreteDiff (fun y ↦ spareAltValue c_v c_h c_b prior N T (t + 1) y
        (k + zk.1 + zk.2)) (a - zk.1) ∂spareProd prior N t k := by
  rw [discreteDiff_apply, spareCostToGo_def, spareCostToGo_def,
    spareUnitDirectCost_def, spareUnitDirectCost_def]
  have hcont : (∫ zk : ℕ × ℕ, spareAltValue c_v c_h c_b prior N T (t + 1) ((a + 1 : ℤ) - zk.1)
        (k + zk.1 + zk.2) ∂spareProd prior N t k) -
      (∫ zk : ℕ × ℕ, spareAltValue c_v c_h c_b prior N T (t + 1) (a - zk.1)
        (k + zk.1 + zk.2) ∂spareProd prior N t k) =
      ∫ zk : ℕ × ℕ, discreteDiff (fun y ↦ spareAltValue c_v c_h c_b prior N T (t + 1) y
        (k + zk.1 + zk.2)) (a - zk.1) ∂spareProd prior N t k := by
    rw [← integral_sub
      (integrable_spareAltValue_prod_of_growth c_v c_h c_b prior N T t (t + 1) (a + 1) k hgrowth)
      (integrable_spareAltValue_prod_of_growth c_v c_h c_b prior N T t (t + 1) a k hgrowth)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun zk ↦ by
      dsimp only; rw [discreteDiff_apply, show (a + 1 : ℤ) - zk.1 = (a - zk.1) + 1 by ring])
  obtain ⟨hhold, hback⟩ := discreteDiff_posPart_integrals prior N t k a
  simp only [Int.cast_zero, sub_zero]
  linear_combination (by push_cast; ring : c_v * ((a + 1 : ℤ) : ℝ) - c_v * a = c_v) +
    c_h * hhold + c_b * hback + hcont

private def SpareAltInv (c_v c_h c_b : ℝ) (prior : GammaPrior) (N T t : ℕ) : Prop :=
  (∀ (x : ℤ) (k : ℕ), 0 ≤ spareAltValue c_v c_h c_b prior N T t x k) ∧
  (∃ A B C : ℝ, ∀ (x : ℤ) (m : ℕ),
    |spareAltValue c_v c_h c_b prior N T t x m| ≤ A + B * |(x : ℝ)| + C * m) ∧
  (∀ k : ℕ, DiscreteConvex (fun x ↦ spareAltValue c_v c_h c_b prior N T t x k)) ∧
  (∀ (x : ℤ) (k : ℕ), -c_v ≤ discreteDiff (fun x' ↦ spareAltValue c_v c_h c_b prior N T t x' k) x) ∧
  (∀ (x : ℤ) (k : ℕ), discreteDiff (fun x' ↦ spareAltValue c_v c_h c_b prior N T t x' k) x ≤
    ((T - t : ℕ) : ℝ) * c_h) ∧
  (t < T → ∀ (x : ℤ) (k : ℕ), x < 0 →
    discreteDiff (fun x' ↦ spareAltValue c_v c_h c_b prior N T t x' k) x = -c_v)

private lemma integrable_diff_of_inv {c_v c_h c_b : ℝ} (prior : GammaPrior) (N T t s : ℕ)
    (a : ℤ) (k : ℕ) (h : SpareAltInv c_v c_h c_b prior N T s) :
    Integrable (fun zk : ℕ × ℕ ↦ discreteDiff (fun y ↦
      spareAltValue c_v c_h c_b prior N T s y (k + zk.1 + zk.2)) (a - zk.1))
      (spareProd prior N t k) :=
  integrable_prod_of_abs_le_linear_posteriorPredictiveMeasure prior N t k
    ⟨max c_v (((T - s : ℕ) : ℝ) * c_h), 0, 0, fun z m ↦ by
      simp only [zero_mul, add_zero]
      have h1 := h.2.2.2.1 (a - z) (k + z + m); have h2 := h.2.2.2.2.1 (a - z) (k + z + m)
      exact abs_le.mpr ⟨by linarith [le_max_left c_v (((T - s : ℕ) : ℝ) * c_h)],
        by linarith [le_max_right c_v (((T - s : ℕ) : ℝ) * c_h)]⟩⟩

private lemma discreteSecondDiff_spareCostToGo_of_inv {c_v c_h c_b : ℝ} (prior : GammaPrior)
    (N T t : ℕ) (a : ℤ) (k : ℕ) (ih : SpareAltInv c_v c_h c_b prior N T (t + 1)) :
    discreteSecondDiff (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k) a =
      (c_h + c_b) * (sparePred prior N t k).real {z : ℕ | (z : ℤ) = a + 1} +
        ∫ zk : ℕ × ℕ, discreteSecondDiff (fun y ↦
          spareAltValue c_v c_h c_b prior N T (t + 1) y (k + zk.1 + zk.2)) (a - zk.1)
          ∂spareProd prior N t k := by
  rw [discreteSecondDiff_apply,
    discreteDiff_spareCostToGo_of_growth c_v c_h c_b prior N T t (a + 1) k ih.2.1,
    discreteDiff_spareCostToGo_of_growth c_v c_h c_b prior N T t a k ih.2.1]
  have hcont : (∫ zk : ℕ × ℕ, discreteDiff (fun y ↦ spareAltValue c_v c_h c_b prior N T (t + 1) y
        (k + zk.1 + zk.2)) ((a + 1 : ℤ) - zk.1) ∂spareProd prior N t k) -
      (∫ zk : ℕ × ℕ, discreteDiff (fun y ↦ spareAltValue c_v c_h c_b prior N T (t + 1) y
        (k + zk.1 + zk.2)) (a - zk.1) ∂spareProd prior N t k) =
      ∫ zk : ℕ × ℕ, discreteSecondDiff (fun y ↦ spareAltValue c_v c_h c_b prior N T (t + 1) y
        (k + zk.1 + zk.2)) (a - zk.1) ∂spareProd prior N t k := by
    rw [← integral_sub (integrable_diff_of_inv prior N T t (t + 1) (a + 1) k ih)
      (integrable_diff_of_inv prior N T t (t + 1) a k ih)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun zk ↦ by
      dsimp only; rw [discreteSecondDiff_apply, show (a + 1 : ℤ) - zk.1 = (a - zk.1) + 1 by ring])
  have hmeas : (sparePred prior N t k).real {z : ℕ | a < z} -
      (sparePred prior N t k).real {z : ℕ | a + 1 < z} =
      (sparePred prior N t k).real {z : ℕ | (z : ℤ) = a + 1} := by
    rw [show {z : ℕ | a < z} = {z : ℕ | (z : ℤ) = a + 1} ∪ {z : ℕ | a + 1 < z} from
        Set.ext fun z ↦ by simp only [mem_ofPred_eq, mem_union]; omega,
      measureReal_union (Set.disjoint_left.mpr fun z h1 h2 ↦ by
        simp only [mem_ofPred_eq] at h1 h2; omega) MeasurableSet.of_discrete]; ring
  linear_combination (c_h + c_b) * hmeas + hcont

private lemma diff_neg_of_inv {c_v c_h c_b : ℝ} (prior : GammaPrior) (N T t : ℕ) (ht : t < T)
    {a : ℤ} (ha : a < 0) (k : ℕ) (ih : SpareAltInv c_v c_h c_b prior N T (t + 1)) :
    discreteDiff (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k) a =
      if t + 1 = T then c_v - c_b else -c_b := by
  rw [discreteDiff_spareCostToGo_of_growth c_v c_h c_b prior N T t a k ih.2.1,
    show {z : ℕ | a < z} = Set.univ from Set.ext fun z ↦ by
      simp only [mem_ofPred_eq, mem_univ, iff_true]; omega, probReal_univ]
  split_ifs with heq
  · simp [heq]; ring
  · rw [integral_congr_ae (Filter.Eventually.of_forall fun zk : ℕ × ℕ ↦
        ih.2.2.2.2.2 (by omega) (a - zk.1) (k + zk.1 + zk.2) (by omega)),
      integral_const, probReal_univ, one_smul]; ring

private lemma nonneg_diff_iff_of_inv {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h)
    (hc_vb : c_v < c_b) (prior : GammaPrior) (N T t : ℕ) (ht : t < T) (a : ℤ) (k : ℕ)
    (ih : SpareAltInv c_v c_h c_b prior N T (t + 1)) :
    (DiscreteConvex (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k)) ∧
    (∃ n : ℕ, 0 < discreteDiff (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k) n) ∧
    (0 ≤ discreteDiff (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k) a ↔
      spareOrderUpToLevel c_v c_h c_b prior N T t k ≤ a) := by
  set G := fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k
  have hconv : DiscreteConvex G := fun y ↦ by
    rw [discreteSecondDiff_spareCostToGo_of_inv prior N T t y k ih]
    exact add_nonneg (mul_nonneg (by linarith) measureReal_nonneg)
      (integral_nonneg fun zk ↦ ih.2.2.1 (k + zk.1 + zk.2) (y - zk.1))
  have hcb : 0 < c_h + c_b := by linarith
  obtain ⟨n₀, hn₀⟩ :=
    ((tendsto_tail prior N t k).eventually (gt_mem_nhds (div_pos hc_h hcb))).exists
  have hpos : ∃ n : ℕ, 0 < discreteDiff G n := ⟨n₀, by
    rw [discreteDiff_spareCostToGo_of_growth c_v c_h c_b prior N T t n₀ k ih.2.1]
    have hle := integral_mono (integrable_const (-c_v)) (integrable_diff_of_inv prior N T t
      (t + 1) n₀ k ih) (fun zk ↦ ih.2.2.2.1 (n₀ - zk.1) (k + zk.1 + zk.2))
    simp only [integral_const, probReal_univ, one_smul] at hle
    have hmul := (mul_lt_mul_of_pos_left hn₀ hcb).trans_eq (mul_div_cancel₀ c_h hcb.ne')
    linarith⟩
  have hex : ∃ n : ℕ, 0 ≤ discreteDiff G n := ⟨hpos.choose, hpos.choose_spec.le⟩
  refine ⟨hconv, hpos, ?_⟩; rw [spareOrderUpToLevel_def, dite_eq_left_of_eq_true (eq_true hex)]
  refine ⟨fun ha ↦ ?_, fun hle ↦
    le_trans (Nat.find_spec hex) ((discreteConvex_iff_monotone_discreteDiff _).mp hconv hle)⟩
  by_contra hlt; rw [not_le] at hlt; by_cases ha0 : a < 0
  · rw [diff_neg_of_inv prior N T t ht ha0 k ih] at ha; split_ifs at ha <;> linarith
  · exact Nat.find_min hex (by omega) ((Int.toNat_of_nonneg (not_lt.mp ha0)) ▸ ha)

private lemma isMin_of_inv {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h) (hc_vb : c_v < c_b)
    (prior : GammaPrior) (N T t : ℕ) (ht : t < T) (a : ℤ) (k : ℕ)
    (ih : SpareAltInv c_v c_h c_b prior N T (t + 1)) :
    spareCostToGo c_v c_h c_b prior N T t (spareOrderUpToLevel c_v c_h c_b prior N T t k) k ≤
      spareCostToGo c_v c_h c_b prior N T t a k := by
  have hiff z := (nonneg_diff_iff_of_inv hc_v hc_h hc_vb prior N T t ht z k ih).2.2
  by_cases hle : spareOrderUpToLevel c_v c_h c_b prior N T t k ≤ a
  · exact mono_Ici (fun z hz ↦ (hiff z).mpr hz) le_rfl hle
  · exact anti_Iic (fun z hz ↦ le_of_not_ge fun h0 ↦ hz.not_ge ((hiff z).mp h0))
      (le_of_not_ge hle) le_rfl

private lemma piecewise_of_inv {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h)
    (hc_vb : c_v < c_b) (prior : GammaPrior) (N T t : ℕ) (ht : t < T) (x : ℤ) (k : ℕ)
    (ih : SpareAltInv c_v c_h c_b prior N T (t + 1)) :
    (spareAltValue c_v c_h c_b prior N T t x k =
      if x ≤ spareOrderUpToLevel c_v c_h c_b prior N T t k then
        spareCostToGo c_v c_h c_b prior N T t (spareOrderUpToLevel c_v c_h c_b prior N T t k) k -
          c_v * x
      else spareCostToGo c_v c_h c_b prior N T t x k - c_v * x) ∧
    (discreteDiff (fun x' ↦ spareAltValue c_v c_h c_b prior N T t x' k) x =
      if x < spareOrderUpToLevel c_v c_h c_b prior N T t k then -c_v
      else discreteDiff (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k) x - c_v) := by
  set δ := spareOrderUpToLevel c_v c_h c_b prior N T t k
  set G := fun a ↦ spareCostToGo c_v c_h c_b prior N T t a k
  have hp (y : ℤ) : spareAltValue c_v c_h c_b prior N T t y k =
      if y ≤ δ then G δ - c_v * y else G y - c_v * y := by
    have hmin a := isMin_of_inv hc_v hc_h hc_vb prior N T t ht a k ih
    rw [spareAltValue_eq_sInf_spareCostToGo c_v c_h c_b prior N T t ht y k]
    have hbdd : BddBelow {v : ℝ | ∃ a : ℤ, y ≤ a ∧ v = G a - c_v * y} :=
      ⟨_, fun _ ⟨a, _, hv⟩ ↦ hv ▸ sub_le_sub_right (hmin a) _⟩
    split_ifs with hy
    · exact le_antisymm (csInf_le hbdd ⟨δ, hy, rfl⟩)
        (le_csInf ⟨_, ⟨δ, hy, rfl⟩⟩ fun _ ⟨a, _, hv⟩ ↦ hv ▸ sub_le_sub_right (hmin a) _)
    · exact le_antisymm (csInf_le hbdd ⟨y, le_rfl, rfl⟩) (le_csInf ⟨_, ⟨y, le_rfl, rfl⟩⟩
        fun _ ⟨a, hya, hv⟩ ↦ hv ▸ sub_le_sub_right (mono_Ici (fun z hz ↦
          ((nonneg_diff_iff_of_inv hc_v hc_h hc_vb prior N T t ht z k ih).2.2).mpr hz)
          (le_of_not_ge hy) hya) _)
  refine ⟨hp x, ?_⟩; rw [discreteDiff_apply, hp (x + 1), hp x]
  by_cases hx : x < δ
  · simp only [hx, show x + 1 ≤ δ from hx, hx.le, ↓reduceIte]; push_cast; ring
  · simp only [hx, show ¬ (x + 1 ≤ δ) by omega, ↓reduceIte, discreteDiff_apply]
    split_ifs with h0
    · rw [show δ = x by omega]; push_cast; ring
    · push_cast; ring

private lemma integrable_and_integral_lin_spareProd (prior : GammaPrior) (N t m : ℕ) (a b c : ℝ) :
    Integrable (fun zk : ℕ × ℕ ↦ (a + b * zk.1) + c * zk.2) (spareProd prior N t m) ∧
    (∫ zk : ℕ × ℕ, ((a + b * zk.1) + c * zk.2) ∂spareProd prior N t m) =
      a + b * (posteriorAlpha prior m / posteriorBeta prior N t) +
        c * (((N - 1 : ℕ) : ℝ) * posteriorAlpha prior m / posteriorBeta prior N t) := by
  let μ := sparePred prior N t m; let ν := complementPosteriorPredictiveMeasure prior N t m
  have hfz : Integrable (fun zk : ℕ × ℕ ↦ (zk.1 : ℝ)) (μ.prod ν) :=
    (measurePreserving_fst (μ := μ) (ν := ν)).integrable_comp_of_integrable
      (g := (Nat.cast : ℕ → ℝ)) (integrable_of_abs_le_linear_posteriorPredictiveMeasure
        prior N t m ⟨0, 1, fun _ ↦ by simp⟩)
  have hfk : Integrable (fun zk : ℕ × ℕ ↦ (zk.2 : ℝ)) (μ.prod ν) :=
    (measurePreserving_snd (μ := μ) (ν := ν)).integrable_comp_of_integrable
      (g := (Nat.cast : ℕ → ℝ)) (integrable_of_abs_le_linear_negativeBinomialMeasure
        (mul_nonneg (Nat.cast_nonneg (N - 1)) (posteriorAlpha_pos prior m).le)
        (posteriorSuccessProb_pos prior N t) (posteriorSuccessProb_le_one prior N t)
        ⟨0, 1, fun _ ↦ by simp⟩)
  have ha := integrable_const (μ := μ.prod ν) a
  have h1 := integral_add ha (hfz.const_mul b)
  have h2 := integral_add (ha.add (hfz.const_mul b)) (hfk.const_mul c)
  refine ⟨(ha.add (hfz.const_mul b)).add (hfk.const_mul c), ?_⟩
  dsimp only [Pi.add_apply] at h1 h2; rw [h2, h1]
  simp only [integral_const, probReal_univ, one_smul, integral_const_mul]
  rw [integral_prod _ hfz, show (fun z : ℕ ↦ ∫ _ : ℕ, (z : ℝ) ∂ν) = fun z : ℕ ↦ (z : ℝ) from
      funext fun _ ↦ by simp [probReal_univ], integral_natCast_posteriorPredictiveMeasure,
    integral_prod_symm _ hfk, show (fun k' : ℕ ↦ ∫ _ : ℕ, (k' : ℝ) ∂μ) = fun k' : ℕ ↦ (k' : ℝ)
      from funext fun _ ↦ by simp [probReal_univ],
    integral_natCast_complementPosteriorPredictiveMeasure]

private lemma spareAltValue_inv {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h)
    (hc_vb : c_v < c_b) (prior : GammaPrior) (N T : ℕ) :
    ∀ rem t : ℕ, t ≤ T → T - t = rem → SpareAltInv c_v c_h c_b prior N T t
  | 0, t, ht, hrem => by
      have htT : t = T := by omega
      subst htT
      exact ⟨fun _ _ ↦ by simp, ⟨0, 0, 0, fun _ _ ↦ by simp⟩, fun _ x ↦ by simp,
        fun _ _ ↦ by simpa using hc_v, fun _ _ ↦ by simp, fun hlt ↦ hlt.false.elim⟩
  | rem + 1, t, ht, hrem => by
      have ht_lt : t < T := by omega
      have ih := spareAltValue_inv hc_v hc_h hc_vb prior N T rem (t + 1) (by omega) (by omega)
      have hc_b : 0 ≤ c_b := by linarith
      have hiff a k := nonneg_diff_iff_of_inv hc_v hc_h hc_vb prior N T t ht_lt a k ih
      have hdiff x k := (piecewise_of_inv hc_v hc_h hc_vb prior N T t ht_lt x k ih).2
      have hnonneg x k : 0 ≤ spareAltValue c_v c_h c_b prior N T t x k :=
        (spareAltValue_eq_rec c_v c_h c_b prior N T t ht_lt x k) ▸ Real.sInf_nonneg fun _
          ⟨a, hxa, hv⟩ ↦ hv ▸ add_nonneg (spareUnitDirectCost_nonneg hc_v hc_h.le hc_b prior N t
            hxa k) (integral_nonneg fun _ ↦ ih.1 _ _)
      have hdl x k : -c_v ≤ discreteDiff (fun x' ↦ spareAltValue c_v c_h c_b prior N T t x' k) x :=
        by rw [hdiff x k]; split_ifs with hx; exacts [le_rfl,
          by linarith [(hiff x k).2.2.mpr (not_lt.mp hx)]]
      have hdu x k : discreteDiff (fun x' ↦ spareAltValue c_v c_h c_b prior N T t x' k) x ≤
          ((T - t : ℕ) : ℝ) * c_h := by
        rw [hdiff x k]; split_ifs with hx
        · linarith [mul_nonneg (Nat.cast_nonneg (T - t)) hc_h.le]
        · rw [discreteDiff_spareCostToGo_of_growth c_v c_h c_b prior N T t x k ih.2.1,
            show ((T - t : ℕ) : ℝ) = ((T - (t + 1) : ℕ) : ℝ) + 1 by
              rw [show T - t = (T - (t + 1)) + 1 by omega]; push_cast; ring]
          have hprob := mul_nonneg (by linarith : 0 ≤ c_h + c_b) (measureReal_nonneg
            (μ := sparePred prior N t k) (s := {z : ℕ | x < z}))
          have hint := integral_mono (integrable_diff_of_inv prior N T t (t + 1) x k ih)
            (integrable_const (((T - (t + 1) : ℕ) : ℝ) * c_h))
            (fun zk ↦ ih.2.2.2.2.1 (x - zk.1) (k + zk.1 + zk.2))
          simp only [integral_const, probReal_univ, one_smul] at hint; linarith
      refine ⟨hnonneg, ?_, fun k ↦ (discreteConvex_iff_monotone_discreteDiff _).mpr fun x y hxy ↦ by
          rw [hdiff x k, hdiff y k]; split_ifs with hx hy hy
          · exact le_rfl
          · simpa using sub_le_sub_right ((hiff y k).2.2.mpr (not_lt.mp hy)) c_v
          · omega
          · exact sub_le_sub_right ((discreteConvex_iff_monotone_discreteDiff _).mp
              (hiff x k).1 hxy) c_v,
        hdl, hdu, fun _ x k hx ↦ by rw [hdiff x k]; exact ite_eq_left_iff.mpr fun hnot ↦
          (hnot (lt_of_lt_of_le hx (spareOrderUpToLevel_nonneg c_v c_h c_b prior N T t k))).elim⟩
      obtain ⟨A₁, B₁, C₁, hABC₁⟩ := ih.2.1
      let A₂ := max A₁ 0; let B₂ := max B₁ 0; let C₂ := max C₁ 0
      let K₀ := c_b + B₂ + C₂ + C₂ * N; let B := max c_v (((T - t : ℕ) : ℝ) * c_h)
      refine ⟨A₂ + K₀ * (prior.alpha₀ / posteriorBeta prior N t), B,
        C₂ + K₀ / posteriorBeta prior N t, fun x m ↦ ?_⟩
      obtain ⟨hlin_int, hlin_eq⟩ := integrable_and_integral_lin_spareProd
        prior N t m (A₂ + C₂ * m) (B₂ + C₂) C₂
      have hsInf_le : spareAltValue c_v c_h c_b prior N T t 0 m ≤
          spareUnitDirectCost c_v c_h c_b prior N t 0 0 m + ∫ zk : ℕ × ℕ,
            spareAltValue c_v c_h c_b prior N T (t + 1) (0 - zk.1) (m + zk.1 + zk.2)
            ∂spareProd prior N t m :=
        (spareAltValue_eq_rec c_v c_h c_b prior N T t ht_lt 0 m) ▸ csInf_le ⟨0, fun _ ⟨a, ha, hv⟩ ↦
          hv ▸ add_nonneg (spareUnitDirectCost_nonneg hc_v hc_h.le hc_b prior N t ha m)
            (integral_nonneg fun _ ↦ ih.1 _ _)⟩ ⟨0, le_rfl, rfl⟩
      have hdir0 : spareUnitDirectCost c_v c_h c_b prior N t 0 0 m =
          c_b * (posteriorAlpha prior m / posteriorBeta prior N t) := by
        rw [spareUnitDirectCost_def]; simp only [Int.cast_zero, sub_zero, mul_zero, zero_add]
        rw [show (fun z : ℕ ↦ max ((0 : ℝ) - z) 0) = fun _ ↦ 0 from funext fun _ ↦ by simp,
          integral_zero, show (fun z : ℕ ↦ max (z : ℝ) 0) = fun z : ℕ ↦ (z : ℝ) from funext
            fun _ ↦ by simp, integral_natCast_posteriorPredictiveMeasure]; ring
      have hcont_le := (integral_mono
        (integrable_spareAltValue_prod_of_growth c_v c_h c_b prior N T t (t + 1) 0 m ih.2.1)
        hlin_int fun zk ↦ by
          have h1 := (le_abs_self _).trans (hABC₁ (0 - zk.1) (m + zk.1 + zk.2))
          rw [show |((0 - (zk.1 : ℤ) : ℤ) : ℝ)| = zk.1 by simp,
            show ((m + zk.1 + zk.2 : ℕ) : ℝ) = m + zk.1 + zk.2 by push_cast; ring] at h1
          have hB := mul_le_mul_of_nonneg_right (le_max_left B₁ 0) (Nat.cast_nonneg zk.1)
          have hC := mul_le_mul_of_nonneg_right (le_max_left C₁ 0)
            (by positivity : (0 : ℝ) ≤ m + zk.1 + zk.2)
          dsimp only; linarith [le_max_left A₁ 0]).trans_eq hlin_eq
      have hN1 : C₂ * (((N - 1 : ℕ) : ℝ) * posteriorAlpha prior m / posteriorBeta prior N t) ≤
          C₂ * ((N : ℝ) * (posteriorAlpha prior m / posteriorBeta prior N t)) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.sub_le N 1) (div_nonneg (posteriorAlpha_pos prior m).le
            (posteriorBeta_pos prior N t).le)) (le_max_right C₁ 0)
      have hsplit : K₀ * (posteriorAlpha prior m / posteriorBeta prior N t) =
          K₀ * (prior.alpha₀ / posteriorBeta prior N t) + (K₀ / posteriorBeta prior N t) * m :=
        by rw [posteriorAlpha_def]; ring
      have hsub_x := abs_sub_zero_le (B := B)
        (f := fun x' ↦ spareAltValue c_v c_h c_b prior N T t x' m) (fun y ↦ abs_le.mpr ⟨by
          linarith [hdl y m, le_max_left c_v (((T - t : ℕ) : ℝ) * c_h)],
          by linarith [hdu y m, le_max_right c_v (((T - t : ℕ) : ℝ) * c_h)]⟩) x
      have h1 := abs_add_le (spareAltValue c_v c_h c_b prior N T t x m -
        spareAltValue c_v c_h c_b prior N T t 0 m) (spareAltValue c_v c_h c_b prior N T t 0 m)
      rw [sub_add_cancel, abs_of_nonneg (hnonneg 0 m)] at h1; linarith

/-- Non-negativity $\tilde{V}^{N,i}_t(x, k) \ge 0$ for all $t, x, k$. -/
theorem spareAltValue_nonneg {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h) (hc_vb : c_v < c_b)
    (prior : GammaPrior) (N T t : ℕ) (x : ℤ) (k : ℕ) :
    0 ≤ spareAltValue c_v c_h c_b prior N T t x k :=
  if ht : t ≤ T then (spareAltValue_inv hc_v hc_h hc_vb prior N T (T - t) t ht rfl).1 x k
  else by rw [spareAltValue_of_le c_v c_h c_b prior N T t (le_of_not_ge ht) x k]

/-- Uniform linear growth bound $|\tilde{V}^{N,i}_t(x, m)| \le A + B |x| + C m$ for fixed $t$. -/
theorem spareAltValue_linear_growth {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h)
    (hc_vb : c_v < c_b) (prior : GammaPrior) (N T t : ℕ) : ∃ A B C : ℝ, ∀ (x : ℤ) (m : ℕ),
      |spareAltValue c_v c_h c_b prior N T t x m| ≤ A + B * |(x : ℝ)| + C * m :=
  if ht : t ≤ T then (spareAltValue_inv hc_v hc_h hc_vb prior N T (T - t) t ht rfl).2.1
  else ⟨0, 0, 0, fun x m ↦ by simp [spareAltValue_of_le c_v c_h c_b prior N T t (le_of_not_ge ht)]⟩

/-- Integrability of `spareAltValue ... s (a - zk.1) (k + zk.1 + zk.2)` against `(Z, K)`. -/
theorem integrable_spareAltValue_prod {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h)
    (hc_vb : c_v < c_b) (prior : GammaPrior) (N T t s : ℕ) (a : ℤ) (k : ℕ) :
    Integrable (fun zk : ℕ × ℕ ↦ spareAltValue c_v c_h c_b prior N T s (a - zk.1) (k + zk.1 + zk.2))
      ((posteriorPredictiveMeasure prior N t k).prod
        (complementPosteriorPredictiveMeasure prior N t k)) :=
  integrable_spareAltValue_prod_of_growth c_v c_h c_b prior N T t s a k
    (spareAltValue_linear_growth hc_v hc_h hc_vb prior N T s)

/-- Integrability of `discreteDiff (spareAltValue ... s · (k + zk.1 + zk.2)) (a - zk.1)` against
`(Z, K)`. -/
theorem integrable_discreteDiff_spareAltValue_prod {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v)
    (hc_h : 0 < c_h) (hc_vb : c_v < c_b) (prior : GammaPrior) (N T t s : ℕ) (a : ℤ) (k : ℕ) :
    Integrable (fun zk : ℕ × ℕ ↦ discreteDiff (fun y ↦
        spareAltValue c_v c_h c_b prior N T s y (k + zk.1 + zk.2)) (a - zk.1))
      ((posteriorPredictiveMeasure prior N t k).prod
        (complementPosteriorPredictiveMeasure prior N t k)) :=
  if hs : s ≤ T then integrable_diff_of_inv prior N T t s a k
    (spareAltValue_inv hc_v hc_h hc_vb prior N T (T - s) s hs rfl)
  else integrable_prod_of_abs_le_linear_posteriorPredictiveMeasure prior N t k
    ⟨0, 0, 0, fun z m ↦ by simp [spareAltValue_of_le c_v c_h c_b prior N T s (le_of_not_ge hs)]⟩

/-- First discrete difference formula for `spareCostToGo`. -/
theorem discreteDiff_spareCostToGo {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h)
    (hc_vb : c_v < c_b) (prior : GammaPrior) (N T t : ℕ) (ht : t < T) (a : ℤ) (k : ℕ) :
    discreteDiff (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k) a = c_v + c_h -
      (c_h + c_b) * (posteriorPredictiveMeasure prior N t k).real {z : ℕ | a < z} +
      ∫ zk : ℕ × ℕ, discreteDiff (fun y ↦ spareAltValue c_v c_h c_b prior N T (t + 1) y
        (k + zk.1 + zk.2)) (a - zk.1) ∂((posteriorPredictiveMeasure prior N t k).prod
          (complementPosteriorPredictiveMeasure prior N t k)) :=
  discreteDiff_spareCostToGo_of_growth c_v c_h c_b prior N T t a k
    (spareAltValue_inv hc_v hc_h hc_vb prior N T (T - (t + 1)) (t + 1) (by omega) rfl).2.1

/-- Second discrete difference formula for `spareCostToGo`. -/
theorem discreteSecondDiff_spareCostToGo {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h)
    (hc_vb : c_v < c_b) (prior : GammaPrior) (N T t : ℕ) (ht : t < T) (a : ℤ) (k : ℕ) :
    discreteSecondDiff (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k) a =
      (c_h + c_b) * (posteriorPredictiveMeasure prior N t k).real {z : ℕ | (z : ℤ) = a + 1} +
        ∫ zk : ℕ × ℕ, discreteSecondDiff (fun y ↦
          spareAltValue c_v c_h c_b prior N T (t + 1) y (k + zk.1 + zk.2)) (a - zk.1)
          ∂((posteriorPredictiveMeasure prior N t k).prod
            (complementPosteriorPredictiveMeasure prior N t k)) :=
  discreteSecondDiff_spareCostToGo_of_inv prior N T t a k
    (spareAltValue_inv hc_v hc_h hc_vb prior N T (T - (t + 1)) (t + 1) (by omega) rfl)

/-- Discrete convexity of `spareCostToGo` in $a \in \mathbb{Z}$ for every $t < T$ and $k$. -/
theorem spareCostToGo_discreteConvex {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h)
    (hc_vb : c_v < c_b) (prior : GammaPrior) (N T t : ℕ) (ht : t < T) (k : ℕ) :
    DiscreteConvex (fun a ↦ spareCostToGo c_v c_h c_b prior N T t a k) :=
  (nonneg_diff_iff_of_inv hc_v hc_h hc_vb prior N T t ht 0 k
    (spareAltValue_inv hc_v hc_h hc_vb prior N T (T - (t + 1)) (t + 1) (by omega) rfl)).1

/-- Negative-inventory first difference $\Delta G^{N,i}_{T-1}(a, k) = c_v - c_b$ for $a < 0$ at
$t + 1 = T$. -/
theorem discreteDiff_spareCostToGo_eq_of_neg_of_succ_eq {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v)
    (hc_h : 0 < c_h) (hc_vb : c_v < c_b) (prior : GammaPrior) (N T t : ℕ) (ht : t + 1 = T)
    {a : ℤ} (ha : a < 0) (k : ℕ) :
    discreteDiff (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k) a = c_v - c_b := by
  simpa [ht] using diff_neg_of_inv prior N T t (by omega) ha k
    (spareAltValue_inv hc_v hc_h hc_vb prior N T (T - (t + 1)) (t + 1) (by omega) rfl)

/-- Negative-inventory first difference $\Delta G^{N,i}_t(a, k) = -c_b$ for $a < 0$ at
$t < T - 1$. -/
theorem discreteDiff_spareCostToGo_eq_of_neg_of_succ_lt {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v)
    (hc_h : 0 < c_h) (hc_vb : c_v < c_b) (prior : GammaPrior) (N T t : ℕ) (ht : t < T - 1)
    {a : ℤ} (ha : a < 0) (k : ℕ) :
    discreteDiff (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k) a = -c_b := by
  simpa [show t + 1 ≠ T by omega] using diff_neg_of_inv prior N T t (by omega) ha k
    (spareAltValue_inv hc_v hc_h hc_vb prior N T (T - (t + 1)) (t + 1) (by omega) rfl)

/-- Strict negativity $\Delta G^{N,i}_t(a, k) < 0$ for all $a < 0$ and all $t < T$. -/
theorem discreteDiff_spareCostToGo_neg_of_neg {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h)
    (hc_vb : c_v < c_b) (prior : GammaPrior) (N T t : ℕ) (ht : t < T) {a : ℤ} (ha : a < 0)
    (k : ℕ) : discreteDiff (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k) a < 0 := by
  rw [diff_neg_of_inv prior N T t ht ha k
    (spareAltValue_inv hc_v hc_h hc_vb prior N T (T - (t + 1)) (t + 1) (by omega) rfl)]
  split_ifs <;> linarith

/-- Eventual strict positivity: $\exists n \in \mathbb{N}$ with $\Delta G^{N,i}_t(n, k) > 0$. -/
theorem exists_nat_discreteDiff_spareCostToGo_pos {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v)
    (hc_h : 0 < c_h) (hc_vb : c_v < c_b) (prior : GammaPrior) (N T t : ℕ) (ht : t < T) (k : ℕ) :
    ∃ n : ℕ, 0 < discreteDiff (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k) n :=
  (nonneg_diff_iff_of_inv hc_v hc_h hc_vb prior N T t ht 0 k
    (spareAltValue_inv hc_v hc_h hc_vb prior N T (T - (t + 1)) (t + 1) (by omega) rfl)).2.1

/-- Threshold characterization: $\Delta G^{N,i}_t(a, k) \ge 0 \iff \delta_i^{(k, t)} \le a$. -/
theorem nonneg_discreteDiff_spareCostToGo_iff {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h)
    (hc_vb : c_v < c_b) (prior : GammaPrior) (N T t : ℕ) (ht : t < T) (a : ℤ) (k : ℕ) :
    0 ≤ discreteDiff (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k) a ↔
      spareOrderUpToLevel c_v c_h c_b prior N T t k ≤ a :=
  (nonneg_diff_iff_of_inv hc_v hc_h hc_vb prior N T t ht a k
    (spareAltValue_inv hc_v hc_h hc_vb prior N T (T - (t + 1)) (t + 1) (by omega) rfl)).2.2

/-- Global optimality of $\delta_i^{(k, t)}$ for `spareCostToGo`. -/
theorem spareOrderUpToLevel_isMin {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h)
    (hc_vb : c_v < c_b) (prior : GammaPrior) (N T t : ℕ) (ht : t < T) (a : ℤ) (k : ℕ) :
    spareCostToGo c_v c_h c_b prior N T t (spareOrderUpToLevel c_v c_h c_b prior N T t k) k ≤
      spareCostToGo c_v c_h c_b prior N T t a k :=
  isMin_of_inv hc_v hc_h hc_vb prior N T t ht a k
    (spareAltValue_inv hc_v hc_h hc_vb prior N T (T - (t + 1)) (t + 1) (by omega) rfl)

/-- Piecewise Bellman representation of $\tilde{V}^{N,i}_t(x, k)$. -/
theorem spareAltValue_eq_piecewise {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h)
    (hc_vb : c_v < c_b) (prior : GammaPrior) (N T t : ℕ) (ht : t < T) (x : ℤ) (k : ℕ) :
    spareAltValue c_v c_h c_b prior N T t x k =
      if x ≤ spareOrderUpToLevel c_v c_h c_b prior N T t k then
        spareCostToGo c_v c_h c_b prior N T t (spareOrderUpToLevel c_v c_h c_b prior N T t k) k -
          c_v * x
      else spareCostToGo c_v c_h c_b prior N T t x k - c_v * x :=
  (piecewise_of_inv hc_v hc_h hc_vb prior N T t ht x k
    (spareAltValue_inv hc_v hc_h hc_vb prior N T (T - (t + 1)) (t + 1) (by omega) rfl)).1

/-- Piecewise first difference representation of
$\Delta \tilde{V}^{N,i}_t(x, k)$. -/
theorem discreteDiff_spareAltValue_eq_piecewise {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h)
    (hc_vb : c_v < c_b) (prior : GammaPrior) (N T t : ℕ) (ht : t < T) (x : ℤ) (k : ℕ) :
    discreteDiff (fun x' ↦ spareAltValue c_v c_h c_b prior N T t x' k) x =
      if x < spareOrderUpToLevel c_v c_h c_b prior N T t k then -c_v
      else discreteDiff (fun a' ↦ spareCostToGo c_v c_h c_b prior N T t a' k) x - c_v :=
  (piecewise_of_inv hc_v hc_h hc_vb prior N T t ht x k
    (spareAltValue_inv hc_v hc_h hc_vb prior N T (T - (t + 1)) (t + 1) (by omega) rfl)).2

/-- Uniform lower bound $-c_v \le \Delta \tilde{V}^{N,i}_t(x, k)$. -/
theorem neg_le_discreteDiff_spareAltValue {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h)
    (hc_vb : c_v < c_b) (prior : GammaPrior) (N T t : ℕ) (x : ℤ) (k : ℕ) :
    -c_v ≤ discreteDiff (fun x' ↦ spareAltValue c_v c_h c_b prior N T t x' k) x :=
  if ht : t ≤ T then (spareAltValue_inv hc_v hc_h hc_vb prior N T (T - t) t ht rfl).2.2.2.1 x k
  else by simp [spareAltValue_of_le c_v c_h c_b prior N T t (le_of_not_ge ht), hc_v]

/-- **Proposition 4**: For every $t \in \{0, \ldots, T\}$, $k \in
\mathbb{N}_0$, and warehouse parameters $c_v \ge 0$, $c_h > 0$, $c_v < c_b$, the alternative MDP
value function $\tilde{V}^{N,i}_t(x, k)$ is discretely convex in $x \in \mathbb{Z}$. -/
theorem spareAltValue_discreteConvex {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h)
    (hc_vb : c_v < c_b) (prior : GammaPrior) (N T t : ℕ) (k : ℕ) :
    DiscreteConvex (fun x ↦ spareAltValue c_v c_h c_b prior N T t x k) :=
  if ht : t ≤ T then (spareAltValue_inv hc_v hc_h hc_vb prior N T (T - t) t ht rfl).2.2.1 k
  else fun x ↦ by simp [spareAltValue_of_le c_v c_h c_b prior N T t (le_of_not_ge ht)]

/-! ### Multi-Warehouse MDP Decomposition (Theorem 2) -/

private lemma integral_finset_sum_pi {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun z ↦ ∑ i ∈ s, f i z) μ ∧ (∫ z, ∑ i ∈ s, f i z ∂μ) = ∑ i ∈ s, ∫ z, f i z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
      obtain ⟨hsum, hint⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have hfi := hf i (Finset.mem_insert_self i s); simp_rw [Finset.sum_insert hi]
      exact ⟨hfi.add hsum, by rw [integral_add hfi hsum, hint]⟩

private lemma integrable_eval_natCast_pi (prior : GammaPrior) (N t k : ℕ) (j : Fin N) :
    Integrable (fun z : Fin N → ℕ ↦ (z j : ℝ)) (Measure.pi fun _ : Fin N ↦ sparePred prior N t k) :=
  (measurePreserving_eval (fun _ : Fin N ↦ sparePred prior N t k) j).integrable_comp_of_integrable
    (integrable_of_abs_le_linear_posteriorPredictiveMeasure prior N t k ⟨0, 1, fun _ ↦ by simp⟩)

private lemma integrable_spareAltValue_pi {c_v c_h c_b : ℝ} (hc_v : 0 ≤ c_v) (hc_h : 0 < c_h)
    (hc_vb : c_v < c_b) (prior : GammaPrior) (N T t s : ℕ) (a : Fin N → ℤ) (k : ℕ) (i : Fin N) :
    Integrable (fun z : Fin N → ℕ ↦
        spareAltValue c_v c_h c_b prior N T s (a i - z i) (k + ∑ j : Fin N, z j))
      (Measure.pi fun _ : Fin N ↦ sparePred prior N t k) := by
  let P := Measure.pi fun _ : Fin N ↦ sparePred prior N t k
  obtain ⟨A, B, C, hABC⟩ := spareAltValue_linear_growth hc_v hc_h hc_vb prior N T s
  let B' := max B 0; let C' := max C 0
  refine (((integrable_const (μ := P) (A + B' * |(a i : ℝ)| + C' * k)).add
      ((integrable_eval_natCast_pi prior N t k i).const_mul B')).add
      (integral_finset_sum_pi (μ := P) Finset.univ fun j _ ↦
        (integrable_eval_natCast_pi prior N t k j).const_mul C').1).mono'
    (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]; have h1 := hABC (a i - z i) (k + ∑ j : Fin N, z j)
  have hB := (mul_le_mul_of_nonneg_right (le_max_left B 0)
    (abs_nonneg ((a i - z i : ℤ) : ℝ))).trans (mul_le_mul_of_nonneg_left
      (by push_cast; simpa using abs_sub (a i : ℝ) (z i)) (le_max_right B 0))
  have hC : C * ((k + ∑ j : Fin N, z j : ℕ) : ℝ) ≤ C' * k + ∑ j : Fin N, C' * z j := by
    rw [show ((k + ∑ j : Fin N, z j : ℕ) : ℝ) = k + ∑ j : Fin N, (z j : ℝ) by
      push_cast; rfl, ← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_right (le_max_left C 0)
      (by positivity : (0 : ℝ) ≤ (k : ℝ) + ∑ j : Fin N, (z j : ℝ))
  dsimp only [Pi.add_apply]; linarith

/-- **Theorem 2**: For all $t \in \{0, \ldots, T\}$, inventory
vectors $\mathbf{x} \in \mathbb{Z}^N$, pooled demand counts $k \in \mathbb{N}_0$, and warehouse
cost parameters $c_v^i \ge 0$, $c_h^i > 0$, $c_v^i < c_b^i$, the $N$-warehouse value function
decomposes additively into the sum of the $N$ two-dimensional alternative MDP value functions:
$$V^N_t(\mathbf{x}, k) = \sum_{i=1}^N \tilde{V}^{N, i}_t(x_i, k).$$ -/
theorem spareValue_eq_sum_spareAltValue {N : ℕ} (c_v c_h c_b : Fin N → ℝ)
    (hc_v : ∀ i, 0 ≤ c_v i) (hc_h : ∀ i, 0 < c_h i) (hc_vb : ∀ i, c_v i < c_b i)
    (prior : GammaPrior) (T t : ℕ) (ht : t ≤ T) (x : Fin N → ℤ) (k : ℕ) :
    spareValue c_v c_h c_b prior T t x k =
      ∑ i : Fin N, spareAltValue (c_v i) (c_h i) (c_b i) prior N T t (x i) k := by
  suffices h : ∀ rem t : ℕ, t ≤ T → T - t = rem → ∀ (x : Fin N → ℤ) (k : ℕ),
      spareValue c_v c_h c_b prior T t x k =
        ∑ i : Fin N, spareAltValue (c_v i) (c_h i) (c_b i) prior N T t (x i) k from
    h (T - t) t ht rfl x k
  intro rem; induction rem with
  | zero =>
      intro t ht hrem x k; have htT : t = T := by omega
      subst htT; simp
  | succ rem ih =>
      intro t ht hrem x k; have ht_lt : t < T := by omega
      rw [spareValue_eq_rec c_v c_h c_b prior T t ht_lt x k]
      let P := Measure.pi fun _ : Fin N ↦ sparePred prior N t k
      have haction (a : Fin N → ℤ) : spareDirectCost c_v c_h c_b prior t a x k +
          ∫ z : Fin N → ℕ, spareValue c_v c_h c_b prior T (t + 1)
            (fun i ↦ a i - z i) (k + ∑ i : Fin N, z i) ∂P =
          ∑ i : Fin N, (spareUnitDirectCost (c_v i) (c_h i) (c_b i) prior N t (a i) (x i) k +
            ∫ zk : ℕ × ℕ, spareAltValue (c_v i) (c_h i) (c_b i) prior N T (t + 1)
              (a i - zk.1) (k + zk.1 + zk.2) ∂spareProd prior N t k) := by
        rw [spareDirectCost_def, integral_congr_ae (Filter.Eventually.of_forall fun z ↦
            ih (t + 1) (by omega) (by omega) _ _),
          (integral_finset_sum_pi (μ := P) Finset.univ fun i _ ↦
            integrable_spareAltValue_pi (hc_v i) (hc_h i) (hc_vb i) prior N T t (t + 1) a k i).2,
          Finset.sum_add_distrib]
        refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
        simp_rw [fun z : Fin N → ℕ ↦ show k + ∑ j : Fin N, z j =
          k + z i + ∑ j ∈ Finset.univ.erase i, z j by
          rw [← Finset.add_sum_erase Finset.univ z (Finset.mem_univ i), add_assoc]]
        exact integral_pi_posteriorPredictiveMeasure_eq_prod prior N t k
          (fun zi zrest ↦ spareAltValue (c_v i) (c_h i) (c_b i) prior N T (t + 1)
            (a i - zi) (k + zi + zrest)) i
      have hmem_le : ∀ v ∈ {v : ℝ | ∃ a : Fin N → ℤ, (∀ i, x i ≤ a i) ∧
          v = spareDirectCost c_v c_h c_b prior t a x k + ∫ z : Fin N → ℕ, spareValue c_v c_h c_b
            prior T (t + 1) (fun i ↦ a i - z i) (k + ∑ i : Fin N, z i) ∂P},
          (∑ i : Fin N, spareAltValue (c_v i) (c_h i) (c_b i) prior N T t (x i) k) ≤ v := by
        rintro v ⟨a, ha, rfl⟩; rw [haction a]; refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [spareAltValue_eq_rec (c_v i) (c_h i) (c_b i) prior N T t ht_lt (x i) k]
        exact csInf_le ⟨0, fun v ⟨a', ha', hv⟩ ↦ hv ▸ add_nonneg
          (spareUnitDirectCost_nonneg (hc_v i) (hc_h i).le (by linarith [hc_v i, hc_vb i])
            prior N t ha' k) (integral_nonneg fun zk ↦ spareAltValue_nonneg (hc_v i) (hc_h i)
              (hc_vb i) prior N T (t + 1) (a' - zk.1) (k + zk.1 + zk.2))⟩ ⟨a i, ha i, rfl⟩
      let a_opt : Fin N → ℤ := fun i ↦
        if x i ≤ spareOrderUpToLevel (c_v i) (c_h i) (c_b i) prior N T t k then
          spareOrderUpToLevel (c_v i) (c_h i) (c_b i) prior N T t k else x i
      exact le_antisymm (csInf_le ⟨_, hmem_le⟩ ⟨a_opt, fun i ↦ by dsimp only [a_opt]; split_ifs <;>
          omega, by
        rw [haction a_opt]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [spareAltValue_eq_piecewise (hc_v i) (hc_h i) (hc_vb i) prior N T t ht_lt (x i) k]
        dsimp only [a_opt]; split_ifs <;> (rw [spareCostToGo_def,
          spareUnitDirectCost_eq_sub (c_v i) (c_h i) (c_b i) prior N t _ (x i) k]; ring)⟩)
        (le_csInf ⟨_, ⟨x, fun _ ↦ le_rfl, rfl⟩⟩ hmem_le)

end Papers.arxiv_2308_12670
end
