module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sourav Chakraborty, Anna Gál, Sophie
   Laplante, Rajat Mittal, and Anupa Sunny, "Certificate Games", lipics-itcs-2023-32, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2023.32. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2023_32.Defs
public import Papers.lipics_itcs_2023_32.Duality
public import Papers.lipics_itcs_2023_32.Measures
public import Papers.lipics_itcs_2023_32.UpperBounds
public import Papers.lipics_itcs_2023_32.PrivateAndLowerBounds
public import Papers.lipics_itcs_2023_32.SingleBit
public import Papers.lipics_itcs_2023_32.Separations
public import Papers.lipics_itcs_2023_32.ApInd
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Certificate Games (`lipics-itcs-2023-32`)

Umbrella module for the Lean 4 formalization of *Certificate Games* (LIPIcs ITCS 2023,
DOI `10.4230/LIPIcs.ITCS.2023.32`).

## Structure

* `Papers.lipics_itcs_2023_32.Defs`: Partial Boolean functions, private-coin (`CG`),
  public-coin (`CG^pub`), quantum (`CG^*`), and non-signaling (`CG^ns`) certificate games,
  together with the affine non-signaling characterization (Proposition 3).
* `Papers.lipics_itcs_2023_32.Duality`: Value hierarchy `1 ≤ CG^ns ≤ CG^* ≤ CG^pub ≤ CG`
  (Proposition 9) and LP minimax dual characterizations of `ω^pub` and `ω^ns`
  (Propositions 7 and 8).
* `Papers.lipics_itcs_2023_32.Measures`: Minimax adversary (`MM`), certificate complexity (`C`),
  fractional certificate complexity (`FC`), expectational certificate complexity (`EC`),
  classical adversary (`CAdv`), bounded-error randomized query complexity (`R_ε`), sabotage
  complexity (`RS`), and their structural relations.
* `Papers.lipics_itcs_2023_32.UpperBounds`: Public-coin upper bounds `CG^pub ≤ e² · C`
  (Theorem 17), `CG^pub ≤ 8 · EC` (Theorem 18), `CG^pub ≤ 3 · R_{1/3}` (Theorem 19),
  `CG^pub ≤ (9/2) · RS` (Proposition 20), and the common-intersection hashing lemma (Lemma 32).
* `Papers.lipics_itcs_2023_32.PrivateAndLowerBounds`: Private-coin weight formulation
  (Proposition 21), lower bounds `FC ≤ CAdv ≤ CG^ns` (Theorems 23 and 25), private-coin
  characterizations `MM² ≤ CG ≤ EC²`, `R₀ ≤ CG`, `CG ≤ 4 · (CG^pub)² · s`, `CG ≤ C⁰ · C¹`
  (Theorem 22), and polynomial relations (Proposition 14, Corollaries 26 and 27).
* `Papers.lipics_itcs_2023_32.SingleBit`: Single-bit certificate games, spectral sensitivity
  characterization `λ = MM₁` (Theorem 33), `s = FC₁ = EC₁` (Proposition 37), and
  `CG₁^pub = Θ(s)`, `CG₁ = λ²` (Theorem 38).
* `Papers.lipics_itcs_2023_32.Separations`: Exact and asymptotic values for `OR_k` and
  `Tribes_{k,k}` (Theorem 16 and Corollary 28), and the Gilbert–Varshamov code separation
  `CG = O((C⁰ · C¹)^{2/3})` (Corollary 29).
* `Papers.lipics_itcs_2023_32.ApInd`: The Approximate Index function `ApInd_k` and its
  `CG^pub(ApInd_k) = O(log k)` upper bound (Definition 30 and Theorem 31).
-/

public section

namespace Papers.lipics_itcs_2023_32

open Cslib Convexity
open scoped NNReal

/-- Compiling witness for the shared-coin union-bound constant in Theorem 19:
on the 2-bit nonconstant total function `orFn 2`, there exists a `1/3`-error randomized decision
tree `μ` (uniform over 3 deterministic trees) and a `(0, 1)`-input pair `(x, y)` such that the
probability that a single shared tree `T ~ μ` computes both `f(x)` and `f(y)` correctly is
strictly `1/3` (which is strictly smaller than `(1 - 1/3)² = 4/9`). -/
theorem sharedCoin_threeTree_success_eq_one_third :
    ∃ (μ : RandomizedDecisionTree (Fin 2) Bool) (x y : BitString 2),
      μ.Computes (1 / 3 : ℝ≥0) (orFn 2) ∧
      orFn 2 x = false ∧ orFn 2 y = true ∧
      (∑ t ∈ μ.weights.support,
        if t.eval x = false ∧ t.eval y = true then μ.weights t else 0) = 1 / 3 ∧
      (1 / 3 : ℝ) < (1 - 1 / 3 : ℝ) ^ 2 := by
  classical
  let t₀ : DecisionTree (Fin 2) Bool := .leaf true
  let t₁ : DecisionTree (Fin 2) Bool := .node 0 (.leaf false) (.leaf true)
  let t₂ : DecisionTree (Fin 2) Bool := .node 1 (.leaf false) (.leaf true)
  have h01 : t₀ ≠ t₁ := by
    intro h
    have := congrArg (fun t => t.eval (fun _ => false)) h
    simp [t₀, t₁, DecisionTree.eval] at this
  have h02 : t₀ ≠ t₂ := by
    intro h
    have := congrArg (fun t => t.eval (fun _ => false)) h
    simp [t₀, t₂, DecisionTree.eval] at this
  have h12 : t₁ ≠ t₂ := by
    intro h
    have := congrArg (fun t => t.eval (fun i => decide (i = 0))) h
    simp [t₁, t₂, DecisionTree.eval] at this
  let w : DecisionTree (Fin 2) Bool →₀ ℝ :=
    Finsupp.single t₀ (1 / 3) + Finsupp.single t₁ (1 / 3) + Finsupp.single t₂ (1 / 3)
  have hw_apply : ∀ t, w t =
      (if t = t₀ then (1 / 3 : ℝ) else 0) +
      (if t = t₁ then (1 / 3 : ℝ) else 0) +
      (if t = t₂ then (1 / 3 : ℝ) else 0) := by
    intro t
    simp only [w, Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have hw_nn : 0 ≤ w := fun t => by
    rw [hw_apply]; positivity
  have hw_supp : w.support = {t₀, t₁, t₂} := by
    ext t
    simp only [Finsupp.mem_support_iff, hw_apply, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      by_contra hnot
      push Not at hnot
      simp [hnot.1, hnot.2.1, hnot.2.2] at h
    · rintro (rfl | rfl | rfl) <;>
        simp [h01, h02, h12, h01.symm, h02.symm, h12.symm]
  have hw_tot : w.sum (fun _ r => r) = 1 := by
    rw [Finsupp.sum, hw_supp]
    rw [Finset.sum_insert (by simp [h01, h02]),
        Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    simp only [hw_apply, ↓reduceIte, h01, h02, h12, h01.symm, h02.symm, h12.symm]
    norm_num
  let μ : RandomizedDecisionTree (Fin 2) Bool := ⟨w, hw_nn, hw_tot⟩
  let x : BitString 2 := fun _ => false
  let y : BitString 2 := fun i => decide (i = 1)
  refine ⟨μ, x, y, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro z
    change StdSimplex.errorProb (fun t : DecisionTree (Fin 2) Bool => t.eval z = orFn 2 z) μ ≤
      ((1 / 3 : ℝ≥0) : ℝ)
    simp only [StdSimplex.errorProb, Finsupp.sum, μ, hw_supp]
    rw [Finset.sum_insert (by simp [h01, h02]),
        Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    have hwt0 : w t₀ = 1 / 3 := by simp [hw_apply, h01, h02]
    have hwt1 : w t₁ = 1 / 3 := by simp [hw_apply, h01.symm, h12]
    have hwt2 : w t₂ = 1 / 3 := by simp [hw_apply, h02.symm, h12.symm]
    rw [hwt0, hwt1, hwt2]
    have hfz : orFn 2 z = (z 0 || z 1) := by
      cases hz0 : z 0 <;> cases hz1 : z 1
      · exact orFn_eq_false_iff.2 fun i => by fin_cases i <;> assumption
      · exact orFn_eq_true_iff.2 ⟨1, hz1⟩
      · exact orFn_eq_true_iff.2 ⟨0, hz0⟩
      · exact orFn_eq_true_iff.2 ⟨0, hz0⟩
    have ht0 : t₀.eval z = true := rfl
    have ht1 : t₁.eval z = z 0 := by cases hz0 : z 0 <;> simp [t₁, DecisionTree.eval, hz0]
    have ht2 : t₂.eval z = z 1 := by cases hz1 : z 1 <;> simp [t₂, DecisionTree.eval, hz1]
    simp only [hfz, ht0, ht1, ht2]
    cases hz0 : z 0 <;> cases hz1 : z 1 <;> norm_num
  · exact orFn_eq_false_iff.2 fun _ => rfl
  · exact orFn_eq_true_iff.2 ⟨1, rfl⟩
  · simp only [μ, hw_supp]
    rw [Finset.sum_insert (by simp [h01, h02]),
        Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    have hwt2 : w t₂ = 1 / 3 := by simp [hw_apply, h02.symm, h12.symm]
    have hev0 : ¬ (t₀.eval x = false ∧ t₀.eval y = true) := by decide
    have hev1 : ¬ (t₁.eval x = false ∧ t₁.eval y = true) := by decide
    have hev2 : t₂.eval x = false ∧ t₂.eval y = true := by decide
    simp [hwt2, hev0, hev1, hev2]

/-! ## Non-vacuity checks on concrete intended-domain functions -/

private theorem nonvacuity_orFn_two :
    nonSignalingCG (ofTotal (orFn 2)) = 2 ∧
    publicCG (ofTotal (orFn 2)) = 2 ∧
    privateCG (ofTotal (orFn 2)) = 2 := by
  simpa using orFn_cg_values (k := 2) (by omega)

private theorem nonvacuity_tribesFn_two :
    (2 : ℝ) ≤ nonSignalingCG (ofTotal (tribesFn 2 2)) ∧
    nonSignalingCG (ofTotal (tribesFn 2 2)) ≤ publicCG (ofTotal (tribesFn 2 2)) ∧
    publicCG (ofTotal (tribesFn 2 2)) ≤ Real.exp 2 * 2 ∧
    privateCG (ofTotal (tribesFn 2 2)) = (2 : ℝ) ^ 2 := by
  simpa using tribesFn_cg_bounds (k := 2) (by omega)

private theorem nonvacuity_apInd_two :
    ∃ C : ℝ, 0 < C ∧ publicCG (apInd 2) ≤ C * Real.log (2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := apInd_publicCG_le_log
  exact ⟨C, hC, h 2 (by omega)⟩

end Papers.lipics_itcs_2023_32

end
