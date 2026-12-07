module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Gamarnik, Devin Smedira, "Computing
   the Volume of a Restricted Independent Set Polytope Deterministically", arXiv:2312.03906
   (v1), https://arxiv.org/abs/2312.03906v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03906.Asymptotics
public import Papers.arxiv_2312_03906.CorrelationDecay

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2312_03906.SharpContraction

/-!
# Recursive Marginal Approximation Algorithm (`ApproxProb`)

Formalizes Algorithm 1 (`ApproxProb`) from Section 5 of Gamarnik--Smedira
(`arXiv:2312.03906v1`) under standard Lean axioms, together with feasibility preservation,
coordinate perturbation invariance, the geometric correlation-decay error bound, and an explicit
work-counter upper bound.

## Main declarations

- `approxProbWithWork`, `approxProb`, `approxProbWork`: Algorithm 1 (`ApproxProb`) with an
  explicit arithmetic and recursive operation counter.
- `approxProb_isFeasibleProbDist`, `approxProb_alpha_congr`: preservation of feasible probability
  distributions and invariance under $\le \lfloor \alpha N \rfloor$ coordinate perturbations.
- `approxProb_error_bound`, `approxProbWork_le`: geometric correlation-decay error bound
  $|y - x| \le c_\Delta^k$ and explicit work upper bound.

## Source correspondence

- `sections/algorithms.tex`: Algorithm 1 (`ApproxProb`, lines 14–45) and Lemma 16 (lines 53–75).
-/

public section

namespace Papers.arxiv_2312_03906

/-! ### 1. Algorithm 1 (`ApproxProb`) with Explicit Work Counter -/

section ApproxProbDef

private noncomputable def approxProbWithWorkAux {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ℕ → Finset V → V → ℝ → ℕ → ℕ → (V → Option ℕ) → ℝ × ℕ
  | 0, U, v, α, nStar, N, β =>
    let M := allowedUpper α N
    let b := maxNeighborConstraint G U β v
    if ¬ IsFeasibleAssign G U M N β ∨ ¬ (nStar ≤ min M (N - b)) then (0, 1)
    else (1 / (((min M (N - b) : ℕ) : ℝ) + 1), 1)
  | k' + 1, U, v, α, nStar, N, β =>
    let M := allowedUpper α N
    let b := maxNeighborConstraint G U β v
    if ¬ IsFeasibleAssign G U M N β ∨ ¬ (nStar ≤ min M (N - b)) then (0, 1)
    else
      let vs := (U.filter fun u ↦ G.Adj v u ∧ β u = none).toList
      let recCall : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ × ℕ := fun j tup ↦
        approxProbWithWorkAux G k' (U.erase v) vs[j.1] α (tup (Fin.last j.1)) N
          (takePrefixAssign β vs j.1 (Fin.init tup))
      let y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ := fun j tup ↦ (recCall j tup).1
      let work : ℕ :=
        1 + (M + 1) ^ (vs.length + 1) +
          ∑ j : Fin vs.length,
            ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
              (recCall j tup).2
      (recursionMap M N b vs.length y nStar, work)

/-- Algorithm 1 (`ApproxProb`) returning `(estimate, work)`, where `work` counts primitive calls
and inner loop iterations across the recursion tree of depth `k`. -/
noncomputable def approxProbWithWork {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : ℕ) (v : V) (α : ℝ)
    (nStar N : ℕ) (β : V → Option ℕ) : ℝ × ℕ :=
  approxProbWithWorkAux G k U v α nStar N β

/-- The marginal probability estimate returned by Algorithm 1 (`ApproxProb`). -/
noncomputable def approxProb {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : ℕ) (v : V) (α : ℝ)
    (nStar N : ℕ) (β : V → Option ℕ) : ℝ :=
  (approxProbWithWork G U k v α nStar N β).1

/-- The explicit operation count incurred by Algorithm 1 (`ApproxProb`). -/
noncomputable def approxProbWork {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : ℕ) (v : V) (α : ℝ)
    (nStar N : ℕ) (β : V → Option ℕ) : ℕ :=
  (approxProbWithWork G U k v α nStar N β).2

lemma approxProb_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : ℕ) (v : V) (α : ℝ)
    (nStar N : ℕ) (β : V → Option ℕ) :
    approxProb G U k v α nStar N β = (approxProbWithWork G U k v α nStar N β).1 := by rfl

lemma approxProbWork_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : ℕ) (v : V) (α : ℝ)
    (nStar N : ℕ) (β : V → Option ℕ) :
    approxProbWork G U k v α nStar N β = (approxProbWithWork G U k v α nStar N β).2 := by rfl

lemma approxProbWithWork_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : V) (α : ℝ)
    (nStar N : ℕ) (β : V → Option ℕ) :
    approxProbWithWork G U 0 v α nStar N β =
      let M := allowedUpper α N
      let b := maxNeighborConstraint G U β v
      if ¬ IsFeasibleAssign G U M N β ∨ ¬ (nStar ≤ min M (N - b)) then (0, 1)
      else (1 / (((min M (N - b) : ℕ) : ℝ) + 1), 1) := by
  rfl

lemma approxProbWithWork_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k' : ℕ) (v : V) (α : ℝ)
    (nStar N : ℕ) (β : V → Option ℕ) :
    approxProbWithWork G U (k' + 1) v α nStar N β =
      let M := allowedUpper α N
      let b := maxNeighborConstraint G U β v
      if ¬ IsFeasibleAssign G U M N β ∨ ¬ (nStar ≤ min M (N - b)) then (0, 1)
      else
        let vs := (U.filter fun u ↦ G.Adj v u ∧ β u = none).toList
        let y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ := fun j tup ↦
          approxProb G (U.erase v) k' vs[j.1] α (tup (Fin.last j.1)) N
            (takePrefixAssign β vs j.1 (Fin.init tup))
        let work : ℕ :=
          1 + (M + 1) ^ (vs.length + 1) +
            ∑ j : Fin vs.length,
              ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
                approxProbWork G (U.erase v) k' vs[j.1] α (tup (Fin.last j.1)) N
                  (takePrefixAssign β vs j.1 (Fin.init tup))
        (recursionMap M N b vs.length y nStar, work) := by
  rfl

lemma approxProb_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : V) (α : ℝ)
    (nStar N : ℕ) (β : V → Option ℕ) :
    approxProb G U 0 v α nStar N β =
      let M := allowedUpper α N
      let b := maxNeighborConstraint G U β v
      if ¬ IsFeasibleAssign G U M N β ∨ ¬ (nStar ≤ min M (N - b)) then 0
      else 1 / (((min M (N - b) : ℕ) : ℝ) + 1) := by
  rw [approxProb_def, approxProbWithWork_zero]
  dsimp only
  split_ifs <;> rfl

lemma approxProb_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k' : ℕ) (v : V) (α : ℝ)
    (nStar N : ℕ) (β : V → Option ℕ) :
    approxProb G U (k' + 1) v α nStar N β =
      let M := allowedUpper α N
      let b := maxNeighborConstraint G U β v
      if ¬ IsFeasibleAssign G U M N β ∨ ¬ (nStar ≤ min M (N - b)) then 0
      else
        let vs := (U.filter fun u ↦ G.Adj v u ∧ β u = none).toList
        let y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ := fun j tup ↦
          approxProb G (U.erase v) k' vs[j.1] α (tup (Fin.last j.1)) N
            (takePrefixAssign β vs j.1 (Fin.init tup))
        recursionMap M N b vs.length y nStar := by
  rw [approxProb_def, approxProbWithWork_succ]
  dsimp only
  split_ifs <;> rfl

lemma approxProbWork_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : V) (α : ℝ)
    (nStar N : ℕ) (β : V → Option ℕ) :
    approxProbWork G U 0 v α nStar N β = 1 := by
  rw [approxProbWork_def, approxProbWithWork_zero]
  dsimp only
  split_ifs <;> rfl

lemma approxProbWork_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k' : ℕ) (v : V) (α : ℝ)
    (nStar N : ℕ) (β : V → Option ℕ) :
    approxProbWork G U (k' + 1) v α nStar N β =
      let M := allowedUpper α N
      let b := maxNeighborConstraint G U β v
      if ¬ IsFeasibleAssign G U M N β ∨ ¬ (nStar ≤ min M (N - b)) then 1
      else
        let vs := (U.filter fun u ↦ G.Adj v u ∧ β u = none).toList
        1 + (M + 1) ^ (vs.length + 1) +
          ∑ j : Fin vs.length,
            ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
              approxProbWork G (U.erase v) k' vs[j.1] α (tup (Fin.last j.1)) N
                (takePrefixAssign β vs j.1 (Fin.init tup)) := by
  rw [approxProbWork_def, approxProbWithWork_succ]
  dsimp only
  split_ifs <;> rfl

lemma approxProb_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    ∀ (k : ℕ) (v : V) (α : ℝ) (nStar N : ℕ) (β : V → Option ℕ),
      0 ≤ approxProb G U k v α nStar N β
  | 0, v, α, nStar, N, β => by
    rw [approxProb_zero]
    dsimp only
    split_ifs <;> positivity
  | k' + 1, v, α, nStar, N, β => by
    rw [approxProb_succ]
    dsimp only
    split_ifs
    · exact le_rfl
    · rw [recursionMap_def]
      split_ifs
      · refine div_nonneg (recursionNum_nonneg (fun _ _ ↦ approxProb_nonneg G _ _ _ _ _ _ _) _) ?_
        rw [recursionDenom_def]
        exact Finset.sum_nonneg fun _ _ ↦
          recursionNum_nonneg (fun _ _ ↦ approxProb_nonneg G _ _ _ _ _ _ _) _
      · exact le_rfl

lemma approxProb_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) :
    ∀ (k : ℕ) (v : V) (α : ℝ) (nStar N : ℕ) (β : V → Option ℕ),
      approxProb G U k v α nStar N β ≤ 1
  | 0, v, α, nStar, N, β => by
    rw [approxProb_zero]
    dsimp only
    split_ifs
    · exact zero_le_one
    · refine div_le_one_of_le₀ ?_ (by positivity)
      linarith [Nat.cast_nonneg (α := ℝ)
        (min (allowedUpper α N) (N - maxNeighborConstraint G U β v))]
  | k' + 1, v, α, nStar, N, β => by
    rw [approxProb_succ]
    dsimp only
    split_ifs
    · exact zero_le_one
    · rw [recursionMap_def]
      split_ifs with hn
      · let vs := (U.filter fun u ↦ G.Adj v u ∧ β u = none).toList
        let y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ := fun j tup ↦
          approxProb G (U.erase v) k' vs[j.1] α (tup (Fin.last j.1)) N
            (takePrefixAssign β vs j.1 (Fin.init tup))
        have hy0 : ∀ j tup, 0 ≤ y j tup := fun _ _ ↦ approxProb_nonneg G _ _ _ _ _ _ _
        have hnum_le : recursionNum (allowedUpper α N) N vs.length y nStar ≤
            recursionDenom (allowedUpper α N) N (maxNeighborConstraint G U β v) vs.length y := by
          rw [recursionDenom_def]
          exact Finset.single_le_sum (fun m _ ↦ recursionNum_nonneg hy0 m)
            (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hn⟩)
        have hden0 : 0 ≤ recursionDenom (allowedUpper α N) N
            (maxNeighborConstraint G U β v) vs.length y := by
          rw [recursionDenom_def]
          exact Finset.sum_nonneg fun m _ ↦ recursionNum_nonneg hy0 m
        exact div_le_one_of_le₀ hnum_le hden0
      · exact zero_le_one

lemma approxProb_eq_zero_of_not_feasible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} (k : ℕ) (v : V) (α : ℝ)
    (nStar N : ℕ) {β : V → Option ℕ} (hnot : ¬ IsFeasibleAssign G U (allowedUpper α N) N β) :
    approxProb G U k v α nStar N β = 0 := by
  cases k with
  | zero => rw [approxProb_zero]; dsimp only; rw [ite_eq_left (Or.inl hnot)]
  | succ k' => rw [approxProb_succ]; dsimp only; rw [ite_eq_left (Or.inl hnot)]

lemma approxProb_succ_of_feasible {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} (k' : ℕ) (v : V) (α : ℝ)
    (nStar N : ℕ) {β : V → Option ℕ} (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) :
    approxProb G U (k' + 1) v α nStar N β =
      let M := allowedUpper α N
      let b := maxNeighborConstraint G U β v
      let vs := (U.filter fun u ↦ G.Adj v u ∧ β u = none).toList
      let y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ := fun j tup ↦
        approxProb G (U.erase v) k' vs[j.1] α (tup (Fin.last j.1)) N
          (takePrefixAssign β vs j.1 (Fin.init tup))
      recursionMap M N b vs.length y nStar := by
  rw [approxProb_succ]
  dsimp only
  by_cases hn : nStar ≤ min (allowedUpper α N) (N - maxNeighborConstraint G U β v)
  · rw [ite_eq_right (not_or.mpr ⟨not_not.mpr hβ, not_not.mpr hn⟩)]
  · rw [ite_eq_left (Or.inr hn), recursionMap_def, ite_eq_right hn]

end ApproxProbDef

/-! ### 2. Feasibility Preservation and $\alpha$-Congruence -/

section FeasibilityAndCongruence

private lemma min_allowedUpper_sub_eq_of_alphaFloor {M A N b₁ b₂ : ℕ} (hsum : A + M ≤ N)
    (hb : max b₁ A = max b₂ A) :
    min M (N - b₁) = min M (N - b₂) := by
  by_cases h1 : b₁ ≤ A
  · have h2 : b₂ ≤ A := by omega
    rw [min_eq_left (by omega), min_eq_left (by omega)]
  · have h2 : A < b₂ := by omega
    have heq : b₁ = b₂ := by omega
    rw [heq]

private lemma maxNeighborConstraint_alpha_congr {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} (v : V) (A : ℕ)
    {β₁ β₂ : V → Option ℕ}
    (hβ : ∀ w ∈ U, β₁ w = β₂ w ∨ (∃ c₁ ≤ A, β₁ w = some c₁) ∧ (∃ c₂ ≤ A, β₂ w = some c₂)) :
    max (maxNeighborConstraint G U β₁ v) A = max (maxNeighborConstraint G U β₂ v) A := by
  have hle : ∀ {γ₁ γ₂ : V → Option ℕ},
      (∀ w ∈ U, γ₁ w = γ₂ w ∨ (∃ c₁ ≤ A, γ₁ w = some c₁) ∧ (∃ c₂ ≤ A, γ₂ w = some c₂)) →
      maxNeighborConstraint G U γ₁ v ≤ max (maxNeighborConstraint G U γ₂ v) A := by
    intro γ₁ γ₂ hγ
    rw [maxNeighborConstraint_def]
    refine Finset.sup_le fun w hw ↦ ?_
    rw [Finset.mem_filter] at hw
    rcases hγ w hw.1 with heq | ⟨⟨c₁, hc₁, hγ1⟩, ⟨_, _, _⟩⟩
    · rw [heq]
      refine le_trans ?_ (le_max_left _ _)
      rw [maxNeighborConstraint_def]
      exact Finset.le_sup (f := fun u ↦ (γ₂ u).getD 0) (Finset.mem_filter.mpr hw)
    · rw [hγ1, Option.getD_some]
      exact le_trans hc₁ (le_max_right _ _)
  have hβ' : ∀ w ∈ U, β₂ w = β₁ w ∨
      (∃ c₂ ≤ A, β₂ w = some c₂) ∧ (∃ c₁ ≤ A, β₁ w = some c₁) := by
    intro w hw
    rcases hβ w hw with heq | ⟨h1, h2⟩
    · exact Or.inl heq.symm
    · exact Or.inr ⟨h2, h1⟩
  exact le_antisymm (max_le (hle hβ) (le_max_right _ _)) (max_le (hle hβ') (le_max_right _ _))

private lemma isFeasibleAssign_alpha_congr {V : Type*}
    {G : SimpleGraph V} {U : Finset V} {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) {N : ℕ}
    {β₁ β₂ : V → Option ℕ}
    (hβ : ∀ w ∈ U, β₁ w = β₂ w ∨
      (∃ c₁ ≤ alphaFloor α N, β₁ w = some c₁) ∧
      (∃ c₂ ≤ alphaFloor α N, β₂ w = some c₂)) :
    IsFeasibleAssign G U (allowedUpper α N) N β₁ ↔
      IsFeasibleAssign G U (allowedUpper α N) N β₂ := by
  have hAM : alphaFloor α N ≤ allowedUpper α N := alphaFloor_le_allowedUpper hα1 N
  have hsum : alphaFloor α N + allowedUpper α N ≤ N :=
    alphaFloor_add_allowedUpper_le hα0 (by linarith) N
  have hdir : ∀ {γ₁ γ₂ : V → Option ℕ},
      (∀ w ∈ U, γ₁ w = γ₂ w ∨
        (∃ c₁ ≤ alphaFloor α N, γ₁ w = some c₁) ∧
        (∃ c₂ ≤ alphaFloor α N, γ₂ w = some c₂)) →
      IsFeasibleAssign G U (allowedUpper α N) N γ₁ →
      IsFeasibleAssign G U (allowedUpper α N) N γ₂ := by
    intro γ₁ γ₂ hγ hfeas
    rw [isFeasibleAssign_def] at hfeas ⊢
    refine ⟨fun w hw c hc ↦ ?_, fun u hu w hw hadj c₁ c₂ hc₁ hc₂ ↦ ?_⟩
    · rcases hγ w hw with heq | ⟨_, ⟨c₂, hc₂, hγ2⟩⟩
      · exact hfeas.1 w hw c (heq ▸ hc)
      · rw [hγ2, Option.some.injEq] at hc
        exact hc ▸ hc₂.trans hAM
    · rcases hγ u hu with hequ | ⟨_, ⟨d₁, hd₁, hγu⟩⟩ <;>
        rcases hγ w hw with heqw | ⟨_, ⟨d₂, hd₂, hγw⟩⟩
      · exact hfeas.2 u hu w hw hadj c₁ c₂ (hequ ▸ hc₁) (heqw ▸ hc₂)
      · rw [hγw, Option.some.injEq] at hc₂
        have hc₁M : c₁ ≤ allowedUpper α N := hfeas.1 u hu c₁ (hequ ▸ hc₁)
        omega
      · rw [hγu, Option.some.injEq] at hc₁
        have hc₂M : c₂ ≤ allowedUpper α N := hfeas.1 w hw c₂ (heqw ▸ hc₂)
        omega
      · rw [hγu, Option.some.injEq] at hc₁
        rw [hγw, Option.some.injEq] at hc₂
        omega
  have hβ' : ∀ w ∈ U, β₂ w = β₁ w ∨
      (∃ c₂ ≤ alphaFloor α N, β₂ w = some c₂) ∧
      (∃ c₁ ≤ alphaFloor α N, β₁ w = some c₁) := by
    intro w hw
    rcases hβ w hw with heq | ⟨h1, h2⟩
    · exact Or.inl heq.symm
    · exact Or.inr ⟨h2, h1⟩
  exact ⟨hdir hβ, hdir hβ'⟩

private lemma filter_neighbors_alpha_congr {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] {U : Finset V} (v : V) (A : ℕ)
    {β₁ β₂ : V → Option ℕ}
    (hβ : ∀ w ∈ U, β₁ w = β₂ w ∨ (∃ c₁ ≤ A, β₁ w = some c₁) ∧ (∃ c₂ ≤ A, β₂ w = some c₂)) :
    (U.filter fun u ↦ G.Adj v u ∧ β₁ u = none).toList =
      (U.filter fun u ↦ G.Adj v u ∧ β₂ u = none).toList := by
  congr 1
  ext u
  simp only [Finset.mem_filter]
  constructor <;> rintro ⟨hu, hadj, hnone⟩ <;> refine ⟨hu, hadj, ?_⟩
  · rcases hβ u hu with heq | ⟨⟨c₁, _, h1⟩, _⟩
    · exact heq ▸ hnone
    · rw [h1] at hnone; cases hnone
  · rcases hβ u hu with heq | ⟨_, ⟨c₂, _, h2⟩⟩
    · exact heq.symm ▸ hnone
    · rw [h2] at hnone; cases hnone

private lemma takePrefixAssign_alpha_congr {V : Type*} [DecidableEq V]
    {U : Finset V} (A : ℕ) {β₁ β₂ : V → Option ℕ}
    (hβ : ∀ w ∈ U, β₁ w = β₂ w ∨ (∃ c₁ ≤ A, β₁ w = some c₁) ∧ (∃ c₂ ≤ A, β₂ w = some c₂))
    (vs : List V) :
    ∀ (k : ℕ) (p₁ p₂ : Fin k → ℕ),
      (∀ i : Fin k, p₁ i = p₂ i ∨ (p₁ i ≤ A ∧ p₂ i ≤ A)) →
      ∀ w ∈ U,
        takePrefixAssign β₁ vs k p₁ w = takePrefixAssign β₂ vs k p₂ w ∨
          (∃ c₁ ≤ A, takePrefixAssign β₁ vs k p₁ w = some c₁) ∧
          (∃ c₂ ≤ A, takePrefixAssign β₂ vs k p₂ w = some c₂)
  | 0, _, _, _, w, hw => by
    simp only [takePrefixAssign_zero]
    exact hβ w hw
  | k + 1, p₁, p₂, hp, w, hw => by
    rw [takePrefixAssign_def, takePrefixAssign_def]
    let l := vs.take (k + 1)
    have hrec : ∀ (γ₁ γ₂ : V → Option ℕ) (l : List V) (ns₁ ns₂ : Fin l.length → ℕ),
        (∀ i, ns₁ i = ns₂ i ∨ (ns₁ i ≤ A ∧ ns₂ i ≤ A)) →
        (γ₁ w = γ₂ w ∨ (∃ c₁ ≤ A, γ₁ w = some c₁) ∧ (∃ c₂ ≤ A, γ₂ w = some c₂)) →
        assignPrefix γ₁ l ns₁ w = assignPrefix γ₂ l ns₂ w ∨
          (∃ c₁ ≤ A, assignPrefix γ₁ l ns₁ w = some c₁) ∧
          (∃ c₂ ≤ A, assignPrefix γ₂ l ns₂ w = some c₂) := by
      intro γ₁ γ₂ l
      induction l generalizing γ₁ γ₂ with
      | nil => intro _ _ _ hγ; simpa [assignPrefix_nil] using hγ
      | cons a as ih =>
        intro ns₁ ns₂ hns hγ
        rw [assignPrefix_cons, assignPrefix_cons]
        refine ih _ _ (fun i ↦ ns₁ i.succ) (fun i ↦ ns₂ i.succ) (fun i ↦ hns i.succ) ?_
        by_cases hwa : w = a
        · subst hwa
          rcases hns 0 with h0 | ⟨h1, h2⟩
          · left; simp [h0]
          · right; exact ⟨⟨ns₁ 0, h1, by simp⟩, ⟨ns₂ 0, h2, by simp⟩⟩
        · rw [Function.update_of_ne hwa, Function.update_of_ne hwa]
          exact hγ
    exact hrec β₁ β₂ l _ _ (fun i ↦ hp _) (hβ w hw)

/-- **Coordinate Perturbation Invariance of `approxProb`** (`sections/algorithms.tex:64`):
when `0 ≤ α ≤ 1/2`, modifying any constrained values in `β` (within `U`) or `nStar` within
`[0, ⌊α N⌋]` leaves `approxProb` unchanged. -/
theorem approxProb_alpha_congr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : ℕ) (v : V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (N : ℕ) {n₁ n₂ : ℕ}
    (hn : n₁ = n₂ ∨ (n₁ ≤ alphaFloor α N ∧ n₂ ≤ alphaFloor α N))
    {β₁ β₂ : V → Option ℕ}
    (hβ : ∀ w ∈ U, β₁ w = β₂ w ∨
      (∃ c₁ ≤ alphaFloor α N, β₁ w = some c₁) ∧
      (∃ c₂ ≤ alphaFloor α N, β₂ w = some c₂)) :
    approxProb G U k v α n₁ N β₁ = approxProb G U k v α n₂ N β₂ := by
  induction k generalizing U v n₁ n₂ β₁ β₂ with
  | zero =>
    let M := allowedUpper α N
    let A := alphaFloor α N
    have hfeas_iff := isFeasibleAssign_alpha_congr (G := G) hα0 hα1 hβ
    have hsum : A + M ≤ N := alphaFloor_add_allowedUpper_le hα0 (by linarith) N
    have hAM : A ≤ M := alphaFloor_le_allowedUpper hα1 N
    have hmin_eq : min M (N - maxNeighborConstraint G U β₁ v) =
        min M (N - maxNeighborConstraint G U β₂ v) :=
      min_allowedUpper_sub_eq_of_alphaFloor hsum (maxNeighborConstraint_alpha_congr G v A hβ)
    rw [approxProb_zero, approxProb_zero]
    dsimp only
    by_cases hf : IsFeasibleAssign G U M N β₁
    · have hf2 : IsFeasibleAssign G U M N β₂ := hfeas_iff.mp hf
      have hb1 : maxNeighborConstraint G U β₁ v ≤ M := maxNeighborConstraint_le hf v
      have hAmin : A ≤ min M (N - maxNeighborConstraint G U β₁ v) := le_min hAM (by omega)
      have hn_iff : n₁ ≤ min M (N - maxNeighborConstraint G U β₁ v) ↔
          n₂ ≤ min M (N - maxNeighborConstraint G U β₂ v) := by
        rw [← hmin_eq]
        rcases hn with rfl | ⟨h1, h2⟩
        · exact Iff.rfl
        · exact ⟨fun _ ↦ h2.trans hAmin, fun _ ↦ h1.trans hAmin⟩
      by_cases hn1 : n₁ ≤ min M (N - maxNeighborConstraint G U β₁ v)
      · have hn2 : n₂ ≤ min M (N - maxNeighborConstraint G U β₂ v) := hn_iff.mp hn1
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h.elim (· hf) (· hn1))),
          ite_eq_right_iff.mpr (fun h ↦ False.elim (h.elim (· hf2) (· hn2))), hmin_eq]
      · have hn2 : ¬ n₂ ≤ min M (N - maxNeighborConstraint G U β₂ v) := fun h ↦ hn1 (hn_iff.mpr h)
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Or.inr hn1))),
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Or.inr hn2)))]
    · have hf2 : ¬ IsFeasibleAssign G U M N β₂ := fun h ↦ hf (hfeas_iff.mpr h)
      rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Or.inl hf))),
        ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Or.inl hf2)))]
  | succ k' ih =>
    let M := allowedUpper α N
    let A := alphaFloor α N
    have hfeas_iff := isFeasibleAssign_alpha_congr (G := G) hα0 hα1 hβ
    have hsum : A + M ≤ N := alphaFloor_add_allowedUpper_le hα0 (by linarith) N
    have hAM : A ≤ M := alphaFloor_le_allowedUpper hα1 N
    have hmin_eq : min M (N - maxNeighborConstraint G U β₁ v) =
        min M (N - maxNeighborConstraint G U β₂ v) :=
      min_allowedUpper_sub_eq_of_alphaFloor hsum (maxNeighborConstraint_alpha_congr G v A hβ)
    by_cases hf : IsFeasibleAssign G U M N β₁
    · have hf2 : IsFeasibleAssign G U M N β₂ := hfeas_iff.mp hf
      rw [approxProb_succ_of_feasible G k' v α n₁ N hf,
          approxProb_succ_of_feasible G k' v α n₂ N hf2]
      dsimp only
      have hvs : (U.filter fun u ↦ G.Adj v u ∧ β₁ u = none).toList =
          (U.filter fun u ↦ G.Adj v u ∧ β₂ u = none).toList :=
        filter_neighbors_alpha_congr G v A hβ
      have hb1 : maxNeighborConstraint G U β₁ v ≤ M := maxNeighborConstraint_le hf v
      have hAmin : A ≤ min M (N - maxNeighborConstraint G U β₁ v) := le_min hAM (by omega)
      have hn_iff : n₁ ≤ min M (N - maxNeighborConstraint G U β₁ v) ↔
          n₂ ≤ min M (N - maxNeighborConstraint G U β₂ v) := by
        rw [← hmin_eq]
        rcases hn with rfl | ⟨h1, h2⟩
        · exact Iff.rfl
        · exact ⟨fun _ ↦ h2.trans hAmin, fun _ ↦ h1.trans hAmin⟩
      have hcongr_vs : ∀ (l₁ l₂ : List V) (hl : l₁ = l₂)
          (y₁ : ∀ j : Fin l₁.length, (Fin (j.1 + 1) → ℕ) → ℝ)
          (y₂ : ∀ j : Fin l₂.length, (Fin (j.1 + 1) → ℕ) → ℝ)
          (hy_pt : ∀ j : Fin l₁.length, ∀ tup, y₁ j tup = y₂ ⟨j.1, hl ▸ j.2⟩ tup)
          (b₁ b₂ : ℕ) (hb_min : min M (N - b₁) = min M (N - b₂))
          (hn_eq : n₁ ≤ min M (N - b₁) ↔ n₂ ≤ min M (N - b₂)),
          recursionMap M N b₁ l₁.length y₁ n₁ = recursionMap M N b₂ l₂.length y₂ n₂ := by
        intro l₁ l₂ hl
        subst hl
        intro y₁ y₂ hy_pt b₁ b₂ hb_min hn_eq
        have hy_fun : y₁ = y₂ := funext fun j ↦ funext fun tup ↦ hy_pt j tup
        rw [hy_fun]
        have hden : recursionDenom M N b₁ l₁.length y₂ =
            recursionDenom M N b₂ l₁.length y₂ := by
          simp only [recursionDenom_def, hb_min]
        rw [recursionMap_def, recursionMap_def, hden]
        by_cases h1 : n₁ ≤ min M (N - b₁)
        · have h2 : n₂ ≤ min M (N - b₂) := hn_eq.mp h1
          rw [ite_eq_left h1, ite_eq_left h2]
          rcases hn with rfl | ⟨hn1, hn2⟩
          · rfl
          · have hnum1 : recursionNum M N l₁.length y₂ n₁ =
                ∑ ns ∈ Fintype.piFinset (fun _ : Fin l₁.length ↦ Finset.Icc 0 M),
                  ∏ j : Fin l₁.length, y₂ j fun i ↦
                    ns ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩ := by
              rw [recursionNum_def, allowedRange_eq_Icc_of_le hα0 (by linarith) N n₁ hn1]
            have hnum2 : recursionNum M N l₁.length y₂ n₂ =
                ∑ ns ∈ Fintype.piFinset (fun _ : Fin l₁.length ↦ Finset.Icc 0 M),
                  ∏ j : Fin l₁.length, y₂ j fun i ↦
                    ns ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩ := by
              rw [recursionNum_def, allowedRange_eq_Icc_of_le hα0 (by linarith) N n₂ hn2]
            rw [hnum1, hnum2]
        · have h2 : ¬ n₂ ≤ min M (N - b₂) := fun h ↦ h1 (hn_eq.mpr h)
          rw [ite_eq_right h1, ite_eq_right h2]
      refine hcongr_vs _ _ hvs _ _ (fun j tup ↦ ?_) _ _ hmin_eq hn_iff
      have hidx : (U.filter fun u ↦ G.Adj v u ∧ β₁ u = none).toList[j.1] =
          (U.filter fun u ↦ G.Adj v u ∧ β₂ u = none).toList[(⟨j.1, hvs ▸ j.2⟩ :
            Fin (U.filter fun u ↦ G.Adj v u ∧ β₂ u = none).toList.length).1] := by
        have hget : ∀ (l₁ l₂ : List V) (hl : l₁ = l₂) (j₁ : Fin l₁.length) (j₂ : Fin l₂.length),
            j₁.1 = j₂.1 → l₁[j₁.1] = l₂[j₂.1] := fun l₁ l₂ hl j₁ j₂ hj ↦ by
          subst hl
          have hfeq : j₁ = j₂ := Fin.ext hj
          subst hfeq
          rfl
        exact hget _ _ hvs j ⟨j.1, hvs ▸ j.2⟩ rfl
      have hpref :
          takePrefixAssign β₂ (U.filter fun u ↦ G.Adj v u ∧ β₁ u = none).toList
            j.1 (Fin.init tup) =
          takePrefixAssign β₂ (U.filter fun u ↦ G.Adj v u ∧ β₂ u = none).toList
            j.1 (Fin.init tup) :=
        congrArg (fun l ↦ takePrefixAssign β₂ l j.1 (Fin.init tup)) hvs
      have heq_y :
          approxProb G (U.erase v) k'
            (U.filter fun u ↦ G.Adj v u ∧ β₁ u = none).toList[j.1] α
            (tup (Fin.last j.1)) N
            (takePrefixAssign β₁ (U.filter fun u ↦ G.Adj v u ∧ β₁ u = none).toList
              j.1 (Fin.init tup)) =
          approxProb G (U.erase v) k'
            (U.filter fun u ↦ G.Adj v u ∧ β₁ u = none).toList[j.1] α
            (tup (Fin.last j.1)) N
            (takePrefixAssign β₂ (U.filter fun u ↦ G.Adj v u ∧ β₁ u = none).toList
              j.1 (Fin.init tup)) := by
        refine ih (U.erase v) _ (Or.inl rfl) ?_
        exact takePrefixAssign_alpha_congr A (fun w hw ↦ hβ w (Finset.mem_of_mem_erase hw))
          _ j.1 (Fin.init tup) (Fin.init tup) (fun i ↦ Or.inl rfl)
      rw [heq_y, hidx, hpref]
    · have hf2 : ¬ IsFeasibleAssign G U M N β₂ := fun h ↦ hf (hfeas_iff.mpr h)
      rw [approxProb_eq_zero_of_not_feasible G (k' + 1) v α n₁ N hf,
          approxProb_eq_zero_of_not_feasible G (k' + 1) v α n₂ N hf2]

/-- **Feasible Probability Distribution Preservation**: for `0 ≤ α ≤ 1/2` and feasible `β`,
`n ↦ approxProb G U k v α n N β` is a feasible probability distribution. -/
theorem approxProb_isFeasibleProbDist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : ℕ) (v : V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (N : ℕ) {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) :
    IsFeasibleProbDist α N (fun n ↦ approxProb G U k v α n N β) := by
  induction k generalizing U v β with
  | zero =>
    let M := allowedUpper α N
    let A := alphaFloor α N
    let b := maxNeighborConstraint G U β v
    let K := min M (N - b)
    have hsum : A + M ≤ N := alphaFloor_add_allowedUpper_le hα0 (by linarith) N
    have hAM : A ≤ M := alphaFloor_le_allowedUpper hα1 N
    have hbM : b ≤ M := maxNeighborConstraint_le hβ v
    have hAK : A ≤ K := le_min hAM (by omega)
    have hKM : K ≤ M := min_le_left M (N - b)
    have hfn : (fun n ↦ approxProb G U 0 v α n N β) =
        fun n ↦ if n ≤ K then 1 / ((K : ℝ) + 1) else 0 := by
      funext n
      rw [approxProb_zero]
      dsimp only
      by_cases hn : n ≤ K
      · rw [ite_eq_right (not_or.mpr ⟨not_not.mpr hβ, not_not.mpr hn⟩), ite_eq_left hn]
      · rw [ite_eq_left (Or.inr hn), ite_eq_right hn]
    rw [hfn, isFeasibleProbDist_def]
    refine ⟨fun n ↦ ?_, fun n hn ↦ ?_, ?_, fun n hn ↦ ?_, fun n₁ n₂ hn1 hn2 ↦ ?_⟩
    · split_ifs <;> positivity
    · have hnot : ¬ n ≤ K := by omega
      rw [ite_eq_right hnot]
    · have hsub : Finset.Icc 0 K ⊆ Finset.Icc 0 M := Finset.Icc_subset_Icc_right hKM
      have hcut : ∑ n ∈ Finset.Icc 0 M, (if n ≤ K then (1 : ℝ) / ((K : ℝ) + 1) else 0) =
          ∑ n ∈ Finset.Icc 0 K, ((1 : ℝ) / ((K : ℝ) + 1)) := by
        rw [← Finset.sum_sdiff hsub]
        have hzero : ∑ n ∈ Finset.Icc 0 M \ Finset.Icc 0 K,
            (if n ≤ K then (1 : ℝ) / ((K : ℝ) + 1) else 0) = 0 := by
          refine Finset.sum_eq_zero fun n hn ↦ ?_
          simp only [Finset.mem_sdiff, Finset.mem_Icc, not_and, not_le] at hn
          rw [ite_eq_right (not_le_of_gt (hn.2 hn.1.1))]
        have hcongr : ∑ n ∈ Finset.Icc 0 K,
            (if n ≤ K then (1 : ℝ) / ((K : ℝ) + 1) else 0) =
            ∑ _n ∈ Finset.Icc 0 K, ((1 : ℝ) / ((K : ℝ) + 1)) := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [ite_eq_left (Finset.mem_Icc.mp hn).2]
        rw [hzero, zero_add, hcongr]
      rw [hcut, Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
      have hpos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
      push_cast
      exact mul_one_div_cancel hpos.ne'
    · by_cases hk1 : n + 1 ≤ K
      · have hk0 : n ≤ K := Nat.le_of_succ_le hk1
        rw [ite_eq_left hk1, ite_eq_left hk0]
      · rw [ite_eq_right hk1]
        split_ifs <;> positivity
    · rw [ite_eq_left (hn1.trans hAK), ite_eq_left (hn2.trans hAK)]
  | succ k' ih =>
    let M := allowedUpper α N
    let b := maxNeighborConstraint G U β v
    let vs := (U.filter fun u ↦ G.Adj v u ∧ β u = none).toList
    let y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ := fun j tup ↦
      approxProb G (U.erase v) k' vs[j.1] α (tup (Fin.last j.1)) N
        (takePrefixAssign β vs j.1 (Fin.init tup))
    have hfn : (fun n ↦ approxProb G U (k' + 1) v α n N β) =
        recursionMap M N b vs.length y := by
      funext n
      exact approxProb_succ_of_feasible G k' v α n N hβ
    have hy : IsFeasibleMarginalDist G (U.erase v) α N β vs y := by
      rw [isFeasibleMarginalDist_def]
      refine ⟨fun j tup ↦ approxProb_nonneg G _ _ _ _ _ _ _, fun j p hp ↦ ?_,
        fun j tup htup ↦ ?_, fun j tup₁ tup₂ h1 h2 ↦ ?_⟩
      · have hslice : (fun i ↦ y j (Fin.snoc p i)) =
            fun i ↦ approxProb G (U.erase v) k' vs[j.1] α i N
              (takePrefixAssign β vs j.1 p) := by
          funext i
          dsimp only [y]
          rw [Fin.snoc_last, Fin.init_snoc]
        rw [hslice]
        exact ih (U.erase v) vs[j.1] hp
      · let β_p := takePrefixAssign β vs j.1 (Fin.init tup)
        by_cases hp : IsFeasibleAssign G (U.erase v) M N β_p
        · have hvj_mem := List.getElem_mem j.2
          have hvj_filt : vs[j.1] ∈ U.filter fun u ↦ G.Adj v u ∧ β u = none :=
            Finset.mem_toList.mp hvj_mem
          have hvj_spec := Finset.mem_filter.mp hvj_filt
          have hvjU : vs[j.1] ∈ U.erase v :=
            Finset.mem_erase.mpr ⟨(G.ne_of_adj hvj_spec.2.1).symm, hvj_spec.1⟩
          have hMN : M ≤ N := allowedUpper_le hα0 N
          have hnot_upd : ¬ IsFeasibleAssign G (U.erase v) M N
              (Function.update β_p vs[j.1] (some (tup (Fin.last j.1)))) := by
            rwa [← takePrefixAssign_succ_eq_init β vs j.2 tup]
          rw [isFeasibleAssign_update_iff hMN hp hvjU] at hnot_upd
          have hbN : maxNeighborConstraint G (U.erase v) β_p vs[j.1] ≤ N :=
            (maxNeighborConstraint_le hp vs[j.1]).trans hMN
          have hnot_le : ¬ tup (Fin.last j.1) ≤
              min M (N - maxNeighborConstraint G (U.erase v) β_p vs[j.1]) := by
            intro hle
            have h1 := hle.trans (min_le_left _ _)
            have h2 := hle.trans (min_le_right _ _)
            exact hnot_upd ⟨h1, by omega⟩
          cases k' with
          | zero =>
            dsimp only [y]
            rw [approxProb_zero]
            dsimp only
            rw [ite_eq_left (Or.inr hnot_le)]
          | succ k'' =>
            dsimp only [y]
            rw [approxProb_succ]
            dsimp only
            rw [ite_eq_left (Or.inr hnot_le)]
        · exact approxProb_eq_zero_of_not_feasible G k' vs[j.1] α (tup (Fin.last j.1)) N hp
      · refine approxProb_alpha_congr G (U.erase v) k' vs[j.1] hα0 hα1 N
          (Or.inr ⟨h1 (Fin.last j.1), h2 (Fin.last j.1)⟩) ?_
        exact takePrefixAssign_alpha_congr (alphaFloor α N) (fun w _ ↦ Or.inl rfl) vs j.1
          (Fin.init tup₁) (Fin.init tup₂) (fun i ↦ Or.inr ⟨h1 i.castSucc, h2 i.castSucc⟩)
    rw [hfn]
    exact closure_recursionMap hα0 hα1 (maxNeighborConstraint_le hβ v)
      (isFeasibleAssign_erase v hβ) hy

private lemma approxProb_inner_isFeasibleMarginalDist {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k' : ℕ) (v : V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (N : ℕ) (β : V → Option ℕ) :
    let vs := (U.filter fun u ↦ G.Adj v u ∧ β u = none).toList
    let y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ := fun j tup ↦
      approxProb G (U.erase v) k' vs[j.1] α (tup (Fin.last j.1)) N
        (takePrefixAssign β vs j.1 (Fin.init tup))
    IsFeasibleMarginalDist G (U.erase v) α N β vs y := by
  intro vs y
  let M := allowedUpper α N
  rw [isFeasibleMarginalDist_def]
  refine ⟨fun j tup ↦ approxProb_nonneg G _ _ _ _ _ _ _, fun j p hp ↦ ?_,
    fun j tup htup ↦ ?_, fun j tup₁ tup₂ h1 h2 ↦ ?_⟩
  · have hslice : (fun i ↦ y j (Fin.snoc p i)) =
        fun i ↦ approxProb G (U.erase v) k' vs[j.1] α i N (takePrefixAssign β vs j.1 p) := by
      funext i
      dsimp only [y]
      rw [Fin.snoc_last, Fin.init_snoc]
    rw [hslice]
    exact approxProb_isFeasibleProbDist G (U.erase v) k' vs[j.1] hα0 hα1 N hp
  · let β_p := takePrefixAssign β vs j.1 (Fin.init tup)
    by_cases hp : IsFeasibleAssign G (U.erase v) M N β_p
    · have hvj_mem := List.getElem_mem j.2
      have hvj_spec := Finset.mem_filter.mp (Finset.mem_toList.mp hvj_mem)
      have hvjU : vs[j.1] ∈ U.erase v :=
        Finset.mem_erase.mpr ⟨(G.ne_of_adj hvj_spec.2.1).symm, hvj_spec.1⟩
      have hMN : M ≤ N := allowedUpper_le hα0 N
      have hnot_upd : ¬ IsFeasibleAssign G (U.erase v) M N
          (Function.update β_p vs[j.1] (some (tup (Fin.last j.1)))) := by
        rwa [← takePrefixAssign_succ_eq_init β vs j.2 tup]
      rw [isFeasibleAssign_update_iff hMN hp hvjU] at hnot_upd
      have hbN : maxNeighborConstraint G (U.erase v) β_p vs[j.1] ≤ N :=
        (maxNeighborConstraint_le hp vs[j.1]).trans hMN
      have hnot_le : ¬ tup (Fin.last j.1) ≤
          min M (N - maxNeighborConstraint G (U.erase v) β_p vs[j.1]) := by
        intro hle
        have h1 := hle.trans (min_le_left _ _)
        have h2 := hle.trans (min_le_right _ _)
        exact hnot_upd ⟨h1, by omega⟩
      cases k' with
      | zero =>
        dsimp only [y]
        rw [approxProb_zero]
        dsimp only
        rw [ite_eq_left (Or.inr hnot_le)]
      | succ k'' =>
        dsimp only [y]
        rw [approxProb_succ]
        dsimp only
        rw [ite_eq_left (Or.inr hnot_le)]
    · exact approxProb_eq_zero_of_not_feasible G k' vs[j.1] α (tup (Fin.last j.1)) N hp
  · refine approxProb_alpha_congr G (U.erase v) k' vs[j.1] hα0 hα1 N
      (Or.inr ⟨h1 (Fin.last j.1), h2 (Fin.last j.1)⟩) ?_
    exact takePrefixAssign_alpha_congr (alphaFloor α N) (fun w _ ↦ Or.inl rfl) vs j.1
      (Fin.init tup₁) (Fin.init tup₂) (fun i ↦ Or.inr ⟨h1 i.castSucc, h2 i.castSucc⟩)

private lemma approxProb_inner_isPrefixAlphaInvariant {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k' : ℕ) (v : V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (N : ℕ) (β : V → Option ℕ) :
    let vs := (U.filter fun u ↦ G.Adj v u ∧ β u = none).toList
    let y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ := fun j tup ↦
      approxProb G (U.erase v) k' vs[j.1] α (tup (Fin.last j.1)) N
        (takePrefixAssign β vs j.1 (Fin.init tup))
    IsPrefixAlphaInvariant α N y := by
  intro vs y
  rw [isPrefixAlphaInvariant_def]
  intro j tup₁ tup₂ htup
  dsimp only [y]
  refine approxProb_alpha_congr G (U.erase v) k' vs[j.1] hα0 hα1 N (htup (Fin.last j.1)) ?_
  exact takePrefixAssign_alpha_congr (alphaFloor α N) (fun w _ ↦ Or.inl rfl) vs j.1
    (Fin.init tup₁) (Fin.init tup₂) fun i ↦ htup i.castSucc

end FeasibilityAndCongruence

/-! ### 3. Geometric Error Bound and Work Complexity of `ApproxProb` -/

section ApproxProbBounds

private lemma marginalProb_le_one {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {M N : ℕ}
    {β : V → Option ℕ} {v : V} (hv : v ∈ U) (hvn : β v = none) (nStar : ℕ) :
    marginalProb G U M N β v nStar ≤ 1 := by
  by_cases hZ : partitionFn G U M N β = 0
  · rw [marginalProb_def, ite_eq_left hZ]
    exact zero_le_one
  · by_cases hn : nStar ≤ M
    · have hpos : 0 < partitionFn G U M N β := Nat.pos_of_ne_zero hZ
      have hsum := sum_marginalProb_eq_one (G := G) (U := U) (M := M) (N := N) hpos hv hvn
      rw [← hsum]
      exact Finset.single_le_sum (fun m _ ↦ marginalProb_nonneg G U M N β v m)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le _, hn⟩)
    · rw [marginalProb_eq_zero_of_gt v hv (Nat.lt_of_not_ge hn)]
      exact zero_le_one

private lemma filter_neighbors_length_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (β : V → Option ℕ) (v : V) :
    (U.filter fun u ↦ G.Adj v u ∧ β u = none).toList.length ≤ G.degree v := by
  rw [Finset.length_toList, ← G.card_neighborFinset_eq_degree]
  refine Finset.card_le_card fun u hu ↦ ?_
  rw [Finset.mem_filter] at hu
  exact (G.mem_neighborFinset v u).mpr hu.2.1

private lemma partitionFn_update_eq_sum_of_list {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {M N : ℕ} (hMN : M ≤ N)
    {β : V → Option ℕ} {v : V} (hv : v ∈ U) (hvn : β v = none) {n : ℕ}
    (hnM : n ≤ M) (hnb : n + maxNeighborConstraint G U β v ≤ N)
    (vs : List V) (hnd : vs.Nodup)
    (hmem : ∀ u, u ∈ vs ↔ u ∈ U ∧ G.Adj v u ∧ β u = none) :
    partitionFn G U M N (Function.update β v (some n)) =
      ∑ ns ∈ Fintype.piFinset (fun _ : Fin vs.length ↦ allowedRange M N n),
        partitionFn G (U.erase v) M N (assignPrefix β vs ns) := by
  let vs₀ := unconstrainedNeighbors G U β v
  have hnd₀ : vs₀.Nodup := nodup_unconstrainedNeighbors G U β v
  have hmem_equiv : ∀ u, u ∈ vs ↔ u ∈ vs₀ := fun u ↦
    (hmem u).trans (mem_unconstrainedNeighbors_iff G).symm
  let toFun : Fin vs.length → Fin vs₀.length := fun i ↦
    ⟨vs₀.idxOf vs[i.1], List.idxOf_lt_length_of_mem ((hmem_equiv _).mp (List.getElem_mem i.2))⟩
  let invFun : Fin vs₀.length → Fin vs.length := fun j ↦
    ⟨vs.idxOf vs₀[j.1], List.idxOf_lt_length_of_mem ((hmem_equiv _).mpr (List.getElem_mem j.2))⟩
  have hto_get : ∀ i : Fin vs.length, vs₀[(toFun i).1] = vs[i.1] := fun i ↦
    List.getElem_idxOf (toFun i).2
  have hinv_get : ∀ j : Fin vs₀.length, vs[(invFun j).1] = vs₀[j.1] := fun j ↦
    List.getElem_idxOf (invFun j).2
  have hleft_inv : ∀ i, invFun (toFun i) = i := fun i ↦
    List.nodup_iff_injective_getElem.mp hnd ((hinv_get (toFun i)).trans (hto_get i))
  have hright_inv : ∀ j, toFun (invFun j) = j := fun j ↦
    List.nodup_iff_injective_getElem.mp hnd₀ ((hto_get (invFun j)).trans (hinv_get j))
  have hassign_eq : ∀ ns : Fin vs.length → ℕ,
      assignPrefix β vs ns = assignPrefix β vs₀ (fun j ↦ ns (invFun j)) := by
    intro ns
    funext w
    by_cases hw : w ∈ vs
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
      have hw₀ : vs[i] = vs₀[(toFun ⟨i, hi⟩).1] := (hto_get ⟨i, hi⟩).symm
      rw [assignPrefix_apply_getElem β vs hnd ns ⟨i, hi⟩]
      conv_rhs => rw [hw₀]
      rw [assignPrefix_apply_getElem β vs₀ hnd₀ (fun j ↦ ns (invFun j)) (toFun ⟨i, hi⟩),
        hleft_inv ⟨i, hi⟩]
    · have hw₀ : w ∉ vs₀ := fun h ↦ hw ((hmem_equiv _).mpr h)
      rw [assignPrefix_apply_not_mem β vs ns hw,
          assignPrefix_apply_not_mem β vs₀ _ hw₀]
  rw [partitionFn_update_eq_sum hMN hv hvn hnM hnb]
  symm
  refine Finset.sum_bij' (fun ns _ j ↦ ns (invFun j)) (fun ns₀ _ i ↦ ns₀ (toFun i))
    ?_ ?_ ?_ ?_ ?_
  · intro ns hns
    rw [Fintype.mem_piFinset] at hns ⊢
    exact fun j ↦ hns (invFun j)
  · intro ns₀ hns₀
    rw [Fintype.mem_piFinset] at hns₀ ⊢
    exact fun i ↦ hns₀ (toFun i)
  · intro ns _
    funext i
    exact congrArg ns (hleft_inv i)
  · intro ns₀ _
    funext j
    exact congrArg ns₀ (hright_inv j)
  · intro ns _
    rw [hassign_eq ns]

private lemma recursive_deconstruction_of_list {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {M N : ℕ} (hMN : M ≤ N)
    {β : V → Option ℕ} (hβ : IsFeasibleAssign G U M N β) {v : V} (hv : v ∈ U) (hvn : β v = none)
    {n : ℕ} (hnM : n ≤ M) (hnb : n + maxNeighborConstraint G U β v ≤ N)
    (vs : List V) (hnd : vs.Nodup)
    (hmem : ∀ u, u ∈ vs ↔ u ∈ U ∧ G.Adj v u ∧ β u = none) :
    marginalProb G U M N β v n =
      marginalProb G U M N β v 0 *
        recursionNum M N vs.length (trueMarginals G (U.erase v) M N β vs) n := by
  have hZpos : 0 < partitionFn G U M N β := (isFeasibleAssign_iff_partitionFn_pos hMN).mp hβ
  have hZne : partitionFn G U M N β ≠ 0 := hZpos.ne'
  have hU'pos : 0 < partitionFn G (U.erase v) M N β :=
    (isFeasibleAssign_iff_partitionFn_pos hMN).mp (isFeasibleAssign_erase v hβ)
  have hU'ne : (partitionFn G (U.erase v) M N β : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hU'pos.ne'
  have hdecon := recursive_deconstruction_mul (G := G) (U.erase v) M N vs hnd β
    (fun w hw ↦ ((hmem w).mp hw).2.2) (allowedRange M N n)
  have hsum := partitionFn_update_eq_sum_of_list hMN hv hvn hnM hnb vs hnd hmem
  have hsumR : (partitionFn G U M N (Function.update β v (some n)) : ℝ) =
      ∑ ns ∈ Fintype.piFinset (fun _ : Fin vs.length ↦ allowedRange M N n),
        (partitionFn G (U.erase v) M N (assignPrefix β vs ns) : ℝ) := by
    exact_mod_cast hsum
  have hU_eq : recursionNum M N vs.length (trueMarginals G (U.erase v) M N β vs) n =
      (partitionFn G U M N (Function.update β v (some n)) : ℝ) /
        (partitionFn G (U.erase v) M N β : ℝ) := by
    rw [eq_div_iff hU'ne, mul_comm, recursionNum_def, hdecon, hsumR]
  rw [marginalProb_def, ite_eq_right hZne, marginalProb_def, ite_eq_right hZne,
    partitionFn_update_zero hMN hv hvn, hU_eq, mul_comm, div_mul_div_cancel₀ hU'ne]

private lemma normalizing_term_of_list {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {M N : ℕ} (hMN : M ≤ N)
    {β : V → Option ℕ} (hβ : IsFeasibleAssign G U M N β) {v : V} (hv : v ∈ U) (hvn : β v = none)
    (vs : List V) (hnd : vs.Nodup)
    (hmem : ∀ u, u ∈ vs ↔ u ∈ U ∧ G.Adj v u ∧ β u = none) :
    marginalProb G U M N β v 0 =
      (recursionDenom M N (maxNeighborConstraint G U β v) vs.length
        (trueMarginals G (U.erase v) M N β vs))⁻¹ := by
  let b := maxNeighborConstraint G U β v
  have hZpos : 0 < partitionFn G U M N β := (isFeasibleAssign_iff_partitionFn_pos hMN).mp hβ
  have hsum1 : ∑ m ∈ Finset.Icc 0 M, marginalProb G U M N β v m = 1 :=
    sum_marginalProb_eq_one hZpos hv hvn
  have hzero : ∀ m ∈ Finset.Icc 0 M, min M (N - b) < m → marginalProb G U M N β v m = 0 := by
    intro m _ hlt
    have hnot : ¬ IsFeasibleAssign G U M N (Function.update β v (some m)) := by
      rw [isFeasibleAssign_update_iff hMN hβ hv]
      intro ⟨_, hmb⟩
      have hmin : min M (N - b) = N - b := min_eq_right (by omega)
      omega
    have h0 : partitionFn G U M N (Function.update β v (some m)) = 0 :=
      partitionFn_eq_zero_of_not_feasible hMN hnot
    rw [marginalProb_def]
    split_ifs <;> simp [h0]
  have hsub : Finset.Icc 0 (min M (N - b)) ⊆ Finset.Icc 0 M :=
    Finset.Icc_subset_Icc_right (min_le_left _ _)
  have hsum2 : ∑ m ∈ Finset.Icc 0 (min M (N - b)), marginalProb G U M N β v m = 1 := by
    rw [← hsum1]
    refine Finset.sum_subset hsub fun m hm hnot ↦ hzero m hm ?_
    simp only [Finset.mem_Icc, not_and, not_le] at hm hnot
    exact hnot hm.1
  have hbN : b ≤ N := (maxNeighborConstraint_le hβ v).trans hMN
  have hmul : ∑ m ∈ Finset.Icc 0 (min M (N - b)), marginalProb G U M N β v m =
      marginalProb G U M N β v 0 *
        recursionDenom M N b vs.length (trueMarginals G (U.erase v) M N β vs) := by
    rw [recursionDenom_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm' := Finset.mem_Icc.mp hm
    exact recursive_deconstruction_of_list hMN hβ hv hvn (hm'.2.trans (min_le_left _ _))
      (by have := hm'.2.trans (min_le_right _ _); omega) vs hnd hmem
  rw [hmul] at hsum2
  exact eq_inv_of_mul_eq_one_left hsum2

private lemma marginalProb_eq_recursionMap_of_list {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {U : Finset V} {M N : ℕ} (hMN : M ≤ N)
    {β : V → Option ℕ} (hβ : IsFeasibleAssign G U M N β) {v : V} (hv : v ∈ U) (hvn : β v = none)
    {n : ℕ} (hnM : n ≤ M) (vs : List V) (hnd : vs.Nodup)
    (hmem : ∀ u, u ∈ vs ↔ u ∈ U ∧ G.Adj v u ∧ β u = none) :
    marginalProb G U M N β v n =
      recursionMap M N (maxNeighborConstraint G U β v) vs.length
        (trueMarginals G (U.erase v) M N β vs) n := by
  let b := maxNeighborConstraint G U β v
  rw [recursionMap_def]
  by_cases hn : n ≤ min M (N - b)
  · rw [ite_eq_left hn]
    have hbN : b ≤ N := (maxNeighborConstraint_le hβ v).trans hMN
    have hnb : n + b ≤ N := by
      have := hn.trans (min_le_right _ _)
      omega
    rw [recursive_deconstruction_of_list hMN hβ hv hvn hnM hnb vs hnd hmem,
      normalizing_term_of_list hMN hβ hv hvn vs hnd hmem, inv_mul_eq_div]
  · rw [ite_eq_right hn]
    have hnot : ¬ IsFeasibleAssign G U M N (Function.update β v (some n)) := by
      rw [isFeasibleAssign_update_iff hMN hβ hv]
      intro ⟨_, hnb⟩
      exact hn (le_min hnM (by omega))
    have h0 : partitionFn G U M N (Function.update β v (some n)) = 0 :=
      partitionFn_eq_zero_of_not_feasible hMN hnot
    rw [marginalProb_def]
    split_ifs <;> simp [h0]

/-- **Lemma (Probability Approximation from Explicit Gradient Bound)**
(Lemma 16, `sections/algorithms.tex:53–75`):
for `0 ≤ α ≤ 1/2`, feasible `β`, maximum degree `≤ Δ`, `v ∈ U`, `β v = none`, and a uniform
gradient bound `‖∇ f_{n,b}(z)‖₁ ≤ c` across all subgraphs and feasible marginals,
`|approxProb - marginalProb| ≤ c ^ k`. -/
theorem approxProb_error_bound_of_gradBound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : ℕ) (v : V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (nStar N Δ : ℕ) {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) (hΔ : ∀ w, G.degree w ≤ Δ)
    (hv : v ∈ U) (hvn : β v = none)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hgrad : ∀ {U' : Finset V} {b : ℕ} {β' : V → Option ℕ} {vs : List V}
      {z : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ} {n : ℕ},
      b ≤ allowedUpper α N →
      IsFeasibleAssign G U' (allowedUpper α N) N β' →
      vs.Nodup → (∀ u ∈ vs, β' u = none) → vs.length ≤ Δ →
      IsFeasibleMarginalDist G U' α N β' vs z → IsPrefixAlphaInvariant α N z →
      n ≤ min (allowedUpper α N) (N - b) →
      gradL1Norm (allowedUpper α N) N b vs.length z n ≤ c) :
    |approxProb G U k v α nStar N β -
        marginalProb G U (allowedUpper α N) N β v nStar| ≤ c ^ k := by
  let M := allowedUpper α N
  induction k generalizing U v nStar β with
  | zero =>
    rw [pow_zero, abs_sub_le_iff]
    constructor <;> linarith [approxProb_nonneg G U 0 v α nStar N β,
      approxProb_le_one G U 0 v α nStar N β,
      marginalProb_nonneg G U M N β v nStar,
      marginalProb_le_one (G := G) (M := M) (N := N) hv hvn nStar]
  | succ k' ih =>
    by_cases hnM : nStar ≤ M
    · let vs := (U.filter fun u ↦ G.Adj v u ∧ β u = none).toList
      let b := maxNeighborConstraint G U β v
      let y : ∀ j : Fin vs.length, (Fin (j.1 + 1) → ℕ) → ℝ := fun j tup ↦
        approxProb G (U.erase v) k' vs[j.1] α (tup (Fin.last j.1)) N
          (takePrefixAssign β vs j.1 (Fin.init tup))
      let x := trueMarginals G (U.erase v) M N β vs
      have hMN : M ≤ N := allowedUpper_le hα0 N
      have hnd : vs.Nodup := Finset.nodup_toList _
      have hmem : ∀ u, u ∈ vs ↔ u ∈ U ∧ G.Adj v u ∧ β u = none := fun u ↦ by
        simp [vs]
      have hvsU : ∀ u ∈ vs, u ∈ U.erase v := fun u hu ↦
        Finset.mem_erase.mpr ⟨(G.ne_of_adj ((hmem u).mp hu).2.1).symm, ((hmem u).mp hu).1⟩
      have hvsβ : ∀ u ∈ vs, β u = none := fun u hu ↦ ((hmem u).mp hu).2.2
      have hbM : b ≤ M := maxNeighborConstraint_le hβ v
      have hβ_erase : IsFeasibleAssign G (U.erase v) M N β := isFeasibleAssign_erase v hβ
      have hx_feas :=
        trueMarginals_isFeasibleMarginalDist (G := G) (U.erase v) hα0 hα1 N β vs hnd hvsU hvsβ
      have hx_inv :=
        trueMarginals_isPrefixAlphaInvariant (G := G) (U.erase v) hα0 hα1 N β vs hnd hvsU hvsβ
      have hy_feas := approxProb_inner_isFeasibleMarginalDist G U k' v hα0 hα1 N β
      have hy_inv := approxProb_inner_isPrefixAlphaInvariant G U k' v hα0 hα1 N β
      have hd_le : vs.length ≤ Δ :=
        (filter_neighbors_length_le G U β v).trans (hΔ v)
      have hcontr := recursionMap_contraction_of_gradBound hα0 hα1 hbM hβ_erase
        hy_feas hy_inv hx_feas hx_inv (n := nStar) hc0 fun hz hz_inv hn' ↦
          hgrad hbM hβ_erase hnd hvsβ hd_le hz hz_inv hn'
      have happrox_eq :
          approxProb G U (k' + 1) v α nStar N β = recursionMap M N b vs.length y nStar :=
        approxProb_succ_of_feasible G k' v α nStar N hβ
      have hmarg_eq : marginalProb G U M N β v nStar = recursionMap M N b vs.length x nStar :=
        marginalProb_eq_recursionMap_of_list hMN hβ hv hvn hnM vs hnd hmem
      have hsup_le : supNormDiff vs.length M y x ≤ c ^ k' := by
        rw [supNormDiff_def]
        split_ifs with hlen
        · refine Finset.sup'_le _ _ fun j _ ↦ Finset.sup'_le _ _ fun tup _ ↦ ?_
          let β_p := takePrefixAssign β vs j.1 (Fin.init tup)
          let n_j := tup (Fin.last j.1)
          have hy_pt : y j tup = approxProb G (U.erase v) k' vs[j.1] α n_j N β_p := rfl
          have hx_pt : x j tup = marginalProb G (U.erase v) M N β_p vs[j.1] n_j := by
            dsimp only [x, β_p, n_j]
            rw [trueMarginals_def, takePrefixAssign_def]
            simp [Fin.init, Fin.last]
          rw [hy_pt, hx_pt]
          by_cases hβp : IsFeasibleAssign G (U.erase v) M N β_p
          · have hvjU : vs[j.1] ∈ U.erase v := hvsU vs[j.1] (List.getElem_mem j.2)
            have hvjβ : β_p vs[j.1] = none := by
              dsimp only [β_p]
              rw [takePrefixAssign_apply_mem_ge β vs hnd j.2]
              exact hvsβ vs[j.1] (List.getElem_mem j.2)
            exact ih (U.erase v) vs[j.1] n_j hβp hvjU hvjβ
          · rw [approxProb_eq_zero_of_not_feasible G k' vs[j.1] α n_j N hβp,
                marginalProb_eq_zero_of_not_feasible hMN hβp vs[j.1] n_j, sub_self, abs_zero]
            exact pow_nonneg hc0 k'
        · exact pow_nonneg hc0 k'
      rw [happrox_eq, hmarg_eq]
      refine le_trans hcontr ?_
      have h1 : c * supNormDiff vs.length M y x ≤ c * c ^ k' :=
        mul_le_mul_of_nonneg_left hsup_le hc0
      simpa [pow_succ'] using h1
    · have hn_gt : M < nStar := Nat.lt_of_not_ge hnM
      have hnot_min : ¬ nStar ≤ min M (N - maxNeighborConstraint G U β v) := by
        have := min_le_left M (N - maxNeighborConstraint G U β v)
        omega
      have ha0 : approxProb G U (k' + 1) v α nStar N β = 0 := by
        rw [approxProb_succ]
        dsimp only
        rw [ite_eq_left (Or.inr hnot_min)]
      have hm0 : marginalProb G U M N β v nStar = 0 :=
        marginalProb_eq_zero_of_gt v hv hn_gt
      rw [ha0, hm0, sub_self, abs_zero]
      exact pow_nonneg hc0 (k' + 1)

/-- **Lemma 16 (Probability Approximation)** (`sections/algorithms.tex:53–75`):
for `0 ≤ α ≤ 1/2`, feasible `β`, maximum degree `≤ Δ`, `v ∈ U`, and `β v = none`, the estimate
`|approxProb - marginalProb| ≤`
`(corrDecayRatioFactor Δ (allowedUpper α N + 1) (alphaFloor α N + 1)) ^ k`. -/
theorem approxProb_error_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : ℕ) (v : V)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1 / 2) (nStar N Δ : ℕ) {β : V → Option ℕ}
    (hβ : IsFeasibleAssign G U (allowedUpper α N) N β) (hΔ : ∀ w, G.degree w ≤ Δ)
    (hv : v ∈ U) (hvn : β v = none) :
    |approxProb G U k v α nStar N β -
        marginalProb G U (allowedUpper α N) N β v nStar| ≤
      (corrDecayRatioFactor Δ (allowedUpper α N + 1) (alphaFloor α N + 1)) ^ k := by
  let M := allowedUpper α N
  let A := alphaFloor α N
  have hAM : A ≤ M := alphaFloor_le_allowedUpper hα1 N
  have hc0 : 0 ≤ corrDecayRatioFactor Δ (M + 1) (A + 1) :=
    corrDecayRatioFactor_nonneg Δ (Nat.add_le_add_right hAM 1) (Nat.succ_pos A)
  refine approxProb_error_bound_of_gradBound G U k v hα0 hα1 nStar N Δ hβ hΔ hv hvn hc0
    fun {U' b β' vs z n} hb hβ' hnd hvsβ hd_le hz hz_inv hn ↦ ?_
  have hgrad := gradL1Norm_le_corrDecayRatioFactor hα0 hα1 hb hβ' hnd hvsβ hz hz_inv
    (hn.trans (min_le_left _ _))
  have hmono := corrDecayRatioFactor_mono_degree hd_le
    (Nat.add_le_add_right hAM 1) (Nat.succ_pos A)
  exact le_trans hgrad hmono

/-- **Uniform Probability Approximation for All `N ≥ 2`** (`sections/algorithms.tex:53–75`):
for any `Δ` and `α ∈ (alphaThreshold Δ, 1 / 2]`, there exists a uniform constant `c ∈ [0, 1)`
such that for every `N ≥ 2` and every graph of maximum degree `≤ Δ`,
`|approxProb - marginalProb| ≤ c ^ k`. -/
theorem approxProb_error_bound_uniform (Δ : ℕ) {α : ℝ} (hα : alphaThreshold Δ < α)
    (hα1 : α ≤ 1 / 2) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (U : Finset V) (k : ℕ) (v : V) (nStar N : ℕ) {β : V → Option ℕ},
        2 ≤ N →
        IsFeasibleAssign G U (allowedUpper α N) N β → (∀ w, G.degree w ≤ Δ) →
        v ∈ U → β v = none →
        |approxProb G U k v α nStar N β -
            marginalProb G U (allowedUpper α N) N β v nStar| ≤ c ^ k := by
  have hα0 : 0 ≤ α := by
    by_cases hΔ : Δ = 0
    · subst hΔ; rw [alphaThreshold_zero] at hα; exact hα.le
    · exact (lt_trans (alphaThreshold_pos (Nat.pos_of_ne_zero hΔ)) hα).le
  obtain ⟨c, hc0, hc1, hc_grad⟩ := exists_uniform_gradL1Norm_lt Δ hα hα1
  refine ⟨c, hc0, hc1, ?_⟩
  intro V _ _ G _ U k v nStar N β hN2 hβ hΔ hv hvn
  exact approxProb_error_bound_of_gradBound G U k v hα0 hα1 nStar N Δ hβ hΔ hv hvn hc0
    fun hb hβ' hnd hvsβ hd_le hz hz_inv hn ↦
      hc_grad hN2 hb hβ' hnd hvsβ hd_le hz hz_inv hn

/-- **Work Complexity of Algorithm 1 (`ApproxProb`)** (`sections/algorithms.tex:74`):
when `0 ≤ α` and every vertex of `G` has degree at most `Δ`, the work count of
`approxProbWithWork` at depth `k` is at most `((Δ + 2) * (N + 1) ^ (Δ + 1)) ^ (k + 1)`. -/
theorem approxProbWork_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (k : ℕ) (v : V)
    {α : ℝ} (hα0 : 0 ≤ α) (nStar N Δ : ℕ) (β : V → Option ℕ)
    (hΔ : ∀ w, G.degree w ≤ Δ) :
    approxProbWork G U k v α nStar N β ≤ ((Δ + 2) * (N + 1) ^ (Δ + 1)) ^ (k + 1) := by
  let B := (Δ + 2) * (N + 1) ^ (Δ + 1)
  have hB1 : 1 ≤ B := by
    have h1 : 1 ≤ Δ + 2 := by omega
    have h2 : 1 ≤ (N + 1) ^ (Δ + 1) := Nat.one_le_pow _ _ (Nat.succ_pos N)
    exact Nat.mul_le_mul h1 h2
  induction k generalizing U v nStar β with
  | zero =>
    rw [approxProbWork_zero, pow_one]
    exact hB1
  | succ k' ih =>
    rw [approxProbWork_succ]
    dsimp only
    split_ifs
    · exact Nat.one_le_pow _ _ hB1
    · let M := allowedUpper α N
      let vs := (U.filter fun u ↦ G.Adj v u ∧ β u = none).toList
      have hMN : M ≤ N := allowedUpper_le hα0 N
      have hM1 : M + 1 ≤ N + 1 := Nat.add_le_add_right hMN 1
      have hd : vs.length ≤ Δ := (filter_neighbors_length_le G U β v).trans (hΔ v)
      have hpow_main : (M + 1) ^ (vs.length + 1) ≤ (N + 1) ^ (Δ + 1) := by
        refine le_trans (Nat.pow_le_pow_left hM1 _) ?_
        exact Nat.pow_le_pow_right (Nat.succ_pos N) (Nat.add_le_add_right hd 1)
      have hBk : 1 ≤ B ^ (k' + 1) := Nat.one_le_pow _ _ hB1
      have hNpow : 1 ≤ (N + 1) ^ (Δ + 1) := Nat.one_le_pow _ _ (Nat.succ_pos N)
      have hsum_le :
          (∑ j : Fin vs.length,
            ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
              approxProbWork G (U.erase v) k' vs[j.1] α (tup (Fin.last j.1)) N
                (takePrefixAssign β vs j.1 (Fin.init tup))) ≤
            Δ * (N + 1) ^ (Δ + 1) * B ^ (k' + 1) := by
        have hinner : ∀ j : Fin vs.length,
            (∑ _tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
              B ^ (k' + 1)) ≤ (N + 1) ^ (Δ + 1) * B ^ (k' + 1) := by
          intro j
          rw [Finset.sum_const, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin, Nat.card_Icc, Nat.sub_zero, smul_eq_mul]
          refine Nat.mul_le_mul_right _ ?_
          refine le_trans (Nat.pow_le_pow_left hM1 _) ?_
          exact Nat.pow_le_pow_right (Nat.succ_pos N)
            (Nat.le_trans j.2 (Nat.le_trans hd (Nat.le_succ Δ)))
        have hstep1 :
            (∑ j : Fin vs.length,
              ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
                approxProbWork G (U.erase v) k' vs[j.1] α (tup (Fin.last j.1)) N
                  (takePrefixAssign β vs j.1 (Fin.init tup))) ≤
              ∑ j : Fin vs.length,
                ∑ _tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
                  B ^ (k' + 1) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun tup _ ↦
            ih (U.erase v) vs[j.1] (tup (Fin.last j.1)) (takePrefixAssign β vs j.1 (Fin.init tup))
        have hstep2 :
            (∑ j : Fin vs.length,
              ∑ _tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
                B ^ (k' + 1)) ≤
              ∑ _j : Fin vs.length, (N + 1) ^ (Δ + 1) * B ^ (k' + 1) :=
          Finset.sum_le_sum fun j _ ↦ hinner j
        refine le_trans (le_trans hstep1 hstep2) ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
      have h1 : 1 ≤ (N + 1) ^ (Δ + 1) * B ^ (k' + 1) := Nat.mul_le_mul hNpow hBk
      have h2 : (M + 1) ^ (vs.length + 1) ≤ (N + 1) ^ (Δ + 1) * B ^ (k' + 1) :=
        le_trans hpow_main (Nat.le_mul_of_pos_right _ hBk)
      have hsum_add :
          1 + (M + 1) ^ (vs.length + 1) +
            ∑ j : Fin vs.length,
              ∑ tup ∈ Fintype.piFinset (fun _ : Fin (j.1 + 1) ↦ Finset.Icc 0 M),
                approxProbWork G (U.erase v) k' vs[j.1] α (tup (Fin.last j.1)) N
                  (takePrefixAssign β vs j.1 (Fin.init tup)) ≤
            (N + 1) ^ (Δ + 1) * B ^ (k' + 1) + (N + 1) ^ (Δ + 1) * B ^ (k' + 1) +
              Δ * (N + 1) ^ (Δ + 1) * B ^ (k' + 1) :=
        Nat.add_le_add (Nat.add_le_add h1 h2) hsum_le
      have hfac : (N + 1) ^ (Δ + 1) * B ^ (k' + 1) + (N + 1) ^ (Δ + 1) * B ^ (k' + 1) +
            Δ * (N + 1) ^ (Δ + 1) * B ^ (k' + 1) = B ^ (k' + 2) := by
        rw [pow_succ']
        dsimp only [B]
        ring
      exact le_trans hsum_add hfac.le

end ApproxProbBounds

end Papers.arxiv_2312_03906
