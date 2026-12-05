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

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2312_03906.CorrelationDecay

import Mathlib.Algebra.BigOperators.Fin

/-!
# Mathematical Errata Counterexamples for arXiv:2312.03906v1

Constructs explicit, compiling counterexamples under all standing assumptions for every genuine
mathematical discrepancy in Gamarnik--Smedira (`arXiv:2312.03906v1`), proved under standard Lean
axioms.

## Main declarations

- `eq1LiteralLHS`, `eq1_alphaThreshold_counterexample`: Eq. `(1)` (`definitions.tex:26`)
  writes exponent `d` instead of `\Delta`; at `\Delta = 3`, `d = 1`, `\alpha = 47/100`, the
  literal LHS is `1908/2209 < 1` while `corrDecayFactor 3 (47/100) > 1` and `47/100 < α_3`.
- `untruncated_recursionDenom_counterexample`, `untruncated_marginalProb_counterexample`: on
  `K_2` with `N = 6`, `\alpha = 1/3` (`M = 4`), `v = 0`, and `β 1 = some 4` (`b = 4`,
  `N - b = 2 < M`), omitting the `\min(M, N - b)` denominator truncation yields `L_0 = 5 ≠ 3`,
  `U_0 / L_0 = 1/5 ≠ 1/3`, and untruncated normalizing sum `5/3 ≠ 1`.
- `abSame_counterexample_without_alphaInvariance`: on `⊥ : SimpleGraph (Fin 2)` with `N = 6`,
  `\alpha = 1/3`, a strictly positive distribution on `[0, 4]^j` satisfies all conditions of
  `IsFeasibleMarginalDist` yet fails `IsPrefixAlphaInvariant` and violates `AB Same` at `n = 3`.
- `probability_bound_noninteger_counterexample`: at `\alpha = 49/100`, `N = 51`
  (`A = 24, M = 26`), the uniform distribution on `[0, 26]` is feasible yet sums on `[0, 24]`
  to `25/27 < 49/51`.
- `upper_bound_denom_counterexample`, `upper_bound_partialDerivL_counterexample`: at `d = 1`,
  `N = 6`, `\alpha = 1/3`, `M = 4`, `b = 0`, `L_0` and `∂L_0/∂y^0(0)` exceed `(1 - \alpha)N = 4`
  by up to `+1`.
- `counting_algorithm_rhs_typo_counterexample`: for any `m ≥ 2` and exact estimates (`δ = 0`),
  `Z_hat / Z = 1` satisfies the `1 - O(1/m)` lower bound yet exceeds `c / m` whenever `c < m`.
- `half_le_volume_counterexample`: for `main.tex:127, 246`, when `1 / 2 < α ≤ 1` and `m ≥ 1`,
  `polytopeVolume (restrictedIndepSetPolytope G α) = (1 - α) ^ m ≠ (1 / 2) ^ m` (and `0` when
  `1 < α`), with explicit witness `α = 3 / 4`, `G = ⊥ : SimpleGraph (Fin 1)` giving
  `1 / 4 ≠ 1 / 2`.

## Source correspondence

- `main.tex` (lines 127, 246)
- `sections/definitions.tex` (lines 26, 118–119)
- `sections/preliminaries.tex` (lines 42–53, 62–74, 110–119)
- `sections/correlation_decay.tex` (lines 45–55, 80–100)
- `sections/algorithms.tex` (lines 42, 109–127)
-/

public section

namespace Papers.arxiv_2312_03906

/-! ### 1. Equation (1): Degree vs. Exponent Typo -/

section Eq1Counterexample

/-- The literal left-hand side of Equation `(1)` (`sections/definitions.tex:26`) with `Δ` in
the prefactor and separate exponent parameter `d`. -/
noncomputable def eq1LiteralLHS (Δ d : ℕ) (α : ℝ) : ℝ :=
  (2 * (Δ : ℝ) * (1 - α) / α) * (((1 - α) / α) ^ d - 1)

lemma eq1LiteralLHS_def (Δ d : ℕ) (α : ℝ) :
    eq1LiteralLHS Δ d α = (2 * (Δ : ℝ) * (1 - α) / α) * (((1 - α) / α) ^ d - 1) := by rfl

private lemma eq1LiteralLHS_one_eq (Δ : ℕ) (α : ℝ) :
    eq1LiteralLHS Δ 1 α = (Δ : ℝ) * corrDecayFactor 1 α := by
  rw [eq1LiteralLHS_def, corrDecayFactor_def]
  push_cast
  ring

/-- **Counterexample to literal Equation (1)** (`sections/definitions.tex:26`):
with `Δ = 3` and `d = 1`, at `α = 47 / 100` the literal LHS equals `1908 / 2209 < 1` while
`corrDecayFactor 3 (47 / 100) > 1` and `47 / 100 < alphaThreshold 3`; moreover, the unique
solution `α₀ ∈ (0, 1 / 2)` to the `d = 1` equation satisfies
`α₀ < 47 / 100 < alphaThreshold 3`. -/
theorem eq1_alphaThreshold_counterexample :
    eq1LiteralLHS 3 1 (47 / 100) = 1908 / 2209 ∧
    eq1LiteralLHS 3 1 (47 / 100) < 1 ∧
    1 < corrDecayFactor 3 (47 / 100) ∧
    (47 / 100 : ℝ) < alphaThreshold 3 ∧
    (∃ α₀ ∈ Set.Ioo (0 : ℝ) (1 / 2), eq1LiteralLHS 3 1 α₀ = 1 ∧ α₀ < 47 / 100 ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) (1 / 2), eq1LiteralLHS 3 1 α = 1 → α = α₀) := by
  have hval : eq1LiteralLHS 3 1 (47 / 100) = 1908 / 2209 := by
    rw [eq1LiteralLHS_def]; norm_num
  have hlt1 : eq1LiteralLHS 3 1 (47 / 100) < 1 := by
    rw [hval]; norm_num
  have hgt1 : 1 < corrDecayFactor 3 (47 / 100) := by
    rw [corrDecayFactor_def]; norm_num
  have hltT : (47 / 100 : ℝ) < alphaThreshold 3 := by
    have hT := alphaThreshold_mem_Ioo (Δ := 3) (by decide)
    have h1 : (47 / 100 : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
    have h2 : alphaThreshold 3 ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨by linarith [hT.1], hT.2.le⟩
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have hceq := corrDecayFactor_alphaThreshold (Δ := 3) (by decide)
      rw [heq] at hceq
      linarith
    · have hanti := strictAntiOn_corrDecayFactor (d := 3) (by decide) h2 h1 hlt
      linarith [corrDecayFactor_alphaThreshold (Δ := 3) (by decide)]
  refine ⟨hval, hlt1, hgt1, hltT, ?_⟩
  have hcont : ContinuousOn (fun α ↦ eq1LiteralLHS 3 1 α) (Set.Icc (1 / 4 : ℝ) (1 / 2)) := by
    have hfun : (fun α ↦ eq1LiteralLHS 3 1 α) = fun α ↦ (3 : ℝ) * corrDecayFactor 1 α := by
      funext α; exact eq1LiteralLHS_one_eq 3 α
    rw [hfun]
    exact continuousOn_const.mul
      ((continuousOn_corrDecayFactor 1).mono fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
  have hivt := intermediate_value_Icc' (show (1 / 4 : ℝ) ≤ 1 / 2 by norm_num) hcont
  have hleft : eq1LiteralLHS 3 1 (1 / 4) = 36 := by
    rw [eq1LiteralLHS_def]; norm_num
  have hright : eq1LiteralLHS 3 1 (1 / 2) = 0 := by
    rw [eq1LiteralLHS_def]; norm_num
  have hmem : (1 : ℝ) ∈ Set.Icc (eq1LiteralLHS 3 1 (1 / 2)) (eq1LiteralLHS 3 1 (1 / 4)) := by
    rw [hleft, hright]; exact ⟨zero_le_one, by norm_num⟩
  obtain ⟨α₀, hα0Icc, hα0eq⟩ := hivt hmem
  dsimp only at hα0eq
  have hα0Ioo : α₀ ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    refine ⟨by linarith [hα0Icc.1], lt_of_le_of_ne hα0Icc.2 fun h ↦ ?_⟩
    rw [h, hright] at hα0eq
    norm_num at hα0eq
  have hanti : StrictAntiOn (eq1LiteralLHS 3 1) (Set.Ioc (0 : ℝ) (1 / 2)) := by
    intro x hx y hy hxy
    rw [eq1LiteralLHS_one_eq, eq1LiteralLHS_one_eq]
    exact mul_lt_mul_of_pos_left (strictAntiOn_corrDecayFactor (d := 1) (by decide) hx hy hxy)
      (by norm_num)
  have hα0lt : α₀ < 47 / 100 := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · linarith [hα0eq, hval]
    · have := hanti ⟨by norm_num, by norm_num⟩ ⟨hα0Ioo.1, hα0Ioo.2.le⟩ hlt
      linarith [hα0eq, hlt1]
  refine ⟨α₀, hα0Ioo, hα0eq, hα0lt, fun α hαIoo hαeq ↦ ?_⟩
  rcases lt_trichotomy α α₀ with hlt | rfl | hgt
  · have := hanti ⟨hαIoo.1, hαIoo.2.le⟩ ⟨hα0Ioo.1, hα0Ioo.2.le⟩ hlt; linarith
  · rfl
  · have := hanti ⟨hα0Ioo.1, hα0Ioo.2.le⟩ ⟨hαIoo.1, hαIoo.2.le⟩ hgt; linarith

end Eq1Counterexample

/-! ### 2. Untruncated Denominator Counterexamples on `K_2` -/

section UntruncatedDenom

private lemma allowedUpper_third_six : allowedUpper (1 / 3 : ℝ) 6 = 4 := by
  rw [allowedUpper_def]
  apply (Nat.floor_eq_iff (by norm_num)).mpr
  norm_num

private lemma alphaFloor_third_six : alphaFloor (1 / 3 : ℝ) 6 = 2 := by
  rw [alphaFloor_def]
  apply (Nat.floor_eq_iff (by norm_num)).mpr
  norm_num

private def k2Beta : Fin 2 → Option ℕ :=
  fun i ↦ if i = 1 then some 4 else none

private lemma k2Beta_feasible :
    IsFeasibleAssign (⊤ : SimpleGraph (Fin 2)) Finset.univ 4 6 k2Beta := by
  rw [isFeasibleAssign_def]
  refine ⟨fun v _ c hc ↦ ?_, fun u _ v _ hadj c₁ c₂ hc₁ hc₂ ↦ ?_⟩
  · fin_cases v
    · simp only [k2Beta, Fin.zero_eta, Fin.isValue, Fin.zero_ne_one, ↓reduceIte,
        reduceCtorEq] at hc
    · simp only [k2Beta, Fin.mk_one, Fin.isValue, ↓reduceIte, Option.some.injEq] at hc
      omega
  · fin_cases u <;> fin_cases v
    · exact absurd hadj (by decide)
    · simp only [k2Beta, Fin.zero_eta, Fin.isValue, Fin.zero_ne_one, ↓reduceIte,
        reduceCtorEq] at hc₁
    · simp only [k2Beta, Fin.zero_eta, Fin.isValue, Fin.zero_ne_one, ↓reduceIte,
        reduceCtorEq] at hc₂
    · exact absurd hadj (by decide)

private lemma k2Beta_maxNeighbor :
    maxNeighborConstraint (⊤ : SimpleGraph (Fin 2)) Finset.univ k2Beta 0 = 4 := by
  rw [maxNeighborConstraint_def]
  have hfilt : Finset.univ.filter ((⊤ : SimpleGraph (Fin 2)).Adj 0) = {1} := by
    ext u; fin_cases u <;> simp
  rw [hfilt, Finset.sup_singleton]
  simp [k2Beta]

private lemma k2Beta_unconstrainedNeighbors :
    unconstrainedNeighbors (⊤ : SimpleGraph (Fin 2)) Finset.univ k2Beta 0 = [] := by
  cases h : unconstrainedNeighbors (⊤ : SimpleGraph (Fin 2)) Finset.univ k2Beta 0 with
  | nil => rfl
  | cons u us =>
    have hu : u ∈ unconstrainedNeighbors (⊤ : SimpleGraph (Fin 2)) Finset.univ k2Beta 0 :=
      h ▸ List.mem_cons_self
    rw [mem_unconstrainedNeighbors_iff] at hu
    fin_cases u <;> simp [k2Beta] at hu

private lemma k2Beta_partitionFn_eq_three :
    partitionFn (⊤ : SimpleGraph (Fin 2)) Finset.univ 4 6 k2Beta = 3 := by
  rw [partitionFn_def]
  let f : ℕ → Fin 2 → ℕ := fun k i ↦ if i = 0 then k else 4
  have hset : relaxedIndepSetFinset (⊤ : SimpleGraph (Fin 2)) Finset.univ 4 6 k2Beta =
      (Finset.Icc 0 2).image f := by
    ext x
    simp only [mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def, Finset.mem_image,
      Finset.mem_Icc, Nat.zero_le, true_and]
    constructor
    · intro ⟨_, _, hxE, hxB⟩
      have hx1 : x 1 = 4 := hxB 1 (Finset.mem_univ _) 4 (by simp [k2Beta])
      have hx01 : x 0 + x 1 ≤ 6 := hxE 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide)
      refine ⟨x 0, by omega, ?_⟩
      ext i; fin_cases i
      · rfl
      · simpa [f] using hx1.symm
    · rintro ⟨k, hk, rfl⟩
      refine ⟨fun v _ ↦ ?_, fun v hv ↦ absurd (Finset.mem_univ v) hv,
        fun u _ v _ hadj ↦ ?_, fun v _ c hc ↦ ?_⟩
      · fin_cases v
        · simp [f]; omega
        · simp [f]
      · fin_cases u <;> fin_cases v <;> simp [f] at hadj ⊢
        all_goals omega
      · fin_cases v
        · simp only [k2Beta, Fin.zero_eta, Fin.isValue, Fin.zero_ne_one, ↓reduceIte,
            reduceCtorEq] at hc
        · simp only [k2Beta, Fin.mk_one, Fin.isValue, ↓reduceIte, Option.some.injEq] at hc
          subst hc; rfl
  have hinj : Set.InjOn f (Finset.Icc 0 2 : Set ℕ) := fun k₁ _ k₂ _ heq ↦ by
    simpa [f] using congrFun heq 0
  rw [hset, Finset.card_image_of_injOn hinj, Nat.card_Icc]

private lemma k2Beta_partitionFn_update_zero :
    partitionFn (⊤ : SimpleGraph (Fin 2)) Finset.univ 4 6
      (Function.update k2Beta 0 (some 0)) = 1 := by
  rw [partitionFn_def, Finset.card_eq_one]
  refine ⟨fun i : Fin 2 ↦ if i = 0 then 0 else 4, ?_⟩
  ext x
  simp only [Finset.mem_singleton, mem_relaxedIndepSetFinset_iff, isRelaxedIndepSet_def]
  constructor
  · intro ⟨_, _, _, hxB⟩
    have hx0 : x 0 = 0 := hxB 0 (Finset.mem_univ _) 0 (by simp)
    have hx1 : x 1 = 4 := hxB 1 (Finset.mem_univ _) 4 (by simp [k2Beta])
    ext i; fin_cases i <;> simp [hx0, hx1]
  · rintro rfl
    refine ⟨fun v _ ↦ ?_, fun v hv ↦ absurd (Finset.mem_univ v) hv,
      fun u _ v _ hadj ↦ ?_, fun v _ c hc ↦ ?_⟩
    · fin_cases v <;> simp
    · fin_cases u <;> fin_cases v <;> simp at hadj ⊢
    · fin_cases v
      · simp only [Fin.zero_eta, Fin.isValue, Function.update_self, Option.some.injEq] at hc
        subst hc; rfl
      · simp only [Fin.mk_one, Fin.isValue,
          Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), k2Beta, ↓reduceIte,
          Option.some.injEq] at hc
        subst hc; rfl

private lemma k2Beta_marginalProb_zero :
    marginalProb (⊤ : SimpleGraph (Fin 2)) Finset.univ 4 6 k2Beta 0 0 = 1 / 3 := by
  rw [marginalProb_def, k2Beta_partitionFn_eq_three, k2Beta_partitionFn_update_zero]
  norm_num

private lemma k2Beta_marginalProb_three :
    marginalProb (⊤ : SimpleGraph (Fin 2)) Finset.univ 4 6 k2Beta 0 3 = 0 := by
  rw [marginalProb_def]
  have hnot : ¬ IsFeasibleAssign (⊤ : SimpleGraph (Fin 2)) Finset.univ 4 6
      (Function.update k2Beta 0 (some 3)) := by
    rw [isFeasibleAssign_def]
    intro h
    have hsum := h.2 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) (by decide) 3 4
      (by simp) (by simp [k2Beta])
    omega
  rw [partitionFn_eq_zero_of_not_feasible (by decide) hnot]
  simp

private lemma recursionNum_zero_deg (M N : ℕ)
    (y : ∀ j : Fin 0, (Fin (j.1 + 1) → ℕ) → ℝ) (n : ℕ) :
    recursionNum M N 0 y n = 1 := by
  rw [recursionNum_def]
  have hcard : (Fintype.piFinset (fun _ : Fin 0 ↦ allowedRange M N n)).card = 1 := by
    rw [Fintype.card_piFinset, Finset.prod_eq_one]
    intro j _; exact Fin.elim0 j
  rw [Finset.card_eq_one] at hcard
  rcases hcard with ⟨s, hs⟩
  rw [hs, Finset.sum_singleton]
  exact Finset.prod_eq_one fun j _ ↦ Fin.elim0 j

/-- **Counterexample to untruncated `L` in `f_n`** (`sections/definitions.tex:119`):
on `K_2 = ⊤ : SimpleGraph (Fin 2)` with `N = 6`, `α = 1/3` (`M = 4`), `v = 0`, and
`β = fun i ↦ if i = 1 then some 4 else none` (`b = 4`, `N - b = 2 < M`), `β` is feasible,
`trueMarginals` is a prefix-`α`-invariant feasible marginal distribution, and the untruncated
denominator `recursionDenom 4 6 0 0 x = 5` strictly differs from `recursionDenom 4 6 4 0 x = 3`.
-/
theorem untruncated_recursionDenom_counterexample :
    let K_2 : SimpleGraph (Fin 2) := ⊤
    let β : Fin 2 → Option ℕ := fun i ↦ if i = 1 then some 4 else none
    let vs := unconstrainedNeighbors K_2 Finset.univ β 0
    let x := trueMarginals K_2 Finset.univ 4 6 β []
    allowedUpper (1 / 3 : ℝ) 6 = 4 ∧
    vs = [] ∧
    maxNeighborConstraint K_2 Finset.univ β 0 = 4 ∧
    IsFeasibleAssign K_2 Finset.univ 4 6 β ∧
    IsFeasibleMarginalDist K_2 Finset.univ (1 / 3) 6 β vs
      (trueMarginals K_2 Finset.univ (allowedUpper (1 / 3) 6) 6 β vs) ∧
    IsPrefixAlphaInvariant (1 / 3) 6
      (trueMarginals K_2 Finset.univ (allowedUpper (1 / 3) 6) 6 β vs) ∧
    recursionDenom 4 6 0 0 x = 5 ∧
    recursionDenom 4 6 4 0 x = 3 ∧
    recursionDenom 4 6 0 0 x ≠ recursionDenom 4 6 4 0 x := by
  dsimp only
  have hvs : unconstrainedNeighbors (⊤ : SimpleGraph (Fin 2)) Finset.univ k2Beta 0 = [] :=
    k2Beta_unconstrainedNeighbors
  have hβ_eq : (fun i : Fin 2 ↦ if i = 1 then some 4 else none) = k2Beta := rfl
  rw [hβ_eq]
  refine ⟨allowedUpper_third_six, hvs, k2Beta_maxNeighbor, k2Beta_feasible, ?_, ?_, ?_, ?_, ?_⟩
  · exact trueMarginals_isFeasibleMarginalDist Finset.univ (by norm_num) (by norm_num) 6 k2Beta
      _ (nodup_unconstrainedNeighbors _ _ _ _) (fun u _ ↦ Finset.mem_univ u)
      fun u hu ↦ ((mem_unconstrainedNeighbors_iff _).mp hu).2.2
  · exact trueMarginals_isPrefixAlphaInvariant Finset.univ (by norm_num) (by norm_num) 6 k2Beta
      _ (nodup_unconstrainedNeighbors _ _ _ _) (fun u _ ↦ Finset.mem_univ u)
      fun u hu ↦ ((mem_unconstrainedNeighbors_iff _).mp hu).2.2
  · rw [recursionDenom_def, show min 4 (6 - 0) = 4 by decide]
    simp_rw [recursionNum_zero_deg]; norm_num
  · rw [recursionDenom_def, show min 4 (6 - 4) = 2 by decide]
    simp_rw [recursionNum_zero_deg]; norm_num
  · rw [recursionDenom_def, recursionDenom_def, show min 4 (6 - 0) = 4 by decide,
      show min 4 (6 - 4) = 2 by decide]
    simp_rw [recursionNum_zero_deg]; norm_num

/-- **Counterexample to untruncated `Normalizing`, `Recursion`, and `Closure f`**:
in the same `K_2` setup (`N = 6`, `α = 1/3`, `M = 4`, `b = 4`, `x = trueMarginals ... []`),
`recursionNum 4 6 0 x 0 / recursionDenom 4 6 0 0 x = 1/5 ≠ 1/3 = marginalProb K_2 univ 4 6 β 0 0`,
the untruncated normalizing sum `∑ n ∈ Icc 0 4, marginalProb ... 0 0 * U_n` equals `5/3 ≠ 1`,
and the untruncated operator `recursionMap 4 6 0 0 x 3 = 1/5 ≠ 0 = marginalProb K_2 univ 4 6 β`
at `0 3`.
-/
theorem untruncated_marginalProb_counterexample :
    let K_2 : SimpleGraph (Fin 2) := ⊤
    let β : Fin 2 → Option ℕ := fun i ↦ if i = 1 then some 4 else none
    let x := trueMarginals K_2 Finset.univ 4 6 β []
    marginalProb K_2 Finset.univ 4 6 β 0 0 = 1 / 3 ∧
    recursionNum 4 6 0 x 0 / recursionDenom 4 6 0 0 x = 1 / 5 ∧
    recursionNum 4 6 0 x 0 / recursionDenom 4 6 0 0 x ≠ marginalProb K_2 Finset.univ 4 6 β 0 0 ∧
    (∑ n ∈ Finset.Icc 0 4,
      marginalProb K_2 Finset.univ 4 6 β 0 0 * recursionNum 4 6 0 x n) = 5 / 3 ∧
    (∑ n ∈ Finset.Icc 0 4,
      marginalProb K_2 Finset.univ 4 6 β 0 0 * recursionNum 4 6 0 x n) ≠ 1 ∧
    recursionMap 4 6 0 0 x 3 = 1 / 5 ∧
    marginalProb K_2 Finset.univ 4 6 β 0 3 = 0 := by
  dsimp only
  have hβ_eq : (fun i : Fin 2 ↦ if i = 1 then some 4 else none) = k2Beta := rfl
  rw [hβ_eq]
  have hden0 : recursionDenom 4 6 0 0 (trueMarginals (⊤ : SimpleGraph (Fin 2)) Finset.univ 4 6
      k2Beta []) = 5 := by
    rw [recursionDenom_def, show min 4 (6 - 0) = 4 by decide]
    simp_rw [recursionNum_zero_deg]; norm_num
  have hsum53 : (∑ n ∈ Finset.Icc 0 4,
      marginalProb (⊤ : SimpleGraph (Fin 2)) Finset.univ 4 6 k2Beta 0 0 *
        recursionNum 4 6 0
          (trueMarginals (⊤ : SimpleGraph (Fin 2)) Finset.univ 4 6 k2Beta []) n) = 5 / 3 := by
    simp_rw [k2Beta_marginalProb_zero, recursionNum_zero_deg]
    norm_num
  refine ⟨k2Beta_marginalProb_zero, ?_, ?_, hsum53, ?_, ?_, k2Beta_marginalProb_three⟩
  · rw [recursionNum_zero_deg, hden0]
  · rw [recursionNum_zero_deg, hden0, k2Beta_marginalProb_zero]; norm_num
  · rw [hsum53]; norm_num
  · rw [recursionMap_def, show min 4 (6 - 0) = 4 by decide, ite_eq_left (by decide),
      recursionNum_zero_deg, hden0]

end UntruncatedDenom

/-! ### 3. Missing Prefix α-Invariance Breaks Lemma `AB Same` -/

section ABSameCounterexample

private noncomputable def abBase (k : ℕ) : ℝ :=
  if k ≤ 2 then 1 / 4 else if k ≤ 4 then 1 / 8 else 0

private noncomputable def abPerturbed (k : ℕ) : ℝ :=
  if k ≤ 2 then 1 / 4 else if k = 3 then 3 / 16 else if k = 4 then 1 / 16 else 0

private noncomputable def abDist :
    ∀ j : Fin ([0, 1] : List (Fin 2)).length, (Fin (j.1 + 1) → ℕ) → ℝ
  | ⟨0, _⟩, tup => abBase (tup 0)
  | ⟨1, _⟩, tup =>
    if tup 0 ≤ 4 then
      if tup 0 = 2 then abPerturbed (tup 1) else abBase (tup 1)
    else 0

private lemma sum_Icc_zero_four (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 0 4, f k = f 0 + f 1 + f 2 + f 3 + f 4 := by
  rw [show Finset.Icc 0 4 = insert 0 (insert 1 (insert 2 (insert 3 {4}))) by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ring

private lemma abBase_probDist : IsFeasibleProbDist (1 / 3) 6 abBase := by
  rw [isFeasibleProbDist_def, allowedUpper_third_six, alphaFloor_third_six]
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, ?_, fun k hk ↦ ?_, fun k₁ k₂ hk₁ hk₂ ↦ ?_⟩
  · simp only [abBase]; split_ifs <;> norm_num
  · simp only [abBase, ite_eq_right (by omega : ¬ k ≤ 2), ite_eq_right (by omega : ¬ k ≤ 4)]
  · rw [sum_Icc_zero_four]; simp [abBase]; norm_num
  · have hk' : k ≤ 3 := by omega
    interval_cases k <;> simp [abBase]
    norm_num
  · interval_cases k₁ <;> interval_cases k₂ <;> simp [abBase]

private lemma abPerturbed_probDist : IsFeasibleProbDist (1 / 3) 6 abPerturbed := by
  rw [isFeasibleProbDist_def, allowedUpper_third_six, alphaFloor_third_six]
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, ?_, fun k hk ↦ ?_, fun k₁ k₂ hk₁ hk₂ ↦ ?_⟩
  · simp only [abPerturbed]; split_ifs <;> norm_num
  · simp only [abPerturbed, ite_eq_right (by omega : ¬ k ≤ 2),
      ite_eq_right (by omega : k ≠ 3), ite_eq_right (by omega : k ≠ 4)]
  · rw [sum_Icc_zero_four]; simp [abPerturbed]; norm_num
  · have hk' : k ≤ 3 := by omega
    interval_cases k <;> simp [abPerturbed]
    all_goals norm_num
  · interval_cases k₁ <;> interval_cases k₂ <;> simp [abPerturbed]

private lemma abDist_pos :
    ∀ (j : Fin ([0, 1] : List (Fin 2)).length) (tup : Fin (j.1 + 1) → ℕ),
      (∀ i, tup i ≤ 4) → 0 < abDist j tup := by
  intro j tup htup
  rcases j with ⟨_ | _ | j, hj⟩
  · have h0 : tup 0 ≤ 4 := htup 0
    simp only [abDist, abBase]
    split_ifs <;> norm_num
  · have h0 : tup 0 ≤ 4 := htup 0
    have h1 : tup 1 ≤ 4 := htup 1
    dsimp only [abDist]
    rw [ite_eq_left h0]
    split_ifs
    · interval_cases (tup 1) <;> simp [abPerturbed]
    · simp only [abBase]; split_ifs <;> norm_num
  · exfalso; simp only [List.length_cons, List.length_nil] at hj; omega

private lemma abDist_feasible :
    IsFeasibleMarginalDist (⊥ : SimpleGraph (Fin 2)) Finset.univ (1 / 3) 6
      (fun _ ↦ none) [0, 1] abDist := by
  rw [isFeasibleMarginalDist_def, allowedUpper_third_six, alphaFloor_third_six]
  refine ⟨fun j tup ↦ ?_, fun j p hp ↦ ?_, fun j tup htup ↦ ?_, fun j tup₁ tup₂ h1 h2 ↦ ?_⟩
  · rcases j with ⟨_ | _ | j, hj⟩
    · simp only [abDist, abBase]; split_ifs <;> norm_num
    · dsimp only [abDist]
      split_ifs
      · simp only [abPerturbed]; split_ifs <;> norm_num
      · simp only [abBase]; split_ifs <;> norm_num
      · exact le_rfl
    · exfalso; simp only [List.length_cons, List.length_nil] at hj; omega
  · rcases j with ⟨_ | _ | j, hj⟩
    · have hfn : (fun i ↦ abDist ⟨0, by decide⟩ (Fin.snoc p i)) = abBase := by
        funext i
        dsimp only [abDist]
        have hl : (Fin.snoc p i : Fin 1 → ℕ) 0 = i := by
          rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
        rw [hl]
      rw [hfn]
      exact abBase_probDist
    · have hp0 : p 0 ≤ 4 := by
        rw [isFeasibleAssign_def] at hp
        have hnd : ([0, 1] : List (Fin 2)).Nodup := by decide
        have hle : (1 : ℕ) ≤ ([0, 1] : List (Fin 2)).length := by decide
        have hlt : (0 : ℕ) < 1 := by decide
        have hmem := takePrefixAssign_apply_lt (fun _ : Fin 2 ↦ none) [0, 1] hnd
          hle (p : Fin 1 → ℕ) ⟨0, hlt⟩
        exact hp.1 (([0, 1] : List (Fin 2))[0]) (Finset.mem_univ _) (p 0) hmem
      have hfn : (fun i ↦ abDist ⟨1, by decide⟩ (Fin.snoc p i)) =
          if p 0 = 2 then abPerturbed else abBase := by
        funext i
        dsimp only [abDist]
        have h0 : (Fin.snoc p i : Fin 2 → ℕ) 0 = p 0 := by
          rw [show (0 : Fin 2) = Fin.castSucc 0 from rfl, Fin.snoc_castSucc]
        have h1 : (Fin.snoc p i : Fin 2 → ℕ) 1 = i := by
          rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
        rw [h0, h1, ite_eq_left hp0]
        split_ifs <;> rfl
      rw [hfn]
      split_ifs
      · exact abPerturbed_probDist
      · exact abBase_probDist
    · exfalso; simp only [List.length_cons, List.length_nil] at hj; omega
  · rcases j with ⟨_ | _ | j, hj⟩
    · have hgt : 4 < tup 0 := by
        by_contra hle
        push Not at hle
        apply htup
        rw [isFeasibleAssign_def]
        refine ⟨fun v _ c hc ↦ ?_, fun u _ v _ hadj ↦ False.elim hadj⟩
        rcases v with ⟨_ | _ | v, hv⟩
        · have hnd : ([0, 1] : List (Fin 2)).Nodup := by decide
          have hle1 : (1 : ℕ) ≤ ([0, 1] : List (Fin 2)).length := by decide
          have hlt : (0 : ℕ) < 1 := by decide
          have hmem : takePrefixAssign (fun _ : Fin 2 ↦ none) [0, 1] 1 tup ⟨0, hv⟩ =
              some (tup 0) :=
            takePrefixAssign_apply_lt (fun _ : Fin 2 ↦ none) [0, 1] hnd
              hle1 (tup : Fin 1 → ℕ) ⟨0, hlt⟩
          rw [hmem, Option.some.injEq] at hc
          omega
        · have hnd : ([0, 1] : List (Fin 2)).Nodup := by decide
          have hlt1 : (1 : ℕ) < ([0, 1] : List (Fin 2)).length := by decide
          have hnone : takePrefixAssign (fun _ : Fin 2 ↦ none) [0, 1] 1 tup ⟨1, hv⟩ = none :=
            takePrefixAssign_apply_mem_ge (fun _ : Fin 2 ↦ none) [0, 1] hnd
              hlt1 (tup : Fin 1 → ℕ)
          rw [hnone] at hc
          cases hc
        · exfalso; omega
      simp only [abDist, abBase, ite_eq_right (by omega : ¬ tup 0 ≤ 2),
        ite_eq_right (by omega : ¬ tup 0 ≤ 4)]
    · have hgt : 4 < tup 0 ∨ 4 < tup 1 := by
        by_contra hle
        push Not at hle
        apply htup
        rw [isFeasibleAssign_def]
        refine ⟨fun v _ c hc ↦ ?_, fun u _ v _ hadj ↦ False.elim hadj⟩
        rcases v with ⟨_ | _ | v, hv⟩
        · have hnd : ([0, 1] : List (Fin 2)).Nodup := by decide
          have hle2 : (2 : ℕ) ≤ ([0, 1] : List (Fin 2)).length := by decide
          have hlt0 : (0 : ℕ) < 2 := by decide
          have hmem : takePrefixAssign (fun _ : Fin 2 ↦ none) [0, 1] 2 tup ⟨0, hv⟩ =
              some (tup 0) :=
            takePrefixAssign_apply_lt (fun _ : Fin 2 ↦ none) [0, 1] hnd
              hle2 (tup : Fin 2 → ℕ) ⟨0, hlt0⟩
          rw [hmem, Option.some.injEq] at hc
          omega
        · have hnd : ([0, 1] : List (Fin 2)).Nodup := by decide
          have hle2 : (2 : ℕ) ≤ ([0, 1] : List (Fin 2)).length := by decide
          have hlt1 : (1 : ℕ) < 2 := by decide
          have hmem : takePrefixAssign (fun _ : Fin 2 ↦ none) [0, 1] 2 tup ⟨1, hv⟩ =
              some (tup 1) :=
            takePrefixAssign_apply_lt (fun _ : Fin 2 ↦ none) [0, 1] hnd
              hle2 (tup : Fin 2 → ℕ) ⟨1, hlt1⟩
          rw [hmem, Option.some.injEq] at hc
          omega
        · exfalso; omega
      dsimp only [abDist]
      rcases hgt with h0 | h1
      · rw [ite_eq_right (by omega)]
      · split_ifs
        · simp only [abPerturbed, ite_eq_right (by omega : ¬ tup 1 ≤ 2),
            ite_eq_right (by omega : tup 1 ≠ 3), ite_eq_right (by omega : tup 1 ≠ 4)]
        · simp only [abBase, ite_eq_right (by omega : ¬ tup 1 ≤ 2),
            ite_eq_right (by omega : ¬ tup 1 ≤ 4)]
        · rfl
    · exfalso; simp only [List.length_cons, List.length_nil] at hj; omega
  · rcases j with ⟨_ | _ | j, hj⟩
    · have ht1 := h1 0
      have ht2 := h2 0
      simp only [abDist, abBase, ite_eq_left ht1, ite_eq_left ht2]
    · have ht10 := h1 0
      have ht11 := h1 1
      have ht20 := h2 0
      have ht21 := h2 1
      dsimp only [abDist]
      rw [ite_eq_left (by omega : tup₁ 0 ≤ 4), ite_eq_left (by omega : tup₂ 0 ≤ 4)]
      split_ifs <;> simp [abPerturbed, abBase, ht11, ht21]
    · exfalso; simp only [List.length_cons, List.length_nil] at hj; omega

private lemma piFinset_fin1_Icc3 :
    Fintype.piFinset (fun _ : Fin 1 ↦ Finset.Icc 0 3) = {![0], ![1], ![2], ![3]} := by
  ext suf
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, Nat.zero_le, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hsuf
    have h0 := hsuf ⟨0, by decide⟩
    interval_cases hval : suf ⟨0, by decide⟩ <;>
      [left; (right; left); (right; right; left); (right; right; right)] <;>
      · ext i; fin_cases i; exact hval
  · rintro (rfl | rfl | rfl | rfl) i <;> fin_cases i <;> decide

private lemma suffixSumA_abDist_eval (n₀ : ℕ) :
    suffixSumA 4 6 2 abDist 3 ⟨0, by decide⟩ ![n₀] =
      abDist ⟨1, by decide⟩ ![n₀, 0] + abDist ⟨1, by decide⟩ ![n₀, 1] +
        abDist ⟨1, by decide⟩ ![n₀, 2] + abDist ⟨1, by decide⟩ ![n₀, 3] := by
  rw [suffixSumA_def, allowedRange_def, show min (6 - 3) 4 = 3 by decide]
  have hne : ∀ a b : ℕ, a ≠ b → (![a] : Fin 1 → ℕ) ≠ ![b] := fun a b hab h ↦
    hab (by simpa using congrFun h 0)
  rw [show Fintype.piFinset (fun _ : Fin (2 - (0 + 1)) ↦ Finset.Icc 0 3) =
      {![0], ![1], ![2], ![3]} from piFinset_fin1_Icc3]
  rw [Finset.sum_insert (by simp [hne 0 1, hne 0 2, hne 0 3]),
    Finset.sum_insert (by simp [hne 1 2, hne 1 3]),
    Finset.sum_insert (by simp [hne 2 3]), Finset.sum_singleton]
  have hterm : ∀ a : ℕ,
      (∏ r : Fin (2 - (0 + 1)), abDist ⟨0 + 1 + r.1,
        by simp only [List.length_cons, List.length_nil]; have := r.2; omega⟩
        fun i ↦ if h : i.1 < 1 then (![n₀] : Fin 1 → ℕ) ⟨i.1, h⟩
          else (![a] : Fin 1 → ℕ) ⟨i.1 - 1,
            by have hr := r.2; have hi := i.2; dsimp at hi; omega⟩) =
        abDist ⟨1, by decide⟩ ![n₀, a] := fun a ↦ by
    rw [Fin.prod_univ_one]
    congr 1
    ext i
    fin_cases i <;> rfl
  simp_rw [hterm]
  ring

private lemma suffixSumA_abDist_zero :
    suffixSumA 4 6 2 abDist 3 ⟨0, by decide⟩ ![0] = 7 / 8 := by
  rw [suffixSumA_abDist_eval]
  simp [abDist, abBase]
  norm_num

private lemma suffixSumA_abDist_two :
    suffixSumA 4 6 2 abDist 3 ⟨0, by decide⟩ ![2] = 15 / 16 := by
  rw [suffixSumA_abDist_eval]
  simp [abDist, abPerturbed]
  norm_num

/-- **Counterexample showing missing prefix `α`-invariance breaks Lemma `AB Same`**
(`sections/preliminaries.tex:62–74`, `sections/correlation_decay.tex:45–52`):
on `⊥ : SimpleGraph (Fin 2)` with `N = 6`, `α = 1/3`, `M = 4`, `A = 2`, there exists `y`
strictly positive on `[0, 4]^{j+1}` satisfying every condition of `IsFeasibleMarginalDist`
(and all equations of Definition `\label{feasible marginal distribution}`), yet failing
`IsPrefixAlphaInvariant` and giving `suffixSumA 4 6 2 y 3 ⟨0, _⟩ ![0] = 7/8 ≠ 15/16 =
suffixSumA 4 6 2 y 3 ⟨0, _⟩ ![2]`. -/
theorem abSame_counterexample_without_alphaInvariance :
    ∃ y : ∀ j : Fin ([0, 1] : List (Fin 2)).length, (Fin (j.1 + 1) → ℕ) → ℝ,
      (∀ j tup, (∀ i, tup i ≤ 4) → 0 < y j tup) ∧
      IsFeasibleMarginalDist (⊥ : SimpleGraph (Fin 2)) Finset.univ (1 / 3) 6
        (fun _ ↦ none) [0, 1] y ∧
      ¬ IsPrefixAlphaInvariant (1 / 3) 6 y ∧
      alphaFloor (1 / 3) 6 = 2 ∧
      allowedUpper (1 / 3) 6 = 4 ∧
      suffixSumA 4 6 2 y 3 ⟨0, by decide⟩ ![0] = 7 / 8 ∧
      suffixSumA 4 6 2 y 3 ⟨0, by decide⟩ ![2] = 15 / 16 ∧
      suffixSumA 4 6 2 y 3 ⟨0, by decide⟩ ![0] ≠
        suffixSumA 4 6 2 y 3 ⟨0, by decide⟩ ![2] := by
  refine ⟨abDist, abDist_pos, abDist_feasible, ?_, alphaFloor_third_six, allowedUpper_third_six,
    suffixSumA_abDist_zero, suffixSumA_abDist_two, ?_⟩
  · intro hinv
    rw [isPrefixAlphaInvariant_def] at hinv
    have hcond : ∀ i : Fin 2, (![0, 3] : Fin 2 → ℕ) i = (![2, 3] : Fin 2 → ℕ) i ∨
        ((![0, 3] : Fin 2 → ℕ) i ≤ alphaFloor (1 / 3) 6 ∧
          (![2, 3] : Fin 2 → ℕ) i ≤ alphaFloor (1 / 3) 6) := by
      intro i; fin_cases i
      · exact Or.inr ⟨by rw [alphaFloor_third_six]; decide, by rw [alphaFloor_third_six]; decide⟩
      · exact Or.inl rfl
    have heq := hinv ⟨1, by decide⟩ ![0, 3] ![2, 3] hcond
    have hval1 : abDist ⟨1, by decide⟩ ![0, 3] = 1 / 8 := by simp [abDist, abBase]
    have hval2 : abDist ⟨1, by decide⟩ ![2, 3] = 3 / 16 := by simp [abDist, abPerturbed]
    linarith
  · rw [suffixSumA_abDist_zero, suffixSumA_abDist_two]; norm_num

end ABSameCounterexample

/-! ### 4. Non-Integer αN Counterexample to Lemma `probability` -/

section ProbabilityCounterexample

private lemma alphaFloor_49_51 : alphaFloor (49 / 100 : ℝ) 51 = 24 := by
  rw [alphaFloor_def]
  apply (Nat.floor_eq_iff (by norm_num)).mpr
  norm_num

private lemma allowedUpper_49_51 : allowedUpper (49 / 100 : ℝ) 51 = 26 := by
  rw [allowedUpper_def]
  apply (Nat.floor_eq_iff (by norm_num)).mpr
  norm_num

/-- **Counterexample to Lemma `probability` for non-integer `α N`**
(`sections/preliminaries.tex:113`):
at `α = 49 / 100` (with `alphaThreshold 3 < α < 1 / 2`) and `N = 51` (`A = 24`, `M = 26`),
the uniform distribution `w` on `[0, 26]` satisfies `IsFeasibleProbDist (49 / 100) 51 w`
(and `w > 0` on `[0, 26]`), yet `∑ i ∈ Finset.Icc 0 24, w i = 25 / 27 < 49 / 51 = α / (1 - α)`.
-/
theorem probability_bound_noninteger_counterexample :
    ∃ w : ℕ → ℝ,
      alphaThreshold 3 < (49 / 100 : ℝ) ∧
      (49 / 100 : ℝ) < 1 / 2 ∧
      alphaFloor (49 / 100) 51 = 24 ∧
      allowedUpper (49 / 100) 51 = 26 ∧
      (∀ k ≤ 26, 0 < w k) ∧
      IsFeasibleProbDist (49 / 100) 51 w ∧
      ∑ i ∈ Finset.Icc 0 24, w i = 25 / 27 ∧
      ∑ i ∈ Finset.Icc 0 24, w i < (49 / 100 : ℝ) / (1 - 49 / 100) := by
  let w : ℕ → ℝ := fun k ↦ if k ≤ 26 then 1 / 27 else 0
  have hlt1 : corrDecayFactor 3 (49 / 100) < 1 := by
    rw [corrDecayFactor_def]; norm_num
  have hαT : alphaThreshold 3 < (49 / 100 : ℝ) :=
    (corrDecayFactor_lt_one_iff (by decide) (by norm_num) (by norm_num)).mp hlt1
  have hfeas : IsFeasibleProbDist (49 / 100) 51 w := by
    rw [isFeasibleProbDist_def, allowedUpper_49_51, alphaFloor_49_51]
    refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, ?_, fun k hk ↦ ?_, fun k₁ k₂ hk₁ hk₂ ↦ ?_⟩
    · simp only [w]; split_ifs <;> norm_num
    · simp only [w, ite_eq_right (by omega : ¬ k ≤ 26)]
    · have hcongr : ∑ k ∈ Finset.Icc 0 26, w k = ∑ _k ∈ Finset.Icc 0 26, (1 / 27 : ℝ) :=
        Finset.sum_congr rfl fun k hk ↦ by simp [w, (Finset.mem_Icc.mp hk).2]
      rw [hcongr, Finset.sum_const, Nat.card_Icc]; norm_num
    · simp only [w, ite_eq_left hk, ite_eq_left (by omega : k ≤ 26), le_rfl]
    · simp only [w, ite_eq_left (by omega : k₁ ≤ 26), ite_eq_left (by omega : k₂ ≤ 26)]
  have hsum : ∑ i ∈ Finset.Icc 0 24, w i = 25 / 27 := by
    have hcongr : ∑ i ∈ Finset.Icc 0 24, w i = ∑ _i ∈ Finset.Icc 0 24, (1 / 27 : ℝ) :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp [w, (Finset.mem_Icc.mp hi).2.trans (by decide : 24 ≤ 26)]
    rw [hcongr, Finset.sum_const, Nat.card_Icc]; norm_num
  refine ⟨w, hαT, by norm_num, alphaFloor_49_51, allowedUpper_49_51,
    fun k hk ↦ by simp [w, hk], hfeas, hsum, ?_⟩
  rw [hsum]; norm_num

end ProbabilityCounterexample

/-! ### 5. Finite-N `+1` Discrepancy in Lemma `upper` -/

section UpperBoundCounterexample

private noncomputable def unifPlateauBase (k : ℕ) : ℝ :=
  if k ≤ 2 then 1 / 3 else 0

private noncomputable def unifAllowedBase (k : ℕ) : ℝ :=
  if k ≤ 4 then 1 / 5 else 0

private noncomputable def unifPlateauDist :
    ∀ j : Fin ([0] : List (Fin 1)).length, (Fin (j.1 + 1) → ℕ) → ℝ
  | ⟨0, _⟩, tup => unifPlateauBase (tup 0)

private noncomputable def unifAllowedDist :
    ∀ j : Fin ([0] : List (Fin 1)).length, (Fin (j.1 + 1) → ℕ) → ℝ
  | ⟨0, _⟩, tup => unifAllowedBase (tup 0)

private lemma not_feasible_fin1_single {tup : Fin 1 → ℕ}
    (htup : ¬ IsFeasibleAssign (⊥ : SimpleGraph (Fin 1)) Finset.univ 4 6
      (takePrefixAssign (fun _ ↦ none) [0] 1 tup)) :
    4 < tup 0 := by
  by_contra hle
  push Not at hle
  apply htup
  rw [isFeasibleAssign_def]
  refine ⟨fun v _ c hc ↦ ?_, fun u _ v _ hadj ↦ False.elim hadj⟩
  rcases v with ⟨_ | v, hv⟩
  · have hnd : ([0] : List (Fin 1)).Nodup := by decide
    have hle : (1 : ℕ) ≤ ([0] : List (Fin 1)).length := by decide
    have hlt : (0 : ℕ) < 1 := by decide
    have hmem : takePrefixAssign (fun _ : Fin 1 ↦ none) [0] 1 tup ⟨0, hv⟩ = some (tup 0) :=
      takePrefixAssign_apply_lt (fun _ : Fin 1 ↦ none) [0] hnd hle tup ⟨0, hlt⟩
    rw [hmem, Option.some.injEq] at hc
    omega
  · exfalso; omega

private lemma unifPlateauBase_probDist : IsFeasibleProbDist (1 / 3) 6 unifPlateauBase := by
  rw [isFeasibleProbDist_def, allowedUpper_third_six, alphaFloor_third_six]
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, ?_, fun k hk ↦ ?_, fun k₁ k₂ hk₁ hk₂ ↦ ?_⟩
  · simp only [unifPlateauBase]; split_ifs <;> norm_num
  · simp only [unifPlateauBase, ite_eq_right (by omega : ¬ k ≤ 2)]
  · rw [sum_Icc_zero_four]; simp [unifPlateauBase]; norm_num
  · have hk' : k ≤ 3 := by omega
    interval_cases k <;> simp [unifPlateauBase]
  · interval_cases k₁ <;> interval_cases k₂ <;> simp [unifPlateauBase]

private lemma unifAllowedBase_probDist : IsFeasibleProbDist (1 / 3) 6 unifAllowedBase := by
  rw [isFeasibleProbDist_def, allowedUpper_third_six, alphaFloor_third_six]
  refine ⟨fun k ↦ ?_, fun k hk ↦ ?_, ?_, fun k hk ↦ ?_, fun k₁ k₂ hk₁ hk₂ ↦ ?_⟩
  · simp only [unifAllowedBase]; split_ifs <;> norm_num
  · simp only [unifAllowedBase, ite_eq_right (by omega : ¬ k ≤ 4)]
  · have hcongr : ∑ k ∈ Finset.Icc 0 4, unifAllowedBase k =
        ∑ _k ∈ Finset.Icc 0 4, (1 / 5 : ℝ) :=
      Finset.sum_congr rfl fun k hk ↦ by simp [unifAllowedBase, (Finset.mem_Icc.mp hk).2]
    rw [hcongr, Finset.sum_const, Nat.card_Icc]; norm_num
  · simp only [unifAllowedBase, ite_eq_left hk, ite_eq_left (by omega : k ≤ 4), le_rfl]
  · simp only [unifAllowedBase, ite_eq_left (by omega : k₁ ≤ 4),
      ite_eq_left (by omega : k₂ ≤ 4)]

private lemma unifPlateauDist_feasible :
    IsFeasibleMarginalDist (⊥ : SimpleGraph (Fin 1)) Finset.univ (1 / 3) 6
      (fun _ ↦ none) [0] unifPlateauDist := by
  rw [isFeasibleMarginalDist_def, allowedUpper_third_six, alphaFloor_third_six]
  refine ⟨fun j tup ↦ ?_, fun j p hp ↦ ?_, fun j tup htup ↦ ?_, fun j tup₁ tup₂ h1 h2 ↦ ?_⟩
  · rcases j with ⟨_ | j, hj⟩
    · simp only [unifPlateauDist, unifPlateauBase]; split_ifs <;> norm_num
    · exfalso; simp only [List.length_cons, List.length_nil] at hj; omega
  · rcases j with ⟨_ | j, hj⟩
    · have hfn : (fun i ↦ unifPlateauDist ⟨0, by decide⟩ (Fin.snoc p i)) = unifPlateauBase := by
        funext i
        dsimp only [unifPlateauDist]
        have hl : (Fin.snoc p i : Fin 1 → ℕ) 0 = i := by
          rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
        rw [hl]
      rw [hfn]
      exact unifPlateauBase_probDist
    · exfalso; simp only [List.length_cons, List.length_nil] at hj; omega
  · rcases j with ⟨_ | j, hj⟩
    · have hgt := not_feasible_fin1_single htup
      simp only [unifPlateauDist, unifPlateauBase, ite_eq_right (by omega : ¬ tup 0 ≤ 2)]
    · exfalso; simp only [List.length_cons, List.length_nil] at hj; omega
  · rcases j with ⟨_ | j, hj⟩
    · have ht1 := h1 0
      have ht2 := h2 0
      simp only [unifPlateauDist, unifPlateauBase, ite_eq_left ht1, ite_eq_left ht2]
    · exfalso; simp only [List.length_cons, List.length_nil] at hj; omega

private lemma unifAllowedDist_feasible :
    IsFeasibleMarginalDist (⊥ : SimpleGraph (Fin 1)) Finset.univ (1 / 3) 6
      (fun _ ↦ none) [0] unifAllowedDist := by
  rw [isFeasibleMarginalDist_def, allowedUpper_third_six, alphaFloor_third_six]
  refine ⟨fun j tup ↦ ?_, fun j p hp ↦ ?_, fun j tup htup ↦ ?_, fun j tup₁ tup₂ h1 h2 ↦ ?_⟩
  · rcases j with ⟨_ | j, hj⟩
    · simp only [unifAllowedDist, unifAllowedBase]; split_ifs <;> norm_num
    · exfalso; simp only [List.length_cons, List.length_nil] at hj; omega
  · rcases j with ⟨_ | j, hj⟩
    · have hfn : (fun i ↦ unifAllowedDist ⟨0, by decide⟩ (Fin.snoc p i)) = unifAllowedBase := by
        funext i
        dsimp only [unifAllowedDist]
        have hl : (Fin.snoc p i : Fin 1 → ℕ) 0 = i := by
          rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
        rw [hl]
      rw [hfn]
      exact unifAllowedBase_probDist
    · exfalso; simp only [List.length_cons, List.length_nil] at hj; omega
  · rcases j with ⟨_ | j, hj⟩
    · have hgt := not_feasible_fin1_single htup
      simp only [unifAllowedDist, unifAllowedBase, ite_eq_right (by omega : ¬ tup 0 ≤ 4)]
    · exfalso; simp only [List.length_cons, List.length_nil] at hj; omega
  · rcases j with ⟨_ | j, hj⟩
    · have ht1 := h1 0
      have ht2 := h2 0
      simp only [unifAllowedDist, unifAllowedBase, ite_eq_left (by omega : tup₁ 0 ≤ 4),
        ite_eq_left (by omega : tup₂ 0 ≤ 4)]
    · exfalso; simp only [List.length_cons, List.length_nil] at hj; omega

private lemma unifPlateauDist_alphaInv : IsPrefixAlphaInvariant (1 / 3) 6 unifPlateauDist := by
  rw [isPrefixAlphaInvariant_def]
  intro j tup₁ tup₂ hcond
  fin_cases j
  rcases hcond 0 with heq | ⟨h1, h2⟩
  · simp [unifPlateauDist, heq]
  · rw [alphaFloor_third_six] at h1 h2
    simp [unifPlateauDist, unifPlateauBase, h1, h2]

private lemma unifAllowedDist_alphaInv : IsPrefixAlphaInvariant (1 / 3) 6 unifAllowedDist := by
  rw [isPrefixAlphaInvariant_def]
  intro j tup₁ tup₂ hcond
  fin_cases j
  rcases hcond 0 with heq | ⟨h1, h2⟩
  · simp [unifAllowedDist, heq]
  · rw [alphaFloor_third_six] at h1 h2
    simp [unifAllowedDist, unifAllowedBase,
      (h1.trans (by decide : 2 ≤ 4)), (h2.trans (by decide : 2 ≤ 4))]

private lemma recursionNum_deg1_eq (y : ∀ j : Fin 1, (Fin (j.1 + 1) → ℕ) → ℝ) (m : ℕ) :
    recursionNum 4 6 1 y m = ∑ k ∈ allowedRange 4 6 m, y ⟨0, by decide⟩ ![k] := by
  rw [recursionNum_def]
  refine Finset.sum_bij (fun ns _ ↦ ns 0) ?_ ?_ ?_ ?_
  · intro ns hns; exact Fintype.mem_piFinset.mp hns 0
  · intro ns₁ _ ns₂ _ heq; ext i; fin_cases i; exact heq
  · intro k hk
    refine ⟨![k], Fintype.mem_piFinset.mpr fun i ↦ ?_, rfl⟩
    fin_cases i; exact hk
  · intro ns _
    rw [Fin.prod_univ_one]
    congr 1; ext i; fin_cases i; rfl

private lemma partialDerivU_deg1_zero (y : ∀ j : Fin 1, (Fin (j.1 + 1) → ℕ) → ℝ) (m : ℕ) :
    partialDerivU 4 6 1 y m ⟨0, by decide⟩ ![0] = 1 := by
  rw [partialDerivU_def]
  have hmem : ∀ i : Fin 1, (![0] : Fin 1 → ℕ) i ∈ allowedRange 4 6 m := fun i ↦ by
    rw [mem_allowedRange_iff]
    fin_cases i
    change (0 : ℕ) ≤ 4 ∧ (0 : ℕ) ≤ 6 - m
    omega
  rw [ite_eq_left hmem, prefixProdB_def,
    Finset.prod_eq_one (fun r _ ↦ Fin.elim0 r), one_mul, suffixSumA_def]
  have hcard : (Fintype.piFinset (fun _ : Fin (1 - (0 + 1)) ↦ allowedRange 4 6 m)).card = 1 := by
    rw [Fintype.card_piFinset, Finset.prod_eq_one]
    intro r _; exact Fin.elim0 r
  rw [Finset.card_eq_one] at hcard
  rcases hcard with ⟨s, hs⟩
  rw [hs, Finset.sum_singleton]
  exact Finset.prod_eq_one fun r _ ↦ Fin.elim0 r

private lemma partialDerivL_deg1_zero (y : ∀ j : Fin 1, (Fin (j.1 + 1) → ℕ) → ℝ) :
    partialDerivL 4 6 0 1 y ⟨0, by decide⟩ ![0] = 5 := by
  rw [partialDerivL_def, show min 4 (6 - 0) = 4 by decide]
  have hcongr :
      ∑ m ∈ Finset.Icc 0 4, partialDerivU 4 6 1 y m ⟨0, by decide⟩ ![0] =
        ∑ _m ∈ Finset.Icc 0 4, (1 : ℝ) :=
    Finset.sum_congr rfl fun m _ ↦ partialDerivU_deg1_zero y m
  rw [hcongr, Finset.sum_const, Nat.card_Icc]; norm_num

private lemma recursionDenom_unifPlateauDist :
    recursionDenom 4 6 0 1 unifPlateauDist = 5 := by
  have hnum : ∀ m ≤ 4, recursionNum 4 6 1 unifPlateauDist m = 1 := fun m hm ↦ by
    rw [recursionNum_deg1_eq]
    have hsub : Finset.Icc 0 2 ⊆ allowedRange 4 6 m := fun k hk ↦ by
      rw [mem_allowedRange_iff]
      have := (Finset.mem_Icc.mp hk).2
      omega
    have hcut :
        ∑ k ∈ allowedRange 4 6 m, unifPlateauDist ⟨0, by decide⟩ ![k] =
          ∑ k ∈ Finset.Icc 0 2, unifPlateauDist ⟨0, by decide⟩ ![k] := by
      symm
      refine Finset.sum_subset hsub fun k hk hnot ↦ ?_
      simp only [Finset.mem_Icc, not_and, not_le] at hnot
      have hk_gt : 2 < k := hnot (Nat.zero_le k)
      change unifPlateauBase k = 0
      simp only [unifPlateauBase, ite_eq_right (by omega : ¬ k ≤ 2)]
    rw [hcut]
    have hcongr :
        ∑ k ∈ Finset.Icc 0 2, unifPlateauDist ⟨0, by decide⟩ ![k] =
          ∑ _k ∈ Finset.Icc 0 2, (1 / 3 : ℝ) :=
      Finset.sum_congr rfl fun k hk ↦ by
        simp [unifPlateauDist, unifPlateauBase, (Finset.mem_Icc.mp hk).2]
    rw [hcongr, Finset.sum_const, Nat.card_Icc]; norm_num
  rw [recursionDenom_def, show min 4 (6 - 0) = 4 by decide]
  have hsum :
      ∑ m ∈ Finset.Icc 0 4, recursionNum 4 6 1 unifPlateauDist m =
        ∑ _m ∈ Finset.Icc 0 4, (1 : ℝ) :=
    Finset.sum_congr rfl fun m hm ↦ hnum m (Finset.mem_Icc.mp hm).2
  rw [hsum, Finset.sum_const, Nat.card_Icc]; norm_num

/-- **Counterexample to Lemma `upper` denominator bound** (`sections/correlation_decay.tex:85`):
with `G = ⊥ : SimpleGraph (Fin 1)`, `N = 6`, `α = 1/3` (`M = 4`, `A = 2`), `b = 0`, the
uniform distribution `y` on `[0, 2]` satisfies `IsFeasibleMarginalDist` and
`IsPrefixAlphaInvariant` with `recursionDenom 4 6 0 1 y = 5 > 4 = (1 - 1/3) * 6`; moreover,
the strictly positive uniform distribution `y'` on `[0, 4]` satisfies `y' > 0` on `[0, 4]` and
gives `recursionDenom 4 6 0 1 y' = 22 / 5 > 4 = (1 - 1/3) * 6`. -/
theorem upper_bound_denom_counterexample :
    (∃ y : ∀ j : Fin ([0] : List (Fin 1)).length, (Fin (j.1 + 1) → ℕ) → ℝ,
      IsFeasibleMarginalDist (⊥ : SimpleGraph (Fin 1)) Finset.univ (1 / 3) 6
        (fun _ ↦ none) [0] y ∧
      IsPrefixAlphaInvariant (1 / 3) 6 y ∧
      recursionDenom 4 6 0 1 y = 5 ∧
      (1 - 1 / 3 : ℝ) * 6 < recursionDenom 4 6 0 1 y) ∧
    (∃ y' : ∀ j : Fin ([0] : List (Fin 1)).length, (Fin (j.1 + 1) → ℕ) → ℝ,
      (∀ j tup, (∀ i, tup i ≤ 4) → 0 < y' j tup) ∧
      IsFeasibleMarginalDist (⊥ : SimpleGraph (Fin 1)) Finset.univ (1 / 3) 6
        (fun _ ↦ none) [0] y' ∧
      IsPrefixAlphaInvariant (1 / 3) 6 y' ∧
      recursionDenom 4 6 0 1 y' = 22 / 5 ∧
      (1 - 1 / 3 : ℝ) * 6 < recursionDenom 4 6 0 1 y') := by
  constructor
  · refine ⟨unifPlateauDist, unifPlateauDist_feasible, unifPlateauDist_alphaInv,
      recursionDenom_unifPlateauDist, ?_⟩
    rw [recursionDenom_unifPlateauDist]; norm_num
  · have hpos : ∀ (j : Fin ([0] : List (Fin 1)).length) (tup : Fin (j.1 + 1) → ℕ),
        (∀ i, tup i ≤ 4) → 0 < unifAllowedDist j tup := by
      intro j tup htup; fin_cases j
      simp only [unifAllowedDist, unifAllowedBase, ite_eq_left (htup 0)]; norm_num
    have hden : recursionDenom 4 6 0 1 unifAllowedDist = 22 / 5 := by
      have hnum : ∀ m ≤ 4, recursionNum 4 6 1 unifAllowedDist m =
          ((min (6 - m) 4 + 1 : ℕ) : ℝ) * (1 / 5 : ℝ) := fun m _ ↦ by
        rw [recursionNum_deg1_eq, allowedRange_def]
        have hcongr :
            ∑ k ∈ Finset.Icc 0 (min (6 - m) 4), unifAllowedDist ⟨0, by decide⟩ ![k] =
              ∑ _k ∈ Finset.Icc 0 (min (6 - m) 4), (1 / 5 : ℝ) :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hk_le := (Finset.mem_Icc.mp hk).2.trans (min_le_right _ _)
            simp [unifAllowedDist, unifAllowedBase, hk_le]
        rw [hcongr, Finset.sum_const, Nat.card_Icc, Nat.sub_zero, nsmul_eq_mul]
      rw [recursionDenom_def, show min 4 (6 - 0) = 4 by decide, sum_Icc_zero_four,
        hnum 0 (by decide), hnum 1 (by decide), hnum 2 (by decide), hnum 3 (by decide),
        hnum 4 (by decide)]
      norm_num
    refine ⟨unifAllowedDist, hpos, unifAllowedDist_feasible, unifAllowedDist_alphaInv, hden, ?_⟩
    rw [hden]; norm_num

/-- **Counterexample to Lemma `upper` `∂L` bound** (`sections/correlation_decay.tex:87`):
with `G = ⊥ : SimpleGraph (Fin 1)`, `N = 6`, `α = 1/3` (`M = 4`, `b = 0`), the strictly
positive uniform distribution `y` on `[0, 4]` satisfies `IsFeasibleMarginalDist` and
`IsPrefixAlphaInvariant`, yet `partialDerivL 4 6 0 1 y ⟨0, _⟩ ![0] = 5 > 4 =
((1 - 1/3) * 6) / ((1/3) * 6) ^ 0`. -/
theorem upper_bound_partialDerivL_counterexample :
    ∃ y : ∀ j : Fin ([0] : List (Fin 1)).length, (Fin (j.1 + 1) → ℕ) → ℝ,
      (∀ j tup, (∀ i, tup i ≤ 4) → 0 < y j tup) ∧
      IsFeasibleMarginalDist (⊥ : SimpleGraph (Fin 1)) Finset.univ (1 / 3) 6
        (fun _ ↦ none) [0] y ∧
      IsPrefixAlphaInvariant (1 / 3) 6 y ∧
      partialDerivL 4 6 0 1 y ⟨0, by decide⟩ ![0] = 5 ∧
      ((1 - 1 / 3 : ℝ) * 6) / ((1 / 3 : ℝ) * 6) ^ 0 <
        partialDerivL 4 6 0 1 y ⟨0, by decide⟩ ![0] := by
  refine ⟨unifAllowedDist, fun j tup htup ↦ ?_, unifAllowedDist_feasible,
    unifAllowedDist_alphaInv, partialDerivL_deg1_zero unifAllowedDist, ?_⟩
  · fin_cases j
    simp only [unifAllowedDist, unifAllowedBase, ite_eq_left (htup 0)]; norm_num
  · rw [partialDerivL_deg1_zero]; norm_num

end UpperBoundCounterexample

/-! ### 6. Missing `1 +` Typo in Theorem `counting algorithm` -/

section CountingAlgorithmTypo

private lemma one_sub_mul_le_pow {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * δ ≤ (1 - δ) ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := one_sub_mul_le_pow hδ0 hδ1 m
    have h1 : (1 - (m : ℝ) * δ) * (1 - δ) ≤ (1 - δ) ^ m * (1 - δ) :=
      mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hδ1)
    have h2 : 1 - ((m + 1 : ℕ) : ℝ) * δ ≤ (1 - (m : ℝ) * δ) * (1 - δ) := by
      push_cast; nlinarith [sq_nonneg δ]
    exact le_trans h2 (by simpa [pow_succ] using h1)

/-- **Counterexample to the missing `1 +` in Theorem `counting algorithm`**
(`sections/algorithms.tex:112`):
for any `m ≥ 2` and `G = ⊥ : SimpleGraph (Fin m)` (`Δ = 0`, `α = 1/3 > alphaThreshold 0 = 0`,
`N = 6`, `M = 4`, `β = none`), exact marginal estimates `y_k = x_k` along `List.finRange m`
yield `Z_hat / Z = 1`, which satisfies `(1 - 1/m) ≤ (1 - δ)^m ≤ Z_hat / Z ≤ (1 + δ)^m` for all
`0 < δ < 1 / m^2`, yet violates `Z_hat / Z ≤ c / m` whenever `0 < c ≤ m - 1` (and no constant
`C` satisfies `1 ≤ C / m` for all `m ≥ 2`). -/
theorem counting_algorithm_rhs_typo_counterexample (m : ℕ) (hm : 2 ≤ m) :
    let G : SimpleGraph (Fin m) := ⊥
    let β : Fin m → Option ℕ := fun _ ↦ none
    let vs := List.finRange m
    let x : Fin vs.length → ℝ := fun k ↦
      marginalProb G Finset.univ 4 6 (prefixZeroAssign β (vs.take k.1)) vs[k.1] 0
    let y : Fin vs.length → ℝ := x
    let Z : ℝ := (partitionFn G Finset.univ 4 6 β : ℝ)
    let Z_hat : ℝ := ∏ k : Fin vs.length, (y k)⁻¹
    alphaThreshold 0 < (1 / 3 : ℝ) ∧
    allowedUpper (1 / 3 : ℝ) 6 = 4 ∧
    0 < Z ∧
    (∀ k, 0 < x k) ∧
    Z_hat / Z = 1 ∧
    (∀ δ : ℝ, 0 < δ → δ < 1 / (m : ℝ) ^ 2 →
      1 - 1 / (m : ℝ) ≤ (1 - δ) ^ m ∧
      (1 - δ) ^ m ≤ Z_hat / Z ∧
      Z_hat / Z ≤ (1 + δ) ^ m) ∧
    (∀ c : ℝ, 0 < c → c ≤ (m : ℝ) - 1 → ¬ (Z_hat / Z ≤ c / (m : ℝ))) ∧
    (¬ ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → (1 : ℝ) ≤ C / (n : ℝ)) := by
  dsimp only
  let G : SimpleGraph (Fin m) := ⊥
  let β : Fin m → Option ℕ := fun _ ↦ none
  let vs := List.finRange m
  have hβ : IsFeasibleAssign G Finset.univ 4 6 β := by
    rw [isFeasibleAssign_def]
    exact ⟨fun _ _ _ hc ↦ by simp [β] at hc, fun _ _ _ _ hadj ↦ False.elim hadj⟩
  have hZpos : 0 < (partitionFn G Finset.univ 4 6 β : ℝ) :=
    (Nat.cast_pos (α := ℝ)).mpr
      ((isFeasibleAssign_iff_partitionFn_pos (M := 4) (N := 6) (by decide)).mp hβ)
  have hxpos : ∀ k : Fin vs.length,
      0 < marginalProb G Finset.univ 4 6 (prefixZeroAssign β (vs.take k.1)) vs[k.1] 0 := by
    intro k
    have hk_feas := isFeasibleAssign_prefixZeroAssign (by decide) hβ (vs.take k.1)
    have hk_upd := isFeasibleAssign_update_zero hk_feas vs[k.1] (by decide)
    have hden : 0 < (partitionFn G Finset.univ 4 6
        (prefixZeroAssign β (vs.take k.1)) : ℝ) :=
      (Nat.cast_pos (α := ℝ)).mpr
        ((isFeasibleAssign_iff_partitionFn_pos (M := 4) (N := 6) (by decide)).mp hk_feas)
    have hnum : 0 < (partitionFn G Finset.univ 4 6
        (Function.update (prefixZeroAssign β (vs.take k.1)) vs[k.1] (some 0)) : ℝ) :=
      (Nat.cast_pos (α := ℝ)).mpr
        ((isFeasibleAssign_iff_partitionFn_pos (M := 4) (N := 6) (by decide)).mp hk_upd)
    have hne : partitionFn G Finset.univ 4 6 (prefixZeroAssign β (vs.take k.1)) ≠ 0 :=
      ((isFeasibleAssign_iff_partitionFn_pos (M := 4) (N := 6) (by decide)).mp hk_feas).ne'
    rw [marginalProb_def, ite_eq_right hne]
    exact div_pos hnum hden
  have htele :
      (partitionFn G Finset.univ 4 6 β : ℝ) =
        ∏ k : Fin vs.length,
          (marginalProb G Finset.univ 4 6 (prefixZeroAssign β (vs.take k.1)) vs[k.1] 0)⁻¹ :=
    telescoping_partitionFn (by decide) hβ fun v _ ↦ List.mem_finRange v
  have hrat :
      (∏ k : Fin vs.length,
          (marginalProb G Finset.univ 4 6 (prefixZeroAssign β (vs.take k.1)) vs[k.1] 0)⁻¹) /
        (partitionFn G Finset.univ 4 6 β : ℝ) = 1 := by
    rw [← htele, div_self hZpos.ne']
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < (m : ℝ) := by linarith
  refine ⟨by rw [alphaThreshold_zero]; norm_num, allowedUpper_third_six, hZpos, hxpos, hrat,
    ?_, ?_, ?_⟩
  · intro δ hδ0 hδm
    have hδ1 : δ ≤ 1 := by
      have hm2 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
      have h1m : 1 / (m : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hm2
      linarith
    have hbern := one_sub_mul_le_pow hδ0.le hδ1 m
    have hmδ : (m : ℝ) * δ ≤ 1 / (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hδm.le hmpos.le
      have heq : (m : ℝ) * (1 / (m : ℝ) ^ 2) = 1 / (m : ℝ) := by field_simp [hmpos.ne']
      linarith [hmul, heq]
    have hlow : 1 - 1 / (m : ℝ) ≤ (1 - δ) ^ m := by linarith
    have hlen : vs.length = m := List.length_finRange
    have happrox := telescoping_approx_ratio (m := vs.length) hδ1 hxpos hxpos fun k ↦ by
      rw [div_self (hxpos k).ne']
      exact ⟨by linarith, by linarith⟩
    rw [← htele, div_self hZpos.ne', hlen] at happrox
    rw [hrat]
    exact ⟨hlow, happrox.1, happrox.2⟩
  · intro c hc0 hcm hle
    rw [hrat] at hle
    have hdiv : c / (m : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) :=
      div_le_div_of_nonneg_right hcm hmpos.le
    have hlt : ((m : ℝ) - 1) / (m : ℝ) < 1 := by
      rw [div_lt_one hmpos]; linarith
    linarith
  · rintro ⟨C, hC⟩
    let n : ℕ := max 2 (Nat.floor (max C 0) + 2)
    have hn2 : 2 ≤ n := le_max_left _ _
    have hn_gt : C < (n : ℝ) := by
      have h1 : C ≤ max C 0 := le_max_left _ _
      have h2 : max C 0 < (Nat.floor (max C 0) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : Nat.floor (max C 0) + 2 ≤ n := le_max_right _ _
      have h3R : ((Nat.floor (max C 0) : ℝ) + 2) ≤ (n : ℝ) := by exact_mod_cast h3
      linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    have h1 := hC n hn2
    have h2 : C / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr hn_gt
    linarith

end CountingAlgorithmTypo

/-! ### 7. Volume Formula for `α ≥ 1 / 2` in `main.tex` -/

section HalfLeVolumeCounterexample

/-- **Counterexample to the `(1 / 2)^{|V|}` volume claim for `α ≥ 1 / 2`**
(`main.tex:127, 246`): for any `m ≥ 1`, any `G : SimpleGraph (Fin m)`, and any `α ∈ (1 / 2, 1]`,
the edge constraints are redundant (`1 / 2 ≤ α ≤ 1`), yet
`polytopeVolume (restrictedIndepSetPolytope G α) = (1 - α) ^ m ≠ (1 / 2) ^ m` (and when `1 < α`,
the polytope is empty with volume `0 ≠ (1 / 2) ^ m`); in particular, for `G = ⊥` on `Fin 1` and
`α = 3 / 4`, the volume equals `1 / 4 ≠ 1 / 2`. -/
theorem half_le_volume_counterexample :
    (∀ m : ℕ, 1 ≤ m → ∀ (G : SimpleGraph (Fin m)) {α : ℝ}, α ∈ Set.Ioc (1 / 2 : ℝ) 1 →
      1 / 2 ≤ α ∧ α ≤ 1 ∧
      polytopeVolume (restrictedIndepSetPolytope G α) = (1 - α) ^ m ∧
      (1 - α) ^ m ≠ (1 / 2 : ℝ) ^ m) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ (G : SimpleGraph (Fin m)) {α : ℝ}, 1 < α →
      1 / 2 ≤ α ∧
      polytopeVolume (restrictedIndepSetPolytope G α) = 0 ∧
      (0 : ℝ) ≠ (1 / 2 : ℝ) ^ m) ∧
    (1 / 2 ≤ (3 / 4 : ℝ) ∧
      polytopeVolume (restrictedIndepSetPolytope (⊥ : SimpleGraph (Fin 1)) (3 / 4)) = 1 / 4 ∧
      polytopeVolume (restrictedIndepSetPolytope (⊥ : SimpleGraph (Fin 1)) (3 / 4)) ≠
        (1 / 2 : ℝ) ^ (1 : ℕ)) := by
  have hIoc :
      ∀ m : ℕ, 1 ≤ m → ∀ (G : SimpleGraph (Fin m)) {α : ℝ}, α ∈ Set.Ioc (1 / 2 : ℝ) 1 →
        1 / 2 ≤ α ∧ α ≤ 1 ∧
        polytopeVolume (restrictedIndepSetPolytope G α) = (1 - α) ^ m ∧
        (1 - α) ^ m ≠ (1 / 2 : ℝ) ^ m := by
    intro m hm G α hα
    have hα1 : 1 / 2 ≤ α := hα.1.le
    have hα2 : α ≤ 1 := hα.2
    have hvol : polytopeVolume (restrictedIndepSetPolytope G α) = (1 - α) ^ m := by
      simpa [Fintype.card_fin] using
        polytopeVolume_restrictedIndepSetPolytope_of_half_le G hα1 hα2
    have hlt : (1 - α) ^ m < (1 / 2 : ℝ) ^ m :=
      pow_lt_pow_left₀ (by linarith [hα.1]) (by linarith [hα.2]) (by omega)
    exact ⟨hα1, hα2, hvol, hlt.ne⟩
  have hGt :
      ∀ m : ℕ, 1 ≤ m → ∀ (G : SimpleGraph (Fin m)) {α : ℝ}, 1 < α →
        1 / 2 ≤ α ∧
        polytopeVolume (restrictedIndepSetPolytope G α) = 0 ∧
        (0 : ℝ) ≠ (1 / 2 : ℝ) ^ m := by
    intro m hm G α hα
    have hempty : restrictedIndepSetPolytope G α = ∅ := by
      ext x
      simp only [mem_restrictedIndepSetPolytope_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      intro hbox _
      have hx0 := hbox ⟨0, by omega⟩
      linarith
    have hvol : polytopeVolume (restrictedIndepSetPolytope G α) = 0 := by
      simp [polytopeVolume_def, hempty]
    exact ⟨by linarith, hvol, (pow_pos (by norm_num) m).ne⟩
  refine ⟨hIoc, hGt, by norm_num, ?_, ?_⟩
  · have h := hIoc 1 le_rfl (⊥ : SimpleGraph (Fin 1)) (α := 3 / 4) ⟨by norm_num, by norm_num⟩
    rw [h.2.2.1]; norm_num
  · have h := hIoc 1 le_rfl (⊥ : SimpleGraph (Fin 1)) (α := 3 / 4) ⟨by norm_num, by norm_num⟩
    rw [h.2.2.1]; norm_num

end HalfLeVolumeCounterexample

end Papers.arxiv_2312_03906
