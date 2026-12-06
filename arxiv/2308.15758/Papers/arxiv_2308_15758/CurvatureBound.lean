module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brandon Van Over, Bowen Li, Edwin K. P.
   Chong, Ali Pezeshki, "An Improved Greedy Curvature Bound in Finite-Horizon String
   Optimization with Application to a Sensor Coverage Problem", arXiv:2308.15758,
   https://arxiv.org/abs/2308.15758. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.WithBot
public import Papers.arxiv_2308_15758.SetMatroid

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Greedy Curvature, Improved Upper Bounds, and Performance Guarantees

Formalizes Section III (Theorem 1, greedy curvature `α_G`) and Section IV (Definitions 4–7,
Remarks 8–9, Lemma 4, and Theorem 2) of Van Over, Li, Chong, and Pezeshki (`arXiv:2308.15758`).

## Main definitions

- `Papers.arxiv_2308_15758.feasiblePosActions`: the set `X^G_i` of actions feasible at `G_{i-1}`
  with `ρ_a(∅) > 0` (`main.tex:338`, coinciding with `N^i` at `main.tex:307` on set matroids).
- `Papers.arxiv_2308_15758.stageAlpha`, `Papers.arxiv_2308_15758.minAlpha`,
  `Papers.arxiv_2308_15758.greedyCurvature`: stagewise factors `α_i`, minimum factor `α`, and
  greedy curvature `α_G = 1 - α` (Definition 4 and Remark 8, `main.tex:303-307`, `main.tex:342`).
- `Papers.arxiv_2308_15758.curvatureUpperBoundS`: the curvature-based upper bound
  `S(G_K, α) : WithTop ℝ` (Definition 5, `main.tex:349-356`).
- `Papers.arxiv_2308_15758.IsTopSingletons`, `Papers.arxiv_2308_15758.singletonUpperBoundR`:
  top-`K` distinct singleton actions `r_1, ..., r_K` and upper bound `R` (Definition 6,
  `main.tex:371-379`).
- `Papers.arxiv_2308_15758.combinedUpperBoundB`, `Papers.arxiv_2308_15758.stageBeta`,
  `Papers.arxiv_2308_15758.minBeta`: the combined upper bound `B = min(S(G_K, α), R)` and
  coefficients `β_i`, `β` (Definition 7 and Remark 9, `main.tex:383-393`).
- `Papers.arxiv_2308_15758.uniformSingletonUpperBoundR`,
  `Papers.arxiv_2308_15758.uniformCombinedUpperBoundB`: with-replacement upper bound
  `R_unif = K · ρ_{g_1}(∅)` and `B_unif = min(S(G_K, α), R_unif)` for uniform string matroids
  where actions may repeat.

## Main results

- `Papers.arxiv_2308_15758.eval_le_curvatureUpperBoundS` (Lemma 4, `main.tex:361-367`):
  `f(O_K) ≤ S(G_K, α)` under Remark 2, specialized to both set-matroid string matroids and uniform
  string matroids.
- `Papers.arxiv_2308_15758.theorem2_setMatroid` (Theorem 2, `main.tex:397-419`): for every
  finite-rank set matroid `M`,
  `f̃(G_K) / f̃(O_K) ≥ f̃(G_K) / B ≥ 1/K + α(K-1)/K = 1 - α_G(K-1)/K`.
- `Papers.arxiv_2308_15758.theorem2_uniform_nodup` and
  `Papers.arxiv_2308_15758.theorem2_uniform`: Theorem 2 for uniform string matroids (literal `B`
  when `O_K` has distinct actions, and repaired `B_unif` for arbitrary strings with repeated
  actions).
- `Papers.arxiv_2308_15758.conforti_cornuejols_bound_setMatroid`,
  `Papers.arxiv_2308_15758.conforti_cornuejols_bound_uniform` (Theorem 1, `main.tex:311-316`):
  the Conforti–Cornuéjols lower bound `f(G_K) / f(O_K) ≥ 1 - α_G (K - 1) / K`.
- `Papers.arxiv_2308_15758.exists_uniform_counterexample_R_lt_opt`: formal counterexample showing
  that on a uniform string matroid with repeated actions allowed, the without-replacement sum `R`
  (Definition 6) can satisfy `B = R < f(O_K)` and `f(G_K) / f(O_K) < f(G_K) / B`.
-/

public section

namespace Papers.arxiv_2308_15758

variable {α : Type*}

/-- The set `X^G_i = {a : [a] ∈ X, ρ_a(∅) > 0, a feasible at G.take i}` (`main.tex:338`). -/
@[nolint defsWithUnderscore]
def feasiblePosActions (X : Set (List α)) (f : List α → ℝ) (G : List α) (i : ℕ) : Set α :=
  {a : α | [a] ∈ X ∧ (0 : ℝ) < discreteDeriv f [] a ∧ IsFeasible X (G.take i) a}

/-- Membership characterization for `feasiblePosActions`. -/
theorem mem_feasiblePosActions_iff (X : Set (List α)) (f : List α → ℝ) (G : List α) (i : ℕ)
    (a : α) :
    a ∈ feasiblePosActions X f G i ↔
      [a] ∈ X ∧ (0 : ℝ) < discreteDeriv f [] a ∧ IsFeasible X (G.take i) a := by
  rfl

/-- On a string matroid `𝒜*_K(M)` arising from a set matroid `M`, `X^G_i` coincides identically with
Conforti–Cornuéjols's set `N^i = {j ∉ G_{i-1} : G_{i-1} ∪ {j} ∈ X, ρ_j(∅) > 0}`
(`main.tex:307`, `main.tex:338`). -/
theorem feasiblePosActions_stringMatroidOfMatroid {M : Matroid α} {K : ℕ} (hK : M.eRank = K)
    {f : Set α → ℝ} {G : List α} (hG : G ∈ stringMatroidOfMatroid M) (i : ℕ) :
    feasiblePosActions (stringMatroidOfMatroid M) (stringExtension f) G i =
      {a : α | a ∉ G.take i ∧ M.Indep (insert a (stringToSet (G.take i))) ∧
        (0 : ℝ) < f {a} - f ∅} := by
  have htake : G.take i ∈ stringMatroidOfMatroid M :=
    (isFiniteRankStringMatroid_ofMatroid M hK).take_mem hG i
  ext a
  rw [mem_feasiblePosActions_iff, isFeasible_stringMatroidOfMatroid_iff htake a,
    mem_stringMatroidOfMatroid_iff, discreteDeriv_eq_sub, stringExtension_eq, stringExtension_eq,
    stringToSet_nil]
  have hsing : stringToSet ([] ++ [a]) = {a} := by
    ext x; simp [mem_stringToSet_iff]
  have hsing' : stringToSet [a] = {a} := by
    ext x; simp [mem_stringToSet_iff]
  rw [hsing, hsing']
  constructor
  · rintro ⟨_, hpos, ha, hind⟩
    exact ⟨ha, hind, hpos⟩
  · rintro ⟨ha, hind, hpos⟩
    refine ⟨⟨List.nodup_singleton a,
      hind.subset (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))⟩, hpos, ha, hind⟩

/-- Definition 4 (`main.tex:342-344`): stagewise curvature factor
`α_i := inf_{a ∈ X^G_i} (ρ_a(G.take i) / ρ_a(∅))`, defaulting to `1` when `X^G_i` is empty. -/
@[nolint defsWithUnderscore]
noncomputable def stageAlpha (X : Set (List α)) (f : List α → ℝ) (G : List α) (i : ℕ) : ℝ := by
  classical
  exact if (feasiblePosActions X f G i).Nonempty then
    sInf ((fun a ↦ discreteDeriv f (G.take i) a / discreteDeriv f [] a) ''
      feasiblePosActions X f G i)
  else 1

/-- When `X^G_i` is nonempty, `stageAlpha` equals the infimum of `ρ_a(G.take i) / ρ_a(∅)`. -/
theorem stageAlpha_eq_sInf {X : Set (List α)} {f : List α → ℝ} {G : List α} {i : ℕ}
    (hne : (feasiblePosActions X f G i).Nonempty) :
    stageAlpha X f G i =
      sInf ((fun a ↦ discreteDeriv f (G.take i) a / discreteDeriv f [] a) ''
        feasiblePosActions X f G i) := by
  classical
  simp [stageAlpha, hne]

/-- When `X^G_i` is empty, `stageAlpha` takes the vacuous-infimum value `1`. -/
theorem stageAlpha_eq_one_of_empty {X : Set (List α)} {f : List α → ℝ} {G : List α} {i : ℕ}
    (he : feasiblePosActions X f G i = ∅) :
    stageAlpha X f G i = 1 := by
  classical
  simp [stageAlpha, he]

/-- On finite nonempty `X^G_i`, `stageAlpha` is attained as the literal minimum of
`ρ_a(G.take i) / ρ_a(∅)` (Definition 4, `main.tex:343`). -/
theorem exists_stageAlpha_eq_of_finite {X : Set (List α)} {f : List α → ℝ} {G : List α} {i : ℕ}
    (hfin : (feasiblePosActions X f G i).Finite) (hne : (feasiblePosActions X f G i).Nonempty) :
    ∃ a ∈ feasiblePosActions X f G i,
      stageAlpha X f G i = discreteDeriv f (G.take i) a / discreteDeriv f [] a := by
  classical
  have hfin_ne : hfin.toFinset.Nonempty := by
    rcases hne with ⟨a, ha⟩
    exact ⟨a, hfin.mem_toFinset.mpr ha⟩
  obtain ⟨a, ha', hamin⟩ :=
    Finset.exists_min_image hfin.toFinset
      (fun x ↦ discreteDeriv f (G.take i) x / discreteDeriv f [] x) hfin_ne
  have ha : a ∈ feasiblePosActions X f G i := hfin.mem_toFinset.mp ha'
  refine ⟨a, ha, ?_⟩
  rw [stageAlpha_eq_sInf hne]
  apply le_antisymm
  · refine csInf_le ⟨discreteDeriv f (G.take i) a / discreteDeriv f [] a, ?_⟩ ⟨a, ha, rfl⟩
    rintro _ ⟨b, hb, rfl⟩
    exact hamin b (hfin.mem_toFinset.mpr hb)
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨b, hb, rfl⟩
    exact hamin b (hfin.mem_toFinset.mpr hb)

/-- Remark 8 (`main.tex:346-347`): `0 ≤ α_i` for forward-monotone `f` when `G.take i ∈ X`. -/
theorem stageAlpha_nonneg {X : Set (List α)} {f : List α → ℝ}
    (hmono : IsForwardMonotoneOn f X) {G : List α} {i : ℕ} (htake : G.take i ∈ X) :
    (0 : ℝ) ≤ stageAlpha X f G i := by
  classical
  by_cases hne : (feasiblePosActions X f G i).Nonempty
  · rw [stageAlpha_eq_sInf hne]
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨a, ⟨_, hpos, hfeas⟩, rfl⟩
    exact div_nonneg (hmono.discreteDeriv_nonneg htake hfeas) hpos.le
  · rw [stageAlpha_eq_one_of_empty (Set.not_nonempty_iff_eq_empty.mp hne)]
    norm_num

/-- Remark 8 (`main.tex:346-347`): `α_i ≤ 1` for string submodular `f` when `[] ∈ X` and
`G.take i ∈ X`. -/
theorem stageAlpha_le_one {X : Set (List α)} {f : List α → ℝ}
    (hf : IsStringSubmodularOn f X) (h0 : [] ∈ X) {G : List α} {i : ℕ} (htake : G.take i ∈ X) :
    stageAlpha X f G i ≤ 1 := by
  classical
  by_cases hne : (feasiblePosActions X f G i).Nonempty
  · rw [stageAlpha_eq_sInf hne]
    rcases hne with ⟨a, ha⟩
    have hbdd :
        BddBelow ((fun b ↦ discreteDeriv f (G.take i) b / discreteDeriv f [] b) ''
          feasiblePosActions X f G i) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨b, ⟨_, hpos, hfeas⟩, rfl⟩
      exact div_nonneg (hf.forwardMonotone.discreteDeriv_nonneg htake hfeas) hpos.le
    exact (csInf_le hbdd ⟨a, ha, rfl⟩).trans
      (hf.discreteDeriv_div_le_one h0 htake ha.1 ha.2.2 ha.2.1)
  · rw [stageAlpha_eq_one_of_empty (Set.not_nonempty_iff_eq_empty.mp hne)]

/-- Remark 8 (`main.tex:346-347`): at the first stage (`i = 0`, `G_0 = []`), `α_1 = 1` by
definition. -/
theorem stageAlpha_zero (X : Set (List α)) (f : List α → ℝ) (G : List α) :
    stageAlpha X f G 0 = 1 := by
  classical
  by_cases hne : (feasiblePosActions X f G 0).Nonempty
  · rw [stageAlpha_eq_sInf hne]
    have himg :
        (fun a ↦ discreteDeriv f (G.take 0) a / discreteDeriv f [] a) ''
          feasiblePosActions X f G 0 = {1} := by
      ext y
      constructor
      · rintro ⟨a, ⟨_, hpos, _⟩, rfl⟩
        simp [div_self hpos.ne']
      · intro hy
        rcases hne with ⟨a, ha⟩
        refine ⟨a, ha, ?_⟩
        simp only [Set.mem_singleton_iff] at hy
        rw [hy]
        simp [div_self ha.2.1.ne']
    rw [himg, csInf_singleton]
  · rw [stageAlpha_eq_one_of_empty (Set.not_nonempty_iff_eq_empty.mp hne)]

/-- Fundamental bound from Definition 4 (`main.tex:366`): for any action `a` feasible at both `∅`
and `G.take i`, `α_i · ρ_a(∅) ≤ ρ_a(G.take i)`. -/
theorem stageAlpha_mul_le {X : Set (List α)} {f : List α → ℝ}
    (hmono : IsForwardMonotoneOn f X) (h0 : [] ∈ X) {G : List α} {i : ℕ} (htake : G.take i ∈ X)
    {a : α} (ha0 : [a] ∈ X) (hfeas : IsFeasible X (G.take i) a) :
    stageAlpha X f G i * discreteDeriv f [] a ≤ discreteDeriv f (G.take i) a := by
  have hnonneg0 : (0 : ℝ) ≤ discreteDeriv f [] a :=
    hmono.discreteDeriv_nonneg h0 ((isFeasible_nil_iff X a).mpr ha0)
  rcases eq_or_lt_of_le hnonneg0 with hzero | hpos
  · rw [← hzero, mul_zero]
    exact hmono.discreteDeriv_nonneg htake hfeas
  · have ha_mem : a ∈ feasiblePosActions X f G i := ⟨ha0, hpos, hfeas⟩
    have hbdd :
        BddBelow ((fun b ↦ discreteDeriv f (G.take i) b / discreteDeriv f [] b) ''
          feasiblePosActions X f G i) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨b, ⟨_, hbpos, hbfeas⟩, rfl⟩
      exact div_nonneg (hmono.discreteDeriv_nonneg htake hbfeas) hbpos.le
    have hle : stageAlpha X f G i ≤ discreteDeriv f (G.take i) a / discreteDeriv f [] a := by
      rw [stageAlpha_eq_sInf ⟨a, ha_mem⟩]
      exact csInf_le hbdd ⟨a, ha_mem, rfl⟩
    exact (le_div_iff₀ hpos).mp hle

/-- Minimum stagewise factor `α := min_{1 ≤ i ≤ K} α_i` (Remark 8, `main.tex:347`). -/
@[nolint defsWithUnderscore]
noncomputable def minAlpha (X : Set (List α)) (f : List α → ℝ) (G : List α) (K : ℕ) : ℝ :=
  if h : 0 < K then
    Finset.inf' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
      (fun i : Fin K ↦ stageAlpha X f G i.1)
  else 1

/-- Greedy curvature `α_G := 1 - α` of Conforti and Cornuéjols (`main.tex:303-307`). -/
@[nolint defsWithUnderscore]
noncomputable def greedyCurvature (X : Set (List α)) (f : List α → ℝ) (G : List α) (K : ℕ) : ℝ :=
  1 - minAlpha X f G K

/-- `minAlpha ≤ stageAlpha i` for every stage `i : Fin K`. -/
theorem minAlpha_le (X : Set (List α)) (f : List α → ℝ) (G : List α) {K : ℕ} (i : Fin K) :
    minAlpha X f G K ≤ stageAlpha X f G i.1 := by
  have hK : 0 < K := Nat.pos_of_ne_zero (Fin.pos i).ne'
  simp only [minAlpha, hK, ↓reduceDIte]
  exact Finset.inf'_le _ (Finset.mem_univ i)

/-- Lower bound characterization of `minAlpha`. -/
theorem le_minAlpha {X : Set (List α)} {f : List α → ℝ} {G : List α} {K : ℕ} (hK : 0 < K)
    {c : ℝ} (hc : ∀ i : Fin K, c ≤ stageAlpha X f G i.1) :
    c ≤ minAlpha X f G K := by
  simp only [minAlpha, hK, ↓reduceDIte]
  exact Finset.le_inf' _ _ fun i _ ↦ hc i

/-- `0 ≤ α` for forward-monotone `f` on a finite-rank string matroid. -/
theorem minAlpha_nonneg {X : Set (List α)} {f : List α → ℝ} {K : ℕ}
    (hX : IsFiniteRankStringMatroid X K) (hmono : IsForwardMonotoneOn f X)
    {G : List α} (hG : G ∈ X) :
    (0 : ℝ) ≤ minAlpha X f G K := by
  by_cases hK : 0 < K
  · exact le_minAlpha hK fun i ↦ stageAlpha_nonneg hmono (hX.take_mem hG i.1)
  · simp [minAlpha, hK]

/-- `α ≤ 1` for every `K`. -/
theorem minAlpha_le_one (X : Set (List α)) (f : List α → ℝ) (G : List α) (K : ℕ) :
    minAlpha X f G K ≤ 1 := by
  by_cases hK : 0 < K
  · exact (minAlpha_le X f G ⟨0, hK⟩).trans (by rw [stageAlpha_zero])
  · simp [minAlpha, hK]

/-- Algebraic identity from Section III (`main.tex:315`):
`1 - α_G · (K - 1) / K = 1 / K + α · (K - 1) / K`. -/
theorem greedyCurvatureBound_eq (X : Set (List α)) (f : List α → ℝ) (G : List α)
    {K : ℕ} (hK : 0 < K) :
    1 - greedyCurvature X f G K * ((K : ℝ) - 1) / (K : ℝ) =
      1 / (K : ℝ) + minAlpha X f G K * ((K : ℝ) - 1) / (K : ℝ) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  unfold greedyCurvature
  field_simp [hKne]
  ring

/-- The finite sum `∑_{i=1}^K (1 / α_i) ρ_{g_i}(G_{i-1})` used in Definition 5 (`main.tex:352`). -/
@[nolint defsWithUnderscore]
noncomputable def curvatureSumS (X : Set (List α)) (f : List α → ℝ) (G : List α) (K : ℕ) : ℝ :=
  ∑ i : Fin K,
    if h : i.1 < G.length then
      (stageAlpha X f G i.1)⁻¹ * discreteDeriv f (G.take i.1) (G[i.1]'h)
    else 0

/-- Expansion of `curvatureSumS` when `G.length = K`. -/
theorem curvatureSumS_eq (X : Set (List α)) (f : List α → ℝ) {G : List α} {K : ℕ}
    (hGlen : G.length = K) :
    curvatureSumS X f G K =
      ∑ i : Fin K,
        (stageAlpha X f G i.1)⁻¹ * discreteDeriv f (G.take i.1) (G[i.1]'(hGlen.symm ▸ i.2)) := by
  unfold curvatureSumS
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : i.1 < G.length := hGlen.symm ▸ i.2
  simp [hi]

/-- Definition 5 (`main.tex:349-356`): the curvature-based upper bound `S(G_K, α) : WithTop ℝ`,
equal to `∑_{i=1}^K (1 / α_i) ρ_{g_i}(G_{i-1})` when `α > 0` and `⊤` (`+∞`) when `α ≤ 0`. -/
@[nolint defsWithUnderscore]
noncomputable def curvatureUpperBoundS (X : Set (List α)) (f : List α → ℝ) (G : List α) (K : ℕ) :
    WithTop ℝ :=
  if (0 : ℝ) < minAlpha X f G K then
    (curvatureSumS X f G K : ℝ)
  else
    ⊤

/-- When `α ≤ 0`, `S(G_K, α) = ⊤`. -/
theorem curvatureUpperBoundS_of_minAlpha_le_zero {X : Set (List α)} {f : List α → ℝ} {G : List α}
    {K : ℕ} (hα : minAlpha X f G K ≤ 0) : curvatureUpperBoundS X f G K = ⊤ := by
  simp [curvatureUpperBoundS, not_lt.mpr hα]

/-- Lemma 4 (finite case, `main.tex:361-367`): when `α > 0` and `(G, O)` satisfies Remark 2,
`f(O_K) ≤ ∑_{i=1}^K (1 / α_i) ρ_{g_i}(G_{i-1})`. -/
theorem eval_le_curvatureSumS {X : Set (List α)} {f : List α → ℝ} {K : ℕ}
    (hX : IsFiniteRankStringMatroid X K) (hf : IsStringSubmodularOn f X) (hf0 : f [] = 0)
    {G O : List α} (hG : IsGreedyString X f G K) (hO : O ∈ X)
    (hcomp : ComponentFeasibleAlong X G O K) (hα : (0 : ℝ) < minAlpha X f G K) :
    f O ≤ curvatureSumS X f G K := by
  rw [eval_eq_sum_discreteDeriv_of_length hf0 hcomp.length_O, curvatureSumS_eq X f hG.length_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hαi : (0 : ℝ) < stageAlpha X f G i.1 := lt_of_lt_of_le hα (minAlpha_le X f G i)
  have hOtake : O.take i.1 ∈ X := hX.take_mem hO i.1
  have hOfeas : IsFeasible X (O.take i.1) (O[i.1]'(hcomp.length_O.symm ▸ i.2)) := by
    rw [isFeasible_iff, ← List.take_succ_eq_append_getElem]
    exact hX.take_mem hO (i.1 + 1)
  have hstep1 :
      discreteDeriv f (O.take i.1) (O[i.1]'(hcomp.length_O.symm ▸ i.2)) ≤
        discreteDeriv f [] (O[i.1]'(hcomp.length_O.symm ▸ i.2)) :=
    hf.discreteDeriv_le_empty hX.nil_mem hOtake (hcomp.singleton_mem i) hOfeas
  have hstep2 :
      stageAlpha X f G i.1 * discreteDeriv f [] (O[i.1]'(hcomp.length_O.symm ▸ i.2)) ≤
        discreteDeriv f (G.take i.1) (O[i.1]'(hcomp.length_O.symm ▸ i.2)) :=
    stageAlpha_mul_le hf.forwardMonotone hX.nil_mem (hX.take_mem hG.mem i.1)
      (hcomp.singleton_mem i) (hcomp.feasible_at_greedy i)
  have hstep3 :
      discreteDeriv f (G.take i.1) (O[i.1]'(hcomp.length_O.symm ▸ i.2)) ≤
        discreteDeriv f (G.take i.1) (G[i.1]'(hG.length_eq.symm ▸ i.2)) :=
    hG.discreteDeriv_le i (hcomp.feasible_at_greedy i)
  have hstep23 :
      discreteDeriv f [] (O[i.1]'(hcomp.length_O.symm ▸ i.2)) ≤
        (stageAlpha X f G i.1)⁻¹ *
          discreteDeriv f (G.take i.1) (G[i.1]'(hG.length_eq.symm ▸ i.2)) := by
    rw [inv_mul_eq_div, le_div_iff₀' hαi]
    exact hstep2.trans hstep3
  exact hstep1.trans hstep23

/-- Lemma 4 (`main.tex:361-367`): the sum `S(G_K, α) : WithTop ℝ` is an upper bound for `f(O_K)`
under Remark 2. -/
theorem eval_le_curvatureUpperBoundS {X : Set (List α)} {f : List α → ℝ} {K : ℕ}
    (hX : IsFiniteRankStringMatroid X K) (hf : IsStringSubmodularOn f X) (hf0 : f [] = 0)
    {G O : List α} (hG : IsGreedyString X f G K) (hO : O ∈ X)
    (hcomp : ComponentFeasibleAlong X G O K) :
    (f O : WithTop ℝ) ≤ curvatureUpperBoundS X f G K := by
  unfold curvatureUpperBoundS
  split_ifs with hα
  · exact WithTop.coe_le_coe.mpr (eval_le_curvatureSumS hX hf hf0 hG hO hcomp hα)
  · exact le_top

/-- Lemma 4 for any string matroid `𝒜*_K(M)` arising from a finite-rank set matroid `M`: holds for
every feasible string `O ∈ 𝒜*_K(M)` (using Lemma 3 to reorder a basis extending `ψ(O)`). -/
theorem eval_le_curvatureUpperBoundS_setMatroid {M : Matroid α} {K : ℕ} (hK : M.eRank = K)
    {f : Set α → ℝ} (hf : IsSetSubmodularOn f M) (hf0 : f ∅ = 0)
    {G O : List α}
    (hG : IsGreedyString (stringMatroidOfMatroid M) (stringExtension f) G K)
    (hO : O ∈ stringMatroidOfMatroid M) :
    (stringExtension f O : WithTop ℝ) ≤
      curvatureUpperBoundS (stringMatroidOfMatroid M) (stringExtension f) G K := by
  have hindO : M.Indep (stringToSet O) := ((mem_stringMatroidOfMatroid_iff M O).mp hO).2
  obtain ⟨Ω, hΩ, hsub⟩ := hindO.exists_isBase_superset
  rcases exists_basis_ordering_of_isBase hK hG.mem hG.length_eq hΩ with
    ⟨O', _, hO'mem, hO'set, hcomp, _⟩
  have hle : stringExtension f O ≤ stringExtension f O' := by
    rw [stringExtension_eq, stringExtension_eq, hO'set]
    exact hf.monotoneOn hindO hΩ.indep hsub
  exact (WithTop.coe_le_coe.mpr hle).trans
    (eval_le_curvatureUpperBoundS (isFiniteRankStringMatroid_ofMatroid M hK)
      (isStringSubmodularOn_stringExtension hf) (stringExtension_nil hf0) hG hO'mem hcomp)

/-- Lemma 4 for any uniform string matroid `𝒜*_K` and any feasible string `O ∈ 𝒜*_K`. -/
theorem eval_le_curvatureUpperBoundS_uniform [Nonempty α] {K : ℕ}
    {f : List α → ℝ} (hf : IsStringSubmodularOn f (uniformStringMatroid α K)) (hf0 : f [] = 0)
    {G O : List α} (hG : IsGreedyString (uniformStringMatroid α K) f G K)
    (hO : O ∈ uniformStringMatroid α K) :
    (f O : WithTop ℝ) ≤ curvatureUpperBoundS (uniformStringMatroid α K) f G K := by
  have hX := isFiniteRankStringMatroid_uniform (α := α) K
  rcases hX.exists_extend_basis hO with ⟨O', hO'mem, hpref, hO'len⟩
  have hle : f O ≤ f O' := (isForwardMonotoneOn_iff _ _).mp hf.forwardMonotone hO hO'mem hpref
  exact (WithTop.coe_le_coe.mpr hle).trans
    (eval_le_curvatureUpperBoundS hX hf hf0 hG hO'mem
      (componentFeasibleAlong_uniform hG.length_eq hO'len))

/-- Definition 6 (`main.tex:371-377`): a duplicate-free sequence `r = (r_1, ..., r_K)` of feasible
singleton actions with `r_1 = g_1` and `r_i ∈ argmax_{a ∈ X_1 \ {r_1, ..., r_{i-1}}} ρ_a(∅)`. -/
structure IsTopSingletons (X : Set (List α)) (f : List α → ℝ) (G r : List α) (K : ℕ) : Prop where
  /-- The sequence has length `K`. -/
  length_eq : r.length = K
  /-- The actions `r_1, ..., r_K` are pairwise distinct. -/
  nodup : r.Nodup
  /-- Every `r_i` is a valid length-1 string in `X`. -/
  singleton_mem : ∀ a ∈ r, [a] ∈ X
  /-- `r_1 = g_1` whenever `K > 0`. -/
  first_eq : ∀ (hK : 0 < K) (hG : 0 < G.length), r[0]'(length_eq.symm ▸ hK) = G[0]'hG
  /-- At each step `i`, `r_i` maximizes `ρ_a(∅)` among remaining feasible singletons. -/
  argmax_step :
    ∀ (i : Fin K) (a : α), [a] ∈ X → a ∉ r.take i.1 →
      discreteDeriv f [] a ≤ discreteDeriv f [] (r[i.1]'(length_eq.symm ▸ i.2))

/-- Definition 6 (`main.tex:376`): the top-`K` singleton upper bound `R := ∑_{i=1}^K ρ_{r_i}(∅)`. -/
@[nolint defsWithUnderscore]
def singletonUpperBoundR (f : List α → ℝ) (r : List α) : ℝ :=
  (r.map (fun a ↦ discreteDeriv f [] a)).sum

/-- Indexed-sum form of `singletonUpperBoundR` when `r.length = K`. -/
theorem singletonUpperBoundR_eq_sum (f : List α → ℝ) {r : List α} {K : ℕ} (hr : r.length = K) :
    singletonUpperBoundR f r =
      ∑ i : Fin K, discreteDeriv f [] (r[i.1]'(hr.symm ▸ i.2)) := by
  subst hr
  unfold singletonUpperBoundR
  rw [List.sum_eq_foldr]
  induction r with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.foldr_cons, List.length_cons, Fin.sum_univ_succ,
      Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ]
    rw [ih]

/-- `R = ∑_{a ∈ r.toFinset} ρ_a(∅)` for duplicate-free `r`. -/
private theorem singletonUpperBoundR_eq_finsetSum [DecidableEq α] (f : List α → ℝ)
    {r : List α} (hnd : r.Nodup) :
    singletonUpperBoundR f r = ∑ a ∈ r.toFinset, discreteDeriv f [] a := by
  unfold singletonUpperBoundR
  rw [List.sum_toFinset _ hnd]

/-- Sum of `ρ_a(∅)` over any duplicate-free list `O` of length `≤ K` of feasible singletons is
bounded above by `R` (the prose bound at `main.tex:379` for duplicate-free strings). -/
theorem sum_empty_discreteDeriv_le_singletonUpperBoundR {X : Set (List α)} {f : List α → ℝ}
    {G r O : List α} {K : ℕ} (hmono : IsForwardMonotoneOn f X) (h0 : [] ∈ X)
    (hr : IsTopSingletons X f G r K) (hOnd : O.Nodup) (hOlen : O.length ≤ K)
    (hOsing : ∀ a ∈ O, [a] ∈ X) :
    (O.map (fun a ↦ discreteDeriv f [] a)).sum ≤ singletonUpperBoundR f r := by
  classical
  have hOsum : (O.map (fun a ↦ discreteDeriv f [] a)).sum =
      ∑ a ∈ O.toFinset, discreteDeriv f [] a := by
    rw [List.sum_toFinset _ hOnd]
  rw [hOsum, singletonUpperBoundR_eq_finsetSum f hr.nodup]
  have hcard_le : O.toFinset.card ≤ r.toFinset.card := by
    rw [List.toFinset_card_of_nodup hOnd, List.toFinset_card_of_nodup hr.nodup, hr.length_eq]
    exact hOlen
  have hdiff_le : (O.toFinset \ r.toFinset).card ≤ (r.toFinset \ O.toFinset).card := by
    have h1 := Finset.card_sdiff_add_card_inter O.toFinset r.toFinset
    have h2 := Finset.card_sdiff_add_card_inter r.toFinset O.toFinset
    rw [Finset.inter_comm] at h2
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff_le
  let e : ↑(O.toFinset \ r.toFinset) ≃ ↑T := Finset.equivOfCardEq hTcard.symm
  have hdom :
      ∀ x ∈ O.toFinset \ r.toFinset, ∀ y ∈ r.toFinset \ O.toFinset,
        discreteDeriv f [] x ≤ discreteDeriv f [] y := by
    intro x hx y hy
    have hxO : x ∈ O := List.mem_toFinset.mp (Finset.mem_sdiff.mp hx).1
    have hxr : x ∉ r := fun h ↦ (Finset.mem_sdiff.mp hx).2 (List.mem_toFinset.mpr h)
    have hyr : y ∈ r := List.mem_toFinset.mp (Finset.mem_sdiff.mp hy).1
    rcases List.mem_iff_getElem.mp hyr with ⟨i, hi, rfl⟩
    have hiK : i < K := hr.length_eq ▸ hi
    have hxtake : x ∉ r.take i := fun h ↦ hxr (List.mem_of_mem_take h)
    exact hr.argmax_step ⟨i, hiK⟩ x (hOsing x hxO) hxtake
  have hsum_diff :
      ∑ x ∈ O.toFinset \ r.toFinset, discreteDeriv f [] x ≤
        ∑ y ∈ r.toFinset \ O.toFinset, discreteDeriv f [] y := by
    calc
      ∑ x ∈ O.toFinset \ r.toFinset, discreteDeriv f [] x
          = ∑ x : ↑(O.toFinset \ r.toFinset), discreteDeriv f [] x.1 :=
            (Finset.sum_attach (O.toFinset \ r.toFinset) _).symm
      _ ≤ ∑ x : ↑(O.toFinset \ r.toFinset), discreteDeriv f [] (e x).1 :=
            Finset.sum_le_sum fun x _ ↦ hdom x.1 x.2 (e x).1 (hTsub (e x).2)
      _ = ∑ y : ↑T, discreteDeriv f [] y.1 := Equiv.sum_comp e (fun y : ↑T ↦ discreteDeriv f [] y.1)
      _ = ∑ y ∈ T, discreteDeriv f [] y := Finset.sum_attach T _
      _ ≤ ∑ y ∈ r.toFinset \ O.toFinset, discreteDeriv f [] y := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hTsub fun y hy _ ↦ ?_
            exact hmono.discreteDeriv_nonneg h0 ((isFeasible_nil_iff X y).mpr
              (hr.singleton_mem y (List.mem_toFinset.mp (Finset.mem_sdiff.mp hy).1)))
  have hsplitO :
      ∑ x ∈ O.toFinset, discreteDeriv f [] x =
        (∑ x ∈ O.toFinset \ r.toFinset, discreteDeriv f [] x) +
        (∑ x ∈ O.toFinset ∩ r.toFinset, discreteDeriv f [] x) := by
    have h := Finset.sum_sdiff (s₁ := O.toFinset ∩ r.toFinset) (s₂ := O.toFinset)
      Finset.inter_subset_left (f := fun x ↦ discreteDeriv f [] x)
    rw [Finset.sdiff_inter_self_left] at h
    exact h.symm
  have hsplitr :
      ∑ y ∈ r.toFinset, discreteDeriv f [] y =
        (∑ y ∈ r.toFinset \ O.toFinset, discreteDeriv f [] y) +
        (∑ y ∈ O.toFinset ∩ r.toFinset, discreteDeriv f [] y) := by
    have h := Finset.sum_sdiff (s₁ := r.toFinset ∩ O.toFinset) (s₂ := r.toFinset)
      Finset.inter_subset_left (f := fun y ↦ discreteDeriv f [] y)
    rw [Finset.sdiff_inter_self_left, Finset.inter_comm] at h
    exact h.symm
  linarith

/-- Prose bound (`main.tex:379`): for any duplicate-free string `O ∈ X` of length `≤ K` whose
components exist as length-1 strings in `X`, `f(O) ≤ R`. -/
theorem eval_le_singletonUpperBoundR_of_nodup {X : Set (List α)} {f : List α → ℝ} {K : ℕ}
    (hX : IsFiniteRankStringMatroid X K) (hf : IsStringSubmodularOn f X) (hf0 : f [] = 0)
    {G r O : List α} (hr : IsTopSingletons X f G r K) (hO : O ∈ X) (hOnd : O.Nodup)
    (hOsing : ∀ a ∈ O, [a] ∈ X) :
    f O ≤ singletonUpperBoundR f r := by
  have h1 : f O ≤ (O.map (fun a ↦ discreteDeriv f [] a)).sum := by
    rw [eval_eq_sum_discreteDeriv hf0 O]
    have hmap :
        (O.map (fun a ↦ discreteDeriv f [] a)).sum =
          ∑ i : Fin O.length, discreteDeriv f [] (O[i.1]'i.2) := by
      exact singletonUpperBoundR_eq_sum f (r := O) rfl
    rw [hmap]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have htake : O.take i.1 ∈ X := hX.take_mem hO i.1
    have hfeas : IsFeasible X (O.take i.1) (O[i.1]'i.2) := by
      rw [isFeasible_iff, ← List.take_succ_eq_append_getElem]
      exact hX.take_mem hO (i.1 + 1)
    exact hf.discreteDeriv_le_empty hX.nil_mem htake (hOsing _ (List.getElem_mem _)) hfeas
  exact h1.trans (sum_empty_discreteDeriv_le_singletonUpperBoundR hf.forwardMonotone hX.nil_mem
    hr hOnd (hX.length_le hO) hOsing)

/-- On any string matroid `𝒜*_K(M)` arising from a finite-rank set matroid `M`, every feasible
string `O ∈ 𝒜*_K(M)` satisfies `f̃(O) ≤ R` (`main.tex:379`). -/
theorem eval_le_singletonUpperBoundR_setMatroid {M : Matroid α} {K : ℕ} (hK : M.eRank = K)
    {f : Set α → ℝ} (hf : IsSetSubmodularOn f M) (hf0 : f ∅ = 0)
    {G r O : List α}
    (hr : IsTopSingletons (stringMatroidOfMatroid M) (stringExtension f) G r K)
    (hO : O ∈ stringMatroidOfMatroid M) :
    stringExtension f O ≤ singletonUpperBoundR (stringExtension f) r := by
  rcases (mem_stringMatroidOfMatroid_iff M O).mp hO with ⟨hOnd, hindO⟩
  have hOsing : ∀ a ∈ O, [a] ∈ stringMatroidOfMatroid M := fun a ha ↦ by
    refine (mem_stringMatroidOfMatroid_iff M [a]).mpr ⟨List.nodup_singleton a, ?_⟩
    refine hindO.subset fun x hx ↦ ?_
    have hxe : x = a := by simpa [mem_stringToSet_iff] using hx
    exact (mem_stringToSet_iff O x).mpr (hxe ▸ ha)
  exact eval_le_singletonUpperBoundR_of_nodup (isFiniteRankStringMatroid_ofMatroid M hK)
    (isStringSubmodularOn_stringExtension hf) (stringExtension_nil hf0) hr hO hOnd hOsing

/-- Existence of a top-`K` singleton sequence `r` (Definition 6) whenever the set of feasible
singletons is finite and has cardinality at least `K`. -/
theorem exists_isTopSingletons_of_finite {X : Set (List α)} {f : List α → ℝ} {G : List α} {K : ℕ}
    (hX : IsFiniteRankStringMatroid X K) (hG : IsGreedyString X f G K)
    (hfin : {a : α | [a] ∈ X}.Finite) (hcard : K ≤ hfin.toFinset.card) :
    ∃ r : List α, IsTopSingletons X f G r K := by
  classical
  have hbuild : ∀ m ≤ K, ∃ r : List α, ∃ hlen : r.length = m,
      r.Nodup ∧ (∀ a ∈ r, [a] ∈ X) ∧
      (∀ (hm : 0 < m) (hG0 : 0 < G.length), r[0]'(hlen.symm ▸ hm) = G[0]'hG0) ∧
      (∀ (i : Fin m) (a : α), [a] ∈ X → a ∉ r.take i.1 →
        discreteDeriv f [] a ≤ discreteDeriv f [] (r[i.1]'(hlen.symm ▸ i.2))) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨[], rfl, List.nodup_nil, by simp, fun hm ↦ (Nat.not_lt_zero 0 hm).elim,
        fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      intro hm
      by_cases hm0 : m = 0
      · subst hm0
        have hKpos : 0 < K := by omega
        have hG0 : 0 < G.length := hG.length_eq.symm ▸ hKpos
        let g1 : α := G[0]'hG0
        have hg1_mem : [g1] ∈ X := by
          have htake := hX.take_mem hG.mem 1
          have h1 : G.take 1 = [g1] := by
            cases G with
            | nil => simp at hG0
            | cons x xs => simp [g1]
          rwa [h1] at htake
        refine ⟨[g1], rfl, List.nodup_singleton g1, by simp [hg1_mem], ?_, ?_⟩
        · intro _ _
          rfl
        · intro i a ha _
          have hi0 : i.1 = 0 := by omega
          have hstep :=
            hG.discreteDeriv_le ⟨0, hKpos⟩ (a := a) (by simpa [isFeasible_nil_iff] using ha)
          simpa [hi0, g1] using hstep
      · rcases ih (Nat.le_of_succ_le hm) with ⟨r, hlen, hnd, hsing, hfirst, hstep⟩
        let avail : Finset α := hfin.toFinset \ r.toFinset
        have hsub : r.toFinset ⊆ hfin.toFinset := fun a ha ↦
          hfin.mem_toFinset.mpr (hsing a (List.mem_toFinset.mp ha))
        have havail_ne : avail.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro hempty
          have hle : hfin.toFinset.card ≤ r.toFinset.card := by
            have := Finset.card_sdiff_add_card_eq_card hsub
            have h0 : avail.card = 0 := by rw [hempty, Finset.card_empty]
            change (hfin.toFinset \ r.toFinset).card = 0 at h0
            omega
          rw [List.toFinset_card_of_nodup hnd, hlen] at hle
          omega
        obtain ⟨x, hxmem, hxmax⟩ :=
          Finset.exists_max_image avail (fun a ↦ discreteDeriv f [] a) havail_ne
        have hxsing : [x] ∈ X := hfin.mem_toFinset.mp (Finset.mem_sdiff.mp hxmem).1
        have hxnotr : x ∉ r := fun h ↦ (Finset.mem_sdiff.mp hxmem).2 (List.mem_toFinset.mpr h)
        have hrlen : (r ++ [x]).length = m + 1 := by simp [hlen]
        have hrnd : (r ++ [x]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton x, fun a ha b hb hab ↦ ?_⟩
          simp only [List.mem_singleton] at hb
          exact hxnotr (hb ▸ hab ▸ ha)
        refine ⟨r ++ [x], hrlen, hrnd, ?_, ?_, ?_⟩
        · intro a ha
          rcases List.mem_append.mp ha with ha | ha
          · exact hsing a ha
          · simp only [List.mem_singleton] at ha
            exact ha ▸ hxsing
        · intro _ hG0
          have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
          have hget : (r ++ [x])[0]'(hrlen.symm ▸ Nat.zero_lt_succ m) = r[0]'(hlen.symm ▸ hmpos) :=
            List.getElem_append_left (by omega)
          rw [hget]
          exact hfirst hmpos hG0
        · intro i a ha hatake
          by_cases hi : i.1 < m
          · have htake : (r ++ [x]).take i.1 = r.take i.1 :=
              List.take_append_of_le_length (by omega)
            have hget : (r ++ [x])[i.1]'(hrlen.symm ▸ i.2) = r[i.1]'(by omega) :=
              List.getElem_append_left (by omega)
            rw [hget]
            exact hstep ⟨i.1, hi⟩ a ha (by simpa [htake] using hatake)
          · have hieq : i.1 = m := by omega
            have htake : (r ++ [x]).take i.1 = r := by simp [hieq, hlen]
            have hget : (r ++ [x])[i.1]'(hrlen.symm ▸ i.2) = x := by simp [hieq, hlen]
            rw [hget]
            have haavail : a ∈ avail :=
              Finset.mem_sdiff.mpr ⟨hfin.mem_toFinset.mpr ha, fun h ↦
                hatake (by rw [htake]; exact List.mem_toFinset.mp h)⟩
            exact hxmax a haavail
  rcases hbuild K le_rfl with ⟨r, hlen, hnd, hsing, hfirst, hstep⟩
  exact ⟨r, ⟨hlen, hnd, hsing, hfirst, hstep⟩⟩

/-- Existence of a top-`K` singleton sequence `r` on any finite-ground-set matroid `M` of rank
`K`. -/
theorem exists_isTopSingletons_setMatroid {M : Matroid α} {K : ℕ} (hK : M.eRank = K)
    (hfin : M.E.Finite) {f : Set α → ℝ} {G : List α}
    (hG : IsGreedyString (stringMatroidOfMatroid M) (stringExtension f) G K) :
    ∃ r : List α, IsTopSingletons (stringMatroidOfMatroid M) (stringExtension f) G r K := by
  classical
  have hsing_fin : {a : α | [a] ∈ stringMatroidOfMatroid M}.Finite := by
    refine hfin.subset ?_
    intro a ha
    have hind : M.Indep (stringToSet [a]) := ((mem_stringMatroidOfMatroid_iff M [a]).mp ha).2
    exact hind.subset_ground ((mem_stringToSet_iff [a] a).mpr (List.mem_singleton_self a))
  have hcard : K ≤ hsing_fin.toFinset.card := by
    have hsub : G.toFinset ⊆ hsing_fin.toFinset := by
      intro a ha
      refine hsing_fin.mem_toFinset.mpr ?_
      have hindG : M.Indep (stringToSet G) := ((mem_stringMatroidOfMatroid_iff M G).mp hG.mem).2
      refine (mem_stringMatroidOfMatroid_iff M [a]).mpr ⟨List.nodup_singleton a, ?_⟩
      refine hindG.subset fun x hx ↦ ?_
      have hxe : x = a := by simpa [mem_stringToSet_iff] using hx
      exact (mem_stringToSet_iff G x).mpr (hxe ▸ List.mem_toFinset.mp ha)
    have hGnd : G.Nodup := ((mem_stringMatroidOfMatroid_iff M G).mp hG.mem).1
    calc
      K = G.length := hG.length_eq.symm
      _ = G.toFinset.card := (List.toFinset_card_of_nodup hGnd).symm
      _ ≤ hsing_fin.toFinset.card := Finset.card_le_card hsub
  exact exists_isTopSingletons_of_finite (isFiniteRankStringMatroid_ofMatroid M hK) hG
    hsing_fin hcard

/-- Any top-`K` singleton sum satisfies `R ≤ K · ρ_{g_1}(∅)` (Remark 9, `main.tex:392-393`). -/
theorem singletonUpperBoundR_le_mul_first {X : Set (List α)} {f : List α → ℝ} {K : ℕ}
    {G r : List α} (hK : 0 < K) (hG : IsGreedyString X f G K)
    (hr : IsTopSingletons X f G r K) :
    singletonUpperBoundR f r ≤ (K : ℝ) * discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK)) := by
  rw [singletonUpperBoundR_eq_sum f hr.length_eq]
  calc
    ∑ i : Fin K, discreteDeriv f [] (r[i.1]'(hr.length_eq.symm ▸ i.2))
        ≤ ∑ _i : Fin K, discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hsing : [r[i.1]'(hr.length_eq.symm ▸ i.2)] ∈ X :=
            hr.singleton_mem _ (List.getElem_mem _)
          have hstep := hG.discreteDeriv_le ⟨0, hK⟩ (a := r[i.1]'(hr.length_eq.symm ▸ i.2))
            (by simpa [isFeasible_nil_iff] using hsing)
          simpa using hstep
    _ = (K : ℝ) * discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK)) := by simp

/-- Definition 7 (`main.tex:383-389`): the combined upper bound `B = min(S(G_K, α), R)` combining
the curvature sum `S(G_K, α)` and the singleton sum `R` (`main.tex:338`, `main.tex:381`). -/
@[nolint defsWithUnderscore]
noncomputable def combinedUpperBoundB (X : Set (List α)) (f : List α → ℝ)
    (G r : List α) (K : ℕ) : ℝ :=
  if (0 : ℝ) < minAlpha X f G K then
    min (curvatureSumS X f G K) (singletonUpperBoundR f r)
  else
    singletonUpperBoundR f r

/-- As an element of `WithTop ℝ`, `B` equals `min(S(G_K, α), R)`. -/
theorem coe_combinedUpperBoundB (X : Set (List α)) (f : List α → ℝ) (G r : List α) (K : ℕ) :
    (combinedUpperBoundB X f G r K : WithTop ℝ) =
      min (curvatureUpperBoundS X f G K) (singletonUpperBoundR f r : WithTop ℝ) := by
  unfold combinedUpperBoundB curvatureUpperBoundS
  split_ifs with hα
  · exact (WithTop.coe_min _ _).symm
  · simp

/-- When `α > 0`, `B = min(S(G_K, α), R)`. -/
theorem combinedUpperBoundB_of_minAlpha_pos {X : Set (List α)} {f : List α → ℝ} {G r : List α}
    {K : ℕ} (hα : (0 : ℝ) < minAlpha X f G K) :
    combinedUpperBoundB X f G r K = min (curvatureSumS X f G K) (singletonUpperBoundR f r) := by
  simp [combinedUpperBoundB, hα]

/-- When `α ≤ 0`, `B = R`. -/
theorem combinedUpperBoundB_of_minAlpha_le_zero {X : Set (List α)} {f : List α → ℝ} {G r : List α}
    {K : ℕ} (hα : minAlpha X f G K ≤ 0) :
    combinedUpperBoundB X f G r K = singletonUpperBoundR f r := by
  have hnot : ¬ (0 : ℝ) < minAlpha X f G K := not_lt.mpr hα
  simp [combinedUpperBoundB, hnot]

/-- `B ≤ S(G_K, α)` in `WithTop ℝ`. -/
theorem combinedUpperBoundB_le_curvatureUpperBoundS (X : Set (List α)) (f : List α → ℝ)
    (G r : List α) (K : ℕ) :
    (combinedUpperBoundB X f G r K : WithTop ℝ) ≤ curvatureUpperBoundS X f G K := by
  rw [coe_combinedUpperBoundB]
  exact min_le_left _ _

/-- `B ≤ R`. -/
theorem combinedUpperBoundB_le_singletonUpperBoundR (X : Set (List α)) (f : List α → ℝ)
    (G r : List α) (K : ℕ) :
    combinedUpperBoundB X f G r K ≤ singletonUpperBoundR f r := by
  unfold combinedUpperBoundB
  split_ifs
  · exact min_le_right _ _
  · exact le_rfl

/-- Remark 9 (`main.tex:392`): `B ≤ K · ρ_{g_1}(∅)`. -/
theorem combinedUpperBoundB_le_mul_first {X : Set (List α)} {f : List α → ℝ} {K : ℕ}
    {G r : List α} (hK : 0 < K) (hG : IsGreedyString X f G K)
    (hr : IsTopSingletons X f G r K) :
    combinedUpperBoundB X f G r K ≤
      (K : ℝ) * discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK)) :=
  (combinedUpperBoundB_le_singletonUpperBoundR X f G r K).trans
    (singletonUpperBoundR_le_mul_first hK hG hr)

/-- Definition 7 (`main.tex:384-388`): the stagewise coefficient `β_i`, equal to `α_i` when
`R ≥ S(G_K, α)` and `ρ_{g_i}(G_{i-1}) / f([r_i])` when `R < S(G_K, α)`. -/
@[nolint defsWithUnderscore]
noncomputable def stageBeta (X : Set (List α)) (f : List α → ℝ)
    (G r : List α) (K : ℕ) (i : Fin K) : ℝ :=
  if curvatureUpperBoundS X f G K ≤ (singletonUpperBoundR f r : WithTop ℝ) then
    stageAlpha X f G i.1
  else if hG : i.1 < G.length then
    if hr : i.1 < r.length then
      discreteDeriv f (G.take i.1) (G[i.1]'hG) / f [r[i.1]'hr]
    else 0
  else 0

/-- When `R < S(G_K, α)`, `β_i = ρ_{g_i}(G_{i-1}) / f([r_i])`. -/
theorem stageBeta_of_lt {X : Set (List α)} {f : List α → ℝ} {G r : List α} {K : ℕ} (i : Fin K)
    (hlt : (singletonUpperBoundR f r : WithTop ℝ) < curvatureUpperBoundS X f G K)
    (hG : i.1 < G.length) (hr : i.1 < r.length) :
    stageBeta X f G r K i = discreteDeriv f (G.take i.1) (G[i.1]'hG) / f [r[i.1]'hr] := by
  simp [stageBeta, not_le_of_gt hlt, hG, hr]

/-- Remark 9 (`main.tex:391`): `β := min_{1 ≤ i ≤ K} β_i`. -/
@[nolint defsWithUnderscore]
noncomputable def minBeta (X : Set (List α)) (f : List α → ℝ)
    (G r : List α) (K : ℕ) : ℝ :=
  if h : 0 < K then
    Finset.inf' Finset.univ (Finset.univ_nonempty_iff.mpr ⟨⟨0, h⟩⟩)
      (fun i : Fin K ↦ stageBeta X f G r K i)
  else 1

/-- Exact agreement between `combinedUpperBoundB` and the Definition 7 sum
`∑_{i=1}^K (1 / β_i) ρ_{g_i}(G_{i-1})` whenever `R ≥ S(G_K, α)` or all greedy increments are
nonzero (`main.tex:384-388`). -/
theorem combinedUpperBoundB_eq_sum_inv_stageBeta {X : Set (List α)} {f : List α → ℝ}
    {G r : List α} {K : ℕ} (hf0 : f [] = 0) (hGlen : G.length = K) (hrlen : r.length = K)
    (hpos : curvatureUpperBoundS X f G K ≤ (singletonUpperBoundR f r : WithTop ℝ) ∨
      ∀ i : Fin K, discreteDeriv f (G.take i.1) (G[i.1]'(hGlen.symm ▸ i.2)) ≠ 0) :
    combinedUpperBoundB X f G r K =
      ∑ i : Fin K,
        (stageBeta X f G r K i)⁻¹ *
          discreteDeriv f (G.take i.1) (G[i.1]'(hGlen.symm ▸ i.2)) := by
  by_cases hle : curvatureUpperBoundS X f G K ≤ (singletonUpperBoundR f r : WithTop ℝ)
  · have hα : (0 : ℝ) < minAlpha X f G K := by
      by_contra hnot
      have htop : curvatureUpperBoundS X f G K = ⊤ := by simp [curvatureUpperBoundS, hnot]
      rw [htop] at hle
      exact not_le_of_gt (WithTop.coe_lt_top _) hle
    have hS_le : curvatureSumS X f G K ≤ singletonUpperBoundR f r := by
      simpa [curvatureUpperBoundS, hα] using hle
    simp only [combinedUpperBoundB, hα, ↓reduceIte, min_eq_left hS_le]
    rw [curvatureSumS_eq X f hGlen]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [stageBeta, hle]
  · have hnz : ∀ i : Fin K, discreteDeriv f (G.take i.1) (G[i.1]'(hGlen.symm ▸ i.2)) ≠ 0 :=
      hpos.resolve_left hle
    have hB : combinedUpperBoundB X f G r K = singletonUpperBoundR f r := by
      unfold combinedUpperBoundB
      split_ifs with hα
      · have hR_lt : singletonUpperBoundR f r < curvatureSumS X f G K := by
          have :
              ¬ (curvatureSumS X f G K : WithTop ℝ) ≤ (singletonUpperBoundR f r : WithTop ℝ) := by
            simpa [curvatureUpperBoundS, hα] using hle
          exact lt_of_not_ge (by simpa [WithTop.coe_le_coe] using this)
        exact min_eq_right hR_lt.le
      · rfl
    rw [hB, singletonUpperBoundR_eq_sum f hrlen]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hiG : i.1 < G.length := hGlen.symm ▸ i.2
    have hir : i.1 < r.length := hrlen.symm ▸ i.2
    simp only [stageBeta, hle, ↓reduceIte, hiG, ↓reduceDIte, hir]
    rw [inv_div, div_mul_cancel₀ _ (hnz i), discreteDeriv_nil hf0]

/-- On any finite-rank set matroid `M`, if the `i`-th greedy increment `ρ_{g_i}(G_{i-1})` is
nonzero, then `f̃([r_i]) > 0` (so `β_i` in Definition 7 never divides by zero unless `0 / 0` occurs
from `ρ_{g_i}(G_{i-1}) = 0`). -/
theorem setMatroid_topSingleton_pos_of_greedy_deriv_ne_zero {M : Matroid α} {K : ℕ}
    (hK : M.eRank = K) {f : Set α → ℝ} (hf : IsSetSubmodularOn f M) (hf0 : f ∅ = 0)
    {G r : List α}
    (hG : IsGreedyString (stringMatroidOfMatroid M) (stringExtension f) G K)
    (hr : IsTopSingletons (stringMatroidOfMatroid M) (stringExtension f) G r K) (i : Fin K)
    (hne : discreteDeriv (stringExtension f) (G.take i.1)
      (G[i.1]'(hG.length_eq.symm ▸ i.2)) ≠ 0) :
    (0 : ℝ) < stringExtension f [r[i.1]'(hr.length_eq.symm ▸ i.2)] := by
  classical
  have hX := isFiniteRankStringMatroid_ofMatroid M hK
  have hsub := isStringSubmodularOn_stringExtension hf
  have hGtake : G.take i.1 ∈ stringMatroidOfMatroid M := hX.take_mem hG.mem i.1
  have hGfeas : IsFeasible (stringMatroidOfMatroid M) (G.take i.1)
      (G[i.1]'(hG.length_eq.symm ▸ i.2)) := by
    rw [isFeasible_iff, ← List.take_succ_eq_append_getElem]; exact hX.take_mem hG.mem (i.1 + 1)
  have hgi_pos : (0 : ℝ) < discreteDeriv (stringExtension f) (G.take i.1)
      (G[i.1]'(hG.length_eq.symm ▸ i.2)) :=
    lt_of_le_of_ne (hsub.forwardMonotone.discreteDeriv_nonneg hGtake hGfeas) hne.symm
  by_contra hnot
  have hr_deriv_le :
      discreteDeriv (stringExtension f) [] (r[i.1]'(hr.length_eq.symm ▸ i.2)) ≤ 0 := by
    rw [discreteDeriv_nil (stringExtension_nil hf0)]; exact not_lt.mp hnot
  have hGnd : G.Nodup := ((mem_stringMatroidOfMatroid_iff M G).mp hG.mem).1
  have hindG : M.Indep (stringToSet G) := ((mem_stringMatroidOfMatroid_iff M G).mp hG.mem).2
  have hpref_len : (G.take (i.1 + 1)).length = i.1 + 1 := by
    rw [List.length_take, hG.length_eq]; omega
  have hcard_lt : (r.take i.1).toFinset.card < (G.take (i.1 + 1)).toFinset.card := by
    rw [List.toFinset_card_of_nodup hGnd.take, hpref_len]
    exact lt_of_le_of_lt (List.toFinset_card_le _) (by rw [List.length_take, hr.length_eq]; omega)
  obtain ⟨a, haG_fin, hartake_fin⟩ := Finset.not_subset.mp fun hsub_fin ↦
    (not_le_of_gt hcard_lt) (Finset.card_le_card hsub_fin)
  obtain ⟨j, hj_lt, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp haG_fin)
  have hj_le : j ≤ i.1 := by rw [hpref_len] at hj_lt; omega
  have hjK : j < K := lt_of_le_of_lt hj_le i.2
  have hget : (G.take (i.1 + 1))[j]'hj_lt = G[j]'(hG.length_eq.symm ▸ hjK) := List.getElem_take
  have hsing_a : [G[j]'(hG.length_eq.symm ▸ hjK)] ∈ stringMatroidOfMatroid M := by
    refine (mem_stringMatroidOfMatroid_iff M _).mpr ⟨List.nodup_singleton _, hindG.subset ?_⟩
    intro x hx; have : x = G[j]'(hG.length_eq.symm ▸ hjK) := by simpa [mem_stringToSet_iff] using hx
    exact (mem_stringToSet_iff G x).mpr (this ▸ List.getElem_mem _)
  have hgj_nil_le : discreteDeriv (stringExtension f) [] (G[j]'(hG.length_eq.symm ▸ hjK)) ≤ 0 := by
    have harg := hr.argmax_step i _ (by rwa [hget]) fun h ↦ hartake_fin (List.mem_toFinset.mpr h)
    rw [hget] at harg; exact harg.trans hr_deriv_le
  rcases eq_or_lt_of_le hj_le with hji | hji
  · subst hji; linarith [hsub.discreteDeriv_le_empty hX.nil_mem hGtake hsing_a hGfeas]
  · have hGj_take : G.take j ∈ stringMatroidOfMatroid M := hX.take_mem hG.mem j
    have hgi_not_mem : G[i.1]'(hG.length_eq.symm ▸ i.2) ∉ G.take j := by
      intro hmem; obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hmem
      have hk_len : k < j := lt_of_lt_of_le hk (List.length_take_le _ _)
      rw [show (G.take j)[k]'hk = G[k]'(hG.length_eq.symm ▸ lt_trans hk_len hjK) from
        List.getElem_take] at heq
      have hidx := (List.nodup_iff_injective_getElem.mp hGnd)
        (a₁ := ⟨k, hG.length_eq.symm ▸ lt_trans hk_len hjK⟩)
        (a₂ := ⟨i.1, hG.length_eq.symm ▸ i.2⟩) heq
      simp only [Fin.ext_iff] at hidx; omega
    have hgi_feas_j : IsFeasible (stringMatroidOfMatroid M) (G.take j)
        (G[i.1]'(hG.length_eq.symm ▸ i.2)) := by
      refine (isFeasible_stringMatroidOfMatroid_iff hGj_take _).mpr ⟨hgi_not_mem, hindG.subset ?_⟩
      intro x hx; rcases Set.mem_insert_iff.mp hx with rfl | hx_take
      · exact (mem_stringToSet_iff G _).mpr (List.getElem_mem _)
      · exact stringToSet_subset_of_prefix (List.take_prefix j G) hx_take
    have hGj_feas : IsFeasible (stringMatroidOfMatroid M) (G.take j)
        (G[j]'(hG.length_eq.symm ▸ hjK)) := by
      rw [isFeasible_iff, ← List.take_succ_eq_append_getElem]; exact hX.take_mem hG.mem (j + 1)
    have h1 := (hasDiminishingReturnsOn_iff _ _).mp hsub.diminishingReturns hGj_take hGtake
      (List.take_prefix_take_left hji.le) _ hgi_feas_j hGfeas
    have h2 := hG.discreteDeriv_le ⟨j, hjK⟩ hgi_feas_j
    have h3 := hsub.discreteDeriv_le_empty hX.nil_mem hGj_take hsing_a hGj_feas
    linarith

/-- Algebraic rewriting identity from the proof of Theorem 2 (`main.tex:411`):
`f(G_K) / B = β + (1 / B) ∑_{i=1}^K (1 - β / β_i) ρ_{g_i}(G_{i-1})` whenever `B` equals
`∑_{i=1}^K (1 / β_i) ρ_{g_i}(G_{i-1})` and `B ≠ 0`. -/
theorem greedy_div_B_eq_beta_add {X : Set (List α)} {f : List α → ℝ} {G r : List α} {K : ℕ}
    (hf0 : f [] = 0) (hGlen : G.length = K) {B : ℝ} (hBne : B ≠ 0)
    (hBsum : B = ∑ i : Fin K,
      (stageBeta X f G r K i)⁻¹ * discreteDeriv f (G.take i.1) (G[i.1]'(hGlen.symm ▸ i.2))) :
    f G / B =
      minBeta X f G r K +
        B⁻¹ * ∑ i : Fin K,
          (1 - minBeta X f G r K / stageBeta X f G r K i) *
            discreteDeriv f (G.take i.1) (G[i.1]'(hGlen.symm ▸ i.2)) := by
  have hsum :
      ∑ i : Fin K,
          (1 - minBeta X f G r K / stageBeta X f G r K i) *
            discreteDeriv f (G.take i.1) (G[i.1]'(hGlen.symm ▸ i.2)) =
        f G - minBeta X f G r K * B := by
    rw [eval_eq_sum_discreteDeriv_of_length hf0 hGlen, hBsum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  field_simp [hBne]
  ring

/-- Core comparison engine of Theorem 2 (`main.tex:397-419`): for ANY upper bound `B` satisfying
`f(O) ≤ B`, `B ≤ S(G_K, α)`, and `B ≤ K · ρ_{g_1}(∅)`, we have
`f(G_K) / f(O) ≥ f(G_K) / B ≥ 1 / K + α · (K - 1) / K = 1 - α_G · (K - 1) / K`. -/
theorem greedy_ratio_ge_curvatureBound_of_upperBound {X : Set (List α)} {f : List α → ℝ} {K : ℕ}
    (hX : IsFiniteRankStringMatroid X K) (hf : IsStringSubmodularOn f X) (hf0 : f [] = 0)
    {G O : List α} (hK : 0 < K) (hG : IsGreedyString X f G K) (hOpos : (0 : ℝ) < f O)
    {B : ℝ} (hOB : f O ≤ B) (hBS : (B : WithTop ℝ) ≤ curvatureUpperBoundS X f G K)
    (hBK : B ≤ (K : ℝ) * discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK))) :
    f G / f O ≥ f G / B ∧
      f G / B ≥ 1 / (K : ℝ) + minAlpha X f G K * ((K : ℝ) - 1) / (K : ℝ) ∧
      1 / (K : ℝ) + minAlpha X f G K * ((K : ℝ) - 1) / (K : ℝ) =
        1 - greedyCurvature X f G K * ((K : ℝ) - 1) / (K : ℝ) := by
  have hBpos : (0 : ℝ) < B := lt_of_lt_of_le hOpos hOB
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hKne : (K : ℝ) ≠ 0 := hKpos.ne'
  have hg1_pos : (0 : ℝ) < discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK)) :=
    pos_of_mul_pos_right (lt_of_lt_of_le hBpos hBK) hKpos.le
  have hg1_le_G : discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK)) ≤ f G :=
    hf.forwardMonotone.first_discreteDeriv_le_eval hX hf0 hK hG
  have hGnonneg : (0 : ℝ) ≤ f G := le_trans hg1_pos.le hg1_le_G
  have hpart1 : f G / B ≤ f G / f O := div_le_div_of_nonneg_left hGnonneg hOpos hOB
  have hpart3 :
      1 / (K : ℝ) + minAlpha X f G K * ((K : ℝ) - 1) / (K : ℝ) =
        1 - greedyCurvature X f G K * ((K : ℝ) - 1) / (K : ℝ) :=
    (greedyCurvatureBound_eq X f G hK).symm
  have hpart2 : 1 / (K : ℝ) + minAlpha X f G K * ((K : ℝ) - 1) / (K : ℝ) ≤ f G / B := by
    have hα_nonneg : (0 : ℝ) ≤ minAlpha X f G K := minAlpha_nonneg hX hf.forwardMonotone hG.mem
    rcases eq_or_lt_of_le hα_nonneg with hαzero | hαpos
    · -- Case (a): `α = 0` (`main.tex:404-405`).
      rw [← hαzero, zero_mul, zero_div, add_zero]
      calc
        (1 : ℝ) / (K : ℝ)
            = discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK)) /
                ((K : ℝ) * discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK))) := by
                  field_simp [hKne, hg1_pos.ne']
        _ ≤ f G / ((K : ℝ) * discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK))) :=
              div_le_div_of_nonneg_right hg1_le_G (mul_nonneg hKpos.le hg1_pos.le)
        _ ≤ f G / B := div_le_div_of_nonneg_left hGnonneg hBpos hBK
    · -- Case (b): `α > 0` (`main.tex:407-417`).
      have hBS_real : B ≤ curvatureSumS X f G K := by
        simpa [curvatureUpperBoundS, hαpos] using hBS
      have hα_le_one : minAlpha X f G K ≤ (1 : ℝ) := minAlpha_le_one X f G K
      -- Inequality (4): `f(G_K) / B ≥ α + (1 / B) ∑ (1 - α / α_i) ρ_{g_i}(G_{i-1})`.
      have hineq4 :
          minAlpha X f G K +
            B⁻¹ * ∑ i : Fin K,
              (1 - minAlpha X f G K / stageAlpha X f G i.1) *
                discreteDeriv f (G.take i.1) (G[i.1]'(hG.length_eq.symm ▸ i.2)) ≤
            f G / B := by
        have hsum_id :
            ∑ i : Fin K,
                (1 - minAlpha X f G K / stageAlpha X f G i.1) *
                  discreteDeriv f (G.take i.1) (G[i.1]'(hG.length_eq.symm ▸ i.2)) =
              f G - minAlpha X f G K * curvatureSumS X f G K := by
          rw [eval_eq_sum_discreteDeriv_of_length hf0 hG.length_eq,
            curvatureSumS_eq X f hG.length_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        rw [hsum_id, inv_mul_eq_div]
        have hdiff : (0 : ℝ) ≤ minAlpha X f G K * (curvatureSumS X f G K - B) :=
          mul_nonneg hαpos.le (sub_nonneg.mpr hBS_real)
        have hrew :
            minAlpha X f G K + (f G - minAlpha X f G K * curvatureSumS X f G K) / B =
              (f G - minAlpha X f G K * (curvatureSumS X f G K - B)) / B := by
          field_simp [hBpos.ne']
          ring
        rw [hrew]
        exact div_le_div_of_nonneg_right (by linarith) hBpos.le
      -- Inequality (5): extract the `i = 0` term (`α_0 = 1`) and drop nonnegative terms.
      have hineq5 :
          ((1 : ℝ) - minAlpha X f G K) * discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK)) ≤
            ∑ i : Fin K,
              (1 - minAlpha X f G K / stageAlpha X f G i.1) *
                discreteDeriv f (G.take i.1) (G[i.1]'(hG.length_eq.symm ▸ i.2)) := by
        have hterm_nonneg : ∀ i : Fin K,
            (0 : ℝ) ≤ (1 - minAlpha X f G K / stageAlpha X f G i.1) *
              discreteDeriv f (G.take i.1) (G[i.1]'(hG.length_eq.symm ▸ i.2)) := by
          intro i
          have hαi : (0 : ℝ) < stageAlpha X f G i.1 :=
            lt_of_lt_of_le hαpos (minAlpha_le X f G i)
          have h1 : (0 : ℝ) ≤ 1 - minAlpha X f G K / stageAlpha X f G i.1 := by
            rw [sub_nonneg, div_le_one hαi]
            exact minAlpha_le X f G i
          have htake : G.take i.1 ∈ X := hX.take_mem hG.mem i.1
          have hfeas : IsFeasible X (G.take i.1) (G[i.1]'(hG.length_eq.symm ▸ i.2)) := by
            rw [isFeasible_iff, ← List.take_succ_eq_append_getElem]
            exact hX.take_mem hG.mem (i.1 + 1)
          exact mul_nonneg h1 (hf.forwardMonotone.discreteDeriv_nonneg htake hfeas)
        have h0le :=
          Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_univ (⟨0, hK⟩ : Fin K))
        simpa [stageAlpha_zero] using h0le
      -- Inequality (6): use `B ≤ K · ρ_{g_1}(∅)`.
      have hineq6 :
          ((1 : ℝ) - minAlpha X f G K) / (K : ℝ) ≤
            B⁻¹ * (((1 : ℝ) - minAlpha X f G K) *
              discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK))) := by
        rw [inv_mul_eq_div]
        calc
          ((1 : ℝ) - minAlpha X f G K) / (K : ℝ)
              = ((1 : ℝ) - minAlpha X f G K) *
                  discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK)) /
                  ((K : ℝ) * discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK))) := by
                    field_simp [hKne, hg1_pos.ne']
          _ ≤ ((1 : ℝ) - minAlpha X f G K) *
                  discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK)) / B :=
                div_le_div_of_nonneg_left
                  (mul_nonneg (sub_nonneg.mpr hα_le_one) hg1_pos.le) hBpos hBK
      have halg :
          1 / (K : ℝ) + minAlpha X f G K * ((K : ℝ) - 1) / (K : ℝ) =
            minAlpha X f G K + ((1 : ℝ) - minAlpha X f G K) / (K : ℝ) := by
        field_simp [hKne]
        ring
      rw [halg]
      calc
        minAlpha X f G K + ((1 : ℝ) - minAlpha X f G K) / (K : ℝ)
            ≤ minAlpha X f G K +
                B⁻¹ * (((1 : ℝ) - minAlpha X f G K) *
                  discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hK))) :=
              add_le_add_right hineq6 _
        _ ≤ minAlpha X f G K +
              B⁻¹ * ∑ i : Fin K,
                (1 - minAlpha X f G K / stageAlpha X f G i.1) *
                  discreteDeriv f (G.take i.1) (G[i.1]'(hG.length_eq.symm ▸ i.2)) :=
              add_le_add_right (mul_le_mul_of_nonneg_left hineq5 (inv_nonneg.mpr hBpos.le)) _
        _ ≤ f G / B := hineq4
  exact ⟨hpart1, hpart2, hpart3⟩

/-- Theorem 2 (`main.tex:397-419`) on any finite-rank string matroid when `(G, O)` satisfies
Remark 2 and `O` has no repeated actions. -/
theorem theorem2_of_componentFeasible_nodup {X : Set (List α)} {f : List α → ℝ} {K : ℕ}
    (hX : IsFiniteRankStringMatroid X K) (hf : IsStringSubmodularOn f X) (hf0 : f [] = 0)
    {G r O : List α} (hK : 0 < K) (hG : IsGreedyString X f G K)
    (hr : IsTopSingletons X f G r K) (hO : O ∈ X) (hOnd : O.Nodup)
    (hcomp : ComponentFeasibleAlong X G O K) (hOpos : (0 : ℝ) < f O) :
    f G / f O ≥ f G / combinedUpperBoundB X f G r K ∧
      f G / combinedUpperBoundB X f G r K ≥
        1 / (K : ℝ) + minAlpha X f G K * ((K : ℝ) - 1) / (K : ℝ) ∧
      1 / (K : ℝ) + minAlpha X f G K * ((K : ℝ) - 1) / (K : ℝ) =
        1 - greedyCurvature X f G K * ((K : ℝ) - 1) / (K : ℝ) := by
  have hOsing : ∀ a ∈ O, [a] ∈ X := by
    intro a ha
    rcases List.mem_iff_getElem.mp ha with ⟨i, hi, rfl⟩
    exact hcomp.singleton_mem ⟨i, hcomp.length_O ▸ hi⟩
  have hOB : f O ≤ combinedUpperBoundB X f G r K := by
    rw [← WithTop.coe_le_coe, coe_combinedUpperBoundB]
    exact le_min (eval_le_curvatureUpperBoundS hX hf hf0 hG hO hcomp)
      (WithTop.coe_le_coe.mpr (eval_le_singletonUpperBoundR_of_nodup hX hf hf0 hr hO hOnd hOsing))
  exact greedy_ratio_ge_curvatureBound_of_upperBound hX hf hf0 hK hG hOpos hOB
    (combinedUpperBoundB_le_curvatureUpperBoundS X f G r K)
    (combinedUpperBoundB_le_mul_first hK hG hr)

/-- Remark 9 (`main.tex:392`) for finite-rank set matroids: `f̃(O) ≤ B ≤ K · ρ_{g_1}(∅)` for every
feasible string `O ∈ 𝒜*_K(M)`. -/
theorem eval_le_combinedUpperBoundB_setMatroid {M : Matroid α} {K : ℕ} (hK : M.eRank = K)
    (hKpos : 0 < K) {f : Set α → ℝ} (hf : IsSetSubmodularOn f M) (hf0 : f ∅ = 0)
    {G r O : List α}
    (hG : IsGreedyString (stringMatroidOfMatroid M) (stringExtension f) G K)
    (hr : IsTopSingletons (stringMatroidOfMatroid M) (stringExtension f) G r K)
    (hO : O ∈ stringMatroidOfMatroid M) :
    stringExtension f O ≤
        combinedUpperBoundB (stringMatroidOfMatroid M) (stringExtension f) G r K ∧
      combinedUpperBoundB (stringMatroidOfMatroid M) (stringExtension f) G r K ≤
        (K : ℝ) *
          discreteDeriv (stringExtension f) [] (G[0]'(hG.length_eq.symm ▸ hKpos)) := by
  have hOB :
      stringExtension f O ≤
        combinedUpperBoundB (stringMatroidOfMatroid M) (stringExtension f) G r K := by
    rw [← WithTop.coe_le_coe, coe_combinedUpperBoundB]
    exact le_min (eval_le_curvatureUpperBoundS_setMatroid hK hf hf0 hG hO)
      (WithTop.coe_le_coe.mpr (eval_le_singletonUpperBoundR_setMatroid hK hf hf0 hr hO))
  exact ⟨hOB, combinedUpperBoundB_le_mul_first hKpos hG hr⟩

/-- Theorem 2 (`main.tex:397-419`) verbatim for any string matroid `𝒜*_K(M)` arising from a
finite rank `K` set matroid `M`: for any feasible string `O ∈ 𝒜*_K(M)` with `f̃(O) > 0` (in
particular, the optimal strategy `O_K`),
`f̃(G_K) / f̃(O) ≥ f̃(G_K) / B ≥ 1 / K + α (K - 1) / K = 1 - α_G (K - 1) / K`. -/
theorem theorem2_setMatroid {M : Matroid α} {K : ℕ} (hK : M.eRank = K) (hKpos : 0 < K)
    {f : Set α → ℝ} (hf : IsSetSubmodularOn f M) (hf0 : f ∅ = 0)
    {G r O : List α}
    (hG : IsGreedyString (stringMatroidOfMatroid M) (stringExtension f) G K)
    (hr : IsTopSingletons (stringMatroidOfMatroid M) (stringExtension f) G r K)
    (hO : O ∈ stringMatroidOfMatroid M) (hOpos : (0 : ℝ) < stringExtension f O) :
    stringExtension f G / stringExtension f O ≥
      stringExtension f G /
        combinedUpperBoundB (stringMatroidOfMatroid M) (stringExtension f) G r K ∧
      stringExtension f G /
        combinedUpperBoundB (stringMatroidOfMatroid M) (stringExtension f) G r K ≥
        1 / (K : ℝ) +
          minAlpha (stringMatroidOfMatroid M) (stringExtension f) G K * ((K : ℝ) - 1) / (K : ℝ) ∧
      1 / (K : ℝ) +
          minAlpha (stringMatroidOfMatroid M) (stringExtension f) G K * ((K : ℝ) - 1) / (K : ℝ) =
        1 - greedyCurvature (stringMatroidOfMatroid M) (stringExtension f) G K *
          ((K : ℝ) - 1) / (K : ℝ) := by
  have hOB :
      stringExtension f O ≤
        combinedUpperBoundB (stringMatroidOfMatroid M) (stringExtension f) G r K := by
    rw [← WithTop.coe_le_coe, coe_combinedUpperBoundB]
    exact le_min (eval_le_curvatureUpperBoundS_setMatroid hK hf hf0 hG hO)
      (WithTop.coe_le_coe.mpr (eval_le_singletonUpperBoundR_setMatroid hK hf hf0 hr hO))
  exact greedy_ratio_ge_curvatureBound_of_upperBound (isFiniteRankStringMatroid_ofMatroid M hK)
    (isStringSubmodularOn_stringExtension hf) (stringExtension_nil hf0) hKpos hG hOpos hOB
    (combinedUpperBoundB_le_curvatureUpperBoundS _ _ G r K)
    (combinedUpperBoundB_le_mul_first hKpos hG hr)

/-- Theorem 2 (`main.tex:397-419`) with the literal without-replacement bound `B` on a uniform
string matroid `𝒜*_K` whenever `O` has no repeated actions (`O.Nodup`). -/
theorem theorem2_uniform_nodup [Nonempty α] {K : ℕ} (hKpos : 0 < K)
    {f : List α → ℝ} (hf : IsStringSubmodularOn f (uniformStringMatroid α K)) (hf0 : f [] = 0)
    {G r O : List α} (hG : IsGreedyString (uniformStringMatroid α K) f G K)
    (hr : IsTopSingletons (uniformStringMatroid α K) f G r K)
    (hO : O ∈ uniformStringMatroid α K) (hOnd : O.Nodup) (hOpos : (0 : ℝ) < f O) :
    f G / f O ≥ f G / combinedUpperBoundB (uniformStringMatroid α K) f G r K ∧
      f G / combinedUpperBoundB (uniformStringMatroid α K) f G r K ≥
        1 / (K : ℝ) + minAlpha (uniformStringMatroid α K) f G K * ((K : ℝ) - 1) / (K : ℝ) ∧
      1 / (K : ℝ) + minAlpha (uniformStringMatroid α K) f G K * ((K : ℝ) - 1) / (K : ℝ) =
        1 - greedyCurvature (uniformStringMatroid α K) f G K * ((K : ℝ) - 1) / (K : ℝ) := by
  have hX := isFiniteRankStringMatroid_uniform (α := α) K
  have hOsing : ∀ a ∈ O, [a] ∈ uniformStringMatroid α K := fun a _ ↦ by
    rw [mem_uniformStringMatroid_iff]
    simpa using Nat.succ_le_of_lt hKpos
  have hOB : f O ≤ combinedUpperBoundB (uniformStringMatroid α K) f G r K := by
    rw [← WithTop.coe_le_coe, coe_combinedUpperBoundB]
    exact le_min (eval_le_curvatureUpperBoundS_uniform hf hf0 hG hO)
      (WithTop.coe_le_coe.mpr (eval_le_singletonUpperBoundR_of_nodup hX hf hf0 hr hO hOnd hOsing))
  exact greedy_ratio_ge_curvatureBound_of_upperBound hX hf hf0 hKpos hG hOpos hOB
    (combinedUpperBoundB_le_curvatureUpperBoundS _ _ G r K)
    (combinedUpperBoundB_le_mul_first hKpos hG hr)

/-- With-replacement singleton upper bound `R_unif := K · ρ_{g_1}(∅)` for uniform string matroids
where actions may repeat arbitrarily (`main.tex:249`, `main.tex:322`, sharp repair of Definition 6
for uniform string matroids). -/
@[nolint defsWithUnderscore]
def uniformSingletonUpperBoundR (f : List α → ℝ) (G : List α) (K : ℕ) : ℝ :=
  if h : 0 < G.length then (K : ℝ) * discreteDeriv f [] (G[0]'h) else 0

/-- Evaluation formula for `uniformSingletonUpperBoundR` when `G` is nonempty. -/
theorem uniformSingletonUpperBoundR_eq (f : List α → ℝ) {G : List α} (hG : 0 < G.length) (K : ℕ) :
    uniformSingletonUpperBoundR f G K = (K : ℝ) * discreteDeriv f [] (G[0]'hG) := by
  simp [uniformSingletonUpperBoundR, hG]

/-- Combined upper bound `B_unif := min(S(G_K, α), K · ρ_{g_1}(∅))` for uniform string matroids
allowing repeated actions. -/
@[nolint defsWithUnderscore]
noncomputable def uniformCombinedUpperBoundB (f : List α → ℝ) (G : List α) (K : ℕ) : ℝ :=
  if (0 : ℝ) < minAlpha (uniformStringMatroid α K) f G K then
    min (curvatureSumS (uniformStringMatroid α K) f G K) (uniformSingletonUpperBoundR f G K)
  else
    uniformSingletonUpperBoundR f G K

/-- When `α > 0`, `B_unif = min(S(G_K, α), R_unif)`. -/
theorem uniformCombinedUpperBoundB_of_minAlpha_pos {f : List α → ℝ} {G : List α} {K : ℕ}
    (hα : (0 : ℝ) < minAlpha (uniformStringMatroid α K) f G K) :
    uniformCombinedUpperBoundB f G K =
      min (curvatureSumS (uniformStringMatroid α K) f G K)
        (uniformSingletonUpperBoundR f G K) := by
  simp [uniformCombinedUpperBoundB, hα]

/-- When `α ≤ 0`, `B_unif = R_unif`. -/
theorem uniformCombinedUpperBoundB_of_minAlpha_le_zero {f : List α → ℝ} {G : List α} {K : ℕ}
    (hα : minAlpha (uniformStringMatroid α K) f G K ≤ 0) :
    uniformCombinedUpperBoundB f G K = uniformSingletonUpperBoundR f G K := by
  have hnot : ¬ (0 : ℝ) < minAlpha (uniformStringMatroid α K) f G K := not_lt.mpr hα
  simp [uniformCombinedUpperBoundB, hnot]

/-- Remark 9 / Definition 6 with-replacement upper bound (`main.tex:249`, `main.tex:379`,
`main.tex:392`) for ALL uniform string matroids `𝒜*_K`: `f(O) ≤ R_unif = K · ρ_{g_1}(∅)`. -/
theorem eval_le_uniformSingletonUpperBoundR [Nonempty α] {K : ℕ} (hKpos : 0 < K)
    {f : List α → ℝ} (hf : IsStringSubmodularOn f (uniformStringMatroid α K)) (hf0 : f [] = 0)
    {G O : List α} (hG : IsGreedyString (uniformStringMatroid α K) f G K)
    (hO : O ∈ uniformStringMatroid α K) :
    f O ≤ uniformSingletonUpperBoundR f G K := by
  have hX := isFiniteRankStringMatroid_uniform (α := α) K
  rw [uniformSingletonUpperBoundR_eq f (hG.length_eq.symm ▸ hKpos) K,
    eval_eq_sum_discreteDeriv hf0 O]
  calc
    ∑ i : Fin O.length, discreteDeriv f (O.take i.1) (O[i.1]'i.2)
        ≤ ∑ _i : Fin O.length, discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hKpos)) := by
          refine Finset.sum_le_sum fun i _ ↦ hf.discreteDeriv_le_first_greedy hX.nil_mem hKpos hG
            (hX.take_mem hO i.1)
            (by rw [mem_uniformStringMatroid_iff]; simpa using Nat.succ_le_of_lt hKpos) ?_
          rw [isFeasible_iff, ← List.take_succ_eq_append_getElem]; exact hX.take_mem hO (i.1 + 1)
    _ = (O.length : ℝ) * discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hKpos)) := by simp
    _ ≤ (K : ℝ) * discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hKpos)) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hX.length_le hO))
            (hf.forwardMonotone.discreteDeriv_nonneg hX.nil_mem
              (by rw [isFeasible_nil_iff, mem_uniformStringMatroid_iff]
                  simpa using Nat.succ_le_of_lt hKpos))

/-- Remark 9 (`main.tex:392`) for ALL uniform string matroids `𝒜*_K` (allowing repeated actions):
`f(O) ≤ B_unif ≤ K · ρ_{g_1}(∅)`. -/
theorem eval_le_uniformCombinedUpperBoundB [Nonempty α] {K : ℕ} (hKpos : 0 < K)
    {f : List α → ℝ} (hf : IsStringSubmodularOn f (uniformStringMatroid α K)) (hf0 : f [] = 0)
    {G O : List α} (hG : IsGreedyString (uniformStringMatroid α K) f G K)
    (hO : O ∈ uniformStringMatroid α K) :
    f O ≤ uniformCombinedUpperBoundB f G K ∧
      uniformCombinedUpperBoundB f G K ≤
        (K : ℝ) * discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hKpos)) := by
  have hBcoe : (uniformCombinedUpperBoundB f G K : WithTop ℝ) =
      min (curvatureUpperBoundS (uniformStringMatroid α K) f G K)
        (uniformSingletonUpperBoundR f G K : WithTop ℝ) := by
    unfold uniformCombinedUpperBoundB curvatureUpperBoundS
    split_ifs
    · exact (WithTop.coe_min _ _).symm
    · simp
  have hOB : f O ≤ uniformCombinedUpperBoundB f G K := by
    rw [← WithTop.coe_le_coe, hBcoe]
    exact le_min (eval_le_curvatureUpperBoundS_uniform hf hf0 hG hO)
      (WithTop.coe_le_coe.mpr (eval_le_uniformSingletonUpperBoundR hKpos hf hf0 hG hO))
  have hBK : uniformCombinedUpperBoundB f G K ≤
      (K : ℝ) * discreteDeriv f [] (G[0]'(hG.length_eq.symm ▸ hKpos)) := by
    rw [← uniformSingletonUpperBoundR_eq f (hG.length_eq.symm ▸ hKpos) K]
    unfold uniformCombinedUpperBoundB; split_ifs <;> [exact min_le_right _ _; exact le_rfl]
  exact ⟨hOB, hBK⟩

/-- Sharp repaired Theorem 2 (`main.tex:397-419`) for ALL uniform string matroids `𝒜*_K` (allowing
arbitrary repeated actions in `O`), using `B_unif = min(S(G_K, α), K · ρ_{g_1}(∅))`. -/
theorem theorem2_uniform [Nonempty α] {K : ℕ} (hKpos : 0 < K)
    {f : List α → ℝ} (hf : IsStringSubmodularOn f (uniformStringMatroid α K)) (hf0 : f [] = 0)
    {G O : List α} (hG : IsGreedyString (uniformStringMatroid α K) f G K)
    (hO : O ∈ uniformStringMatroid α K) (hOpos : (0 : ℝ) < f O) :
    f G / f O ≥ f G / uniformCombinedUpperBoundB f G K ∧
      f G / uniformCombinedUpperBoundB f G K ≥
        1 / (K : ℝ) + minAlpha (uniformStringMatroid α K) f G K * ((K : ℝ) - 1) / (K : ℝ) ∧
      1 / (K : ℝ) + minAlpha (uniformStringMatroid α K) f G K * ((K : ℝ) - 1) / (K : ℝ) =
        1 - greedyCurvature (uniformStringMatroid α K) f G K * ((K : ℝ) - 1) / (K : ℝ) := by
  obtain ⟨hOB, hBK⟩ := eval_le_uniformCombinedUpperBoundB hKpos hf hf0 hG hO
  have hBS : (uniformCombinedUpperBoundB f G K : WithTop ℝ) ≤
      curvatureUpperBoundS (uniformStringMatroid α K) f G K := by
    unfold uniformCombinedUpperBoundB curvatureUpperBoundS
    split_ifs <;> [exact WithTop.coe_le_coe.mpr (min_le_left _ _); exact le_top]
  exact greedy_ratio_ge_curvatureBound_of_upperBound (isFiniteRankStringMatroid_uniform K)
    hf hf0 hKpos hG hOpos hOB hBS hBK

/-- Theorem 1 (`main.tex:311-316`, Conforti–Cornuéjols 1984) on any finite-rank set matroid `M`:
`f̃(G_K) / f̃(O) ≥ 1 - α_G (K - 1) / K`. Note that no finiteness assumption on `M.E` is needed
(we use `K · ρ_{g_1}(∅)` directly as the fallback upper bound). -/
theorem conforti_cornuejols_bound_setMatroid {M : Matroid α} {K : ℕ} (hK : M.eRank = K)
    (hKpos : 0 < K) {f : Set α → ℝ} (hf : IsSetSubmodularOn f M) (hf0 : f ∅ = 0)
    {G O : List α}
    (hG : IsGreedyString (stringMatroidOfMatroid M) (stringExtension f) G K)
    (hO : O ∈ stringMatroidOfMatroid M) (hOpos : (0 : ℝ) < stringExtension f O) :
    stringExtension f G / stringExtension f O ≥
      1 - greedyCurvature (stringMatroidOfMatroid M) (stringExtension f) G K *
        ((K : ℝ) - 1) / (K : ℝ) := by
  have hX := isFiniteRankStringMatroid_ofMatroid M hK
  have hsub := isStringSubmodularOn_stringExtension hf
  let R₀ : ℝ := (K : ℝ) * discreteDeriv (stringExtension f) [] (G[0]'(hG.length_eq.symm ▸ hKpos))
  let B₀ : ℝ :=
    if (0 : ℝ) < minAlpha (stringMatroidOfMatroid M) (stringExtension f) G K then
      min (curvatureSumS (stringMatroidOfMatroid M) (stringExtension f) G K) R₀
    else R₀
  have hB₀coe :
      (B₀ : WithTop ℝ) =
        min (curvatureUpperBoundS (stringMatroidOfMatroid M) (stringExtension f) G K)
          (R₀ : WithTop ℝ) := by
    simp only [B₀, curvatureUpperBoundS]
    split_ifs
    · exact (WithTop.coe_min _ _).symm
    · simp
  have hO_le_R₀ : stringExtension f O ≤ R₀ := by
    rw [eval_eq_sum_discreteDeriv (stringExtension_nil hf0) O]
    have hindO : M.Indep (stringToSet O) := ((mem_stringMatroidOfMatroid_iff M O).mp hO).2
    calc
      ∑ i : Fin O.length, discreteDeriv (stringExtension f) (O.take i.1) (O[i.1]'i.2)
          ≤ ∑ _i : Fin O.length,
              discreteDeriv (stringExtension f) [] (G[0]'(hG.length_eq.symm ▸ hKpos)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have htake : O.take i.1 ∈ stringMatroidOfMatroid M := hX.take_mem hO i.1
            have hsing : [O[i.1]'i.2] ∈ stringMatroidOfMatroid M := by
              refine (mem_stringMatroidOfMatroid_iff M _).mpr ⟨List.nodup_singleton _, ?_⟩
              refine hindO.subset fun x hx ↦ ?_
              have hxe : x = O[i.1]'i.2 := by simpa [mem_stringToSet_iff] using hx
              exact (mem_stringToSet_iff O x).mpr (hxe ▸ List.getElem_mem _)
            have hfeas : IsFeasible (stringMatroidOfMatroid M) (O.take i.1) (O[i.1]'i.2) := by
              rw [isFeasible_iff, ← List.take_succ_eq_append_getElem]
              exact hX.take_mem hO (i.1 + 1)
            exact hsub.discreteDeriv_le_first_greedy hX.nil_mem hKpos hG htake hsing hfeas
      _ = (O.length : ℝ) *
            discreteDeriv (stringExtension f) [] (G[0]'(hG.length_eq.symm ▸ hKpos)) := by simp
      _ ≤ R₀ := by
            have hlen : (O.length : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (hX.length_le hO)
            have hg1_nn :
                (0 : ℝ) ≤
                  discreteDeriv (stringExtension f) [] (G[0]'(hG.length_eq.symm ▸ hKpos)) := by
              refine hsub.forwardMonotone.discreteDeriv_nonneg hX.nil_mem ?_
              have htake := hX.take_mem hG.mem 1
              have h1 : G.take 1 = [G[0]'(hG.length_eq.symm ▸ hKpos)] := by
                have hG0 : 0 < G.length := hG.length_eq.symm ▸ hKpos
                cases G with
                | nil => simp at hG0
                | cons x xs => simp
              rw [isFeasible_nil_iff, ← h1]
              exact htake
            exact mul_le_mul_of_nonneg_right hlen hg1_nn
  have hOB₀ : stringExtension f O ≤ B₀ := by
    rw [← WithTop.coe_le_coe, hB₀coe]
    exact le_min (eval_le_curvatureUpperBoundS_setMatroid hK hf hf0 hG hO)
      (WithTop.coe_le_coe.mpr hO_le_R₀)
  have hB₀S :
      (B₀ : WithTop ℝ) ≤
        curvatureUpperBoundS (stringMatroidOfMatroid M) (stringExtension f) G K := by
    rw [hB₀coe]; exact min_le_left _ _
  have hB₀K : B₀ ≤ R₀ := by
    simp only [B₀]
    split_ifs
    · exact min_le_right _ _
    · exact le_rfl
  obtain ⟨h1, h2, h3⟩ :=
    greedy_ratio_ge_curvatureBound_of_upperBound hX hsub (stringExtension_nil hf0)
      hKpos hG hOpos hOB₀ hB₀S hB₀K
  linarith

/-- Theorem 1 (`main.tex:311-316`, Conforti–Cornuéjols 1984) on any uniform string matroid
`𝒜*_K` (allowing repeated actions): `f(G_K) / f(O) ≥ 1 - α_G (K - 1) / K`. -/
theorem conforti_cornuejols_bound_uniform [Nonempty α] {K : ℕ} (hKpos : 0 < K)
    {f : List α → ℝ} (hf : IsStringSubmodularOn f (uniformStringMatroid α K)) (hf0 : f [] = 0)
    {G O : List α} (hG : IsGreedyString (uniformStringMatroid α K) f G K)
    (hO : O ∈ uniformStringMatroid α K) (hOpos : (0 : ℝ) < f O) :
    f G / f O ≥
      1 - greedyCurvature (uniformStringMatroid α K) f G K * ((K : ℝ) - 1) / (K : ℝ) := by
  obtain ⟨h1, h2, h3⟩ := theorem2_uniform hKpos hf hf0 hG hO hOpos
  linarith

section UniformCounterexample

/-- Additive counterexample objective on `List (Fin 2)` assigning weight `10` to action `0` and
weight `1` to action `1`. -/
private def uniformCounterexampleObj (A : List (Fin 2)) : ℝ :=
  (A.map (fun a : Fin 2 ↦ if a = 0 then (10 : ℝ) else 1)).sum

private theorem uniformCounterexampleObj_append_singleton (A : List (Fin 2)) (a : Fin 2) :
    uniformCounterexampleObj (A ++ [a]) =
      uniformCounterexampleObj A + (if a = 0 then (10 : ℝ) else 1) := by
  simp [uniformCounterexampleObj]

private theorem uniformCounterexampleObj_discreteDeriv (A : List (Fin 2)) (a : Fin 2) :
    discreteDeriv uniformCounterexampleObj A a = if a = 0 then (10 : ℝ) else 1 := by
  rw [discreteDeriv_eq_sub, uniformCounterexampleObj_append_singleton]
  ring

/-- Counterexample for Definition 6, Remark 9, and Theorem 2 (`main.tex:371-399`) on a uniform
string matroid with repeated actions allowed: on `𝒜*_2` over `Fin 2` with the strictly positive
additive (hence forward-monotone and string-submodular) objective `f(A) = 10 · #₀(A) + #₁(A)`,
we have `G_2 = O_2 = [0, 0]`, `f(O_2) = 20`, `α = 1`, `r = [0, 1]`, `R = 11`, and `B = 11`,
so `R < f(O_2)`, `B < f(O_2)`, and `f(G_2) / f(O_2) < f(G_2) / B` (`1 < 20 / 11`). -/
theorem exists_uniform_counterexample_R_lt_opt :
    ∃ (f : List (Fin 2) → ℝ) (G O r : List (Fin 2)),
      IsFiniteRankStringMatroid (uniformStringMatroid (Fin 2) 2) 2 ∧
      IsStringSubmodularOn f (uniformStringMatroid (Fin 2) 2) ∧
      f [] = 0 ∧
      IsOptimalString (uniformStringMatroid (Fin 2) 2) f O ∧
      IsGreedyString (uniformStringMatroid (Fin 2) 2) f G 2 ∧
      IsTopSingletons (uniformStringMatroid (Fin 2) 2) f G r 2 ∧
      (0 : ℝ) < f O ∧
      (0 : ℝ) < minAlpha (uniformStringMatroid (Fin 2) 2) f G 2 ∧
      singletonUpperBoundR f r < f O ∧
      combinedUpperBoundB (uniformStringMatroid (Fin 2) 2) f G r 2 < f O ∧
      f G / f O < f G / combinedUpperBoundB (uniformStringMatroid (Fin 2) 2) f G r 2 := by
  let X := uniformStringMatroid (Fin 2) 2
  let f := uniformCounterexampleObj
  let G : List (Fin 2) := [0, 0]
  let O : List (Fin 2) := [0, 0]
  let r : List (Fin 2) := [0, 1]
  have hX : IsFiniteRankStringMatroid X 2 := isFiniteRankStringMatroid_uniform 2
  have hf0 : f [] = 0 := by simp [f, uniformCounterexampleObj]
  have hmono : IsForwardMonotoneOn f X := (isForwardMonotoneOn_iff f X).mpr fun A B _ _ hpref ↦ by
    rcases hpref with ⟨L, rfl⟩
    have hL : (0 : ℝ) ≤ f L := by
      have hnonneg : ∀ x ∈ L.map (fun a : Fin 2 ↦ if a = 0 then (10 : ℝ) else 1), (0 : ℝ) ≤ x := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
        split_ifs <;> norm_num
      exact List.sum_nonneg hnonneg
    have hadd : f (A ++ L) = f A + f L := by simp [f, uniformCounterexampleObj]
    linarith
  have hdim : HasDiminishingReturnsOn f X :=
    (hasDiminishingReturnsOn_iff f X).mpr fun A B _ _ _ a _ _ ↦ by
      simp [f, uniformCounterexampleObj_discreteDeriv]
  have hf : IsStringSubmodularOn f X := ⟨hmono, hdim⟩
  have hGmem : G ∈ X := by rw [mem_uniformStringMatroid_iff]; decide
  have hOeval : f O = 20 := by
    simp only [f, O, uniformCounterexampleObj, List.map_cons, List.map_nil, ↓reduceIte,
      List.sum_cons, List.sum_nil]
    norm_num
  have hOpt : IsOptimalString X f O := by
    refine ⟨hGmem, fun A hA ↦ ?_⟩
    have hlen : A.length ≤ 2 := hX.length_le hA
    have hle10 : f A ≤ (A.length : ℝ) * 10 := by
      clear hlen hA
      induction A with
      | nil => simp [f, uniformCounterexampleObj]
      | cons a as ih =>
        have ha : (if a = 0 then (10 : ℝ) else 1) ≤ 10 := by split_ifs <;> norm_num
        simp only [f, uniformCounterexampleObj, List.map_cons, List.sum_cons, List.length_cons,
          Nat.cast_add, Nat.cast_one] at ih ⊢
        linarith
    have hlenR : (A.length : ℝ) ≤ 2 := by exact_mod_cast hlen
    linarith
  have hGreedy : IsGreedyString X f G 2 := by
    refine ⟨hGmem, rfl, fun i a _ ↦ ?_⟩
    fin_cases i
    · simp only [G, f, List.take_zero, List.nil_append, List.getElem_cons_zero,
        uniformCounterexampleObj, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        add_zero, ↓reduceIte]
      split_ifs <;> norm_num
    · simp only [G, f, List.take_succ_cons, List.take_zero, List.getElem_cons_succ,
        List.getElem_cons_zero, uniformCounterexampleObj_append_singleton, ↓reduceIte]
      split_ifs <;> norm_num
  have hr : IsTopSingletons X f G r 2 := by
    refine ⟨rfl, by decide, fun a _ ↦ by rw [mem_uniformStringMatroid_iff]; simp,
      fun _ _ ↦ rfl, fun i a _ hatake ↦ ?_⟩
    fin_cases i
    · simp only [r, f, uniformCounterexampleObj_discreteDeriv, List.getElem_cons_zero, ↓reduceIte]
      split_ifs <;> norm_num
    · have ha1 : a = 1 := by
        have hne0 : a ≠ 0 := fun h0 ↦ hatake (by simp [r, h0])
        omega
      rw [ha1]; simp [f, r, uniformCounterexampleObj_discreteDeriv]
  have hα_stage : ∀ i : Fin 2, stageAlpha X f G i.1 = 1 := by
    intro i
    have hne : (feasiblePosActions X f G i.1).Nonempty := by
      refine ⟨0, by rw [mem_uniformStringMatroid_iff]; decide,
        by rw [uniformCounterexampleObj_discreteDeriv]; norm_num, ?_⟩
      rw [isFeasible_uniformStringMatroid_iff]; have := i.2; simp [G]; omega
    rw [stageAlpha_eq_sInf hne]
    have himg : (fun a ↦ discreteDeriv f (G.take i.1) a / discreteDeriv f [] a) ''
        feasiblePosActions X f G i.1 = {1} := by
      ext y; constructor
      · rintro ⟨a, ⟨_, hpos, _⟩, rfl⟩
        simp only [f, uniformCounterexampleObj_discreteDeriv] at hpos ⊢; simp [div_self hpos.ne']
      · intro hy; rcases hne with ⟨a, ha⟩; refine ⟨a, ha, ?_⟩
        simp only [Set.mem_singleton_iff] at hy; rw [hy]
        have hpos := ha.2.1; simp only [f, uniformCounterexampleObj_discreteDeriv] at hpos ⊢
        exact div_self hpos.ne'
    rw [himg, csInf_singleton]
  have hα_eq : minAlpha X f G 2 = 1 :=
    le_antisymm (minAlpha_le_one X f G 2) (le_minAlpha (by omega) fun i ↦ by rw [hα_stage i])
  have hR_eq : singletonUpperBoundR f r = 11 := by
    rw [singletonUpperBoundR_eq_sum f (r := r) (K := 2) rfl, Fin.sum_univ_two]
    simp only [r, Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ, f,
      uniformCounterexampleObj_discreteDeriv]; norm_num
  have hS_eq : curvatureSumS X f G 2 = 20 := by
    rw [curvatureSumS_eq X f hGreedy.length_eq, Fin.sum_univ_two]
    have hα0 : stageAlpha X f G 0 = 1 := hα_stage 0
    have hα1 : stageAlpha X f G 1 = 1 := hα_stage 1
    simp only [Fin.val_zero, Fin.val_one, hα0, hα1, inv_one, one_mul, G,
      List.getElem_cons_zero, List.getElem_cons_succ, f, uniformCounterexampleObj_discreteDeriv]
    norm_num
  have hB_eq : combinedUpperBoundB X f G r 2 = 11 := by
    have hαpos : (0 : ℝ) < minAlpha X f G 2 := by linarith [hα_eq]
    simp only [combinedUpperBoundB, hαpos, ↓reduceIte, hS_eq, hR_eq]; norm_num
  refine ⟨f, G, O, r, hX, hf, hf0, hOpt, hGreedy, hr,
    by linarith, by linarith, by linarith, by linarith, ?_⟩
  rw [show f G = 20 from hOeval, hB_eq]; norm_num

end UniformCounterexample

end Papers.arxiv_2308_15758
